#!/usr/bin/env python3
"""pilot.py: run an external SAT solver on a list of instances, some at a time, each under a
CPU-time limit, and only while the rest of the machine is quiet.

  pilot.py run    --list instances.jsonl --run-dir RUN --solver PATH [options]
  pilot.py status --run-dir RUN

Why it exists.  `tools/gbd/duo.py` runs the backends of our own `sat` binary.  Tactix is
another program, and it was measured on a machine that other sessions share, so this runner
adds two things: it starts instances only while the other processes of the machine use
little CPU, and it records that use during every run, so that a result measured under load
is marked.

One run of an instance:
  SOLVER INSTANCE [PROOF]      standard output and error to files of the run directory
  limit: --cpu-limit CPU seconds of the solver process (RLIMIT_CPU), the competition's
  measure; a wall-clock limit of twice that plus 600 s is only a safety net.
  result: SAT (exit code 10 and "s SATISFIABLE"; the model is then checked against every
  clause with --modelcheck), UNSAT (exit code 20 and "s UNSATISFIABLE"), TIMEOUT, MEMOUT,
  DISK, UNKNOWN or ERROR.

The other processes.  Every 30 s `ps` gives the CPU share of every process.  "Other CPU"
is the sum over the processes that are not this runner's solvers, in percent of one core.
  - Nothing starts until other CPU has been under --idle-cpu for --idle-minutes.
  - While running, if other CPU stays over --busy-cpu for 2 minutes, no new instance
    starts until it has been under --idle-cpu for --idle-minutes again.
  - Each result records the mean and the largest other CPU of its run and `contended`:
    true when more than a tenth of its samples were over --busy-cpu.  A run shorter than
    the sampling period takes the latest sample.
  - A contended TIMEOUT is run once more, at the end.  A contended SAT or UNSAT stands:
    the answer does not depend on the load, and its time is an upper bound.

Memory.  A solver over --mem-one-gb is stopped: MEMOUT.  When the solvers together are
over --mem-total-gb, the one started last is stopped and runs again at the end, at most
three at a time.

The run directory holds results.jsonl (one line per finished run), out/ (the solvers'
output), load.log (the samples), events.log, running.json and, at the end, DONE.  The
runner can be stopped and started again: instances with a final result are skipped.

Cost: the runner itself sleeps; every 5 s it makes one `ps` call.
"""
import argparse
import json
import os
import random
import resource
import shutil
import signal
import subprocess
import sys
import time
from pathlib import Path

TICK = 5.0          # seconds between looks at the running solvers
SAMPLE = 30.0       # seconds between samples of the other processes


def stamp():
    return time.strftime("%Y-%m-%dT%H:%M:%S")


def ps_table():
    """pid -> (pgid, percent of one core, resident kilobytes), for every process."""
    out = subprocess.run(["ps", "-axo", "pid=,pgid=,pcpu=,rss="], capture_output=True, text=True).stdout
    t = {}
    for line in out.splitlines():
        f = line.split()
        if len(f) != 4:
            continue
        try:
            t[int(f[0])] = (int(f[1]), float(f[2]), int(f[3]))
        except ValueError:
            continue
    return t


def disk_free_gb(path):
    s = shutil.disk_usage(path)
    return s.free / 1e9


def is_final(rec):
    """A result that is not run again."""
    if rec["result"] == "TIMEOUT" and rec.get("contended") and rec.get("attempt", 1) < 2:
        return False
    if rec["result"] == "MEM_DEFERRED":
        return False
    return True


class Job:
    def __init__(self, inst, attempt, deferred):
        self.inst = inst
        self.attempt = attempt
        self.deferred = deferred
        self.proc = None
        self.t0 = 0.0
        self.started = ""
        self.out = None
        self.err = None
        self.proof = None
        self.others = []        # other CPU, one value per sample of this job's run
        self.max_rss_kb = 0
        self.killed = None      # why this runner stopped it
        self.kill_time = 0.0


class Runner:
    def __init__(self, a):
        self.a = a
        self.dir = Path(a.run_dir)
        (self.dir / "out").mkdir(parents=True, exist_ok=True)
        if a.proof:
            (self.dir / "proofs").mkdir(exist_ok=True)
        self.results = self.dir / "results.jsonl"
        self.running = []
        self.state = "waiting" if a.wait_idle else "running"
        self.calm = 0            # consecutive samples under the idle threshold
        self.recent = []         # the last four samples
        self.last_sample = 0.0
        self.last_other = None
        self.waited_since = time.time()

    def log(self, msg):
        with open(self.dir / "events.log", "a") as f:
            f.write(f"{stamp()} {msg}\n")

    def load_done(self):
        recs = {}
        if self.results.exists():
            for line in open(self.results):
                line = line.strip()
                if line:
                    r = json.loads(line)
                    recs.setdefault(r["hash"], []).append(r)
        return recs

    def start(self, job):
        a = self.a
        h = job.inst["hash"]
        job.out = self.dir / "out" / f"{h}.{job.attempt}.out"
        job.err = self.dir / "out" / f"{h}.{job.attempt}.err"
        cmd = [a.solver] + a.solver_arg + [job.inst["xz_path"]]
        if a.proof:
            job.proof = self.dir / "proofs" / f"{h}.proof"
            if job.proof.exists():
                job.proof.unlink()
            cmd.append(str(job.proof))
        work = self.dir / "work" / h
        work.mkdir(parents=True, exist_ok=True)
        env = dict(os.environ)
        env["PATH"] = "/opt/homebrew/bin:/usr/bin:/bin:" + env.get("PATH", "")
        limit = int(a.cpu_limit)

        def pre():
            os.setsid()
            resource.setrlimit(resource.RLIMIT_CPU, (limit, limit + 60))
            resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

        job.proc = subprocess.Popen(cmd, stdout=open(job.out, "w"), stderr=open(job.err, "w"),
                                    stdin=subprocess.DEVNULL, cwd=str(work), env=env, preexec_fn=pre)
        job.t0 = time.time()
        job.started = stamp()
        self.running.append(job)
        self.log(f"start {h} {job.inst['name']} attempt {job.attempt} pid {job.proc.pid}")

    def stop(self, job, why):
        """Stop one of this runner's own solvers, by its process group."""
        if job.killed:
            return
        job.killed = why
        job.kill_time = time.time()
        try:
            os.killpg(job.proc.pid, signal.SIGTERM)
        except ProcessLookupError:
            pass
        self.log(f"stop {job.inst['hash']} pid {job.proc.pid}: {why}")

    def finish(self, job, status, ru):
        a = self.a
        h = job.inst["hash"]
        wall = time.time() - job.t0
        cpu = ru.ru_utime + ru.ru_stime
        code = os.WEXITSTATUS(status) if os.WIFEXITED(status) else None
        sig = os.WTERMSIG(status) if os.WIFSIGNALED(status) else None
        sline = ""
        route = None
        try:
            with open(job.out, errors="replace") as f:
                for line in f:
                    if line.startswith("s "):
                        sline = line[2:].strip()
                    elif line.startswith("c proof-route"):
                        route = line.split()[-1]
        except OSError:
            pass
        if job.killed == "memory of one":
            result = "MEMOUT"
        elif job.killed == "memory of all":
            result = "MEM_DEFERRED"
        elif job.killed == "disk":
            result = "DISK"
        elif job.killed in ("wall clock", "shutdown"):
            result = "TIMEOUT" if job.killed == "wall clock" else "STOPPED"
        elif sig in (signal.SIGXCPU, signal.SIGKILL) or cpu >= a.cpu_limit - 1:
            result = "TIMEOUT"
        elif code == 10 and sline == "SATISFIABLE":
            result = "SAT"
        elif code == 20 and sline == "UNSATISFIABLE":
            result = "UNSAT"
        elif sline == "UNKNOWN" and sig is None:
            result = "UNKNOWN"
        else:
            result = "ERROR"
        model = None
        if result == "SAT" and a.modelcheck:
            try:
                r = subprocess.run([a.modelcheck, job.inst["xz_path"], str(job.out)], capture_output=True, text=True, timeout=1800)
                model = r.stdout.strip()[:200]
                if r.returncode != 0:
                    result = "WRONG_MODEL" if r.returncode == 1 else "ERROR"
            except subprocess.TimeoutExpired:
                model = "model check timed out"
        proof_bytes = None
        if job.proof is not None and job.proof.exists():
            proof_bytes = job.proof.stat().st_size
            if result != "UNSAT":
                job.proof.unlink()
        if not job.others and self.last_other is not None:
            job.others = [self.last_other]   # a run shorter than the sampling period: the latest sample
        n = len(job.others)
        over = sum(1 for x in job.others if x > a.busy_cpu)
        rec = dict(hash=h, name=job.inst["name"], family=job.inst["family"], status_known=job.inst.get("status"),
                   result=result, cpu_s=round(cpu, 2), wall_s=round(wall, 2), exit_code=code, signal=sig,
                   max_rss_gb=round(max(ru.ru_maxrss / 1e9, job.max_rss_kb / 1e6), 3),
                   attempt=job.attempt, started=job.started, finished=stamp(),
                   other_cpu_mean=round(sum(job.others) / n, 1) if n else None,
                   other_cpu_max=round(max(job.others), 1) if n else None,
                   contended=bool(n and over > 0.1 * n), samples=n,
                   model=model, proof_route=route, proof_bytes=proof_bytes, killed=job.killed,
                   cpu_limit=a.cpu_limit, with_proof=bool(a.proof), label=a.label)
        expected = job.inst.get("status")
        rec["mismatch"] = bool(result in ("SAT", "UNSAT") and expected in ("SAT", "UNSAT") and result != expected)
        with open(self.results, "a") as f:
            f.write(json.dumps(rec) + "\n")
        self.log(f"end {h} {job.inst['name']}: {result} cpu {cpu:.1f} wall {wall:.1f} rss {rec['max_rss_gb']} GB"
                 + (" CONTENDED" if rec["contended"] else "") + (" MISMATCH" if rec["mismatch"] else ""))
        shutil.rmtree(self.dir / "work" / h, ignore_errors=True)
        return rec

    def sample(self, table):
        a = self.a
        mine = {j.proc.pid for j in self.running}
        me = os.getpid()
        other = sum(p for pid, (pgid, p, _) in table.items() if pgid not in mine and pid != me)
        self.last_other = other
        for j in self.running:
            j.others.append(other)
        self.recent = (self.recent + [other])[-4:]
        self.calm = self.calm + 1 if other < a.idle_cpu else 0
        need = max(1, int(a.idle_minutes * 60 / SAMPLE))
        before = self.state
        if self.state in ("waiting", "paused") and self.calm >= need:
            self.state = "running"
        elif self.state == "running" and len(self.recent) == 4 and min(self.recent) > a.busy_cpu:
            self.state = "paused"
            self.calm = 0
        if self.state != before:
            self.log(f"state {before} -> {self.state} (other CPU {other:.0f}%)")
            if self.state != "running":
                self.waited_since = time.time()
        try:
            la = os.getloadavg()[0]
        except OSError:
            la = -1.0
        with open(self.dir / "load.log", "a") as f:
            f.write(f"{stamp()} other_cpu {other:.0f} loadavg1 {la:.1f} running {len(self.running)} state {self.state}\n")

    def run(self):
        a = self.a
        insts = [json.loads(l) for l in open(a.list) if l.strip()]
        if a.only:
            insts = [i for i in insts if i["hash"] in a.only or i["name"] in a.only]
        rng = random.Random(a.seed)
        rng.shuffle(insts)
        # no second runner on the same directory
        rj = self.dir / "running.json"
        if rj.exists():
            try:
                old = json.load(open(rj))
                alive = [p for p in old.get("pids", []) + [old.get("runner")] if p and p != os.getpid() and pid_alive(p)]
                if alive:
                    print(f"processes of an earlier runner are alive: {alive}; not starting", file=sys.stderr)
                    return 3
            except (ValueError, OSError):
                pass
        done = self.load_done()
        queue, deferred = [], []
        for i in insts:
            recs = done.get(i["hash"], [])
            if recs and is_final(recs[-1]):
                continue
            attempt = len([r for r in recs if r["result"] != "MEM_DEFERRED"]) + 1
            job = Job(i, attempt, bool(recs and recs[-1]["result"] == "MEM_DEFERRED"))
            if job.deferred or attempt > 1:
                deferred.append(job)
            else:
                queue.append(job)
        total = len(queue) + len(deferred)
        self.log(f"runner {os.getpid()} starts: {total} instances to run, {len(insts) - total} final already, "
                 f"jobs {a.jobs}, cpu limit {a.cpu_limit}, solver {a.solver}, state {self.state}")
        stopping = []

        def on_term(signum, frame):
            stopping.append(signum)
        signal.signal(signal.SIGTERM, on_term)
        signal.signal(signal.SIGINT, on_term)

        while queue or deferred or self.running:
            if stopping:
                for j in self.running:
                    self.stop(j, "shutdown")
            table = ps_table()
            now = time.time()
            if now - self.last_sample >= SAMPLE:
                self.last_sample = now
                self.sample(table)
            # the running solvers
            total_kb = 0
            for j in list(self.running):
                pid, status, ru = os.wait4(j.proc.pid, os.WNOHANG)
                if pid != 0:
                    self.running.remove(j)
                    rec = self.finish(j, status, ru)
                    if not is_final(rec) and not stopping:
                        nj = Job(j.inst, j.attempt + (0 if rec["result"] == "MEM_DEFERRED" else 1), rec["result"] == "MEM_DEFERRED")
                        if rec["result"] == "MEM_DEFERRED" and j.deferred:
                            # over the total twice, the second time among at most three: give up
                            with open(self.results, "a") as f:
                                rec2 = dict(rec, result="MEMOUT", note="over the total memory twice")
                                f.write(json.dumps(rec2) + "\n")
                        else:
                            deferred.append(nj)
                    continue
                rss = sum(r for p, (pgid, _, r) in table.items() if pgid == j.proc.pid)
                j.max_rss_kb = max(j.max_rss_kb, rss)
                total_kb += rss
                if j.killed:
                    if now - j.kill_time > 15:
                        try:
                            os.killpg(j.proc.pid, signal.SIGKILL)
                        except ProcessLookupError:
                            pass
                    continue
                if rss > a.mem_one_gb * 1e6:
                    self.stop(j, "memory of one")
                elif now - j.t0 > 2 * a.cpu_limit + 600:
                    self.stop(j, "wall clock")
            live = [j for j in self.running if not j.killed]
            if total_kb > a.mem_total_gb * 1e6 and len(live) > 1:
                self.stop(max(live, key=lambda j: j.t0), "memory of all")
            if a.proof and disk_free_gb(self.dir) < a.disk_brake_gb and live:
                big = max(live, key=lambda j: j.proof.stat().st_size if j.proof and j.proof.exists() else 0)
                self.stop(big, "disk")
            # new solvers
            if not stopping and self.state == "running":
                while len(self.running) < a.jobs and queue:
                    self.start(queue.pop(0))
                if not queue:
                    while len(self.running) < min(a.jobs, 3) and deferred:
                        self.start(deferred.pop(0))
            if stopping and not self.running:
                break
            if self.state != "running" and not self.running and now - self.waited_since > a.max_wait_hours * 3600:
                self.log(f"gave up: the machine was not quiet for {a.max_wait_hours} hours")
                json.dump(dict(runner=None, pids=[]), open(rj, "w"))
                (self.dir / "GAVE_UP").write_text(stamp() + "\n")
                return 2
            json.dump(dict(runner=os.getpid(), pids=[j.proc.pid for j in self.running], state=self.state,
                           other_cpu=self.last_other, queue=len(queue), deferred=len(deferred), time=stamp()), open(rj, "w"))
            time.sleep(TICK)
        json.dump(dict(runner=None, pids=[], state="stopped" if stopping else "done", time=stamp()), open(rj, "w"))
        if stopping:
            self.log("runner stopped by a signal")
            return 1
        (self.dir / "DONE").write_text(stamp() + "\n")
        self.log("runner done")
        return 0


def pid_alive(pid):
    try:
        os.kill(pid, 0)
        return True
    except (ProcessLookupError, PermissionError, TypeError):
        return False


def status(a):
    d = Path(a.run_dir)
    recs = {}
    if (d / "results.jsonl").exists():
        for line in open(d / "results.jsonl"):
            if line.strip():
                r = json.loads(line)
                recs.setdefault(r["hash"], []).append(r)
    last = [v[-1] for v in recs.values()]
    count = {}
    for r in last:
        k = r["result"] + (" (to run again)" if not is_final(r) else "")
        count[k] = count.get(k, 0) + 1
    print("results so far:", ", ".join(f"{k} {v}" for k, v in sorted(count.items())) or "none")
    for r in sorted(last, key=lambda r: r["finished"]):
        if r["result"] in ("SAT", "UNSAT", "WRONG_MODEL", "ERROR", "MEMOUT", "UNKNOWN", "DISK"):
            print(f"  {r['result']:11s} {r['cpu_s']:8.1f} s  {r['name'][:50]:50s} known {r.get('status_known')}"
                  + (" CONTENDED" if r.get("contended") else "") + (" MISMATCH" if r.get("mismatch") else ""))
    if (d / "running.json").exists():
        rj = json.load(open(d / "running.json"))
        alive = rj.get("runner") and pid_alive(rj["runner"])
        print(f"runner: {'alive, pid ' + str(rj['runner']) if alive else 'not running'}; state {rj.get('state')}; "
              f"solvers {len(rj.get('pids', []))}; queue {rj.get('queue')}; to run again {rj.get('deferred')}; "
              f"other CPU {rj.get('other_cpu')}; at {rj.get('time')}")
    for name in ("DONE", "GAVE_UP"):
        if (d / name).exists():
            print(name, (d / name).read_text().strip())


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    r = sub.add_parser("run")
    r.add_argument("--list", required=True)
    r.add_argument("--run-dir", required=True)
    r.add_argument("--solver", required=True)
    r.add_argument("--solver-arg", action="append", default=[])
    r.add_argument("--modelcheck")
    r.add_argument("--jobs", type=int, default=10)
    r.add_argument("--cpu-limit", type=float, default=5000.0)
    r.add_argument("--proof", action="store_true", help="give the solver a proof file")
    r.add_argument("--only", action="append", default=[])
    r.add_argument("--wait-idle", action="store_true", help="start nothing before the machine is quiet")
    r.add_argument("--idle-cpu", type=float, default=150.0)
    r.add_argument("--busy-cpu", type=float, default=300.0)
    r.add_argument("--idle-minutes", type=float, default=5.0)
    r.add_argument("--max-wait-hours", type=float, default=72.0)
    r.add_argument("--mem-one-gb", type=float, default=32.0)
    r.add_argument("--mem-total-gb", type=float, default=40.0)
    r.add_argument("--disk-brake-gb", type=float, default=60.0)
    r.add_argument("--seed", type=int, default=2022)
    r.add_argument("--label", default="")
    s = sub.add_parser("status")
    s.add_argument("--run-dir", required=True)
    a = ap.parse_args()
    if a.cmd == "status":
        status(a)
        return 0
    return Runner(a).run()


if __name__ == "__main__":
    sys.exit(main())

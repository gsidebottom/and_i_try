# Time the sim tactic alone (simab: recognition, plan, sweep, certificate; the
# formula's reading excluded) on CPU 1 thread, CPU 10 threads and the GPU.
#
#   python3 bench.py OUT.jsonl ROUNDS NAME,NAME,... CONFIG,CONFIG,...
#
# NAME is a formula BENCH_DIR/cnf/NAME.cnf; certificates go to BENCH_DIR/certs/.
# CONFIG: cpu1, cpu10, gpu (the compiled kernel), gpu_interpreted.  gpu_exit and
# gpu_checks were the variants of the trial build of 6 December, through
# HYDRA_SIM_GPU_VARIANT, which the committed code does not read.  BENCH_SIMAB is
# the simab binary, BENCH_SECS its SIMAB_SECS, BENCH_FIRST_ROUND the first
# round's number.  The records of 6 December are the runs_*.jsonl beside it.
# Rounds interleave the configurations.  Each GPU run gets a fresh salt, so its
# kernel compiles without the system's cache; round 3 adds a run with the
# salt of the run before (the cached compile).  UNSAT runs write their ESIM
# certificates, which must be the same byte for byte.  One JSON line a run.
import json, os, re, subprocess, sys, time
SIMAB = os.environ.get("BENCH_SIMAB", os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "target", "release", "simab"))
D = os.environ.get("BENCH_DIR", os.path.dirname(os.path.abspath(__file__)))
out = open(sys.argv[1], "a")
names = sys.argv[3].split(",")
configs = sys.argv[4].split(",")
rounds = int(sys.argv[2])
secs = os.environ.get("BENCH_SECS", "1200")
work = os.environ.get("BENCH_WORK", "1e12")

def run(name, cfg, rnd, salt):
    env = dict(os.environ, SIMAB_SECS=secs, SIMAB_WORK=work)
    env.pop("SIMAB_GPU", None)
    threads = "1"
    if cfg.startswith("gpu"):
        env["SIMAB_GPU"] = "interpreted" if cfg == "gpu_interpreted" else "compiled"
        env["HYDRA_SIM_GPU_SALT"] = salt
        env["HYDRA_SIM_GPU_VARIANT"] = {"gpu_exit": "exit", "gpu_checks": "checks"}.get(cfg, "plan")
    elif cfg == "cpu10":
        threads = "10"
    cert = f"{D}/certs/{name}.{cfg}.r{rnd}.esim"
    load = os.getloadavg()[0]
    t = time.time()
    p = subprocess.run([SIMAB, "new", f"{D}/cnf/{name}.cnf", threads, cert], env=env, capture_output=True, text=True)
    line = p.stdout.strip()
    r = {"name": name, "cfg": cfg, "round": rnd, "load1": load, "elapsed": time.time() - t, "rc": p.returncode, "line": line,
         "stderr": p.stderr[-2000:]}
    m = re.match(r"new (\S+)", line)
    r["answer"] = m.group(1) if m else "error"
    for k, pat in (("wall", r" wall (\S+)"), ("cpu", r" cpu (\S+)"), ("tested", r"tested (\S+) of"), ("patterns", r"tested \S+ of (\S+)"),
                   ("work", r"work (\S+) of"), ("full_work", r"work \S+ of (\S+)"), ("compile", r"kernel (\S+)s"), ("device", r"device (\S+)s"),
                   ("gpu_s", r", (\S+)s on the GPU"), ("live", r"(\d+) values live"), ("tg", r"(\d+) threads a threadgroup"),
                   ("src_kb", r"source (\d+) KB")):
        mm = re.search(pat, line)
        if mm:
            try:
                r[k] = float(mm.group(1))
            except ValueError:
                pass
    r["cert"] = cert if os.path.exists(cert) else None
    out.write(json.dumps(r) + "\n")
    out.flush()
    print(f"{name:18} {cfg:16} r{rnd} {r['answer']:8} wall {r.get('wall', -1):8.3f} kernel {r.get('compile', 0):6.3f} gpu {r.get('gpu_s', 0):7.3f} load {load:.1f}", flush=True)

os.makedirs(f"{D}/certs", exist_ok=True)
first = int(os.environ.get("BENCH_FIRST_ROUND", "1"))
for rnd in range(first, first + rounds):
    for name in names:
        for cfg in configs:
            salt = f"{time.time_ns()}"
            run(name, cfg, rnd, salt)
            if cfg == "gpu" and rnd == first + rounds - 1:
                run(name, "gpu_cached", rnd, salt)

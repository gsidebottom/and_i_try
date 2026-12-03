#!/usr/bin/env python3
"""The ESIM certificates of a run checked again, one check at a time.

    python3 recheck.py RECORDS OUT [--modes rust-threads,rust,lean] [--limit 3000]
                       [--reference CHECKER] [--only NAME,...] [--repeat N]

RECORDS is the folder of a run's records: its config.json names the
instances, and its certs.jsonl, written by tools/gbd/check_certs.py, the
certificates.  Every ESIM certificate in it is checked in each mode:

  rust-threads  verus/target/release/esim_check_rs --threads 0, the sweep
                on one thread for each processor
  rust          the same checker without options, the sweep on one thread
  rust-threads-keep-order
                as rust-threads, with --keep-order: the inputs stay in the
                certificate's order (not in the default modes)
  lean          proof/.lake/build/bin/esim_check, which runs its 64 tasks
                on every core
  reference     the checker given with --reference, without options: an
                earlier build of the Rust checker, to compare with

One check runs at a time, so on an otherwise idle machine each has the
machine to itself.  The modes run one after the other in the order given,
each over all the certificates, those the run checked fastest first.  OUT
gets one JSON line per check as it ends: wall seconds, the processor
seconds and peak memory of the checker's process, its exit status and its
last output line.  The first line of OUT names the checkers' sha256.
A certificate kept in version 1 of the format is given to the three
checkers of this repository in version 2, rewritten by tools/esim1to2.py,
and to the reference checker as it was kept; the first line of OUT says
how many were rewritten.
--only keeps the certificates of the instances whose names start with one
of the given names.  --repeat N makes the passes of all the modes N times
over, to see how much a check's time varies from run to run; each line
then says which round it is of.  RECORDS/certs.jsonl is read and not
written.  A check over --limit seconds is killed and recorded as such.
Exits 1 unless every check ends with `s VERIFIED UNSAT` and exit status 0.
"""
import argparse
import hashlib
import json
import os
import pathlib
import platform
import subprocess
import sys
import tempfile
import threading
import time

R = pathlib.Path(__file__).resolve().parents[3]
sys.path.insert(0, str(R / 'tools' / 'gbd'))
sys.path.insert(0, str(R / 'tools'))
import duo  # noqa: E402  (find_xz, read_json)
import esim1to2  # noqa: E402  (convert)

RUST = R / 'verus/target/release/esim_check_rs'
LEAN = R / 'proof/.lake/build/bin/esim_check'
MODES = {
    'rust-threads': [str(RUST), '--threads', '0'],
    'rust': [str(RUST)],
    'rust-threads-keep-order': [str(RUST), '--threads', '0', '--keep-order'],
    'lean': [str(LEAN)],
}


def check(cmd, cnf, cert, limit, log):
    """One check: wall s, processor s, peak bytes, exit status, last line."""
    with open(log, 'w') as out:
        t0 = time.time()
        p = subprocess.Popen(cmd + [str(cnf), str(cert)], stdout=out, stderr=subprocess.STDOUT)
        killer = threading.Timer(limit, p.kill)
        killer.start()
        _, status, ru = os.wait4(p.pid, 0)
        wall = time.time() - t0
        killer.cancel()
    p.returncode = os.waitstatus_to_exitcode(status)
    lines = pathlib.Path(log).read_text(errors='replace').strip().splitlines()
    return dict(wall=round(wall, 2), cpu=round(ru.ru_utime + ru.ru_stime, 2), peak_bytes=ru.ru_maxrss,
                rc=p.returncode, last=lines[-1] if lines else '')


def main():
    ap = argparse.ArgumentParser(description=__doc__.split('\n\n')[0])
    ap.add_argument('records')
    ap.add_argument('out')
    ap.add_argument('--modes', default='rust-threads,rust,lean')
    ap.add_argument('--limit', type=int, default=3000, help='seconds per check')
    ap.add_argument('--reference', help='an earlier build of the Rust checker, for the mode reference')
    ap.add_argument('--only', help='names the instances start with, separated by commas')
    ap.add_argument('--repeat', type=int, default=1, help='rounds of all the modes')
    args = ap.parse_args()
    run = pathlib.Path(args.records).resolve()
    modes = args.modes.split(',')
    if args.reference:
        MODES['reference'] = [str(pathlib.Path(args.reference).resolve())]
    assert all(m in MODES for m in modes), modes
    cfg = duo.read_json(run / 'config.json', None)
    rows = [json.loads(l) for l in open(run / 'certs.jsonl')]
    rows = [r for r in rows if r.get('proof_format') == 'esim']
    if args.only:
        rows = [r for r in rows if r['name'].startswith(tuple(args.only.split(',')))]
    rows.sort(key=lambda r: r['check_s'])
    bad = 0
    with tempfile.TemporaryDirectory(prefix='esim-recheck-') as td, open(args.out, 'w') as out:
        def emit(rec):
            out.write(json.dumps(rec) + '\n')
            out.flush()
            print(json.dumps(rec), flush=True)
        cnfs, v2 = {}, {}
        for r in rows:
            xz = duo.find_xz(cfg['records'][r['hash']])
            assert xz is not None and pathlib.Path(r['cert']).exists(), r['name']
            cnfs[r['hash']] = pathlib.Path(td) / (r['hash'] + '.cnf')
            with open(cnfs[r['hash']], 'wb') as f:
                subprocess.run(['xz', '-dc', str(xz)], stdout=f, check=True)
            try:  # a version 1 certificate, in version 2 for the checkers of this repository
                text = esim1to2.convert(pathlib.Path(r['cert']).read_bytes())
                v2[r['hash']] = pathlib.Path(td) / (r['hash'] + '.esim')
                v2[r['hash']].write_bytes(text)
            except ValueError:
                pass
        used = {m: MODES[m][0] for m in modes}
        emit(dict(records=run.name, date=time.strftime('%Y-%m-%d'), machine=platform.machine(),
                  processors=os.cpu_count(), certificates=len(rows), rewritten_from_version_1=len(v2),
                  checkers={m: dict(command=' '.join([pathlib.Path(MODES[m][0]).name] + MODES[m][1:]),
                                    sha256=hashlib.sha256(pathlib.Path(p).read_bytes()).hexdigest())
                            for m, p in used.items()}))
        for rnd in range(1, args.repeat + 1):
            for m in modes:
                for r in rows:
                    cert = r['cert'] if m == 'reference' else v2.get(r['hash'], r['cert'])
                    res = check(MODES[m], cnfs[r['hash']], cert, args.limit, pathlib.Path(td) / 'check.log')
                    ok = res['rc'] == 0 and res['last'] == 's VERIFIED UNSAT'
                    bad += not ok
                    rec = dict(name=r['name'], hash=r['hash'], mode=m, verified=ok, **res)
                    if args.repeat > 1:
                        rec['round'] = rnd
                    emit(rec)
        emit(dict(done=True, checks=args.repeat * len(modes) * len(rows), not_verified=bad))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

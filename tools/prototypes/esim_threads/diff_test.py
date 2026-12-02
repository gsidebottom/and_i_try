#!/usr/bin/env python3
"""The ESIM checker verified with Verus against an earlier build of it, on
every pair of a formula and a certificate in the two example folders.

    python3 diff_test.py REFERENCE_CHECKER

The pairs are all formulas with all certificates of
doc/hydra_star_satsuma_solver_examples and of proof/Esim/examples, so most
of them are a certificate offered for another formula.
verus/target/release/esim_check_rs runs without --threads, with 3 threads
and with 14.  Its last output line and exit status must be those of
REFERENCE_CHECKER, which runs without options.  The reference of the
measurements in doc/hydra_star.md is the checker before it had threads:
`cargo build --release --bins` in verus/ at commit 3914904, sha256
a08e57ff...
"""
import collections, pathlib, subprocess, sys

R = pathlib.Path(__file__).resolve().parents[3]
NEW = R / 'verus/target/release/esim_check_rs'


def run(cmd):
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=300)
    out = (r.stdout + r.stderr).strip().splitlines()
    return r.returncode, out[-1] if out else ''


def main():
    new, ref = str(NEW), str(pathlib.Path(sys.argv[1]).resolve())
    runs = bad = 0
    verdicts = collections.Counter()
    for d in (R / 'doc/hydra_star_satsuma_solver_examples', R / 'proof/Esim/examples'):
        cnfs, certs = sorted(d.glob('*.cnf')), sorted(d.glob('*.esim'))
        for f in cnfs:
            for c in certs:
                want = run([ref, str(f), str(c)])
                verdicts[want[0]] += 1
                for t in (None, 3, 14):
                    got = run([new] + (['--threads', str(t)] if t else []) + [str(f), str(c)])
                    runs += 1
                    if got != want:
                        bad += 1
                        print('DIFFERENT', f.name, c.name, t, want, got)
        print(d.name, len(cnfs), 'formulas,', len(certs), 'certificates')
    print('runs', runs, 'different', bad, '| pairs by exit status of the reference checker:', dict(sorted(verdicts.items())))
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

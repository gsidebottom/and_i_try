#!/usr/bin/env python3
"""Formulas with exactly one model, at a chosen input pattern.

    python3 one_pattern.py REFERENCE_CHECKER

Each formula says o = AND of one literal per input, with the unit clause
(o), so its one model is the pattern that makes every literal true.  The
ESIM certificate offered for it names the inputs, the AND gates and the
unit clause as the check clause: the sweep must reject it at that one
pattern, whichever thread has the pattern's block.  The control ANDs in
the negation of the first literal, so o is never true and the certificate
must verify.  The patterns are the first, the last, those at the ends of
words and of ranges, and random ones; the thread counts 1, 2, 3, 10, 14
and 64, given to verus/target/release/esim_check_rs with --threads.  The
reference checker, run without options, must give the expected verdict
first: the Lean checker proof/.lake/build/bin/esim_check, or an earlier
build of the Rust one.
"""
import pathlib, random, subprocess, sys, tempfile


def make(n, pat, control, stem):
    lits = [(k + 1) if (pat >> k) & 1 else -(k + 1) for k in range(n)]
    if control:
        lits.append(-lits[0])
    clauses, gates, nv = [], [], n
    prev = lits[0]
    for l in lits[1:]:
        nv += 1
        i = len(clauses) + 1
        clauses += [[-nv, prev], [-nv, l], [nv, -prev, -l]]
        gates.append(f'g a {nv} {prev} {l} {i} {i + 1} {i + 2}')
        prev = nv
    clauses.append([prev])
    pathlib.Path(stem + '.cnf').write_text(
        f'p cnf {nv} {len(clauses)}\n' + ''.join(' '.join(map(str, c)) + ' 0\n' for c in clauses))
    pathlib.Path(stem + '.esim').write_text(
        f'esim 1 {nv} {n} 0 {len(gates)} 1\n' + 'i ' + ' '.join(str(k + 1) for k in range(n)) + '\n'
        + '\n'.join(gates) + f'\nt {len(clauses)}\n')


def verdict(checker, args, stem):
    r = subprocess.run([checker] + args + [stem + '.cnf', stem + '.esim'], capture_output=True, text=True, timeout=600)
    return r.returncode, (r.stdout + r.stderr).strip().splitlines()[-1]


def main():
    new = str(pathlib.Path(__file__).resolve().parents[3] / 'verus/target/release/esim_check_rs')
    ref = sys.argv[1]
    random.seed(1)
    runs = bad = 0
    with tempfile.TemporaryDirectory() as tmp:
        for n in (5, 6, 7, 12, 13, 20, 24):
            top = (1 << n) - 1
            pats = sorted(set([0, 1, 63 & top, 64 & top, top, top - 1, top // 2, top // 2 + 1, top // 3, (top // 14) * 9]
                              + [random.randrange(1 << n) for _ in range(6)]))
            cases = [(pat, False, (1, 's NOT VERIFIED')) for pat in pats] + [(top // 3, True, (0, 's VERIFIED UNSAT'))]
            for pat, control, want in cases:
                stem = f'{tmp}/n{n}_p{pat}_{int(control)}'
                make(n, pat, control, stem)
                assert verdict(ref, [], stem) == want, (n, pat, control)
                for t in (1, 2, 3, 10, 14, 64):
                    got = verdict(new, ['--threads', str(t)], stem)
                    runs += 1
                    if got != want:
                        bad += 1
                        print('DIFFERENT', n, pat, control, t, got)
            print(f'{n} inputs: {len(pats)} formulas with one model rejected, the control verified, at every thread count')
    print('runs', runs, 'different', bad)
    sys.exit(1 if bad else 0)


if __name__ == '__main__':
    main()

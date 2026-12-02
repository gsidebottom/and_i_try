#!/usr/bin/env python3
"""Mutation tests of the threaded sweep's proof.

    python3 mutants.py

Each mutant is a copy of verus/src with one place of esim.rs changed so
that some input pattern is no longer swept, or a failed thread no longer
fails the check; verus/ itself is not written to.  Verus must
report an error on each: a mutant that verifies means the theorem does not
depend on the line.  Needs the Verus release verus/build.sh names; set
VERUS to its binary if it is not at the path below.  3 s a mutant.
"""
import os, pathlib, shutil, subprocess, sys, tempfile

VERUS = os.environ.get('VERUS', os.path.expanduser('~/tools/verus/verus-arm64-macos/verus'))
MUTANTS = [
    ('this thread sweeps an empty range',
     "let mut ok = sweep_blocks(f.as_slice(), cv, cr, pr, lo, nblocks);",
     "let mut ok = sweep_blocks(f.as_slice(), cv, cr, pr, nblocks, nblocks);"),
    ('a spawned thread sweeps an empty range',
     "{ sweep_blocks(f2.as_slice(), &cv2, &c2, &p2, lo, hi) },",
     "{ sweep_blocks(f2.as_slice(), &cv2, &c2, &p2, lo, lo) },"),
    ('a thread that ended in a panic counts as passed',
     "            Err(_) => {\n                ok = false;\n            },\n        }\n    }\n    if !ok {",
     "            Err(_) => {},\n        }\n    }\n    if !ok {"),
    ('a thread that answers false counts as passed',
     "                } else {\n                    ok = false;\n                }\n            },\n            Err(_) => {",
     "                } else {\n                }\n            },\n            Err(_) => {"),
    ('a block is skipped between two ranges',
     "        handles.push(h);\n        lo = hi;\n",
     "        handles.push(h);\n        lo = if hi < nblocks { hi + 1 } else { hi };\n"),
    ('a range starts one block late',
     "    let mut bi: u64 = lo;\n",
     "    let mut bi: u64 = if lo < hi { lo + 1 } else { lo };\n"),
    ('the sequential sweep stops one block early',
     "    if !sweep_blocks(f, cv, c, &p, 0, p.nblocks) {",
     "    if !sweep_blocks(f, cv, c, &p, 0, if p.nblocks > 0 { p.nblocks - 1 } else { 0 }) {"),
]


def verus(crate):
    r = subprocess.run([VERUS, 'src/lib.rs', '--crate-type=lib', '--crate-name', 'certcheck', '--no-cheating',
                        '--triggers-mode', 'silent'], cwd=crate, capture_output=True, text=True, timeout=300)
    out = r.stdout + r.stderr
    line = next((l.strip() for l in out.splitlines() if 'verification results' in l), 'no verification results')
    return r.returncode, line


def main():
    src = pathlib.Path(__file__).resolve().parents[3] / 'verus' / 'src'
    base = (src / 'esim.rs').read_text()
    rc, line = verus(src.parent)
    print(f"{'the source as it is':52s} exit {rc}  {line}")
    if rc != 0:
        sys.exit('the unchanged source must verify')
    survived = 0
    with tempfile.TemporaryDirectory() as tmp:
        d = pathlib.Path(tmp)
        shutil.copytree(src, d / 'src')
        for name, a, b in MUTANTS:
            assert base.count(a) == 1, (name, base.count(a))
            (d / 'src' / 'esim.rs').write_text(base.replace(a, b))
            rc, line = verus(d)
            survived += rc == 0
            print(f"{name:52s} exit {rc}  {line}")
    print(f'{len(MUTANTS)} mutants, {survived} verified')
    sys.exit(1 if survived else 0)


if __name__ == '__main__':
    main()

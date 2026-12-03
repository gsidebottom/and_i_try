#!/usr/bin/env python3
"""Mutation tests of the threaded sweep's proof.

    python3 mutants.py

Each mutant is a copy of verus/src with one place of esim.rs changed.  After
a change of the first list some input pattern is no longer swept, or a
thread's record says more than the thread did: Verus must report an error
on each, and a mutant that verifies means the theorem does not depend on
the line.  The changes of the second list make a failed thread go
unnoticed.  They must still verify: a chunk that no record has is swept by
the thread that joins the records, so the answer does not rest on the flags
the threads pass.  verus/ itself is not written to.  Needs the Verus release
verus/build.sh names; set VERUS to its binary if it is not at the path
below.  3 s a mutant.
"""
import os, pathlib, shutil, subprocess, sys, tempfile

VERUS = os.environ.get('VERUS', os.path.expanduser('~/tools/verus/verus-arm64-macos/verus'))
MUTANTS = [
    ('a thread records a chunk it failed on',
     "        } else {\n            ask_stop(sh);\n            bad = true;\n        }\n",
     "        } else {\n            done.set(k, true);\n            ask_stop(sh);\n            bad = true;\n        }\n"),
    ('a thread sweeps an empty range for its chunk',
     "        let lo = b[k];\n        let hi = b[k + 1];\n",
     "        let lo = b[k];\n        let hi = b[k];\n"),
    ('a record is joined without what it says',
     "                    if done1[k] {\n                        all.set(k, true);\n                    }\n",
     "                    all.set(k, true);\n"),
    ('a chunk in no record is not swept',
     "        if !all[k] {\n            let mut s = signals(cv, pr);\n            if !sweep_blocks(f.as_slice(), cv, cr, pr, &mut s, br[k], br[k + 1]) {\n                return false;\n            }\n        }\n",
     ""),
    ('the last chunk is left out',
     "    while k < nchunks\n        invariant\n            k <= nchunks,\n            nchunks == b@.len() - 1,\n",
     "    while k + 1 < nchunks\n        invariant\n            k <= nchunks,\n            nchunks == b@.len() - 1,\n"),
    ('a block is skipped between two chunks',
     "        b.push(hi);\n        lo = hi;\n",
     "        b.push(hi);\n        lo = if hi < nblocks { hi + 1 } else { hi };\n"),
    ('a range starts one block late',
     "    let mut bi: u64 = lo;\n",
     "    let mut bi: u64 = if lo < hi { lo + 1 } else { lo };\n"),
    ('the sequential sweep stops one block early',
     "    if !sweep_blocks(f, cv, c, &p, &mut s, 0, p.nblocks) {",
     "    if !sweep_blocks(f, cv, c, &p, &mut s, 0, if p.nblocks > 0 { p.nblocks - 1 } else { 0 }) {"),
]
# changes that leave the theorem true: Verus must still verify them
HARMLESS = [
    ('a thread that found a pattern is not counted',
     "                if bad1 {\n                    bad = true;\n                }\n",
     ""),
    ('a thread that ended in a panic is not counted',
     "            Err(_) => {\n                bad = true;\n            },\n",
     "            Err(_) => {},\n"),
    ('no thread asks the others to stop',
     "            ask_stop(sh);\n            bad = true;\n",
     "            bad = true;\n"),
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
        broken = 0
        for name, a, b in HARMLESS:
            assert base.count(a) == 1, (name, base.count(a))
            (d / 'src' / 'esim.rs').write_text(base.replace(a, b))
            rc, line = verus(d)
            broken += rc != 0
            print(f"{name:52s} exit {rc}  {line}")
    print(f'{len(MUTANTS)} mutants, {survived} verified; {len(HARMLESS)} harmless changes, {broken} rejected')
    sys.exit(1 if survived or broken else 0)


if __name__ == '__main__':
    main()

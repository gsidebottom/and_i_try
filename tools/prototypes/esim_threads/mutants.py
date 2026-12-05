#!/usr/bin/env python3
"""Mutation tests of the sweep's proof: the threads, the sweep from block
to block, the lists of gates for its steps, the loops for AND and XOR
gates, and the test clauses a row at a time.

    python3 mutants.py

Each mutant is a copy of verus/src with one place of esim.rs changed.  After
a change of the first list some input pattern is no longer swept, a
thread's record says more than the thread did, a block's words are kept
where the block before had other values, a step's list leaves out a gate
that depends on the bit that changed, the loop for a kind of gate
computes another function than the gate's table, or the test clauses mark
a pattern that no false test clause covers: Verus must report an error
on each, and a mutant that verifies means the theorem does not depend on
the line.  The changes of the second list make a failed thread go
unnoticed, or make the sweep evaluate every gate at every block, or take
the blocks in the order of their numbers, or test every gate at every
step, or put a gate in a list that need not be there, or evaluate every
gate from its algebraic normal form, or test only some of the test
clauses.  They must still verify: a chunk that
no record has is swept by the thread that joins the records, so the answer
does not rest on the flags the threads pass, and the sweep from block to
block, its order, its lists and the loops for AND and XOR gates are ways to
do less work, not things the theorem needs, and a test clause left out can
only make the checker reject.  verus/ itself is not written to.  Needs the Verus
release verus/build.sh names; set VERUS to its binary if it is not at the
path below, and ESIM_SRC to a copy of verus/src to test that copy instead.
7 s a mutant.  After a mutant fails in one function, Verus may also report
that `lemma_mix_input` or a loop of `inc_plan`, later in the file, went over
its resource limit; on the source as it is they verify.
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
     "    let mut li: u64 = 0;\n    while li < len\n",
     "    let mut li: u64 = if len > 0 { 1 } else { 0 };\n    while li < len\n"),
    ('the sequential sweep stops one block early',
     "    if !sweep_blocks(f, cv, c, &p, &mut s, 0, p.nblocks) {",
     "    if !sweep_blocks(f, cv, c, &p, &mut s, 0, if p.nblocks > 0 { p.nblocks - 1 } else { 0 }) {"),
    # the sweep from block to block
    ('a gate that depends on a changed bit is skipped',
     "        if dk != 0 {\n",
     "        if dk != 0 && k > 0 {\n"),
    ('an input that changed is not written again',
     "        if dx != 0 {\n",
     "        if dx != 0 && q > 0 {\n"),
    ('the step starts from a block the words do not hold',
     "        prev = bi;\n        li += 1;\n",
     "        li += 1;\n"),
    ("a gate's dependence leaves out an argument",
     "        let m = bdep[g.a] | bdep[g.b] | bdep[g.c] | bdep[g.d];\n",
     "        let m = bdep[g.a] | bdep[g.b] | bdep[g.c];\n"),
    ('an input is said to depend on no bit of the block number',
     "        let m: u64 = if q >= 6 + lw {\n            1u64 << ((q - 6 - lw) as u64)\n        } else {\n            0\n        };\n",
     "        let m: u64 = 0;\n"),
    ('a variable may be the output of two gates',
     "        if def[o] != ng {\n            return (false, def, inpos, bdep);\n        }\n",
     ""),
    ('a gate may read its own output',
     "(da == ng || da < k) && (db == ng || db < k)",
     "(da == ng || da <= k) && (db == ng || db < k)"),
    ("an input may be a gate's output",
     "        if inpos[x] != n || def[x] != ng {\n",
     "        if inpos[x] != n {\n"),
    ('Gray code order where the blocks are no power of two in number',
     "    let g: bool = p.inc && (1u64 << j) == len;\n",
     "    let g: bool = p.inc;\n"),
    ('an order that leaves blocks out',
     "            lo + (li ^ (li >> 1))\n",
     "            lo + (li | (li >> 1))\n"),
    # the lists of gates for the steps
    ('a list leaves out a gate that depends on its bit',
     "            if m & bdep[o] != 0 {\n",
     "            if m & bdep[o] != 0 && k > 0 {\n"),
    ('the lists are built without the last gate',
     "        while k < ng\n            invariant\n                k <= ng,\n                ng == c.gates.len(),\n                gates_pre(*c, nv1),\n",
     "        while k + 1 < ng\n            invariant\n                k <= ng,\n                ng == c.gates.len(),\n                gates_pre(*c, nv1),\n"),
    ('a list is built for another bit than its own',
     "        let m: u64 = 1u64 << (b as u64);\n",
     "        let m: u64 = 1u64 << ((b as u64) / 2);\n"),
    ('the list of one bit is read where several bits changed',
     "    if bit < 64 && (bit as usize) < nl && d == (1u64 << bit) {\n",
     "    if bit < 64 && (bit as usize) < nl {\n"),
    ('the step reads the list of another bit',
     "        let li = &p.lists[bit as usize];\n",
     "        let li = &p.lists[0];\n"),
    ('no gate is evaluated where several bits changed',
     "        block_next_gates(s, c, cv, p, b0, b1);\n",
     ""),
    ('the step leaves out the first gate of its list',
     "        let mut t: usize = 0;\n        while t < ll\n",
     "        let mut t: usize = if ll > 0 { 1 } else { 0 };\n        while t < ll\n"),
    # the loops for AND and XOR gates
    ('the AND loop leaves out the product of the two negations',
     "            let r = ((x ^ gm[2]) & (y ^ gm[1])) ^ (gm[0] ^ (gm[1] & gm[2]));\n",
     "            let r = ((x ^ gm[2]) & (y ^ gm[1])) ^ gm[0];\n"),
    ('a gate with no product of its arguments taken for an AND',
     "        if gm[3] == ones {\n",
     "        if gm[3] == 0 {\n"),
    ('the loop for an XOR of two leaves out the constant',
     "            let r = x ^ y ^ gm[0];\n",
     "            let r = x ^ y;\n"),
    ('a gate with a product of its arguments taken for an XOR',
     "        } else if gm[1] == ones && gm[2] == ones && gm[3] == 0 {\n",
     "        } else if gm[1] == ones && gm[2] == ones {\n"),
    ('the loop for an XOR of three leaves out the third argument',
     "            let r = x ^ y ^ z ^ gm[0];\n",
     "            let r = x ^ y ^ gm[0];\n"),
    # the test clauses a row at a time
    ('a positive literal of a test clause is read as negative',
     "            let neg: u64 = if m > 0 {\n                ones\n            } else {\n                0\n            };\n",
     "            let neg: u64 = if m > 0 {\n                0\n            } else {\n                ones\n            };\n"),
    ('the last literal of a test clause is left out',
     "        while k < c.len()\n            invariant\n                k <= c.len(),\n                1 <= ci <= f.len(),\n                c@ == f@[ci - 1]@,\n                s@.len() == nv1 * wn,\n                1 <= wn <= 128,\n                fm@.len() == wn,\n",
     "        while k + 1 < c.len()\n            invariant\n                k <= c.len(),\n                1 <= ci <= f.len(),\n                c@ == f@[ci - 1]@,\n                s@.len() == nv1 * wn,\n                1 <= wn <= 128,\n                fm@.len() == wn,\n"),
    ('a literal is read from the row of another variable',
     "            let base = x * wn;\n",
     "            let base = 0 * wn;\n"),
    ('the last word of the row is left out of a literal',
     "            while t < wn\n                invariant\n                    t <= wn,\n                    fm@.len() == wn,\n                    f0.len() == wn,\n",
     "            while t + 1 < wn\n                invariant\n                    t <= wn,\n                    fm@.len() == wn,\n                    f0.len() == wn,\n"),
    ('the rows of the test clauses start with every bit set',
     "        af.set(t, 0);\n",
     "        af.set(t, ones);\n"),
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
    ('the sweep never goes from block to block',
     "    Plan { ms, kinds, dirty, wn, nblocks, valid, inc, def, inpos, bdep, lists }\n",
     "    Plan { ms, kinds, dirty, wn, nblocks, valid, inc: false, def, inpos, bdep, lists }\n"),
    ('the blocks in the order of their numbers',
     "    let g: bool = p.inc && (1u64 << j) == len;\n",
     "    let g: bool = false;\n"),
    ('no lists: every step tests every gate',
     "    let lists: Vec<Vec<usize>> = if inc && n >= 6 {\n        gate_lists(c, &bdep, n - 6 - lw, Ghost(nv1 as nat))\n    } else {\n        Vec::new()\n    };\n",
     "    let lists: Vec<Vec<usize>> = Vec::new();\n"),
    ('a list names a gate that does not depend on its bit',
     "            if m & bdep[o] != 0 {\n",
     "            if m & bdep[o] != 0 || k == 0 {\n"),
    ('every gate from its algebraic normal form',
     "    let form = form_exec(kind, &gm);\n",
     "    let form: u8 = 0;\n"),
    ('only the first half of the test clauses are tested',
     "    while q < tests.len()\n        invariant\n            q <= tests.len(),\n            s@.len() == nv1 * wn,\n",
     "    while q < tests.len() / 2\n        invariant\n            q <= tests.len(),\n            s@.len() == nv1 * wn,\n"),
]


def verus(crate):
    r = subprocess.run([VERUS, 'src/lib.rs', '--crate-type=lib', '--crate-name', 'certcheck', '--no-cheating',
                        '--triggers-mode', 'silent'], cwd=crate, capture_output=True, text=True, timeout=300)
    out = r.stdout + r.stderr
    line = next((l.strip() for l in out.splitlines() if 'verification results' in l), 'no verification results')
    return r.returncode, line


def main():
    src = pathlib.Path(os.environ['ESIM_SRC']) if 'ESIM_SRC' in os.environ else pathlib.Path(__file__).resolve().parents[3] / 'verus' / 'src'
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

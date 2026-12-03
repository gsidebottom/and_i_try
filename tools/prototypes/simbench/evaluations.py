#!/usr/bin/env python3
"""Gate evaluations left when a gate is evaluated only at a block where an input it depends on
changed, counted from ESIM certificates.  The block's own inputs are the 6 + lw the most gates
depend on (lw as sim.rs sizes a block), so only the other inputs count.

  bin   blocks in counting order: the gates of the fastest input are evaluated at every block,
        those of the next that are not also the first's at every second, and so on; inputs
        ordered greedily, each the one that adds the fewest gates
  gray  blocks in Gray-code order: one input changes a block, input c at one block in 2^(c+1);
        inputs ordered by their number of dependent gates.  This is what sim.rs does since
        2026-11-30; its own count is a little higher, with the constraints and the first block
        of each run of 1024.
  old   the first estimate of 2026-11-30 (support.py), which took the block's inputs to be the
        fastest ones and so evaluated their gates at every block

  evaluations.py CERT.esim ...
"""
import sys


def pc(x):
    return bin(x).count("1")


def parse(path):
    inputs, gates, nv = [], [], 0
    for line in open(path):
        w = line.split()
        if not w:
            continue
        if w[0] == "esim":
            nv = int(w[2])
        elif w[0] == "i":
            inputs += [int(v) for v in w[1:]]
        elif w[0] == "g":
            nargs = {"u": 4, "4": 4, "t": 3, "3": 3, "x": 2, "b": 1, "a": 2}[w[1]]
            first = 2 if w[1] == "a" else 3
            out = abs(int(w[first]))
            args = [abs(int(v)) for v in w[first + 1:first + 1 + nargs]]
            gates.append((out, args))
    return nv, inputs, gates


def main():
    print(f"{'certificate':34} {'in':>3} {'gates':>6} {'lw':>2} {'m':>2}   {'old':>6} {'bin':>6} {'gray':>6}  D(fastest 4, gray order)")
    for path in sys.argv[1:]:
        nv, inputs, gates = parse(path)
        n, G = len(inputs), len(gates)
        sup = {v: 1 << j for j, v in enumerate(inputs)}
        gsup = []
        for out, args in gates:
            s = 0
            for a in args:
                s |= sup.get(a, 0)
            sup[out] = s
            gsup.append(s)
        lw = 0
        while lw < 10 and (nv << (lw + 4)) <= (1 << 20) and 6 + lw < n:
            lw += 1
        inner = min(6 + lw, n)
        m = n - inner
        dep = [0] * n  # per input, the gates that depend on it, as a bit mask over gates
        for g, s in enumerate(gsup):
            j = 0
            while s:
                if s & 1:
                    dep[j] |= 1 << g
                s >>= 1
                j += 1
        # greedy order for counting order
        left, covered, order, new = set(range(n)), 0, [], []
        while left:
            best = min(left, key=lambda j: (pc(dep[j] & ~covered), j))
            new.append(pc(dep[best] & ~covered))
            covered |= dep[best]
            left.discard(best)
            order.append(best)
        cost_bin = sum(new[k] * 2.0 ** -k for k in range(m))
        # the first estimate: the fastest `inner` inputs are the block's, their gates done every block
        cum = 0
        cost_old = 0.0
        for k in range(n):
            if k < inner:
                cost_old += new[k]
            else:
                cost_old += new[k] * 2.0 ** -(k - inner + 1)
        # Gray order: one input changes a block; fewest dependents fastest
        by_d = sorted(range(n), key=lambda j: (pc(dep[j]), j))
        cost_gray = sum(pc(dep[by_d[c]]) * 2.0 ** -(c + 1) for c in range(m))
        name = path.split("/")[-1][:32]
        print(f"{name:34} {n:3d} {G:6d} {lw:2d} {m:2d}   {cost_old / G:6.3f} {cost_bin / G:6.3f} {cost_gray / G:6.3f}  "
              f"{[pc(dep[j]) for j in by_d[:4]]}")


if __name__ == "__main__":
    main()

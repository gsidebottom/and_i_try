#!/usr/bin/env python3
"""What the gates of an ESIM certificate depend on: figures for three ways to speed the sweep up.

Written on 2026-11-30 before the sweep went from block to block: "the solver's inputs" below
are those of the sweep before that, the first 6 + lw named.  The second way is the one that
was built, with the block's inputs chosen the other way round; evaluations.py counts it.

1. Hoisting.  A gate whose value does not depend on the inputs that vary inside a block is
   the same word on every pattern of the block.  Counts such gates for the solver's choice of
   inputs (the first 6 + lw named) and for a greedy choice of the inputs that vary fastest.
2. Nested evaluation.  With the inputs ordered slowest to fastest, a gate is evaluated once for
   each assignment of the inputs up to the fastest one it depends on.  Gives the cost of that
   relative to evaluating every gate on every pattern, for a greedy order.
3. Live values.  A sweep that keeps values in registers (a compiled kernel) needs as many as are
   live at once: computed and still to be read.  Gives the largest number in the certificate's
   order.

  support.py CERT.esim [LW]
"""
import sys


def parse(path):
    inputs, consts, gates = [], [], []
    for line in open(path):
        w = line.split()
        if not w:
            continue
        if w[0] == "i":
            inputs += [int(v) for v in w[1:]]
        elif w[0] == "k":
            consts.append(abs(int(w[1])))
        elif w[0] == "g":
            nargs = {"u": 4, "4": 4, "t": 3, "3": 3, "x": 2, "b": 1, "a": 2}[w[1]]
            first = 2 if w[1] == "a" else 3
            out = abs(int(w[first]))
            args = [abs(int(v)) for v in w[first + 1:first + 1 + nargs]]
            gates.append((w[1], out, args))
    return inputs, consts, gates


def main():
    inputs, consts, gates = parse(sys.argv[1])
    lw = int(sys.argv[2]) if len(sys.argv) > 2 else 5
    n, G = len(inputs), len(gates)
    sup = {v: 1 << j for j, v in enumerate(inputs)}
    for v in consts:
        sup.setdefault(v, 0)
    gsup = []
    for _, out, args in gates:
        s = 0
        for a in args:
            s |= sup.get(a, 0)
        sup[out] = s
        gsup.append(s)
    sizes = sorted(bin(s).count("1") for s in gsup)
    print(f"{n} inputs, {G} gates; inputs a gate depends on: median {sizes[G // 2]}, "
          f"at most 8: {sum(1 for x in sizes if x <= 8)}, all {n}: {sum(1 for x in sizes if x == n)}")

    # 1. gates that are constant inside a block of 6 + lw inputs
    f = min(6 + lw, n)
    cur = (1 << f) - 1  # the solver's choice: the first 6 + lw inputs named
    dep_cur = sum(1 for s in gsup if s & cur)
    fast, dep = 0, 0
    order = []  # greedy: fastest first, each the input that adds the fewest dependent gates
    counts = []
    left = set(range(n))
    while left:
        best = min(left, key=lambda j: sum(1 for s in gsup if s & (fast | 1 << j)))
        fast |= 1 << best
        left.discard(best)
        order.append(best)
        counts.append(sum(1 for s in gsup if s & fast))
    dep_greedy = counts[f - 1]
    w = 1 << lw
    for name, d in (("the solver's inputs", dep_cur), ("a greedy choice", dep_greedy)):
        work = (d * w + (G - d)) / (G * w)
        print(f"block of {f} inputs, {name}: {d} of {G} gates vary in a block, {G - d} are constant; "
              f"work with the constant ones done once a block: {work:.3f} of now")

    # 2. nested evaluation in the greedy order: a gate whose fastest input is the k-th fastest
    # (k from 0) is evaluated 2^(n - k) times
    cost = 0.0
    prev = 0
    for k, c in enumerate(counts):
        cost += (c - prev) * 2.0 ** (-k)
        prev = c
    print(f"nested evaluation, greedy order: {cost / G:.3f} of evaluating every gate on every pattern; "
          f"gates depending on the fastest 1, 2, 4, 8 inputs: {[counts[k - 1] for k in (1, 2, 4, 8) if k <= n]}")

    # 3. live values in the certificate's order
    last = {}
    for i, (_, out, args) in enumerate(gates):
        for a in args:
            last[a] = i
    live, peak = set(), 0
    outs = {out for _, out, _ in gates}
    for i, (_, out, args) in enumerate(gates):
        live.add(out)
        peak = max(peak, len(live))
        for a in args:
            if a in outs and last.get(a) == i:
                live.discard(a)
        if out not in last:
            live.discard(out)
    print(f"live gate outputs at once, certificate order: at most {peak}")


if __name__ == "__main__":
    main()

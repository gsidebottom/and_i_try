#!/usr/bin/env python3
"""The share of the solver's samples in hashing, in the hash tables and in the allocator.

usage: profile_report.py NAME=SAMPLE.txt [NAME=SAMPLE.txt ...] [--top N]

Reads the section "Sort by top of stack" of each file that profile.sh wrote: the function a
thread was in, with the number of samples. The samples of the solver's main thread up to its
exit are the run; a thread that waits (in the kernel) is left out.

- hasher: the standard hasher's own functions (SipHash-1-3, `core::hash`, `hash_one`).
- table: the hash table's functions (`hashbrown`, `HashMap`, `HashSet`): finding a slot, growing.
  A hasher or a table function that the compiler put inside its caller is counted with the
  caller, so both shares are lower bounds.
- allocator: malloc, free and realloc of the system, and every other function of its library
  (libsystem_malloc.dylib).
- copy: memmove and memset.
- the rest by the module of the solver that the function is in.
"""
import collections
import re
import sys

WAITING = re.compile(r"__psynch|mach_msg|__semwait|kevent|__workq_kernreturn|__ulock_wait|_pthread_cond_wait|__read_nocancel|read$|start_wqthread")
KINDS = [
    ("hasher", re.compile(r"sip|hash_one|core\.\.hash|core::hash|Hasher|make_hash|fxhash", re.I)),
    ("table", re.compile(r"hashbrown|HashMap|HashSet|RawTable", re.I)),
    ("allocator", re.compile(r"malloc|free|realloc|calloc|xzm_|nanov2|szone|mvm_|madvise|__bzero|_rjem|rust_alloc|rust_dealloc|rust_realloc")),
    ("copy", re.compile(r"memmove|memcpy|memset|bzero")),
]
MODULE = re.compile(r"and_i_try(?:::|\.\.)([A-Za-z_0-9]+(?:(?:::|\.\.)(?:sim|linmod|linmod_pbp|linp|sim_gpu|profile)\b)?)")


def leaves(path):
    """(function, binary, samples) of the section sorted by top of stack."""
    rows, inside = [], False
    for line in open(path, errors="replace"):
        if line.startswith("Sort by top of stack"):
            inside = True
            continue
        if inside:
            m = re.match(r"\s+(.+?)\s+\(in ([^)]+)\)\s+(\d+)\s*$", line)
            if m:
                rows.append((m.group(1), m.group(2), int(m.group(3))))
            elif line.strip() == "" and rows:
                break
    return rows


def kind(function, binary):
    if binary == "libsystem_malloc.dylib":
        return "allocator"
    for name, pattern in KINDS:
        if pattern.search(function):
            return name
    m = MODULE.search(function)
    if m:
        return "solver: " + m.group(1).replace("..", "::")
    return "other: " + binary


def main():
    args = sys.argv[1:]
    top = 0
    if "--top" in args:
        i = args.index("--top")
        top = int(args[i + 1])
        del args[i:i + 2]
    for arg in args:
        name, path = arg.split("=", 1)
        rows = [(f, b, n) for f, b, n in leaves(path) if not WAITING.search(f)]
        total = sum(n for _, _, n in rows)
        by_kind = collections.Counter()
        for f, b, n in rows:
            by_kind[kind(f, b)] += n
        print(f"{name}: {total} samples of a running thread")
        for k, n in by_kind.most_common():
            if n * 200 >= total or k in ("hasher", "table"):
                print(f"    {100 * n / total:5.1f}%  {k}")
        for f, b, n in sorted(rows, key=lambda r: -r[2])[:top]:
            print(f"      {100 * n / total:5.1f}%  {f[:110]}  ({b})")


if __name__ == "__main__":
    main()

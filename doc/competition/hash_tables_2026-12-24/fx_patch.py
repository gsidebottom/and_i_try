#!/usr/bin/env python3
"""Measurement only: make a copy of the sources hash with FxHash in place of the standard hasher.

usage: fx_patch.py COPY_DIR [EXCLUDED_FILE ...]

COPY_DIR is a copy of the repository (`git archive HEAD | tar -x -C COPY_DIR`), never the
repository itself. In its library and in src/bin/sat.rs every `HashMap` and `HashSet` of
std::collections becomes the same table with the hasher of the `fxhash` crate, version 0.2.1,
which Cargo.lock already holds as a dependency of a dependency:

- `fxhash = "0.2.1"` joins [dependencies], and src/lib.rs gets a module `fxmap` with the two types;
- the imports and the full paths of the two types point to that module;
- `HashMap::new()` and `HashSet::new()`, which exist for the standard hasher only, become
  `::default()`, and `HashMap::with_capacity(n)` becomes `with_capacity_and_hasher`.

A file named after COPY_DIR, relative to src, is left as it is: one that hands its tables to
another crate. The binaries other than `sat` are not rewritten and need not build.
"""
import os
import re
import sys

TYPES = ("HashMap", "HashSet")


def rewrite(text, crate):
    def grouped(m):
        names = [n.strip() for n in m.group(1).split(",") if n.strip()]
        ours = [n for n in names if n in TYPES]
        rest = [n for n in names if n not in TYPES]
        out = []
        if rest:
            out.append("use std::collections::{" + ", ".join(rest) + "};")
        if ours:
            out.append("use " + crate + "::fxmap::{" + ", ".join(ours) + "};")
        return " ".join(out)

    text = re.sub(r"use std::collections::\{([^}]*)\};", grouped, text)
    text = re.sub(r"std::collections::(HashMap|HashSet)\b", crate + r"::fxmap::\1", text)
    text = re.sub(r"\b(HashMap|HashSet)::new\(\)", r"\1::default()", text)
    text = re.sub(r"\b(HashMap|HashSet)::with_capacity\(([^()]*(?:\([^()]*\))?[^()]*)\)",
                  r"\1::with_capacity_and_hasher(\2, Default::default())", text)
    return text


def main():
    copy, excluded = sys.argv[1], set(sys.argv[2:])
    src = os.path.join(copy, "src")
    assert os.path.exists(os.path.join(copy, "Cargo.toml")) and not os.path.exists(os.path.join(copy, ".git")), \
        "COPY_DIR must be a copy made with git archive, not a repository"
    changed = 0
    for folder, _, files in os.walk(src):
        for name in sorted(files):
            path = os.path.join(folder, name)
            rel = os.path.relpath(path, src)
            if not name.endswith(".rs") or rel in excluded or (rel.startswith("bin" + os.sep) and rel != os.path.join("bin", "sat.rs")):
                continue
            old = open(path).read()
            new = rewrite(old, "and_i_try" if rel.startswith("bin" + os.sep) else "crate")
            if new != old:
                open(path, "w").write(new)
                changed += 1
    lib = os.path.join(src, "lib.rs")
    text = open(lib).read()
    if "pub mod fxmap" not in text:
        text += ("\n/// Measurement only: the hash tables of the library with the hasher of `fxhash`.\n"
                 "pub mod fxmap {\n    pub use fxhash::FxHashMap as HashMap;\n    pub use fxhash::FxHashSet as HashSet;\n}\n")
        open(lib, "w").write(text)
    toml = os.path.join(copy, "Cargo.toml")
    text = open(toml).read()
    if "\nfxhash" not in text:
        assert text.count("[dependencies]\n") == 1
        open(toml, "w").write(text.replace("[dependencies]\n", "[dependencies]\nfxhash = \"0.2.1\"\n"))
    print(f"{changed} files rewritten; excluded: {sorted(excluded) or 'none'}")


if __name__ == "__main__":
    main()

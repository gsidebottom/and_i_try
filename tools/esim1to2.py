#!/usr/bin/env python3
"""An ESIM certificate of version 1 rewritten as version 2.

    tools/esim1to2.py IN OUT

Version 2 of the format, of 2 December 2026, names a gate given by its
truth table by the number of its arguments: `g 3` where version 1 wrote
`g t`, and `g 4` where it wrote `g u`.  Its header starts `esim 2`.
Nothing else differs, so the rewriting changes the header's second word
and the second word of those gate lines, and copies every other byte.
The solver wrote version 1 until that day, and the certificates kept from
its runs are version 1.  Exits 1, and writes nothing, when IN does not
start with a version 1 header.  `-` is standard input or output.
"""
import re
import sys

HEAD = re.compile(rb'^(\s*esim\s+)1(\s)')
GATE = re.compile(rb'^(\s*g\s+)([tu])(\s)')
FORM = {b't': b'3', b'u': b'4'}


def convert(data: bytes) -> bytes:
    """The certificate `data` in version 2; ValueError when it is not version 1."""
    out, seen_head = [], False
    for line in data.splitlines(keepends=True):
        body = line.lstrip()
        if not seen_head and body.strip() and not body.startswith(b'c'):
            if not HEAD.match(line):
                raise ValueError('the first line is not a version 1 header, `esim 1 ...`')
            line = HEAD.sub(rb'\g<1>2\2', line)
            seen_head = True
        elif seen_head:
            line = GATE.sub(lambda m: m.group(1) + FORM[m.group(2)] + m.group(3), line)
        out.append(line)
    if not seen_head:
        raise ValueError('no header')
    return b''.join(out)


def main() -> None:
    if len(sys.argv) != 3:
        sys.exit(__doc__.split('\n\n')[1])
    src, dst = sys.argv[1], sys.argv[2]
    data = sys.stdin.buffer.read() if src == '-' else open(src, 'rb').read()
    try:
        new = convert(data)
    except ValueError as e:
        print(f'{src}: {e}', file=sys.stderr)
        sys.exit(1)
    if dst == '-':
        sys.stdout.buffer.write(new)
    else:
        with open(dst, 'wb') as f:
            f.write(new)


if __name__ == '__main__':
    main()

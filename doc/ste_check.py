#!/usr/bin/env python3
"""The countable rules of Simplified Technical English (ASD-STE100) on a LaTeX report.

    python3 doc/ste_check.py REPORT.tex [-v]
    python3 doc/ste_check.py BEFORE.tex AFTER.tex [-v]

With one file it counts, in the prose, the sentences of more than 25 words
and the paragraphs of more than 6 sentences: the limits of STE for
descriptive text.  -v lists them.  The count is a heuristic.  A colon and a
run-in heading such as "Sweep." each count as the end of a sentence, text in
parentheses is not counted, and a \texttt or \path item, a formula and a
reference or citation each count as one word.  The bibliography is not
prose.  So a paragraph listed with 7 sentences can have 6.

With two files it also compares what an editing pass must keep: the
numbers, the \texttt, \path, \ref, \label and \emph items and the inline
formulas of the two files, as multisets; the preamble; and the blocks that
are not prose (tikzpicture, tabular, verbatim, displayed formulas, the
bibliography) byte for byte.  The pass of 3 December 2026 over hydra_star_satsuma_solver.tex was
checked with it.

It does not check words against the STE dictionary, the active voice or the
verb forms.
"""
import re, sys, collections
def load(p):
    return open(p).read()
def strip_comments(t):
    return re.sub(r'(?<!\\)%.*', '', t)
ENVS = ('tikzpicture', 'tabular', 'verbatim', 'lstlisting', 'Verbatim', 'equation', 'align', 'align*', 'equation*', 'thebibliography')
def blocks(t):
    out = []
    for env in ENVS:
        out += [(m.start(), m.group(0)) for m in re.finditer(r'\\begin\{' + re.escape(env) + r'\}.*?\\end\{' + re.escape(env) + r'\}', t, re.S)]
    out += [(m.start(), m.group(0)) for m in re.finditer(r'\\\[.*?\\\]', t, re.S)]
    return [b for _, b in sorted(out)]
def items(t):
    c = collections.Counter()
    for pat, tag in ((r'\\texttt\{((?:[^{}]|\{[^{}]*\})*)\}', 'tt'), (r'\\path\{([^{}]*)\}', 'path'), (r'\\ref\{([^{}]*)\}', 'ref'),
                     (r'\\label\{([^{}]*)\}', 'label'), (r'\\cite\w*(?:\[[^\]]*\])?\{([^{}]*)\}', 'cite'), (r'(?<![\\$])\$([^$]+)\$', 'math'),
                     (r'\\includegraphics(?:\[[^\]]*\])?\{([^{}]*)\}', 'graphics'), (r'\\url\{([^{}]*)\}', 'url'), (r'\\emph\{([^{}]*)\}', 'emph')):
        for m in re.finditer(pat, t):
            c[(tag, re.sub(r'\s+', ' ', m.group(1)).strip())] += 1
    return c
def numbers(t):
    t = re.sub(r'\\(?:texttt|path|ref|label|cite\w*|url)\{(?:[^{}]|\{[^{}]*\})*\}', ' ', t)
    t = t.replace('{,}', ',').replace('\\,', ' ')
    c = collections.Counter()
    for m in re.finditer(r'(?<![A-Za-z_\\])\d[\d,]*(?:\.\d+)?', t):
        c[m.group(0).rstrip(',')] += 1
    return c
def prose(t):
    body = t[t.index('\\begin{document}'):] if '\\begin{document}' in t else t
    for b in blocks(body):
        body = body.replace(b, ' ')
    body = re.sub(r'\\begin\{figure\}.*?\\end\{figure\}', lambda m: ' '.join(re.findall(r'\\caption\{((?:[^{}]|\{(?:[^{}]|\{[^{}]*\})*\})*)\}', m.group(0), re.S)) + '\n\n', body, flags=re.S)
    body = re.sub(r'\\(?:texttt|path)\{(?:[^{}]|\{[^{}]*\})*\}', 'CODE', body)
    body = re.sub(r'\\S\\ref\{[^{}]*\}|Figure~\\ref\{[^{}]*\}|Table~\\ref\{[^{}]*\}|\\ref\{[^{}]*\}', 'REF', body)
    body = re.sub(r'\\cite\w*(?:\[[^\]]*\])?\{[^{}]*\}', 'REF', body)
    body = re.sub(r'(?<![\\$])\$[^$]+\$', 'MATH', body)
    body = re.sub(r'\\(?:section|subsection|subsubsection|paragraph)\*?\{[^{}]*\}', '\n\n', body)
    body = re.sub(r'\\(?:label|vspace|hspace|setlength|includegraphics|addlinespace|cmidrule)(?:\[[^\]]*\])?(?:\{[^{}]*\})*', ' ', body)
    body = re.sub(r'\\item\b', '\n\n', body)
    body = re.sub(r'\\(?:begin|end)\{[^{}]*\}(?:\[[^\]]*\])?(?:\{[^{}]*\})?', '\n\n', body)
    body = re.sub(r'\\(?:hs|sats|hcs)\b(?:\{\})?', 'SOLVER', body)
    body = re.sub(r'\\(?:emph|textbf|textit)\b', '', body)
    body = body.replace('\\,', ' ').replace('~', ' ').replace('{,}', ',').replace('\\%', '%').replace('\\_', '_').replace('\\&', '&')
    body = re.sub(r'\\[a-zA-Z]+\*?', ' ', body)
    body = body.replace('{', '').replace('}', '')
    return body
def sentences(par):
    par = re.sub(r'\s+', ' ', par).strip()
    if not par:
        return []
    parts = re.split(r'(?<=[.?!])\s+|(?<=:)\s+', par)
    return [p for p in parts if re.search(r'[A-Za-z]', p)]
def words(s):
    s = re.sub(r'\([^()]*\)', ' ', s)          # text in parentheses is counted as a sentence of its own
    return [w for w in re.split(r'[\s/]+', s) if re.search(r'[A-Za-z0-9]', w)]
files = [a for a in sys.argv[1:] if not a.startswith('-')]
before, after = strip_comments(load(files[0])), strip_comments(load(files[-1]))
two = len(files) == 2
if two:
    ok = True
    def no_blocks(t):
        for b in blocks(t):
            t = t.replace(b, ' ')
        return t
    for name, f in (('items', lambda t: items(no_blocks(t))), ('numbers', numbers)):
        a, b = f(before), f(after)
        if name == 'numbers':
            print('   numbers in AFTER that BEFORE does not have at all:', sorted(set(b) - set(a)))
        lost, new = a - b, b - a
        if lost or new:
            ok = False
            print(f'== {name}: lost {sum(lost.values())}, new {sum(new.values())}')
            for k, v in sorted(lost.items(), key=str)[:60]:
                print('   lost', v, k)
            for k, v in sorted(new.items(), key=str)[:60]:
                print('   new ', v, k)
        else:
            print(f'== {name}: the same ({sum(a.values())})')
    pre_a, pre_b = before[:before.index('\\begin{document}')], after[:after.index('\\begin{document}')]
    squeeze = lambda t: re.sub(r'\n\s*\n+', '\n', t)
    print('== preamble:', 'the same' if squeeze(pre_a) == squeeze(pre_b) else 'DIFFERENT')
    ba, bb = blocks(before), blocks(after)
    same = ba == bb
    print(f'== blocks that are not prose: {len(ba)} before, {len(bb)} after,', 'the same' if same else 'DIFFERENT')
    if not same:
        ok = False
        import difflib
        for i, (x, y) in enumerate(zip(ba, bb)):
            if x != y:
                print('   different block', i, x[:60].replace('\n', ' '))
                for d in difflib.unified_diff(x.split('\n'), y.split('\n'), lineterm='', n=0):
                    if d[:1] in '+-' and d[:3] not in ('+++', '---'):
                        print('      ' + d[:170])
limit = 25
paras = [p for p in re.split(r'\n\s*\n', prose(after)) if p.strip()]
long_s, long_p, total = [], [], 0
for p in paras:
    ss = sentences(p)
    total += len(ss)
    if len(ss) > 6:
        long_p.append((len(ss), ss[0][:70]))
    for s in ss:
        n = len(words(s))
        if n > limit:
            long_s.append((n, s))
print(f'== prose: {len(paras)} paragraphs, {total} sentences; over {limit} words: {len(long_s)}; paragraphs over 6 sentences: {len(long_p)}')
if '-v' in sys.argv:
    for n, s in sorted(long_s, reverse=True):
        print(f'   {n:3} words: {s[:150]}')
    for n, s in sorted(long_p, reverse=True):
        print(f'   {n:3} sentences: {s}')

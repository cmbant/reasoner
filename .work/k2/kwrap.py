"""In-place kind generalisation of ONE declaration in a Lean file.

usage: kwrap.py FILE NAME AFTER [--no-wrap] [--star-args "a b c"]
  NAME   : declaration name in FILE (theorem/lemma)
  AFTER  : name of the explicit binder after which `(kind : StripKernelChoice)` is inserted
           ('FIRST' = before the first explicit binder)
Effects: header renamed NAMEK, kind binder inserted, `(ε = 1 ∨ ε = -1)` -> `(kindEps kind ε)` in the
declaration (header and body); a star wrapper NAME with the ORIGINAL header is appended after the
declaration, its body `NAMEK StripKernelChoice.star <explicit binders>` (kind inserted in place).
Proof-body call sites are NOT rewritten: fix them by hand after compilation.
"""
import re, sys

SIGN = '(ε = 1 ∨ ε = -1)'
TOP = re.compile(r'^(theorem |lemma |noncomputable |/--|/-!|private |@\[|end |section|namespace |open |#|set_option|attribute |def |abbrev |instance |class |structure |variable |universe |omit |include |public |@\[expose\])')

def find_decl(lines, name):
    pat = re.compile(r'^(private |noncomputable |protected )*(theorem|lemma|def|abbrev) ' + re.escape(name) + r'( |$|\n|\{|\()')
    idx = [i for i, l in enumerate(lines) if pat.match(l)]
    if len(idx) != 1:
        raise SystemExit(f'decl {name}: found {len(idx)} occurrences')
    s = idx[0]
    e = s + 1
    while e < len(lines) and not TOP.match(lines[e]):
        e += 1
    # do not swallow trailing blank lines
    while e > s and lines[e-1].strip() == '':
        e -= 1
    return s, e

def explicit_binders(header):
    """names of explicit (round-bracket) binders in the header, in order, skipping the name and the statement after the first top-level ':' following binders."""
    names = []
    i = header.index(' ') if False else 0
    # position after the declaration name
    m = re.search(r'(theorem|lemma|def|abbrev) (\S+)', header)
    i = m.end()
    depth = 0
    while True:
        while i < len(header) and header[i] in ' \n\t': i += 1
        if i >= len(header) or header[i] not in '({[⦃':
            break
        op = header[i]
        cl = {'(': ')', '{': '}', '[': ']', '⦃': '⦄'}[op]
        j = i; d = 0
        while j < len(header):
            if header[j] in '({[⦃': d += 1
            elif header[j] in ')}]⦄':
                d -= 1
                if d == 0: break
            j += 1
        content = header[i+1:j]
        if op == '(':
            names += content.split(' : ')[0].split()
        i = j + 1
    return names

def main():
    path, name, after = sys.argv[1], sys.argv[2], sys.argv[3]
    no_wrap = '--no-wrap' in sys.argv
    lines = open(path).read().split('\n')
    s, e = find_decl(lines, name)
    block = lines[s:e]
    text = '\n'.join(block)
    # original header: up to the first ':= by' or ':=' at line level after the name
    m = re.search(r':=', text)
    hdr_end = m.start()
    header = text[:hdr_end].rstrip()
    body = text[hdr_end:]
    # ---- K version
    k = text
    k = re.sub(r'^((?:private |noncomputable |protected )*)(theorem|lemma|def|abbrev) ' + re.escape(name) + r'(?=[\s{(\[⦃]|$)',
               lambda mm: f'{mm.group(1)}{mm.group(2)} {name}K', k, count=1, flags=re.M)
    # insert kind binder
    if after == 'NAMEEND':
        at = k.index(name+'K') + len(name+'K')
        k = k[:at] + ' (kind : StripKernelChoice)' + k[at:]
    elif after == 'FIRST':
        pos = re.search(r'\(', k[k.index(name+'K'):])
        ins_at = k.index(name+'K') + pos.start()
        k = k[:ins_at] + '(kind : StripKernelChoice) ' + k[ins_at:]
    else:
        pat = re.compile(r'\(' + re.escape(after) + r' : ')
        mm = pat.search(k)
        if not mm: raise SystemExit('binder not found: ' + after)
        # find closing paren of that binder
        i = mm.start(); d = 0; j = i
        while True:
            if k[j] == '(': d += 1
            elif k[j] == ')':
                d -= 1
                if d == 0: break
            j += 1
        k = k[:j+1] + ' (kind : StripKernelChoice)' + k[j+1:]
    k = k.replace(SIGN, '(kindEps kind ε)')
    k = re.sub(r'(?<![\w.])' + re.escape(name) + r'(?![\w])', name + 'K', k.replace(name + 'K', '\x00'), count=0).replace('\x00', name + 'K')
    # the replacement above may double-rename: normalise
    k = k.replace(name + 'KK', name + 'K')
    # ---- wrapper
    if not no_wrap:
        # original header with explicit binders passed positionally
        names = explicit_binders(header)
        args = []
        for nm in names:
            args.append(nm)
        # insert StripKernelChoice.star at the same position as kind was inserted
        if after in ('FIRST', 'NAMEEND'):
            pos_args = ['StripKernelChoice.star'] + args
        else:
            idx = names.index(after) + 1 if after in names else len(names)
            pos_args = args[:idx] + ['StripKernelChoice.star'] + args[idx:]
        wrapper = ('/-- The star case of `' + name + 'K`: the original statement, with `kind = StripKernelChoice.star`. -/\n'
                   + header + '\n  := ' + name + 'K ' + ' '.join(pos_args))
        new_block = k.rstrip('\n') + '\n\n' + wrapper + '\n'
    else:
        new_block = k.rstrip('\n') + '\n'
    lines[s:e] = new_block.split('\n')
    open(path, 'w').write('\n'.join(lines))
    print('ok', name, 'lines', e - s, '->', len(new_block.split('\n')))

main()

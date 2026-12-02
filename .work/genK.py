"""Generalise named declarations over `kind` in place, keep the star name as a wrapper.

usage: genK.py FILE SPEC   where SPEC maps name -> wrapper-args (space separated, explicit binders in order)
The K block is the original text with StripKernelChoice.star -> kind, fctDcompAt -> fctDcompAtK kind,
and calls to other K-generalised names get the `kind` argument. The wrapper keeps the original header verbatim.
"""
import re, sys, json

path, spec_path = sys.argv[1], sys.argv[2]
spec = json.load(open(spec_path))  # {name: "args"}
lines = open(path).read().split('\n')

TOP = re.compile(r'^(lemma |theorem |noncomputable |/--|/-!|private |@\[|end |section|namespace |open |#|set_option|attribute |def |abbrev |instance )')

def find_block(name):
    start = None
    for i, l in enumerate(lines):
        if re.match(r'^(lemma|theorem) ' + re.escape(name) + r'[ \n]', l + ' '):
            start = i
            break
    if start is None:
        raise SystemExit(f'not found {name}')
    end = start + 1
    while end < len(lines) and not TOP.match(lines[end]):
        end += 1
    # back off trailing blank lines
    while end > start and lines[end - 1].strip() == '':
        end -= 1
    return start, end

names = list(spec.keys())
# helper names inside K-blocks that become K-calls with kind
kcalls = names

def transform(block_text, name):
    t = block_text
    t = t.replace('StripKernelChoice.star', 'kind')
    t = re.sub(r'unfold fctDcompAt(?![_A-Za-z])', 'unfold fctDcompAtK', t)
    t = re.sub(r'\bfctDcompAt\b(?!_|K)', 'fctDcompAtK kind', t)
    for n in kcalls:
        # calls: `n ` followed by an argument; avoid the header of n itself
        t = re.sub(r'(?<![A-Za-z_.])' + re.escape(n) + r'(?=[ \n)])', n + 'K kind', t)
    # header rename
    t = re.sub(r'^(lemma|theorem) ' + re.escape(name) + r'(?=[ \n])',
               lambda m: m.group(1) + ' ' + name + 'K (kind : StripKernelChoice)', t, count=1, flags=re.M)
    return t

# process blocks from the bottom so indices stay valid
blocks = sorted([(find_block(n), n) for n in names], reverse=True)
new_lines = list(lines)
wrappers = []
for (start, end), name in blocks:
    orig = '\n'.join(new_lines[start:end])
    # the statement header kept verbatim for the wrapper: up to and including the first ':= by' line
    k = transform(orig, name)
    # wrapper: original header text (before the proof) with `:= by` and a one-line proof
    m = re.search(r':= by\s*$', orig, flags=re.M)
    hdr = orig[:m.start()] if m else orig
    args = spec[name]
    wrapper = hdr + ':= by\n  exact ' + name + 'K StripKernelChoice.star ' + args
    new_lines[start:end] = (k + '\n\n' + wrapper).split('\n')
open(path, 'w').write('\n'.join(new_lines))
print('ok', [n for _, n in blocks])

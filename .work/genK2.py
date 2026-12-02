"""One-pass in-place generalisation over `kind`. usage: genK2.py FILE SPEC.json
For each name N in SPEC (wrapper args string):
  - the block of N is rewritten: star -> kind, fctDcompAt -> fctDcompAtK kind, every K-name M from SPEC used inside
    a block becomes `MK kind`, and fctThetaD_vAlpha_eq (if in extra) becomes `fctThetaD_vAlpha_eqK kind`.
  - the block header becomes `lemma NK (kind : StripKernelChoice) ...`
  - a star wrapper with the ORIGINAL header is appended: `:= by exact NK StripKernelChoice.star <args>`
"""
import re, sys, json
path, spec_path = sys.argv[1], sys.argv[2]
spec = json.load(open(spec_path))
extra = json.load(open(sys.argv[3])) if len(sys.argv) > 3 else []  # call-only renames (e.g. fctThetaD_vAlpha_eq)
lines = open(path).read().split('\n')
TOP = re.compile(r'^(lemma |theorem |noncomputable |/--|/-!|private |@\[|end |section|namespace |open |#|set_option|attribute |def |abbrev |instance )')

def find_block(name):
    for i, l in enumerate(lines):
        if re.match(r'^(lemma|theorem) ' + re.escape(name) + r'( |\n|$)', l):
            start = i; break
    else:
        raise SystemExit('not found ' + name)
    end = start + 1
    while end < len(lines) and not TOP.match(lines[end]):
        end += 1
    while end > start and lines[end - 1].strip() == '':
        end -= 1
    return start, end

def transform(text, name):
    t = text.replace('StripKernelChoice.star', 'kind')
    t = re.sub(r'unfold fctDcompAt(?![_A-Za-z])', 'unfold fctDcompAtK', t)
    t = re.sub(r'(?<![A-Za-z_.])fctDcompAt(?![A-Za-z_0-9])', 'fctDcompAtK kind', t)
    for m in spec:
        t = re.sub(r'(?<![A-Za-z_.])' + re.escape(m) + r'(?![A-Za-z_0-9])', m + 'K kind', t)
    for m in extra:
        t = re.sub(r'(?<![A-Za-z_.])' + re.escape(m) + r'(?![A-Za-z_0-9])', m + 'K kind', t)
    # header: `lemma NK kind ` -> `lemma NK (kind : StripKernelChoice) `
    t = re.sub(r'^((?:lemma|theorem) ' + re.escape(name) + r'K) kind ', r'\1 (kind : StripKernelChoice) ', t, count=1, flags=re.M)
    return t

todo = [(find_block(n), n) for n in list(spec)]
todo.sort(reverse=True)
for (start, end), name in todo:
    orig = '\n'.join(lines[start:end])
    k = transform(orig, name)
    if name in spec:
        m = re.search(r':= by\s*$', orig, flags=re.M)
        hdr = orig[:m.start()]
        wrapper = hdr + ':= by\n  exact ' + name + 'K StripKernelChoice.star ' + spec[name]
        lines[start:end] = (k + '\n\n' + wrapper).split('\n')
    else:
        lines[start:end] = k.split('\n')
open(path, 'w').write('\n'.join(lines))
print('ok', [n for _, n in todo])

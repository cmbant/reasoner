"""In-place generalisation over `kind` for lemmas/defs, with star wrappers.

usage: genK3.py FILE SPEC.json
SPEC: {NAME: {"args": "explicit args for the wrapper", "inst": bool, "kind_def": bool}}
  - NAME is a lemma/theorem/def in FILE; its block becomes NAMEK (kind : StripKernelChoice) ...
  - inst: add [KernelHBounds kind ε] after the first binder group;
  - the star wrapper keeps the original header and calls NAMEK StripKernelChoice.star <args>.
Call renames applied in every K block (names -> NAMEK kind):
  every name in SPEC, plus CALLS (a JSON list of names whose K version is NAMEK).
Textual rewrites in K blocks: StripKernelChoice.star -> kind; ctHG ε -> ctHGk kind ε; H-interface facts; fctDcompAt -> fctDcompAtK kind.
"""
import re, sys, json
path, spec_path = sys.argv[1], sys.argv[2]
cfg = json.load(open(spec_path))
spec = cfg['names']
CALLS = cfg.get('calls', [])
lines = open(path).read().split('\n')
TOP = re.compile(r'^(lemma |theorem |noncomputable |/--|/-!|private |@\[|end |section|namespace |open |#|set_option|attribute |def |abbrev |instance |class |structure )')
HDR = r'^(lemma|theorem|noncomputable def|def) '

def find_block(name):
    for i, l in enumerate(lines):
        if re.match(HDR + re.escape(name) + r'( |\n|$)', l):
            start = i; break
    else:
        raise SystemExit('not found ' + name)
    end = start + 1
    while end < len(lines) and not TOP.match(lines[end]):
        end += 1
    while end > start and lines[end - 1].strip() == '':
        end -= 1
    return start, end

def add_instance(header_first_line):
    # insert [KernelHBounds kind ε] after the first closed binder group following (kind : StripKernelChoice)
    s = header_first_line
    i = s.index('(kind : StripKernelChoice)') + len('(kind : StripKernelChoice)')
    depth = 0; j = None
    for k in range(i, len(s)):
        if s[k] in '({[⦃':
            depth += 1
        elif s[k] in ')}]⦄':
            depth -= 1
            if depth == 0:
                j = k + 1; break
    if j is None:
        raise SystemExit('no binder group on header line: ' + s)
    return s[:j] + ' [KernelHBounds kind ε]' + s[j:]

def transform(text, name, inst):
    t = text
    t = t.replace('unfold fctWarpIntegrand fctWarpA', 'unfold fctWarpIntegrandK fctWarpAK')
    t = t.replace('StripKernelChoice.star', 'kind')
    t = t.replace('ctHG_continuousOn ε', 'KernelHBounds.cont (kind := kind) (ε := ε)')
    t = t.replace('obtain ⟨Cn, _, hCn_nn, _, hHG_near⟩ := ctHG_imag_near_bounds ε',
                  'obtain ⟨Cn, hCn_nn, hHG_near⟩ := KernelHBounds.imag_near (kind := kind) (ε := ε)')
    t = t.replace('obtain ⟨Khg, hKhg_nn, hHG_far⟩ := ctHG_far ε',
                  'obtain ⟨Khg, hKhg_nn, hHG_far⟩ := KernelHBounds.far (kind := kind) (ε := ε)')
    t = t.replace('(hHG_near τ hτ_pos (hle1.trans (by norm_num))).1', '(hHG_near τ hτ_pos (hle1.trans (by norm_num)))')
    t = re.sub(r'\bctHG ε\b', 'ctHGk kind ε', t)
    t = re.sub(r'unfold fctDcompAt(?![_A-Za-z])', 'unfold fctDcompAtK', t)
    t = re.sub(r'(?<![A-Za-z_.])fctDcompAt(?![A-Za-z_0-9])', 'fctDcompAtK kind', t)
    for m in list(spec) + CALLS:
        t = re.sub(r'(?<![A-Za-z_.])' + re.escape(m) + r'(?![A-Za-z_0-9])', m + 'K kind', t)
    t = re.sub(r'unfold (\w+)K kind', r'unfold \1K', t)
    # header
    t = re.sub(r'^((?:lemma|theorem|noncomputable def|def) ' + re.escape(name) + r'K) kind ',
               r'\1 (kind : StripKernelChoice) ', t, count=1, flags=re.M)
    if inst:
        first = t.split('\n', 1)
        first[0] = add_instance(first[0])
        t = '\n'.join(first)
    return t

todo = sorted([(find_block(n), n) for n in spec], reverse=True)
for (start, end), name in todo:
    orig = '\n'.join(lines[start:end])
    cfgn = spec[name]
    inst = cfgn.get('inst', False)
    k = transform(orig, name, inst)
    if orig.startswith('noncomputable def') or orig.startswith('def '):
        p = orig.index(':=')
        hdr = orig[:p + 2]
    else:
        m0 = re.search(r':= by\s*$', orig, flags=re.M)
        hdr = orig[:m0.start()] if m0 else orig[:orig.index(':=')]
    if orig.startswith('noncomputable def') or orig.startswith('def '):
        wrapper = hdr + '\n  ' + name + 'K StripKernelChoice.star ' + cfgn['args']
    else:
        wrapper = hdr + ':= by\n  exact ' + name + 'K StripKernelChoice.star ' + cfgn['args']
    if cfgn.get('copy'):
        lines[start:end] = (orig + '\n\n' + k).split('\n')
        continue
    lines[start:end] = (k + '\n\n' + wrapper).split('\n')
open(path, 'w').write('\n'.join(lines))
print('ok', [n for _, n in todo])

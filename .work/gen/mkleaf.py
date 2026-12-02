"""Move star-dependent declarations of a module into a kind-generic leaf module.

spec (json): module (file stem in SignUncertainty), leaf (new file stem), seeds [names],
  exclude [names], renames {star: K-name} (extra), needs_inst [star names whose K twin takes
  [KernelBandFacts kind]], extra_imports [module stems for the leaf].
Reads the git HEAD version of the module (src path given as `src`).
Writes: <root>/<leaf>.lean (K leaf: D generalised + H kind-free helpers moved raw) and
<root>/<module>.lean (thin module: wrappers for D, moved helpers removed, public import of leaf).
"""
import re, sys, json, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kgen as G
G.DECL_RE = re.compile(r'^(?:private |noncomputable |protected )*(theorem|lemma|def|abbrev|structure|class|instance) (\w+)')
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'

def main():
    spec = json.load(open(sys.argv[1]))
    lines = open(spec['src']).read().split('\n')
    ns = [i for i, x in enumerate(lines) if x.startswith('namespace ')][0]
    endl = [i for i, x in enumerate(lines) if x.startswith('end FormalResearch')][-1]
    pre = lines[:ns + 1]; body = lines[ns + 1:endl]
    blocks = G.split_blocks(body)
    first = blocks[0][0]
    prefix = body[:first]
    info = []
    for s, e, n, kw, i0 in blocks:
        code, guards = G.strip_guards(body[s:e])
        info.append(dict(name=n, kw=kw, code=code, guards=guards, text='\n'.join(code)))
    names = [b['name'] for b in info]
    nameset = set(names)
    renames = dict(G.auto_renames(ROOT), **spec.get('renames', {}))
    rename_keys = set(renames)
    needs = set(spec.get('needs_inst', []))
    excl = set(spec.get('exclude', []))
    seeds = set(spec.get('seeds', []))
    # references to other blocks of this module (word match)
    def refs(b):
        return {n for n in nameset if n != b['name'] and re.search(r'(?<![\w.])' + re.escape(n) + r'(?!\w)', b['text'])}
    def root_hit(b):
        t = b['text']
        if 'StripKernelChoice.star' in t or re.search(r'concretePhi(Tilde|Lambda)\b', t):
            return True
        for k in rename_keys:
            if re.search(r'(?<![\w.])' + re.escape(k) + r'(?!\w)', t):
                return True
        return False
    byname = {b['name']: b for b in info}
    D = set(seeds); H = set()
    while True:
        changed = False
        # upward: any block referring to a generalised block must itself be generalised
        for b in list(H):
            if refs(byname[b]) & D:
                D.add(b); H.discard(b); changed = True
        # downward: references of generalised / helper blocks
        for d in list(D) + list(H):
            for r in refs(byname[d]):
                if r in D or r in H or r in excl: continue
                if root_hit(byname[r]) or r in seeds:
                    D.add(r); changed = True
                else:
                    H.add(r); changed = True
        if not changed: break
    for n in D:
        if byname[n]['kw'] in ('class', 'instance'):
            raise SystemExit(f'{n} is a {byname[n]["kw"]}: handle manually')
    # needs-instance closure
    NEED = {n for n in D if any(re.search(r'(?<![\w.])' + re.escape(m) + r'(?!\w)', byname[n]['text']) for m in needs)}
    changed = True
    while changed:
        changed = False
        for n in D:
            if n not in NEED and refs(byname[n]) & NEED:
                NEED.add(n); changed = True
    # generalise D
    G.cfg_disj_fix = spec.get('disj_fix', False)
    dep = D
    def fix(t):
        t = re.sub(r'\((\w+) : ε = 1 ∨ ε = -1\)', r'(\1 : kindEps kind ε)', t)
        t = re.sub(r'\(ε = 1 ∨ ε = -1\) →', 'kindEps kind ε →', t)
        t = t.replace('rcases hε with rfl | rfl', 'rcases kindEps_disj kind hε with rfl | rfl')
        t = re.sub(r'FctWarpChartData K4', 'FctWarpChartDataK kind K4', t)
        t = t.replace(' (concretePhiTildeK_star_funK kind)', '')
        return t
    K_blocks = {}; S_blocks = {}
    for b in info:
        n = b['name']
        if n in D:
            kt = G.kify(b['text'], dep, renames, inst=(n in NEED))
            kt = fix(kt)
            K_blocks[n] = kt.rstrip('\n') + '\n'
            explicit = G.binders_of_header(b['text'])
            if b['kw'] == 'structure':
                hdr = b['text'].split(' where')[0].rstrip()
                hdr = re.sub(r'^((?:private |noncomputable |protected )*)structure ', r'\1abbrev ', hdr)
                hdr = re.sub(r'\s*:\s*Prop\s*$', ' : Prop', hdr)
                S_blocks[n] = hdr + ' :=\n  ' + n + 'K .star ' + ' '.join(explicit) + '\n'
            else:
                S_blocks[n] = G.wrapper(b['text'], n, None, explicit)
        elif n in H:
            t = re.sub(r'(?m)^private ', '', b['text'])
            K_blocks[n] = t.rstrip('\n') + '\n'
    # leaf file
    leaf = spec['leaf']; module = spec['module']
    mi = max(i for i, x in enumerate(pre) if x.startswith('public import') or x == 'module')
    extra = [f'public import FormalResearch.SignUncertainty.{m}' for m in spec.get('extra_imports', [])]
    leaf_pre = pre[:mi + 1] + extra + pre[mi + 1:]
    leaf_text = leaf_pre + prefix
    order = [b['name'] for b in info if b['name'] in D or b['name'] in H]
    for n in order:
        leaf_text += [K_blocks[n].rstrip('\n'), '']
    fixes = spec.get('fixes', [])
    leaf_joined = '\n'.join(leaf_text)
    for old, new in fixes:
        if leaf_joined.count(old) < 1:
            raise SystemExit('fix not applied: ' + old[:60])
        leaf_joined = leaf_joined.replace(old, new)
    leaf_text = leaf_joined.split('\n')
    leaf_text += ['end FormalResearch.SignUncertainty', '']
    open(os.path.join(ROOT, leaf + '.lean'), 'w').write('\n'.join(leaf_text))
    # module file
    mod_pre = pre[:mi + 1] + [f'public import FormalResearch.SignUncertainty.{leaf}'] + pre[mi + 1:]
    mod_text = mod_pre + prefix
    for b in info:
        n = b['name']
        if n in D and b['kw'] in ('def', 'abbrev'):
            mod_text += b['code'] + b['guards'] + ['']
        elif n in D:
            mod_text += [S_blocks[n].rstrip('\n'), '']
            if b['guards']: mod_text += b['guards'] + ['']
        elif n in H:
            if b['guards']: mod_text += b['guards'] + ['']
        else:
            mod_text += b['code'] + b['guards']
            mod_text += ['']
    mod_text += ['end FormalResearch.SignUncertainty', '']
    open(os.path.join(ROOT, module + '.lean'), 'w').write('\n'.join(mod_text))
    print('D:', sorted(D)); print('H:', sorted(H)); print('NEED:', sorted(NEED))

if __name__ == '__main__':
    main()

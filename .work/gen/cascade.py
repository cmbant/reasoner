"""Cross-module cascade: star-only declarations a target needs that lack a kind-indexed twin.
usage: cascade.py TARGET [TARGET...]   (prints counts and the list, by module)"""
import re, sys, os, glob, collections
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
DECL = re.compile(r'^(?:private |noncomputable |protected )*(theorem|lemma|def|abbrev|structure) (\w+)', re.M)
decls = {}   # name -> dict(file, text, kind)
for f in glob.glob(ROOT + '/*.lean'):
    t = open(f).read()
    starts = [(m.start(), m.group(2)) for m in DECL.finditer(t)]
    for k, (s, n) in enumerate(starts):
        e = starts[k + 1][0] if k + 1 < len(starts) else len(t)
        txt = t[s:e]
        # strip guard lines
        txt = re.sub(r'/-- info:.*?#print axioms \w+', '', txt, flags=re.S)
        if n in decls:
            continue  # first definition wins (duplicates are rare)
        decls[n] = dict(file=os.path.basename(f)[:-5], text=txt,
                        kdef=bool(re.search(r'\(kind : StripKernelChoice\)', txt[:400])))
# K twins: name+'K' with explicit kind binder
hasK = {n for n in decls if n + 'K' in decls and decls[n + 'K']['kdef']}
TOK = re.compile(r'(?<![\w.])([A-Za-z_][\w\']*)')
refs_cache = {}
def refs(n):
    if n not in refs_cache:
        toks = set(TOK.findall(decls[n]['text']))
        refs_cache[n] = (toks & set(decls)) - {n}
    return refs_cache[n]
def cone(targets):
    seen = set(targets); st = list(targets)
    while st:
        n = st.pop()
        for r in refs(n):
            if r not in seen:
                seen.add(r); st.append(r)
    return seen
SONNET = re.compile(r'^(FctWarpMac|CtMorse|CtJetCalc|FctHhat|FctSplitting|FctCauchy|FctLeftEdgeBound|FctCEPair)')
def available(n):
    return decls[n]['kdef'] or (n + 'K') in hasK
def needs_set(C):
    # kind-dependent: star literal, or refers to a name that has a K twin (kind-dependent by construction), or to a needy name
    need = set()
    for n in C:
        if available(n): continue
        t = decls[n]['text']
        if 'StripKernelChoice.star' in t:
            need.add(n)
    changed = True
    while changed:
        changed = False
        for n in C:
            if n in need or available(n): continue
            if any((r in hasK) or (r in need) or (decls[r]['kdef']) for r in refs(n) if r in C):
                need.add(n); changed = True
    return need
if __name__ == '__main__':
    tg = sys.argv[1:]
    C = cone(tg)
    need = needs_set(C)
    missing = sorted(n for n in need if not available(n) and not n.endswith('K'))
    sonnet = [n for n in missing if SONNET.match(decls[n]['file'])]
    mine = [n for n in missing if not SONNET.match(decls[n]['file'])]
    print(f'SONNET-owned missing: {len(sonnet)}; mine: {len(mine)}')
    missing = mine
    byfile = collections.defaultdict(list)
    for n in missing:
        byfile[decls[n]['file']].append(n)
    print(f'cone {len(C)}; kind-dependent without K twin: {len(missing)}')
    for f in sorted(byfile, key=lambda f: -len(byfile[f])):
        print(f'  {f} ({len(byfile[f])}): ' + ' '.join(byfile[f]))

"""Kind-dependent star declarations that must be converted for a seed (no kind-indexed twin yet).
A name X is kind-dependent if a kind-binder declaration XK exists. A star decl D (no kind binder,
no twin DK) needs conversion if its text mentions a kind-dependent name or a needing decl, and
D is in the dependency closure of the seeds.  usage: needs_k.py SEED[,SEED...]"""
import re, sys, glob, os
sys.path.insert(0, os.path.dirname(__file__))
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
DECL = re.compile(r'^(?:private |noncomputable |protected |@\[[^\]]*\] )*(theorem|lemma|def|abbrev|structure|instance) +([^\s:({\[]+)')
STOP = re.compile(r'^(/--|/-!|theorem |lemma |private |noncomputable |protected |def |abbrev |structure |instance |#|set_option |end |section|namespace|open |variable|@\[|attribute|-/)')
decls = {}
for f in sorted(glob.glob(os.path.join(ROOT, '*.lean'))):
    lines = open(f, encoding='utf-8').read().split('\n')
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if m:
            name = m.group(2); j = i + 1
            while j < len(lines) and not STOP.match(lines[j]): j += 1
            text = '\n'.join(lines[i:j]); hdr = text.split(':=')[0]
            kb = '(kind : StripKernelChoice)' in hdr or '(kind :' in hdr
            decls.setdefault(name, dict(file=os.path.basename(f)[:-5], text=text, kind=kb, n=j - i))
            i = j
        else: i += 1
KD = {n for n, d in decls.items() if d['kind'] and n.endswith('K') and n[:-1] in decls and not decls[n[:-1]]['kind']}
KD = {n[:-1] for n in KD}  # star names with a K twin
def mentions(text, names):
    return [w for w in set(re.findall(r"(?<![\w.])([A-Za-z_][\w']*)(?!\w)", text)) if w in names]
seeds = [s for s in sys.argv[1].split(',') if s]
# closure over the dependency graph (star-only decls), then keep those that touch KD
dep = set(); todo = list(seeds)
while todo:
    n = todo.pop()
    if n in dep or n not in decls: continue
    dep.add(n)
    if decls[n]['kind']: continue
    for w in mentions(decls[n]['text'], decls):
        if w != n and w not in dep and not decls[w]['kind']: todo.append(w)
need = set(); changed = True
while changed:
    changed = False
    for n in dep:
        d = decls[n]
        if n in need or d['kind'] or n in KD: continue
        if mentions(d['text'], KD | need) and n not in seeds or (n in seeds and mentions(d['text'], KD | need)):
            if n not in KD: need.add(n); changed = True
        if n in seeds and n not in need and not n.endswith("_star"): need.add(n); changed = True
for n in sorted(need, key=lambda x: (decls[x]['file'], x)):
    print(f"{decls[n]['file']}: {n} ({decls[n]['n']} lines)")
print('needs:', len(need), 'lines:', sum(decls[n]['n'] for n in need))

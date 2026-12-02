"""List star-only declarations (no `kind` binder) transitively used by seed declarations.
usage: closure_k.py SEED[,SEED...] [--files]  (files under FormalResearch/SignUncertainty)
Output: topological-ish list (name file lines) of star-only decls, leaves first."""
import re, sys, glob, os
ROOT = '/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
DECL = re.compile(r'^(?:private |noncomputable |protected |@\[[^\]]*\] )*(theorem|lemma|def|abbrev|structure|instance) +([^\s:({\[]+)')
STOP = re.compile(r'^(/--|/-!|theorem |lemma |private |noncomputable |protected |def |abbrev |structure |instance |#|set_option |end |section|namespace|open |variable|@\[|attribute|-/)')
decls = {}   # name -> dict(file, text, kind_bound)
for f in sorted(glob.glob(os.path.join(ROOT, '*.lean'))):
    lines = open(f, encoding='utf-8').read().split('\n')
    i = 0
    while i < len(lines):
        m = DECL.match(lines[i])
        if m:
            name = m.group(2)
            j = i + 1
            while j < len(lines) and not STOP.match(lines[j]):
                j += 1
            text = '\n'.join(lines[i:j])
            hdr = text.split(':=')[0]
            kb = '(kind : StripKernelChoice)' in hdr or '(kind :' in hdr
            if name not in decls:
                decls[name] = dict(file=os.path.basename(f)[:-5], text=text, kind=kb, n=j - i)
            i = j
        else:
            i += 1
seeds = [s for s in sys.argv[1].split(',') if s]
seen = {}
todo = list(seeds)
while todo:
    n = todo.pop()
    if n in seen or n not in decls:
        continue
    d = decls[n]
    seen[n] = d
    if d['kind']:
        continue
    for m in re.finditer(r'(?<![\w.])([A-Za-z_][\w\']*)(?!\w)', d['text']):
        w = m.group(1)
        if w in decls and w != n and not decls[w]['kind'] and w not in seen:
            todo.append(w)
star_only = [(k, v['file'], v['n']) for k, v in seen.items() if not v['kind']]
print('star-only decls in closure:', len(star_only), 'lines:', sum(x[2] for x in star_only))
files = {}
for k, f, n in star_only:
    files.setdefault(f, []).append(k)
for f in sorted(files):
    print(f + ': ' + ', '.join(files[f]))

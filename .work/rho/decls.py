import re,sys
for f in sys.argv[1:]:
    s=open(f).read()
    names=[m.group(1) for m in re.finditer(r'^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev|instance) +([^\s:({\[]+)', s, re.M)]
    print(f, len(names)); print(" ".join(names))

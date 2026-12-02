import re,glob,json,os
os.chdir('/home/user/scratch/lane-as1/FormalResearch/SignUncertainty')
inst=set()
for f in glob.glob('*K.lean'):
    t=open(f).read()
    parts=re.split(r'(?m)^(?=(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) )',t)
    for p in parts:
        m=re.match(r'(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) (\w+)',p)
        if not m: continue
        if '[KernelBandFacts kind]' in p.split(':=')[0] and m.group(1).endswith('K'):
            inst.add(m.group(1)[:-1])
json.dump(sorted(inst),open('/home/user/scratch/lane-as1/.work/gen/needs_all.json','w'))
print(len(inst),'win_zero_a1_err' in inst)

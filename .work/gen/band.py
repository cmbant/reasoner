"""Driver: generalise one module into <Leaf>.lean (kind-generic) + thin <Module>.lean.
usage: band.py MODULE LEAF [--seeds a,b] [--extra M1,M2] [--fixes fixes.json] [--renames r.json]
Source is the git HEAD version of MODULE. Prints D/H, and the compile errors of the leaf."""
import json, subprocess, sys, os, argparse
W = '/home/user/scratch/lane-as1'
ap = argparse.ArgumentParser()
ap.add_argument('module'); ap.add_argument('leaf')
ap.add_argument('--seeds', default=''); ap.add_argument('--extra', default='')
ap.add_argument('--fixes', default=''); ap.add_argument('--renames', default='')
ap.add_argument('--exclude', default='')
a = ap.parse_args()
src = f'{W}/.work/gen/{a.module}.HEAD.lean'
subprocess.run(['git', '-C', W, 'show', f'HEAD:FormalResearch/SignUncertainty/{a.module}.lean'],
               stdout=open(src, 'w'), check=True)
spec = dict(src=src, module=a.module, leaf=a.leaf,
            seeds=[x for x in a.seeds.split(',') if x], exclude=[x for x in a.exclude.split(',') if x],
            renames=json.load(open(a.renames)) if a.renames else {},
            needs_inst=json.load(open(f'{W}/.work/gen/needs_all.json')),
            extra_imports=[x for x in a.extra.split(',') if x],
            fixes=json.load(open(a.fixes)) if a.fixes else [])
sp = f'{W}/.work/gen/spec_{a.module}.json'
json.dump(spec, open(sp, 'w'), indent=1)
r = subprocess.run(['python3', f'{W}/.work/gen/mkleaf.py', sp], capture_output=True, text=True)
print(r.stdout, r.stderr[-2000:])

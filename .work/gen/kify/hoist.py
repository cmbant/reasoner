"""Hoist kind-zero definitions into FctWarpZeroDefs (leaf below FctWarpZero). Blocks found by def line; each must occur once."""
import re
D='/home/user/scratch/lane-as1/FormalResearch/SignUncertainty/'
def read(f): return open(D+f,encoding='utf-8').read().split('\n')
def extract(lines, name):
    pat=re.compile(r'^(noncomputable )?def '+re.escape(name)+r'[ (:]')
    idx=[i for i,l in enumerate(lines) if pat.match(l)]
    assert len(idx)==1,(name,idx)
    i=idx[0]; j=i
    if j>0 and lines[j-1].rstrip().endswith('-/'):
        t=j-1
        while t>=0 and not lines[t].startswith('/--'): t-=1
        assert t>=0 and all(lines[x].strip()!='' for x in range(t,j)),(name,'doc')
        j=t
    k=i
    while k+1<len(lines) and lines[k+1].strip()!='': k+=1
    block=lines[j:k+1]
    new=lines[:j]+lines[k+1:]
    # drop a doubled blank line left behind
    if j<len(new) and j>0 and new[j-1].strip()=='' and new[j].strip()=='': del new[j]
    return block,new
names={'FctWarpZero.lean':['fctXi1','FctWarpClass'],
       'FctWarpZeroK.lean':['fctWarpAK','fctWarpIntegrandK','fctWarpIK','FctWarpZeroK','FctWarpSolveStmtK'],
       'FctWarpPairKDefs.lean':['fctWarpPairK','fctWarpT1K','fctWarpL1K','fctWarpAlphaK']}
blocks=[]; files={}
for f,ns in names.items():
    lines=read(f)
    for n in ns:
        b,lines=extract(lines,n); blocks.append((n,b))
    files[f]=lines
order=['fctXi1','FctWarpClass','fctWarpAK','fctWarpIntegrandK','fctWarpIK','FctWarpZeroK','FctWarpSolveStmtK','fctWarpPairK','fctWarpT1K','fctWarpL1K','fctWarpAlphaK']
bd=dict(blocks)
hdr='''/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import FormalResearch.SignUncertainty.FctDcomp
public import FormalResearch.SignUncertainty.FctPhiKillCore
public import FormalResearch.SignUncertainty.FctMainHankelDefs
public import FormalResearch.CohnElkies.MellinKernel
public import FormalResearch.SignUncertainty.FctKernelCE
public import FormalResearch.SignUncertainty.FctKindEps

/-!
# Kind-indexed zero-solve definitions (kind-free leaf below `FctWarpZero`)

`fctXi1`, `FctWarpClass`, the kind-indexed amplitude, integrand and `I`, `FctWarpZeroK`, `FctWarpSolveStmtK`, and the chosen
zero pair `fctWarpPairK`, `fctWarpT1K`, `fctWarpL1K`, `fctWarpAlphaK`.  Moved here from `FctWarpZero`, `FctWarpZeroK` and
`FctWarpPairKDefs` so that the star zero solve (`FctWarpZero`) can state its kind-indexed form in the same tree.
The star bridges stay in their modules.  Class: definitions only.
-/
@[expose] public section

open Set Filter Topology MeasureTheory
open scoped Real
open FormalResearch.CohnElkies FormalResearch.SignUncertainty.CtOuter FormalResearch.SignUncertainty.FctCompD

namespace FormalResearch.SignUncertainty

'''
body='\n'.join('\n'.join(bd[n]).rstrip()+'\n' for n in order)
out=hdr+body+'\nend FormalResearch.SignUncertainty\n'
open(D+'FctWarpZeroDefs.lean','w',encoding='utf-8').write(out)
for f,lines in files.items():
    s='\n'.join(lines)
    if f=='FctWarpZero.lean':
        s=s.replace('public import FormalResearch.SignUncertainty.FctMainHankelDefs\n','public import FormalResearch.SignUncertainty.FctMainHankelDefs\npublic import FormalResearch.SignUncertainty.FctWarpZeroDefs\n',1)
    if f=='FctWarpZeroK.lean':
        s=s.replace('public import FormalResearch.SignUncertainty.FctWarpZero\n','public import FormalResearch.SignUncertainty.FctWarpZero\npublic import FormalResearch.SignUncertainty.FctWarpZeroDefs\n',1)
    if f=='FctWarpPairKDefs.lean':
        s=s.replace('public import FormalResearch.SignUncertainty.FctWarpZero\n','public import FormalResearch.SignUncertainty.FctWarpZero\npublic import FormalResearch.SignUncertainty.FctWarpZeroDefs\n',1)
    open(D+f,'w',encoding='utf-8').write(s)
print('ok', [n for n,_ in blocks])

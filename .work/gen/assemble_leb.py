import subprocess
base='/home/user/scratch/lane-as1/.work/gen/'
W='/home/user/scratch/lane-as1/FormalResearch/SignUncertainty/FctLeftEdgeBound.lean'
out=open(base+'piece_head.lean').read()+open(base+'piece_lem.lean').read()+open(base+'FctLeftEdgeBoundK.body.lean').read()+'\n'+open(base+'piece_tail.lean').read()
open(W,'w').write(out)
print('written', out.count('theorem fctPhiC_left_edge_boundK'), out.count('theorem abs_fctWarpL1_leK'))

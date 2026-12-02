import re,sys,os
root='/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'
def imps(m):
    p=os.path.join(root,m+'.lean')
    if not os.path.exists(p): return []
    return [x.split('.')[-1] for x in re.findall(r'^public import (FormalResearch\.SignUncertainty\.\w+)',open(p).read(),re.M)]
def clos(m,seen=None):
    seen=set() if seen is None else seen
    for d in imps(m):
        if d not in seen:
            seen.add(d); clos(d,seen)
    return seen
if __name__=='__main__':
    m=sys.argv[1]
    if len(sys.argv)>2 and sys.argv[2]=='rev':
        # modules that (transitively) import m
        allm=[f[:-5] for f in os.listdir(root) if f.endswith('.lean')]
        print(sorted(x for x in allm if m in clos(x)))
    else:
        print(sorted(clos(m)))

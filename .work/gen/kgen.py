"""Kind-generic generator: splits a star module body into declarations, generalises the
kind-dependent ones (adds `kind` and renames to NAMEK), and writes star wrappers.

usage: kgen.py SRC OUT_K OUT_STAR  --seeds ... --imports ... --extra_seed ...
"""
import re, sys

DECL_RE = re.compile(r'^(?:private |noncomputable |protected )*(theorem|lemma|def|abbrev) (\w+)')

def split_blocks(lines):
    """Return list of (start,end,name,kind) for declarations; docstrings attach to the following decl."""
    starts=[]
    for i,x in enumerate(lines):
        m=DECL_RE.match(x)
        if m: starts.append((i,m.group(2),m.group(1)))
    out=[]
    for k,(i,n,kw) in enumerate(starts):
        j = starts[k+1][0] if k+1<len(starts) else len(lines)
        # pull preceding docstring / attributes into this block
        s=i
        while s-1>=0 and (lines[s-1].startswith('/--') or (lines[s-1].strip().startswith('-/') or lines[s-1].startswith('#') or lines[s-1].startswith('  ') and False)):
            # walk back over a docstring block
            if lines[s-1].strip().endswith('-/'):
                t=s-1
                while t>=0 and not lines[t].startswith('/--'): t-=1
                if t<0: break
                s=t
            else:
                break
        out.append([s,j,n,kw,i])
    # the block for decl k spans [s_k, s_{k+1}) ; we must not overlap previous block's tail (docstrings already moved)
    for k in range(len(out)-1):
        out[k][1]=out[k+1][0]
    return out

def find_header_end(text):
    m=re.search(r'(?m)^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) \w+', text)
    start=m.end()
    cand=[]
    for mm in re.finditer(r':= by\b', text[start:]):
        cand.append(start+mm.start())
    if cand: return cand[0]
    for mm in re.finditer(r':=[ \t]*\n', text[start:]):
        cand.append(start+mm.start())
    if cand: return cand[0]
    i=text.find(':=',start)
    return i if i>=0 else len(text)

def _find_header_end_old(text):
    """Index in text of the ':=' ending the header (top-level), or the ' where' keyword index."""
    depth=0; i=0
    # skip name
    m=re.search(r'(?m)^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) \w+', text)
    i=m.end()
    while i < len(text):
        ch=text[i]
        if ch in '([{⟨': depth+=1
        elif ch in ')]}⟩': depth-=1
        elif depth==0 and text.startswith(':= by',i) and (i+5>=len(text) or text[i+5] in '\n \t'):
            return i
        elif depth==0 and text.startswith(':=',i):
            # ignore := inside let-expressions at depth 0: detect 'let ' before on same statement
            pre=text[max(0,i-200):i]
            if not re.search(r'\blet\s+\S+\s*$', pre) and not re.search(r'\blet \w+ ?$', pre):
                return i
        elif depth==0 and re.match(r' where\b', text[i:]):
            return i
        i+=1
    return len(text)

def binders_of_header(header):
    """explicit binder names in the head of a declaration header (before the return type colon)"""
    m=re.search(r'(?m)^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev|structure) \w+', header)
    i=m.end(); names=[]
    while True:
        while i<len(header) and header[i] in ' \n\t': i+=1
        if i>=len(header) or header[i] not in '({[⦃': break
        op=header[i]; cl={'(':')','{':'}','[':']','⦃':'⦄'}[op]
        d=0; j=i
        while j<len(header):
            if header[j]==op: d+=1
            elif header[j]==cl:
                d-=1
                if d==0: break
            j+=1
        content=header[i+1:j]
        if op=='(':
            nm=content.split(' : ')[0].split()
            names+=nm
        i=j+1
    return names

def gen(src, seeds, extra_names_kind_free=()):
    lines=open(src).read().split('\n')
    # body: from the line after 'namespace' to before the final 'end'
    ns=[i for i,x in enumerate(lines) if x.startswith('namespace ')][0]
    endl=[i for i,x in enumerate(lines) if x.startswith('end FormalResearch')][-1]
    body=lines[ns+1:endl]
    blocks=split_blocks(body)
    names=[b[2] for b in blocks]
    # dependency closure
    dep=set(seeds)
    texts={b[2]:'\n'.join(body[b[0]:b[1]]) for b in blocks}
    changed=True
    while changed:
        changed=False
        for n,t in texts.items():
            if n in dep: continue
            if any(re.search(r'\b'+re.escape(d)+r'\b',t) for d in dep):
                dep.add(n); changed=True
    return lines, ns, endl, body, blocks, texts, dep

cfg_disj_fix=True
GUARD_RE=re.compile(r"^/-- info: '.*' depends on axioms")

def strip_guards(block_lines):
    """remove guard docstrings/#guard_msgs/#print axioms lines; return (code, guards)"""
    code=[];guards=[];i=0
    while i<len(block_lines):
        x=block_lines[i]
        if GUARD_RE.match(x):
            j=i
            while j<len(block_lines) and not block_lines[j].startswith('#print axioms'): j+=1
            guards+=block_lines[i:j+1]; i=j+1; continue
        code.append(x); i+=1
    return code,guards

def kify(text, dep, renames=None, inst=False):
    t=text
    # header name
    t=re.sub(r"(?m)^((?:private |noncomputable |protected )*)(theorem|lemma|def|abbrev|structure) (\w+)",
             lambda m: f"{m.group(1)}{m.group(2)} {m.group(3)}K (kind : StripKernelChoice)" + (" [KernelBandFacts kind]" if inst else ""), t, count=1)
    t=t.replace('StripKernelChoice.star','kind')
    for old,new in (renames or {}).items():
        t=re.sub(r'(?<![\w.])'+re.escape(old)+r'(?!\w)', f'({new} kind)', t)
    t=re.sub(r'\bconcretePhiTilde\b(?!K)(?= K4)', 'concretePhiTildeK kind', t)
    t=re.sub(r'\bconcretePhiTilde\b(?!K)', 'concretePhiTildeK', t)
    t=re.sub(r'\bconcretePhiLambda\b(?!K)(?= K4)', 'concretePhiLambdaK kind', t)
    t=re.sub(r'\bconcretePhiLambda\b(?!K)', 'concretePhiLambdaK', t)
    t=re.sub(r'\bconcretePhaseBox_exist\b(?!K)', 'concretePhaseBoxK_exist kind', t)
    for d in sorted(dep, key=len, reverse=True):
        def rep(m, d=d):
            return f'({d}K kind)'
        t=re.sub(r'(?<![\w.])'+re.escape(d)+r'(?!\w)', rep, t)
    # unfold / dsimp targets are definitions: drop the kind argument on those lines
    out=[]
    for line in t.split('\n'):
        if re.search(r'\bunfold\b|\bdsimp only \[', line):
            m=re.search(r'\bunfold\b([^\n]*)|\bdsimp only \[([^\]]*)\]', line)
            ids=set(re.findall(r'[A-Za-z_][\w\']*', (m.group(1) or m.group(2) or '')))
            def _strip(mm):
                nm=mm.group(1)
                return nm if (nm[:-1] in ids or nm in ids) else mm.group(0)
            line=re.sub(r'\(([A-Za-z_0-9]+K) kind\)', _strip, line)
            line=re.sub(r'(?<![\w(])([A-Za-z_0-9]+K) kind\b', _strip, line)
        out.append(line)
    t='\n'.join(out)
    t=re.sub(r'\((\w+) kind\) \((\w+) :=', r'\1 kind (\2 :=', t)
    t=re.sub(r'\((\w+) kind\) \((\w+) :=', r'\1 kind (\2 :=', t)
    t=re.sub(r'(?m)^private (lemma|theorem|def|abbrev|noncomputable)', r'\1', t)
    t=t.replace('hK4 hε)','hK4 hε)')
    t='\n'.join((l if (re.search(r'\bfun\b|∀|→|\bintro\b', l)) else re.sub(r'\bhK4 hε\b','hK4 (kindEps_disj kind hε)',l)) if cfg_disj_fix else l for l in t.split('\n'))
    t=t.replace('hK4 hadm.1.2.1','hK4 (kindEps_disj kind hadm.1.2.1)').replace('hK4 hadm.left.right.left','hK4 (kindEps_disj kind hadm.left.right.left)')
    t='\n'.join(l.replace('(concreteInnerVK kind)','concreteInnerVK') if 'simp' in l else l for l in t.split('\n'))
    # header: the name line must not be parenthesised
    return t

def wrapper(orig_block, name, kw_dep, explicit):
    """star wrapper: original header (up to := / where) then := NAMEK .star explicit"""
    end=find_header_end(orig_block)
    head=orig_block[:end].rstrip()
    # drop the 'where' keyword tail if present
    if head.endswith(' where'): head=head[:-len(' where')].rstrip()
    args=' '.join(explicit)
    body=f'  {name}K .star {args}'.rstrip()
    return f'{head} :=\n{body}\n'

import glob, os
def auto_renames(root='/home/user/scratch/lane-as1/FormalResearch/SignUncertainty'):
    d={}
    for f in glob.glob(os.path.join(root,'*.lean')):
        try: t=open(f).read()
        except Exception: continue
        for m in re.finditer(r'(?m)^(?:private |noncomputable |protected )*(?:theorem|lemma|def|abbrev) (\w+)K \(kind : StripKernelChoice\)', t):
            d[m.group(1)]=m.group(1)+'K'
    return d

def main():
    import json
    cfg=json.load(open(sys.argv[1]))
    global cfg_disj_fix
    cfg_disj_fix=cfg.get('disj_fix',True)
    if cfg.get('auto_renames',False):
        ar=auto_renames()
        cfg['renames']=dict(ar, **cfg.get('renames',{}))
    src=cfg['src']
    lines=open(src).read().split('\n')
    ns=[i for i,x in enumerate(lines) if x.startswith('namespace ')][0]
    endl=[i for i,x in enumerate(lines) if x.startswith('end FormalResearch')][-1]
    pre=lines[:ns+1]; body=lines[ns+1:endl]; post=lines[endl:]
    blocks=split_blocks(body)
    # text per block (code without guards)
    info=[]
    for s,e,n,kw,i0 in blocks:
        bl=body[s:e]
        code,guards=strip_guards(bl)
        info.append(dict(name=n,kw=kw,code=code,guards=guards,text='\n'.join(code)))
    dep=set(cfg['seeds'])
    for b in info:
        if 'StripKernelChoice.star' in b['text'] or re.search(r'concretePhi(Tilde|Lambda)\b', b['text']): dep.add(b['name'])
    changed=True
    while changed:
        changed=False
        for b in info:
            if b['name'] in dep: continue
            if any(re.search(r'(?<![\w.])'+re.escape(d)+r'(?!\w)', b['text']) for d in dep if d!=b['name']):
                dep.add(b['name']); changed=True
    cfg['dep_final']=sorted(dep)
    NEEDS=set(cfg.get('needs_inst',[]))
    needs=set()
    for b in info:
        if b['name'] in dep and any(re.search(r'(?<![\w.])'+re.escape(n)+r'(?!\w)', b['text']) for n in NEEDS):
            needs.add(b['name'])
    changed=True
    while changed:
        changed=False
        for b in info:
            if b['name'] in dep and b['name'] not in needs and any(re.search(r'(?<![\w.])'+re.escape(d)+r'(?!\w)', b['text']) for d in needs):
                needs.add(b['name']); changed=True
    cfg['needs_final']=sorted(needs)
    K=[]; S=[]
    prefix=body[:blocks[0][0]]
    prefix=[x for x in prefix]
    for b in info:
        if b['name'] in dep and b['name'] not in cfg.get('exclude',[]):
            t=b['text']
            # wrapper
            explicit=binders_of_header(t)
            # kify
            kt=kify(t, dep, cfg.get('renames'), inst=(b['name'] in set(cfg.get('needs_final',[]))))
            K.append(kt.rstrip('\n')+'\n')
            doc=[]
            # keep docstring of original block (lines starting with /-- before decl) inside text if any
            S.append(('\n'.join(l for l in b['text'].split('\n') if l.startswith('/--') ))[:0] + wrapper(t, b['name'], None, explicit))
            S[-1]=S[-1]
        else:
            K.append(b['text'].rstrip('\n')+'\n')
    guards_all=[g for b in info for g in b['guards']]
    mi=pre.index('module')
    kpre=pre[:mi+1]+['']+[f"public import {m}" for m in cfg.get('extra_imports_k',[])]+['']+pre[mi+1:]
    kpre=[x for x in kpre if not x.startswith('public import') or x in kpre]
    open(cfg['out_k'],'w').write('\n'.join(kpre+prefix+K+post)+'\n')
    star_body=[]
    for b,s in zip([b for b in info if b['name'] in dep and b['name'] not in cfg.get('exclude',[])],S):
        star_body.append(s)
    star_body_txt=star_body
    star_head=[x for x in pre if not x.startswith('namespace')]
    star_full=star_head+[f"public import {cfg['k_module']}",'','namespace FormalResearch.SignUncertainty','']+prefix+star_body_txt+[ '' ]+guards_all+['','end FormalResearch.SignUncertainty','']
    open(cfg['out_star_wrappers'],'w').write('\n'.join(star_body))
    open(cfg['out_guards'],'w').write('\n'.join(guards_all)+'\n')
    open(cfg['out_star'],'w').write('\n'.join(star_full)+'\n')
    print('dep:',len(dep),sorted(dep))
if __name__=='__main__':
    main()

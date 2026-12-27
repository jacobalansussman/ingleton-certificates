"""Finite certificates for a relaxation defined on all decreasing words.

Run with Python 3.10 or later. Only exact integer and fraction operations.
Coordinates 1,2,... are the paper indices. A word (k2,...,ke) encodes
the surviving columns at the successive posteriors. All prefixes agree.
"""
from collections import Counter
from functools import cache
from fractions import Fraction as F
from itertools import combinations
from pathlib import Path
import json, runpy
root=Path(__file__).resolve().parent
prior=runpy.run_path(str(root.parent/'HistoryProfiles'/'history.py'))
forms=cache(prior['forms'])
need=prior['need']
targets=[
 (15107400,-279000,469800,-2136600),
 (21571200,-396720,665280,-3060000),
 (11570094,-210582,349470,-1648782),
 (33669675,-591975,947475,-4853475),
 (5470200,-89400,131400,-787800),
 (3395548800,-42802200,50538600,-424506600)]
def nonzero(v):return {k:w for k,w in v.items() if w}
def row(n,path,tag):
    """Rescale exactly the transition advancing from k to l columns."""
    nsteps=len(path)+2
    need(path and path[-1]>=2 and all(type(j) is int for j in path),'word')
    need(all(u>v for u,v in zip((n,)+path,path)),'decreasing')
    src=dict(forms(nsteps)[tag])
    if tag.startswith('dyn'):
        i=int(tag[3:])
        k=n if i==1 else path[i-2]
        ell=path[i-1]
        # At the root P1=z1=0, so the coefficient of the difference
        # can be taken to be one. Else multiply by k-1 to keep integers.
        m=1 if i==1 else k-1
        src={'p'+str(i):1 if i==1 else ell,'z'+str(i):-1 if i==1 else -ell,
             'ep':m*ell,'p'+str(i+1):-m,'r'+str(i+1):-m}
    elif tag.startswith(('P','R')) and tag[1:].isdigit():
        i=int(tag[1:])
        k=n if i==1 else path[i-2]
        if tag[0]=='R':src['ep']=k
        else:src['h'+str(i)]=1-k
    def rename(s):
        if not s[-1].isdigit():return s
        return (s[0],path[:int(s[1:])-1])
    return nonzero({rename(s):w for s,w in src.items()})
def check_upper():
    pool=json.loads((root/'trees.json').read_text())
    need(len(pool)==6,'six projections')
    output={}
    for label,item in enumerate(pool):
        n=item['n']
        need(n==(7 if label<5 else 9),'root size')
        total=Counter()
        alternate=Counter()
        for path,tag,mult in item['rows']:
            need(type(mult) is int and mult>0,'strict positivity')
            path=tuple(path)
            u=row(n,path,tag)
            need(bool(u),'nonzero slack')
            for s,w in u.items():
                total[s]+=w*mult
                if tag.startswith('dyn') and s=='ep':
                    i=int(tag[3:])
                    k=n if i==1 else path[i-2]
                    if i>1 and path[i-1]<k-1:
                        alternate['lost']+=mult
        target=targets[label]
        need(nonzero(total)==dict(zip(('ep','a','b','theta'),target)),'projection')
        need(tuple(item['target'])==target and alternate['lost']>0,'branch use')
        output[label]=target
        print('PASS projection',label+1,len(item['rows']),'terms',target)
    return output

def words(K):
    for d in range(1,K-1):
        yield from combinations(range(K-1,1,-1),d)
def check_small(rec,b,a):
    K=rec['K']
    x={'ep':1,'theta':0,'b':b,'a':a}
    for prefix,bits in rec['small'].items():
        for k,v in bits.items():x[k,tuple(map(int,prefix))]=F(v)
    need(rec['small']['']=={'l':'1'},'root')
    count=0
    for path in words(K):
        for tag in forms(len(path)+2):
            terms=row(K,path,tag)
            need(sum(w*x.get(key,0) for key,w in terms.items())>=0,(b,path,tag))
            count+=1
    return count

def check_large(rec,b,a):
    K=rec['K']
    rho=list(map(F,rec['rho']))
    H=len(rho)
    need(K>=2 and H*(2*K+H+1)>=2*a,'tail threshold')
    need(all(y>=K+H-i for i,y in enumerate(rho,1)),'monotone extension')
    count=0
    for h in range(1,H+1):
        for suffix in [()]+(list(words(K)) if h<H else []):
            # Consecutive high letters ending at K minimize the slack.
            w=tuple(range(K+h-1,K-1,-1))+suffix
            g=rho[:h]+[F(rec['large'][str(h)+':'+''.join(map(str,suffix[:j]))])
                       for j in range(1,len(suffix)+1)]
            e=len(w)
            need(len(g)==e and all(x>=k for x,k in zip(g,w)),'pivot')
            S=[0]
            for k in w:S.append(S[-1]+k+1)
            need(sum(g)<=b+3+2*S[-1],(b,w,'mixed'))
            count+=1
            # j and t in the paper have both been shifted by two here.
            for t in range(1,e):
                val=b+3
                for j in range(t,e):
                    val+=2*w[j]+g[j]+2+S[t-1]+2*sum(g[t-1:j])-a
                need(val>=0,(b,w,t,'interval'))
                count+=1
    return count

def verify():
    out=check_upper()
    data=json.loads((root/'witness.json').read_text())
    xs=list(map(F,('32','6419/197','333763/10201','68247/2083','4122/125','34','90','95')))
    need([F(r['b']) for r in data]==xs,'breakpoints')
    small=large=0
    for i,rec in enumerate(data):
        b=xs[i];a=F(rec['a'])
        need(rec['K']==(7 if i<6 else 8),'threshold')
        lines=[F(u+w*b,-v) for u,v,w,z in targets]
        active=([5] if i>=6 else [j for j in (i-1,i) if 0<=j<5])
        need(a==min(lines) and all(a==lines[j] for j in active),'envelope')
        small+=check_small(rec,b,a)
        large+=check_large(rec,b,a)
    print('PASS all eight rational endpoints,',small,'small-tree row tests,',
          large,'high-prefix and suffix tests')
    return out
if __name__=='__main__':verify()

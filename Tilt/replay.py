"""A second expansion of the main inequality using named variables and
explicit operations on subsets. Run check.py as well for the auxiliary lemmas.
No imports from the discovery code, tables.py or check.py.
"""
from pathlib import Path
from collections import Counter
from fractions import Fraction
from itertools import combinations
import json

def need(test):
    if not test:raise ValueError('certificate check failed')

def word(i):
    need(isinstance(i,int) and i>=0)
    return ''.join(chr(65+j) for j,v in enumerate(bin(i)[2:][::-1]) if v=='1')

class Sheet:
    def __init__(self,n):
        self.all=word(2**n-1)
        self.moves=[]
        self.cells=[]
        self.raw=Counter()

    def exchange(self,x,y,scope=None):
        scope=scope or self.all
        self.moves.append((set(scope),str.maketrans(x+y,y+x)))

    def operation(self,old,base,x,fresh,coeff):
        self.exchange(x,fresh,x+base+fresh)
        if coeff is not None:
            self.info(fresh, ''.join(set(old)-set(base)),base,coeff)

    def cell(self,outputs,inputs):
        self.cells.append((set(outputs),set(inputs)))

    def H(self,t,w):
        need(set(t)<=set(self.all))
        if t:self.raw[frozenset(t)]+=w

    def info(self,x,y,k,w):
        need(len(x+y+k)==len(set(x+y+k)))
        self.H(x+k,w);self.H(y+k,w);self.H(k,-w);self.H(x+y+k,-w)

    def elementary(self,w,i,j,k,l):
        need(type(w) is int and w>0)
        x,y,s,t=[set(word(m)) for m in [i,j,k,l]]
        if not y:
            need(x==set(self.all) and len(x-s)==1 and s<x and not t)
            self.H(self.all,w);self.H(word(k),-w)
        else:
            need(x&y==s and x|y==t and len(x-s)==len(y-s)==1)
            self.info(next(iter(x-s)),next(iter(y-s)),word(k),w)

    def neighbors(self,u):
        for scope,p in self.moves:
            if u<=scope:yield frozenset(''.join(u).translate(p))
        for out,inp in self.cells:
            full=out|inp
            if inp<=u or len(full&u)>=3:yield frozenset(u|full)
            if full<=u:
                yield frozenset(u-out)
                for v in full:yield frozenset(u-{v})

    def residual(self):
        universe={frozenset(u) for j in range(len(self.all)+1)
                  for u in combinations(self.all,j)}
        graph={u:set(self.neighbors(u)) for u in universe}
        # A deterministic implication discovered inside any component
        # can be used with arbitrary additional observations.
        while True:
            comps=[];available=set(universe)
            group={}
            while available:
                a=available.pop()
                seen={a};stack=[a]
                while stack:
                    for b in graph[stack.pop()]:
                        if b not in seen:seen.add(b);stack.append(b)
                available-=seen
                for b in seen:group[b]=len(comps)
                comps.append(seen)
            changed=False
            for u in universe:
                free=set(self.all)-u
                for x in free:
                    if group[u]!=group[u|{x}]:continue
                    for y in free-{x}:
                        v,z=u|{y},u|{x,y}
                        if group[v]!=group[z]:
                            graph[v].add(z);graph[z].add(v)
                            changed=True
            if not changed:break
        bad=[]
        for seen in comps:
            x=sum(self.raw[q] for q in seen)
            if x:bad.append((''.join(sorted(min(seen,key=len))),x))
        return sorted(bad)

def asymmetric(t,cell,k,w):
    x,y,c,d=cell
    # I(C;ABD|K) + 3 I(A;B|CK) - I(A;B|K) - 3 V(A,B;C,D|K).
    t.H(c+k,w);t.H(k,-w)
    t.H(x+y+d+k,w);t.H(x+y+c+d+k,-w)
    t.info(x,y,c+k,6*w);t.info(x,y,k,-4*w)
    t.info(x,y,d+k,3*w);t.info(c,d,k,3*w)

def path():
    u=Sheet(10)
    u.cell('AB','CD');u.cell('AE','CF');u.cell('BG','CH');u.cell('AB','IJ')
    d=json.loads((Path(__file__).parent/'asym.json').read_text())
    for w,*terms in d['rows']:u.elementary(w,*terms)
    x,y,z=d['eq']
    u.operation('ABCD','AC','BD','EF',x)
    u.operation('ABCDEF','BC','AD','GH',y)
    u.operation('ABCDEFGH','ABFH','CD','IJ',z)
    asymmetric(u,'ABCD','',-1)
    need(not u.residual())
    print('PASS separate path expansion')

def replay(d,denominator):
    original,rot,cycle=lst=[Sheet(13),Sheet(13),Sheet(12)]
    for i,w,*row in d['rows']:
        need(i in (0,1,2))
        lst[i].elementary(w,*row)
    eq=iter(d['eq'])
    for t in (original,rot):
        t.cell('AB','CD')
        t.cell('AE','CF');t.cell('BG','CH');t.cell('AB','IJ')
        t.exchange('C','D','ABCD');t.exchange('A','B','ABCD')
        t.exchange('AEF','BGH','ABCDEFGHIJK')
        t.operation('ABCD','AC','BD','EF',None if t is rot else next(eq))
        t.operation('ABCDEF','BC','AD','GH',None if t is rot else next(eq))
        t.operation('ABCDEFGH','ABFH','CD','IJ',next(eq))
        t.operation('ABCDEFGHIJ','ABEGI','C','K',next(eq))
        t.operation('ABCDEFGHIJK','BEHJ','C','L',next(eq))
        t.operation('ABCDEFGHIJKL','CEG','L','M',next(eq))
        t.info('C','D','',next(eq))
    for z in ['A','AB','AC']:
        v=next(eq);original.H(z,v);rot.H(z,-v)
    need(next(eq,None) is None)
    cycle.cell('AB','CD');cycle.cell('AE','CF')
    cycle.cell('BG','CH');cycle.cell('AB','IJ')
    cycle.exchange('AEFK','BGHL')
    cycle.exchange('CD','IJ','ABFHCDIJ')
    cycle.exchange('BD','EF','ACEFBD')
    cycle.exchange('AD','GH','BCGHAD')
    cycle.moves.append((set('EABGKLC'),str.maketrans('EABGKL','ABGKLE')))
    for k,w in d['link']:
        need(k<1024)
        rot.H(word(k),-w);cycle.H(word(k),w)
    # Carry the coefficients in terms of the expressions in the paper.
    def V(v):
        original.info('A','B','',v)
        for z in ['C','D']:original.info('A','B',z,-v)
        original.info('C','D','',-v)
    def Q(v):original.H('ABCD',v)
    def W(v):
        Q(3*v);original.H('AC',-2*v)
    def CU(v):
        W(2*v);original.H('CEG',-v)
    v,w=d['cycle']
    cycle.H('CEABGKL',v);CU(-v)
    cycle.info('IJ','CEGKL','ABFH',-w)
    # -I(IJ;CEGKL|ABFH) equals the copy equality including D because
    # CD and ABC both have the same closure in the central cell.
    a,g,b=d['slacks']
    need(min(a,g,b)>=0)
    original.info('A','G','CE',2*a)
    W(-3*a);rot.H('ABCEG',3*a)
    need(g==0)
    cycle.H('EABGKL',b);CU(-2*b)
    original.H('AC',4*b);original.H('A',-2*b);Q(-Fraction(b,2))
    rot.H('ABCEG',2*b);rot.H('ACEG',-2*b)
    for xy,o,w in d['ribbon']:
        need(w>=0 and xy in ['GK','KL'])
        f=Fraction(w,2)
        Q(f);original.info('A','B','',f);V(-9*f)
        cycle.info(xy,o,'',9*w)
        for x in xy:cycle.info(x,o,'',-5*w)
    # Use the actual local letters and conditional information directly.
    for j,w,p,q,x,y,z,k,t,m in d['matus']:
        info=lst[j].info
        info(x,y,z,-w);info(x,y,z+p,w);info(x,y,z+q,w);info(p,q,z,w)
        need(k==1 and m==1 and w>0)
        info(q,x,z+t,w);info(q,t,z+x,w);info(x,t,z+q,w)
    for cell,w in zip(('ABIJ','ABJI',('AC','B','I','J')),d['asym']):
        need(type(w) is int and w>0)
        asymmetric(cycle,cell,'K',w)
    Q(-20*162067);V(20*denominator)
    # Transfer the joint coefficient to the rotated copy.
    weight=d['bound'][1][1]
    rot.H('ABCD',weight);Q(-weight)
    return [s.residual() for s in lst]

if __name__=='__main__':
    path()
    data=json.loads((Path(__file__).parent/'bound.json').read_text())
    z=replay(data,1102760)
    if any(z):raise ValueError([b[:15] for b in z])
    print('PASS second expansion of the main identity by named variables')
    need(any(replay(data,1102761)))
    print('PASS rejected deliberately increased score coefficient')


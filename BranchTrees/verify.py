"""Re-expand both stages with arbitrary input dependence. Python 3.10+, no solver.
Run alongside HistoryProfiles and its archived dependencies. """
from collections import Counter
from fractions import Fraction
from pathlib import Path
import json, runpy
if not __debug__:
    raise SystemExit('Run with assertions enabled.')
hp=Path(__file__).resolve().parent.parent/'HistoryProfiles'
named=runpy.run_path(str(hp/'check.py'))
bits=runpy.run_path(str(hp/'independent.py'))
folder=Path(__file__).resolve().parent
meta=json.loads((folder/'links.json').read_text())
# Use the original two expansions with the refined discount and weights.
# Each runpy namespace is local to this process.
named['replay'].__globals__['meta']=meta
bits['links'].__globals__['meta']=meta
bits['stage']=lambda i:json.loads((folder/('stage%d.json'%i)).read_text())
n,k=meta['n'],meta['k']
assert (n,k)==(22119,100)
x,p,zero,q,r=meta['link']
assert x>0 and p>0 and zero==0
N,D=meta['num'],meta['den']
c=Fraction(N,D)
old=Fraction(704668017067526040753740950135,4800417815565836610382078943962)
assert c==Fraction(2026682205273378436466139814219397,13806389863733270559903892756303718)
assert Fraction(1467930592483906,10**16)<c<Fraction(1467930592483907,10**16)
assert Fraction(52107,10**15)<old-c<Fraction(52109,10**15)
target=runpy.run_path(str(folder/'trees.py'))['verify']()
named['walk'].__globals__['profiles']=target
def comparison(n):
    u,v,w,z=target[n]
    def ii(x,y,k=''):return I(5,x,y,k+'G')
    pieces=[pos(*term) for _,*term in f['D']['positive'] if term[1]==5]
    assert len(pieces)==17
    d=lin((1,eq('draw')),*[(1,a) for a in pieces])
    return lin((-2*v,d),(2*v,ii('A','C','D')),(2*v,ii('A','D')),
        (w,ii('B','F','D')),(-w,ii('A','CE','D')),(u,ii('A','E','BD')),(z,ii('A','E','B')))
def row(kind,*args):
    return comparison(*args) if kind=='history' else bits['row'](kind,*args)
eq,pos,f=(bits[t] for t in ('eq','pos','f'))
print("Strict gain",old-c)
def split(i):
    stage=bits['stage'](i)
    assert stage['stage']==i
    rem=[]
    weight=[0,0]
    for w,kind,*args in stage['zero']:
        if kind=='copy' and args[-1]==6:
            j,h=args
            assert j in (0,1) and h==6
            weight[j]+=w
        else:
            rem.append([w,kind,*args])
    # In the first verifier, the target is now N_i Q - D_i V - sum w_ij m_ij.
    new=dict(stage,zero=rem)
    # The ordinary replay inserts m with the supplied coefficient on its left.
    # Insert it explicitly as a target term instead. Check its nonzero residual
    # before doing this in the independent bit-mask expansion below.
    restored=rem+[[w,'copy',j,6] for j,w in enumerate(weight)]
    assert not any(named['replay'](dict(new,zero=restored)))
    assert any(named['replay'](new))
    return new,weight
named['check'](4)
bits['local']()
bits['f']['recovery']()
records=[split(i) for i in (0,1)]
assert sum(st['numerator'] for st,_ in records)==N
W=[sum(t) for _,t in records]
assert W==[74091256141051670491920692058593180499120,910530754487690630071640357106388398720]
assert sum(W)-5*n*x==N
print('PASS dependence coefficients', *W, 'transfer correction',5*n*x)
# No independence relations in the remaining expansion. Only differences
# between the four copies of m vanish. Work in the two sheets and differentiate
# the new target from the old target before clearing empty subsets.
H,I,Q,V,lin,layer=[bits[t] for t in ('H','I','Q','V','lin','layer')]
m=lambda i,j:layer(i,I(j,'C','D'))
m0=m(0,0)
def clean(v):
    out=v.copy()
    for i in (0,1):
        for j in range(6):
            out.pop(next(iter(layer(i,H(j,0)))),None)
    return out
links=bits['links']()
links[0]=lin((1,links[0]),(5*n,m0))
q01=lin((1,layer(0,Q)),(-1,layer(1,Q)))
z=lin((D,layer(0,V)),(-N,layer(0,Q)),(N,m0),
      (records[1][0]['numerator'],q01),*zip(meta['link'],links))
for i,(stage,weight) in enumerate(records):
    for w,*args in stage['positive']:
        assert type(w) is int and w>0
        z.update({e:w*v for e,v in layer(i,row(*args)).items()})
    for w,*args in stage['zero']:
        assert not (args[0]=='copy' and args[-1]==6)
        z.update({e:w*v for e,v in layer(i,bits['eq'](*args)).items()})
    for j,w in enumerate(weight):
        z=lin((1,z),(w,m(i,j)),(-w,m0))
assert not clean(lin((1,z)))
assert clean(lin((1,z),(-5*n*x,m0)))
assert clean(lin((1,z),(1,m0)))
print('PASS dependent-input identity. No term sets I(C;D) to zero.')
print('PASS both negative controls. Universal ratio at most',c)

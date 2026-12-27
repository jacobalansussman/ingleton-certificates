"""Verify both inequalities and the six-cycle identity by integer arithmetic.
Requires only Python 3.9+ standard library. Run python3 -I check.py.
"""
from itertools import combinations
from pathlib import Path
from collections import Counter
import json
ROOT=Path(__file__).resolve().parent
ALPH='ABCDEFGHIJKLMN'
def require(ok,msg):
    if not ok: raise ValueError(msg)
def mask(s):
    require(len(set(s))==len(s) and set(s)<=set(ALPH),'invalid set '+s)
    return sum(1<<ALPH.index(c) for c in s)
def subset(s):
    for j in range(1+len(s)):
        for z in combinations(s,j):yield ''.join(z)
class Equal:
    def __init__(self,n):
        self.n=n
        self.parent=list(range(2**n))
    def root(self,i):
        while i!=self.parent[i]:
            self.parent[i]=self.parent[self.parent[i]]
            i=self.parent[i]
        return i
    def link(self,i,j):
        x,y=self.root(i),self.root(j)
        if x==y:return False
        self.parent[max(x,y)]=min(x,y)
        return True
    def permute(self,domain,image):
        require(set(domain)==set(image) and len(domain)==len(image),'bad permutation')
        tr=str.maketrans(domain,image)
        for s in subset(domain):self.link(mask(s),mask(s.translate(tr)))
    def swap(self,x,y,domain):
        require(len(x)==len(y) and set(x+y)<=set(domain),'bad swap')
        self.permute(domain,domain.translate(str.maketrans(x+y,y+x)))
    def close(self):
        # Diminishing returns gives H(i|S,j)=0 whenever H(i|S)=0.
        again=True
        while again:
            again=False
            for s in range(2**self.n):
                missing=((1<<self.n)-1)^s
                u=missing
                while u:
                    i=u&-u;u-=i
                    if self.root(s)!=self.root(s|i):continue
                    v=missing^i
                    while v:
                        j=v&-v;v-=j
                        again |= self.link(s|j,s|i|j)

def check_cycle():
    e=Equal(14)
    u='EABGIK'; v='FDHJLM'; core='CN'+u+v
    e.permute(core,'CN'+u[1:]+u[:1]+v[1:]+v[:1])
    e.permute(core,'CN'+u[::-1]+v[:-1][::-1]+v[-1])
    # Only one-edge marginal symmetry exchanges anchor and mark.
    e.swap('C','D','ABCD')
    for j,z in enumerate(v):
        xy=u[j]+u[(j+1)%6]
        full=xy+'C'+z
        for part in (xy+'C',xy+z,'C'+z):e.link(mask(full),mask(part))
        for label in xy:e.link(mask("C"+z),mask("C"+z+label))
    e.swap('C','N','CN'+u)
    e.close()
    coeff=Counter()
    def term(s,w):
        coeff[e.root(mask(s))]+=w
    # Integer weights match the table in section 4.
    data=[
        # H(U) <= 2 H(ABEG)-H(EG) by ordinary submodularity.
        # Remaining thirteen conditional mutual informations.
        (2,'D','C','N'),(2,'B','A','DN'),(4,'N','D','A'),
        (1,'E','B','ACN'),(2,'G','F','CN'),(2,'C','A','BEGN'),
        (1,'G','F','CKN'),(1,'G','F','BCIN'),(1,'E','B','CGIKN'),
        (2,'C','A','BEHJKLN'),(2,'G','F','BIKN'),
        (2,'E','D','AHIKN'),(2,'G','F','ABILMN')]
    for w,x,y,z in data:
        for s,t in [(z+x,w),(z+y,w),(z,-w),(z+x+y,-w)]:term(s,t)
    # Subtract 2*(4e-2a-H(C)+2W'-2p'-H(CNU)).
    for s,t in [('AC',-8),('A',4),('C',2),('ABCEG',-4),('ACEG',4),('CN'+u,2)]:term(s,t)
    require(not any(coeff.values()),('cycle residual',[(j,x) for j,x in coeff.items() if x]))
    print('PASS. 13-term cycle identity, exact coefficients.')

PROGRAM=[('BD','AC','EF'),('AD','BC','GH'),('CD','ABFH','IJ'),
         ('C','ABEGI','K'),('C','BEHJ','L'),('L','CEG','M')]
def setup():
    e=Equal(13)
    for s in ('ABC','ABD','CD','ACD','BCD'):e.link(mask(s),15)
    e.swap('A','B','ABCD');e.swap('C','D','ABCD')
    old='ABCD';zero=[]
    for x,k,y in PROGRAM:
        require(old+y==ALPH[:len(old+y)] and set(x+k)<=set(old),'bad order')
        e.swap(x,y,x+k+y)
        zero.append((mask(k+y),mask(old),mask(k),mask(old+y)))
        old+=y
    e.swap('AEF','BGH','ABCDEFGHIJK')
    e.close()
    zero.append((4,8,12,0))
    return e,zero

def elemental(x,y,z,t):
    if not all(type(i) is int and 0<=i<8192 for i in (x,y,z,t)):return False
    if (x,y,t)==(8191,0,0):return bin(z).count('1')==12
    return (x&y)==z and (x|y)==t and bin(x^z).count('1')==bin(y^z).count('1')==1


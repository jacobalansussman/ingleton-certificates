"""Exact aggregation on the eight steps. All quantities are formal linear forms."""
from collections import Counter
from pathlib import Path
import json

def need(condition,text):
    if not condition:
        raise ArithmeticError(text)

class Form(Counter):
    def __add__(self,other):
        f=self.copy()
        f.update(other)
        return f
    def __rmul__(self,s):
        return Form({k:s*w for k,w in self.items()})
    def __sub__(self,other):
        return self+(-1)*other

def forms():
    def single(t):
        return Form({t:1})
    ep,A,B,C = map(single,['ep','a','b','c'])
    P,L,R,z,m,h,J,d,f=[[single(c+str(t)) for t in range(9)] for c in 'plrzmhjdf']
    rows={}
    for name in 'plrzmhjdf':
        for t in range(1,9):
            label=name+str(t)
            rows['non'+label]=single(label)
    rows.update(initP=(-1)*P[1],initL=ep-L[1],initR=(-1)*R[1])
    for t in range(1,9):
        k=11-t
        def put(label,expr):
            rows[label+str(t)]=expr
        put('R',k*ep-R[t])
        put('D',R[t]-d[t])
        put('H',h[t]-z[t])
        put('M',z[t]-m[t])
        put('J',h[t]-z[t]+m[t]-J[t])
        put('P',P[t]-z[t]-(k-1)*h[t])
        if t<8:
            s=t+1
            put('dyn',P[t]+(k-1)*ep-(m[t]+P[s]+R[s]))
            put('Z',z[s]-(z[t]+J[t]-m[t]))
            put('L',L[t]-z[t]+ep+m[t]+d[s]-(L[s]-z[s]))
            put('S',P[t]+L[t]+k*ep+J[t]-m[t]-P[s]-L[s])
    def growth(i,j):
        return sum((d[t]+f[t] for t in range(i,j+1)),Form())
    rows['end']=C+2*(L[8]+ep-z[8])+P[8]+m[8]-growth(2,8)
    for t in range(3,9):
        e=min(t+1,8)
        Y=L[t-2]-z[t-2]+m[t-2]+ep
        rhs=B+R[t-1]+z[t-1]+ep+z[e]+h[e]
        for j in range(t,e+1):
            # Both tips pay growth through j-1. The B term also pays f_j.
            rhs=rhs+Y+R[j]+2*(z[j]+h[j]+growth(t-1,j-1)+d[j])+f[j]
        rows[str((t,e))]=rhs-(e+1-t)*A
    return rows

def total(rows,weights):
    out=Form()
    for tag,w in weights.items():
        need(type(w)==int and w>0 and tag in rows,'invalid term')
        out=out+w*rows[tag]
    return {k:v for k,v in out.items() if v}

def verify():
    cert=json.loads(Path(__file__).with_name('weights.json').read_text())
    need(cert['scale']==2048 and cert['coefficients']==[328094,-3397,1963,2048],'target')
    expected={k:4410*v for k,v in zip(['ep','a','b','c'],cert['coefficients'])}
    rows=forms()
    w=cert['weights']
    need(total(rows,w)==expected,'history sum')
    w['end']+=1
    need(total(rows,w)!=expected,'sensitivity')
    print('PASS history coefficients,',len(w),'weighted terms, perturbation rejected')

if __name__=='__main__':
    verify()

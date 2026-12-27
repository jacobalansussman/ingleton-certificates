"""Check published scalar declarations against the exact input tables."""
from pathlib import Path
from fractions import Fraction
from collections import Counter
import hashlib,json,re,runpy
p=Path(__file__).resolve().parent
r=p.parent
f=runpy.run_path(str(p/'trees.py'))
pool=json.loads((p/'trees.json').read_text())
def need(cond,label):
    if not cond:raise ValueError(label)
def read(line):
    body=re.fullmatch(r'  \(0 ≤ (.*)\)(?: ∧)?',line).group(1)
    result=Counter()
    while body:
        m=re.match(r'([+-]?) *(?:(\d+) \* )?\(s\.([a-z]+)(?: (\d+))?\)',body)
        if not m:raise ValueError(body)
        sign,mul,field,idx=m.groups()
        key=(field,tuple(map(int,idx)) if idx!='0' else ()) if idx else field
        if key=='eps':key='ep'
        result[key]+=(-1 if sign=='-' else 1)*int(mul or 1)
        body=body[m.end():].strip()
    return result
def clean(v):return {k:w for k,w in v.items() if w}
def check_proofs():
    root=r/'lean'
    for name in ('Solution','Challenge'):
        text=(root/(name+'.lean')).read_text()
        terms=0
        for i,c in enumerate(pool,1):
            source=text.split('def rows%d (s : History R) : Prop :=\n'%i,1)[1].split('\n\n',1)[0]
            actual=list(map(read,source.splitlines()))
            need(len(actual)==len(c['rows']),'row count')
            terms+=len(actual)
            d=Counter()
            for (path,tag,weight),v in zip(c['rows'],actual):
                need(v==f['row'](c['n'],tuple(path),tag),'raw row')
                d.update({k:weight*t for k,t in v.items()})
            a,b,w,t=c['target']
            need(clean(d)==dict(ep=a,a=b,b=w,theta=t),'exact cancellation')
            need((f'{-b} * s.a + {-t} * s.theta ≤ {a} * s.eps + {w} * s.b') in text,'theorem')
            if name=='Solution':
                proof=text.split('theorem tree%d '%i)[1].split('\n\n',1)[0]
                used=[int(z) for z in re.findall(r':= timesSlack (\d+) h',proof)]
                need(used==[w for _,_,w in c['rows']],'multipliers')
        need(terms==448,'total')
        data=json.loads((p/'links.json').read_text())
        value=Fraction(data['num'],data['den'])
        for v in [value.numerator,value.denominator,data['num'],data['den'],*data['link']]:
            need(str(abs(v)) in text,'link')
        print('PASS',name,terms,'scalar slacks and coefficient checks')
    need((root/'Solution.lean').read_bytes()==(r/'prove2me'/'Solution.lean').read_bytes(),'same module')
    for i in (0,1):
        a=json.loads((p/('stage%d.json'%i)).read_text())
        need(len(a['positive'])==[517,440][i],'stages')
        need(len(a['zero'])==[208,213][i],'row counts')
        need(a['numerator']==[91794142705494073796557623061273575264240,-16823276702597680545077096344854778992000][i],'numerators')
        need(sorted(q[2] for q in a['positive'] if q[1]=='history')==[[5],[0,2]][i],'index')
    print('PASS shared proof source, stage counts, normalizations and projected rows')
if __name__=='__main__':check_proofs()

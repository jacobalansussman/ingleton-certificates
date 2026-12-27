"""Derive consequences of equality by exact integer row reduction."""
from collections import Counter
from fractions import Fraction as F
from pathlib import Path
import runpy,json,math
root=Path(__file__).resolve().parent
lib=runpy.run_path(str(root.parent/'Tilt'/'tables.py'))
Equal,m,need=[lib[k] for k in ('Equal','mask','require')]
s,zero=lib['setup']()
u='EABGKL'
abc='ABCDEFGHIJKL'
tables=[s,s]
for j in (2,3,4):
    t=Equal(12)
    for a,b,k in [('BD','EF','ABCDEF'),('AD','GH','ABCDGH'),('CD','IJ','ABCDFHIJ')]:t.swap(a,b,k)
    if j==2:t.swap('AB','LK',u+'C')
    if j!=4:t.swap('AEFK','BGHL',abc)
    if j==4:
        t.swap('EAD','KGH',u+'CDH')
        t.swap('EKB','AGL',u+'CF')
    for e in ['ABCD','AECF','BGCH','ABIJ']:
        for part in (e[:3],e[:2]+e[-1],e[2:],e[0]+e[2:],e[1:]):t.link(m(part),m(e))
    t.close()
    tables.append(t)
z=Equal(14)
full='ABCDEFGHIJKLMN'
z.swap('BCHIJ','FEMLK',full)
z.swap('ABEHK','DCFJM',full)
z.swap('G','N','ABCDEFGN')
for t in ['ABGH','BCGI','CDGJ','DEGK','EFGL','FAGM']:
    for part in (t[:3],t[:2]+t[-1],t[2:],t[0]+t[2:],t[1:]):z.link(m(part),m(t))
for v,lft,rgt in [('A','FM','BH'),('B','AH','CI'),('C','BI','DJ'),('D','CJ','EK'),('E','DK','FL'),('F','EL','AM')]:
    z.swap(lft,rgt,v+'G'+lft+rgt)
z.close()
tables.append(z)
def H(j,t):
    if type(t)==str:t=m(t)
    return Counter({(j,tables[j].root(t)):1})
def dot(*terms):
    r=Counter()
    for k,v in terms:
        for x,w in v.items():r[x]+=k*w
    return Counter({x:w for x,w in r.items() if w})
def I(j,x,y,k=''):
    return dot((1,H(j,x+k)),(1,H(j,y+k)),(-1,H(j,k)),(-1,H(j,x+y+k)))
a,b,e,Q,W,r,p,W1,p1=[H(0,t) for t in ('A','AB','AC','ABCD','CEABG','CEG','CEAG')]+[H(1,'CEABG'),H(1,'CEAG')]
V=dot((2,a),(-1,b),(3,Q),(-4,e))
def positive(kind,*data):
    j,*z=data
    def i(x,y,k=''):return I(j,x,y,k)
    if kind=='sh':
        return dot(*zip((1,1,-1,-1),[H(j,t) for t in z]))
    if kind=='rib':
        edge,O=z
        return dot((1,Q),(2,a),(-1,b),(-9,V),(18,i(edge,O)),(-10,i(edge[0],O)),(-10,i(edge[1],O)))
    if kind=='m1':
        x,y,P,R,Z,k=z
        return dot((-1,i(x,y,k)),(1,i(x,y,P+k)),(1,i(x,y,R+k)),(1,i(P,R,k)),
                   (1,i(R,x,Z+k)),(1,i(R,Z,x+k)),(1,i(x,Z,R+k)))
    need(kind=='phi','row')
    x,y,P,R,k=z
    return dot((-4,i(x,y,k)),(6,i(x,y,P+k)),(3,i(x,y,R+k)),(3,i(P,R,k)),(1,i(P,x+y+R,k)))
def equal(kind,*data):
    if kind=='glue':
        j,x,y=data
        return dot((1,H(j,x)),(-1,H(5,y)))
    if kind=='draw':
        return dot((1,H(5,full)),(1,H(5,'ABCDEF')),(-1,H(5,full[:-1])),(-1,H(5,'ABCDEFN')))
    if kind=='copy':
        j,h=data
        return positive('sh',j,*zero[h])
    if kind=='base':
        t,=data
        return dot((1,H(0,t)),(-1,H(1,t)))
    if kind=='join':return dot((1,H(2,u+'C')),(-2,H(2,'CEABG')),(1,H(2,'CEG')))
    if kind=='attach':
        j,=data
        return dot((1,H(j,abc)),(-1,H(j,'C'+u)),(-1,H(j,'ABFHIJ')),(1,H(j,'ABFH')))
    if kind=='path':
        j,t=data
        return dot((1,H(j,t)),(-1,H(j+2,t)))
    if kind=='mark':return I(4,'IJ','CDEGKL','ABFH')
    t,=data
    pm=lambda a,b:H(2,t.translate(str.maketrans(a,b)))
    if kind=='cross':
        return dot((-2,H(3,t)),(1,pm('EABGKLD','ABGKLEH')),(1,pm('EABGKLD','LEABGKF')))
    if kind=='forward':return dot((1,H(4,t)),(-1,pm('EABGKLDF','ABGKLEHD')))
    need(kind=='mix','equality')
    return dot((-2,H(3,t)),(1,H(4,t)),(1,H(4,t.translate(str.maketrans('AEFKBGHL','BGHLAEFK')))))
piv={}
def reduce_row(v):
    v=dict(v)
    while v:
        k=max(v)
        if k not in piv:break
        w=piv[k];g=math.gcd(w[k],v[k])
        a1,a2=w[k]//g,v[k]//g
        v={i:t for i in v.keys()|w.keys() if (t:=a1*v.get(i,0)-a2*w.get(i,0))}
    return v
def add(v):
    v=reduce_row(v)
    if v:
        g=math.gcd(*v.values())
        piv[max(v)]={k:w//g for k,w in v.items()}
D=json.loads((root/'bound.json').read_text())
def build():
    z=dot((D['scale'],V),(-D['numerator'],Q))
    for j in range(6):add(H(j,0))
    for mode,fun in [('positive',positive),('zero',equal)]:
        for w,*args in D[mode]:
            row=fun(*args)
            add(row)
            z=dot((1,z),(w,row))
    for j in range(6):
        z.pop(next(iter(H(j,0))),None)
    need(not z,('second residual',z))
    print('PASS second expansion by integer set indices')
    for j in range(2):
        for i in range(2*j,7):add(equal('copy',j,i))
        for i in range(1024):add(equal('path',j,i))
    for i in range(16):add(equal('base',i))
    add(equal('mark'))
    for S in lib['subset'](abc):add(equal('mix',S))
    for S in lib['subset'](u+'CDF'):add(equal('forward',S))
    for S in lib['subset'](u+'CD'):add(equal('cross',S))
    for x in lib['subset'](u+'CFDH'):
        add(equal('glue',2,x,x.translate(str.maketrans(u+'CFDH','ABCDEFGHIJ'))))
        add(equal('glue',4,x,x.translate(str.maketrans(u+'CFDH','BCDEFAGIJK'))))
    print('rank',len(piv))

def test(row,num,den=231664318):
    return not reduce_row(dot((den,row),(-num,Q)))


def recovery():
    t=Counter();n=0
    for v,kind,j,*args in D['positive']:
        if j!=5:continue
        need(v==64189710 and kind=='sh','special row')
        n+=1
        t=dot((1,t),(1,positive(kind,j,*args)))
    need(n==17,'row count')
    t=dot((1,t),(1,equal('draw')))
    for k,v in [('F',-2),('G',-1),('FG',2),('DJ',2),('DFG',-2),('DEFG',2),
                ('ABCDEF',1),('ABCDEFGHIJ',-2)]:
        t=dot((1,t),(-v,H(5,k)))
    need(not t,('recovery',t))
    print('PASS unaveraged recovery identity on the sixth table')
if __name__=='__main__':
    recovery()
    build()
    for title,row,n in [
        ('a',a,136254340),('b',b,197648361),('e',e,183959329),('V',V,34015957),
        ('W',W,327074296),('p',p,299696232),('r',r,252086499),
        ('W1',W1,326979040),('p1',p1,299505720),
        ('I(C;D|A)',I(0,'C','D','A'),0),('I(C;D|B)',I(0,'C','D','B'),0),
        ('I(I;J)',I(4,'I','J'),0),('I(I;J|K)',I(4,'I','J','K'),8353041),
        ('I(I;J|L)',I(4,'I','J','L'),9604653),
        ('I(C;A|BL)',I(4,'C','A','BL'),4279314),('I(C;A|BIL)',I(4,'C','A','BIL'),713219),
        ('I(C;A|BJL)',I(4,'C','A','BJL'),4279314),('I(C;J|BL)',I(4,'C','J','BL'),0),
        ('I(C;IJ|ABL)',I(4,'C','IJ','ABL'),0)]:
        need(test(row,n),('unforced',title));print('PASS',title,n)
    for edge,obs,i,j,d0 in [('GK','I',24083532,19304928,24083532),
                    ('KL','I',19304928,18169956,20798212),
                    ('KL','J',19468224,18129132,20866252)]:
        for label,n in zip([*edge,edge],[i,j,d0]):
            need(test(I(4,label,obs),n),('unforced',edge,obs,label,n))
        need(test(positive('rib',4,edge,obs),0),'edge')
        print('PASS',edge,obs,i,j,d0)
    for obs,x,y in [('I',1493284,2628256),('J',1398028,2737120)]:
        for v,n in zip('KL',(x,y)):
            need(test(dot((1,I(4,'KL',obs)),(-1,I(4,v,obs))),n),'new score')
            print('PASS further numerator',v,obs,n)
    need(not test(a,136254341),'negative control')
    print('PASS rejected a one-unit change')

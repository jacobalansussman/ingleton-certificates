"""Second exact expansion with integer subset indices. No optimizer or check.py."""
from pathlib import Path
from collections import Counter
from fractions import Fraction as F
import runpy,json
p=Path(__file__).resolve().parent
f=runpy.run_path(str(p.parent/'Return'/'face.py'))
H,I,Q,V,need,pos,eq,lin=[f[k] for k in ('H','I','Q','V','need','positive','equal','dot')]
def relay():
    W,L,fee=1963,3397,F(117422897,888832)
    def i(x,y,z=""):return I(5,x,y,z+"G")
    # Use the 17 CMI terms modulo the extra draw, instead of the d formula.
    gaps=[pos(*row) for _,*row in f['D']['positive'] if row[1]==5]
    need(len(gaps)==17,'gap terms')
    d=lin((1,eq('draw')),*[(1,z) for z in gaps])
    cut=lin((2*L,d),(-2*L-4096,i('A','C','D')),(-2*L,i('A','D')),(2048-W,i('A','CE','D')),
        (W,i('B','F','D')),(2048,i('C','E')),(-2048,i('D','BF')),(2048*fee,i('D','B','AE')))
    # Subtract I(A;D | CE) directly. Each path has I(A;D | C)=0,
    # and reversal with path exchange identifies the pair costs.
    result=lin((1,cut),(-33690,i("A","E","B")),(-2048,i('A','D','CE')),(-2048,i('D','A','BF')),
               (2048,i('A','D','C')),(2048,i('A','D','E')))
    return lin((434,result))
def observation(j,edge,k):
    need((j,edge,k) in [(2,'GK','I'),(4,'GK','I'),(4,'EL','I')],'edge')
    x,y=edge
    # Equivalent conditional form U-2 delta + 20 h + 8 l
    return lin((1,Q),(1,I(0,'A','B')),(-9,V),(-2,I(j,edge,k)),(20,I(j,y,k,x)),(8,I(j,x,k,y)))
def replay():
    f['recovery']()
    for file in ['fork','bound']:
        D=json.loads((p/(file+'.json')).read_text())
        A=D['scale'];B=D['numerator']
        if file=='fork':
            need((A,B)==(1,0),'fork')
            z=lin((9,V),(-1,Q),(-1,I(0,'A','B')),(4,I(0,'A','G','C')))
        else:
            need((A,B)==(120606944214808710492,17704295013867315954),'goal')
            z=lin((A,V),(-B,Q))
        for w,kind,*arg in D['positive']:
            need(w>0 and type(w)==int,'weight')
            need(file=='bound' or kind=='sh','unconditional support')
            row=relay() if kind=='relay' else observation(*arg) if kind=='channel' else pos(kind,*arg)
            z=lin((1,z),(w,row))
        for w,kind,*arg in D['zero']:z=lin((1,z),(w,eq(kind,*arg)))
        for j in range(6):z.pop(next(iter(H(j,0))),None)
        need(not z,('residual',z))
        print('PASS independent expansion',file)
    target=F(B,A)
    need(F(146793330426603,10**15)<target<F(146793330426604,10**15),'decimal')
    print('PASS second expansion',target,'with gain',F(3821243480741111,26024509951575242)-target)
if __name__=='__main__':replay()

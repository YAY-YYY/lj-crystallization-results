"""Independent exact arithmetic for selected estimates in 01-HCP. No Lean installation.
Use --source PATH/TO/HCP-Lean/LJ to additionally compare all cached matrix entries.
Python >=3.10. Run without -O.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import argparse,re
assert __debug__
G=10**14
def labels():
 return product(range(2),range(-7,8),range(-7,8),range(-7,8))
from functools import lru_cache
@lru_cache(None)
def axial(p,j,m):
 den=3000
 tot=0
 for e,i,k,h in labels():
  n=2*h+e
  r=3000*(i*i+k*k+i*k+e*(i+k))+1000*e+3*p*n*n
  if r:tot+=(G*den**(j+m)*n**(2*m))//r**(j+m)
 b=F(p,1000);c=min(F(3,5),3*b)
 return tot,F(tot,G),F(tot+6750,G)+F(18,7**3)/(c**3*(49*c)**(j-3)*b**m)
def matrix(m):
 square=m=='sq'
 val=[[0]*10 for _ in range(10)]
 count=0;dens=0;loss=0
 for e,i,j,k in labels():
  n=2*k+e; r=n if m=='abc' else e
  x=6*i+(3*e if square else 3*(j+r))
  y=6*j+3*e if square else 3*j+r
  K=1 if square else 3
  rho=x*x+K*y*y;cn=(18 if square else 12)*n*n
  z=rho+36*n*n-cn
  if z==0 or z>1296:continue
  count+=1
  dens+=G*36**3//z**3
  if z<72:
   assert z==36
   continue
  loss+=G*36**4*8*(n*n-e)//z**4+1
  factor=G*(22*z**3-50*36**3)*36**5//z**8+1
  d=[rho-cn,36*n*n,x*x-K*y*y,2*K*x*y,12*x*n,12*K*y*n,12*x*e,12*K*y*e,72*e*n,36*(e-n*n)]
  for a,t in enumerate(d):
   for b,y0 in enumerate(d):
    val[a][b]+=factor*t*y0
 return count,dens,loss,val
def pivots(m,data,pen):
 count,D,B,U=data
 sq=m=='sq'
 diag=[4,8,4,2,8,8,8,8,32,0] if sq else [6,6,F(10,3),10,4,12,4,12,24,0]
 N=[[F(diag[i] if i==j else 0) for j in range(10)] for i in range(10)]
 if not sq:
  for i,j in ([(2,7),(3,6)] if m=='aba' else [(2,5),(3,4)]):
   N[i][j]=N[j][i]=2
 cap=F('11.95')-48*(F('14.46')-F(D,G))
 A=[[cap*N[i][j]-F(U[i][j],1296*G) for j in range(10)] for i in range(10)]
 A[9][9]+=pen
 for i,wgt in [(6,F(8,5)),(7,F(8,5)*(1 if sq else 3)),(8,9)]:
  A[i][i]-=(F(B,G)+F('0.0054')*pen)*wgt
 piv=[]
 for i in range(10):
  piv.append(A[i][i])
  if piv[-1]<=0:break
  for j in range(i+1,10):
   for k in range(i+1,10):A[j][k]-=A[j][i]*A[i][k]/piv[-1]
 return piv
if __name__=='__main__':
 p=argparse.ArgumentParser()
 p.add_argument('--source',type=Path);p.add_argument('--select',action='store_true')
 args=p.parse_args()
 a,_,U=axial(80,3,0);b,L,_=axial(89,6,0)
 print('M30 M60',a,b,'U and L',float(U),float(L),'slack',float(F('17.1')*L-U**2))
 assert a==17212910573250154 and b==205180780610140445 and F('17.1')*L>U**2
 for m,fil in [('aba','MatAB'),('abc','MatABC'),('sq','MatSquare')]:
  data=matrix(m);n,d,b,M=data
  print(m,n,d,b)
  if args.source:
   raw=(args.source/(fil+'.lean')).read_text(encoding='utf8')
   l=next(l for l in raw.splitlines() if l.startswith('def total_'))
   assert list(map(int,re.findall('-?[0-9]+',l.split(':=')[1])))==[d,b]+sum(M,[])
  best=None
  for t in range(1,2001) if args.select else [dict(aba=30,abc=31,sq=123)[m]]:
   piv=pivots(m,data,t)
   if len(piv)==10 and min(piv)>0 and (not best or min(piv)>best[0]):
    best=min(piv),t,piv
  assert best and min(best[2])>0
  print('c',best[1],'pivot floors x 100:',[x*100//1 for x in best[2]])


if __name__=='__main__':
 def lo(p,t):return axial(p,t//10,t%10)[1]
 def hi(p,t):return axial(p,t//10,t%10)[2]
 for reg,pts in enumerate([[80,89,102,116,134,156,184,216,250,284,317,348,376,401,423,442,458,472,484,494,502],
                            [502,522,543,565,587,610,632,654,675,694,712,728],[728,743,764,793,838,910,1043]]):
  for l,r in zip(pts,pts[1:]):
   if reg==0:assert hi(l,30)**2<F('17.1')*lo(r,60)
   if reg==1:assert 3*hi(l,61)*hi(l,31)+4*hi(l,32)*hi(l,60)<7*lo(r,62)*lo(r,30)
   if reg==2:assert hi(l,61)*hi(l,30)<lo(r,31)*lo(r,60)
  print('axial panels checked',len(pts)-1)
 assert lo(502,61)*lo(502,30)>hi(502,31)*hi(502,60)
 assert lo(667,30)**2>F('17.1')*hi(667,60)
 assert F('.32')**6*hi(80,30)**2<F('34.2')
 assert hi(1043,30)**2<F('102.6')
 assert sum(8*(n+1)*sum(F(1,(n+k)**6) for k in range(3)) for n in range(6,36))+F(7,36**4)<F('.00409')
 print('PASS axis, tail, rigid matrices. This checks selected lemmas, not the whole proof.')


def trial(kind,N,j,expect):
 total=0
 den=6000 if kind=='hcp' else 4
 num=G*den**j
 for e in [0,1]:
  vals=range(-N,N+1)
  dz=[(3999 if kind=='hcp' else 2)*(2*k+e)**2 for k in vals]
  for i in vals:
   for l in vals:
    a=(6000*(i*i+i*l+l*l+e*(i+l))+2000*e if kind=='hcp' else (2*i+e)**2+(2*l+e)**2)
    total+=sum(num//(a+z)**j for z in dz if a+z)
 assert total==expect,(total,expect)
 c=F(3,5)
 upper=F(total+2*(2*N+1)**3,G)+F(18,N**3)/(c**3*(c*N*N)**(j-3))
 print(kind,N,j,total,float(upper))
 return F(total,G),upper
if __name__=='__main__':
 x,_=trial('hcp',80,3,1445850617295380)
 _,y=trial('hcp',18,6,1213836418152378)
 assert x*x>F('17.22212')*y
 a,b=trial('fcc',52,3,1445390132428918)
 c,d=trial('fcc',10,6,1213188019619644)
 assert F('14.4539')<=a<=b<=F('14.4545')
 assert F('12.13188')<=c<=d<=F('12.1319')
 assert F('14.4545')**2<F('17.222')*F('12.13188')
 assert F('.943')**3< c/b and d/a < F('.944')**3
 print('PASS HCP trial, FCC exclusion')


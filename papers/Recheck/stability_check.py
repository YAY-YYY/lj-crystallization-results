"""Exact secondary checks of the P9 article. Python >= 3.10, no Lean required.
Input: extracted LJ-Stability-P9 directory. No evaluation of Lean commands.
Rebuilds 373 one-variable tests from raw angular data, prices, and a list
of interval endpoints. In particular it ignores cached rows and selectors.
It does not replay the three-variable subdivision or prove analytic lemmas.
"""
from fractions import Fraction as Q
from pathlib import Path
from math import factorial as fac, lcm, isqrt
from bisect import bisect_right
from functools import lru_cache
import sys, re, json
from balls import sign, dennum
if not __debug__: raise ValueError("Run Python without -O.")
def nearfield(raw,rows,d,A,C):
 # Expand each primitive r^3 moment directly in r, using rational arithmetic.
 S=10**6
 cuts=[int(d*S)]
 for l,h,L in re.findall(r'chain_sound table (\d+) (\d+) \[([0-9, ]*)\]',raw):
  assert int(l)==cuts[-1]
  cuts.extend(map(int,re.findall(r'\d+',L)))
  cuts.append(int(h))
 assert len(cuts)==(92 if d==Q('.762') else 148) and cuts[-1]==7*S
 assert sorted(set(cuts))==cuts
 assert all( not d*S<k<7*S or k in cuts for R,*_ in rows for a in [A*S,C*S] for k in [R-a,R+a] )
 assert 2*d*S in cuts
 def plus(*args):
  from itertools import zip_longest
  return [sum(l) for l in zip_longest(*args,fillvalue=0)]
 def times(p,s):return [v*s for v in p]
 def mul(p,q):
  u=[0]*(len(p)+len(q)-1)
  for i,y in enumerate(p):
   for j,z in enumerate(q):u[i+j]+=y*z
  return u
 def moment(R,h,j,core):
  # gamma=(h^2-(r-R)^2)/(2R) on an active cap.
  g=[(h*h-R*R)/(2*R),1,-1/(2*R)]
  a=[R*R,-2*R,1]if core else[A*A-R*R,2*R,-1]
  c=2*R if core else -2*R
  gp=[1]
  for _ in range(j+1):gp=mul(gp,g)
  mix=plus(times(a,Q(1,j+1)),times(g,c/(j+2)))
  return [0]*(2-j)+times(mul(gp,mix),1/(2*A*A))
 forms=[]
 for R0,U,V,W in rows:
  R=Q(R0,S);scale=Q(R0**3,10**28)
  for core,h in enumerate([A,C]):
   m,n,t=[moment(R,h,j,core)for j in range(3)]
   p=plus(m,times(n,-3),times(t,Q(3,2)))
   coeff=[plus(times(m,U),times(p,Q(-W,2))),times(plus(m,times(n,-1)),V),times(p,Q(3*W,2))]
   forms.append((R-h,R+h,[times(q,scale)for q in coeff]))
 k=Q('19.0129699695')
 cnt=0
 for l,h in zip(cuts,cuts[1:]):
  mid=Q(l+h,2*S)
  active=[p for r,t,p in forms if r<mid<t]
  assert active
  a,b,c=[[0]*10+plus(*(p[j]for p in active))for j in range(3)]
  a[1]+=k;a[7]-=2*k;b[0]+=12;b[6]-=12
  left=[-1];right=[1]if mid>=2*d else[0,1/(2*d)]
  center=times(plus(left,right),Q(1,2))
  def coeff(p,q):
   return plus(a,times(mul(b,plus(p,q)),Q(1,2)),mul(c,mul(p,q)))
  for p,q in [(left,center),(center,right)]:
   for u,v in [(p,p),(p,q),(q,q)]:
    Z=coeff(u,v)
    assert len(Z)<=21
    M=lcm(*(t.denominator for t in Z))
    sign([int(t*M)for t in Z],S,l,h);cnt+=1
 print('nearfield',d, len(cuts)-1,'panels,',cnt,'polynomial tests of degree at most 20')


def probe(root,tight):
 d,A,C,b,tax,filename,n=(('.763','.539441','.223559','8.87','782.7','Tight/Certificate',40)
  if tight else ('.762','.538734','.223266','8.7','787.6','SepCertificate',23))
 d,A,C,b,tax=map(Q,(d,A,C,b,tax))
 assert A+C==d and 2*A*A<=d*d and d>A>C>0
 raw=(root/'LJ'/(filename+'.lean')).read_text(encoding='utf-8-sig')
 rows=[tuple(map(int,r)) for r in re.findall(r'⟨(\d+),\s*(\d+),\s*(-?\d+),\s*(-?\d+)⟩',raw)]
 assert len(rows)==n
 nearfield(raw,rows,d,A,C)
 mass=J=Q(0)
 for R0,U,V,W in rows:
  R=Q(R0,10**6)
  assert R>=A and U+W>=abs(V) and (3*W<=abs(V) or V*V<=3*W*(2*U-W))
  factor=Q(R0**3,10**28)
  mass+=factor*U
  T=(d-R)**2;h=2*d*R
  # v=1-cos(theta); integrate the quadratic weight against base and core separately.
  for r,b0,b1 in ((A,A*A-T,-h),(C,T,h)):
   v=max(0,(r*r-T)/h)
   assert v<=2
   for j,c in enumerate([U+V+W,-V-3*W,Q(3*W,2)]):
    J+=factor*c/(2*A*A)*(b0*Q(v**(j+1),j+1)+b1*Q(v**(j+2),j+2))
 k=Q('19.0129699695')
 assert 2*k*d>12 and 2*k+Q(12,7)<40 and (Q(1,7)+2/d)**3 <22
 tail=40*(Q(7600,7**6)+Q(484,7600))
 a0=12/d**13+k/d**12-Q(1,10);a1=12/d**7+2*k/d**6
 vertex=a1/(2*k*b);fmin=a0-a1*a1/(4*k*b)
 if tight:assert vertex<Q('.992')<(Q(762,763))**6
 need=fmin+(k*b*(Q('.992')-vertex)**2 if tight else 0)
 assert mass-J<tax and tail<Q('5.2') and need>tax+Q('5.2')
 print('probe',n,'mass J rest tail vertex fmin demand:',*(format(float(z),'.10f') for z in [mass,J,mass-J,tail,vertex,fmin,need]))
def chord():
 pi=Q('3.14159265358979')
 for h,ns in [('.162',[7,15,19,9,18,29]),('.381',[2,6,8,3,7,12])]:
  gaps=[]
  for beta,n in zip([40,80,100,50,95,150],ns):
   x=pi/n
   lower=sum((-1)**i*x**(2*i+1)/fac(2*i+1) for i in range(8))
   gaps.append(Q(beta,100)*lower-Q(h))
  assert min(gaps)>0
  print('chord',h,'gaps:',*[f'{float(g):.8f}'for g in gaps])
def staircase(p):
 # The linear pieces are functions of squared distance. Control heap at right endpoint.
 def up(q):
  m=10**14
  return Q(1+isqrt(q.numerator*m*m//q.denominator),m)
 d=Q('.762')
 for h,ns,bar in [(Q('.162'),[7,15,19,9,18,29],Q('3.777415')),(Q('.381'),[2,6,8,3,7,12],Q('16.422469'))]:
  parts=[]
  for (A,B,P),n in zip(p['rows'][2:],ns):
   peak=0; cost=Q(0)
   for j in reversed(range(len(P)-1)):
    if P[j]<=peak: continue
    w=Q(P[j]-peak,10**24)
    L2=Q(p['knots'][j+1],10**10)
    ell=up(Q(B,100)**2+Q(A,100)**2*L2)
    cost+=w/(2*n)*(1+2*(h+ell)/d)**3*(1+2*up(L2)/d)**3
    peak=P[j]
   parts.append(cost)
  print("staircase",h,'sum',float(sum(parts)),'parts:',*(f'{float(g):.8f}'for g in parts))
  assert sum(parts)<bar


def tree_counts(data):
 from itertools import combinations_with_replacement as cr
 tree=data['tree']
 labels={','.join(map(str,k))for k in cr(range(24),3)}|{f'{i},{j},-1'for i,j in cr(range(24),2)}
 assert set(tree)==labels
 def visit(t):
  if isinstance(t[1],int):
   assert len(t)in (2,3)
   return 1,0,int(len(t)==3)
  assert len(t)==3 and t[0]in (0,1,2)
  a,b,c=visit(t[1]);d,e,f=visit(t[2])
  return a+d,1+max(b,e),c+f
 H={k:visit(t)for k,t in tree.items()}
 assert sum(n for n,_,_ in H.values())==8937
 print('triangles, counting only: roots, outer/inner leaves, max depth, nonsplit roots, planned leaves',
       len(H),*[sum(x for k,(x,y,z)in H.items() if k.endswith('-1')==c) for c in [True,False]],
       max(v[1]for v in H.values()),sum(v[0]==1 for v in H.values()),sum(v[2]for v in H.values()))


def dot(a,b):return sum(x*y for x,y in zip(a,b))
def check(root,plot=None):
 probe(root,False);probe(root,True);chord()
 def get(path):return json.loads((root/path).read_bytes())
 a=get('price9/axis.json'); c=get('price7/angular.json');p=get('price7/prices.json')
 staircase(p)
 tree_counts(get("price7/subdivision.json"))
 poly=a['p'];g=a['denom'];ts=a['terms']; L=a['L'];s=Q(18,5);d=Q('.762')
 assert len(poly)==86 and g==10**8 and len(a['spec'])==27
 assert (a['a'],a['b'])==(L/s**12,2*L/s**6) and L>0
 for l,h in zip([0]+a['spec'],a['spec']+[None]):
  assert h is None or l<h
  sign(poly,g,l,h)
 D,N=dennum(poly)
 assert N[0]==a['k0']
 assert [q['S'] for q in ts]==[12926067,12978150,12995016,13007996]
 cost=0
 for q in ts:
  assert q['case']=='price7' and q['H']>0 and len(q['ref'])==25
  assert 763**2*q['S']>=762**2*3600**2
  cost+=q['H']*dot(q['ref'],q['ref'])
  print('scale',q['S'],'integer excess',763**2*q['S']-762**2*3600**2,'part',float(Q(q['H']*dot(q['ref'],q['ref']),2*L)))
 assert cost==a['cost']
 ratio=Q(N[0]+cost,2*L)
 assert ratio==Q(*a['bound'])==Q(1774924028686808322153834752203779694327509898611,200000000000000000000000000000000000000000000000)
 assert Q('8.87')<=ratio<Q('8.874620143434042')
 print('P9 exact',ratio,'K0/(2L)',float(Q(N[0],2*L)),'extra',float(Q(cost,2*L)))
 print('gap to printed bound',Q('8.874620143434042')-ratio)
 assert len(c['rows'])==20 and len(c['e'])==25 and all(len(y)==49 and all(len(l)==25 for l in y) for y in c['rows'])
 E=[k*k for k in c['e']]; assert E==sorted(set(E)) and E[0]==762**2
 assert len(p['knots'])==79 and len(p['rows'])==8 and all(len(P)==79 and min(P)>=0 and P[-1]==0 for _,_,P in p['rows'])
 knots=[Q(k,10**4) for k in p['knots']];assert knots==sorted(set(knots)) and knots[0]==E[0]
 # Compute A(r) as a polynomial in X=(1000r)^2. The Gram expansion sums
 # the coefficients of three basis polynomials and an odd-order factor X.
 @lru_cache(None)
 def A(i,k):
  ans=[Q(0)]*6
  if i==24:return ans
  e,f=E[i:i+2];h=f-e
  basis=([f*h,-h,0],[-e*h,h,0],[-e*f,e+f,-1])
  for ell,rows in enumerate(c['rows']):
   b=[rows[i],rows[i+1],rows[i+25]]
   for t,v in enumerate(b):
    if not ell:
     w=2*dot(v,ts[k]['ref'])
     for u,z in enumerate(basis[t]):ans[u]+=Q(w*z,h*h)
    for j in range(t+1):
     w=dot(v,b[j])*(1 if j==t else 2)
     if w:
      for u,z in enumerate(basis[t]):
       for l,zz in enumerate(basis[j]):ans[u+l+ell%2]+=Q(w*z*zz,h**4)
  return ans
 def G(X):
  # Pick a branch in the open cell. Each hinge and each price knot is audited below.
  out=[Q(0)]*3
  idx=bisect_right(knots,X)-1
  for alpha,beta,row in p['rows']:
   if idx==78:continue
   if not (row[idx] or row[idx+1]):continue
   m=Q(row[idx+1]-row[idx])/(knots[idx+1]-knots[idx]);b=row[idx]-m*knots[idx]
   C=1-(Q('.09') if beta else Q(0));slope=Q(0)
   for t in [alpha,100-alpha]:
    B=1-2*Q(beta,100)**2/d**2;H=-2*Q(t,100)**2/762**2
    if B+H*X>0:C-=B;slope-=H
   for j,z in enumerate([b*C,b*slope+m*C,m*slope]):out[j]+=10**6*z
  for b,t in [(Q('1.18'),Q('3.8')),(Q('1.09'),Q(127,15))]:
   if X<b*762**2:out[0]+=10**30*t*b;out[1]-=10**30*t/762**2
  return out
 breaks=set(knots+E+[Q('1.18')*762**2,Q('1.09')*762**2])
 for alpha,beta,row in p['rows']:
  for t in [alpha,100-alpha]:
   breaks.add((d*d/2-Q(beta,100)**2)*10**6/Q(t,100)**2)
 def fee(l,h):
  R=[Q(0)]*6
  for k,q in enumerate(ts):
   S=q['S'];low=l*S;high=None if h is None else S*h
   assert low>=E[0]
   vals=[low]+sorted(b for b in breaks if b>low and (high is None or b<high))+[high]
   VV=None
   for x,y in zip(vals,vals[1:]):
    X=x+1 if y is None else (x+y)/2
    F=list(A(bisect_right(E,X)-1,k))
    for j,z in enumerate(G(X)):F[j]+=z
    assert VV is None or VV==F,(k,x,y)
    VV=F
   for j,z in enumerate(VV):R[j]+=q['H']*z*S**j
  return R
 if plot:plot.write('r,V,K_over_L,F_over_L,slack\n')
 count=0;start=(Q('.763')/s)**2
 assert len(a['panels'])==333
 for i,panel in enumerate(a['panels']):
  den=panel['den']; low=panel['low'];high=panel['high']
  assert den>0 and Q(low,den)==start
  start=Q(high,den) if high is not None else None
  F=fee(Q(low,den),start)
  if plot:
   lo=Q(low,den);hi=Q(high,den) if high is not None else Q(4)
   n=12 if high is not None else 70
   for j in range(n):
    x=lo+(hi-lo)*j/n
    def at(z):
     t=z[-1]
     for y in z[-2::-1]:t=t*x+y
     return t
    K=Q(at(N),L*at(D));G0=at(F)/L;V0=(s*s*x)**-6-2*(s*s*x)**-3
    assert V0>=K+G0
    plot.write(','.join(map(str,[float(s)*float(x)**.5,float(V0),float(K),float(G0),float(V0-K-G0)]))+'\n')
  M=lcm(*[x.denominator for x in F])
  FF=[int(x*M)for x in F]
  R=[0]*(len(D)+11)
  for j,z in enumerate(D):
   R[j]+=M*a['a']*z;R[j+3]-=M*a['b']*z;R[j+6]-=M*N[j]
   for k,t in enumerate(FF):R[j+6+k]-=t*z
  while len(R)>1 and not R[-1]:R.pop()
  for x,y in zip([low]+panel['cuts'],panel['cuts']+[high]):
   assert y is None or x<y
   sign(R,den,x,y)
   count+=1
 assert start is None and count==373
 print('Verified 28 spectral pieces and',count,'radial pieces including the last ray.')
if __name__=='__main__':
 if len(sys.argv)>2:
  with open(sys.argv[2],'w',encoding='utf8') as out:check(Path(sys.argv[1]),out)
 else:check(Path(sys.argv[1]))


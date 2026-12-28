"""Recompute the seven coordination inequalities with exact Python integers.
Required input: Ball*.lean files are used only as plain lists of numbers.
Usage: python balls.py path/to/HCP-Lean/LJ   (no Lean needed).
"""
import sys,re,math
from fractions import Fraction as F
from math import comb,factorial as fact
from pathlib import Path
assert __debug__
def sign(p,g,l,r):
 # Homogeneous Horner evaluation at x=(l+r*z)/(g+g*z), or x=l/g+z.
 a=[p[-1]]
 for i,x in enumerate(reversed(p[:-1]),1):
  A=[l*y for y in a]+[0];h=g if r is None else r
  for j,y in enumerate(a):A[j+1]+=h*y
  a=A
  if not x:continue
  c=x*g**i
  if r is None:a[0]+=c
  else:
   for j in range(i+1):a[j]+=c*comb(i,j)
 assert min(a)>=0,(g,l,r)
def dennum(p):
 n=len(p)
 D=[comb(n,i) for i in range(n+1)]
 N=[0]*(n+1)
 for j,c in enumerate(p):
  for k in range(0,j//2+1):
   w=c*fact(j)*(-1)**k*comb(j+1,2*k+1)
   for l in range(n-j):N[k+l]+=w*comb(n-j-1,l)
 assert N[0]==sum(c*fact(i+1) for i,c in enumerate(p))
 return D,N
def sub(poly,a,b,m):
 D,N=dennum(poly)
 P=[0]*(len(D)+6)
 for j,q in enumerate(D):
  P[j]+=a*q;P[j+3]-=b*q;P[j+6]+=m*q-N[j]
 return P
def readrow(s,n):
 return re.search('(?m)^def '+n+r' : .*? := (.*)$',s)[1]
def details(s,tag):
 expr=re.search('(?m)^theorem '+tag+r' : cover (.*?) = true',s)[1]
 den,end,lst=re.search(r'(\d+) (none|\(some \d+\)) (\d+) ',expr).groups()
 cuts=list(map(int,re.findall(r'\d+',readrow(s,tag+'Cuts'))))
 return int(den),[int(lst)]+cuts+[None if end=='none' else int(end[6:-1])]
def run(parent):
 for r,expected in zip([872,891,1080,1100,1135,1150,1230],[9858,18822,80688,90887,100280,102328,110085]):
  s=(parent/('Ball%d.lean'%r)).read_text(encoding='utf8')
  p=list(map(int,re.findall('-?[0-9]+',readrow(s,'p'))))
  a,b,m,L=[int(readrow(s,n)) for n in ['a','b','m','L']]
  k0=sum(c*fact(j+1) for j,c in enumerate(p))
  assert L>0 and m!=0 and k0==int(re.search('atZero p 0 = ([0-9]+)',s)[1])
  axes=[]
  for tag,P in [('spec',p),('inside',sub(p,a,b,m)),('outside',sub(p,a,b,0))]:
   g,cuts=details(s,tag);assert g>0
   for l,h in zip(cuts,cuts[1:]):
    assert h is None or l<=h
    sign(P,g,l,h)
   axes.append((F(cuts[0],g),None if cuts[-1] is None else F(cuts[-1],g),len(cuts)-1))
  z=axes[1][1]
  assert axes[0][:2]==(0,None) and axes[1][0]==0 and axes[2][:2]==(z,None)
  invs2=z/F(r,1000)**2
  assert a==L*invs2**6 and b==2*L*invs2**3
  q=(F('17.22')*L-k0)/m
  assert q*10000//1==expected
  print(r,'degree',len(p)-1,'s^2',1/invs2,'pieces',*[i[2] for i in axes], 'integer test', '<=' if m<0 else '>=',math.floor(q) if m<0 else math.ceil(q))
if __name__=='__main__':run(Path(sys.argv[1]))


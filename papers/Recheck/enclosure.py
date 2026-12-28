"""Final rational interval propagation from Table A.2, not the input moment sums."""
from fractions import Fraction as Q
if not __debug__:raise ValueError("Run without -O.")
def interval(a,b,scale=10**11):return Q(a,scale),Q(b,scale)
s,t=interval(1445896947414,1445896947415)
u,v=interval(723575762293,723575762300)
m,n=interval(1213912946367,1213912946369)
w,y=interval(607483117728,607483117730)
f=(w*s-v*n,y*t-u*m)
assert -Q(1,10**9)<=f[0]<=f[1]<=Q(1,10**9)
print("F(b0)",f, list(map(float,f)))
assert -7*6*Q('14.4')+3*Q('6.2')*Q('7.7')+4*Q('7.7')*Q('12.2')<-80
B=Q('.666479002488');eps=Q(1,80*10**9)
assert Q('.665')<B-eps<B+eps<Q('.667')
assert Q('.81638165246')**2<=B-eps<B+eps<=Q('.81638165248')**2
assert 3*15*Q(1,10**9)/10**2<Q(1,10**9)
eta=Q(1,10**19)
assert eps*Q(1,10**9)<eta
A=(-t**2/(2*m)-eta,-s**2/(2*n)+eta)
print("energy enclosure",*map(float,A))
assert Q('-8.61107045939')<=A[0]<=A[1]<=Q('-8.61107045935')
d3=3*Q('7.7')*eps;d6=6*Q('6.2')*eps
assert s-d3>0
a6=((m-d6)/(t+d3),(n+d6)/(s-d3))
print('a^6 enclosure',*map(float,a6))
assert Q('.97127385934')**6<=a6[0]<=a6[1]<=Q('.97127385938')**6
print('PASS: F, h, a, energy from stated inputs, using only rational inequalities')


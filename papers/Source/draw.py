"""Rebuild the vector diagrams using Python 3, numpy, matplotlib. Optional Chinese font via LJ_CJK_FONT."""
from pathlib import Path
import numpy as np
from math import pi,sqrt,cos,sin,atan2,exp
import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib import font_manager as fm
from matplotlib.patches import Circle,Rectangle,Polygon,Arc,FancyArrowPatch,FancyBboxPatch
import matplotlib.patheffects as pe
import os,sys,itertools as it, json,logging
logging.getLogger('fontTools.subset').setLevel(logging.ERROR)
BASE=Path(__file__).resolve().parent
OUT=BASE/'figures';OUT.mkdir(exist_ok=True)
DRAFT=BASE/'scans';DRAFT.mkdir(exist_ok=True)
if os.environ.get('LJ_CJK_FONT'):
 fm.fontManager.addfont(os.environ['LJ_CJK_FONT'])
 fn=fm.FontProperties(fname=os.environ['LJ_CJK_FONT']).get_name()
else:
 fn=next((k for k in ['Microsoft YaHei','Noto Sans CJK SC','Source Han Sans SC','PingFang SC','SimHei'] if k in {i.name for i in fm.fontManager.ttflist}),'DejaVu Sans')
mpl.rcParams.update({'font.family':['DejaVu Sans',fn],'mathtext.fontset':'stix','font.size':10,'axes.unicode_minus':False,'lines.solid_capstyle':'round','pdf.fonttype':42,'pdf.compression':8,'xtick.labelsize':8.4,'ytick.labelsize':8.4,'axes.linewidth':.7,'axes.labelsize':9,'figure.facecolor':'white','axes.facecolor':'white','legend.frameon':False})
ink='#162F40';mut='#516B7C';pale='#DBE5EA';light='#EFF4F6';teal='#087267';sea='#62B9A8';blue='#215F91';sky='#8DBADB';rust='#BE501F';gold='#E09337';plum='#864F87'
T=teal
v=np.array
u=v([1.,0.]);w=v([.5,sqrt(3)/2]);p=(u+w)/3
t=np.linspace(0,2*pi,400)
def txt(a,x,y,s,c=ink,ha='center',va='center',size=10.4,halo=True,**kw):
 h=a.text(x,y,s,ha=ha,va=va,fontsize=size,color=c,zorder=13,**kw)
 if halo:h.set_path_effects([pe.withStroke(linewidth=2.7,foreground='white')])
 return h
def line(a,P,Q,c=mut,l=1.1,ls='-',z=3):
 a.plot(*np.array([P,Q]).T,color=c,lw=l,ls=ls,zorder=z)
def arr(a,P,Q,c=ink,l=1.1,dbl=False,ls='-',sh=0,ms=10,curve=0):
 a.add_patch(FancyArrowPatch(P,Q,arrowstyle='<->' if dbl else '-|>',color=c,mutation_scale=ms,lw=l,linestyle=ls,shrinkA=sh,shrinkB=sh,connectionstyle='arc3,rad='+str(curve),zorder=8))
def ring(a,q,r,c=mut,fc='none',l=1.,ls='-',z=1,alpha=1):
 a.add_patch(Circle(q,r,ec=c,fc=fc,linewidth=l,linestyle=ls,zorder=z,alpha=alpha))
def dot(a,P,c=teal,r=34,m='o',edge='white',z=9,l=.65):
 X=np.atleast_2d(P).T
 a.scatter(*X,s=r,color=c,edgecolor=None if m=='x' else edge,marker=m,zorder=z,linewidth=l)
def poly(a,pts,fc=light,ec=mut,l=.85,ls='-',alpha=1,z=2):
 a.add_patch(Polygon(pts,closed=True,fc=fc,ec=ec,lw=l,ls=ls,zorder=z,alpha=alpha))
def geo(a,X,Y):
 a.set_xlim(*X);a.set_ylim(*Y);a.set_aspect('equal',adjustable='box');a.axis('off')
def graph(a,x,y,xl='',yl=''):
 for k in ['right','top']:a.spines[k].set_visible(False)
 for k in ['left','bottom']:a.spines[k].set_color(mut)
 a.set_xlim(*x);a.set_ylim(*y);a.tick_params(colors=mut,length=2.7,pad=3)
 a.grid(axis='y',lw=.55,color=pale);a.set_axisbelow(True)
 if xl:a.set_xlabel(xl,labelpad=1.6,color=ink)
 if yl:a.set_ylabel(yl,labelpad=2.3,color=ink)
def new(names,h=2.84,g=False,wh=None,top=.855):
 n=len(names); f=plt.figure(figsize=(6.2,h))
 figaxes=[]
 widths=np.array(wh or [1]*n);widths=widths/widths.sum()
 f.subplots_adjust(0,0,1,1)
 for j,title in enumerate(names):
  x=widths[:j].sum();dx=widths[j]
  chart=g if type(g)==bool else g[j]
  a=f.add_axes([x+(.083 if chart else .012),.18 if chart else .032,dx-(.115 if chart else .024),top-(.203 if chart else .041)])
  if title:
   f.text(x+.014,.942,chr(65+j) if n>1 else '',color=T,size=10.2,weight='bold',ha='left',va='center')
   f.text(x+(.05 if n>1 else .013),.942,title,color=ink,size=10.0,ha='left',va='center')
   if j:f.add_artist(plt.Line2D([x,x],[.067,.964],transform=f.transFigure,lw=.6,color=pale))
  figaxes.append(a)
 return [f]+figaxes
def save(f,name):
 f.savefig(OUT/(name+'.pdf'),metadata={'Creator':'LJ proof figures','CreationDate':None,'ModDate':None})
 f.savefig(DRAFT/(name+'.png'),dpi=123)
 plt.close(f)
def gridpoints(U=u,V=w,offset=(0,0),n=5):
 return np.array([i*U+j*V+offset for i in range(-n,n+1) for j in range(-n,n+1)])
def mesh(a,U=u,V=w,shift=(0,0),n=5,diag=False):
 for P in gridpoints(U,V,shift,n):
  for d in ([U,V,V-U] if diag else [U,V]):line(a,P,P+d,pale,.58,z=0)
def dim(a,P,Q,label,offset=(0,0),c=ink,**kw):
 arr(a,P,Q,c,dbl=True,ms=9);xy=(v(P)+v(Q))/2+offset
 txt(a,*xy,label,c,**kw)
def curve(a,x,y,c=teal,l=1.8,ls='-',**k):a.plot(x,y,c=c,lw=l,ls=ls,**k)
def dash(a,P,Q,c=mut,l=.95):line(a,P,Q,c,l,(0,(3,3)))
def note(a,x,y,s,c=ink,**k):return txt(a,x,y,s,c,size=9.05,**k)
def crop_scatter(a,P,c,r=32,m='o'):
 x0,x1=a.get_xlim();y0,y1=a.get_ylim()
 dot(a,[q for q in P if x0+.08<q[0]<x1-.08 and y0+.08<q[1]<y1-.08],c,r,m)
def projection(q,az=.43,el=.51):
 x,y,z=np.array(q).T
 return np.array([x*cos(az)-y*sin(az),z*cos(el)-(x*sin(az)+y*cos(az))*sin(el)]).T
def closestlines(a,X,R,proj,c=mut,l=.8):
 for P,Q in it.combinations(X,2):
  if np.linalg.norm(P-Q)<R:line(a,proj(P),proj(Q),c,l)
def tri_layers(a,seq,face=False):
 geo(a,(-1.88,1.88),(-1.38,1.38))
 points=gridpoints(n=4)
 for P in points:
  for d in (u,w,w-u):line(a,P,P+d,pale,.62,z=0)
 crop_scatter(a,points,mut,42)
 if face:poly(a,[[0,0],u,w],'#E4F2EF',teal)
 crop_scatter(a,points+p,teal,39,'^')
 if seq=='ABC':crop_scatter(a,points-p,rust,30,'s')
 else:
  for x,y in points:
   if abs(x)<1.79 and abs(y)<1.26:ring(a,(x,y),.104,rust,l=1.15,z=11)
def common():
 global T
 T=teal
 f,a,b=new(['势阱与零点','一对粒子的作用力'],2.9,True)
 x=np.linspace(.816,2.43,650); y=x**-12-2*x**-6
 graph(a,(.8,2.42),(-1.25,1.55),r'$r$',r'$V(r)$')
 curve(a,x,y);a.axhline(0,c=mut,lw=.8);dash(a,(1,0),(1,-1));dot(a,[(2**(-1/6),0),(1,-1)],rust,24)
 txt(a,1.17,.41,r'$2^{-1/6}$',rust);arr(a,(1.08,.29),(.904,.035),rust,.8,ms=8)
 txt(a,1.42,-1.01,r'$(1,-1)$',teal)
 graph(b,(.84,2.42),(-3.,5.),r'$r$',r'$-V^\prime(r)$')
 b.axhline(0,c=mut,lw=.8);curve(b,x,12*(x**-13-x**-7),blue)
 b.axvline(1,ls=':',lw=.8,c=mut);txt(b,1.21,3.2,'排斥',rust,size=9.6)
 txt(b,1.64,-1.92,'吸引',blue,size=9.6);dot(b,(1,0),blue,20)
 save(f,'potential')
 f,a,b=new(['六个点的配对方式','盒子增大时的配对比例'],2.86,[False,True])
 geo(a,(-.58,5.67),(-.84,3.86))
 for j,k in enumerate([0,1,3]):
  y=3-j*1.56
  for i in range(6):dot(a,(i,y),teal if i<6-k else '#C3CED4',35)
  if k:
   for i in range(6-k):arr(a,(i,y+.09),(i+k,y+.09),rust,1,curve=-.38,ms=7)
  txt(a,2.5,y-.41,r'$k='+str(k)+r'\quad '+str(6-k)+'/6$',mut,size=10)
 graph(b,(1,31),(0,1.05),r'$2n+1$',r'$P_n$')
 vals=np.arange(1,32,2)
 for k,c in zip([1,3,6],[teal,blue,rust]):
  curve(b,vals,np.maximum(1-k/vals,0),c,l=1.5,marker='.',ms=3.5,label='$k='+str(k)+'$')
 b.legend(loc='lower right',fontsize=8.3)
 save(f,'translate')
 f,a,b=new(['同一高度的球面带','等面积投影的含义'],2.92,[False,True])
 geo(a,(-1.54,1.54),(-1.2,1.25))
 ring(a,(0,0),1,mut,light,l=1)
 z0,z1=.2,.53
 for z in np.linspace(z0,z1,50):line(a,(-sqrt(1-z*z),z),(sqrt(1-z*z),z),sky,1.5)
 for z in [z0,z1,0]:
  r=sqrt(1-z*z);curve(a,r*np.cos(t),z+.103*r*np.sin(t),blue if z else mut,.84)
 arr(a,(0,-1.08),(0,1.21),ink);txt(a,.13,1.11,'$z$')
 dim(a,(1.07,z0),(1.07,z1),r'$\Delta z$',(.21,0),rust)
 arr(a,(0,0),(sqrt(1-z1*z1),z1),teal,1.3);txt(a,.47,.09,r'$\omega$',teal)
 graph(b,(0,14),(-.39,1.12),r'$u$',r'$\sin u\,/\,u$')
 b.axhline(0,c=mut,lw=.8);x=np.linspace(0,14,400)
 curve(b,x,np.sinc(x/pi),blue);dot(b,(0,1),rust,30)
 b.set_xticks([0,pi,2*pi,3*pi,4*pi],['$0$','$\\pi$','$2\\pi$','$3\\pi$','$4\\pi$'])
 txt(b,8,.69,r'$\frac{1}{2}\int_{-1}^{1}\cos(uz)\,dz$',blue,size=12)
 save(f,'sinc')
 f,a,b=new(['端点为正仍可能漏掉负值','把一段化到非负半轴'],2.95,True)
 x=np.linspace(0,2,251);graph(a,(0,2),(-.4,.93),'$x$','$Q(x)$')
 curve(a,x,(x-1)**2-.25,rust);a.axhline(0,c=ink,lw=.72)
 a.fill_between(x,np.minimum(0,(x-1)**2-.25),0,color='#FCE5D4')
 dot(a,[(0,.75),(2,.75)],teal,32);txt(a,1,.55,'$Q=(x-1)^2-1/4$',rust)
 graph(b,(0,8),(0,2.1),r'$z$',r'$x$')
 x=np.linspace(0,8,250);curve(b,x,2*x/(1+x),blue);b.axhline(2,c=mut,lw=1,ls='--')
 dash(b,(1,1),(1,0));dot(b,(1,1),rust,23);txt(b,4.8,.69,r'$x=\frac{2z}{1+z}$',blue,size=12)
 save(f,'interval')


def hcp1():
 global T
 T=teal
 f,a,b=new(['两套相同的平移格','同一点集可换晶胞'],2.98)
 U=v([1.35,.08]);V=v([.32,1.13]);d=.30*U+.48*V
 for ax in a,b:
  geo(ax,(-.66,3.32),(-.89,2.01))
  mesh(ax,U,V);crop_scatter(ax,gridpoints(U,V),teal,38)
 crop_scatter(a,gridpoints(U,V,d),rust,36,'D')
 poly(a,[(0,0),U,U+V,V],'#E1F0ED',teal,l=1.1)
 arr(a,(0,0),d,rust,sh=2);txt(a,.04,.36,'$d$',rust)
 txt(a,1,-.23,'$L$',teal);txt(a,1.68,1.66,'$d+L$',rust)
 poly(b,[(0,0),U,U+V,V],'#E1F0ED',teal,l=1.1)
 poly(b,[(0,0),U,2*U+V,U+V],'none',rust,l=1.4)
 arr(b,(0,0),U+V,rust,sh=3);txt(b,.47,.71,'$u+v$',rust)
 txt(b,.7,-.14,'$u$',teal);txt(b,.02,.65,'$v$',teal)
 save(f,'a-cell')
 f,a,b=new(['三角层中的两类孔位','隔层复位与轴比'],3.04)
 geo(a,(-1,2.1),(-.95,1.52));mesh(a,diag=True)
 poly(a,[[0,0],u,w],'#DEF0EB',teal)
 poly(a,[u,w,u+w],'#F9E8DC',rust)
 crop_scatter(a,gridpoints(),mut,43)
 dot(a,p,teal,53,'^');dot(a,2*p,rust,39,'s')
 for q,m,c,off in [(v([0,0]),'0',ink,(-.11,-.16)),(p,'p',teal,(-.18,.04)),(2*p,'2p',rust,(.24,0)),(u,'f_1',ink,(.16,-.12)),(w,'f_2',ink,(-.15,.15))]:
  txt(a,*(q+off),'$'+m+'$',c)
 geo(b,(-1.72,2.22),(-.54,2.44))
 for j in range(3):
  y=.948*j;col=teal if j%2==0 else rust
  line(b,(-1.25,y),(1.27,y),pale,1.4)
  dot(b,[(i+.5*(j%2),y) for i in ([-1,0] if j%2 else [-1,0,1])],col,73,'D' if j%2 else 'o')
  txt(b,-1.48,y,'ABA'[j],col)
 dash(b,(0,0),(0,1.896));dim(b,(1.65,0),(1.65,1.896),'$2ah$',(.27,0),blue)
 dim(b,(.91,.02),(.91,.93),'$ah$',(-.19,0),rust)
 dim(b,(-1,-.31),(0,-.31),'$a$',(0,0),teal)
 save(f,'a-hole')
 f,a,b=new(['实空间中的 HCP（斜投影）','一个中心及其十二个最近邻'],3.25)
 geo(a,(-2.02,2.1),(-1.98,1.92));geo(b,(-1.55,1.55),(-1.39,1.52))
 proj=lambda q:projection(q,-.32,.47)
 for j in [-1,0,1]:
  pts=[np.r_[r+((j+1)%2)*p,j*sqrt(2/3)] for r in gridpoints(n=2) if np.linalg.norm(r)<1.15]
  for x1,x2 in it.combinations(pts,2):
   if np.linalg.norm(x1-x2)<1.01:line(a,proj(x1),proj(x2),teal if j else rust,.8,z=2+j)
  dot(a,proj(pts),teal if j else rust,64,'o' if j else 'D',z=3+j)
  txt(a,-1.81,.88*j,'B' if not j else 'A',teal if j else rust)
 for j,col,m in [(-1,rust,'v'),(0,teal,'o'),(1,blue,'^')]:
  pts=[np.r_[r+(j%2)*p,j*sqrt(2/3)] for r in gridpoints(n=2) if abs(np.linalg.norm(np.r_[r+(j%2)*p,j*sqrt(2/3)])-1)<.001]
  for q in pts:line(b,(0,0),proj(q),col,1.1)
  closestlines(b,pts,1.01,proj,pale,.85);dot(b,proj(pts),col,60,m)
 dot(b,(0,0),ink,49);txt(b,0,1.32,'上层 3',blue,size=9);txt(b,0,-1.24,'下层 3',rust,size=9)
 txt(b,-1.15,.66,'面内 6',teal,size=9)
 save(f,'a-crystal')
 f,a,b=new(['同一构型只改变尺度','换成变量后得到抛物线'],2.98,True)
 graph(a,(.82,1.36),(-9.2,7.4),r'$\lambda$','$e$')
 X=np.linspace(.82,1.36,401);Y=lambda x:6*x**-12-12*x**-6
 curve(a,X,Y(X));a.axhline(0,lw=.75,c=mut);dot(a,(1,-6),rust,29);dash(a,(1,-6),(1,0))
 txt(a,1.16,3.88,r'$S_6=S_{12}=12$',teal)
 graph(b,(0,2.15),(-8,3.4),r'$x=\lambda^{-6}$','$e$')
 X=np.linspace(0,2.15,300);curve(b,X,6*(X-1)**2-6,blue);b.axhline(0,lw=.75,c=mut)
 dim(b,(1,-6),(1,0),'$6$',(.11,0),rust);txt(b,1,1.67,r'$6(x-1)^2-6$',blue)
 save(f,'a-scale')
 f,a,b=new(['奇层与偶层的轴向距离','轴向层号与相对变化率'],2.95,[False,True])
 geo(a,(-1.46,1.58),(-.59,2.21))
 for j in range(3):
  line(a,(-1.25,j*.82),(1.36,j*.82),pale,.9)
  dot(a,[(i+.5*(j%2),j*.82) for i in [-1,0,1] if abs(i+.5*(j%2))<1.3],teal if j%2==0 else rust,52)
 for k,x in [(1,.5),(2,-1)]:
  line(a,(0,0),(x,k*.82),teal if k==2 else rust,1.3);dash(a,(x,0),(x,k*.82))
 txt(a,-.79,.46,'$n=2$',teal);txt(a,.62,.29,'$n=1$',rust)
 txt(a,.03,-.32,r'$q=\rho+b n^2$')
 graph(b,(.4,1.0),(-.08,1.8),'$b$',r'$n^2/q$')
 x=np.linspace(.4,1,120)
 for m,r,c in [(0,1,teal),(1,1/3,rust),(2,1,blue)]:
  curve(b,x,m*m/(r+x*m*m),c,l=1.45,label='$n='+str(m)+'$')
 b.legend(loc='center right',fontsize=8.4,bbox_to_anchor=(1,.292))
 save(f,'a-moment')
 f,a,b=new(['全域符号链（分段示意）','一个端点上界与下界'],3.07,[False,True])
 a.set_xlim(-.18,5.36);a.set_ylim(-.42,2.9);a.axis('off')
 for j in range(6):
  x=j;dash(a,(x,.65),(x,2.18),pale)
  txt(a,x,.35,['$0$','$.08$','$.502$','$b_*$','$.728$','$1.043$'][j],ink,size=9.45)
 arr(a,(0,.65),(5.2,.65),ink)
 txt(a,5.13,.14,'$b$',mut)
 for i,col,lab in [(0,mut,'左尾'),(1,mut,'分段'),(2,teal,'下降'),(3,rust,'上升'),(4,rust,'上升')]:
  txt(a,i+.5,1.05,lab,col,size=8.8)
  if i in (2,3,4):arr(a,(i+.08,1.49+.49*(i==2)),(i+.92,1.98-.49*(i==2)),col,l=1.5)
  else:line(a,(i+.06,1.83),(i+.88,1.83),mut,1.2)
 txt(a,2.91,2.57,"$F'<0$",teal);txt(a,4.52,2.57,'$F<0$',rust)
 graph(b,(.08,.089),(37,57),'$b$',r'$(4b)^{-3}$')
 x=np.linspace(.08,.089,130);y=(4*x)**-3
 curve(b,x,y,blue);b.axhline(y[0],c=rust,ls='--',lw=1);b.axhline(y[-1],c=teal,ls='--',lw=1)
 txt(b,.0865,y[0]+2.2,'左端控制上界',rust,size=8.6);txt(b,.083,y[-1]-2.4,'右端控制下界',teal,size=8.6)
 b.set_xticks([.08,.083,.086,.089])
 # q=4b has values 22..31
 b.set_ylim(17.2,35.5)
 save(f,'a-axial')
 f,a,b=new(['一个有限盒与固定指标差','格点外壳的增长率'],2.96,[False,True])
 geo(a,(-.8,5.8),(-.9,4.95))
 poly(a,[(0,0),(4,0),(4,4),(0,4)],light,mut);poly(a,[(2,1),(6,1),(6,5),(2,5)],'none',rust,1,'--')
 poly(a,[(2,1),(4,1),(4,4),(2,4)],'#C4E6DE',teal)
 for i in range(5):
  for j in range(5):dot(a,(i,j),teal if i>=2 and j else mut,22)
 arr(a,(0,0),(2,1),rust,l=1.25,sh=2)
 txt(a,1.65,-.4,r'$k=(2,1)$',rust)
 graph(b,(.98,22.),(-6,3.5),'$j$','以 10 为底的对数')
 x=np.arange(1,23)
 for y,c,label in [(24*x*x+2,teal,r'$24j^2+2$'),((24*x*x+2)*x**(-6.),blue,r'$(24j^2+2)j^{-6}$')]:
  curve(b,x,np.log10(y),c,l=1.55,label=label)
 b.set_ylim(-5,4.6);b.legend(loc='center right',fontsize=8.3);a.set_xlim(-.55,6.25);a.set_ylim(-.78,5.24)
 save(f,'a-box')
 f,a,b=new(['最短非零格矢成对出现','异陪集同奇偶时的中点'],2.84)
 for ax in (a,b):
  geo(ax,(-1.48,1.48),(-1.23,1.22));ring(ax,(0,0),1.11,mut,light,l=.8)
  dot(ax,(0,0),ink,36);txt(ax,0,-.18,'$0$')
 d=v([.84,.34]);dot(a,[d,-d],teal,59)
 for s in [1,-1]:arr(a,(0,0),s*d,teal,sh=3);txt(a,*(s*d+[.04,.17]),'$u$' if s==1 else '$-u$',teal)
 z=v([.18,.59]);k=v([.72,-.12])
 for s in [1,-1]:line(b,(0,0),z+s*k,mut);dot(b,z+s*k,rust,46,'D')
 line(b,z-k,z+k,rust,1.4);dot(b,z,blue,36,'s')
 txt(b,*z+[0,.16],'$z$',blue);txt(b,*(z+k+[.18,-.16]),'$z+w$',rust);txt(b,*(z-k+[-.24,.14]),'$z-w$',rust)
 arr(b,(0,0),z,blue,sh=2)
 save(f,'a-parity')
 f,a,b=new(['约化前的一组基','减去整数倍后的基'],2.9)
 U=v([1.,0.]);V=v([.31,.96])
 for ax,V0 in [(a,V+2*U),(b,V)]:
  geo(ax,(-.62,3.52),(-.95,1.73));mesh(ax,U,V);crop_scatter(ax,gridpoints(U,V),mut,22)
  poly(ax,[[0,0],U,U+V0,V0],'#DDF1EC',teal)
  arr(ax,(0,0),U,teal,sh=2);arr(ax,(0,0),V0,rust,sh=2)
  txt(ax,.63,-.22,'$u$',teal);txt(ax,*(V0+[0,.34]),'$v+2u$' if ax==a else '$v$',rust)
  if ax==b:
   line(ax,(.5,.06),(.5,1.5),blue,.95,'--');txt(ax,2.35,.42,r'$2u\cdot v\leq |u|^2$',blue)
  else:arr(ax,V0,V,blue,ls='--',sh=4)
 save(f,'a-basis')
 f,a,b=new(['约化到最邻近的行','再取该行中最近的一点'],2.95)
 U=v([1.13,0]);V=v([.45,1.])
 for ax in [a,b]:
  geo(ax,(-1.36,1.87),(-1.21,1.46));mesh(ax,U,V);crop_scatter(ax,gridpoints(U,V),mut,31)
  X=v([.47,.39]);dot(ax,X,rust,47,'D')
  line(ax,(-1.28,.5),(1.77,.5),teal,1,'--')
  line(ax,(-1.28,-.5),(1.77,-.5),teal,1,'--')
  if ax==a:dim(ax,(1.42,0),(1.42,.5),'$b/2$',(.23,.01),teal)
  else:
   poly(ax,[[-.565,-.5],[.565,-.5],[.565,.5],[-.565,.5]],'#E2F1ED',teal)
   line(ax,(0,0),X,rust,1.4);dim(ax,(0,-.36),(.565,-.36),'$a/2$',(.06,-.26),blue)
  txt(ax,.66,.64,'$P$',rust)
 save(f,'a-round')



def hcp2():
 global T
 T=teal
 f,a,b=new(['层隙交替，周期相同','投影系数约化到三角形'],3.18)
 geo(a,(-1.86,2.03),(-1.99,2.1))
 for j in range(-2,3):
  z=(j//2)*1.47+(j%2)*.97
  line(a,(-1.38,z),(1.17,z),pale)
  Q=[(k*.88+j*.16+(j%2)*.19,z) for k in range(-2,3) if -1.37<k*.88+j*.16+(j%2)*.19<1.19]
  dot(a,Q,rust if j%2 else teal,44,'D' if j%2 else 'o')
  txt(a,-1.67,z,'$'+str(j)+'$',mut)
 dim(a,(1.31,0),(1.31,.97),'$g_A$',(.29,.0),rust);dim(a,(1.31,-.5),(1.31,0),'$g_B$',(.29,0),blue)
 arr(a,(0,0),(.32,1.47),teal,sh=4);txt(a,-.19,.76,'$w$',teal)
 geo(b,(-.58,1.86),(-.94,1.67));U=v([1.12,.0]);V=v([.35,1.04])
 poly(b,[(0,0),U,V],'#DFF3EF',teal);poly(b,[U,V,V+U],'#F9E9DB',rust)
 poly(b,[(0,0),-U,-V],'#F9E9DB',rust,ls='--')
 z=.69*U+.67*V
 arr(b,z,z-U-V,blue,ls='--',sh=3);dot(b,[z,z-U-V],rust,53,'D')
 txt(b,.51,.29,r'$\alpha+\beta\leq1$',teal)
 txt(b,1.26,.74,r'$P$',rust);txt(b,.4,-.56,r'$P-u-v$',rust)
 txt(b,.22,1.21,'$v$',ink);txt(b,1.16,-.16,'$u$',ink)
 b.set_xlim(-1.29,1.78);b.set_ylim(-1.23,1.53)
 save(f,'a-stack')
 f,a,b=new(['逐行上界消去剪切','高斯行和随水平偏移变化'],3.1,[False,True])
 geo(a,(-1.6,1.65),(-1.48,1.33))
 for j in [-1,0,1]:
  line(a,(-1.55,.87*j),(1.61,.87*j),pale)
  k0=j*.31+.12;dot(a,[(i+k0,.87*j) for i in range(-2,2) if abs(i+k0)<1.5],teal,52)
  dash(a,(k0,.87*j),(k0,.87*j+.29));arr(a,(-.73,.87*j+.21),(k0,.87*j+.21),rust,ms=8)
 dim(a,(1.38,0),(1.38,.87),'$b$',(.145,0),blue)
 dim(a,(-.88,-.34),(.12,-.34),'$a$',(0,0))
 graph(b,(0,1),(.13,1.14),r'$x\,/\,a$',r'$\sum_i e^{-t(i+x)^2}$')
 x=np.linspace(0,1,270)
 for k,c in [(3,teal),(6,blue),(9,rust)]:
  y=np.exp(-k*(np.arange(-8,9)[:,None]+x)**2).sum(0)
  curve(b,x,y,c,label='$t='+str(k)+'$')
 b.legend(ncol=3,loc='lower center',fontsize=7.2,handlelength=.95,columnspacing=.8,bbox_to_anchor=(.5,-.045))
 b.set_ylim(.015,1.14)
 save(f,'a-gauss')
 f,a,b=new(['取正部后的谱权','逐层扣除的上界'],3.13,True)
 x=np.linspace(.01,5.6,621);graph(a,(0,5.6),(-.1,1.23),'$t$','')
 prod=lambda a:1+2*np.exp(-pi*pi*np.arange(1,10)[:,None]**2/(a*a*x)).sum(0)
 y=np.maximum(0,1-x**3/120)*prod(1.08)*prod(1.135)
 curve(a,x,y,teal);a.step([0,4.4,5,5.6],[1.021,.621,0,0],where='post',c=rust,lw=1.45)
 a.set_xticks([0,2,4.4,5],['0','2','4.4','5']);txt(a,1.96,1.118,'分段上界',rust,size=9)
 note(a,2.57,.45,'高斯行和乘积',teal)
 z=np.linspace(.764,2.0,212)
 graph(b,(.75,2.03),(-.037,2.52),'$z$','')
 C=lambda T:(1-(1+T*z*z)*np.exp(-T*z*z))/z**4
 curve(b,z,.4*C(4.4)+.621*C(5),rust,1.55,label='粗界')
 curve(b,z,z**-4-24*.0028*z**-10+1260*.0028**2*z**-16,blue,1.45,'--',label=r'$\eta=0.0028$')
 b.legend(loc='upper right',fontsize=8.7)
 save(f,'a-profile')
 f,a,b=new(['第三层的两种实际高度','同和的一对数向外移动'],3.04,[False,True])
 geo(a,(-1.72,1.87),(-.64,3.1))
 for j,coords in enumerate(([0,.99,1.56,2.55],[0,.57,1.56,2.13])):
  k=-.8+1.55*j
  for i,y in enumerate(coords):
   line(a,(k-.56,y),(k+.56,y),pale,l=1.5);dot(a,(k,y),teal if not i%2 else rust,42)
   if i:dim(a,(k+.35,coords[i-1]),(k+.35,y),'$g_A$' if (i+j)%2 else '$g_B$',(.27,0),mut,size=9)
  txt(a,k,-.37,'向上' if j==0 else '向下',ink,size=9)
 graph(b,(1.58,3.09),(-.006,.139),'$z$',r'$z^{-4}$')
 z=np.linspace(1.71,2.97,203)
 curve(b,z,z**-4,teal)
 P=v([1.71,2.97]);Q=v([2.13,2.55])
 line(b,(P[0],P[0]**-4),(P[1],P[1]**-4),rust,1.0,'--')
 for V,c in [(P,rust),(Q,blue)]:
  for r in V:dash(b,(r,0),(r,r**-4),c);dot(b,(r,r**-4),c,34)
 b.set_xticks([*P,*Q]);note(b,2.66,.107,'割线给出上界',rust)
 save(f,'a-pair')
 f,a,b=new(['三条距离反推层高','两个可能的第六条键'],2.96)
 U=v([1.68,.05]);V=v([.51,1.35]);p0=.36*U+.4*V
 for ax in (a,b):
  geo(ax,(-.57,2.53),(-.49,1.98))
  poly(ax,[(0,0),U,U+V,V],light,mut)
  dot(ax,[(0,0),U,V,U+V],mut,38)
  for r,lab,off in [(v([0,0]),'0',(-.09,-.13)),(U,'u',(.13,-.16)),(V,'v',(-.1,.17)),(U+V,'u+v',(-.05,.18))]:txt(ax,*(r+off),'$'+lab+'$')
  dot(ax,p0,rust,49,'D')
 for q,lab,off in [(v([0,0]),'J',(-.1,.14)),(U,'M',(.11,.16)),(V,'N',(-.13,0))]:
  line(a,p0,q,teal,1.37);txt(a,*((p0+q)/2+off),'$'+lab+'$',teal)
 txt(a,*(p0+[.23,.16]),'$p$',rust)
 line(b,U,V,blue,1.65);txt(b,1.32,.77,'$Z$',blue)
 line(b,p0,U+V,rust,1.4,ls='--');txt(b,1.53,1.2,"$Z'$",rust)
 save(f,'a-six')
 f,a,b=new(['中心层选取 84 条','相邻层保留 169 条'],3.23)
 for i,ax in enumerate([a,b]):
  geo(ax,(-7.3,7.3),(-7.3,7.3))
  poly(ax,[[-6.45,-6.45],[6.45,-6.45],[6.45,6.45],[-6.45,6.45]],'#F0F6F7',pale)
  for j in range(-6,7):
   line(ax,(j,-6),(j,6),pale,.5);line(ax,(-6,j),(6,j),pale,.5)
  active=[(j,k) for j in range(-6,7) for k in range(-6,7) if i or j>0 or (j==0 and k>0)]
  if not i:
   dot(ax,[(-j,-k) for j,k in active],'#B9CAD1',9,l=.25);dot(ax,(0,0),ink,18,'x',edge='none',l=1.1)
  dot(ax,active,teal,12,l=.35)
  dot(ax,([(0,0),(1,0),(0,1),(1,1)] if i else [(1,0),(0,1),(1,-1)]),rust,26,'D')
 save(f,'a-template')
 f,a,b=new(['斜面格的第 k 个方壳','相反指标的偏移相互抵消'],2.93)
 geo(a,(-3.16,3.16),(-2.32,2.4))
 U=v([1,0]);V=v([.36,.88])
 for k in [2,1]:
  poly(a,[-k*(U+V),k*(U-V),k*(U+V),k*(V-U)],'#F2F6F8',pale)
 for k in range(-2,3):
  for j in range(-2,3):
   P=k*U+j*V;on=max(abs(k),abs(j))==2;dot(a,P,teal if on else mut,38 if on else 21)
 dot(a,.4*U+.2*V,rust,42,'D');txt(a,0,-2.11,'$8k=16$',teal)
 geo(b,(-3.4,3.4),(-2.32,2.4));line(b,(-2.83,0),(2.86,0))
 dot(b,[(-2.42,0),(2.42,0)],teal,50);dot(b,(.71,0),rust,48,'D');dot(b,(0,0),ink,25)
 for x,s,c in [(-2.42,'-k',teal),(2.42,'k',teal),(0,'0',ink),(.71,'u_0',rust)]:txt(b,x,-.4,'$'+s+'$',c)
 for x,y in [(-2.42,1.16),(.71,.8),(2.42,1.16)]:dash(b,(x,0),(x,y))
 dim(b,(-2.42,.85),(.71,.85),'$k+u_0$',(0,.34),blue)
 dim(b,(.71,.85),(2.42,.85),'$k-u_0$',(0,.34),teal)
 save(f,'a-shell')
 f,a,b=new(['先把远键换成凹下界','近键的偏差要逐条扣除'],2.96,True)
 x=np.linspace(.83,1.79,401);W=lambda x:x**-6-2*x**-3
 graph(a,(.83,1.79),(-1.36,.02),'$q$','')
 curve(a,x,W(x),mut,l=1.35);curve(a,x,np.where(x<=1.21,W(1.21)+1.23*(x-1.21),W(x)),teal,l=1.6,ls='--')
 note(a,1.06,-.29,'原势',mut);note(a,1.37,-1.15,'凹下界',teal)
 dash(a,(1.21,-1.36),(1.21,W(1.21)));dot(a,(1.21,W(1.21)),teal,24)
 graph(b,(.85,1.4),(-1.34,-.38),'$q$','')
 curve(b,x,W(x),mut,1.45,label='$W$');curve(b,x,W(x)-4*(x-.943)**2,rust,1.55,label='$J_4$')
 b.legend(loc='upper center',ncol=2,fontsize=8.6)
 r=1.27;dim(b,(r,W(r)),(r,W(r)-4*(r-.943)**2),'',c=blue)
 save(f,'a-chord')
 f,a,b=new(['以一个指标对分割','完整覆盖与点抽样的区别'],3.12)
 for ax in a,b:
  geo(ax,(-.21,1.26),(-.18,1.15))
  poly(ax,[(0,0),(1,0),(1,1),(0,1)],light,mut)
  for X,Y,d,e,col in [(0,0,.48,1,'#D9EEE9'),(.48,0,.52,.53,'#F9E4D2'),(.48,.53,.52,.47,'#DCEBF6')]:
   ax.add_patch(Rectangle((X,Y),d,e,facecolor=col,edgecolor=mut,zorder=2,linewidth=.9))
  txt(ax,-.09,.52,'$y$');txt(ax,.5,-.1,'$x$')
 txt(a,.23,.72,'区域 1',teal,size=9);txt(a,.745,.73,'区域 2',blue,size=9);txt(a,.745,.27,'区域 3',rust,size=9)
 dot(a,(.48,.53),ink,33);txt(a,.395,.36,'$p$',ink)
 for i in np.arange(.1,1,.2):
  for j in np.arange(.1,1,.2):dot(b,(i,j),mut,13)
 ring(b,(.605,.405),.075,rust,'#FEF6EF',1.3,z=4)
 arr(b,(.923,.45),(.687,.412),rust,ms=7)
 save(f,'a-cover')
 f,a,b=new(['三角面与正方面不能混用','高度截断为何不会取等'],2.93)
 geo(a,(-.09,1.06),(-.25,.72))
 for y,l,r,col,tt in [(.51,.658,1,teal,'三角面'),(.17,0,.38,rust,'正方面')]:
  line(a,(l,y),(r,y),col,l=4.7);txt(a,(l+r)/2,y+.111,tt,col,size=9.3)
  xx=l if l else r
  dash(a,(xx,y),(xx,-.02),mut);txt(a,xx,-.113,str(xx),col)
 arr(a,(-.04,-.02),(1.05,-.02),ink);txt(a,1.01,-.114,'$D$')
 geo(b,(-.86,.86),(-.27,1.13))
 line(b,(-.78,0),(.78,0),mut)
 for x in [-.4455,.4455]:
  ring(b,(x,0),sqrt(.038),teal,'#DEEEEB');dot(b,(x,0),teal,28)
  dash(b,(x,0),(0,1),mut)
 dot(b,(0,1),rust,40,'D');dash(b,(0,1),(0,0),rust)
 txt(b,.116,.59,'$1$',rust);dim(b,(-.4455,-.21),(.4455,-.21),'$0.891$',c=ink)
 save(f,'a-tight')


def hcp3():
 global T
 T=teal
 f,a,b=new(['排除过短的点对','短平移来自配位数的下界'],2.93,[False,True])
 geo(a,(-1.48,1.48),(-1.23,1.23))
 ring(a,(0,0),.891,teal,'#E2F2F0');ring(a,(0,0),.872,rust,'#FCF2E5',ls='--')
 dot(a,(0,0),ink,30);arr(a,(0,0),(.872,0),rust)
 txt(a,.42,.173,'.872',rust);txt(a,0,-.34,'无其他点',rust,size=9)
 line(a,(-.638,.609),(-.92,.908),teal);note(a,-.51,1.031,'.891 内至多一颗',teal)
 graph(b,(1.065,1.25),(7.35,12.8),'$R$','$N_R$')
 R=[1.08,1.10,1.135,1.15,1.23];Y=[9,10,11,11,12]
 b.step(R+[1.25],Y+[12],where='post',c=teal,lw=1.7);dot(b,np.array([R,Y]).T,teal,25)
 b.axhline(8,color=rust,ls='--',lw=.9);note(b,1.176,8.52,'异陪集最多 8 颗',rust)
 b.set_xticks([1.08,1.10,1.135,1.17,1.23]);b.set_yticks(range(8,13))
 save(f,'a-coord')
 f,a,b,c=new(['ABA 同侧孔位','ABC 异侧孔位','正方层交替'],2.62)
 for j,ax in enumerate([a,b,c]):
  geo(ax,(-1.47,1.47),(-1.4,1.43))
  V=w if j<2 else v([0.,1.]);mesh(ax,u,V,diag=(j<2));crop_scatter(ax,gridpoints(u,V),mut,26)
  P=(u+V)/(3 if j<2 else 2);inds=gridpoints(u,V,P)
  for q in inds:
   if np.linalg.norm(q)>.81:continue
   line(ax,[0,0],q,blue,1.1);dot(ax,q,blue,40,'^')
   if j==1:line(ax,[0,0],-q,rust,.91,'--');dot(ax,-q,rust,40,'v')
   else:ring(ax,q,.138,rust,l=1.1,z=9)
  dot(ax,(0,0),ink,56)
  txt(ax,0,-1.23,'$3+3$' if j<2 else '$4+4$',mut)
 save(f,'a-modes')
 f,a,b=new(['两种标号下的同一个立方格','正交坐标与孔位'],3)
 geo(a,(-1.11,1.1),(-1.12,1.16));geo(b,(-.41,1.59),(-.3,1.7))
 cube=np.array(list(it.product([0.,2.],repeat=3)))-1
 faces=v([[x,y,z] for x,y,z in it.product([-1,0,1],repeat=3) if abs(x)+abs(y)+abs(z)==1])
 R=lambda Q:projection(Q,.46,.49)*.617
 closestlines(a,cube,2.01,R,mut,.88)
 dot(a,R(cube),teal,44);dot(a,R(faces),rust,39,'D')
 poly(a,[R(q) for q in [[1,1,-1],[1,-1,1],[-1,1,1]]],sky,blue,l=1.,alpha=.29,z=3)
 U=u;V=w
 poly(b,[[0,0],U,V],'#DFF0ED',teal)
 arr(b,(0,0),U,ink);arr(b,(0,0),2*V-U,blue);arr(b,(0,0),V,teal)
 dash(b,V,.5*U);dash(b,V,V-.5*U)
 dot(b,p,rust,38,'D');txt(b,.71,.31,'$p$',rust);txt(b,.67,1.01,'$v$',teal)
 txt(b,-.17,1.27,'$2v-u$',blue,rotation=90)
 txt(b,.88,-.15,'$u$');b.set_ylim(-.28,1.9)
 save(f,'a-fcc')
 f,a,b=new(['上下层的残余偏移','反对称与对称部分'],3.0)
 for ax in [a,b]:geo(ax,(-1.08,1.51),(-1.38,1.4))
 for z in [0,-1,1]:line(a,(-.85,z),(1.38,z),pale,1)
 A=v([.87,1.]);B=v([.15,-1]);W=(A+B)/2;V=(A-B)/2
 for Q,s,c in [(A,'a_+',blue),(B,'a_-',rust)]:
  arr(a,(0,0),Q,c,1.5);txt(a,*(Q+[.2,.08]),'$'+s+'$',c)
  arr(b,(0,0),Q,c,1.1,ls='--')
 arr(b,(0,0),W,ink,1.4);txt(b,.22,.2,'$W_0$')
 arr(b,W,A,teal,1.55);arr(b,W,B,teal,1.55)
 txt(b,.87,.48,'$T$',teal);txt(b,.59,-.58,'$-T$',teal)
 for ax in a,b:dot(ax,(0,0),ink,28)
 txt(a,-.53,.18,'$n=0$',mut);txt(a,-.52,1.16,'$n=1$',blue);txt(a,-.52,-1.17,'$n=-1$',rust)
 save(f,'a-split')
 f,a,b=new(['轴向转动消去面内一次矩','混合项成对相消'],2.94)
 for ax in a,b:
  geo(ax,(-1.44,1.44),(-1.2,1.32));ring(ax,(0,0),.945,mut,ls='--')
  line(ax,(-1.15,0),(1.15,0),pale);line(ax,(0,-1.12),(0,1.12),pale)
 for j in range(3):
  ang=2*pi*j/3+.21;q=.945*v([cos(ang),sin(ang)])
  arr(a,(0,0),q,teal,1.24,sh=3);dot(a,q,teal,41)
  a.add_patch(Arc((0,0),1.14,1.14,theta1=ang*180/pi,theta2=(ang+2*pi/3)*180/pi-9,ec=rust,lw=.9))
 txt(a,.29,.75,r'$120^\circ$',rust)
 for x,y in it.product([-1,1],repeat=2):
  Q=v([x*.756,y*.567]);col=rust if x*y<0 else blue
  dot(b,Q,col,49);txt(b,Q[0],Q[1]+.22,'$-xy$' if x*y<0 else '$+xy$',col)
 txt(b,0,-1.09,r'$\sum xy=0$',mut)
 save(f,'a-cancel')
 f,a,b=new(['近键的 Taylor 余项','二阶项的净余量'],3.09,[True,False])
 graph(a,(.848,1.045),(-1.25,-.52),'$q$','')
 x=np.linspace(.848,1.045,208);W=lambda x:x**-6-2*x**-3
 q0=.945;tan=W(q0)+6*(q0**3-1)/q0**7*(x-q0)
 curve(a,x,W(x),teal,1.7,label=r'$W(q)$')
 curve(a,x,tan,rust,.95,'--',label='切线')
 curve(a,x,tan+12*(x-q0)**2,blue,1.15,':',label='二次下界')
 a.legend(loc='upper right',fontsize=8.6);dot(a,(q0,W(q0)),teal,24)
 b.set_xlim(-.7,14.7);b.set_ylim(-.6,3.45);b.axis('off')
 for k,c,y,label in [(12,teal,2.43,'近键贡献至少'),(11.95,rust,1.24,'全部损失至多')]:
  b.add_patch(Rectangle((0,y-.14),k,.28,ec='none',fc=c))
  txt(b,0,y+.38,label,c,ha='left',size=9.25)
  txt(b,12.23,y,str(k),c,ha='left',size=10)
 txt(b,6.38,.22,r'$12-11.95=1/20$',ink,size=12.5)
 save(f,'a-gain')
 f,a,b,c=new(['ABA','ABC','正方层'],2.72)
 for ax,title,P in [(a,'ABA',[4265,4225,2243,6729,2081,6245,907,2723,18327,949]),(b,'ABC',[4259,4223,2236,6709,1065,3195,1895,5687,18297,1071]),(c,'sq',[1543,3427,3098,512,6197,6197,5633,5633,21759,522])]:
  ax.set_xlim(-1.3,10.7);ax.set_ylim(-.4,3.33);ax.axis('off')
  for j in [0,1,2]:
   line(ax,(.12,j),(10.44,j),pale,.6);txt(ax,-.08,j,str(10**j),mut,ha='right',size=8)
  for i,x in enumerate(P):
   h=np.log10(x/100)
   co=teal if x!=min(P) else rust
   ax.add_patch(Rectangle((i+.59,0),.72,h,color=co))
   txt(ax,i+.93,-.22,str(i+1),mut,size=7.4)
  note(ax,5.3,2.98,'最小下界 '+str(min(P)/100),rust)
 save(f,'a-pivots')
 f,a,b=new(['尾项代价随半径下降','参照轴比的微小偏移'],2.88,[True,False])
 graph(a,(1.95,6.03),(-2.56,1.08),'$R$',r'$\log_{10}(48/R^3)$')
 x=np.linspace(2,6,95);curve(a,x,np.log10(48/x**3),teal)
 a.set_ylim(-.81,.89)
 b.set_xlim(-.2,1.04);b.set_ylim(-1.16,1.2);b.axis('off')
 line(b,(-.08,0),(.98,0),ink,1)
 xmin=.81635;xmax=.81652;xx=lambda r:(r-xmin)/(xmax-xmin)
 for k,y,s,c in [(.81638165247,.57,'$h_*$',teal),(sqrt(2/3),-.61,r'$\sqrt{2/3}$',rust)]:
  x=xx(k);line(b,(x,0),(x,y*.7),c,1);dot(b,(x,0),c,39);txt(b,x,y,s,c,size=12.4);txt(b,x,y*1.43,'%.7f'%k,c,size=8.45)
 save(f,'a-tail')



def flow(code):
 global T
 T=teal if code=='a' else blue
 if code=='a':
  titles=['所有双轨道点集','轴比和尺度优化','正定核给配位数','确定短平移平面','双侧层隙与远层和','六变量连续覆盖','三类近邻标号','形变代价严格为正','等号只留 HCP']
  tags=['任意可逆格基、自由位移','给出候选和试探值','七个闭半径约束','模二分类与基约化','处理所有面外粒子','保留两种面格邻域','ABA、ABC、正方层','近键增益超过远键损失','按欧氏等距分类']
  no=['§1–2','§3','§4','§4','§5','§6','§7','§7','§7']
 else:
  titles=['任意有限点集','最小违反者','两次排除短键','正定径向核','角向平方和','测试圆与双相位','三角形全域比较','四尺度径向不等式','稳定性与自由极限']
  tags=['无序点对各计一次','删点与投影力','只需检验分离样品','核总和非负','有向三元组求和','短对补偿重新计数','逐块核验符号','合并成一维全域比较','消去分离前提再取极限']
  no=['§1','§3','§3','§7','§4','§5','§6','§7','§7–8']
 f=plt.figure(figsize=(6.22,3.42));a=f.add_axes([0,0,1,1]);a.axis('off');a.set_xlim(0,3);a.set_ylim(0,3)
 pos=[(.5,2.51),(1.5,2.51),(2.5,2.51),(2.5,1.5),(1.5,1.5),(.5,1.5),(.5,.49),(1.5,.49),(2.5,.49)]
 if code=='b':
  # Read the numbered operations in order. Operations 4-7 supply different premises.
  no[3]='§2,7'
 for i,(x,y) in enumerate(pos):
  accent=T if i not in (1,5) else rust
  if i==8:accent=ink
  a.add_patch(FancyBboxPatch((x-.429,y-.397),.858,.79,boxstyle='round,pad=.004,rounding_size=.025',fc=('#EAF5F2' if code=='a' else '#EAF2F8') if i==8 else '#F6F8F9',ec='#D2DFE4',lw=.68))
  txt(a,x-.366,y+.25,'%02d'%(i+1),accent,ha='left',size=8.8,halo=False,weight='bold')
  txt(a,x+.362,y+.25,no[i],mut,ha='right',size=8.2,halo=False)
  txt(a,x,y+.032,titles[i],ink,size=9.4,halo=False)
  txt(a,x,y-.197,tags[i],mut,size=8.0,halo=False)
  if i:
   px,py=pos[i-1];sg=np.sign(x-px)
   if sg:arr(a,(px+sg*.436,y),(x-sg*.435,y),accent,l=.88,ms=8)
   else:arr(a,(x,py-.41),(x,y+.407),accent,l=.88,ms=8)
 save(f,code+'-flow')



def stability1():
 global T
 T=blue
 f,a,b=new(['无序对只计一次','有向和与对角线'],2.74)
 X=v([(0,.15),(1,.05),(.8,1),(-.15,.89)])
 geo(a,(-.57,1.5),(-.25,1.27))
 for j,k in it.combinations(range(4),2):line(a,X[j],X[k],blue,1.35)
 for i,(x,y) in enumerate(X):
  dot(a,(x,y),ink,53)
  txt(a,x+(-.14 if x<.4 else .14),y,str(i+1))
 note(a,.48,-.16,'4 个点，6 条边',blue)
 geo(b,(-.83,4.55),(-.7,4.53))
 for j in range(4):
  txt(b,-.34,3.5-j,str(j+1))
  txt(b,j+.5,4.28,str(j+1))
  for k in range(4):
   b.add_patch(Rectangle((k+.02,3-j+.02),.96,.96,fc=('#F8E7DA' if j==k else '#E3F1F9' if j<k else '#E7F4EF'),lw=0))
   txt(b,k+.5,3.5-j,'$K(0)$' if j==k else '$r_{'+str(j+1)+str(k+1)+'}$',rust if j==k else (blue if j<k else teal),size=9.6,halo=False)
 note(b,2,-.42,'12 个方向，另有 4 个自项')
 save(f,'b-order')
 f,a,b=new(['所有规模共用一条下界','严格上界需要统一余量'],2.89,True)
 graph(a,(0,31),(-450,12),'$N$',r'$E$')
 x=np.arange(1,31);curve(a,x,-x*(x-1)/2,rust);curve(a,x,-8.87462*x,blue)
 txt(a,19,-330,r'$-N(N-1)/2$',rust);txt(a,23,-143,r'$-b_*N$',blue)
 graph(b,(0,11),(.36,1.14),'$n$',r'$a_n$')
 x=np.arange(1,11)
 b.axhline(1,c=ink,lw=1)
 curve(b,x,1-.62/x,rust,1.35,marker='.',ms=5)
 b.axhline(.74,c=blue,lw=1,ls='--');curve(b,x,.74-.33/x,blue,1.35,marker='.',ms=5)
 note(b,5,1.072,'目标上界 1',ink)
 note(b,6,.832,'逐项小于 1',rust)
 note(b,7,.565,'共同界 0.74',blue)
 save(f,'b-linear')
 f,a,b=new(['正定项和角向项的分工','确切分数由五项相加'],2.96,[False,True])
 geo(a,(-.2,4.3),(-.24,3.3))
 for j,(s,r0,c) in enumerate([(r'K 全和非负',r'$-N K(0)$',blue),(r'角向和有下界',r'$-N H_i c_i$',teal)]):
  x=1+2.15*j;txt(a,x,2.94,s,c,size=9.45)
  arr(a,(x,2.65),(x,2.2),c);txt(a,x,1.97,r0,c)
  arr(a,(x,1.7),(2.08,.99),c)
 txt(a,2.08,.78,r'$2L E(X)\ \geq\ -2L N b_*$',ink,size=11.3)
 note(a,2.08,.21,'逐对的径向比较连接两侧',mut)
 graph(b,(0,4.05),(-.58,4.6),'对常数的贡献')
 H=[3.6633989361,1.6673822303,1.5188453956,.2393228357,1.7856707457]
 b.set_yticks(range(5),['$K$','$1$','$2$','$3$','$4$'][::-1]);b.grid(False)
 for i,h in enumerate(H):
  c=blue if i==0 else teal
  b.barh(4-i,h,color=c,height=.49);txt(b,h-.08 if i==0 else h+.1,4-i,'%.4f'%h,'white' if not i else c,ha='right' if i==0 else 'left',halo=False,size=9)
 save(f,'b-account')
 f,a,b=new(['删去一点后的能量差','只移动最短边的一端'],2.8)
 for ax in [a,b]:geo(ax,(-.33,2.17),(-.53,1.34))
 P=v([(0,0),(.79,0),(.23,.91),(1.29,.83),(1.89,-.30)])
 for j,k in it.combinations(range(1,5),2):line(a,P[j],P[k],pale,1.1)
 for Q in P[1:]:line(a,P[0],Q,rust,1.35)
 dot(a,P[1:],blue,47);dot(a,P[0],rust,55);txt(a,-.14,.04,'$x$',rust);note(a,.88,-.41,'橙色边的势能总和小于 −b')
 dot(b,P,blue,41);dot(b,P[0],rust,56)
 line(b,P[0],P[2],blue,1.5);arr(b,P[0],(1.18,0),rust,1.55);dash(b,P[2],(.23,0));dash(b,P[0],(0,-.27));dash(b,P[1],(.79,-.27))
 dim(b,(0,-.27),(.79,-.27),'$a$',(0,-.13),ink)
 for (x,y),s0 in [((-.14,.05),'$x$'),((.79,-.14),'$y$'),((.23,1.08),'$z$'),((1.26,.09),'$n$')]:txt(b,x,y,s0)
 txt(b,.39,.58,r'$\langle z-x,n\rangle$',blue,ha='left')
 save(f,'b-force')
 f,a,b=new(['原始最短距离','缩放后观察非锚点'],2.9)
 for ax in [a,b]:geo(ax,(-1.29,2.03),(-1.18,1.18))
 for ax,D in [(a,.6),(b,.762)]:
  X=v([[0,0],[1,0],[.18,1.14],[1.7,1],[1.95,-.75],[-1.3,.26],[-.7,-1.04]])*D
  for Q in X[2:]:dot(ax,Q,blue,30)
  for P,c in zip(X[:2],[blue,rust]):ring(ax,P,D,c,'none',1.1,'--');dot(ax,P,c,46)
  line(ax,(0,0),(D,0),ink,1.5);txt(ax,D/2,-.17,'$a$'if ax==a else '$D$')
  txt(ax,-.14,.09,'$x$' if ax==a else '$0$');txt(ax,D+.15,.07,'$y$'if ax==a else '$Dn$',rust)
 if True:
  line(b,(0,0),(.18*.762,1.14*.762),blue,1.3)
  line(b,(.762,0),(.18*.762,1.14*.762),mut)
  txt(b,.64,.58,r'$\geq D$',mut)
  note(a,1.22,-1.01,'原距离 lr');note(b,1.22,-1.01,'新距离 r')
 save(f,'b-anchor')
 f,a,b=new(['第一轮覆盖整个区间','第二轮只看剩下的右端'],3.03,True)
 k=19.0129699695
 for ax,D,B,L,H,lo,hi in [(a,.762,8.7,0,1,782,916),(b,.763,8.87,.78,1.006,781,789.5)]:
  graph(ax,(L,H),(lo,hi),r'$\kappa$',r'$A_D$')
  x=np.linspace(L,min(1,H),400);y=12/D**13+k/D**12-.1-(12/D**7+2*k/D**6)*x+k*B*x*x
  curve(ax,x,y,blue,1.7);ax.axhline(792.8 if ax==a else 787.9,color=rust,ls='--',lw=1.1)
  dot(ax,(x[y.argmin()],min(y)),ink,22)
  if ax==a:
   note(ax,.31,813,'门槛 792.8',rust);note(ax,.73,857,'最低约 792.91',blue)
   arr(ax,(.78,850),(.832,797),blue,.8)
  else:
   ax.axvspan(.992,1,fc='#FADDBE')
   note(ax,.85,788.53,'门槛 787.9',rust)
   note(ax,.865,784.05,'全域最低约 782.24',blue)
   arr(ax,(.923,786.7),(.992,787.93),rust);txt(ax,.897,786.34,r'$\kappa=0.992$',rust,size=9.7)
 save(f,'b-parabola')
 f,a,b=new(['带平台的占用权重','平台会排除另一正权点'],2.83,[True,False])
 A=.538734;C=.223266
 graph(a,(0,.652),(-.08,1.2),'$t$','$g(t)$')
 x=np.linspace(C,A,240);curve(a,x,1-x*x/A**2,blue);line(a,(0,1),(C,1),blue,1.75);dot(a,(C,1),blue,24);dot(a,(C,1-C*C/A**2),'white',28,edge=blue,l=1)
 line(a,(A,0),(.65,0),blue,1.7);dash(a,(C,0),(C,1));a.set_xticks([0,C,A],['0','$C$','$A$'])
 note(a,.1,.74,'平台',blue);note(a,.489,.71,'抛物线',blue)
 geo(b,(-.75,1.15),(-.72,.72))
 ring(b,(0,0),A,blue,'#EBF4FA',1);ring(b,(0,0),C,rust,'#F8E8DF',1.1)
 dot(b,(0,0),ink,23);dot(b,[(-C,0),(A,0)],rust,40)
 line(b,(-C,0),(A,0),ink,1)
 txt(b,-.12,.1,'$C$',rust);txt(b,.297,.1,'$A$',blue);txt(b,.72,.0,'$z_2$');txt(b,-.36,.01,'$z_1$')
 dim(b,(-C,-.33),(A,-.33),'$D=A+C$',(0,-.135))
 save(f,'b-capacity')
 f,a,b=new(['探针球与粒子支撑球相交','由球面带变成一维积分'],2.94,[False,True])
 geo(a,(-1.12,1.64),(-1.1,1.03))
 R=.85;r=.98;A=.54;C=.222
 ring(a,(0,0),R,blue,'#EDF5FB');ring(a,(r,0),A,teal,'#DAF1E9',alpha=.85);ring(a,(r,0),C,rust,'#F8DDCC',alpha=.9)
 for radi,c in [(A,teal),(C,rust)]:
  h=np.arccos((r*r+R*R-radi*radi)/(2*r*R));z=np.linspace(-h,h,100)
  curve(a,R*np.cos(z),R*np.sin(z),c,3.2)
 dot(a,[(0,0),(r,0)],ink,28);arr(a,(0,0),(1.42,0),ink);line(a,(0,0),(.45,.7211),blue,1.3)
 txt(a,.13,.42,'$R$',blue);txt(a,1.09,-.11,'$z$');txt(a,-.13,-.1,'$0$');txt(a,1.44,.13,'$e$')
 note(a,-.12,-.66,'观察球',blue);note(a,1.08,.75,'正权区域',teal)
 graph(b,(0,.23),(-.05,1.21),r'$v=1-\cos\theta$',r'$g$')
 x=np.linspace(0,.23,1000);dist2=(r-R)**2+2*r*R*x;y=np.maximum(0,1-dist2/A**2)
 b.fill_between(x,0,y,color='#C8E6E0');b.fill_between(x,y,1,where=dist2<=C*C,color='#F5C7AE')
 curve(b,x,np.where(dist2<=C*C,1,y),ink,1.18)
 for Q,c in [(C,rust),(A,teal)]:b.axvline((Q*Q-(r-R)**2)/(2*r*R),color=c,lw=.9,ls=':')
 b.set_xticks([0,.058,.165,.22],['0','','','$0.22$']);txt(b,.038,1.085,'$v_C$',rust);txt(b,.177,.16,'$v_A$',teal)
 note(b,.155,.74,'基础项',teal);note(b,.082,.914,'补偿',rust);arr(b,(.064,.925),(.014,.94),rust,.85)
 save(f,'b-probe')
 f,a,b=new(['锚点给出的角域','远处粒子的两种上界'],2.96,True)
 D=.762
 graph(a,(.6,2.26),(-1.14,1.26),'$r$','$u$');x=np.linspace(D,2.26,300);y=np.minimum(1,x/(2*D))
 a.fill_between(x,-1,y,fc='#DBEDF7');curve(a,x,y,blue);dash(a,(D,-1),(D,.5));dash(a,(2*D,-1),(2*D,1))
 a.set_xticks([D,2*D],['$D$','$2D$']);txt(a,1.39,-.35,'可行区',blue)
 txt(a,1.06,1.04,r'$r/(2D)$',blue,size=9.2);dot(a,(D,1),rust,27)
 txt(a,.835,.76,'锚点',rust,size=8.4);note(a,1.973,.2,r'$u\leq 1$')
 graph(b,(0,21),(-.3,10.6),'排序序号（千）',r'$10^6 r_m^{-6}$')
 x=np.linspace(.5,21,500);y=484/x**2
 curve(b,x,y,blue,1.5);b.axhline(1e6/7**6,color=rust,lw=1.1,ls='--')
 curve(b,x,np.minimum(y,1e6/7**6),teal,2.4)
 b.axvline(7.6,c=mut,ls=':',lw=.95);b.set_xticks([0,7.6,15,20])
 txt(b,3.6,9.31,r'$7^{-6}$',rust);txt(b,15,4.62,r'$484/m^2$',blue)
 note(b,4.01,2.4,'取较小者',teal)
 save(f,'b-tail')
 f,a,b=new(['两端都通过仍可能失败','二次 Bernstein 展开'],2.9,True)
 for ax in [a,b]:
  graph(ax,(0,1),(-.3,1.14),'$z$')
  ax.axhline(0,c=mut,lw=.7)
 x=np.linspace(0,1,300);curve(a,x,4*(x-.5)**2-.2,rust)
 dot(a,[(0,.8),(1,.8)],teal,34);dot(a,(.5,-.2),rust,28)
 note(a,.5,.92,'端点均为 0.8',teal);note(a,.47,.43,'中点为 −0.2',rust)
 for y,c in [((1-x)**2,blue),(2*x*(1-x),rust),(x*x,teal)]:curve(b,x,y,c,1.6)
 txt(b,.224,.72,r'$(1-z)^2$',blue);txt(b,.72,.89,r'$z^2$',teal);txt(b,.5,.32,r'$2z(1-z)$',rust)
 note(b,.5,1.042,'三项相加恒为 1',ink)
 save(f,'b-bern')


def stability2():
 global T
 T=blue
 f,a,b=new(['把三条边换成一个夹角','相消的方向仍有非负平方和'],2.7)
 geo(a,(-.4,1.84),(-.37,1.17));X=v([0,0]);Y=v([1.47,0]);Z=v([.45,.9])
 for P,Q,c in [(X,Y,blue),(X,Z,blue),(Y,Z,rust)]:line(a,P,Q,c,1.52)
 dot(a,[X,Y,Z],ink,43);a.add_patch(Arc(X,.64,.64,theta1=0,theta2=63.43,ec=teal,lw=1.5))
 for x,y,lab in [(-.12,-.08,'x'),(1.61,0,'y'),(.44,1.035,'z'),(.74,-.12,'r'),(.117,.51,'s'),(1.063,.56,'t'),(.42,.2,r'\theta')]:txt(a,x,y,'$'+lab+'$')
 geo(b,(-1.45,1.45),(-1.12,1.12));ring(b,X,.852,mut,light)
 for j,theta in enumerate([0,2*pi/3,4*pi/3]):
  Q=.85*v([cos(theta),sin(theta)]);arr(b,X,Q,[teal,blue,rust][j],1.72,ms=11);txt(b,*Q*1.19,'$e_'+str(j+1)+'$')
 dot(b,X,ink,18);txt(b,.21,-.37,r'$\sum e_j=0$',ink)
 save(f,'b-star')
 f,a,b=new(['不同阶数看到的方向','以三个方向为例'],2.87,[True,False])
 graph(a,(-1,1),(-1.06,1.08),r'$e\cdot f$',r'$P_\ell$')
 x=np.linspace(-1,1,400);a.axhline(0,c=mut,lw=.7)
 for i,c in enumerate([ink,blue,rust,teal]):
  curve(a,x,np.polynomial.legendre.legval(x,[0]*i+[1]),c,1.3)
 for x,y,l,c in [(-.65,.85,'0',ink),(-.72,-.53,'1',blue),(.44,-.55,'2',rust),(.43,-.18,'3',teal)]:txt(a,x,y,'$P_'+l+'$',c,size=9.6)
 geo(b,(-1,3.94),(-.86,3.38))
 for j in range(3):
  for k in range(3):
   b.add_patch(Rectangle((.035+k,2.035-j),.93,.93,fc='#D9EBF7' if j==k else '#F9EBE0',ec='none'))
   txt(b,k+.5,2.5-j,'$1$' if j==k else r'$-1/2$',blue if j==k else rust,size=10,halo=False)
 txt(b,1.5,-.49,r'$3\cdot 1+6\cdot(-1/2)=0$',ink)
 save(f,'b-gram')
 f,a,b=new(['同一顶点的两个取向','同一首边的两个方向'],2.75)
 P=v([[-.9,-.47],[.89,-.47],[-.2,.8]])
 for idx,ax in enumerate([a,b]):
  geo(ax,(-1.42,1.42),(-1.02,1.05))
  for j,k in [(0,1),(1,2),(2,0)]:line(ax,P[j],P[k],mut,1)
  for j,(col,name) in enumerate(zip([blue,teal,rust],'xyz')):
   if idx==0:
    for k in [(j+1)%3,(j+2)%3]:arr(ax,P[j],P[k],col,1.17,sh=6,ms=8,curve=.178)
   else:
    k=(j+1)%3
    for s0,t0 in [(j,k),(k,j)]:arr(ax,P[s0],P[t0],col,1.3,sh=6,ms=8,curve=.178)
   dot(ax,P[j],col if idx==0 else ink,45);txt(ax,*(P[j]*1.23),'$'+name+'$')
  txt(ax,0,-.895,'$2(C_x+C_y+C_z)$'if not idx else '$2(U_{xy}+U_{yz}+U_{zx})$')
 save(f,'b-six')
 f,a,b=new(['轴向投影与垂直高度','在垂直平面上看测试圆'],2.79)
 geo(a,(-.35,2.12),(-.44,1.36))
 X=v([0,0]);Y=v([1.85,0]);Z=v([1.18,1.13]);O=v([.555,0]);Q=v([1.18,0])
 line(a,X,Y,ink,1.26);line(a,X,Z,blue,1.25);line(a,Y,Z,blue,1.25);dash(a,Z,Q,rust,1.3)
 line(a,Q,Q+v([.1,0]),mut);line(a,Q+v([.1,0]),Q+v([.1,.1]),mut);line(a,Q+v([.1,.1]),Q+v([0,.1]),mut)
 dot(a,[X,Y,Z],ink,41);dot(a,O,teal,42)
 for x,y,lab in [(-.12,0,'x'),(1.98,0,'y'),(1.18,1.27,'z'),(.55,-.12,'o'),(.43,.59,'s'),(1.63,.61,'t'),(1.04,.43,r'\rho'),(1.18,-.145,'p')]:txt(a,x,y,'$'+lab+'$')
 dim(a,(0,-.29),(1.85,-.29),'$r$',(0,0))
 geo(b,(-1.35,1.71),(-1.1,1.1));ring(b,(0,0),.827,teal,'#F2F9F7',1.3)
 P=v([.46,.686]);Q=v([1.31,0]);line(b,X,P,teal,1.43);line(b,P,Q,blue,1.4);line(b,X,Q,rust,1.36)
 dot(b,[X,P,Q],ink,36);b.add_patch(Arc(X,.64,.64,theta1=0,theta2=56,ec=ink))
 txt(b,.405,.2,r'$\theta$');txt(b,.08,.49,r'$\beta$',teal);txt(b,.71,-.136,r'$\rho$',rust)
 txt(b,.54,.859,'$v$');txt(b,1.45,.02,r'$z_\perp$');txt(b,-.12,-.1,'$o$')
 save(f,'b-circle')
 f,a,b=new(['固定两端的可用容量','第三点只占用部分相位'],2.92,True)
 d=.762;D=d*d/2
 x=np.linspace(d,2.24,450);graph(a,(.72,2.22),(-.05,1.22),'$r$',r'$C_{\alpha,\beta}$')
 for al,be,c in [(.5,0,blue),(.3,0,rust),(.5,.4,teal)]:
  y=1-np.maximum(0,1-(al**2*x**2+be*be)/D)-np.maximum(0,1-((1-al)**2*x**2+be*be)/D)
  curve(a,x,y,c,1.38)
 txt(a,1.54,1.112,r'$(.5,.4)$',teal);txt(a,1.35,.84,r'$(.5,0)$',blue);txt(a,1.65,.503,r'$(.3,0)$',rust)
 graph(b,(-pi,pi),(-4.8,1.28),r'$\theta$')
 b.set_xticks([-pi,0,pi],[r'$-\pi$','0',r'$\pi$'])
 xx=np.linspace(-pi,pi,400)
 h=1-(1-.25+.16)/D;k=.8*sqrt(.75)/D
 y=h+k*np.cos(xx)
 curve(b,xx,y,mut,1.1,ls='--');b.fill_between(xx,0,np.maximum(0,y),color='#DCEEF8');curve(b,xx,np.maximum(0,y),blue)
 note(b,0,.726,'只保留正部',blue);txt(b,0,-1.228,r'$h+k_0\cos\theta$',mut)
 save(f,'b-occ')
 f,a,b=new(['短点对产生两个补偿半径','超长量越大，补偿越小'],2.98,[False,True])
 geo(a,(-.67,.72),(-.52,.53));R=.162;H=.381;ring(a,X,H,blue,'#E5F1F9',1.12);ring(a,X,R,rust,'#FAE1CA',1.15)
 line(a,(-H,0),(H,0),ink,1.32);dot(a,[(-H,0),(H,0)],ink,45);dot(a,X,ink,24)
 txt(a,-.47,0,'$u$');txt(a,.47,0,'$w$');txt(a,0,-.068,'$m$')
 txt(a,.0,.075,'$a$',rust,halo=False);txt(a,0,.268,'$c$',blue,halo=False)
 dim(a,(-H,-.443),(H,-.443),'$t$',(0,0))
 graph(b,(0,.21),(-.012,.206),r'$\sigma$',r'$\mathrm{weight}$')
 xx=np.linspace(0,.21,380);aa=np.maximum(0,.18-xx);cc=np.maximum(0,.09-xx)*2/3
 curve(b,xx,aa,ink,1.2,ls='--');curve(b,xx,aa-cc,rust);curve(b,xx,cc,blue)
 b.set_xticks([0,.09,.18]);txt(b,.062,.147,'$a$',ink);txt(b,.104,.054,'$a-c$',rust);txt(b,.041,.016,'$c$',blue)
 save(f,'b-mid')
 f,a,b=new(['两处由同一颗粒子占用','两处由不同粒子占用'],2.52)
 for i,ax in enumerate([a,b]):
  geo(ax,(-1.13,1.13),(-.58,.81))
  p0=v([-.29,0]);p1=v([.29,0]);L=v([-.69,.3])if i else v([0,.45]);J=v([.69,.3])if i else L
  arr(ax,L,p0,rust,1.6,sh=3);arr(ax,J,p1,blue,1.6,sh=3);dot(ax,[L,J],ink,48);dot(ax,[p0,p1],teal,32)
  txt(ax,-.37,-.076,'$v$');txt(ax,.397,-.076,"$v'$");txt(ax,L[0],L[1]+.128,'$x$')
  if i:txt(ax,J[0],J[1]+.128,"$x'$");dim(ax,(-.69,.63),(.69,.63),r'$\geq d$')
  dim(ax,(-.29,-.305),(.29,-.305),r'$\sqrt{q}\,d$',(0,-.125))
 save(f,'b-single')
 f,a,b=new(['固定弦长，两个相位一起转动','整周平移不改变平均值'],2.93,[False,True])
 geo(a,(-1.38,1.38),(-1.06,1.06));ring(a,X,.885,blue,light,1.12)
 ang=2*np.arcsin(sqrt(.18)*.762/.8)
 for s0,col in [(0,rust),(2.58,teal)]:
  p0=.885*v([cos(s0),sin(s0)]);p1=.885*v([cos(s0+ang),sin(s0+ang)])
  line(a,p0,p1,col,1.7);line(a,p0,X,mut,.85);line(a,p1,X,mut,.85);dot(a,[p0,p1],col,35)
  txt(a,*(.41*(p0+p1)),r'$\psi$',col)
 dot(a,X,ink,20);txt(a,1.02,.08,'$v$');txt(a,.74,.79,"$v'$")
 graph(b,(0,2*pi),(0,.191),r'$\theta$');b.set_xticks([0,pi,2*pi],['0',r'$\pi$',r'$2\pi$'])
 x=np.linspace(0,2*pi,450)
 for dx,c in [(0,blue),(pi,rust)]:curve(b,x,.09+.06*np.cos(x+dx),c,1.54)
 b.axhline(.09,ls='--',lw=.84,c=ink);txt(b,3.17,.173,r'$\psi=\pi$',ink);txt(b,3.16,.071,'$q/2$',ink)
 save(f,'b-phase')
 f,a,b=new(['相邻相位之间的严格间隔','一条折线的后缀最大值'],2.87,[False,True])
 geo(a,(-.68,.72),(-.523,.59));ring(a,X,.4,blue,'none',1.21)
 xy=.4*v([np.cos(np.arange(7)*2*pi/7),np.sin(np.arange(7)*2*pi/7)]).T
 ring(a,xy[0],R,rust,'#FCE9DC',1.15);dot(a,xy,blue,40);dot(a,xy[0],rust,41)
 line(a,xy[0],xy[1],ink,1.3);dash(a,X,xy[0]);dash(a,X,xy[1]);txt(a,.09,.072,r'$2\pi/7$')
 txt(a,.411,-.079,'$R$',rust);txt(a,-.183,-.1,r'$\beta=.4$',blue)
 graph(b,(0,5.18),(-.03,1.09),'$r^2$')
 y=v([.13,.77,.1,.46,.29,0]);xx=np.arange(6)
 for i in range(5):
  H=max(y[i:]);b.add_patch(Rectangle((i,0),1,H,color='#E4EFF6',lw=0))
  line(b,(i,H),(i+1,H),blue,1.5)
 curve(b,xx,y,rust,1.5,marker='.',ms=5)
 note(b,2.5,.972,'向左取后缀上界',blue);arr(b,(4.51,.84),(.46,.84),blue)
 save(f,'b-stairs')
 f,a,b=new(['沿一条测试边求和','固定受补偿的短点对'],2.78)
 for i,ax in enumerate([a,b]):
  geo(ax,(-1.28,1.48),(-.97,1.02));p0=v([-.76,0]);p1=v([.89,0]);o=v([-.265,0]);m=v([-.135,.54])
  if i:
   ring(ax,m,1.18,teal,'#EEF7F4',1.1,'--');ring(ax,p0,1.68,blue,'none',.99,'--')
  line(ax,p0,p1,blue,1.4);curve(ax,o[0]+.139*np.cos(t),.502*np.sin(t),teal,1.13)
  line(ax,m+v([-.398,0]),m+v([.398,0]),rust,1.4);ring(ax,m,.162,rust,'#F9E1CF',1.05)
  dot(ax,[m+v([-.398,0]),m+v([.398,0])],rust,38);dot(ax,[p0,p1],blue,39);dot(ax,m,ink,19)
  txt(ax,-.84,-.122,'$x$');txt(ax,.95,-.122,'$y$');txt(ax,-.141,.772,'$m$')
  if i:line(ax,m,p0,teal,1.11);txt(ax,-.79,.39,r'$\leq h+\ell$',teal);txt(ax,.49,-.26,r'$\leq L_0$',blue)
  else:txt(ax,.364,-.26,r'$r_{xy}$',blue);note(ax,.01,-.786,'第三点与补偿分开计数')
 save(f,'b-count')


def stability3():
 global T
 T=blue
 f,a,b=new(['平方距离上的三个基函数','一项带曲率的插值'],2.97,True)
 x=np.linspace(0,1,400)
 graph(a,(0,1),(-.06,1.12),r'$\lambda$')
 for y,c in [(1-x,blue),(x,teal),(x*(1-x),rust)]:curve(a,x,y,c,1.44)
 txt(a,.345,.8,r'$1-\lambda$',blue);txt(a,.825,.69,r'$\lambda$',teal)
 txt(a,.5,.102,r'$\lambda(1-\lambda)$',rust)
 graph(b,(0,1),(.8,3.65),r'$\lambda$')
 y=1+2*x
 curve(b,x,y,mut,1.21,'--');curve(b,x,y+3*x*(1-x),blue);dim(b,(.5,2),(.5,2.75),'$3/4$',(.15,.0),rust)
 dot(b,[(0,1),(1,3)],ink,28);note(b,.23,3.13,'曲率系数 3',blue);note(b,.798,1.57,'直线插值',mut)
 save(f,'b-interp')
 f,a,b=new(['第三边能取哪些长度','平方坐标中的外包'],2.99,True)
 x=np.linspace(.762,1.88,410);graph(a,(.75,1.9),(.6,3.51),'$s$','$t$')
 a.fill_between(x,x,1+x,where=x>=1,color='#DCECF7');curve(a,x,1+x,blue);curve(a,x,x,teal);a.axhline(2.075,c=rust,ls='--',lw=1);a.axvline(1,c=mut,ls=':',lw=.8)
 txt(a,1.44,2.83,r'$t=1+s$',blue);txt(a,1.55,1.28,r'$t=s$',teal);txt(a,1.56,1.911,'$2.075$',rust)
 y=np.linspace(.52,3.1,400)
 graph(b,(.53,3.09),(2.2,8.8),'$y$','$z$')
 b.fill_between(y,(1+np.sqrt(y))**2,2*(1+y),color='#FAD8BB');curve(b,y,(1+np.sqrt(y))**2,teal);curve(b,y,2*(1+y),rust,1.5,'--')
 txt(b,1.27,6.0,'$2(1+y)$',rust)
 txt(b,2.23,4.51,r'$(1+\sqrt{y})^2$',teal);dot(b,(1,4),ink,22)
 save(f,'b-domain')
 f,a,b=new(['固定弧给出积分下界','平方高度是凹函数'],2.99,True)
 graph(a,(-pi,pi),(-.8,1.65),r'$\theta$')
 x=np.linspace(-pi,pi,450);y=.32+np.cos(x);mask=np.abs(x)<=1.16
 a.set_xticks([-pi,-1.16,0,1.16,pi],[r'$-\pi$',r'$-\phi$','0',r'$\phi$',r'$\pi$'])
 a.fill_between(x,0,np.maximum(y,0),color='#DCEAF4');a.fill_between(x,0,y,where=mask,color='#95C9BB')
 curve(a,x,y,mut,.98,'--');curve(a,x,np.maximum(y,0),blue,1.55);a.axhline(0,c=ink,lw=.6)
 for s0 in [-1.16,1.16]:dash(a,(s0,0),(s0,.32+cos(s0)),teal)
 note(a,0,.54,'保留部分',teal);note(a,0,-.44,'外部用零',mut)
 graph(b,(0,4),(-.13,1.33),'$z$','$H(1,1,z)$')
 x=np.linspace(0,4,300);y=1-(2-x)**2/4
 curve(b,x,y,blue)
 def HH(z):return 1-(2-z)**2/4
 for k in [1.24,2.8]:curve(b,x,HH(k)+(2-k)/2*(x-k),mut,.93,'--')
 line(b,(.61,HH(.61)),(2.93,HH(2.93)),rust,1.6);dot(b,[(.61,HH(.61)),(2.93,HH(2.93))],rust)
 note(b,1.88,.397,'弦在图像下方',rust);note(b,2.13,1.222,'切线在上方',mut)
 save(f,'b-arc')
 f,a,b=new(['分割前的可行区域','分割后必须覆盖全部可行点'],2.77)
 for ax in [a,b]:
  geo(ax,(-.23,1.33),(-.2,1.08))
  poly(ax,[(0,0),(1,0),(1,1),(0,1)],'#F8F2ED',mut)
  poly(ax,[(0,0),(1,0),(1,.32),(.32,1),(0,1)],'#DFEFF8',mut)
  line(ax,(1,.32),(.32,1),rust,1.52,z=7)
  txt(ax,.282,.274,r'$f\geq0$',blue);txt(ax,.818,.824,r'$f<0$',rust)
 for j in [.5,.75]:
  line(b,(j,0 if j==.5 else .5),(j,1),blue,1.04)
  line(b,(0 if j==.5 else .5,j),(1,j),blue,1.04)
 b.add_patch(Rectangle((.75,.75),.25,.25,fill=False,hatch='///',ec=rust,lw=.65,zorder=8))
 note(a,.5,-.117,'蓝色部分必须验证',blue);note(b,.5,-.117,'仅斜线盒可直接排除',rust)
 save(f,'b-boxes')
 f,a,b=new(['三元次数对应互异槽位','负系数留下借位'],2.8)
 geo(a,(-.4,4.88),(-.68,3.83))
 for i in range(4):
  for j in range(3):
   a.add_patch(Rectangle((i+.04,j+.04),.92,.92,fc=('#E0EEF8' if (i,j)!=(2,1) else '#FAE4D6'),lw=0))
   txt(a,i+.5,j+.5,str(16+i+4*j),blue if (i,j)!=(2,1)else rust,halo=False)
 txt(a,2,3.41,'$w=4,\\quad k=1$');txt(a,2,-.36,r'$X^2YZ\ \mapsto\ 22$',rust)
 geo(b,(-.44,4.2),(-.65,3.68))
 for j,k in enumerate(['1','−2','3']):
  txt(b,.55+j*1.23,3.04,k,rust if j==1 else ink)
  txt(b,.55+j*1.23,2.39,'$16^{'+str(2-j)+'}$',mut)
 txt(b,1.79,1.63,'$256-32+3=227$')
 for j,(c,z) in enumerate([(rust,'1110'),(blue,'0011')]):
  for k,bit in enumerate(z):
   xx=.17+j*1.89+k*.421
   b.add_patch(Rectangle((xx-.182,.41),.372,.61,fc='#F8DCCB' if k==0 else light,lw=0))
   txt(b,xx,.72,bit,c,halo=False)
  txt(b,.795+j*1.89,-.05,'E'if j==0 else '3',c)
 save(f,'b-digits')
 f,a,b=new(['固定频率的复相位相加','角度平均后仍然非负'],2.89,[False,True])
 geo(a,(-.56,1.97),(-.48,1.45))
 pts=v([[0,0],[1,0],[1.5,sqrt(3)/2],[.5,sqrt(3)/2]])
 for j,c in enumerate([blue,rust,teal]):
  arr(a,pts[j],pts[j+1],c,1.7,ms=11,sh=2)
 arr(a,pts[0],pts[-1],ink,1.35,ls='--',ms=11);dot(a,pts,ink,19)
 txt(a,.5,-.145,'$1$',blue);txt(a,1.503,.342,r'$e^{i\pi/3}$',rust);txt(a,1.015,1.056,r'$e^{i\pi}$',teal)
 txt(a,-.01,.527,r'$\sum z_j$',ink)
 graph(b,(0,4*pi),(-.12,4.36),r'$u$')
 x=np.linspace(0,4*pi,500);y=2+2*np.cos(x);z=2+2*np.sinc(x/pi)
 b.set_xticks([0,pi,2*pi,3*pi,4*pi],['0',r'$\pi$',r'$2\pi$',r'$3\pi$',r'$4\pi$'])
 curve(b,x,y,mut,1,'--');curve(b,x,z,blue)
 txt(b,7.9,2.77,r'$2+2\,\mathrm{sinc}(u)$',blue)
 txt(b,6.4,.675,r'$2+2\cos u$',mut)
 save(f,'b-wave')
 f,a,b=new(['四个尺度靠近 1','同一节点在原坐标中错开'],2.84,True)
 S=np.array([12926067,12978150,12995016,13007996]);sc=np.sqrt(S)/3600
 graph(a,(-1.65,2.3),(.5,4.5),'$1000(q_i-1)$');graph(b,(.9977,1.0021),(.5,4.5),r'$1/q_i$')
 for ax in (a,b):ax.set_yticks(range(1,5),['$4$','$3$','$2$','$1$'])
 a.axvline(0,c=mut,lw=.85,ls=':');b.axvline(1,c=mut,lw=.85,ls=':')
 b.set_xticks([.998,1,1.002],['.998','1','1.002'])
 for i,Q in enumerate(sc):
  x=1000*(Q-1);col=rust if i==0 else blue;line(a,(0,4-i),(x,4-i),col,1.55);dot(a,(x,4-i),col,36)
  txt(a,x,4-i-.296,'%.3f'%x,col,size=8.7)
  line(b,(.9978,4-i),(1.002,4-i),mut,.7);dot(b,(1/Q,4-i),col,36)
  txt(b,1/Q,4-i-.293,'%.6f'%(1/Q),col,size=8.15)
 save(f,'b-scale')
 f,a,b=new(['势阱附近的两项贡献','同一距离的比较余量'],3.03,True)
 x,V0,K,F,H=np.loadtxt(BASE/'radial.csv',skiprows=1,delimiter=',').T
 graph(a,(.89,1.87),(-1.15,.46),'$r$');a.axhline(0,c=mut,lw=.6)
 for y,col,ls in [(K,blue,'-'),(F,teal,'-'),(V0,ink,'--')]:curve(a,x,y,col,1.38,ls)
 txt(a,1.465,.263,r'$\sum H_iF_i/L$',teal);txt(a,1.27,-.534,'$K/L$',blue);txt(a,1.158,-.963,'$V$',ink)
 graph(b,(.89,1.87),(-9.5,.06),'$r$',r'$\log_{10}\Delta$')
 idx=(x>=.89)&(x<1.87);b.scatter(x[idx],np.log10(H[idx]),s=1.1,color=rust,lw=0)
 txt(b,1.34,-8,r'$\Delta=V-(K+\sum H_iF_i)/L$',ink,size=8.75)
 save(f,'b-slack')
 f,a,b=new(['两份样品放在远处','用固定大小的样品拼成任意点数'],2.5)
 geo(a,(-.5,4.1),(-.94,1.37))
 p0=v([[0,.1],[.58,0],[.33,.65]]);p1=p0+[2.94,0]
 for P in p0:
  for Q in p1:line(a,P,Q,pale,.95,'--')
 for X1,c in [(p0,teal),(p1,blue)]:
  poly(a,X1,light,c,l=1.35);dot(a,X1,c,40)
 dim(a,(.58,-.39),(2.94,-.39),'$>1$',(0,0));txt(a,.29,1,'$X$',teal);txt(a,3.27,1,'$X+v$',blue)
 geo(b,(-.48,5.6),(-1.29,1.53))
 for i in range(3):
  P=p0+[i*1.46,.0];poly(b,P,light,blue);dot(b,P,blue,32)
 dot(b,[(4.63,.05),(5.26,.58)],rust,31)
 txt(b,1.817,1.167,'$k=3,\\ m=3$',blue);txt(b,4.861,1.139,'$r=2$',rust)
 txt(b,2.384,-.692,'$11=3\\times3+2$')
 save(f,'b-copy')
 f,a,b=new(['切出子块，保留有符号跨项','保持总粒子数，换入竞争者'],2.61)
 pts=gridpoints(n=3)
 pts=pts[(abs(pts[:,0])<2.2)&(abs(pts[:,1])<1.8)]
 mask=np.linalg.norm(pts,axis=1)<1.16
 for j,ax in enumerate([a,b]):
  geo(ax,(-2.77,2.79),(-2.13,2.38))
  ring(ax,(0,0),1.39,teal,'#EFF9F5',1.13,'--')
  dot(ax,pts[~mask],blue,32)
  if j==0:
   for e in pts[mask]:
    for x in pts[~mask]:
     if np.linalg.norm(e-x)<1.01:line(ax,e,x,rust,.93)
   dot(ax,pts[mask],teal,34);txt(ax,.205,.399,'$U$',teal)
  else:
   note(ax,0,0,'移走 7 点',mut)
   q0=v([(1.25,1.02),(1.72,1.4),(2.21,1.05),(1.35,1.7),(1.76,2.1),(2.1,1.72),(2.5,1.44)])
   ax.set_xlim(-2.68,4.05);ax.set_ylim(-2.1,2.45);q0[:,0]+=1.42
   dot(ax,q0,rust,29);txt(ax,3.32,.607,'$Y$',rust);arr(ax,(1.75,0),(2.92,.56),mut,ms=9)
 save(f,'b-patch')
 f,a,b=new(['有限块内的点数与边界','固定厚度边界占比随尺度下降'],2.82,[False,True])
 geo(a,(-.4,10.38),(-.4,8.45))
 for i in range(11):
  for j in range(9):
   dot(a,(i,j),rust if i in [0,10] or j in [0,8] else blue,19)
 x=np.arange(2,101);graph(b,(2,100),(0,1.04),'$m$')
 for p0,c0 in [(2,teal),(3,blue)]:curve(b,x,1-(1-2/x)**p0,c0)
 txt(b,54,.578,r'$1-(1-2/m)^3$',blue);txt(b,60,.317,r'$1-(1-2/m)^2$',teal)
 save(f,'b-boundary')


def finalplots():
 global T
 T=teal
 f,a,b=new(['用同一指标盒切出两套点','自由体能的允许区间'],2.94)
 geo(a,(-.41,5.83),(-.52,3.48))
 for i in range(4):
  for j in range(4):
   q=i*u+j*w
   if i<3:line(a,q,q+u,pale)
   if j<3:line(a,q,q+w,pale)
   line(a,q,q+p,mut,.69)
   dot(a,q,teal,34);dot(a,q+p,rust,28,m='D')
 note(a,2.53,-.314,'每根斜线连接同一晶胞的两个标号',mut)
 geo(b,(-.41,4.35),(-.8,2.95))
 line(b,(0,1.09),(3.86,1.09),teal,3.2)
 for x,c,s0,n in [(0,blue,r'$-b_{\rm stab}$','−8.87462'),(3.86,rust,r'$e_*$', '−8.61107')]:
  dot(b,(x,1.09),c,58);txt(b,x,1.59,s0,c,size=11)
  txt(b,x+(.28 if x==0 else -.28),.58,n,c,size=9.3)
 dim(b,(0,2.34),(3.86,2.34),r'$\approx 0.26355$',c=ink)
 txt(b,1.96,-.11,r'$-b_{\rm stab}\leq\mu\leq e_*$',teal,size=11.55)
 save(f,'a-bound')
 T=blue
 f,a,b=new(['第一段左端的逐项相加','全表中余量跨越多个量级'],3.04,True)
 x,V0,K,F,H=np.loadtxt(BASE/'radial.csv',skiprows=1,delimiter=',').T
 graph(a,(0,3.5),(0,18.4));a.set_xticks([.9,2.58],['$V$','$K/L+\\sum H_iF_i/L$'])
 a.bar(.9,V0[0],.92,color=ink)
 a.bar(2.58,K[0],.92,color=blue);a.bar(2.58,F[0],.92,color=teal,bottom=K[0])
 txt(a,.9,8.5,'15.5502','white',size=9.45,halo=False);txt(a,2.58,8.5,'13.9365','white',size=9.45,halo=False)
 txt(a,2.58,.565,'1.0916','white',size=8.4,halo=False)
 dash(a,(.86,V0[0]),(3.4,V0[0]),rust)
 txt(a,2.06,17.11,r'$\Delta\approx0.5220$',rust,size=9.65)
 graph(b,(.7,7.25),(-13,.8),'$r$',r'$\log_{10}\Delta$')
 b.set_xticks([1,2,3,4,5,6,7]);b.scatter(x,np.log10(H),s=1.24,color=blue,lw=0)
 note(b,4.9,-1.83,'末射线另作整段检验',mut)
 save(f,'b-radial')


if __name__=='__main__':
 common();hcp1();hcp2();hcp3();stability1();stability2();stability3();finalplots();flow('a');flow('b')


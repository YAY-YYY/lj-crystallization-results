"""Run independent integer checks against the supplied proof archives (Python >=3.10).
From the package root: python -B run_checks.py
Does not build Lean. No network, no third party Python packages required.
"""
from pathlib import Path
from tempfile import TemporaryDirectory
from zipfile import ZipFile
import hashlib,sys,subprocess,os,re
ROOT=Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'):raise ValueError('Please enable assertions.')
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def manifest():
 n=0
 for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
  h,rel=line.split('  ',1)
  p=(ROOT/rel).resolve()
  if not p.is_relative_to(ROOT) or digest(p)!=h:raise ValueError('File mismatch: '+rel)
  n+=1
 print('SHA256 OK for',n,'files',flush=True)
def readlogs():
 for k,n in [('CheckFull',20),('Check9',32),('Bulk',10)]:
  text=(ROOT/'Checks'/(k+'.log')).read_text(encoding='utf-8-sig')
  assert 'sorryAx' not in text and 'error:' not in text
  found=re.findall(r'depends on axioms:\s*\[([^\]]*)\]',text)
  assert len(found)==n,(k,len(found),n)
  assert all({u.strip() for u in g.split(',')}<={'propext','Classical.choice','Quot.sound'} for g in found)
  print('Existing Lean query log',k,':',len(found),'axiom lists checked',flush=True)
def run():
 manifest()
 readlogs()
 with TemporaryDirectory(prefix='ljp9-')as tmp:
  target=Path(tmp)
  for name,sha in [('HCP-Lean-Source.zip','378335d60b28bbffec7c57502e886e7200b78bc54d828cdf95faf04a65cb27c4'),('LJ-Stability-P9.zip','91cb1d0bcfbd5d805be8233a3b187e58bc04d4d6782689222f982ad09bc4080e')]:
   src=ROOT/'Proofs'/name
   assert digest(src)==sha
   with ZipFile(src)as z:
    assert z.testzip() is None
    for i in z.infolist():
     assert (target/i.filename).resolve().is_relative_to(target)
     if (i.filename.endswith('.lean') or i.filename.endswith('.json')) and not i.is_dir():z.extract(i,tmp)
  source=target/'HCP-Lean'/'LJ';p=target/'LJ-Stability-P9'
  assert source.is_dir() and p.is_dir()
  for file,args in [('enclosure.py',[]),('hcp_check.py',['--source',str(source)]),('balls.py',[str(source)]),('stability_check.py',[str(p),str(target/'radial.csv')])]:
   print('\n###',file,flush=True)
   subprocess.run([sys.executable,'-B','-u',str(ROOT/'Recheck'/file),*args],check=True,cwd=tmp)
  def plot(p):return p.read_text(encoding='utf-8-sig').splitlines()
  # The CSV is rounded for plotting. Allow for small libm differences between platforms.
  import csv,math
  expected=plot(ROOT/'Source'/'radial.csv');actual=plot(target/'radial.csv')
  assert expected[0]==actual[0] and len(expected)==len(actual)==4055
  for u,v in zip(csv.reader(expected[1:]),csv.reader(actual[1:])):
   assert len(u)==len(v)==5
   assert all(math.isclose(float(x),float(y),rel_tol=1e-13,abs_tol=1e-22) for x,y in zip(u,v))
  print('Plot data, 4054 samples checked.')
 print('\nPASS for selected arithmetic and existing reports. Full Lean builds separate.')
if __name__=='__main__':run()


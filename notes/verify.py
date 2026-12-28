"""Recheck Lean entry points against separately built projects. No network or downloads."""
import argparse, subprocess, sys, os, re, shutil
from pathlib import Path
root=Path(__file__).resolve().parent
repo=root.parents[1]
default=Path.home()/'AppData/Local/LJLean419/lean-4.19.0-windows/bin/lean.exe'
p=argparse.ArgumentParser(description=__doc__)
p.add_argument('--lean',default=str(default) if default.is_file() else shutil.which('lean'))
p.add_argument('--packages',type=Path,default=repo/'lean-two-site/.lake/packages')
p.add_argument('--stability-lib',type=Path,default=repo/'output/Bound88744/lib')
p.add_argument('--two-lib',type=Path,default=repo/'lean-two-site/.lake/build/lib/lean')
p.add_argument('--standalone',action='store_true',help='Check just Sharp and LayerTV using mathlib')
a=p.parse_args()
if not a.lean or not a.packages.is_dir(): p.error('Supply --lean and --packages')
exe=Path(a.lean).resolve()
ver=subprocess.check_output([str(exe),'--version'],text=True)
print(ver.strip(),flush=True)
if 'version 4.19.0' not in ver: p.error('Expected Lean 4.19.0')
deps=[q.resolve()/'.lake/build/lib/lean' for q in sorted(a.packages.iterdir()) if (q/'.lake/build/lib/lean').is_dir()]
if not any((q/'Mathlib').is_dir() for q in deps): p.error('Expected built mathlib in --packages')
jobs=[('Lean/Sharp',None,10),('Lean/LayerTV',None,7)]
if not a.standalone:jobs += [('Checks/CheckFull',a.two_lib,20),('Checks/Check9',a.stability_lib,32),('Lean/Bulk',a.stability_lib,10)]
for stem,lib,count in jobs:
 src=root/(stem+'.lean')
 if lib and not lib.is_dir():p.error('Missing built library '+str(lib))
 env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,([lib.resolve()] if lib else [])+deps)))
 r=subprocess.run([str(exe),'-j2','-s65536',src.name],cwd=src.parent,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 s=r.stdout.decode('utf8',errors='replace')
 print(stem,r.returncode,s,flush=True)
 def queries(text):
  return {k:set(v.split(', ')) for k,v in re.findall(r"'([^']+)' depends on axioms: \[([^\]]+)\]",text)}
 got=queries(s)
 expected=queries((root/'Checks'/(src.stem+'.log')).read_text(encoding='utf-8-sig'))
 if r.returncode or len(got)!=count or got!=expected or any(v-{'propext','Classical.choice','Quot.sound'} for v in got.values()):
  sys.exit('FAILED '+stem)
print('PASS',len(jobs),'files,',sum(j[2] for j in jobs),'axiom reports')



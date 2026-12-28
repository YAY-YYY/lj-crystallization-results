"""Reproduce the P9 snapshot with Python 3.10+. See review/README.md."""
import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parent
ARCHIVES = {
    'hcp': ('HCP-Lean-Source.zip', 'HCP-Lean',
            '378335d60b28bbffec7c57502e886e7200b78bc54d828cdf95faf04a65cb27c4'),
    'stability': ('LJ-Stability-P9.zip', 'LJ-Stability-P9',
                  '91cb1d0bcfbd5d805be8233a3b187e58bc04d4d6782689222f982ad09bc4080e')
}
PYTHON = [sys.executable, '-B', '-X', 'utf8', '-u']
MANIFEST = ROOT / 'proofs/HCP-Lean/lake-manifest.json'


def run(path, *cmd):
    print(f'[{path.name}]', *cmd, flush=True)
    subprocess.run(cmd, cwd=path, check=True)


def check_files():
    paths = set()
    for line in (ROOT/'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        digest, name = line.split('  ', 1)
        p = (ROOT/name).resolve()
        if not p.is_relative_to(ROOT) or name in paths or sha256(p.read_bytes()).hexdigest() != digest:
            raise ValueError(f'Manifest mismatch: {name}')
        paths.add(name)
    if 'README.md' not in paths or 'verify.py' not in paths:
        raise ValueError('Incomplete root manifest')
    print('Root manifest matches', len(paths), 'files', flush=True)


def prepare(folder, key, unpack):
    name, project, digest = ARCHIVES[key]
    archive = ROOT/'papers/Proofs'/name
    if sha256(archive.read_bytes()).hexdigest() != digest:
        raise ValueError('Unexpected archive: '+name)
    expected = set()
    with ZipFile(archive) as z:
        for f in z.infolist():
            target = (folder/f.filename).resolve()
            if not target.is_relative_to(folder/project) or target.suffix in ('.olean', '.ilean'):
                raise ValueError('Unexpected archive member: '+f.filename)
            if target.suffix == '.lean' or target.name in ('lakefile.toml','lake-manifest.json','lean-toolchain'):
                src = ROOT/'proofs'/f.filename
                if src.read_bytes() != z.read(f):
                    raise ValueError('Source differs from snapshot: '+str(src))
                if src.suffix == '.lean':
                    expected.add(src)
        if expected != set((ROOT/'proofs'/project).rglob('*.lean')):
            raise ValueError('Unexpected Lean source in '+project)
        if unpack:
            z.extractall(folder)
    print(project, len(expected), 'Lean files match the original archive', flush=True)
    return folder/project


def lean(p, key, jobs):
    if not shutil.which('lake'):
        raise SystemExit('Lake is missing. Install elan with Lean 4.19.0 and Git first.')
    # These projects share the same Mathlib release. Only the root name differs.
    manifest = json.loads(MANIFEST.read_text())
    if key == 'stability':
        manifest['name'] = 'lj_stability'
        (p/'lake-manifest.json').write_text(json.dumps(manifest, indent=2), encoding='utf-8')
    run(p, 'lake', 'exe', 'cache', 'get')
    for item in manifest['packages']:
        folder = p/'.lake/packages'/item['name']
        head = subprocess.check_output(['git','rev-parse','HEAD'],cwd=folder,text=True).strip()
        if head != item['rev']:
            raise ValueError('Wrong revision for '+item['name'])
    if key == 'hcp':
        args = ['scripts/verify.py', '--entry', 'CheckFull', '--jobs', jobs,
                '--math-jobs', '1', '--output', '.lake/fresh']
    else:
        args = ['scripts/rebuild.py', '--target', 'Check9', '--target', 'Bulk', '--jobs', jobs]
    run(p, 'lake', 'env', *PYTHON, *args)
    if key == 'hcp':
        lib = p/'.lake/fresh/lib'
    else:
        [lib] = (p/'.lake').glob('clean-*/lib')
    # Use only new local objects and pinned external dependency paths.
    libs = [lib] + sorted((p/'.lake/packages').glob('*/.lake/build/lib/lean'))
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,libs)))
    path = p/'CheckStatement.lean' if key == 'hcp' else ROOT/'review/Bound.lean'
    subprocess.run(['lean','-j1','-s65536',str(path)],cwd=p,env=env,check=True)
    return lib


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('mode', nargs='?', default='quick',
                     choices=['quick','sources','regenerate','hcp','stability','full'])
    cli.add_argument('--jobs',type=int,default=2)
    args = cli.parse_args()
    if not __debug__ or os.environ.get('PYTHONOPTIMIZE') or args.jobs < 1:
        cli.error('Enable assertions and use a positive job count.')
    if sys.version_info < (3,10):
        cli.error('Python 3.10 or newer required.')
    print('Python', sys.version.split()[0], 'mode',args.mode,flush=True)
    check_files()
    with tempfile.TemporaryDirectory(prefix='lj-p9-') as temp:
        targets = {}
        for k in ARCHIVES:
            targets[k] = prepare(Path(temp).resolve(), k, args.mode in (k,'full','regenerate'))
        if args.mode in ('quick','full'):
            run(ROOT, *PYTHON, 'papers/run_checks.py')
        if args.mode == 'regenerate':
            run(targets['hcp'], *PYTHON, 'scripts/regenerate.py')
            run(targets['stability'], *PYTHON, 'verify_lean.py','regenerate','--price','9')
        if args.mode in ('sources','quick','regenerate'):
            print('Completed', args.mode, 'without running Lean.')
            return
        for key in ('LEAN_PATH','LEAN_SRC_PATH','LJ_LEAN','LJ_MATHLIB_PACKAGES','ELAN_TOOLCHAIN'):
            os.environ.pop(key,None)
        libs = {k: lean(p,k,str(args.jobs)) for k,p in targets.items() if args.mode in (k,'full')}
        if args.mode == 'full':
            exe = subprocess.check_output(['lake','env','which','lean'] if os.name!='nt'
                       else ['lake','env','where','lean'],cwd=targets['hcp'],text=True).splitlines()[0]
            run(targets['hcp'],*PYTHON,str(ROOT/'notes/verify.py'),'--lean',exe,
                '--packages',str(targets['hcp']/'.lake/packages'),
                '--two-lib',str(libs['hcp']),'--stability-lib',str(libs['stability']))
        print('Completed Lean replay for',args.mode)


if __name__ == '__main__':
    main()

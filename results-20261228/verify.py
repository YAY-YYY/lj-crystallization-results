"""Validate the 2026-12-28 snapshot. Optional replay runs the archived programs.

Requires Python 3.11. No third-party packages for the default integrity check.
This does not prove the analytic claims in the manuscripts.
"""
import argparse
import hashlib
import os
from pathlib import Path, PurePosixPath
import subprocess
import sys
from tempfile import TemporaryDirectory
from zipfile import ZipFile

BASE = Path(__file__).resolve().parent
VACANCIES = 'LJ-two-coset-vacancies-28.zip'
CONTACT = 'LJ-fixedN-contact-28.zip'
ARCHIVES = {
    VACANCIES: '46b2c2aef538ae1b427bd33d4f9542d3ae213a48625a7ad75f711587e68e34a6',
    CONTACT: '159878b060ee8828749adb85da0ff0515439aa47953cab078e3dd4a12456a85d',
}
TASKS = {
    'fast': (VACANCIES, 'tl_fast28.py', 'TL1 FAST OK'),
    'contact': (CONTACT, 'replay.py', 'TC14 AND U32 REPLAY OK'),
    'python': (VACANCIES, 'tl_check28.py', 'ALL 3 CLOSED INTERVALS PASSED'),
}


def check_digest(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'SHA-256 mismatch for {name}')


def manifest(data):
    result = {}
    for line in data.decode('utf-8-sig').splitlines():
        h, name = line.split('  ', 1)
        if (name in result or not name or '\\' in name or ':' in name or
                PurePosixPath(name).is_absolute() or '..' in name.split('/') or
                PurePosixPath(name).as_posix() != name):
            raise ValueError(f'Unexpected file name {name!r}')
        result[name] = h
    return result


def check_snapshot():
    files = manifest((BASE / 'SHA256SUMS.txt').read_bytes())
    for name, h in files.items():
        check_digest((BASE / name).read_bytes(), h, name)
    print(f'Snapshot SHA-256 OK ({len(files)} files)', flush=True)
    for name, h in ARCHIVES.items():
        path = BASE / 'packages' / name
        check_digest(path.read_bytes(), h, name)
        with ZipFile(path) as z:
            entries = manifest(z.read('SHA256SUMS.txt'))
            if (len(entries) + 1 != len(z.namelist()) or
                    set(z.namelist()) != set(entries) | {'SHA256SUMS.txt'}):
                raise ValueError(f'Unexpected ZIP entries in {name}')
            for item, sha in entries.items():
                check_digest(z.read(item), sha, item)
            print(f'{name} OK ({len(entries)} member hashes)', flush=True)


def replay(key):
    archive, script, expected = TASKS[key]
    print(f'Running {script}', flush=True)
    with TemporaryDirectory(prefix='lj28-') as tmp:
        with ZipFile(BASE / 'packages' / archive) as z:
            z.extractall(tmp)
        proc = subprocess.Popen(
            [sys.executable, '-B', '-u', script], cwd=tmp,
            env={**os.environ, 'PYTHONUTF8': '1'}, stdout=subprocess.PIPE,
            text=True, encoding='utf-8',
        )
        last = ''
        for line in proc.stdout:
            if line.strip():
                last = line.strip()
            # Windows can expand a temporary directory to a different canonical path.
            if '.json ' in line and Path(line).is_absolute():
                line = Path(line).name
            print(line, end='', flush=True)
        if proc.wait() != 0 or last != expected:
            raise RuntimeError(f'Certificate replay failed for {key}')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--run', choices=[*TASKS, 'all'], help='Run numerical checks in fresh temporary folders')
    args = parser.parse_args()
    if not __debug__ or os.getenv('PYTHONOPTIMIZE'):
        parser.error('Enable Python assertions')
    check_snapshot()
    if args.run:
        for name in (TASKS if args.run == 'all' else [args.run]):
            replay(name)
    else:
        print('Integrity only. No numerical certificates or analytic proofs checked.')


if __name__ == '__main__':
    main()

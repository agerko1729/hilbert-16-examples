"""Development checks for the angular modules, after sourcing local.ps1.

The external workers supply LNEnergy*, LNPolar and LNPolarBounds.
Run again when those modules are available. No development build
substitutes for a final audit from sources.
"""
import concurrent.futures as cf
import re
import os
import sys
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
os.chdir(HERE)
sys.stdout.reconfigure(encoding='utf8')


def obj(name):
    return Path(name + '.olean')


def src(name):
    return Path(name + '.lean')


def own(name):
    return name not in {'LNPolar', 'LNPolarBounds'} and not name.startswith('LNEnergy')


def timestamp(path):
    return path.stat().st_mtime_ns if path.is_file() else 0


def build(name):
    with tempfile.TemporaryDirectory(dir=HERE, prefix='.check-') as scratch:
        out = Path(scratch) / obj(name)
        p = subprocess.run(['lean', '-DwarningAsError=true', '-o', str(out), str(src(name))],
                           capture_output=True, encoding='utf8')
        if p.returncode:
            print(f'FAILED {name} ({p.returncode})\n{p.stdout}{p.stderr}', flush=True)
            return False
        for ax in re.findall(r'depends on axioms:\s*\[([^]]*)\]', p.stdout):
            if set(ax.split(', ')) - {'propext', 'Classical.choice', 'Quot.sound'}:
                raise ValueError((name, ax))
        out.replace(obj(name))
        print(f'PASS {name}', flush=True)
        return True


def main():
    deps = {}

    def visit(name):
        if name in deps:
            return
        deps[name] = re.findall(r'^import ([LU]N\w+)', src(name).read_text('utf8'), re.M)
        for child in deps[name]:
            visit(child)

    for name in ('LNCtrl', 'LNStretch', 'LNPolarChart', 'UNData', 'UNEnergyData',
                 'LNForm', 'UNForm', 'LNScalar', 'LNPhysical', 'LNCompare',
                 'UNPhysical', 'UNCompare'):
        visit(name)
    queue = list(deps)
    active = {}
    checked = set()
    failures = []
    with cf.ThreadPoolExecutor(max_workers=2) as pool:
        while True:
            before = len(queue)
            for name in queue.copy():
                if not set(deps[name]).issubset(checked):
                    continue
                target = timestamp(obj(name))
                if target >= timestamp(src(name)) and (
                        not own(name) or all(target >= timestamp(obj(d)) for d in deps[name])):
                    checked.add(name)
                    queue.remove(name)
                elif own(name) and len(active) < 2:
                    active[pool.submit(build, name)] = name
                    queue.remove(name)
            if before != len(queue):
                continue
            if not active:
                break
            done, _ = cf.wait(active, return_when=cf.FIRST_COMPLETED)
            for job in done:
                name = active.pop(job)
                if job.result():
                    checked.add(name)
                else:
                    failures.append(name)
    print(len(checked), 'modules available.')
    if queue:
        print('Pending', *queue)
    if failures:
        sys.exit('Fix the following builds: ' + ' '.join(failures))
    if queue:
        sys.exit(2)


if __name__ == '__main__':
    main()

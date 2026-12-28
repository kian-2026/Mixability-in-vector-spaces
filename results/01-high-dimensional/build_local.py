#!/usr/bin/env python3
"""Offline verification. Read dependency caches, rebuild the paper in a separate directory."""
import argparse
from concurrent.futures import ThreadPoolExecutor, wait, FIRST_COMPLETED
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

base = Path(__file__).resolve().parent
source = base / 'lean'
extra = base / 'thresholds'
pins = base / 'verification'
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('--project', type=Path, default=source, help="project with pinned .lake/packages")
parser.add_argument('--build', type=Path, required=True, help="separate directory for build products")
parser.add_argument('--target', choices=['core','14000','full'], default='full')
parser.add_argument('--jobs', type=int, choices=[1,2,3,4,5,6,7], default=2)
parser.add_argument('--lean', type=Path, help="explicit Lean binary")
parser.add_argument('--spectral-build', type=Path, help="optional separate KLS build location")
parser.add_argument('--compile-only', action='store_true', help='skip type checks and replay')
args = parser.parse_args()
os.umask(0o077)

def require(test, reason):
    if not test:
        raise SystemExit(reason)

def digest(p):
    return sha256(p.read_bytes()).hexdigest()

def run(cmd, cwd, env, log):
    with log.open("w") as f:
        proc = subprocess.run(cmd, cwd=cwd, stdout=f, stderr=subprocess.STDOUT, env=env)
    if proc.returncode:
        raise RuntimeError(str(log) + '\n' + log.read_text()[-4000:])

project = args.project.resolve()
build = args.build.resolve()
spec = args.spectral_build.resolve() if args.spectral_build else build/'spectral'
packages = project/'.lake/packages'
manifest = source/'lake-manifest.json'
def versions(p):
    return {r['name']: r['rev'] for r in json.loads(p.read_text())['packages']}
require(versions(project/manifest.name) == versions(manifest), "Dependency revisions do not match")
require((project/'lean-toolchain').read_text().strip() == (source/'lean-toolchain').read_text().strip(), "Toolchain mismatch")
lean = str(args.lean.absolute()) if args.lean else "lean"
version = subprocess.check_output([lean,'--version'], cwd=source, text=True).strip()
require('4.35.0-rc3' in version and '470d5ce14007' in version, "Wrong Lean release: " + version)
print(version,flush=True)
lib = build/'lib'
logs = build/'logs'
for p in (lib, logs): p.mkdir(parents=True,exist_ok=True)
deps = [p for p in sorted(packages.glob('*/.lake/build/lib/lean')) if p.is_dir()]
require(any((p/'KLS/FullVerification.olean').is_file() for p in deps), "Missing pinned KLS500 build")
require(any((p/'Mathlib.olean').is_file() for p in deps), "Missing pinned Mathlib build")
require(all(':' not in str(p) for p in [lib,spec,*deps]), "Invalid colon in search paths")
env = dict(os.environ, LEAN_NUM_THREADS='1', LEAN_PATH=os.pathsep.join(map(str,[lib]+deps)))
run([sys.executable,'-I','audit_source.py',str(packages/'KLS500')],source,env,logs/'source.log')
files = {p.stem:p for p in sorted(source.glob('*.lean'))}
expect = set(files)
flags = [lean,'-j1','-t0','-DmaxSynthPendingDepth=3','-DwarningAsError=true']
seed = version+digest(manifest)+repr(flags)+str(project)
receipts = build/'receipts'
receipts.mkdir(exist_ok=True)
done = {}
def compile_modules(paths, salt=''):
    for path in paths.values():
        hit = re.search(r'\b(sorry|admit|axiom|native_decide|sorryAx|unsafe|skipKernelTC)\b',path.read_text())
        require(not hit, str(path)+': forbidden source token '+str(hit))
    known = set(done) | set(paths)
    edges = {m:set(re.findall(r'^import\s+([\w.]+)',p.read_text(),re.M)) & known for m,p in paths.items()}
    def job(m):
        p = paths[m]
        key = sha256((seed+salt+digest(p)+repr([(k,done[k]) for k in sorted(edges[m])])).encode()).hexdigest()
        obj = lib/(m+'.olean')
        rec = receipts/(m+'.json')
        if obj.is_file() and rec.is_file() and json.loads(rec.read_text()) == [key,digest(obj)]:
            return key, 'Reused'
        run(flags+['-o',str(obj),p.name],p.parent,env,logs/(m+'.log'))
        rec.write_text(json.dumps([key,digest(obj)]))
        return key, 'Compiled'
    todo = set(paths)
    running = {}
    with ThreadPoolExecutor(max_workers=args.jobs) as pool:
        while todo or running:
            for m in sorted(todo):
                if len(running)==args.jobs: break
                if edges[m].issubset(done):
                    todo.remove(m)
                    running[pool.submit(job,m)] = m
            require(running, "Import cycle: "+str(todo))
            for t in wait(running,return_when=FIRST_COMPLETED)[0]:
                m = running.pop(t)
                done[m],tag=t.result()
                print(tag,m,flush=True)
compile_modules(files)
print('Core modules:',len(done),flush=True)


targets = (pins/'targets.txt').read_text().split()
if args.target != 'core':
    target = 'KLSConstantImprovement.OriginalQuartic13999Endpoint' if args.target == 'full' else 'ActualKLS149963Endpoints'
    script = base/'spectral/verify.py'
    cmd = [sys.executable,'-I',str(script),'--project',str(project),'--build',str(spec),
           '--target',target,'--jobs',str(args.jobs)]
    if args.lean: cmd += ['--lean',lean]
    print('Checking spectral sources and dependency receipts for',target,flush=True)
    run(cmd,source,env,logs/(target+'.log'))
    # Lean chooses a single directory for a namespace. Build a local union
    # of KLS500 and the spectral target, rejecting any unequal collision.
    merged = build/('namespace-'+args.target)
    k500 = packages/'KLS500/.lake/build/lib/lean'
    common = sorted(p.name for p in k500.iterdir() if p.is_dir() and (spec/'lib'/p.name).is_dir())
    report = max(spec.glob('verified-'+target+'-*.json'),key=lambda p:p.stat().st_mtime_ns)
    checked = set(json.loads(report.read_text())['modules'])
    inventory = {}
    for root in (k500, spec/'lib'):
        for name in common:
            for entry in (root/name).rglob('*'):
                if not entry.is_file() or not entry.name.endswith(('.olean','.olean.private','.olean.server','.ir')):
                    continue
                # Limit spectral files to the checked closure of the selected theorem.
                rel = entry.relative_to(root)
                if root != k500 and str(rel).split('.')[0].replace(os.sep,'.') not in checked:
                    continue
                h = digest(entry)
                require(rel not in inventory or inventory[rel]==h, 'KLS collision '+str(rel))
                inventory[rel] = h
                dest = merged/rel
                dest.parent.mkdir(parents=True,exist_ok=True)
                if not dest.exists(): shutil.copyfile(entry,dest)
                require(digest(dest)==h,'Stale module: use a new build directory '+str(dest))
    (build/'namespace.json').write_text(json.dumps({str(p):v for p,v in inventory.items()},sort_keys=True))
    env['LEAN_PATH'] = os.pathsep.join(map(str,[lib,merged,spec/'lib',*deps]))
    modules = ['VerifiedKLS25','Threshold14000']
    targets.extend((pins/'14000.txt').read_text().split())
    if args.target == 'full':
        modules += ['VerifiedKLS14','Threshold9000','AllDimensions']
        targets.extend((pins/'9000.txt').read_text().split())
    compile_modules({m: extra/(m+'.lean') for m in modules}, digest(script)+digest(script.parent/'fingerprints.json')+target+digest(build/'namespace.json'))
    expect.update(modules)
require(expect == set(done), "Incomplete module set")
require(len(set(targets))==len(targets), "Duplicate named target")
if args.compile_only:
    print('Compilation only. Checks and replay not requested.')
    sys.exit(0)
for label, rows in [('modules',sorted(done)),('targets',targets)]:
    (build/(label+'.txt')).write_text('\n'.join(rows)+'\n')
report = build/'Check.lean'
report.write_text(''.join('import '+m+'\n' for m in sorted(done))+'\n'+
                  ''.join('#check '+n+'\n#print axioms '+n+'\n' for n in targets))
run(flags+[str(report)],source,env,build/'types.log')
types = (build/'types.log').read_text()
require(types.count('depends on axioms:') + types.count('does not depend on any axioms') ==
        len(targets), 'Unexpected number of axiom reports')
print('Checked types and axioms:',len(targets),flush=True)
run(flags+['--run','checks/ProofRoutes.lean',str(build/'modules.txt')],source,env,build/'routes.log')
print('Proof routes checked',flush=True)
run(flags+['--run','checks/AllTheorems.lean',str(build/'modules.txt'),str(build/'targets.txt')],
    source,env,build/'replay.log')
replay = (build/'replay.log').read_text()
for row in replay.splitlines():
    if not row.startswith('Kernel replay passed: '): print(row,flush=True)
require(replay.count('Kernel replay passed: ')==len(targets), 'Incomplete kernel replay')
print('PASS',args.target,'fresh kernel',flush=True)

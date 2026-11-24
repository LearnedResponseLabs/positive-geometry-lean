#!/usr/bin/env python3
"""Offline serial build and two-kernel check of this source archive.

Supply the installed toolchain, prebuilt packages, checking tools and lock file.
No tool or dependency is downloaded. Each call has a 30 minute wall limit and
an 8 GiB sampled resident-memory stop. The aggregate build may take longer.
"""
from pathlib import Path
import argparse, hashlib, json, os, re, signal, subprocess, threading, time, shutil

LAYER7_CONTROL_NAMES = (
 'CyclicPoint.Layer7Controls.fixture_2111',
 'CyclicPoint.Layer7Controls.fixture_22111',
 'CyclicPoint.Layer7Controls.dropped_signs_no_positive_root',
 'CyclicPoint.Layer7Controls.retained_zero_only_real_root',
 'CyclicPoint.Layer7Controls.odd_true_value_positive',
 'CyclicPoint.Layer7Controls.optional_O1_empty_counterexample',
)

def interrupted(signum, frame):
 raise KeyboardInterrupt('checking interrupted')

signal.signal(signal.SIGTERM, interrupted)

def process_tree():
 rows={}
 for q in Path('/proc').iterdir():
  if not q.name.isdigit():continue
  try:
   st=(q/'stat').read_text().split(') ',1)[1].split();rows[int(q.name)]=(int(st[1]),int(st[21])*os.sysconf('SC_PAGE_SIZE'))
  except (OSError,ValueError,IndexError):pass
 ids={os.getpid()}
 while True:
  more=ids|{pid for pid,(ppid,rss) in rows.items() if ppid in ids}
  if more==ids:break
  ids=more
 return {pid:rows.get(pid,(0,0))[1] for pid in ids}

def main():
 ap=argparse.ArgumentParser(description=__doc__)
 for key in ['toolchain','packages','tools','lock']:ap.add_argument('--'+key,required=True,type=Path)
 ap.add_argument('--phase',choices=['build','axioms','compare','controls','all'],default='all')
 a=ap.parse_args();root=Path(__file__).resolve().parents[1];p=root/'lean';out=root/'checks/out'
 out.mkdir(parents=True,exist_ok=True)
 (p/'.lake').mkdir(exist_ok=True)
 link=p/'.lake/packages'
 if not link.exists():link.symlink_to(os.path.relpath(a.packages.resolve(),link.parent),target_is_directory=True)
 if link.resolve()!=a.packages.resolve():raise RuntimeError('packages link does not resolve to the supplied directory')
 for pkg in json.loads((p/'lake-manifest.json').read_text())['packages']:
  observed=subprocess.check_output(['git','-C',str(a.packages/pkg['name']),'rev-parse','HEAD'],env=dict(os.environ,GIT_NO_LAZY_FETCH='1'),text=True).strip()
  if observed!=pkg['rev']:raise RuntimeError('package revision mismatch: '+pkg['name'])
 if not (a.packages/'mathlib/.lake/build/lib/lean/Mathlib.olean').is_file():raise RuntimeError('Mathlib build absent')
 cfg=json.loads((p/'comparator.json').read_text())
 if not all(c.get('enable_nanoda') is True for c in cfg.values()):raise RuntimeError('nanoda must be enabled in every comparison key')
 lean=a.toolchain.resolve()/'bin/lean';nanoda=a.toolchain.resolve()/'bin/nanoda_bin'
 paths=[p/'.lake/build/lib/lean',a.tools.resolve()/'lean4export/.lake/build/lib/lean',a.tools.resolve()/'comparator/.lake/build/lib/lean',a.tools.resolve()/'comparator/.lake/packages/lean4export/.lake/build/lib/lean',*sorted(a.packages.resolve().glob('*/.lake/build/lib/lean')),a.toolchain.resolve()/'lib/lean']
 env=dict(os.environ,PATH=str(a.toolchain.resolve()/'bin')+os.pathsep+os.environ.get('PATH',''),TMPDIR=str(p/'.lake'),LEAN_PATH=os.pathsep.join(map(str,paths)),NANODA_BIN=str(nanoda),OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',LEAN_NUM_THREADS='1',MIMALLOC_DISALLOW_ARENA_ALLOC='1')
 def call(args,target,allow_failure=False,override=None):
  if target.exists():raise RuntimeError('output exists; use a fresh extraction')
  owned=process_tree()
  if len(owned)+3>6:raise RuntimeError('process budget')
  lock_free=subprocess.run(['flock','-n',str(a.lock.resolve()),'true'],stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL).returncode==0
  start=time.monotonic();peak=0;tree_peak=0;process_peak=0;last_sample=0;lock_wait=None
  callenv=dict(env)
  if 'verification/CompareExports.lean' in args:
   callenv['LEAN_PATH']=os.pathsep.join(map(str,[paths[0],paths[2],paths[3],paths[1],*paths[4:]]))
  if override:callenv.update(override)
  proc=subprocess.Popen(['flock','--no-fork',str(a.lock.resolve()),'nice','-n','10',str(lean),'-j1','-s1024','-D','Elab.async=false',*map(str,args)],cwd=p,env=callenv,stdout=subprocess.PIPE,stderr=subprocess.PIPE,start_new_session=True)
  def pipe(stream,f):
   with f.open('wb') as h:
    for chunk in iter(lambda:stream.read(65536),b''):h.write(chunk)
  ts=[threading.Thread(target=pipe,args=(proc.stdout,target)),threading.Thread(target=pipe,args=(proc.stderr,target.with_suffix(target.suffix+'.stderr')))]
  for t in ts:t.start()
  try:
   while proc.poll() is None:
    rss=0
    for q in Path('/proc').iterdir():
     if q.name.isdigit():
      try:
       st=(q/'stat').read_text().split(') ',1)[1].split()
       if int(st[3])==proc.pid:rss+=int(st[21])*os.sysconf('SC_PAGE_SIZE')
      except (OSError,ValueError,IndexError):pass
    peak=max(peak,rss)
    if lock_wait is None:
     try:
      if Path('/proc/'+str(proc.pid)+'/comm').read_text().strip()=='lean':lock_wait=time.monotonic()-start
     except OSError:pass
    if time.monotonic()-last_sample>=5:
     owned=process_tree();tree_rss=sum(owned.values());tree_peak=max(tree_peak,tree_rss);process_peak=max(process_peak,len(owned));last_sample=time.monotonic()
     disk_used=sum(f.stat().st_size for f in root.rglob('*') if f.is_file())
     if tree_rss>9500000000 or len(owned)>6 or disk_used>50000000000 or shutil.disk_usage(root).free<100000000000:
      raise RuntimeError('aggregate resource stop')
     epoch=os.environ.get('CYCLIC_START_EPOCH')
     if epoch and time.time()>float(epoch)+36000:raise RuntimeError('stage deadline')
    if peak>8*1024**3 or time.monotonic()-start>1800:
     os.killpg(proc.pid,signal.SIGKILL);raise RuntimeError('resource limit')
    time.sleep(.2)
   proc.wait()
  finally:
   try:os.killpg(proc.pid,signal.SIGKILL)
   except ProcessLookupError:pass
   proc.wait()
   for t in ts:t.join()
  receipt={'lock_free_before':lock_free,'lock_wait_seconds_sampled':round(lock_wait or 0,3),'aggregate_peak_rss_bytes':tree_peak,'peak_processes':process_peak,'exit_code':proc.returncode,'seconds':round(time.monotonic()-start,3),'sampled_peak_rss_bytes':peak}
  target.with_suffix(target.suffix+'.json').write_text(json.dumps(receipt,indent=2)+'\n')
  if proc.returncode and not allow_failure:raise RuntimeError('call failed; see '+str(target.relative_to(root)))
  return target.read_text() if target.suffix!='.export' else ''
 if a.phase in ['all','build']:
  roots=sorted({c[k] for c in cfg.values() for k in ['challenge_module','solution_module']})+['Release', 'verification.Layer7Controls']
  seen=set();order=[]
  def visit(m):
   f=p/(m.replace('.','/')+'.lean')
   if m in seen or not f.exists():return
   seen.add(m)
   for d in re.findall(r'^(?:public )?import\s+([\w.]+)',f.read_text(),re.M):visit(d)
   order.append(m)
  for m in roots:visit(m)
  for m in order:
   obj=p/'.lake/build/lib/lean'/(m.replace('.','/')+'.olean');obj.parent.mkdir(parents=True,exist_ok=True)
   call(['-o',obj.relative_to(p),m.replace('.','/')+'.lean'],out/(m+'.log'))
   print('built',m,flush=True)
 if a.phase in ['all','axioms']:
  text=call(['axioms.lean'],out/'axioms.log')
  compared_names=sorted({n for c in cfg.values() for n in c['theorem_names']})
  for n in [*compared_names, *LAYER7_CONTROL_NAMES]:
   m=re.search("'"+re.escape(n)+r"' depends on axioms: \[([^\]]*)\]",text)
   no_axioms="'"+n+"' does not depend on any axioms" in text
   if not (no_axioms or m and set(m.group(1).split(', '))<=set(['propext','Classical.choice','Quot.sound'])):raise RuntimeError('axiom inventory failed: '+n)
 primitives=['Nat.add','Nat.sub','Nat.mul','Nat.pow','Nat.gcd','Nat.div','Nat.mod','Nat.beq','Nat.ble','Nat.land','Nat.lor','Nat.xor','Nat.shiftLeft','Nat.shiftRight','String.ofList']
 if a.phase in ['all','compare']:
  for key,c in cfg.items():
   d=out/key;d.mkdir(exist_ok=False)
   names=c['theorem_names']+c['definition_names']+c['permitted_axioms']+primitives
   for side in ['challenge','solution']:call(['--run','verification/ExportDriver.lean',c[side+'_module'],'--',*names],d/(side+'.export'))
   (d/'config.json').write_text(json.dumps(c))
   text=call(['--run','verification/CompareExports.lean',os.path.relpath(d/'challenge.export',p),os.path.relpath(d/'solution.export',p),os.path.relpath(d/'config.json',p),'final'],d/'compare.log')
   if not all(s in text for s in ['Lean default kernel accepts the solution','Nanoda kernel accepts the solution','Your solution is okay!']):raise RuntimeError('both-kernel acceptance check failed: '+key)
   print('both kernels accepted',key,flush=True)
 if a.phase=='controls':
  key,c=next(iter(cfg.items()));base=out/key;d=out/'controls';d.mkdir(exist_ok=False);rows=[]
  def comparison(ch,sol,log,override=None):
   config=d/(log+'.config.json');config.write_text(json.dumps(c))
   target=d/(log+'.log')
   text=call(['--run','verification/CompareExports.lean',os.path.relpath(ch,p),os.path.relpath(sol,p),os.path.relpath(config,p),'final'],target,True,override)
   receipt=json.loads(target.with_suffix('.log.json').read_text())
   text+=target.with_suffix('.log.stderr').read_text()
   return receipt,text
  try:
   receipt,text=comparison(base/'challenge.export',base/'challenge.export','sorry')
   expected="uncaught exception: Illegal axiom detected: 'sorryAx'"
   rows.append({'control':'sorry_scaffold','passed':receipt['exit_code']!=0 and [x for x in text.splitlines() if x.startswith('uncaught exception:')]==[expected],'observed':expected if expected in text else text,'run':receipt})
   src=p/(c['challenge_module'].replace('.','/')+'.lean');original=src.read_text()
   mutated=original.replace('(total F p)^2 ≤ (F.card : ℝ) * squares F p','(total F p)^2 < (F.card : ℝ) * squares F p',1)
   if mutated==original:raise RuntimeError('mutation target PG.cleanBound inequality not found')
   mutation=p/'Challenge/ReleaseMutation.lean';mutation.write_text(mutated)
   obj=p/'.lake/build/lib/lean/Challenge/ReleaseMutation.olean'
   call(['-o',obj.relative_to(p),'Challenge/ReleaseMutation.lean'],d/'mutation_build.log')
   names=c['theorem_names']+c['definition_names']+c['permitted_axioms']+primitives
   call(['--run','verification/ExportDriver.lean','Challenge.ReleaseMutation','--',*names],d/'mutated.export')
   receipt,text=comparison(d/'mutated.export',base/'solution.export','mismatch')
   expected="uncaught exception: Challenge and solution theorem statement do not match: 'PG.cleanBound'"
   rows.append({'control':'statement_mutation','passed':receipt['exit_code']!=0 and [x for x in text.splitlines() if x.startswith('uncaught exception:')]==[expected],'observed':expected if expected in text else text,'run':receipt})
   receipt,text=comparison(base/'challenge.export',base/'solution.export','missing_nanoda',{'NANODA_BIN':'.lake/absent-kernel'})
   rows.append({'control':'missing_nanoda','passed':receipt['exit_code']!=0 and 'Lean default kernel accepts the solution' in text and 'Nanoda kernel accepts the solution' not in text and 'Your solution is okay!' not in text and "could not execute external process '.lake/absent-kernel'" in text,'observed':text,'run':receipt})
  finally:
   (p/'Challenge/ReleaseMutation.lean').unlink(missing_ok=True)
   (d/'controls.json').write_text(json.dumps(rows,indent=2)+'\n')
  if len(rows)!=3 or not all(r['passed'] for r in rows):raise RuntimeError('defect checks failed')
  print('three expected defects rejected',flush=True)
 print('requested checks passed')
if __name__=='__main__':main()

#!/usr/bin/env python3
"""Offline Linux verification of trusted Luce sources; not a security sandbox."""
import argparse
import fcntl
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import time

from proof_checks import Checker, Call, sha256, write_json, process_group, observation_stop

class PortableChecker(Checker):
    def call(self, args, target, *, source=None, objects=None, compare=False,
             nanoda=None, allow_failure=False, program=None):
        source = source or self.source
        libraries = [self.comparator, self.parser, self.exporter] if compare else [
            self.exporter, self.comparator, self.parser]
        env = dict(self.env, LEAN_PATH=os.pathsep.join(map(str, [
            objects or self.objects, *libraries, *self.libraries])))
        if nanoda is not None:
            env['NANODA_BIN'] = str(nanoda)
        argv = ([str(self.lean), '-j1', '-s1024', '-D', 'Elab.async=false', *map(str, args)]
                if program is None else [str(program), *map(str, args)])
        stderr = target.with_suffix(target.suffix + '.stderr')
        started = time.monotonic()
        deadline = min(self.deadline, started + 1800)
        peak = dict(processes=0, anon_bytes=0, rss_bytes=0, tasks=0)
        result = None
        stop = None
        proc = None
        cleanup_empty = None
        lock_wait = None
        error = None
        try:
            with target.open('xb') as stdout, stderr.open('xb') as errors, self.lock.open('rb') as lock:
                while True:
                    if time.monotonic() >= deadline - 10:
                        raise TimeoutError('Call deadline while waiting for lock')
                    try:
                        fcntl.flock(lock, fcntl.LOCK_EX | fcntl.LOCK_NB)
                        break
                    except BlockingIOError:
                        time.sleep(.1)
                lock_wait = time.monotonic() - started
                proc = subprocess.Popen(argv, cwd=source, env=env, stdin=subprocess.DEVNULL,
                                        stdout=stdout, stderr=errors, start_new_session=True,
                                        pass_fds=(lock.fileno(),))
                try:
                    while True:
                        done = os.waitid(os.P_PID, proc.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
                        row = process_group(proc.pid)
                        for key, value in row.items():
                            peak[key] = max(peak[key], value)
                        stop = observation_stop(row)
                        if time.monotonic() >= deadline - 10:
                            stop = 'Call or whole-run deadline'
                        if stop or done is not None:
                            break
                        time.sleep(.1)
                finally:
                    # Keep the leader unreaped until its process group is killed.
                    try:
                        os.killpg(proc.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    cleanup_deadline = min(deadline, time.monotonic() + 10)
                    while True:
                        cleanup_empty = process_group(proc.pid)['processes'] == 0
                        if cleanup_empty or time.monotonic() >= cleanup_deadline:
                            break
                        time.sleep(.05)
                    result = proc.wait(timeout=max(.1, cleanup_deadline - time.monotonic()))
                    if not cleanup_empty:
                        raise RuntimeError('Process group cleanup incomplete; aborting run')
        except (OSError, RuntimeError, ValueError, subprocess.SubprocessError, KeyboardInterrupt) as exc:
            error = f'{type(exc).__name__}: {exc}'
        observation = dict(argv=argv, cwd=str(source), exit_code=result,
            seconds_including_lock_and_cleanup=round(time.monotonic()-started, 3),
            lock_wait_seconds=lock_wait, sampled_group_peaks=peak,
            process_group_empty=cleanup_empty, stop=stop, operational_error=error)
        write_json(target.with_suffix(target.suffix+'.json'), observation)
        if stop or error or result is None or result < 0 or (result and not allow_failure):
            raise RuntimeError(f'{target.name}: {stop or error or result}')
        return Call(target, stderr, observation)


def manifest_files(root):
    rows = json.loads((root/'MANIFEST.json').read_text())['files']
    expected = {row['path'] for row in rows}
    actual = {p.relative_to(root).as_posix() for p in root.rglob('*') if p.is_file()
              and '.lake' not in p.parts and '__pycache__' not in p.parts
              and p != root/'MANIFEST.json'
              and not p.relative_to(root).as_posix().startswith('checks/out/')}
    if actual != expected:
        raise ValueError(f'Manifest path mismatch: {sorted(actual ^ expected)}')
    for row in rows:
        path = root/row['path']
        if path.stat().st_size != row['bytes'] or sha256(path) != row['sha256']:
            raise ValueError(f'Manifest content mismatch: {row["path"]}')
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ('toolchain', 'packages', 'tools'):
        parser.add_argument('--'+name, type=Path, required=True)
    parser.add_argument('--lock', type=Path, required=True, help='shared lock file; created if absent')
    parser.add_argument('--cpu', type=int, help='one available CPU; default is lowest allowed CPU')
    parser.add_argument('--run-id', default=time.strftime('%Y%m%dT%H%M%S'))
    args = parser.parse_args()
    if not args.run_id or any(c not in 'abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789-_' for c in args.run_id):
        parser.error('run-id must contain only letters, digits, hyphens and underscores')
    root = Path(__file__).resolve().parents[1]
    run = root/'checks/out'/args.run_id
    started = time.monotonic()
    try:
        rows = manifest_files(root)
        allowed = os.sched_getaffinity(0)
        cpu = min(allowed) if args.cpu is None else args.cpu
        if cpu not in allowed:
            raise ValueError('Requested CPU is not available')
        os.sched_setaffinity(0, {cpu})
        run.mkdir(parents=True, exist_ok=False)
        copy = run/'source'
        for row in rows:
            destination = copy/row['path']
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(root/row['path'], destination)
        shutil.copyfile(root/'MANIFEST.json', copy/'MANIFEST.json')
        args.lock.parent.mkdir(parents=True, exist_ok=True)
        args.lock.touch(exist_ok=True)
        checker = PortableChecker(copy, args.toolchain, args.packages, args.tools, args.lock,
                                  deadline=started+6*3600, storage_root=run)
        for phase in ('lake_environment', 'build', 'axioms', 'compare', 'controls'):
            if not getattr(checker, phase)():
                raise RuntimeError(phase+' failed')
        manifest_files(copy)
        manifest_files(root)
        write_json(run/'RESULT.json', dict(status='PASS', seconds=time.monotonic()-started,
                   cpu=cpu, groups=10, theorem_roots=61, refusal_controls=5,
                   scope='Fresh local build, axiom inventory, default kernel and nanoda. Trusted offline dependencies.'))
        print('PASS:', run, flush=True)
        return 0
    except (OSError, RuntimeError, ValueError, subprocess.SubprocessError, KeyboardInterrupt) as error:
        if run.is_dir() and not (run/'RESULT.json').exists():
            write_json(run/'RESULT.json', dict(status='STOP', error=str(error), seconds=time.monotonic()-started))
        print('STOP:', error, file=sys.stderr, flush=True)
        return 1

if __name__ == '__main__':
    signal.signal(signal.SIGTERM, lambda *_: (_ for _ in ()).throw(KeyboardInterrupt()))
    raise SystemExit(main())

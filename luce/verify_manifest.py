#!/usr/bin/env python3
"""Read-only verification of the source payload, including unexpected files."""
from pathlib import Path
import hashlib,json,sys
root=Path(__file__).resolve().parent
manifest=json.loads((root/'MANIFEST.json').read_text())
expected={r['path']:r for r in manifest['files']}
actual={str(f.relative_to(root)) for f in root.rglob('*') if f.is_file() and '.lake' not in f.parts and '__pycache__' not in f.parts and f!=root/'MANIFEST.json' and not str(f.relative_to(root)).startswith('checks/out/')}
errors=[]
for rel,row in expected.items():
 f=root/rel
 if not f.is_file() or hashlib.sha256(f.read_bytes()).hexdigest()!=row['sha256'] or f.stat().st_size!=row['bytes']:errors.append(rel)
errors+=sorted(actual-set(expected))
print(json.dumps({'status':'FAIL' if errors else 'PASS','files':len(expected),'errors':errors},indent=2))
sys.exit(bool(errors))

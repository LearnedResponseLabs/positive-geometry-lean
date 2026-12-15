#!/usr/bin/env python3
"""Read-only integrity check of an extracted folder; not mathematical verification.

Every file that MANIFEST.json lists must be present as a regular file (not a link) with the recorded size and
SHA-256, and every file present must be listed. Not compared: MANIFEST.json itself, and what building and checking
create (directories named .lake or __pycache__, and checks/out/). Run it on a fresh extraction before building.
Prints PASS and exits 0, or lists every difference and exits 1. The checks are explicit tests, so they also run
under `python3 -O`.
"""
import hashlib
import json
import os
import sys
from pathlib import Path, PurePosixPath

SKIPPED_DIRS = {".lake", "__pycache__"}
SKIPPED_PREFIXES = ("checks/out/",)


def main():
    root = Path(__file__).resolve().parent
    manifest = json.loads((root / "MANIFEST.json").read_text(encoding="utf-8"))
    errors, listed = [], set()
    for row in manifest["files"]:
        rel = PurePosixPath(row["path"])
        if rel.is_absolute() or ".." in rel.parts or rel.as_posix() in listed:
            errors.append(f"bad or repeated path in the manifest: {rel}")
            continue
        listed.add(rel.as_posix())
        path = root.joinpath(*rel.parts)
        if path.is_symlink() or not path.is_file():
            errors.append(f"missing, or not a regular file: {rel}")
            continue
        data = path.read_bytes()
        if len(data) != row["bytes"]:
            errors.append(f"size differs: {rel} ({len(data)} bytes, manifest {row['bytes']})")
        elif hashlib.sha256(data).hexdigest() != row["sha256"]:
            errors.append(f"SHA-256 differs: {rel}")
    present = set()
    for dirpath, dirnames, filenames in os.walk(root, followlinks=False):
        here = Path(dirpath)
        kept = []
        for d in dirnames:
            rel = (here / d).relative_to(root).as_posix()
            if (here / d).is_symlink():
                present.add(rel)  # a link to a directory is never a payload file
            elif d not in SKIPPED_DIRS and not (rel + "/").startswith(SKIPPED_PREFIXES):
                kept.append(d)
        dirnames[:] = kept
        for f in filenames:
            rel = (here / f).relative_to(root).as_posix()
            if not rel.startswith(SKIPPED_PREFIXES):
                present.add(rel)
    present.discard("MANIFEST.json")
    errors += [f"not in the manifest: {rel}" for rel in sorted(present - listed)]
    if errors:
        print("FAIL")
        for e in errors:
            print("  " + e)
        return 1
    print(f"PASS: {len(listed)} payload files match the manifest, and no other file is present")
    return 0


if __name__ == "__main__":
    sys.exit(main())

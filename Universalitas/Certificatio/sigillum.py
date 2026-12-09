#!/usr/bin/env python3
"""Verify frozen Universalitas Git blobs and generate a SHA-256 manifest.
No network needed when the recorded revision is present locally.
Run from the repository root: python Universalitas/Certificatio/sigillum.py
"""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent

def git(*args):
    return subprocess.check_output(["git", "-C", str(ROOT), *args])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare with existing manifest")
    args = parser.parse_args()
    inventory = json.loads((HERE / "inventario_git.json").read_text(encoding="utf-8"))
    revision = inventory["revision"]
    tree = git("rev-parse", revision + "^{tree}").decode().strip()
    if tree != inventory["tree"]:
        raise SystemExit("Tree mismatch")
    rows = git("ls-tree", "-r", "-z", revision, "--", "Universalitas").split(b"\0")
    actual = {}
    for row in rows:
        if not row:
            continue
        meta, path = row.split(b"\t", 1)
        mode, kind, oid = meta.decode().split()
        if kind == "blob":
            actual[path.decode("utf-8")] = (mode, oid)
    expected = {f["path"]: (f["mode"], f["sha"]) for f in inventory["files"]}
    if len(expected) != len(inventory["files"]) or expected != actual:
        raise SystemExit("Inventory mismatch")
    lines = []
    for entry in sorted(inventory["files"], key=lambda f: f["path"]):
        data = git("cat-file", "blob", entry["sha"])
        header = ("blob " + str(len(data)) + "\0").encode()
        if len(data) != entry["size"] or hashlib.sha1(header + data).hexdigest() != entry["sha"]:
            raise SystemExit("Blob mismatch: " + entry["path"])
        lines.append(hashlib.sha256(data).hexdigest() + "  " + entry["path"] + "\n")
    manifest = "".join(lines).encode("utf-8")
    target = HERE / "SHA256SUMS.snapshot"
    if args.check:
        if target.read_bytes() != manifest:
            raise SystemExit("SHA-256 manifest mismatch")
    else:
        target.write_bytes(manifest)
    print(f"Verified {len(lines)} blobs from {revision}")
    print("Manifest SHA-256:", hashlib.sha256(manifest).hexdigest())

if __name__ == "__main__":
    main()

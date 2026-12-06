#!/usr/bin/env python3
"""PGCR v3 evidence emitter. No proof certification by source scanning."""
import argparse
import hashlib
import json
from pathlib import Path
from pgcr_hodge_picode import extract, git

DOI="10.5281/zenodo.24908393"
def sha(data):
    return hashlib.sha256(data).hexdigest()

def canonical(data):
    return json.dumps(data,sort_keys=True,separators=(",",":"),ensure_ascii=False).encode("utf-8")

def merkle(digests):
    # Domain-separated binary tree, sorted leaves, duplicates retained.
    level=sorted(bytes.fromhex(d) for d in digests)
    level=[hashlib.sha256(b"\x00"+x).digest() for x in level]
    if not level: return sha(b"\x02")
    while len(level)>1:
        if len(level)%2: level.append(level[-1])
        level=[hashlib.sha256(b"\x01"+level[i]+level[i+1]).digest() for i in range(0,len(level),2)]
    # Include multiplicity to prevent odd-leaf duplication ambiguity.
    return sha(b"\x03"+len(digests).to_bytes(8,"big")+level[0])

def collect_evidence(root):
    root=Path(root).resolve()
    if git(root,"status","--porcelain").strip():
        raise ValueError("Require clean tracked checkout")
    paths=sorted(p for p in git(root,"ls-files","-z").split("\0") if p)
    manifest={}
    for p in paths:
        f=root/p
        if f.is_symlink() or not f.is_file():
            raise ValueError("Unsupported tracked object: "+p)
        manifest[p]=sha(f.read_bytes())
    graph=extract(root)
    content_root=merkle(list(manifest.values()))
    idx=int(content_root,16)%16807
    y=[idx//7**j%7 for j in range(5)]
    u=[(-sum(y))%7]+y
    return {"protocol":"PGCR-QCAL","version":"3.0",
      "author":"José Manuel Mota Burruezo","orcid":"0009-0002-1923-0773",
      "zenodo_doi":DOI,"reference_frequency_hz":"1417001/10000",
      "geometry":{"vertices":7,"edges":21,"cycle_rank":15,"gauge_rank":6,"gram_determinant":16807},
      "evidence":{"commit":git(root,"rev-parse","HEAD").strip(),
          "source_merkle_sha256":content_root,"path_manifest_sha256":sha(canonical(manifest)),
          "source_count":len(manifest),"dependency_graph":graph,
          "axiom_audit":{"status":"PENDING","reason":"No exhaustive independently authenticated Lean inventory"},
          "lean_version":(root/"lean-toolchain").read_text().strip() if (root/"lean-toolchain").is_file() else None},
      "measurement":{"gauge_energy":graph["gauge_energy"],"cycle_energy":graph["cycle_energy"],
          "audit_coverage":None,"psi_exact":None},
      "picode_discriminant":{"sector_index_16807":idx,"y_F7_5":y,"x_U_F7_6":u,
          "sum_mod_7":sum(u)%7,"op_return_hex":None},
      "certification_status":"PENDING"}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("out",type=Path)
    args=ap.parse_args()
    cert=collect_evidence(args.root)
    args.out.write_text(json.dumps(cert,indent=2,ensure_ascii=False,sort_keys=True)+"\n",encoding="utf-8")
    print("PENDING: reproducible evidence snapshot, not formal certification")

if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Verify PGCR v3 evidence against a clean Git checkout.
Independent hash/geometry calculation; no import of the certificate emitter.
Exit 0 only for formal certification (not yet implemented); 2 for matching
pending evidence; 1 for invalid or altered evidence.
"""
import argparse
import hashlib
import json
import subprocess
from fractions import Fraction as Q
from pathlib import Path
from pgcr_hodge_picode import extract

def sha(b):
    return hashlib.sha256(b).hexdigest()

def canonical(x):
    return json.dumps(x,ensure_ascii=False,sort_keys=True,separators=(",",":")).encode()

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args],text=True)

def independent_merkle(hashes):
    nodes=[hashlib.sha256(bytes([0])+bytes.fromhex(x)).digest() for x in sorted(hashes)]
    if not nodes:
        return sha(bytes([2]))
    n=len(nodes)
    while len(nodes)>1:
        nodes=[hashlib.sha256(bytes([1])+nodes[i]+nodes[min(i+1,len(nodes)-1)]).digest()
               for i in range(0,len(nodes),2)]
    return sha(bytes([3])+n.to_bytes(8,"big")+nodes[0])

def verify(root,claimed):
    root=Path(root).resolve()
    if git(root,"status","--porcelain").strip():
        raise ValueError("dirty checkout")
    paths=sorted(p for p in git(root,"ls-files","-z").split("\0") if p)
    manifest={}
    for p in paths:
        f=root/p
        if not f.is_file() or f.is_symlink():
            raise ValueError("unsupported tracked object")
        manifest[p]=sha(f.read_bytes())
    mr=independent_merkle(list(manifest.values()))
    graph=extract(root)
    pairs=[(i,j) for i in range(7) for j in range(i+1,7)]
    w=list(map(Q,graph["edge_flow"]))
    if len(w)!=21:
        raise ValueError("invalid flow dimension")
    b=[Q(0)]*7
    for (i,j),v in zip(pairs,w):
        b[i]-=v
        b[j]+=v
    g=[(b[j]-b[i])/7 for i,j in pairs]
    eg=sum((v*v for v in g),Q(0))
    ec=sum(((v-u)**2 for v,u in zip(w,g)),Q(0))
    if eg!=Q(graph["gauge_energy"]) or ec!=Q(graph["cycle_energy"]):
        raise ValueError("independent Hodge check failed")
    idx=int(mr,16)%16807
    y=[idx//7**j%7 for j in range(5)]
    u=[(-sum(y))%7]+y
    expected={"protocol":"PGCR-QCAL","version":"3.0",
      "author":"José Manuel Mota Burruezo","orcid":"0009-0002-1923-0773",
      "zenodo_doi":"10.5281/zenodo.24908393","reference_frequency_hz":"1417001/10000",
      "geometry":{"vertices":7,"edges":21,"cycle_rank":15,"gauge_rank":6,"gram_determinant":16807},
      "evidence":{"commit":git(root,"rev-parse","HEAD").strip(),
          "source_merkle_sha256":mr,"path_manifest_sha256":sha(canonical(manifest)),
          "source_count":len(manifest),"dependency_graph":graph,
          "axiom_audit":{"status":"PENDING","reason":"No exhaustive independently authenticated Lean inventory"},
          "lean_version":(root/"lean-toolchain").read_text().strip() if (root/"lean-toolchain").is_file() else None},
      "measurement":{"gauge_energy":str(eg),"cycle_energy":str(ec),"audit_coverage":None,"psi_exact":None},
      "picode_discriminant":{"sector_index_16807":idx,"y_F7_5":y,"x_U_F7_6":u,
          "sum_mod_7":0,"op_return_hex":None},"certification_status":"PENDING"}
    if canonical(claimed)!=canonical(expected):
        raise ValueError("certificate differs from independently reconstructed evidence")
    return 2

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("root",type=Path)
    p.add_argument("certificate",type=Path)
    a=p.parse_args()
    try:
        verify(a.root,json.loads(a.certificate.read_text(encoding="utf-8")))
    except (ValueError,TypeError,KeyError,OSError,ArithmeticError,subprocess.CalledProcessError) as exc:
        print("REJECTED:",exc)
        return 1
    print("EVIDENCE_MATCHES; PENDING formal certification; not accepted as a positive certificate")
    return 2

if __name__=="__main__":
    raise SystemExit(main())

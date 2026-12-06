#!/usr/bin/env python3
"""Exact rational PGCR geometry; input provenance and proof coverage are separate."""
from fractions import Fraction as Q
from pathlib import Path
import argparse
import hashlib
import json

F0_HZ = Q(1417001, 10000)
TARGET_PSI = Q(999999, 1000000)
DET_G = 7**5

def incidence(n):
    edges = [(i,j) for i in range(n) for j in range(i+1,n)]
    return [[int(i==u)-int(i==v) for u,v in edges] for i in range(n)]

def mv(a,x):
    return [sum((Q(t)*s for t,s in zip(row,x)), Q(0)) for row in a]

def tr(a):
    return list(zip(*a))

def norm2(x):
    return sum((t*t for t in x), Q(0))

def gram():
    c = incidence(6)
    return [[int(i==j)+sum(row[i]*row[j] for row in c)
             for j in range(15)] for i in range(15)]

def hodge(w):
    b = incidence(7)
    gauge = [t/7 for t in mv(tr(b), mv(b,w))]
    cycle = [x-y for x,y in zip(w,gauge)]
    if any(mv(b,cycle)) or norm2(w)!=norm2(cycle)+norm2(gauge):
        raise ArithmeticError("Hodge identity failed")
    return cycle,gauge

def discriminant(m):
    if any(t.denominator != 1 for t in m):
        raise ValueError("discriminant input must be integral")
    return [int(t)%7 for t in mv(incidence(6),m)]

def canonical(obj):
    return json.dumps(obj,sort_keys=True,separators=(",",":"),ensure_ascii=False)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def vector(data,key,n):
    x=data[key]
    if not isinstance(x,list) or len(x)!=n:
        raise ValueError(f"{key}: expected {n} entries")
    if any(not isinstance(t,(str,int)) or isinstance(t,bool) for t in x):
        raise ValueError(f"{key}: use rational strings or integers")
    return [Q(t) for t in x]

def corpus_manifest(root):
    out={}
    for p in sorted(root.rglob("*")):
        if not p.is_file() or p.is_symlink() or set(p.relative_to(root).parts)&{".git",".lake","__pycache__"}:
            continue
        if p.suffix in {".lean",".tex",".py",".toml",".json",".yml",".yaml"} or p.name=="lean-toolchain":
            out[p.relative_to(root).as_posix()]=digest(p.read_bytes())
    return out

def evaluate(data):
    w=vector(data,"edge_flow",21)
    v=vector(data,"defect",15)
    m=vector(data,"discriminant_coordinates",15)
    cycle,gauge=hodge(w)
    phi=discriminant(m)
    e=norm2(v)+norm2(mv(incidence(6),v))
    if e!=sum((a*b for a,b in zip(v,mv(gram(),v))),Q(0)):
        raise ArithmeticError("Gram identity failed")
    total=data["total_declarations"]
    ok=data["audited_declarations"]
    if not isinstance(total,list) or not isinstance(ok,list) or any(not isinstance(t,str) or not t for t in total+ok):
        raise ValueError("declaration inventories must be lists of nonempty names")
    if not total or len(set(total))!=len(total) or len(set(ok))!=len(ok) or not set(ok)<=set(total):
        raise ValueError("invalid or empty audit inventory")
    ratio=Q(len(ok),len(total))
    psi=ratio/(1+e)
    closure=None if norm2(w)==0 else norm2(cycle)/norm2(w)
    return {"f0_hz":str(F0_HZ),"target_psi":str(TARGET_PSI),
        "det_gram":DET_G,"gauge_energy":str(norm2(gauge)),
        "cycle_energy":str(norm2(cycle)),
        "hodge_closure":None if closure is None else str(closure),
        "defect_energy":str(e),"discriminant_vector":phi,
        "discriminant_zero":all(t==0 for t in phi),
        "audit_ratio_claimed":str(ratio),"psi_rational_conditional":str(psi),
        "audit_evidence_independently_verified":False,
        "input_provenance":data.get("provenance","unspecified"),
        "note":"No universal coherence score inferred. Inputs and audit inventory require provenance verification."}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("--input",type=Path,required=True)
    args=ap.parse_args()
    if not args.root.is_dir():
        ap.error("root must be a directory")
    raw=args.input.read_bytes()
    report=evaluate(json.loads(raw))
    report["input_sha256"]=digest(raw)
    report["corpus_manifest"]=corpus_manifest(args.root)
    report["report_sha256"]=digest(canonical(report).encode())
    print(json.dumps(report,indent=2,ensure_ascii=False,sort_keys=True))

if __name__=="__main__":
    main()

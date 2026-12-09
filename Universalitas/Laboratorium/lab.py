#!/usr/bin/env python3
"""QCAL Laboratorium 0.2 — independent Gaussian estimates, known uncertainties.
No raw signal detection. No automatic verification of physical controls.
Usage: python lab.py protocol.json measurements.csv report.json
         python lab.py --self-test
"""
import csv, json, math, hashlib, sys, pathlib
from statistics import NormalDist
from datetime import datetime, timezone
VERSION="0.2"
def canonical(x):
    return json.dumps(x,sort_keys=True,separators=(",",":"),ensure_ascii=False,allow_nan=False).encode()
def digest(x): return hashlib.sha256(canonical(x)).hexdigest()
def evaluate(p, rows):
    n=p["n"]; alpha=p["alpha"]; family=p["family"]
    pred=p["pred"]; tol=p["tol"]; common=p.get("sigma_common",0)
    if type(n) is not int or n<1 or len(rows)!=n: raise ValueError("fixed sample size")
    if type(family) is not int or family<1 or not 1e-8<=alpha<1: raise ValueError("family/alpha")
    if not all(map(math.isfinite,[pred,tol,common])) or min(tol,common)<0: raise ValueError("window/uncertainty")
    if not p.get("id") or not p.get("method") or not p.get("holdout"): raise ValueError("missing protocol metadata")
    ids=[r["id"] for r in rows]
    if len(set(ids))!=n or any(not x for x in ids): raise ValueError("duplicate/empty ID")
    x=[float(r["valor"]) for r in rows]; s=[float(r["sigma"]) for r in rows]
    if not all(math.isfinite(v) for v in x+s) or min(s)<=0: raise ValueError("invalid measurement")
    scale=min(s); w=[(scale/v)**2 for v in s]; sw=math.fsum(w)
    mean=math.fsum((a/sw)*b for a,b in zip(w,x))
    se=math.hypot(scale/math.sqrt(sw),common)
    z=-NormalDist().inv_cdf(alpha/(2*family))
    lo,hi=mean-z*se,mean+z*se; pl,ph=pred-tol,pred+tol
    if not all(map(math.isfinite,[mean,se,z,lo,hi,pl,ph])) or se<=0: raise ValueError("numerical range")
    decision="RECTIFICATIO" if hi<pl or lo>ph else "CONCORDANTIA" if lo>=pl and hi<=ph else "INDETERMINATIO"
    return dict(mean=mean,se=se,z=z,interval=[lo,hi],prediction=[pl,ph],decision=decision,
                family_confidence=1-alpha,origin="unverified",status="NO CONFIRMATORY VERDICT",
                limitations="Known independent Gaussian errors plus independent common Gaussian offset; fixed weights and sample size; no raw signal detection or verified controls.")
def selftest():
    p=dict(id="SYNTHETIC",method="unit test",holdout="synthetic",n=10,alpha=.05,family=7,pred=29.026,tol=.05)
    def rows(m,s=.02): return [dict(id=str(i),valor=m,sigma=s) for i in range(10)]
    cases=[]
    for name,m,s,expected in [("compatible",29.026,.02,"CONCORDANTIA"),("incompatible",29.2,.02,"RECTIFICATIO"),("uncertain",29.026,.2,"INDETERMINATIO")]:
        result=evaluate(p,rows(m,s)); assert result["decision"]==expected
        cases.append(dict(test=name,passed=True,result=result))
    result=evaluate(dict(p,sigma_common=.1),rows(29.026)); assert result["se"]>=.1
    cases.append(dict(test="common uncertainty floor",passed=True,result=result))
    for name,r in [("fixed N",rows(29.026)[:-1]),("duplicate", [rows(29.026)[0]]*10),("zero sigma",rows(29.026,0))]:
        try: evaluate(p,r)
        except ValueError: cases.append(dict(test=name,passed=True))
        else: raise AssertionError(name)
    return dict(version=VERSION,origin="synthetic",tests=cases,passed=len(cases))
if __name__=="__main__":
    if sys.argv[1:]==["--self-test"]: print(json.dumps(selftest(),indent=2,allow_nan=False))
    else:
        protocol,measurements,output=map(pathlib.Path,sys.argv[1:])
        p=json.loads(protocol.read_text(encoding="utf-8")); raw=measurements.read_bytes()
        rows=list(csv.DictReader(raw.decode("utf-8-sig").splitlines()))
        result=dict(version=VERSION,created=datetime.now(timezone.utc).isoformat(),protocol=p,protocol_sha256=digest(p),data_sha256=hashlib.sha256(raw).hexdigest(),data=rows,result=evaluate(p,rows))
        result["report_sha256"]=digest(result)
        with output.open("x",encoding="utf-8") as f: json.dump(result,f,indent=2,allow_nan=False)

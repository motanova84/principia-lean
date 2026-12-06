#!/usr/bin/env python3
"""PGCR v2: deterministic source dependency observations, not proof certification."""
from pathlib import Path
from fractions import Fraction as Q
import argparse
import ast
import hashlib
import json
import re
import subprocess
from qcal_coherence_sensor import hodge, norm2, incidence, mv, canonical, corpus_manifest

RULES = [
    (1,r"CodigoTriangular|Inciden"),
    (2,r"Projector|Rigidit|HitoStructural|Gram|Sylvester"),
    (3,r"Dual|Discriminan|Eslabon|Quotient"),
    (4,r"Fourier|Reductio|Spectr"),
    (5,r"MensaCedrina|Anisotrop"),
    (6,r"MensuraCoherentiae|pgcr|sensor|audit|test_|Hodge"),
]
EDGES=[(i,j) for i in range(7) for j in range(i+1,7)]
def classify(path):
    if path.startswith(".github/workflows/") or "/PGCR/" in path:
        return 6
    return next((i for i,p in RULES if re.search(p,Path(path).name,re.I)),0)

def git(root,*args):
    return subprocess.check_output(["git","-C",str(root),*args],text=True)

def lean_header(text):
    # Lexical removal of nested comments; only source-level import observations.
    out=[]; i=0; depth=0; quoted=False
    while i<len(text):
        pair=text[i:i+2]
        if depth:
            if pair=="/-": depth+=1; i+=2; continue
            if pair=="-/": depth-=1; i+=2; continue
            out.append("\n" if text[i]=="\n" else " "); i+=1; continue
        if quoted:
            if text[i]=="\\": out.extend("  "); i+=2; continue
            if text[i]=='"': quoted=False
            out.append(" "); i+=1; continue
        if pair=="/-": depth=1; out.extend("  "); i+=2; continue
        if pair=="--":
            j=text.find("\n",i)
            if j<0: break
            i=j; continue
        if text[i]=='"': quoted=True; out.append(" "); i+=1; continue
        out.append(text[i]); i+=1
    if depth or quoted: raise ValueError("unterminated Lean comment/string")
    return re.findall(r"^\s*import\s+([^\n]+)", "".join(out),re.M)

def extract(root):
    paths=sorted(p for p in git(root,"ls-files","-z").split("\0") if p)
    sources=[p for p in paths if Path(p).suffix in {".lean",".tex",".py"} and (root/p).is_file() and not (root/p).is_symlink()]
    modules={p[:-5].replace("/","."):p for p in sources if p.endswith(".lean")}
    py_modules={p[:-3].replace("/","."):p for p in sources if p.endswith(".py")}
    edges=[]; unresolved=[]; labels={}; refs=[]
    def record(src,dst,kind):
        edges.append({"source":src,"target":dst,"kind":kind})
    for p in sources:
        text=(root/p).read_text(encoding="utf-8")
        if p.endswith(".lean"):
            for line in lean_header(text):
                for name in line.split():
                    if name in modules: record(p,modules[name],"lean-import")
                    else: unresolved.append([p,name,"lean-import"])
        elif p.endswith(".py"):
            try: tree=ast.parse(text)
            except SyntaxError as e:
                unresolved.append([p,str(e),"python-syntax"]); continue
            for node in ast.walk(tree):
                names=[]
                if isinstance(node,ast.Import): names=[a.name for a in node.names]
                elif isinstance(node,ast.ImportFrom):
                    if node.level:
                        unresolved.append([p,node.module,"python-relative-import"]); continue
                    names=[node.module] if node.module else []
                for name in names:
                    local=(str(Path(p).parent/name.replace(".","/"))+".py")
                    if name in py_modules: record(p,py_modules[name],"python-import")
                    elif local in sources: record(p,local,"python-import")
                    else: unresolved.append([p,name,"python-import"])
        else:
            text=re.sub(r"(?<!\\)%[^\n]*","",text)
            for name in re.findall(r"\\label\{([^}]+)\}",text):
                labels.setdefault(name,[]).append(p)
            for name in re.findall(r"\\(?:eqref|ref)\{([^}]+)\}",text): refs.append((p,name))
            for name in re.findall(r"\\(?:input|include)\{([^}]+)\}",text):
                name=name if name.endswith(".tex") else name+".tex"
                candidates=sorted(set(x for x in (name,str(Path(p).parent/name)) if x in sources))
                if len(candidates)==1: record(p,candidates[0],"tex-include")
                else: unresolved.append([p,name,"tex-include"])
    for p,name in refs:
        targets=labels.get(name,[])
        if len(targets)==1: record(p,targets[0],"tex-reference")
        else: unresolved.append([p,name,"tex-reference"])
    # Deduplicate relation triples. No declaration weights or artificial return edges.
    edges=[dict(zip(("source","target","kind"),t)) for t in sorted(set((e["source"],e["target"],e["kind"]) for e in edges))]
    w=[Q(0)]*21
    for e in edges:
        i,j=classify(e["source"]),classify(e["target"])
        e["nodes"]=[i,j]
        if i!=j: w[EDGES.index(tuple(sorted((i,j))))]+=1 if i<j else -1
    c,g=hodge(w)
    # incidence() uses + at lower endpoint; negate for source-to-target boundary.
    boundary=[-t for t in mv(incidence(7),w)]
    commits=[line.split() for line in git(root,"rev-list","--parents","HEAD").splitlines()]
    return {"scope":"tracked source-level dependencies; not elaborated theorem graph",
        "classification":{p:classify(p) for p in sources},
        "classification_policy":"ordered filename rules and default root; model convention, not canonical invariant",
        "edges":edges,"unresolved_or_external":sorted(unresolved,key=str),
        "commit_parent_graph":commits,
        "edge_flow":[str(x) for x in w],"boundary":[str(x) for x in boundary],
        "gauge_energy":str(norm2(g)),"cycle_energy":str(norm2(c)),
        "flow_closed":not any(boundary),
        "audit_coverage":None,"psi_global":None,
        "audit_status":"UNVERIFIED: requires commit-bound exhaustive Lean evidence"}

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("root",type=Path)
    ap.add_argument("--out",type=Path)
    args=ap.parse_args()
    root=args.root.resolve()
    report=extract(root)
    report["commit"]=git(root,"rev-parse","HEAD").strip()
    report["dirty_worktree"]=bool(git(root,"status","--porcelain"))
    report["source_manifest"]=corpus_manifest(root)
    seal=hashlib.sha256(canonical(report).encode()).hexdigest()
    idx=int(seal,16)%16807
    y=[(idx//7**j)%7 for j in range(5)]
    payload={"protocol":"PGCR-QCAL-v2.0-Hodge-piCODE",
        "f0_hz":"1417001/10000","report":report,"sha256_seal":seal,
        "hash_sector":{"index":idx,"y_F7_5":y,"x_U_F7_6":[(-sum(y))%7]+y,
            "note":"Digest-derived identifier, not the lattice residue Phi(m)"},
        "picode_anchor":{"status":"PENDING_VERIFIED_EVIDENCE","op_return_hex":None}}
    rendered=json.dumps(payload,indent=2,ensure_ascii=False,sort_keys=True)
    print(rendered)
    if args.out: args.out.write_text(rendered+"\n",encoding="utf-8")

if __name__=="__main__":
    main()

#!/usr/bin/env python3
"""Audit the explicit #print axioms inventory of one independently built source.
Not a whole-environment declaration audit. Fail closed on missing output."""
import re
import sys
from pathlib import Path

PURE = {"propext", "Classical.choice", "Quot.sound"}
EXTRA = {"Lean.ofReduceBool", "Lean.trustCompiler"}

def audit(source, log):
    src = Path(source).read_text(encoding="utf-8")
    out = Path(log).read_text(encoding="utf-8")
    expected = re.findall(r"^\s*#print axioms\s+(\S+)\s*$", src, re.M)
    if not expected or len(expected) != len(set(expected)):
        raise ValueError("Empty or duplicate source inventory")
    if re.search(r"\bsorryAx\b|\berror:|declaration uses .sorry.", out):
        raise ValueError("Lean error or sorry dependency")
    results = {}
    for line in out.splitlines():
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*)\]", line.strip())
        if m:
            name, deps = m.groups()
            if name in results:
                raise ValueError(f"Duplicate report: {name}")
            results[name] = {x.strip() for x in deps.split(",") if x.strip()}
            continue
        m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line.strip())
        if m:
            if m[1] in results:
                raise ValueError(f"Duplicate report: {m[1]}")
            results[m[1]] = set()
    matched = set()
    pure = extra = 0
    for target in expected:
        candidates = [name for name in results if name == target or name.endswith("." + target)]
        if len(candidates) != 1 or candidates[0] in matched:
            raise ValueError(f"Missing or ambiguous report: {target}: {candidates}")
        name = candidates[0]
        matched.add(name)
        deps = results[name]
        unknown = deps - PURE - EXTRA
        if unknown:
            raise ValueError(f"Unauthorized axioms in {name}: {sorted(unknown)}")
        if deps & EXTRA:
            extra += 1
            level = "EXTENDED TRUST"
        else:
            pure += 1
            level = "STANDARD AXIOMS"
        print(f"[{level}] {name}: {sorted(deps)}")
    if set(results) != matched:
        raise ValueError("Unexpected reports: " + str(sorted(set(results) - matched)))
    print(f"PASS: {len(matched)}/{len(expected)} explicit declarations; standard={pure}; extended={extra}")

if __name__ == "__main__":
    try:
        if len(sys.argv) != 3:
            raise ValueError("Usage: audit_axioms.py SOURCE.lean LEAN.log")
        audit(*sys.argv[1:])
    except (ValueError, OSError) as exc:
        print(f"FAIL: {exc}", file=sys.stderr)
        sys.exit(1)

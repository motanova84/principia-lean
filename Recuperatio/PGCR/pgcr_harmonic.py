#!/usr/bin/env python3
"""PGCR v3.1 deterministic torus model, not an experimental measurement."""
from fractions import Fraction as Q
import hashlib
import json
import math
import re

F0_HZ = Q(1417001, 10000)
PSI_STAR = Q(999999, 1000000)
RELATIVE_PERIOD = Q(1470)/(29*F0_HZ)
ABSOLUTE_PERIOD = Q(1470)/F0_HZ

def exact(x):
    if isinstance(x, bool) or not isinstance(x, (int,str,Q)):
        raise ValueError("Use exact rational input, not floating point")
    return Q(x)

def build_zero_trace_profile():
    b = [Q(2)] + [Q(-1,14)]*14
    return [x-Q(1,15) for x in b]

def compute_modal_frequencies():
    return [F0_HZ*(1+b/7) for b in build_zero_trace_profile()]

def evaluate_toroidal_dynamics(t_sec, v_defect=None, permanent_merkle_sha256=""):
    t=exact(t_sec)
    if permanent_merkle_sha256 and not re.fullmatch(r"[a-f0-9]{64}",permanent_merkle_sha256):
        raise ValueError("Invalid permanent SHA-256")
    v=[Q(0)]*15 if v_defect is None else list(map(exact,v_defect))
    if len(v)!=15:
        raise ValueError("Expected 15 coordinates")
    freqs=compute_modal_frequencies()
    q=[(nu*t+x/7)%1 for nu,x in zip(freqs,v)]
    dq=[((nu-F0_HZ)*t+x/7)%1 for nu,x in zip(freqs,v)]
    orient=math.fsum(math.cos(math.pi*float(x))**2 for x in dq)/15
    payload={"domain":"PGCR-v3.1-harmonic","permanent_merkle_sha256":permanent_merkle_sha256,
        "f0_hz_exact":str(F0_HZ),"t_sec_exact":str(t),
        "defect_coordinates":[str(x) for x in v],
        "modal_frequencies_15_rat":[str(x) for x in freqs],
        "phases_turns_exact":[str(x) for x in q],
        "relative_turns_exact":[str(x) for x in dq]}
    seal=hashlib.sha256(json.dumps(payload,sort_keys=True,separators=(",",":")).encode()).hexdigest()
    return {
        "model_note":"Prescribed torus dynamics, not a physical vacuum measurement. Circular embedding has diagonal metric, not G.",
        "f0_hz_exact":str(F0_HZ),"t_sec_exact":str(t),
        "defect_coordinates_15_rat":[str(x) for x in v],
        "longitudinal_freq_hz":{"exact_rat":str(freqs[0]),"decimal_6":f"{float(freqs[0]):.6f}"},
        "transverse_freq_hz":{"exact_rat":str(freqs[1]),"decimal_6":f"{float(freqs[1]):.6f}"},
        "modal_mean_hz":{"exact_rat":str(sum(freqs)/15),"decimal_4":f"{float(sum(freqs)/15):.4f}"},
        "modal_frequencies_15_rat":[str(x) for x in freqs],
        "phases_turns_15_rat":[str(x) for x in q],
        "relative_turns_15_rat":[str(x) for x in dq],
        "relative_period_sec_exact":str(RELATIVE_PERIOD),
        "absolute_period_sec_exact":str(ABSOLUTE_PERIOD),
        "psi_orient_t":{"symbolic_formula":"sum cos^2(pi*dq_p)/15",
            "numerical_eval_approx":round(orient,8),"decimal_6":f"{orient:.6f}",
            "precision_note":"Binary64 approximation; not a certified interval."},
        "seals":{"permanent_document_merkle_sha256":permanent_merkle_sha256,"dynamic_phase_sha256":seal}}

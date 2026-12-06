#!/usr/bin/env python3
"""PGCR-QCAL 3.1-RESONANTIA-ACTIVA. Evidence packaging, not accreditation."""
import argparse
import hashlib
import json
from pathlib import Path
from fractions import Fraction
from pgcr_harmonic import evaluate_toroidal_dynamics
from pgcr_certificate import collect_evidence, merkle, canonical

DOI = "10.5281/zenodo.24908393"
SUFFIXES = {".txt", ".md", ".tex", ".json", ".pdf", ".lean"}

def sha(data):
    return hashlib.sha256(data).hexdigest()

def document_evidence(source):
    if source.is_symlink() or not source.is_file():
        raise ValueError("Expected a regular source file")
    if source.suffix.lower() not in SUFFIXES:
        raise ValueError("Unsupported document format")
    raw = source.read_bytes()
    if not raw:
        raise ValueError("Empty document")
    digest = sha(raw)
    root = merkle([digest])
    idx = int(root, 16) % 16807
    y = [idx // 7**i % 7 for i in range(5)]
    u = [(-sum(y)) % 7] + y
    return {
        "source_kind": "document",
        "source_sha256": digest,
        "source_merkle_sha256": root,
        "source_bytes": len(raw),
        "dependency_graph": None,
        "measurement": {
            "gauge_energy": None, "cycle_energy": None,
            "defect_norm_G_sq": None, "audit_coverage": None,
            "psi_exact": None
        },
        "hash_sector": {
            "sector_index_16807": idx, "y_F7_5": y,
            "x_U_F7_6": u, "sum_mod_7": sum(u) % 7
        },
        "limitations": [
            "Raw byte integrity does not establish semantic truth.",
            "No verified dependency graph or formal proposition inventory supplied.",
            "Digest-derived sector is not the lattice residue Phi(m)."
        ]
    }

def transmute_textual_inspection(source_path, evolution_t_sec=Fraction(0), v_defect=None):
    source = Path(source_path)
    if source.is_dir() and not source.is_symlink():
        evidence = {"source_kind": "git_repository",
                    "repository_evidence": collect_evidence(source)}
    else:
        evidence = document_evidence(source)
    envelope = {
        "protocol": "PGCR-QCAL", "version": "3.1-RESONANTIA-ACTIVA",
        "protocol_author": "José Manuel Mota Burruezo",
        "protocol_orcid": "0009-0002-1923-0773",
        "reference_doi": DOI,
        "reference_frequency_hz": "1417001/10000",
        "target_coherence": "999999/1000000",
        "geometry_K7": {"vertices": 7, "edges": 21, "cycle_rank": 15,
                        "gauge_rank": 6, "gram_determinant": 16807},
        "coding_parameters": {"length": 35, "dimension": 15,
                              "minimum_distance": 5, "field_order": 2,
                              "note": "Reference code; encoding and decoding not applied by this tool."},
        "evidence": evidence,
        "certification_status": "PENDING",
        "picode_anchor": {"status": "NOT_AUTHORIZED", "op_return_hex": None},
        "trusted_timestamp": None,
        "digital_signature": None
    }
    # Keep the permanent evidence commitment independent of model time.
    permanent_root = (evidence["repository_evidence"]["evidence"]["source_merkle_sha256"]
                      if evidence["source_kind"] == "git_repository"
                      else evidence["source_merkle_sha256"])
    envelope["permanent_evidence_sha256"] = sha(canonical(evidence))
    envelope["dynamic_harmonic_state"] = evaluate_toroidal_dynamics(
        evolution_t_sec, v_defect=v_defect,
        permanent_merkle_sha256=permanent_root)
    envelope["dynamic_harmonic_state"]["coordinate_provenance"] = (
        "zero reference model, not an observed defect vector" if v_defect is None
        else "caller-supplied model coordinates, not independently verified")
    envelope["envelope_sha256"] = sha(canonical(envelope))
    return envelope

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("--time", default="0", help="Exact rational evolution time in seconds")
    args = parser.parse_args()
    if args.source.resolve() == args.output.resolve():
        parser.error("Output must not overwrite original evidence")
    result = transmute_textual_inspection(args.source, Fraction(args.time))
    # Exclusive creation protects the original and existing certificates.
    with args.output.open("x", encoding="utf-8") as f:
        json.dump(result, f, ensure_ascii=False, sort_keys=True, indent=2)
        f.write("\n")
    print("PENDING: evidence envelope written; no formal or official certification.")
    return 2

if __name__ == "__main__":
    raise SystemExit(main())

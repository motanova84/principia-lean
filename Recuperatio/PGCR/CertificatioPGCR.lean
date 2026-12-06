import Mathlib
open Matrix BigOperators
namespace QCAL_CertificatioPGCR

/-! PGCR v3 candidate adapted from JMMB, DOI 10.5281/zenodo.24908393.
Predicates check mathematical fields, not external evidence authenticity.
Permutation invariance here is reindexing, not arbitrary source refactoring. -/

theorem sum_invariant_under_renaming {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → ℚ) :
    (∑ i : Fin n, f (σ i)) = ∑ i : Fin n, f i :=
  Equiv.sum_comp σ f

theorem audit_counts_invariant {n : ℕ} (σ : Equiv.Perm (Fin n))
    (is_ok : Fin n → Bool) :
    (Finset.univ.filter fun i => is_ok (σ i) = true).card =
    (Finset.univ.filter fun i => is_ok i = true).card := by
  refine Finset.card_bij (fun i _ => σ i) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi
  · intro i₁ _ i₂ _ h_eq
    exact σ.injective h_eq
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
    simpa using hj

inductive CertStatus
  | CERTIFIED
  | VERIFIED_DAG_OPEN_FLOW
  | PENDING
  | REJECTED
  deriving DecidableEq, Repr

structure PGCRCertificate where
  version : String
  doi : String
  gram_det : ℕ
  decls_total : ℕ
  decls_audited : ℕ
  sorry_count : ℕ
  unauthorized_axioms : ℕ
  gauge_energy_num : ℚ
  sector_U : Fin 6 → ZMod 7
  status : CertStatus

def verifyCertificate (c : PGCRCertificate) : Prop :=
  c.gram_det = 7 ^ 5 ∧
  0 < c.decls_total ∧
  c.decls_audited = c.decls_total ∧
  c.sorry_count = 0 ∧
  c.unauthorized_axioms = 0 ∧
  0 ≤ c.gauge_energy_num ∧
  (∑ j : Fin 6, c.sector_U j) = 0 ∧
  ((c.status = CertStatus.CERTIFIED ∧ c.gauge_energy_num = 0) ∨
   (c.status = CertStatus.VERIFIED_DAG_OPEN_FLOW ∧ 0 < c.gauge_energy_num))

theorem reject_if_incomplete_or_defective (c : PGCRCertificate)
    (h_defect : 0 < c.sorry_count ∨ 0 < c.unauthorized_axioms ∨
                c.decls_audited ≠ c.decls_total ∨ (∑ j : Fin 6, c.sector_U j) ≠ 0) :
    ¬ verifyCertificate c := by
  unfold verifyCertificate
  rintro ⟨_, _, h_cov, h_sorry, h_ax, _, h_sum, _⟩
  rcases h_defect with h1 | h2 | h3 | h4
  · omega
  · omega
  · exact h3 h_cov
  · exact h4 h_sum

theorem reject_pending (c : PGCRCertificate) (h : c.status = CertStatus.PENDING) :
    ¬ verifyCertificate c := by
  rintro ⟨_, _, _, _, _, _, _, hs⟩
  rcases hs with ⟨hs,_⟩ | ⟨hs,_⟩ <;> rw [h] at hs <;> contradiction

theorem dag_valid_and_cycle_closure_iff (c : PGCRCertificate) (h_ver : verifyCertificate c) :
    (1 / (1 + c.gauge_energy_num)) * ((c.decls_audited : ℚ) / (c.decls_total : ℚ)) = 1 ↔
      c.gauge_energy_num = 0 := by
  rcases h_ver with ⟨_, h_tot_pos, h_cov, _, _, h_ge_nonneg, _, _⟩
  have h_tot_q : (0 : ℚ) < (c.decls_total : ℚ) := Nat.cast_pos.mpr h_tot_pos
  have h_ratio : (c.decls_audited : ℚ) / (c.decls_total : ℚ) = 1 := by
    rw [h_cov, div_self (ne_of_gt h_tot_q)]
  simp only [h_ratio, mul_one]
  have h_denom : 0 < 1 + c.gauge_energy_num := by linarith
  constructor
  · intro h_psi
    rw [div_eq_one_iff_eq (ne_of_gt h_denom)] at h_psi
    linarith
  · intro h
    rw [h]
    norm_num

#print axioms sum_invariant_under_renaming
#print axioms audit_counts_invariant
#print axioms reject_if_incomplete_or_defective
#print axioms reject_pending
#print axioms dag_valid_and_cycle_closure_iff
end QCAL_CertificatioPGCR

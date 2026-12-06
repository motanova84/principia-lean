import Mathlib
open Real
namespace QCAL_Circuiris

/-! Circuiris: mathematical construction, candidate pending kernel audit.
beta1 is measured from the horizontal plane. The complementary angle
alpha is measured from the vertical axis. The helical curve is not
asserted to be a geodesic. -/

noncomputable def degToRad (deg : ℝ) : ℝ := deg * Real.pi / 180

structure CircuirisParams where
  H_s : ℝ
  y_0 : ℝ
  beta1_deg : ℝ
  kappa_star : ℝ
  theta_qcal : ℝ
  phi_in_deg : ℝ
  phi_out_deg : ℝ
  h_Hs_pos : 0 < H_s
  h_y0 : 0 ≤ y_0
  h_height : y_0 < H_s
  h_beta_pos : 0 < degToRad beta1_deg
  h_beta_lt : degToRad beta1_deg < Real.pi / 2

noncomputable def canonicalParams (H_s y_0 : ℝ)
    (hHs : 0 < H_s) (hy0 : 0 ≤ y_0) (hy : y_0 < H_s) : CircuirisParams where
  H_s := H_s
  y_0 := y_0
  beta1_deg := 42.2016
  kappa_star := -0.155834
  theta_qcal := 3.005916
  phi_in_deg := -88.24
  phi_out_deg := 91.76
  h_Hs_pos := hHs
  h_y0 := hy0
  h_height := hy
  h_beta_pos := by unfold degToRad; positivity
  h_beta_lt := by
    unfold degToRad
    linarith [Real.pi_pos]

noncomputable def slope (P : CircuirisParams) : ℝ :=
  1 / Real.tan (degToRad P.beta1_deg)

noncomputable def r_fold (P : CircuirisParams) : ℝ :=
  (P.H_s - P.y_0) / Real.tan (degToRad P.beta1_deg)

theorem r_fold_pos (P : CircuirisParams) : 0 < r_fold P := by
  unfold r_fold
  exact div_pos (sub_pos.mpr P.h_height)
    (Real.tan_pos_of_pos_of_lt_pi_div_two P.h_beta_pos P.h_beta_lt)

structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

def vertexS : Vec3 := ⟨0,0,0⟩

noncomputable def Gamma (P : CircuirisParams) (s phi : ℝ) : Vec3 :=
  let z_s := P.H_s * (s / (4 * Real.pi))
  let r_s := z_s * slope P
  ⟨r_s * Real.cos (s + phi), r_s * Real.sin (s + phi), z_s⟩

noncomputable def buoyB (P : CircuirisParams) (phi : ℝ) : Vec3 :=
  Gamma P (4 * Real.pi) phi

theorem Gamma_zero_eq_S (P : CircuirisParams) (phi : ℝ) :
    Gamma P 0 phi = vertexS := by
  simp [Gamma, vertexS]

theorem buoyB_height_eq_Hs (P : CircuirisParams) (phi : ℝ) :
    (buoyB P phi).z = P.H_s := by
  have hp : (4 * Real.pi) ≠ 0 := by positivity
  simp [buoyB, Gamma, hp]

theorem Gamma_on_cone_mantle (P : CircuirisParams) (s phi : ℝ) :
    (Gamma P s phi).x ^ 2 + (Gamma P s phi).y ^ 2 =
    ((Gamma P s phi).z * slope P)^2 := by
  change (P.H_s * (s / (4 * Real.pi)) * slope P * Real.cos (s+phi))^2 +
    (P.H_s * (s / (4 * Real.pi)) * slope P * Real.sin (s+phi))^2 = _
  let r := P.H_s * (s / (4 * Real.pi)) * slope P
  change (r * Real.cos (s+phi))^2 + (r * Real.sin (s+phi))^2 = r^2
  calc
    _ = r^2 * (Real.sin (s+phi)^2 + Real.cos (s+phi)^2) := by ring
    _ = r^2 := by rw [Real.sin_sq_add_cos_sq, mul_one]

noncomputable def s_fold (P : CircuirisParams) : ℝ :=
  4 * Real.pi * ((P.H_s-P.y_0)/P.H_s)

theorem s_fold_in_interval (P : CircuirisParams) :
    0 ≤ s_fold P ∧ s_fold P ≤ 4 * Real.pi := by
  have hp : 0 < 4 * Real.pi := by positivity
  have hl : 0 ≤ (P.H_s-P.y_0)/P.H_s :=
    div_nonneg (sub_nonneg.mpr (le_of_lt P.h_height)) (le_of_lt P.h_Hs_pos)
  have hu : (P.H_s-P.y_0)/P.H_s ≤ 1 :=
    (div_le_one P.h_Hs_pos).mpr (by linarith [P.h_y0])
  unfold s_fold
  exact ⟨mul_nonneg (le_of_lt hp) hl, by
    simpa using mul_le_mul_of_nonneg_left hu (le_of_lt hp)⟩

theorem Gamma_at_fold_section (P : CircuirisParams) (phi : ℝ) :
    (Gamma P (s_fold P) phi).z = P.H_s-P.y_0 ∧
    (Gamma P (s_fold P) phi).x^2 + (Gamma P (s_fold P) phi).y^2 = (r_fold P)^2 := by
  have hHs : P.H_s ≠ 0 := ne_of_gt P.h_Hs_pos
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hz : (Gamma P (s_fold P) phi).z = P.H_s-P.y_0 := by
    change P.H_s * (4 * Real.pi * ((P.H_s-P.y_0)/P.H_s) / (4 * Real.pi)) = _
    field_simp [hHs,hpi] <;> ring
  refine ⟨hz, ?_⟩
  rw [Gamma_on_cone_mantle, hz]
  simp [slope, r_fold, div_eq_mul_inv]

noncomputable def precessionAxis (P : CircuirisParams) (phi : ℝ) : Vec3 :=
  let a := degToRad P.theta_qcal
  ⟨Real.sin a * Real.cos phi, Real.sin a * Real.sin phi, Real.cos a⟩

theorem precession_axis_unit (P : CircuirisParams) (phi : ℝ) :
    (precessionAxis P phi).x^2 + (precessionAxis P phi).y^2 +
    (precessionAxis P phi).z^2 = 1 := by
  let a := degToRad P.theta_qcal
  change (Real.sin a * Real.cos phi)^2 + (Real.sin a * Real.sin phi)^2 + Real.cos a^2 = 1
  calc
    _ = Real.sin a^2 * (Real.sin phi^2 + Real.cos phi^2) + Real.cos a^2 := by ring
    _ = 1 := by rw [Real.sin_sq_add_cos_sq, mul_one, Real.sin_sq_add_cos_sq]

theorem chiral_horizon_window_exact :
    let phi_in : ℚ := -8824 / 100
    let phi_out : ℚ := 9176 / 100
    phi_out - phi_in = 180 ∧ (phi_in + phi_out)/2 = 176/100 := by decide

#print axioms r_fold_pos
#print axioms Gamma_zero_eq_S
#print axioms buoyB_height_eq_Hs
#print axioms Gamma_on_cone_mantle
#print axioms s_fold_in_interval
#print axioms Gamma_at_fold_section
#print axioms precession_axis_unit
#print axioms chiral_horizon_window_exact
end QCAL_Circuiris

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Kousoulidis and Fulvio Forni,
   "Polyhedral Estimation of L_1 and L_infty Incremental Gains of Nonlinear Systems",
   arXiv:2207.04334 (v1), https://arxiv.org/abs/2207.04334v1. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2207_04334.PolyhedralGainConditions

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Section 5 Examples: DC Motor and Compartmental System

Formalizes Section 5 (lines 1367–1731) of Kousoulidis and Forni (`arXiv:2207.04334v1`) inside
`Papers.arxiv_2207_04334`:
1. Nominal DC motor speed dynamics (`\eqref{eq:motor_speed}`), exact positive analytical impulse
   response, exact `ℒ_∞` gain `1 / 20.02 = 50 / 1001`, and a concrete 4-sided H-representation
   certificate witnessing `IsLinftyGainFeasible` and `linftyIncrGainRel`.
2. Uncertain DC motor speed dynamics (`\eqref{eq:motor_speed_params}`, `δ_s = 8`), 8-vertex
   interval-box differential polyhedral relaxation, and the worst-case vertex impulse response
   with analytical `ℒ_∞` gain `400 / 189 ≈ 2.12`.
3. DC motor position control
   (`\eqref{eq:motor_position}`–`\eqref{eq:motor_position_feedback_no_speed}`, `δ_p = 1.4`),
   8-vertex interval-box relaxation, and synthesized state/output feedback gains.
4. Five-compartment pipe system with integral action (`\eqref{eq:compartmental_main}`–
   `\eqref{eq:compartmental-observations}`), 2-vertex polyhedral relaxation for `σ ∈ [0.5, 1]`,
   Table 1 controllers, and the incremental small-gain robustness theorem for leak rates in
   `[0.6, 1.4]`.

## Main declarations

- `dcMotorJ0`, `dcMotorB0`, `dcMotorE0`, `dcMotorR0`, `dcMotorL0`, `dcMotorSpeedA`,
  `dcMotorSpeedB`, `dcMotorSpeedC`, `dcMotorNominalA`, `dcMotorLam1`, `dcMotorLam2`,
  `dcMotorNominalImpulse`, `dcMotorNominalStateImpulse`,
  `hasDerivAt_dcMotorNominalStateImpulse`, `isEntrywiseNonneg_dcMotorNominalImpulse`,
  `impulseLinftyFormula_dcMotorNominalImpulse`, `dcMotorNominalH`, `dcMotorNominalEtaW`,
  `dcMotorNominalEtaZ`, `dcMotorNominalM`, `dcMotorNominalP`,
  `isCSet_hRepSet_dcMotorNominalH`, `dcMotorNominal_isLinftyGainFeasible`,
  `dcMotorNominal_linftyIncrGainRel_le`.
- `InMotorSpeedParamBox`, `dcMotorSpeedUncertainVertices`,
  `dcMotorSpeedA_mem_convexHull_uncertainVertices`, `dcMotorSpeedWorstA`,
  `dcMotorWorstImpulse`, `isEntrywiseNonneg_dcMotorWorstImpulse`,
  `impulseLinftyFormula_dcMotorWorstImpulse`.
- `dcMotorPosA`, `dcMotorPosBu`, `dcMotorPosBw`, `dcMotorPosCz`, `dcMotorPosCyFull`,
  `dcMotorPosCyNoSpeed`, `InMotorPosParamBox`, `dcMotorPosUncertainVertices`,
  `dcMotorPosA_mem_convexHull_uncertainVertices`, `dcMotorPosKFull`, `dcMotorPosKNoSpeed`,
  `dcMotorPosClosedLoopFull`, `dcMotorPosClosedLoopNoSpeed`.
- `compartmentalA`, `compartmentalBw`, `compartmentalBu`, `compartmentalCz`, `compartmentalCy`,
  `compartmentalVertices`, `compartmentalA_mem_convexHull`, `compartmentalKLone`,
  `compartmentalKLinfty`, `compartmentalClosedLoopA`,
  `compartmentalClosedLoopA_mem_convexHull`, `incremental_lone_small_gain_stability`,
  `incremental_linfty_small_gain_stability`, `compartmental_leak_small_gain_stability`.

## Source correspondence

`paper.tex` (`arXiv:2207.04334v1`), Section 5, lines 1367–1731.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_04334

open Filter Matrix MeasureTheory Set
open scoped ENNReal Matrix NNReal Pointwise Topology

noncomputable section

/-! ### 1. General Trilinear Interval-Box Convex Hull Helper -/

section BoxHelpers

private def box3Equiv : Fin 2 × Fin 2 × Fin 2 ≃ Fin 8 :=
  (Equiv.prodCongr (Equiv.refl _) (finProdFinEquiv (m := 2) (n := 2))).trans
    (finProdFinEquiv (m := 2) (n := 4))

private def intervalWeights (lo hi x : ℝ) : Fin 2 → ℝ :=
  ![(hi - x) / (hi - lo), (x - lo) / (hi - lo)]

private lemma intervalWeights_nonneg {lo hi x : ℝ} (hlo : lo < hi) (hx : x ∈ Set.Icc lo hi)
    (i : Fin 2) : 0 ≤ intervalWeights lo hi x i := by
  have hden : 0 < hi - lo := sub_pos.mpr hlo
  fin_cases i
  · exact div_nonneg (sub_nonneg.mpr hx.2) hden.le
  · exact div_nonneg (sub_nonneg.mpr hx.1) hden.le

private lemma sum_intervalWeights {lo hi x : ℝ} (hlo : lo < hi) :
    ∑ i : Fin 2, intervalWeights lo hi x i = 1 := by
  have hne : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  simp only [Fin.sum_univ_two, intervalWeights, Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hne]; ring

private lemma sum_intervalWeights_mul {lo hi x : ℝ} (hlo : lo < hi) :
    ∑ i : Fin 2, intervalWeights lo hi x i * (if i = 0 then lo else hi) = x := by
  have hne : hi - lo ≠ 0 := (sub_pos.mpr hlo).ne'
  simp only [Fin.sum_univ_two, intervalWeights, Matrix.cons_val_zero, Matrix.cons_val_one,
    ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  field_simp [hne]; ring

private lemma mem_convexHull_box3 {n : Type*}
    (lo₀ hi₀ lo₁ hi₁ lo₂ hi₂ : ℝ) (h₀ : lo₀ < hi₀) (h₁ : lo₁ < hi₁) (h₂ : lo₂ < hi₂)
    (M : ℝ → ℝ → ℝ → Matrix n n ℝ)
    (hM_aff : ∀ a b c x y z : ℝ,
      a • M x b c + (1 - a) • M y b c = M (a * x + (1 - a) * y) b c ∧
      a • M z x c + (1 - a) • M z y c = M z (a * x + (1 - a) * y) c ∧
      a • M z c x + (1 - a) • M z c y = M z c (a * x + (1 - a) * y))
    (verts : Fin 8 → Matrix n n ℝ)
    (hverts : ∀ i j k : Fin 2,
      verts (box3Equiv (i, (j, k))) =
        M (if i = 0 then lo₀ else hi₀) (if j = 0 then lo₁ else hi₁)
          (if k = 0 then lo₂ else hi₂))
    {x₀ x₁ x₂ : ℝ} (hx₀ : x₀ ∈ Set.Icc lo₀ hi₀) (hx₁ : x₁ ∈ Set.Icc lo₁ hi₁)
    (hx₂ : x₂ ∈ Set.Icc lo₂ hi₂) :
    M x₀ x₁ x₂ ∈ convexHull ℝ (Set.range verts) := by
  let w₀ := intervalWeights lo₀ hi₀ x₀
  let w₁ := intervalWeights lo₁ hi₁ x₁
  let w₂ := intervalWeights lo₂ hi₂ x₂
  let w : Fin 8 → ℝ := fun idx ↦
    let p := box3Equiv.symm idx
    w₀ p.1 * w₁ p.2.1 * w₂ p.2.2
  have hs0 : w₀ 0 + w₀ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₀) h₀
  have hs1 : w₁ 0 + w₁ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₁) h₁
  have hs2 : w₂ 0 + w₂ 1 = 1 := by
    simpa [Fin.sum_univ_two] using sum_intervalWeights (x := x₂) h₂
  have h1 : ∑ idx : Fin 8, w idx = 1 := by
    rw [← Equiv.sum_comp box3Equiv]
    simp only [w, Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      ← Finset.mul_sum, ← Finset.sum_mul]
    rw [hs0, hs1, hs2]; ring
  rw [convexHull_range_eq_exists_affineCombination]
  refine ⟨Finset.univ, w, fun idx _ ↦ ?_, h1, ?_⟩
  · dsimp only [w]
    exact mul_nonneg (mul_nonneg (intervalWeights_nonneg h₀ hx₀ _)
      (intervalWeights_nonneg h₁ hx₁ _)) (intervalWeights_nonneg h₂ hx₂ _)
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ h1,
      ← Equiv.sum_comp box3Equiv]
    simp only [w, Equiv.symm_apply_apply, hverts, Fintype.sum_prod_type, Fin.sum_univ_two,
      ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hw₀ : w₀ 1 = 1 - w₀ 0 := eq_sub_of_add_eq' hs0
    have hw₁ : w₁ 1 = 1 - w₁ 0 := eq_sub_of_add_eq' hs1
    have hw₂ : w₂ 1 = 1 - w₂ 0 := eq_sub_of_add_eq' hs2
    have hx₀_eq : w₀ 0 * lo₀ + (1 - w₀ 0) * hi₀ = x₀ := by
      rw [← hw₀]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₀) h₀
    have hx₁_eq : w₁ 0 * lo₁ + (1 - w₁ 0) * hi₁ = x₁ := by
      rw [← hw₁]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₁) h₁
    have hx₂_eq : w₂ 0 * lo₂ + (1 - w₂ 0) * hi₂ = x₂ := by
      rw [← hw₂]; simpa [Fin.sum_univ_two] using sum_intervalWeights_mul (x := x₂) h₂
    have h00 : w₂ 0 • M lo₀ lo₁ lo₂ + (1 - w₂ 0) • M lo₀ lo₁ hi₂ = M lo₀ lo₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 lo₁ lo₂ hi₂ lo₀).2.2, hx₂_eq]
    have h01 : w₂ 0 • M lo₀ hi₁ lo₂ + (1 - w₂ 0) • M lo₀ hi₁ hi₂ = M lo₀ hi₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 hi₁ lo₂ hi₂ lo₀).2.2, hx₂_eq]
    have h10 : w₂ 0 • M hi₀ lo₁ lo₂ + (1 - w₂ 0) • M hi₀ lo₁ hi₂ = M hi₀ lo₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 lo₁ lo₂ hi₂ hi₀).2.2, hx₂_eq]
    have h11 : w₂ 0 • M hi₀ hi₁ lo₂ + (1 - w₂ 0) • M hi₀ hi₁ hi₂ = M hi₀ hi₁ x₂ := by
      rw [(hM_aff (w₂ 0) 0 hi₁ lo₂ hi₂ hi₀).2.2, hx₂_eq]
    have h0_mid : w₁ 0 • M lo₀ lo₁ x₂ + (1 - w₁ 0) • M lo₀ hi₁ x₂ = M lo₀ x₁ x₂ := by
      rw [(hM_aff (w₁ 0) 0 x₂ lo₁ hi₁ lo₀).2.1, hx₁_eq]
    have h1_mid : w₁ 0 • M hi₀ lo₁ x₂ + (1 - w₁ 0) • M hi₀ hi₁ x₂ = M hi₀ x₁ x₂ := by
      rw [(hM_aff (w₁ 0) 0 x₂ lo₁ hi₁ hi₀).2.1, hx₁_eq]
    simp only [hw₀, hw₁, hw₂, mul_smul, ← smul_add]
    rw [h00, h01, h10, h11, h0_mid, h1_mid, (hM_aff (w₀ 0) x₁ x₂ lo₀ hi₀ 0).1, hx₀_eq]

end BoxHelpers

/-! ### 2. Improper Exponential Integral Helpers -/

section ExpIntegrals

private lemma integrableOn_exp_mul_Ici {a : ℝ} (ha : a < 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (a * t)) (Set.Ici 0) :=
  (integrableOn_exp_mul_Ioi ha 0).congr_set_ae Ioi_ae_eq_Ici.symm

private lemma integral_exp_mul_Ici_zero {a : ℝ} (ha : a < 0) :
    (∫ t in Set.Ici (0 : ℝ), Real.exp (a * t)) = -(1 / a) := by
  rw [MeasureTheory.integral_Ici_eq_integral_Ioi, integral_exp_mul_Ioi ha 0]
  simp [neg_div]

private lemma integrableOn_exp_diff_Ici {c a₁ a₂ : ℝ} (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    IntegrableOn (fun t : ℝ ↦ c * (Real.exp (a₁ * t) - Real.exp (a₂ * t))) (Set.Ici 0) :=
  ((integrableOn_exp_mul_Ici ha₁).sub (integrableOn_exp_mul_Ici ha₂)).const_mul c

private lemma integral_exp_diff_Ici_zero {c a₁ a₂ : ℝ} (ha₁ : a₁ < 0) (ha₂ : a₂ < 0) :
    (∫ t in Set.Ici (0 : ℝ), c * (Real.exp (a₁ * t) - Real.exp (a₂ * t))) =
      c * (a₁ - a₂) / (a₁ * a₂) := by
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub (integrableOn_exp_mul_Ici ha₁) (integrableOn_exp_mul_Ici ha₂),
    integral_exp_mul_Ici_zero ha₁, integral_exp_mul_Ici_zero ha₂]
  have ha₁_ne : a₁ ≠ 0 := ha₁.ne
  have ha₂_ne : a₂ ≠ 0 := ha₂.ne
  field_simp [ha₁_ne, ha₂_ne]; ring

end ExpIntegrals

/-! ### 3. Section 5.1: DC Motor Speed Analysis -/

section DCMotorSpeed

/-- Nominal DC motor inertia `J₀ = 0.01`. -/
def dcMotorJ0 : ℝ := 1 / 100
/-- Nominal DC motor viscous friction constant `b₀ = 0.1`. -/
def dcMotorB0 : ℝ := 1 / 10
/-- Nominal DC motor electromagnetic field constant `E₀ = 0.01`. -/
def dcMotorE0 : ℝ := 1 / 100
/-- Nominal DC motor resistance `R₀ = 1`. -/
def dcMotorR0 : ℝ := 1
/-- Nominal DC motor inductance `L₀ = 0.5`. -/
def dcMotorL0 : ℝ := 1 / 2

/-- State matrix of the DC motor speed dynamics `\eqref{eq:motor_speed}`. -/
def dcMotorSpeedA (J b E R L : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-b / J, E / J; -E / L, -R / L]

/-- Disturbance input matrix of the DC motor speed dynamics `\eqref{eq:motor_speed}`. -/
def dcMotorSpeedB : Matrix (Fin 2) (Fin 1) ℝ := !![0; 1]

/-- Regulated output matrix of the DC motor speed dynamics `\eqref{eq:motor_speed}`. -/
def dcMotorSpeedC : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

/-- Nominal DC motor speed state matrix `!![-10, 1; -1/50, -2]`. -/
def dcMotorNominalA : Matrix (Fin 2) (Fin 2) ℝ :=
  dcMotorSpeedA dcMotorJ0 dcMotorB0 dcMotorE0 dcMotorR0 dcMotorL0

theorem dcMotorNominalA_eq : dcMotorNominalA = !![-10, 1; -(1 / 50), -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dcMotorNominalA, dcMotorSpeedA, dcMotorJ0, dcMotorB0, dcMotorE0, dcMotorR0,
      dcMotorL0] <;> norm_num

/-- Dominant eigenvalue `λ₁ = -6 + √(799 / 50)` of `dcMotorNominalA`. -/
def dcMotorLam1 : ℝ := -6 + Real.sqrt (799 / 50)

/-- Second eigenvalue `λ₂ = -6 - √(799 / 50)` of `dcMotorNominalA`. -/
def dcMotorLam2 : ℝ := -6 - Real.sqrt (799 / 50)

private lemma sqrt_799_50_pos : 0 < Real.sqrt (799 / 50) :=
  Real.sqrt_pos.mpr (by norm_num)

private lemma sq_sqrt_799_50 : (Real.sqrt (799 / 50)) ^ 2 = 799 / 50 :=
  Real.sq_sqrt (by norm_num)

private lemma dcMotorLam1_sub_lam2 : dcMotorLam1 - dcMotorLam2 = 2 * Real.sqrt (799 / 50) := by
  simp only [dcMotorLam1, dcMotorLam2]; ring

private lemma dcMotorLam1_sub_lam2_pos : 0 < dcMotorLam1 - dcMotorLam2 := by
  rw [dcMotorLam1_sub_lam2]; exact mul_pos two_pos sqrt_799_50_pos

private lemma dcMotorLam1_mul_lam2 : dcMotorLam1 * dcMotorLam2 = 1001 / 50 := by
  have hsq := sq_sqrt_799_50
  calc dcMotorLam1 * dcMotorLam2
      = (-6) ^ 2 - (Real.sqrt (799 / 50)) ^ 2 := by simp only [dcMotorLam1, dcMotorLam2]; ring
    _ = 1001 / 50 := by linarith

private lemma dcMotorLam1_neg : dcMotorLam1 < 0 := by
  have hlt : Real.sqrt (799 / 50) < 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 6)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  simp only [dcMotorLam1]; linarith

private lemma dcMotorLam2_neg : dcMotorLam2 < 0 := by
  have hpos := sqrt_799_50_pos
  simp only [dcMotorLam2]; linarith

private lemma dcMotorLam1_quad : -(1 / 50) - 2 * (dcMotorLam1 + 10) =
    dcMotorLam1 * (dcMotorLam1 + 10) := by
  have hsq := sq_sqrt_799_50
  have h1 : dcMotorLam1 ^ 2 + 12 * dcMotorLam1 + 1001 / 50 = 0 := by
    calc dcMotorLam1 ^ 2 + 12 * dcMotorLam1 + 1001 / 50
        = (Real.sqrt (799 / 50)) ^ 2 - 799 / 50 := by simp only [dcMotorLam1]; ring
      _ = 0 := sub_eq_zero.mpr hsq
  linarith

private lemma dcMotorLam2_quad : -(1 / 50) - 2 * (dcMotorLam2 + 10) =
    dcMotorLam2 * (dcMotorLam2 + 10) := by
  have hsq := sq_sqrt_799_50
  have h2 : dcMotorLam2 ^ 2 + 12 * dcMotorLam2 + 1001 / 50 = 0 := by
    calc dcMotorLam2 ^ 2 + 12 * dcMotorLam2 + 1001 / 50
        = (Real.sqrt (799 / 50)) ^ 2 - 799 / 50 := by simp only [dcMotorLam2]; ring
      _ = 0 := sub_eq_zero.mpr hsq
  linarith

/-- Analytical impulse response of the nominal DC motor speed system `\eqref{eq:motor_speed}`. -/
def dcMotorNominalImpulse (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)]

/-- Two-state impulse response trajectory of the nominal DC motor speed system. -/
def dcMotorNominalStateImpulse (t : ℝ) : Fin 2 → ℝ :=
  ![(Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2),
    ((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
      (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)]

/-- Initial condition `x(0) = [0, 1]ᵀ = B` for `dcMotorNominalStateImpulse`. -/
theorem dcMotorNominalStateImpulse_zero : dcMotorNominalStateImpulse 0 = ![0, 1] := by
  have hne : dcMotorLam1 - dcMotorLam2 ≠ 0 := dcMotorLam1_sub_lam2_pos.ne'
  ext i; fin_cases i <;> simp [dcMotorNominalStateImpulse, hne]

/-- Output identity `C x(t) = h(t)` for `dcMotorNominalStateImpulse`. -/
theorem dcMotorSpeedC_mulVec_stateImpulse (t : ℝ) :
    dcMotorSpeedC *ᵥ dcMotorNominalStateImpulse t = fun _ ↦ dcMotorNominalImpulse t 0 0 := by
  ext i; fin_cases i
  simp [dcMotorSpeedC, dcMotorNominalStateImpulse, dcMotorNominalImpulse, Matrix.mulVec,
    dotProduct]

/-- Exact linear ODE `x'(t) = A₀ x(t)` satisfied by `dcMotorNominalStateImpulse`. -/
theorem hasDerivAt_dcMotorNominalStateImpulse (t : ℝ) :
    HasDerivAt dcMotorNominalStateImpulse
      (dcMotorNominalA *ᵥ dcMotorNominalStateImpulse t) t := by
  have hd1 : HasDerivAt (fun s : ℝ ↦ Real.exp (dcMotorLam1 * s))
      (dcMotorLam1 * Real.exp (dcMotorLam1 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul dcMotorLam1).exp
  have hd2 : HasDerivAt (fun s : ℝ ↦ Real.exp (dcMotorLam2 * s))
      (dcMotorLam2 * Real.exp (dcMotorLam2 * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id t).const_mul dcMotorLam2).exp
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_pi_nhds]; intro i
  simp only [Pi.smul_apply, Pi.sub_apply]
  refine (hasDerivAt_iff_tendsto_slope_zero (f := fun s ↦ dcMotorNominalStateImpulse s i)).mp ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one]
  · have hcoord : (fun s ↦ dcMotorNominalStateImpulse s 0) =
        fun s ↦ (Real.exp (dcMotorLam1 * s) - Real.exp (dcMotorLam2 * s)) /
          (dcMotorLam1 - dcMotorLam2) := rfl
    rw [hcoord]
    refine ((hd1.sub hd2).div_const (dcMotorLam1 - dcMotorLam2)).congr_deriv ?_
    simp only [dcMotorNominalA_eq, dcMotorNominalStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · have hcoord : (fun s ↦ dcMotorNominalStateImpulse s 1) =
        fun s ↦ ((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * s) -
          (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * s)) / (dcMotorLam1 - dcMotorLam2) := rfl
    rw [hcoord]
    refine (((hd1.const_mul (dcMotorLam1 + 10)).sub
      (hd2.const_mul (dcMotorLam2 + 10))).div_const (dcMotorLam1 - dcMotorLam2)).congr_deriv ?_
    simp only [dcMotorNominalA_eq, dcMotorNominalStateImpulse, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hq1 := dcMotorLam1_quad
    have hq2 := dcMotorLam2_quad
    calc ((dcMotorLam1 + 10) * (dcMotorLam1 * Real.exp (dcMotorLam1 * t)) -
            (dcMotorLam2 + 10) * (dcMotorLam2 * Real.exp (dcMotorLam2 * t))) /
            (dcMotorLam1 - dcMotorLam2)
        = (dcMotorLam1 * (dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
            dcMotorLam2 * (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2) := by ring
      _ = ((-(1 / 50) - 2 * (dcMotorLam1 + 10)) * Real.exp (dcMotorLam1 * t) -
            (-(1 / 50) - 2 * (dcMotorLam2 + 10)) * Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2) := by rw [← hq1, ← hq2]
      _ = -(1 / 50) * ((Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) /
            (dcMotorLam1 - dcMotorLam2)) +
          -2 * (((dcMotorLam1 + 10) * Real.exp (dcMotorLam1 * t) -
            (dcMotorLam2 + 10) * Real.exp (dcMotorLam2 * t)) / (dcMotorLam1 - dcMotorLam2)) := by
            ring

/-- Positivity of the nominal DC motor impulse response for all `t ≥ 0` (Remark 1). -/
theorem isEntrywiseNonneg_dcMotorNominalImpulse {t : ℝ} (ht : 0 ≤ t) :
    IsEntrywiseNonneg (dcMotorNominalImpulse t) := by
  intro i j; fin_cases i; fin_cases j
  simp only [dcMotorNominalImpulse]
  refine div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr ?_)) dcMotorLam1_sub_lam2_pos.le
  exact mul_le_mul_of_nonneg_right (by linarith [dcMotorLam1_sub_lam2_pos]) ht

/-- Exact analytical `ℒ_∞` gain `1 / 20.02 = 50 / 1001` of the nominal DC motor (lines 1421–1422).
-/
theorem impulseLinftyFormula_dcMotorNominalImpulse :
    impulseLinftyFormula dcMotorNominalImpulse = ENNReal.ofReal (50 / 1001) := by
  have hint : ∀ i j, IntegrableOn (fun t ↦ dcMotorNominalImpulse t i j) (Set.Ici 0) := by
    intro i j; fin_cases i; fin_cases j
    simpa [dcMotorNominalImpulse, div_eq_inv_mul] using
      integrableOn_exp_diff_Ici (c := (dcMotorLam1 - dcMotorLam2)⁻¹)
        dcMotorLam1_neg dcMotorLam2_neg
  rw [impulseLinftyFormula_eq_ofReal_sup' hint]
  congr 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton,
    Finset.sum_singleton, integral_abs_eq_integral_of_nonneg
      (fun _ ht ↦ isEntrywiseNonneg_dcMotorNominalImpulse ht)]
  have heq : (fun t ↦ dcMotorNominalImpulse t 0 0) =
      fun t ↦ (dcMotorLam1 - dcMotorLam2)⁻¹ *
        (Real.exp (dcMotorLam1 * t) - Real.exp (dcMotorLam2 * t)) := by
    ext t; simp [dcMotorNominalImpulse, div_eq_inv_mul]
  rw [heq, integral_exp_diff_Ici_zero dcMotorLam1_neg dcMotorLam2_neg]
  have hne : dcMotorLam1 - dcMotorLam2 ≠ 0 := dcMotorLam1_sub_lam2_pos.ne'
  rw [inv_mul_eq_div, div_div, mul_comm (dcMotorLam1 - dcMotorLam2),
    div_mul_cancel_right₀ hne, dcMotorLam1_mul_lam2]
  norm_num

/-- Explicit 4-sided symmetric H-representation matrix for the nominal DC motor speed system. -/
def dcMotorNominalH : Matrix (Fin 4) (Fin 2) ℝ :=
  !![1, 1; -1, -1; 0, 275 / 251; 0, -(275 / 251)]

/-- Disturbance-scaling parameter `η_w > 0` for `dcMotorNominalH`. -/
def dcMotorNominalEtaW : ℝ := 12287 / 6875

/-- Output-scaling parameter `η_z > 0` for `dcMotorNominalH`. -/
def dcMotorNominalEtaZ : ℝ := 526 / 275

/-- Metzler transition matrix `M` witnessing H-rep forward invariance for `dcMotorNominalH`. -/
def dcMotorNominalM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(501 / 50), 0, 113201 / 13750, 0;
     0, -(501 / 50), 0, 113201 / 13750;
     0, 11 / 502, -(99 / 50), 0;
     11 / 502, 0, 0, -(99 / 50)]

/-- Nonnegative multiplier matrix `P` witnessing output containment for `dcMotorNominalH`. -/
def dcMotorNominalP : Matrix (Fin 1 ⊕ Fin 1) (Fin 4) ℝ :=
  Matrix.of fun r j ↦
    Sum.elim (fun _ ↦ ![1, 0, 0, 251 / 275] j) (fun _ ↦ ![0, 1, 251 / 275, 0] j) r

/-- The 4-sided H-representation polyhedron `hRepSet dcMotorNominalH` is a C-set. -/
theorem isCSet_hRepSet_dcMotorNominalH : IsCSet (hRepSet dcMotorNominalH) := by
  refine ⟨Metric.isCompact_iff_isClosed_bounded.mpr ⟨isClosed_hRepSet dcMotorNominalH,
    isBounded_iff_forall_norm_le.mpr ⟨2, fun x hx ↦ ?_⟩⟩,
    convex_hRepSet dcMotorNominalH, zero_mem_interior_hRepSet dcMotorNominalH⟩
  have h0 := hx 0; have h1 := hx 1; have h2 := hx 2; have h3 := hx 3
  simp only [dcMotorNominalH, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.one_apply]
    at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  refine (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ ?_
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Real.norm_eq_abs, abs_le] <;>
    constructor <;> linarith

/-- Explicit Theorem 2 (`IsLinftyGainFeasible`) certificate on the nominal DC motor speed system.
-/
theorem dcMotorNominal_isLinftyGainFeasible :
    IsLinftyGainFeasible (fun _ : Unit ↦ dcMotorNominalA) dcMotorSpeedB dcMotorSpeedC
      dcMotorNominalH dcMotorNominalEtaZ dcMotorNominalEtaW dcMotorNominalP
      (fun _ : Unit ↦ dcMotorNominalM) := by
  refine ⟨⟨by norm_num [dcMotorNominalEtaW], fun _ ↦ ⟨fun i j hij ↦ ?_, ?_, ?_⟩⟩,
    ⟨fun r j ↦ ?_, ?_, ?_⟩⟩
  · fin_cases i <;> fin_cases j <;> simp at hij <;> norm_num [dcMotorNominalM]
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorNominalH, dcMotorNominalA_eq, dcMotorNominalM, Matrix.mul_apply,
        Fin.sum_univ_two, Fin.sum_univ_four] <;> norm_num
  · ext i; fin_cases i <;>
      simp [dcMotorNominalEtaW, linftyInputFacetNorms_apply, dcMotorSpeedB, dcMotorNominalH,
        dcMotorNominalM, vecL1Norm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Fin.sum_univ_four] <;> norm_num
  · cases r with
    | inl r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominalP]; norm_num
    | inr r =>
        fin_cases r; fin_cases j <;> simp [dcMotorNominalP]; norm_num
  · ext r j
    cases r with
    | inl r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inl, dcMotorSpeedC, dcMotorNominalP, dcMotorNominalH,
            Matrix.mul_apply, Fin.sum_univ_four]
    | inr r =>
        fin_cases r; fin_cases j <;>
          simp [vStack_apply_inr, dcMotorSpeedC, dcMotorNominalP, dcMotorNominalH,
            Matrix.mul_apply, Fin.sum_univ_four]
  · ext r
    cases r with
    | inl r =>
        fin_cases r
        simp [dcMotorNominalEtaZ, dcMotorNominalP, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
        norm_num
    | inr r =>
        fin_cases r
        simp [dcMotorNominalEtaZ, dcMotorNominalP, Matrix.mulVec, dotProduct,
          Fin.sum_univ_four]
        norm_num

/-- Certified `ℒ_∞` incremental gain upper bound on the nominal DC motor from Theorem 2. -/
theorem dcMotorNominal_linftyIncrGainRel_le :
    linftyIncrGainRel (openStateSpaceRel (fun x ↦ dcMotorNominalA *ᵥ x)
      dcMotorSpeedB dcMotorSpeedC) ≤
      ENNReal.ofReal (dcMotorNominalEtaZ / dcMotorNominalEtaW) :=
  linftyIncrGainRel_le_of_isLinftyGainFeasible
    (hasDiffPolyhedralRelaxation_mulVec dcMotorNominalA) dcMotorNominal_isLinftyGainFeasible

/-- Parameter uncertainty box `\eqref{eq:motor_speed_params}` for DC motor speed (`δ_s = 8`). -/
def InMotorSpeedParamBox (J b E : ℝ) : Prop :=
  J ∈ Set.Icc (dcMotorJ0 / 8) (8 * dcMotorJ0) ∧
    b ∈ Set.Icc (dcMotorB0 / 8) (8 * dcMotorB0) ∧
    E ∈ Set.Icc (dcMotorE0 / 8) (8 * dcMotorE0)

private def speedBoxMatrix (x y z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![x, y; z, -2]

/-- The 8 interval-box vertex matrices for `\eqref{eq:motor_speed}`–`\eqref{eq:motor_speed_params}`.
-/
def dcMotorSpeedUncertainVertices (idx : Fin 8) : Matrix (Fin 2) (Fin 2) ℝ :=
  let p := box3Equiv.symm idx
  speedBoxMatrix
    (if p.1 = 0 then -640 else -(5 / 32))
    (if p.2.1 = 0 then 1 / 64 else 64)
    (if p.2.2 = 0 then -(4 / 25) else -(1 / 400))

/-- Every parameter triple in `InMotorSpeedParamBox` lies in the convex hull of the 8 vertices. -/
theorem dcMotorSpeedA_mem_convexHull_uncertainVertices {J b E : ℝ}
    (hJBE : InMotorSpeedParamBox J b E) :
    dcMotorSpeedA J b E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range dcMotorSpeedUncertainVertices) := by
  obtain ⟨⟨hJ_lo, hJ_hi⟩, ⟨hb_lo, hb_hi⟩, ⟨hE_lo, hE_hi⟩⟩ := hJBE
  have hJ0_pos : (0 : ℝ) < dcMotorJ0 := by norm_num [dcMotorJ0]
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_lo
  have hA_eq : dcMotorSpeedA J b E dcMotorR0 dcMotorL0 =
      speedBoxMatrix (-b / J) (E / J) (-E / dcMotorL0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorSpeedA, speedBoxMatrix, dcMotorR0, dcMotorL0]
  rw [hA_eq]
  refine mem_convexHull_box3 (-640) (-(5 / 32)) (1 / 64) 64 (-(4 / 25)) (-(1 / 400))
    (by norm_num) (by norm_num) (by norm_num) speedBoxMatrix (fun a b c x y z ↦ ?_)
    dcMotorSpeedUncertainVertices
    (fun i j k ↦ by simp [dcMotorSpeedUncertainVertices]) ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [speedBoxMatrix] <;> ring
  · refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hJ_pos]
      linarith [show (1 / 800 : ℝ) ≤ J by norm_num [dcMotorJ0] at hJ_lo; linarith,
        show b ≤ 8 / 10 by norm_num [dcMotorB0] at hb_hi; linarith]
    · rw [div_le_iff₀ hJ_pos]
      linarith [show J ≤ 8 / 100 by norm_num [dcMotorJ0] at hJ_hi; linarith,
        show (1 / 80 : ℝ) ≤ b by norm_num [dcMotorB0] at hb_lo; linarith]
  · refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hJ_pos]
      linarith [show J ≤ 8 / 100 by norm_num [dcMotorJ0] at hJ_hi; linarith,
        show (1 / 800 : ℝ) ≤ E by norm_num [dcMotorE0] at hE_lo; linarith]
    · rw [div_le_iff₀ hJ_pos]
      linarith [show (1 / 800 : ℝ) ≤ J by norm_num [dcMotorJ0] at hJ_lo; linarith,
        show E ≤ 8 / 100 by norm_num [dcMotorE0] at hE_hi; linarith]
  · norm_num [dcMotorE0, dcMotorL0] at hE_lo hE_hi ⊢; constructor <;> linarith

/-- Worst-case vertex matrix `(J₀ / 8, b₀ / 8, 8 * E₀)` of the uncertain speed box (line 1458). -/
def dcMotorSpeedWorstA : Matrix (Fin 2) (Fin 2) ℝ :=
  dcMotorSpeedA (dcMotorJ0 / 8) (dcMotorB0 / 8) (8 * dcMotorE0) dcMotorR0 dcMotorL0

theorem dcMotorSpeedWorstA_eq : dcMotorSpeedWorstA = !![-10, 64; -(4 / 25), -2] := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [dcMotorSpeedWorstA, dcMotorSpeedA, dcMotorJ0, dcMotorB0, dcMotorE0, dcMotorR0,
      dcMotorL0] <;> norm_num

/-- Exact analytical impulse response at the worst-case vertex `(J₀ / 8, b₀ / 8, 8 * E₀)`. -/
def dcMotorWorstImpulse (t : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![(40 / 3) * (Real.exp (-(18 / 5) * t) - Real.exp (-(42 / 5) * t))]

/-- Positivity of `dcMotorWorstImpulse t` for all `t ≥ 0`. -/
theorem isEntrywiseNonneg_dcMotorWorstImpulse {t : ℝ} (ht : 0 ≤ t) :
    IsEntrywiseNonneg (dcMotorWorstImpulse t) := by
  intro i j; fin_cases i; fin_cases j
  simp only [dcMotorWorstImpulse]
  exact mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))

/-- Exact analytical `ℒ_∞` gain `400 / 189 ≈ 2.12` at the worst-case vertex (line 1459). -/
theorem impulseLinftyFormula_dcMotorWorstImpulse :
    impulseLinftyFormula dcMotorWorstImpulse = ENNReal.ofReal (400 / 189) := by
  have hint : ∀ i j, IntegrableOn (fun t ↦ dcMotorWorstImpulse t i j) (Set.Ici 0) := by
    intro i j; fin_cases i; fin_cases j
    simpa [dcMotorWorstImpulse] using
      integrableOn_exp_diff_Ici (c := (40 / 3 : ℝ)) (a₁ := -(18 / 5 : ℝ)) (a₂ := -(42 / 5 : ℝ))
        (ha₁ := by norm_num) (ha₂ := by norm_num)
  rw [impulseLinftyFormula_eq_ofReal_sup' hint]
  congr 1
  simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sup'_singleton,
    Finset.sum_singleton, integral_abs_eq_integral_of_nonneg
      (fun _ ht ↦ isEntrywiseNonneg_dcMotorWorstImpulse ht)]
  rw [show (fun t ↦ dcMotorWorstImpulse t 0 0) =
      fun t ↦ (40 / 3 : ℝ) * (Real.exp (-(18 / 5) * t) - Real.exp (-(42 / 5) * t)) from rfl,
    integral_exp_diff_Ici_zero (c := (40 / 3 : ℝ)) (a₁ := -(18 / 5 : ℝ)) (a₂ := -(42 / 5 : ℝ))
      (by norm_num) (by norm_num)]
  norm_num

end DCMotorSpeed

/-! ### 4. Section 5.1: DC Motor Position Control Synthesis -/

section DCMotorPosition

/-- Open-loop state matrix of the DC motor position dynamics `\eqref{eq:motor_position}`. -/
def dcMotorPosA (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, -b / J, E / J; 0, -E / L, -R / L]

/-- Control input matrix of the DC motor position dynamics `\eqref{eq:motor_position}`. -/
def dcMotorPosBu (L : ℝ) : Matrix (Fin 3) (Fin 1) ℝ := !![0; 0; 1 / L]

/-- Disturbance input matrix of the DC motor position dynamics `\eqref{eq:motor_position}`. -/
def dcMotorPosBw : Matrix (Fin 3) (Fin 1) ℝ := !![0; 1; 0]

/-- Regulated position output matrix `\eqref{eq:motor_position_output}`. -/
def dcMotorPosCz : Matrix (Fin 1) (Fin 3) ℝ := !![1, 0, 0]

/-- Full-state measurement matrix `y_s = -I x` (`\eqref{eq:motor_position_full}`). -/
def dcMotorPosCyFull : Matrix (Fin 3) (Fin 3) ℝ := -1

/-- Position-and-current measurement matrix `\eqref{eq:motor_position_no_speed}`. -/
def dcMotorPosCyNoSpeed : Matrix (Fin 2) (Fin 3) ℝ := !![-1, 0, 0; 0, 0, -1]

/-- Parametric uncertainty box `\eqref{eq:motor_position_params}` (`δ_p = 1.4 = 7 / 5`). -/
def InMotorPosParamBox (J E : ℝ) : Prop :=
  J ∈ Set.Icc (dcMotorJ0 / (7 / 5)) ((7 / 5) * dcMotorJ0) ∧
    E ∈ Set.Icc (dcMotorE0 / (7 / 5)) ((7 / 5) * dcMotorE0)

private def posBoxMatrix (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, 1, 0; 0, x, y; 0, z, -2]

/-- The 8 interval-box vertex matrices for
`\eqref{eq:motor_position}`–`\eqref{eq:motor_position_params}`. -/
def dcMotorPosUncertainVertices (idx : Fin 8) : Matrix (Fin 3) (Fin 3) ℝ :=
  let p := box3Equiv.symm idx
  posBoxMatrix
    (if p.1 = 0 then -14 else -(50 / 7))
    (if p.2.1 = 0 then 25 / 49 else 49 / 25)
    (if p.2.2 = 0 then -(7 / 250) else -(1 / 70))

/-- Every parameter pair in `InMotorPosParamBox` lies in the convex hull of the 8 vertices. -/
theorem dcMotorPosA_mem_convexHull_uncertainVertices {J E : ℝ} (hJE : InMotorPosParamBox J E) :
    dcMotorPosA J dcMotorB0 E dcMotorR0 dcMotorL0 ∈
      convexHull ℝ (Set.range dcMotorPosUncertainVertices) := by
  obtain ⟨⟨hJ_lo, hJ_hi⟩, ⟨hE_lo, hE_hi⟩⟩ := hJE
  have hJ0_pos : (0 : ℝ) < dcMotorJ0 := by norm_num [dcMotorJ0]
  have hJ_pos : 0 < J := lt_of_lt_of_le (by positivity) hJ_lo
  have hA_eq : dcMotorPosA J dcMotorB0 E dcMotorR0 dcMotorL0 =
      posBoxMatrix (-dcMotorB0 / J) (E / J) (-E / dcMotorL0) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [dcMotorPosA, posBoxMatrix, dcMotorR0, dcMotorL0]
  rw [hA_eq]
  refine mem_convexHull_box3 (-14) (-(50 / 7)) (25 / 49) (49 / 25) (-(7 / 250)) (-(1 / 70))
    (by norm_num) (by norm_num) (by norm_num) posBoxMatrix (fun a b c x y z ↦ ?_)
    dcMotorPosUncertainVertices
    (fun i j k ↦ by simp [dcMotorPosUncertainVertices]) ?_ ?_ ?_
  · refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [posBoxMatrix] <;> ring
  · norm_num [dcMotorJ0, dcMotorB0] at hJ_lo hJ_hi ⊢
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hJ_pos]; linarith
    · rw [div_le_iff₀ hJ_pos]; linarith
  · norm_num [dcMotorJ0, dcMotorE0] at hJ_lo hJ_hi hE_lo hE_hi ⊢
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ hJ_pos]; linarith
    · rw [div_le_iff₀ hJ_pos]; linarith
  · norm_num [dcMotorE0, dcMotorL0] at hE_lo hE_hi ⊢; constructor <;> linarith

/-- Synthesized state-feedback gain `K_s = [27.5, 3.04, 1.41]`
(`\eqref{eq:motor_position_feedback_full}`). -/
def dcMotorPosKFull : Matrix (Fin 1) (Fin 3) ℝ := !![275 / 10, 304 / 100, 141 / 100]

/-- Synthesized output-feedback gain `K_o = [21.8, 1.74]`
(`\eqref{eq:motor_position_feedback_no_speed}`). -/
def dcMotorPosKNoSpeed : Matrix (Fin 1) (Fin 2) ℝ := !![218 / 10, 174 / 100]

/-- Closed-loop state matrix under full-state feedback `u = K_s y_s`. -/
def dcMotorPosClosedLoopFull (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosA J b E R L + dcMotorPosBu L * dcMotorPosKFull * dcMotorPosCyFull

/-- Closed-loop state matrix under position-and-current output feedback `u = K_o y_o`. -/
def dcMotorPosClosedLoopNoSpeed (J b E R L : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  dcMotorPosA J b E R L + dcMotorPosBu L * dcMotorPosKNoSpeed * dcMotorPosCyNoSpeed

end DCMotorPosition

/-! ### 5. Section 5.2: Compartmental System and Small-Gain Robustness -/

section CompartmentalSystem

/-- Open-loop 6-state matrix of the 5-compartment pipe with integral action
(`\eqref{eq:compartmental_main}`). -/
def compartmentalA (σ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  !![-σ,  1,  0,  0,  0, 0;
      σ, -2,  1,  0,  0, 0;
      0,  1, -2,  1,  0, 0;
      0,  0,  1, -2,  1, 0;
      0,  0,  0,  1, -2, 0;
      0,  0,  0,  0, -1, 0]

/-- Disturbance input matrix of the 5-compartment pipe `\eqref{eq:compartmental_main}`. -/
def compartmentalBw : Matrix (Fin 6) (Fin 5) ℝ :=
  !![1, 0, 0, 0, 0;
     0, 1, 0, 0, 0;
     0, 0, 1, 0, 0;
     0, 0, 0, 1, 0;
     0, 0, 0, 0, 1;
     0, 0, 0, 0, 0]

/-- Control input matrix of the 5-compartment pipe `\eqref{eq:compartmental_main}`. -/
def compartmentalBu : Matrix (Fin 6) (Fin 1) ℝ := !![1; 0; 0; 0; 0; 0]

/-- Performance output matrix `\delta z = \delta x_5` of `\eqref{eq:compartmental_main}`. -/
def compartmentalCz : Matrix (Fin 1) (Fin 6) ℝ := !![0, 0, 0, 0, 1, 0]

/-- Measured PI output matrix `\delta y = [-\delta x_1, -\delta x_5, \delta q]^T`
(`\eqref{eq:compartmental-observations}`). -/
def compartmentalCy : Matrix (Fin 3) (Fin 6) ℝ :=
  !![-1, 0, 0, 0,  0, 0;
      0, 0, 0, 0, -1, 0;
      0, 0, 0, 0,  0, 1]

/-- Exact 2-vertex polyhedral relaxation for `\sigma \in [0.5, 1]` (line 1671). -/
def compartmentalVertices : Fin 2 → Matrix (Fin 6) (Fin 6) ℝ :=
  ![compartmentalA (1 / 2), compartmentalA 1]

/-- Every `compartmentalA σ` with `σ ∈ [0.5, 1]` lies in the convex hull of `compartmentalVertices`.
-/
theorem compartmentalA_mem_convexHull {σ : ℝ} (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    compartmentalA σ ∈ convexHull ℝ (Set.range compartmentalVertices) := by
  rw [convexHull_range_eq_exists_affineCombination]
  let w : Fin 2 → ℝ := ![2 * (1 - σ), 2 * (σ - 1 / 2)]
  refine ⟨Finset.univ, w, fun i _ ↦ ?_, ?_, ?_⟩
  · fin_cases i <;> simp [w] <;> linarith [hσ.1, hσ.2]
  · simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  · have hw1 : ∑ i : Fin 2, w i = 1 := by
      simp only [Fin.sum_univ_two, w, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two, w, compartmentalVertices, compartmentalA] <;> ring

/-- Table 1 `ℒ₁`-optimal proportional-integral controller `K = [2.51, 1.28, 0.27]`. -/
def compartmentalKLone : Matrix (Fin 1) (Fin 3) ℝ := !![251 / 100, 128 / 100, 27 / 100]

/-- Table 1 `ℒ_∞`-optimal proportional-integral controller `K = [9.10, 6.45, 0.23]`. -/
def compartmentalKLinfty : Matrix (Fin 1) (Fin 3) ℝ := !![910 / 100, 645 / 100, 23 / 100]

/-- Closed-loop state matrix `A(σ) + B_u K C_y` for the compartmental PI controller `K`. -/
def compartmentalClosedLoopA (K : Matrix (Fin 1) (Fin 3) ℝ) (σ : ℝ) : Matrix (Fin 6) (Fin 6) ℝ :=
  compartmentalA σ + compartmentalBu * K * compartmentalCy

/-- For any PI gain `K` and `σ ∈ [0.5, 1]`, `compartmentalClosedLoopA K σ` lies in the convex
hull of the two endpoint matrices `compartmentalClosedLoopA K (1 / 2)` and
`compartmentalClosedLoopA K 1`. -/
theorem compartmentalClosedLoopA_mem_convexHull (K : Matrix (Fin 1) (Fin 3) ℝ) {σ : ℝ}
    (hσ : σ ∈ Set.Icc (1 / 2 : ℝ) 1) :
    compartmentalClosedLoopA K σ ∈
      convexHull ℝ (Set.range
        ![compartmentalClosedLoopA K (1 / 2), compartmentalClosedLoopA K 1]) := by
  let L : Matrix (Fin 6) (Fin 6) ℝ →ᵃ[ℝ] Matrix (Fin 6) (Fin 6) ℝ :=
    { toFun := fun M ↦ M + compartmentalBu * K * compartmentalCy
      linear := LinearMap.id
      map_vadd' := fun M v ↦ by simp [add_assoc, add_left_comm] }
  have himg : Set.range ![compartmentalClosedLoopA K (1 / 2), compartmentalClosedLoopA K 1] =
      L '' Set.range compartmentalVertices := by
    ext M; simp only [Set.mem_range, Set.mem_image, L, AffineMap.coe_mk]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨compartmentalVertices i, ⟨i, rfl⟩, ?_⟩,
      fun ⟨_, ⟨i, rfl⟩, hM⟩ ↦ ⟨i, ?_⟩⟩
    · fin_cases i <;> simpa [compartmentalVertices, compartmentalClosedLoopA] using hi
    · fin_cases i <;> simpa [compartmentalVertices, compartmentalClosedLoopA] using hM
  rw [himg, ← AffineMap.image_convexHull]
  exact ⟨compartmentalA σ, compartmentalA_mem_convexHull hσ, rfl⟩

/-- Incremental `ℒ₁` small-gain robustness theorem (lines 1723–1730): if `loneIncrGainRel R ≤ γ`,
`R` preserves zero-`ℒ₁`-norm input differences, and leak feedback satisfies
`|Δw(t)| ≤ δ_leak |Δz(t)|` for `t ≥ 0` with `γ * δ_leak < 1`, then `l1SignalNorm (z₁ - z₂) = 0`.
-/
theorem incremental_lone_small_gain_stability
    {R : (ℝ → Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → Prop} {γ δ_leak : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ_leak) (hsg : γ * δ_leak < 1)
    (hR : loneIncrGainRel R ≤ ENNReal.ofReal γ)
    (hzero : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ →
      l1SignalNorm (w₁ - w₂) = 0 → l1SignalNorm (z₁ - z₂) = 0)
    {w₁ z₁ w₂ z₂ : ℝ → Fin 1 → ℝ} (hr₁ : R w₁ z₁) (hr₂ : R w₂ z₂)
    (hw_L1 : IsL1VecSignal (w₁ - w₂))
    (hleak : ∀ t ≥ 0, |(w₁ t - w₂ t) 0| ≤ δ_leak * |(z₁ t - z₂ t) 0|) :
    l1SignalNorm (z₁ - z₂) = 0 := by
  have hz_le : l1SignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ * l1SignalNorm (w₁ - w₂) := by
    rcases eq_or_ne (l1SignalNorm (w₁ - w₂)) 0 with hw0 | hw_ne
    · rw [hw0, mul_zero]; exact le_of_eq (hzero w₁ z₁ w₂ z₂ hr₁ hr₂ hw0)
    · exact (loneIncrGainRel_le_ofReal_iff R γ).mp hR w₁ z₁ w₂ z₂ hr₁ hr₂ hw_L1
        (pos_iff_ne_zero.mpr hw_ne)
  have hw_le : l1SignalNorm (w₁ - w₂) ≤ ENNReal.ofReal δ_leak * l1SignalNorm (z₁ - z₂) := by
    rw [l1SignalNorm_def, l1SignalNorm_def, ← MeasureTheory.lintegral_const_mul' _ _
      ENNReal.ofReal_ne_top]
    refine MeasureTheory.setLIntegral_mono_ae' measurableSet_Ici (ae_of_all _ fun t ht ↦ ?_)
    rw [← ENNReal.ofReal_mul hδ]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [vecL1Norm_def] using hleak t ht
  have hw_loop : l1SignalNorm (w₁ - w₂) ≤
      ENNReal.ofReal (δ_leak * γ) * l1SignalNorm (w₁ - w₂) := by
    calc l1SignalNorm (w₁ - w₂)
        ≤ ENNReal.ofReal δ_leak * l1SignalNorm (z₁ - z₂) := hw_le
      _ ≤ ENNReal.ofReal δ_leak * (ENNReal.ofReal γ * l1SignalNorm (w₁ - w₂)) :=
          mul_le_mul_right hz_le _
      _ = ENNReal.ofReal (δ_leak * γ) * l1SignalNorm (w₁ - w₂) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hδ]
  set W : ℝ := (l1SignalNorm (w₁ - w₂)).toReal
  have hW_eq : l1SignalNorm (w₁ - w₂) = ENNReal.ofReal W :=
    (ENNReal.ofReal_toReal hw_L1.2.ne).symm
  rw [hW_eq, ← ENNReal.ofReal_mul (mul_nonneg hδ hγ),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hδ hγ) ENNReal.toReal_nonneg)] at hw_loop
  have hW_zero : W = 0 := by nlinarith [ENNReal.toReal_nonneg (a := l1SignalNorm (w₁ - w₂))]
  have hw_zero : l1SignalNorm (w₁ - w₂) = 0 := by simp [hW_eq, hW_zero]
  rw [hw_zero, mul_zero] at hz_le
  exact le_antisymm hz_le zero_le

/-- Incremental `ℒ_∞` small-gain robustness theorem (lines 1723–1730): if `linftyIncrGainRel R ≤ γ`,
`R` preserves zero-`ℒ_∞`-norm input differences, and leak feedback satisfies
`|Δw(t)| ≤ δ_leak |Δz(t)|` for `t ≥ 0` with `γ * δ_leak < 1`, then `z₁ t = z₂ t` for all `t ≥ 0`.
-/
theorem incremental_linfty_small_gain_stability
    {R : (ℝ → Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → Prop} {γ δ_leak : ℝ}
    (hγ : 0 ≤ γ) (hδ : 0 ≤ δ_leak) (hsg : γ * δ_leak < 1)
    (hR : linftyIncrGainRel R ≤ ENNReal.ofReal γ)
    (hzero : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ →
      linftySignalNorm (w₁ - w₂) = 0 → linftySignalNorm (z₁ - z₂) = 0)
    {w₁ z₁ w₂ z₂ : ℝ → Fin 1 → ℝ} (hr₁ : R w₁ z₁) (hr₂ : R w₂ z₂)
    (hw_inf : IsLinftyVecSignal (w₁ - w₂))
    (hleak : ∀ t ≥ 0, |(w₁ t - w₂ t) 0| ≤ δ_leak * |(z₁ t - z₂ t) 0|) :
    ∀ t ≥ 0, z₁ t = z₂ t := by
  have hz_le : linftySignalNorm (z₁ - z₂) ≤ ENNReal.ofReal γ * linftySignalNorm (w₁ - w₂) := by
    rcases eq_or_ne (linftySignalNorm (w₁ - w₂)) 0 with hw0 | hw_ne
    · rw [hw0, mul_zero]; exact le_of_eq (hzero w₁ z₁ w₂ z₂ hr₁ hr₂ hw0)
    · exact (linftyIncrGainRel_le_ofReal_iff R γ).mp hR w₁ z₁ w₂ z₂ hr₁ hr₂ hw_inf
        (pos_iff_ne_zero.mpr hw_ne)
  have hw_le : linftySignalNorm (w₁ - w₂) ≤ ENNReal.ofReal δ_leak * linftySignalNorm (z₁ - z₂) := by
    rw [linftySignalNorm_def, linftySignalNorm_def, ENNReal.mul_iSup]
    refine iSup_le fun t ↦ (le_iSup (fun s : Set.Ici (0 : ℝ) ↦
      ENNReal.ofReal δ_leak * ENNReal.ofReal ‖(z₁ - z₂) s‖) t).trans' ?_
    rw [← ENNReal.ofReal_mul hδ]
    refine ENNReal.ofReal_le_ofReal ?_
    have hnw : ‖(w₁ - w₂) t‖ = |(w₁ t - w₂ t) 0| :=
      le_antisymm
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by fin_cases i; exact le_rfl)
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm ((w₁ - w₂) t) 0))
    have hnz : ‖(z₁ - z₂) t‖ = |(z₁ t - z₂ t) 0| :=
      le_antisymm
        ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i ↦ by fin_cases i; exact le_rfl)
        ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm ((z₁ - z₂) t) 0))
    rw [hnw, hnz]
    exact hleak t t.2
  have hw_loop : linftySignalNorm (w₁ - w₂) ≤
      ENNReal.ofReal (δ_leak * γ) * linftySignalNorm (w₁ - w₂) := by
    calc linftySignalNorm (w₁ - w₂)
        ≤ ENNReal.ofReal δ_leak * linftySignalNorm (z₁ - z₂) := hw_le
      _ ≤ ENNReal.ofReal δ_leak * (ENNReal.ofReal γ * linftySignalNorm (w₁ - w₂)) :=
          mul_le_mul_right hz_le _
      _ = ENNReal.ofReal (δ_leak * γ) * linftySignalNorm (w₁ - w₂) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hδ]
  set W : ℝ := (linftySignalNorm (w₁ - w₂)).toReal
  have hW_eq : linftySignalNorm (w₁ - w₂) = ENNReal.ofReal W :=
    (ENNReal.ofReal_toReal hw_inf.ne).symm
  rw [hW_eq, ← ENNReal.ofReal_mul (mul_nonneg hδ hγ),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hδ hγ) ENNReal.toReal_nonneg)] at hw_loop
  have hW_zero : W = 0 := by nlinarith [ENNReal.toReal_nonneg (a := linftySignalNorm (w₁ - w₂))]
  have hw_zero : linftySignalNorm (w₁ - w₂) = 0 := by simp [hW_eq, hW_zero]
  have hz_zero : linftySignalNorm (z₁ - z₂) = 0 := by
    rw [hw_zero, mul_zero] at hz_le
    exact le_antisymm hz_le zero_le
  intro t ht
  have h0 : ‖(z₁ - z₂) t‖ ≤ 0 :=
    (linftySignalNorm_le_ofReal_iff (z₁ - z₂) le_rfl).mp (by simp [hz_zero]) t ht
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

/-- Specialization to Table 1 (`γ = 2.47` and `δ_leak = 0.4`, covering leak rates in `[0.6, 1.4]`,
lines 1726–1730). -/
theorem compartmental_leak_small_gain_stability
    {R : (ℝ → Fin 1 → ℝ) → (ℝ → Fin 1 → ℝ) → Prop}
    (hR : linftyIncrGainRel R ≤ ENNReal.ofReal (247 / 100))
    (hzero : ∀ w₁ z₁ w₂ z₂, R w₁ z₁ → R w₂ z₂ →
      linftySignalNorm (w₁ - w₂) = 0 → linftySignalNorm (z₁ - z₂) = 0)
    {w₁ z₁ w₂ z₂ : ℝ → Fin 1 → ℝ} (hr₁ : R w₁ z₁) (hr₂ : R w₂ z₂)
    (hw_inf : IsLinftyVecSignal (w₁ - w₂))
    (hleak : ∀ t ≥ 0, |(w₁ t - w₂ t) 0| ≤ (4 / 10 : ℝ) * |(z₁ t - z₂ t) 0|) :
    ∀ t ≥ 0, z₁ t = z₂ t :=
  incremental_linfty_small_gain_stability (by norm_num) (by norm_num) (by norm_num)
    hR hzero hr₁ hr₂ hw_inf hleak

end CompartmentalSystem

end
end Papers.arxiv_2207_04334

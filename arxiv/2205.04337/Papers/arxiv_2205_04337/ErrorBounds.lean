module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Zougheib, Toufic El Arwadi, Mohammad
   El-Hindi, "Energy decay analysis for Porous elastic system with microtemperature : A second
   spectrum approach", arXiv:2205.04337, https://arxiv.org/abs/2205.04337. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2205_04337.ErrorIdentities
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Discrete Error Energy, Coercivity, Summation by Parts, and Residual Bounds

Middle bridge of Section 5 (`main.tex:811-943`) of `arXiv:2205.04337v1` under standard Lean axioms:

- `errorEnergyZ` (`Z_n`, `main.tex:869`), `errorCoercivityConst` (`1 - b / √(μ ξ) > 0`), and
  two-sided coercivity equivalence `errorEnergyZ_equiv_two_mul_discreteEnergy` with
  `2 * discreteEnergy`.
- `sum_Icc_inner_backwardDiff`, `inner_le_young`, `neg_inner_le_young`: discrete summation by
  parts on `Finset.Icc 1 j` and Hilbert-space Young inequalities.
- `HasH1ErrorRegularity`, `IsRegularExactSolution.toH1Base`, `IsRegularExactSolution.toH1Shift`:
  unified `H¹` regularity bundle shared by **Theorem 4a** and **Theorem 4b**.
- `step_nonSBP_bound` and `sbp_sequences_bounds`: `O(h² + Δt²)` single-step Young and summation-by-
  parts residual estimates in terms of `errorCoeffScale` and `errorH1RegScale`.
-/

public section
noncomputable section
namespace Papers.arxiv_2205_04337

open MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal InnerProductSpace Interval

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup
attribute [local instance] TauCeti.W1p0.instInnerProductSpace
private local instance instAddCommGroupFemSubspaceEB (P : PorousCoefficients) {s : ℕ}
    (hs : 2 ≤ s) : AddCommGroup ↥(femSubspace P hs) := Submodule.addCommGroup (femSubspace P hs)
private local instance instModuleFemSubspaceEB (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) :
    Module ℝ ↥(femSubspace P hs) := Submodule.module (femSubspace P hs)

/-! ### Discrete error energy `errorEnergyZ` (`Z_n`) and coercivity equivalence -/

/-- Uncoupled positive-definite error energy `Z_n` (`main.tex:869`) on `DiscreteState P hs`. -/
@[expose] def errorEnergyZ (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : ℝ :=
  P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
    (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 +
    (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
    P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
    P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
    P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
    P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2

theorem errorEnergyZ_def (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s) (S : DiscreteState P hs) :
    errorEnergyZ P hs S =
      P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
        (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
        P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := rfl

/-- Nonnegativity `0 ≤ errorEnergyZ P hs S`. -/
theorem errorEnergyZ_nonneg (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) : 0 ≤ errorEnergyZ P hs S := by
  have := P.ρ_pos; have := P.J_pos; have := P.b_pos; have := P.μ_pos
  have := P.δ_pos; have := P.ξ_pos; have := P.α_pos
  rw [errorEnergyZ_def]; positivity

/-- Componentwise upper bounds by `errorEnergyZ`. -/
theorem errorEnergyZ_comp_bounds (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) :
    P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S ∧
      P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 ≤ errorEnergyZ P hs S := by
  have h1 := P.ρ_pos; have h2 := P.J_pos; have h3 := P.b_pos; have h4 := P.μ_pos
  have h5 := P.δ_pos; have h6 := P.ξ_pos; have h7 := P.α_pos
  have t1 : 0 ≤ P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t2 : 0 ≤ (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t3 : 0 ≤ (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t4 : 0 ≤ P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t5 : 0 ≤ P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t6 : 0 ≤ P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
  have t7 : 0 ≤ P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by positivity
  rw [errorEnergyZ_def]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- Explicit coercivity ratio `1 - b / √(μ ξ) ∈ (0, 1)` from `0 < μ ξ - b²` (`main.tex:939-942`). -/
@[expose] def errorCoercivityConst (P : PorousCoefficients) : ℝ :=
  1 - P.b / Real.sqrt (P.μ * P.ξ)

theorem errorCoercivityConst_pos (P : PorousCoefficients) : 0 < errorCoercivityConst P := by
  rw [errorCoercivityConst, sub_pos, div_lt_one (Real.sqrt_pos.mpr (mul_pos P.μ_pos P.ξ_pos))]
  have hsq : P.b ^ 2 < (Real.sqrt (P.μ * P.ξ)) ^ 2 := by
    rw [Real.sq_sqrt (mul_pos P.μ_pos P.ξ_pos).le]; linarith [P.μξ_sub_sq_pos]
  nlinarith [P.b_pos, Real.sqrt_nonneg (P.μ * P.ξ)]

/-- Exact relation `2 * discreteEnergy S = errorEnergyZ S + 2 b ⟪e_x, q⟫`. -/
theorem two_mul_discreteEnergy_eq_errorEnergyZ_add (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) :
    2 * discreteEnergy P hs S = errorEnergyZ P hs S +
      2 * P.b * ⟪h10GradL P.l (S.1 : BeamH10 P.l), h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)⟫_ℝ := by
  have h := (discreteEnergyQuadratic_eq_discreteEnergy P hs S).symm.trans
    (discreteEnergyQuadratic_eq P hs S)
  rw [errorEnergyZ_def]; linarith

/-- Two-sided coercivity equivalence between `errorEnergyZ` and `2 * discreteEnergy`. -/
theorem errorEnergyZ_equiv_two_mul_discreteEnergy (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    (S : DiscreteState P hs) :
    errorCoercivityConst P * errorEnergyZ P hs S ≤ 2 * discreteEnergy P hs S ∧
      2 * discreteEnergy P hs S ≤ 2 * errorEnergyZ P hs S := by
  set a := ‖h10GradL P.l (S.1 : BeamH10 P.l)‖; set c := ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖
  set r := Real.sqrt (P.μ * P.ξ)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (mul_pos P.μ_pos P.ξ_pos)
  have h2ac : 2 * r * (a * c) ≤ P.μ * a ^ 2 + P.ξ * c ^ 2 := by
    have hsq := sq_nonneg (Real.sqrt P.μ * a - Real.sqrt P.ξ * c)
    have hmul : Real.sqrt P.μ * Real.sqrt P.ξ = r := (Real.sqrt_mul P.μ_pos.le P.ξ).symm
    have hs1 : Real.sqrt P.μ ^ 2 = P.μ := Real.sq_sqrt P.μ_pos.le
    have hs2 : Real.sqrt P.ξ ^ 2 = P.ξ := Real.sq_sqrt P.ξ_pos.le
    have hexp : (Real.sqrt P.μ * a - Real.sqrt P.ξ * c) ^ 2 =
        Real.sqrt P.μ ^ 2 * a ^ 2 + Real.sqrt P.ξ ^ 2 * c ^ 2 -
          2 * (Real.sqrt P.μ * Real.sqrt P.ξ) * (a * c) := by ring
    rw [hexp, hs1, hs2, hmul] at hsq; linarith
  have hcross : |2 * P.b * ⟪h10GradL P.l (S.1 : BeamH10 P.l),
      h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)⟫_ℝ| ≤ (P.b / r) * (P.μ * a ^ 2 + P.ξ * c ^ 2) := by
    rw [abs_mul, abs_of_pos (mul_pos two_pos P.b_pos)]
    have hcs := abs_real_inner_le_norm (h10GradL P.l (S.1 : BeamH10 P.l))
      (h10ValL P.l (S.2.2.2.1 : BeamH10 P.l))
    have h1 : 2 * P.b * (a * c) = (P.b / r) * (2 * r * (a * c)) := by field_simp [hr_pos.ne']
    have h2 : 2 * P.b * |⟪h10GradL P.l (S.1 : BeamH10 P.l),
        h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)⟫_ℝ| ≤ 2 * P.b * (a * c) :=
      mul_le_mul_of_nonneg_left hcs (mul_nonneg two_pos.le P.b_pos.le)
    have h3 := mul_le_mul_of_nonneg_left h2ac (div_nonneg P.b_pos.le hr_pos.le)
    linarith
  have hsub : P.μ * a ^ 2 + P.ξ * c ^ 2 ≤ errorEnergyZ P hs S := by
    have := P.ρ_pos; have := P.J_pos; have := P.b_pos; have := P.μ_pos; have := P.δ_pos
    have := P.α_pos
    have t1 : 0 ≤ P.ρ * ‖h10ValL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
    have t2 : 0 ≤ (P.J * P.ρ / P.b) * ‖h10ValL P.l (S.2.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
    have t3 : 0 ≤ (P.J * P.μ / P.b) * ‖h10GradL P.l (S.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
    have t4 : 0 ≤ P.δ * ‖h10GradL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 := by positivity
    have t5 : 0 ≤ P.α * ‖h10ValL P.l (S.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by positivity
    rw [errorEnergyZ_def]; change P.μ * ‖h10GradL P.l (S.1 : BeamH10 P.l)‖ ^ 2 +
      P.ξ * ‖h10ValL P.l (S.2.2.2.1 : BeamH10 P.l)‖ ^ 2 ≤ _; linarith
  have hbr_le : P.b / r ≤ 1 := by
    have hpos := errorCoercivityConst_pos P; rw [errorCoercivityConst] at hpos; linarith
  have hbd := hcross.trans (mul_le_mul_of_nonneg_left hsub (div_nonneg P.b_pos.le hr_pos.le))
  have hZ0 := errorEnergyZ_nonneg P hs S
  rw [two_mul_discreteEnergy_eq_errorEnergyZ_add, errorCoercivityConst]
  exact ⟨by linarith [(abs_le.mp hbd).1], by nlinarith [(abs_le.mp hbd).2]⟩

/-! ### Discrete summation by parts on `Finset.Icc 1 j` and `H¹` regularity bundle -/

/-- **Discrete summation by parts on `Finset.Icc 1 j`**:
`Δt * ∑_{n=1}^j ⟪A n, backwardDiff Δt (B n) (B (n - 1))⟫ =
  ⟪A j, B j⟫ - ⟪A 1, B 0⟫ - Δt * ∑_{n=2}^j ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫`. -/
theorem sum_Icc_inner_backwardDiff {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Δt : ℝ} (hΔt : Δt ≠ 0) (A B : ℕ → H) {j : ℕ} (hj : 1 ≤ j) :
    Δt * ∑ n ∈ Finset.Icc 1 j, ⟪A n, backwardDiff Δt (B n) (B (n - 1))⟫_ℝ =
      ⟪A j, B j⟫_ℝ - ⟪A 1, B 0⟫_ℝ -
        Δt * ∑ n ∈ Finset.Icc 2 j, ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hj)
  induction m with
  | zero =>
    have h1 : Finset.Icc 1 1 = {1} := rfl
    have h2 : Finset.Icc 2 1 = ∅ := by simp
    rw [h1, h2, Finset.sum_singleton, Finset.sum_empty, backwardDiff_def, inner_smul_right,
      inner_sub_right, mul_zero, sub_zero, ← mul_assoc, mul_inv_cancel₀ hΔt, one_mul]
  | succ k ih =>
    have h1 := Finset.sum_Icc_succ_top (a := 1) (b := k + 1) (by omega)
      fun n ↦ ⟪A n, backwardDiff Δt (B n) (B (n - 1))⟫_ℝ
    have h2 := Finset.sum_Icc_succ_top (a := 2) (b := k + 1) (by omega)
      fun n ↦ ⟪backwardDiff Δt (A n) (A (n - 1)), B (n - 1)⟫_ℝ
    rw [h1, h2, mul_add, mul_add, ih (by omega)]
    have hsub : k + 2 - 1 = k + 1 := rfl
    have ht1 : Δt * ⟪A (k + 2), backwardDiff Δt (B (k + 2)) (B (k + 1))⟫_ℝ =
        ⟪A (k + 2), B (k + 2)⟫_ℝ - ⟪A (k + 2), B (k + 1)⟫_ℝ := by
      rw [backwardDiff_def, inner_smul_right, inner_sub_right, ← mul_assoc, mul_inv_cancel₀ hΔt,
        one_mul]
    have ht2 : Δt * ⟪backwardDiff Δt (A (k + 2)) (A (k + 1)), B (k + 1)⟫_ℝ =
        ⟪A (k + 2), B (k + 1)⟫_ℝ - ⟪A (k + 1), B (k + 1)⟫_ℝ := by
      rw [backwardDiff_def, inner_smul_left, conj_trivial, inner_sub_left, ← mul_assoc,
        mul_inv_cancel₀ hΔt, one_mul]
    rw [hsub, ht1, ht2]; ring

theorem inner_le_young {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {ε : ℝ} (hε : 0 < ε) : ⟪x, y⟫_ℝ ≤ (1 / (4 * ε)) * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 := by
  have h1 := real_inner_le_norm x y
  have h2 := sq_nonneg (‖x‖ / (2 * Real.sqrt ε) - Real.sqrt ε * ‖y‖)
  have hsq : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε.le
  have hsp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hexp : (‖x‖ / (2 * Real.sqrt ε) - Real.sqrt ε * ‖y‖) ^ 2 =
      (1 / (4 * ε)) * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 - ‖x‖ * ‖y‖ := by
    field_simp [hε.ne', hsp.ne']; rw [hsq]; ring
  linarith

theorem neg_inner_le_young {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x y : H) {ε : ℝ} (hε : 0 < ε) : -⟪x, y⟫_ℝ ≤ (1 / (4 * ε)) * ‖x‖ ^ 2 + ε * ‖y‖ ^ 2 := by
  simpa only [inner_neg_left, norm_neg] using inner_le_young (-x) y hε

/-- `H¹`-level regularity bundle on `[0, T]` sufficient for the unified Grönwall error bound
(satisfied both by `(u, u_t, u_tt, φ, w)` and by `(u_t, u_tt, u_ttt, φ_t, w_t)`). -/
structure HasH1ErrorRegularity (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l) : Prop where
  cont_u : ContinuousOn u (Icc 0 T)
  cont_ut : ContinuousOn u_t (Icc 0 T)
  cont_utt : ContinuousOn u_tt (Icc 0 T)
  cont_uttt : ContinuousOn u_ttt (Icc 0 T)
  cont_φ : ContinuousOn φ (Icc 0 T)
  cont_φt : ContinuousOn φ_t (Icc 0 T)
  cont_φtt : ContinuousOn φ_tt (Icc 0 T)
  cont_w : ContinuousOn w (Icc 0 T)
  cont_wt : ContinuousOn w_t (Icc 0 T)
  cont_wtt : ContinuousOn w_tt (Icc 0 T)
  deriv_u : HasTimeDerivOn T u u_t
  deriv_ut : HasTimeDerivOn T u_t u_tt
  deriv_utt : HasTimeDerivOn T u_tt u_ttt
  deriv_φ : HasTimeDerivOn T φ φ_t
  deriv_φt : HasTimeDerivOn T φ_t φ_tt
  deriv_w : HasTimeDerivOn T w w_t
  deriv_wt : HasTimeDerivOn T w_t w_tt
  eq1 : ∀ t ∈ Icc 0 T, WeakEq1 P (u t) (h10ValL P.l (u_tt t)) (φ t)
  eq2 : ∀ t ∈ Icc 0 T, WeakEq2 P (u t) (h10ValL P.l (u_tt t)) (φ t) (w t)
  eq3 : ∀ t ∈ Icc 0 T, WeakEq3 P (h10ValL P.l (w_t t)) (w t) (φ_t t)

/-- Base `H¹` regularity extracted from `IsRegularExactSolution`. -/
theorem IsRegularExactSolution.toH1Base {P : PorousCoefficients} {T : ℝ}
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt) :
    HasH1ErrorRegularity P T (fun t ↦ h20ToH10L P.l (u t)) (fun t ↦ h20ToH10L P.l (u_t t))
      (fun t ↦ h20ToH10L P.l (u_tt t)) (fun t ↦ h20ToH10L P.l (u_ttt t))
      (fun t ↦ h20ToH10L P.l (φ t)) (fun t ↦ h20ToH10L P.l (φ_t t))
      (fun t ↦ h20ToH10L P.l (φ_tt t)) (fun t ↦ h20ToH10L P.l (w t))
      (fun t ↦ h20ToH10L P.l (w_t t)) w_tt where
  cont_u := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_u
  cont_ut := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_ut
  cont_utt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_utt
  cont_uttt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_uttt
  cont_φ := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_φ
  cont_φt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_φt
  cont_φtt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_φtt
  cont_w := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_w
  cont_wt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_wt
  cont_wtt := hsol.continuousOn_wtt
  deriv_u := hsol.hasDeriv_u
  deriv_ut := hsol.hasDeriv_ut
  deriv_utt := hsol.hasDeriv_utt
  deriv_φ := hsol.hasDeriv_φ
  deriv_φt := hsol.hasDeriv_φt
  deriv_w := hsol.hasDeriv_w
  deriv_wt := hsol.hasDeriv_wt
  eq1 t ht := by have h := hsol.eq1 t ht; rwa [h20ValL_apply] at h
  eq2 t ht := by have h := hsol.eq2 t ht; rwa [h20ValL_apply] at h
  eq3 t ht := by have h := hsol.eq3 t ht; rwa [h20ValL_apply] at h

/-- Time-shifted `H¹` regularity extracted from `IsRegularExactSolution` (`0 < T`). -/
theorem IsRegularExactSolution.toH1Shift {P : PorousCoefficients} {T : ℝ} (hT : 0 < T)
    {u u_t u_tt u_ttt : ℝ → BeamH20 P.l} {u_tttt : ℝ → BeamH10 P.l}
    {φ φ_t φ_tt : ℝ → BeamH20 P.l} {φ_ttt : ℝ → BeamH10 P.l}
    {w w_t : ℝ → BeamH20 P.l} {w_tt w_ttt : ℝ → BeamH10 P.l}
    (hsol : IsRegularExactSolution P T u u_t u_tt u_ttt u_tttt φ φ_t φ_tt φ_ttt w w_t w_tt w_ttt) :
    HasH1ErrorRegularity P T (fun t ↦ h20ToH10L P.l (u_t t)) (fun t ↦ h20ToH10L P.l (u_tt t))
      (fun t ↦ h20ToH10L P.l (u_ttt t)) u_tttt
      (fun t ↦ h20ToH10L P.l (φ_t t)) (fun t ↦ h20ToH10L P.l (φ_tt t)) φ_ttt
      (fun t ↦ h20ToH10L P.l (w_t t)) w_tt w_ttt where
  cont_u := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_ut
  cont_ut := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_utt
  cont_utt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_uttt
  cont_uttt := hsol.continuousOn_utttt
  cont_φ := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_φt
  cont_φt := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_φtt
  cont_φtt := hsol.continuousOn_φttt
  cont_w := (h20ToH10L P.l).continuous.comp_continuousOn hsol.continuousOn_wt
  cont_wt := hsol.continuousOn_wtt
  cont_wtt := hsol.continuousOn_wttt
  deriv_u := hsol.hasDeriv_ut
  deriv_ut := hsol.hasDeriv_utt
  deriv_utt := hsol.hasDeriv_uttt
  deriv_φ := hsol.hasDeriv_φt
  deriv_φt := hsol.hasDeriv_φtt
  deriv_w := hsol.hasDeriv_wt
  deriv_wt := hsol.hasDeriv_wtt
  eq1 t ht := by have h := hsol.weakEq1_deriv hT ht; rwa [h20ValL_apply] at h
  eq2 t ht := by have h := hsol.weakEq2_deriv hT ht; rwa [h20ValL_apply] at h
  eq3 t ht := hsol.weakEq3_deriv hT ht

/-! ### Residual bounds and time-grid helpers -/

theorem timeGrid_mem_Icc {T Δt : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn : n ≤ N) : timeGrid Δt n ∈ Icc 0 T := by
  rw [timeGrid_def]
  exact ⟨mul_nonneg (Nat.cast_nonneg n) hΔt.le,
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hΔt.le).trans hNT⟩

theorem timeGrid_sub_pred (Δt : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    timeGrid Δt n - timeGrid Δt (n - 1) = Δt := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  exact timeGrid_succ_sub Δt m

private lemma hasTimeDerivOn_clm {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {T : ℝ} {f f' : ℝ → E}
    (hf : HasTimeDerivOn T f f') (L : E →L[ℝ] F) :
    HasTimeDerivOn T (fun t ↦ L (f t)) (fun t ↦ L (f' t)) :=
  fun t ht ↦ L.hasFDerivAt.comp_hasDerivWithinAt t (hf t ht)

private lemma smul_backwardDiff_smul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt c₁ c₂ : ℝ) (x y : E) :
    c₁ • backwardDiff Δt (c₂ • x) (c₂ • y) = (c₁ * c₂) • backwardDiff Δt x y := by
  rw [backwardDiff_def, backwardDiff_def, ← smul_sub, smul_comm Δt⁻¹ c₂, smul_smul]

private lemma norm_sub_ritzProjL_bd_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {f f' : ℝ → BeamH10 P.l} {a b : ℝ} (hΔt : 0 < Δt) (hab : b - a = Δt)
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) (hf : HasTimeDerivOn T f f')
    (hM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (f' t)‖ ≤ M) :
    ‖backwardDiff Δt (h10ValL P.l (f b - ritzProjL P hs (f b)))
        (h10ValL P.l (f a - ritzProjL P hs (f a)))‖ ≤ meshStep P s * M := by
  let L : BeamH10 P.l →L[ℝ] BeamL2 P.l :=
    (h10ValL P.l).comp (ContinuousLinearMap.id ℝ _ - ritzProjL P hs)
  have hL (x : BeamH10 P.l) : L x = h10ValL P.l (x - ritzProjL P hs x) := rfl
  rw [← hL (f b), ← hL (f a), ← map_backwardDiff L Δt (f b) (f a), hL]
  refine (norm_h10Val_sub_ritzProjL_le P hs _).trans (mul_le_mul_of_nonneg_left ?_
    (meshStep_nonneg P s))
  rw [map_backwardDiff (h10GradL P.l) Δt (f b) (f a)]
  exact norm_backwardDiff_le (f := fun t ↦ h10GradL P.l (f t)) (f' := fun t ↦ h10GradL P.l (f' t))
    hΔt hab ha hb (hasTimeDerivOn_clm hf (h10GradL P.l)) hM

private lemma norm_sub_ritzProjL_bd2_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {f f' f'' : ℝ → BeamH10 P.l} {a b c : ℝ} (hΔt : 0 < Δt)
    (hab : b - a = Δt) (hbc : c - b = Δt) (ha : a ∈ Icc 0 T) (hc : c ∈ Icc 0 T)
    (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'')
    (hM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (f'' t)‖ ≤ M) :
    ‖backwardDiff Δt
        (backwardDiff Δt (h10ValL P.l (f c - ritzProjL P hs (f c)))
          (h10ValL P.l (f b - ritzProjL P hs (f b))))
        (backwardDiff Δt (h10ValL P.l (f b - ritzProjL P hs (f b)))
          (h10ValL P.l (f a - ritzProjL P hs (f a))))‖ ≤ meshStep P s * M := by
  let L : BeamH10 P.l →L[ℝ] BeamL2 P.l :=
    (h10ValL P.l).comp (ContinuousLinearMap.id ℝ _ - ritzProjL P hs)
  have hL (x : BeamH10 P.l) : L x = h10ValL P.l (x - ritzProjL P hs x) := rfl
  rw [← hL (f c), ← hL (f b), ← hL (f a), ← map_backwardDiff L Δt (f c) (f b),
    ← map_backwardDiff L Δt (f b) (f a), ← map_backwardDiff L Δt, hL]
  refine (norm_h10Val_sub_ritzProjL_le P hs _).trans (mul_le_mul_of_nonneg_left ?_
    (meshStep_nonneg P s))
  rw [map_backwardDiff (h10GradL P.l) Δt, map_backwardDiff (h10GradL P.l) Δt,
    map_backwardDiff (h10GradL P.l) Δt]
  exact norm_backwardDiff_second_le (f := fun t ↦ h10GradL P.l (f t))
    (f' := fun t ↦ h10GradL P.l (f' t)) (f'' := fun t ↦ h10GradL P.l (f'' t)) hΔt hab hbc ha hc
    (hasTimeDerivOn_clm hf (h10GradL P.l)) (hasTimeDerivOn_clm hf' (h10GradL P.l)) hM

private lemma norm_ritzTrunc_grad_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {f f' f'' : ℝ → BeamH10 P.l} (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'')
    (hM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (f'' t)‖ ≤ M) :
    ‖h10GradL P.l (ritzTruncError P hs Δt f f' n : BeamH10 P.l)‖ ≤ M * Δt := by
  rw [ritzTruncError_def, coe_ritzProjOntoL_apply]
  refine (norm_h10Grad_ritzProjL_le P hs _).trans ?_
  rw [(h10GradL P.l).map_sub, map_backwardDiff (h10GradL P.l) Δt]
  exact norm_sub_backwardDiff_le (f := fun t ↦ h10GradL P.l (f t))
    (f' := fun t ↦ h10GradL P.l (f' t)) (f'' := fun t ↦ h10GradL P.l (f'' t))
    hΔt (timeGrid_sub_pred Δt hn1) (timeGrid_mem_Icc hΔt hNT (by omega))
    (timeGrid_mem_Icc hΔt hNT hnN) (hasTimeDerivOn_clm hf (h10GradL P.l))
    (hasTimeDerivOn_clm hf' (h10GradL P.l)) hM

private lemma norm_ritzTrunc_val_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {f f' f'' : ℝ → BeamH10 P.l} (hf : HasTimeDerivOn T f f') (hf' : HasTimeDerivOn T f' f'')
    (hM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (f'' t)‖ ≤ M) :
    ‖h10ValL P.l (ritzTruncError P hs Δt f f' n : BeamH10 P.l)‖ ≤ P.l * M * Δt := by
  have h1 := norm_h10Val_le_mul_grad P (ritzTruncError P hs Δt f f' n : BeamH10 P.l)
  have h2 := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hf hf' hM
  exact h1.trans ((mul_le_mul_of_nonneg_left h2 P.l_pos.le).trans_eq (mul_assoc _ _ _).symm)

private lemma norm_bd_ritzTrunc_grad_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hn2 : 2 ≤ n) (hnN : n ≤ N)
    {f f' f'' f''' : ℝ → BeamH10 P.l} (hf : HasTimeDerivOn T f f')
    (hf' : HasTimeDerivOn T f' f'') (hf'' : HasTimeDerivOn T f'' f''')
    (hM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (f''' t)‖ ≤ M) :
    ‖backwardDiff Δt (h10GradL P.l (ritzTruncError P hs Δt f f' n : BeamH10 P.l))
        (h10GradL P.l (ritzTruncError P hs Δt f f' (n - 1) : BeamH10 P.l))‖ ≤ M * Δt := by
  have hterm (k : ℕ) : (ritzTruncError P hs Δt f f' k : BeamH10 P.l) =
      ritzProjL P hs (f' (timeGrid Δt k) -
        backwardDiff Δt (f (timeGrid Δt k)) (f (timeGrid Δt (k - 1)))) := by
    rw [ritzTruncError_def, coe_ritzProjOntoL_apply]
  have hpred : n - 1 - 1 = n - 2 := by omega
  have h1 : backwardDiff Δt (h10GradL P.l (ritzTruncError P hs Δt f f' n : BeamH10 P.l))
      (h10GradL P.l (ritzTruncError P hs Δt f f' (n - 1) : BeamH10 P.l)) =
      h10GradL P.l (ritzProjL P hs (backwardDiff Δt
        (f' (timeGrid Δt n) - backwardDiff Δt (f (timeGrid Δt n)) (f (timeGrid Δt (n - 1))))
        (f' (timeGrid Δt (n - 1)) -
          backwardDiff Δt (f (timeGrid Δt (n - 1))) (f (timeGrid Δt (n - 2)))))) := by
    rw [hterm n, hterm (n - 1), hpred, map_backwardDiff (ritzProjL P hs) Δt,
      map_backwardDiff (h10GradL P.l) Δt]
  rw [h1]
  refine (norm_h10Grad_ritzProjL_le P hs _).trans ?_
  have h2 := norm_backwardDiff_truncation_le (f := fun t ↦ h10GradL P.l (f t))
    (f' := fun t ↦ h10GradL P.l (f' t)) (f'' := fun t ↦ h10GradL P.l (f'' t))
    (f''' := fun t ↦ h10GradL P.l (f''' t)) hΔt
    (timeGrid_sub_pred Δt (n := n - 1) (by omega)) (timeGrid_sub_pred Δt (n := n) (by omega))
    (timeGrid_mem_Icc hΔt hNT (by omega)) (timeGrid_mem_Icc hΔt hNT hnN)
    (hasTimeDerivOn_clm hf (h10GradL P.l)) (hasTimeDerivOn_clm hf' (h10GradL P.l))
    (hasTimeDerivOn_clm hf'' (h10GradL P.l)) hM
  rw [hpred] at h2
  simpa only [← map_backwardDiff (h10GradL P.l) Δt, ← (h10GradL P.l).map_sub] using h2

/-! ### Parameter and regularity scales (`errorCoeffScale`, `errorH1RegScale`) -/

/-- Upper bound constant `K ≥ 15` dominating all coefficients of `P` and their reciprocals. -/
def errorCoeffScale (P : PorousCoefficients) : ℝ :=
  1 + P.ρ + P.J + P.b + P.μ + P.δ + P.ξ + P.d + P.α +
    P.k + P.l + P.ρ⁻¹ + P.J⁻¹ + P.b⁻¹ + P.μ⁻¹ + P.δ⁻¹ + P.ξ⁻¹ + P.α⁻¹ + P.κ⁻¹

theorem errorCoeffScale_ge_15 (P : PorousCoefficients) : 15 ≤ errorCoeffScale P := by
  have ham (x : ℝ) (hx : 0 < x) : 2 ≤ x + x⁻¹ := by
    have hsq := sq_nonneg (x - 1)
    exact le_of_mul_le_mul_right (by rw [add_mul, inv_mul_cancel₀ hx.ne']; linarith) hx
  have := P.d_pos; have := P.k_pos; have := P.l_pos; have := P.κ_pos
  have hnn : 0 ≤ P.d + P.k + P.l + P.κ⁻¹ := by positivity
  rw [errorCoeffScale]
  linarith [ham P.ρ P.ρ_pos, ham P.J P.J_pos, ham P.b P.b_pos, ham P.μ P.μ_pos,
    ham P.δ P.δ_pos, ham P.ξ P.ξ_pos, ham P.α P.α_pos]

private structure CoeffScaleBound (P : PorousCoefficients) (K : ℝ) : Prop where
  ge15 : 15 ≤ K
  hρ : P.ρ ≤ K
  hJ : P.J ≤ K
  hb : P.b ≤ K
  hμ : P.μ ≤ K
  hδ : P.δ ≤ K
  hξ : P.ξ ≤ K
  hd : P.d ≤ K
  hα : P.α ≤ K
  hk : P.k ≤ K
  hl : P.l ≤ K
  hρi : P.ρ⁻¹ ≤ K
  hJi : P.J⁻¹ ≤ K
  hbi : P.b⁻¹ ≤ K
  hμi : P.μ⁻¹ ≤ K
  hδi : P.δ⁻¹ ≤ K
  hξi : P.ξ⁻¹ ≤ K
  hαi : P.α⁻¹ ≤ K
  hκi : P.κ⁻¹ ≤ K

private lemma coeffScaleBound_self (P : PorousCoefficients) :
    CoeffScaleBound P (errorCoeffScale P) := by
  have := P.ρ_pos; have := P.J_pos; have := P.b_pos; have := P.μ_pos; have := P.δ_pos
  have := P.ξ_pos; have := P.d_pos; have := P.α_pos; have := P.κ_pos; have := P.k_pos
  have := P.l_pos
  have h0 : 0 ≤ P.ρ ∧ 0 ≤ P.J ∧ 0 ≤ P.b ∧ 0 ≤ P.μ ∧ 0 ≤ P.δ ∧ 0 ≤ P.ξ ∧ 0 ≤ P.d ∧
      0 ≤ P.α ∧ 0 ≤ P.k ∧ 0 ≤ P.l := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  have hi : 0 ≤ P.ρ⁻¹ ∧ 0 ≤ P.J⁻¹ ∧ 0 ≤ P.b⁻¹ ∧ 0 ≤ P.μ⁻¹ ∧ 0 ≤ P.δ⁻¹ ∧ 0 ≤ P.ξ⁻¹ ∧
      0 ≤ P.α⁻¹ ∧ 0 ≤ P.κ⁻¹ := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  refine ⟨errorCoeffScale_ge_15 P, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;>
    dsimp only [errorCoeffScale] <;>
    linarith only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2.1, h0.2.2.2.2.1, h0.2.2.2.2.2.1,
      h0.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.1, h0.2.2.2.2.2.2.2.2.2,
      hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2]

/-- Uniform `H¹` trajectory regularity norm bound `M ≥ 1` on `[0, T]`. -/
def errorH1RegScale (P : PorousCoefficients) (T : ℝ)
    (u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l) : ℝ :=
  1 + supNormOn T (fun t ↦ h10GradL P.l (u t)) + supNormOn T (fun t ↦ h10GradL P.l (u_t t)) +
    supNormOn T (fun t ↦ h10GradL P.l (u_tt t)) + supNormOn T (fun t ↦ h10GradL P.l (u_ttt t)) +
    supNormOn T (fun t ↦ h10GradL P.l (φ t)) + supNormOn T (fun t ↦ h10GradL P.l (φ_t t)) +
    supNormOn T (fun t ↦ h10GradL P.l (φ_tt t)) + supNormOn T (fun t ↦ h10GradL P.l (w t)) +
    supNormOn T (fun t ↦ h10GradL P.l (w_t t)) + supNormOn T (fun t ↦ h10GradL P.l (w_tt t))

theorem errorH1RegScale_ge_one (P : PorousCoefficients) {T : ℝ} (hT : 0 ≤ T)
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt) :
    1 ≤ errorH1RegScale P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt := by
  have hnn (f : ℝ → BeamH10 P.l) (hc : ContinuousOn f (Icc 0 T)) :
      0 ≤ supNormOn T (fun t ↦ h10GradL P.l (f t)) :=
    supNormOn_nonneg hT ((h10GradL P.l).continuous.comp_continuousOn hc)
  rw [errorH1RegScale]
  linarith [hnn u hreg.cont_u, hnn u_t hreg.cont_ut, hnn u_tt hreg.cont_utt,
    hnn u_ttt hreg.cont_uttt, hnn φ hreg.cont_φ, hnn φ_t hreg.cont_φt, hnn φ_tt hreg.cont_φtt,
    hnn w hreg.cont_w, hnn w_t hreg.cont_wt, hnn w_tt hreg.cont_wtt]

private lemma grad_le_errorH1RegScale (P : PorousCoefficients) {T : ℝ} (hT : 0 ≤ T)
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    let M := errorH1RegScale P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt
    ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
    ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
    ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
    ‖h10GradL P.l (w_tt t)‖ ≤ M := by
  have hle (f : ℝ → BeamH10 P.l) (hc : ContinuousOn f (Icc 0 T)) :
      ‖h10GradL P.l (f t)‖ ≤ supNormOn T (fun s ↦ h10GradL P.l (f s)) :=
    norm_le_supNormOn ((h10GradL P.l).continuous.comp_continuousOn hc) ht
  have hnn (f : ℝ → BeamH10 P.l) (hc : ContinuousOn f (Icc 0 T)) :
      0 ≤ supNormOn T (fun s ↦ h10GradL P.l (f s)) :=
    supNormOn_nonneg hT ((h10GradL P.l).continuous.comp_continuousOn hc)
  have hu := hle u hreg.cont_u; have hut := hle u_t hreg.cont_ut
  have hutt := hle u_tt hreg.cont_utt; have huttt := hle u_ttt hreg.cont_uttt
  have hφ := hle φ hreg.cont_φ; have hφt := hle φ_t hreg.cont_φt
  have hφtt := hle φ_tt hreg.cont_φtt; have hw := hle w hreg.cont_w
  have hwt := hle w_t hreg.cont_wt; have hwtt := hle w_tt hreg.cont_wtt
  have nu := hnn u hreg.cont_u; have nut := hnn u_t hreg.cont_ut
  have nutt := hnn u_tt hreg.cont_utt; have nuttt := hnn u_ttt hreg.cont_uttt
  have nφ := hnn φ hreg.cont_φ; have nφt := hnn φ_t hreg.cont_φt
  have nφtt := hnn φ_tt hreg.cont_φtt; have nw := hnn w hreg.cont_w
  have nwt := hnn w_t hreg.cont_wt; have nwtt := hnn w_tt hreg.cont_wtt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [errorH1RegScale] <;> linarith

private lemma sub_ritz_smul_norm_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {c M : ℝ} (hc : 0 < c) {x : BeamH10 P.l} (hx : ‖h10GradL P.l x‖ ≤ M) :
    ‖c • h10ValL P.l (x - ritzProjL P hs x)‖ ≤ c * (meshStep P s * M) := by
  rw [norm_smul, Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left ((norm_h10Val_sub_ritzProjL_le P hs x).trans
    (mul_le_mul_of_nonneg_left hx (meshStep_nonneg P s))) hc.le

private lemma eq3ValResidual_norm_le (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt M : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T) (hn1 : 1 ≤ n) (hnN : n ≤ N)
    {w w_t w_tt : ℝ → BeamH10 P.l} (hw : HasTimeDerivOn T w w_t) (hwt : HasTimeDerivOn T w_t w_tt)
    (hwM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (w t)‖ ≤ M)
    (hwtM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (w_t t)‖ ≤ M)
    (hwttM : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (w_tt t)‖ ≤ M) :
    ‖eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n‖ ≤
      P.α * (P.l * M * Δt + meshStep P s * M) + P.k * (meshStep P s * M) := by
  set tn := timeGrid Δt n; set tp := timeGrid Δt (n - 1)
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have htp := timeGrid_mem_Icc hΔt hNT (by omega : n - 1 ≤ N)
  have hdt := timeGrid_sub_pred Δt hn1
  have hsplit : h10ValL P.l (w_t tn) - h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn))
        (ritzProjL P hs (w tp))) =
      (h10ValL P.l (w_t tn) - backwardDiff Δt (h10ValL P.l (w tn)) (h10ValL P.l (w tp))) +
        backwardDiff Δt (h10ValL P.l (w tn - ritzProjL P hs (w tn)))
          (h10ValL P.l (w tp - ritzProjL P hs (w tp))) := by
    rw [map_backwardDiff, backwardDiff_def, backwardDiff_def, backwardDiff_def]
    simp only [map_sub, smul_sub]; abel
  have hwt_tr := norm_sub_backwardDiff_le hΔt hdt htp htn
    (hasTimeDerivOn_clm hw (h10ValL P.l)) (hasTimeDerivOn_clm hwt (h10ValL P.l)) fun t ht ↦
      (norm_h10Val_le_mul_grad P (w_tt t)).trans (mul_le_mul_of_nonneg_left (hwttM t ht) P.l_pos.le)
  have hwt_sp := norm_sub_ritzProjL_bd_le P hs hΔt hdt htp htn hw hwtM
  have hw_sp : ‖h10ValL P.l (w tn - ritzProjL P hs (w tn))‖ ≤ meshStep P s * M :=
    (norm_h10Val_sub_ritzProjL_le P hs _).trans
      (mul_le_mul_of_nonneg_left (hwM tn htn) (meshStep_nonneg P s))
  rw [eq3ValResidual_def]
  calc ‖P.α • (h10ValL P.l (w_t tn) -
          h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp)))) +
        P.k • h10ValL P.l (w tn - ritzProjL P hs (w tn))‖
      ≤ P.α * ‖h10ValL P.l (w_t tn) -
          h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp)))‖ +
        P.k * ‖h10ValL P.l (w tn - ritzProjL P hs (w tn))‖ := by
        simpa only [norm_smul, Real.norm_of_nonneg P.α_pos.le, Real.norm_of_nonneg P.k_pos.le]
          using norm_add_le
            (P.α • (h10ValL P.l (w_t tn) -
              h10ValL P.l (backwardDiff Δt (ritzProjL P hs (w tn)) (ritzProjL P hs (w tp)))))
            (P.k • h10ValL P.l (w tn - ritzProjL P hs (w tn)))
    _ ≤ P.α * (P.l * M * Δt + meshStep P s * M) + P.k * (meshStep P s * M) := by
        rw [hsplit]
        exact add_le_add (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans
          (add_le_add hwt_tr hwt_sp)) P.α_pos.le) (mul_le_mul_of_nonneg_left hw_sp P.k_pos.le)

private lemma sum_sq_K_bound {a b h M Δt c₁ c₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : a ≤ c₁ * (h * M)) (h2 : b ≤ c₂ * (M * Δt)) :
    (a + b) ^ 2 ≤ 2 * (c₁ ^ 2 + c₂ ^ 2) * (M ^ 2 * (h ^ 2 + Δt ^ 2)) := by
  have hsq1 : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by nlinarith only [sq_nonneg (a - b)]
  have ha2 : a ^ 2 ≤ c₁ ^ 2 * (h * M) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ ha h1 2
  have hb2 : b ^ 2 ≤ c₂ ^ 2 * (M * Δt) ^ 2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hb h2 2
  nlinarith only [hsq1, ha2, hb2, sq_nonneg c₁, sq_nonneg c₂, sq_nonneg (h - Δt), sq_nonneg M,
    sq_nonneg h, sq_nonneg Δt]

/-! ### Abstract-scale `step_nonSBP_bound` and `sbp_sequences_bounds` -/

private lemma mul_K2 {K a b : ℝ} (hK0 : 0 ≤ K) (_ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ K)
    (hb : b ≤ K) : a * b ≤ K ^ 2 :=
  (mul_le_mul ha hb hb0 hK0).trans_eq (sq K).symm

private lemma mul_K3 {K a b c : ℝ} (hK0 : 0 ≤ K) (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (hc0 : 0 ≤ c)
    (ha : a ≤ K) (hb : b ≤ K) (hc : c ≤ K) : a * b * c ≤ K ^ 3 :=
  (mul_le_mul (mul_K2 hK0 ha0 hb0 ha hb) hc hc0 (by positivity)).trans_eq (by ring)

private lemma backwardDiff_sub_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (Δt : ℝ) (a₁ a₀ b₁ b₀ c₁ c₀ : E) :
    backwardDiff Δt (a₁ - b₁ - c₁) (a₀ - b₀ - c₀) =
      backwardDiff Δt a₁ a₀ - backwardDiff Δt b₁ b₀ - backwardDiff Δt c₁ c₀ := by
  simp only [backwardDiff_def, ← smul_sub]; congr 1; abel

private lemma ht4_real_aux {J ρ b K h M Δt S0 : ℝ} (hJ : 0 < J) (hρ : 0 < ρ) (hb : 0 < b)
    (hK1 : 1 ≤ K) (hh2 : (h * M) ^ 2 ≤ S0) (hd2 : (M * Δt) ^ 2 ≤ S0)
    (hJK : J ≤ K) (hρK : ρ ≤ K) (hbK : b ≤ K) (hbKi : b⁻¹ ≤ K) (hρKi : ρ⁻¹ ≤ K) :
    (1 / (4 * (J * ρ / b))) *
        (2 * ((J / b * ρ) ^ 2 * (h * M) ^ 2) + 2 * (J ^ 2 * (M * Δt) ^ 2)) ≤
      K ^ 5 * S0 := by
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hS0 : 0 ≤ S0 := (sq_nonneg _).trans hh2
  have hb1 := mul_K3 hK0 hJ.le hρ.le (inv_nonneg.mpr hb.le) hJK hρK hbKi
  have hb2 := mul_K3 hK0 hJ.le hb.le (inv_nonneg.mpr hρ.le) hJK hbK hρKi
  have hs1 : (1 / (4 * (J * ρ / b))) * (2 * (J / b * ρ) ^ 2) = (1 / 2 : ℝ) * (J * ρ * b⁻¹) := by
    field_simp [hJ.ne', hρ.ne', hb.ne']; norm_num
  have hs2 : (1 / (4 * (J * ρ / b))) * (2 * J ^ 2) = (1 / 2 : ℝ) * (J * b * ρ⁻¹) := by
    field_simp [hJ.ne', hρ.ne', hb.ne']; norm_num
  have heq : (1 / (4 * (J * ρ / b))) *
      (2 * ((J / b * ρ) ^ 2 * (h * M) ^ 2) + 2 * (J ^ 2 * (M * Δt) ^ 2)) =
      (1 / 2 : ℝ) * (J * ρ * b⁻¹) * (h * M) ^ 2 + (1 / 2 : ℝ) * (J * b * ρ⁻¹) * (M * Δt) ^ 2 := by
    rw [← hs1, ← hs2]; ring
  rw [heq]
  have h1 : (1 / 2 : ℝ) * (J * ρ * b⁻¹) * (h * M) ^ 2 ≤ (1 / 2 : ℝ) * K ^ 3 * S0 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb1 (by norm_num)) hh2 (sq_nonneg _) (by positivity)
  have h2 : (1 / 2 : ℝ) * (J * b * ρ⁻¹) * (M * Δt) ^ 2 ≤ (1 / 2 : ℝ) * K ^ 3 * S0 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hb2 (by norm_num)) hd2 (sq_nonneg _) (by positivity)
  have hk35 : K ^ 3 ≤ K ^ 5 := pow_le_pow_right₀ hK1 (by omega)
  linarith only [h1, h2, mul_le_mul_of_nonneg_right hk35 hS0]

private lemma young_K_partA (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hKB : CoeffScaleBound P K) (hM1 : 1 ≤ M)
    (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) (E₁ : DiscreteState P hs) :
    let τ_u := ritzTruncError P hs Δt u u_t n; let τ_ut := ritzTruncError P hs Δt u_t u_tt n
    let τ_φ := ritzTruncError P hs Δt φ φ_t n
    let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
    let η₁ := eq1ValResidual P hs u_tt tn; let η₀ := eq1ValResidual P hs u_tt tp
    let g₁ := eq1GradResidual P hs φ tn
    ⟪η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l), h10ValL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪g₁, h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.μ • h10GradL P.l (τ_u : BeamH10 P.l) + P.b • h10ValL P.l (τ_φ : BeamH10 P.l),
        h10GradL P.l (E₁.1 : BeamH10 P.l)⟫_ℝ +
      ⟪(P.J / P.b) • backwardDiff Δt η₁ η₀ + P.J • h10GradL P.l (τ_φ : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.1 : BeamH10 P.l)⟫_ℝ ≤
      4 * K ^ 5 * S0 + P.ρ * ‖h10ValL P.l (E₁.2.1 : BeamH10 P.l)‖ ^ 2 +
        (P.J * P.μ / P.b / 2) * ‖h10GradL P.l (E₁.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.μ * ‖h10GradL P.l (E₁.1 : BeamH10 P.l)‖ ^ 2 +
        (P.J * P.ρ / P.b) * ‖h10ValL P.l (E₁.2.2.1 : BeamH10 P.l)‖ ^ 2 := by
  intro τ_u τ_ut τ_φ tn tp η₁ η₀ g₁
  set h := meshStep P s
  have hK1 : 1 ≤ K := by linarith only [hKB.ge15]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hK_pow (n₁ n₂ : ℕ) (hle : n₁ ≤ n₂) : K ^ n₁ ≤ K ^ n₂ := pow_le_pow_right₀ hK1 hle
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have htp := timeGrid_mem_Icc hΔt hNT (by omega : n - 1 ≤ N)
  have hdt := timeGrid_sub_pred Δt hn1
  have hS0 : 0 ≤ S0 := by rw [hS0_eq]; positivity
  have hhm : 0 ≤ h * M := mul_nonneg (meshStep_nonneg P s) (by linarith only [hM1])
  have hdm : 0 ≤ M * Δt := mul_nonneg (by linarith only [hM1]) hΔt.le
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  have hd2 : (M * Δt) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg h, sq_nonneg M]
  have hτ_u_g := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_u hreg.deriv_ut
    fun t ht ↦ (hM_bd t ht).2.2.1
  have hτ_ut_v := norm_ritzTrunc_val_le P hs hΔt hNT hn1 hnN hreg.deriv_ut hreg.deriv_utt
    fun t ht ↦ (hM_bd t ht).2.2.2.1
  have hτ_φ_g := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_φ hreg.deriv_φt
    fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.1
  have hτ_φ_v := norm_ritzTrunc_val_le P hs hΔt hNT hn1 hnN hreg.deriv_φ hreg.deriv_φt
    fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.1
  have hη₁ : ‖η₁‖ ≤ P.ρ * (h * M) := sub_ritz_smul_norm_le P hs P.ρ_pos (hM_bd _ htn).2.2.1
  have hg₁ : ‖g₁‖ ≤ P.b * (h * M) := sub_ritz_smul_norm_le P hs P.b_pos (hM_bd _ htn).2.2.2.2.1
  have hdη : ‖backwardDiff Δt η₁ η₀‖ ≤ P.ρ * (h * M) := by
    dsimp only [η₁, η₀]; rw [eq1ValResidual_def, eq1ValResidual_def]
    have hsm := smul_backwardDiff_smul Δt (1 : ℝ) P.ρ
      (h10ValL P.l (u_tt tn - ritzProjL P hs (u_tt tn)))
      (h10ValL P.l (u_tt tp - ritzProjL P hs (u_tt tp)))
    rw [one_smul, one_mul] at hsm; rw [hsm, norm_smul, Real.norm_of_nonneg P.ρ_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_ritzProjL_bd_le P hs hΔt hdt htp htn hreg.deriv_utt
      fun t ht ↦ (hM_bd t ht).2.2.2.1) P.ρ_pos.le
  have h1 := inner_le_young (η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l))
    (h10ValL P.l (E₁.2.1 : BeamH10 P.l)) P.ρ_pos
  have h2 := inner_le_young g₁ (h10GradL P.l (E₁.2.1 : BeamH10 P.l))
    (show 0 < (P.J * P.μ / P.b) / 2 by
      have := P.J_pos; have := P.μ_pos; have := P.b_pos; positivity)
  have h3 := inner_le_young (P.μ • h10GradL P.l (τ_u : BeamH10 P.l) +
    P.b • h10ValL P.l (τ_φ : BeamH10 P.l)) (h10GradL P.l (E₁.1 : BeamH10 P.l)) P.μ_pos
  have h4 := inner_le_young ((P.J / P.b) • backwardDiff Δt η₁ η₀ +
    P.J • h10GradL P.l (τ_φ : BeamH10 P.l)) (h10ValL P.l (E₁.2.2.1 : BeamH10 P.l))
    (show 0 < P.J * P.ρ / P.b by have := P.J_pos; have := P.ρ_pos; have := P.b_pos; positivity)
  have ht1 : (1 / (4 * P.ρ)) * ‖η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l)‖ ^ 2 ≤ K ^ 5 * S0 := by
    have hm : ‖P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l)‖ ≤ K ^ 2 * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg P.ρ_pos.le]
      have h1' := mul_K2 hK0 P.ρ_pos.le P.l_pos.le hKB.hρ hKB.hl
      exact (mul_le_mul_of_nonneg_left hτ_ut_v P.ρ_pos.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right h1' hdm))
    have hsk := sum_sq_K_bound (norm_nonneg _) (norm_nonneg _)
      (hη₁.trans (mul_le_mul_of_nonneg_right hKB.hρ hhm)) hm
    have hn : ‖η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l)‖ ^ 2 ≤ 2 * (K ^ 2 + K ^ 4) * S0 := by
      have hsq := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le η₁ (P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l))) 2
      have hk4 : (K ^ 2) ^ 2 = K ^ 4 := by ring
      rw [← hS0_eq] at hsk; linarith only [hsk, hsq, hk4]
    have hc : 1 / (4 * P.ρ) ≤ K / 4 := by rw [one_div, mul_inv]; linarith only [hKB.hρi]
    have hp : (K / 4) * (2 * (K ^ 2 + K ^ 4)) ≤ K ^ 5 := by
      have hk24 := hK_pow 2 4 (by omega)
      have h0 : 2 * (K ^ 2 + K ^ 4) ≤ 4 * K ^ 4 := by linarith only [hk24]
      exact (mul_le_mul_of_nonneg_left h0 (by positivity)).trans_eq (by ring)
    exact (mul_le_mul hc hn (sq_nonneg _) (by positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hp hS0))
  have ht2 : (1 / (4 * ((P.J * P.μ / P.b) / 2))) * ‖g₁‖ ^ 2 ≤ K ^ 5 * S0 := by
    have hc : 1 / (4 * ((P.J * P.μ / P.b) / 2)) = (1 / 2 : ℝ) * (P.b * P.J⁻¹ * P.μ⁻¹) := by
      have := P.J_pos.ne'; have := P.μ_pos.ne'; have := P.b_pos.ne'; field_simp; norm_num
    have hK3 := mul_K3 hK0 P.b_pos.le (inv_nonneg.mpr P.J_pos.le) (inv_nonneg.mpr P.μ_pos.le)
      hKB.hb hKB.hJi hKB.hμi
    have hn : ‖g₁‖ ^ 2 ≤ K ^ 2 * S0 := by
      calc ‖g₁‖ ^ 2 ≤ (K * (h * M)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hg₁.trans (mul_le_mul_of_nonneg_right hKB.hb hhm)) 2
        _ ≤ K ^ 2 * S0 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh2 (sq_nonneg K)
    rw [hc]
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hK3 (by norm_num : (0 : ℝ) ≤ 1 / 2)) hn
      (sq_nonneg _) (by positivity)
    have hk5 : (1 / 2 : ℝ) * K ^ 5 * S0 ≤ K ^ 5 * S0 :=
      mul_le_mul_of_nonneg_right (by linarith only [pow_nonneg hK0 5]) hS0
    exact hm.trans ((le_of_eq (by ring)).trans hk5)
  have ht3 : (1 / (4 * P.μ)) * ‖P.μ • h10GradL P.l (τ_u : BeamH10 P.l) +
      P.b • h10ValL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤ K ^ 5 * S0 := by
    have h1' : ‖P.μ • h10GradL P.l (τ_u : BeamH10 P.l)‖ ≤ K ^ 2 * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg P.μ_pos.le]
      exact (mul_le_mul_of_nonneg_left hτ_u_g P.μ_pos.le).trans
        (mul_le_mul_of_nonneg_right (hKB.hμ.trans (by nlinarith only [hK1])) hdm)
    have h2' : ‖P.b • h10ValL P.l (τ_φ : BeamH10 P.l)‖ ≤ K ^ 2 * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg P.b_pos.le]
      have hbl := mul_K2 hK0 P.b_pos.le P.l_pos.le hKB.hb hKB.hl
      exact (mul_le_mul_of_nonneg_left hτ_φ_v P.b_pos.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hbl hdm))
    have hn : ‖P.μ • h10GradL P.l (τ_u : BeamH10 P.l) +
        P.b • h10ValL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤ 4 * K ^ 4 * S0 := by
      have hs' := (norm_add_le _ _).trans (add_le_add h1' h2')
      calc _ ≤ (2 * K ^ 2 * (M * Δt)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hs'.trans_eq (by ring)) 2
        _ = 4 * K ^ 4 * (M * Δt) ^ 2 := by ring
        _ ≤ 4 * K ^ 4 * S0 := mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hc : 1 / (4 * P.μ) ≤ K / 4 := by rw [one_div, mul_inv]; linarith only [hKB.hμi]
    calc _ ≤ (K / 4) * (4 * K ^ 4 * S0) := mul_le_mul hc hn (sq_nonneg _) (by positivity)
      _ = K ^ 5 * S0 := by ring
  have ht4 : (1 / (4 * (P.J * P.ρ / P.b))) * ‖(P.J / P.b) • backwardDiff Δt η₁ η₀ +
      P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤ K ^ 5 * S0 := by
    have hJ := P.J_pos; have hρ := P.ρ_pos; have hb := P.b_pos
    have hx4 : ‖(P.J / P.b) • backwardDiff Δt η₁ η₀‖ ≤ (P.J / P.b * P.ρ) * (h * M) := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hJ.le hb.le)]
      exact (mul_le_mul_of_nonneg_left hdη (div_nonneg hJ.le hb.le)).trans_eq (by ring)
    have hy4 : ‖P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖ ≤ P.J * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg hJ.le]; exact mul_le_mul_of_nonneg_left hτ_φ_g hJ.le
    have hsq : ‖(P.J / P.b) • backwardDiff Δt η₁ η₀ + P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤
        2 * ((P.J / P.b * P.ρ) ^ 2 * (h * M) ^ 2) + 2 * (P.J ^ 2 * (M * Δt) ^ 2) := by
      have ha1 := pow_le_pow_left₀ (norm_nonneg _)
        (norm_add_le ((P.J / P.b) • backwardDiff Δt η₁ η₀)
          (P.J • h10GradL P.l (τ_φ : BeamH10 P.l))) 2
      have ha2 : (‖(P.J / P.b) • backwardDiff Δt η₁ η₀‖ +
            ‖P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖) ^ 2 ≤
          2 * ‖(P.J / P.b) • backwardDiff Δt η₁ η₀‖ ^ 2 +
            2 * ‖P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 := by
        nlinarith only [sq_nonneg (‖(P.J / P.b) • backwardDiff Δt η₁ η₀‖ -
          ‖P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖)]
      have hx2 : ‖(P.J / P.b) • backwardDiff Δt η₁ η₀‖ ^ 2 ≤
          (P.J / P.b * P.ρ) ^ 2 * (h * M) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hx4 2
      have hy2 : ‖P.J • h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤ P.J ^ 2 * (M * Δt) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hy4 2
      linarith only [ha1, ha2, hx2, hy2]
    exact (mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / (4 * (P.J * P.ρ / P.b)))).trans
      (ht4_real_aux hJ hρ hb hK1 hh2 hd2 hKB.hJ hKB.hρ hKB.hb hKB.hbi hKB.hρi)
  have h1' := h1.trans (add_le_add ht1 le_rfl)
  have h2' := h2.trans (add_le_add ht2 le_rfl)
  have h3' := h3.trans (add_le_add ht3 le_rfl)
  have h4' := h4.trans (add_le_add ht4 le_rfl)
  exact (add_le_add (add_le_add (add_le_add h1' h2') h3') h4').trans_eq (by ring)

private lemma young_K_partB (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N n : ℕ} (_hT : 0 < T) (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hKB : CoeffScaleBound P K) (hM1 : 1 ≤ M)
    (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) (E₁ : DiscreteState P hs) :
    let τ_u := ritzTruncError P hs Δt u u_t n; let τ_ut := ritzTruncError P hs Δt u_t u_tt n
    let τ_φ := ritzTruncError P hs Δt φ φ_t n
    let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
    let g₁ := eq1GradResidual P hs φ tn; let g₀ := eq1GradResidual P hs φ tp
    let Hg := eq2GradResidual P hs u u_tt w tn; let Hv := eq2ValResidual P hs φ tn
    (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_ut : BeamH10 P.l), h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      P.δ * ⟪h10GradL P.l (τ_φ : BeamH10 P.l), h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) + P.b • h10GradL P.l (τ_u : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n,
        h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ⟪eq3GradResidual P hs φ_t tn, h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ((P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        ⟪Hg, h10GradL P.l (τ_φ : BeamH10 P.l)⟫_ℝ - ⟪Hv, h10ValL P.l (τ_φ : BeamH10 P.l)⟫_ℝ) ≤
      11 * K ^ 5 * S0 + (P.J * P.μ / P.b / 2) * ‖h10GradL P.l (E₁.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.δ * ‖h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.ξ * ‖h10ValL P.l (E₁.2.2.2.1 : BeamH10 P.l)‖ ^ 2 +
        P.α * ‖h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)‖ ^ 2 +
        P.κ * ‖h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by
  intro τ_u τ_ut τ_φ tn tp g₁ g₀ Hg Hv
  set h := meshStep P s
  have hK1 : 1 ≤ K := by linarith only [hKB.ge15]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hK_pow (n₁ n₂ : ℕ) (hle : n₁ ≤ n₂) : K ^ n₁ ≤ K ^ n₂ := pow_le_pow_right₀ hK1 hle
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have htp := timeGrid_mem_Icc hΔt hNT (by omega : n - 1 ≤ N)
  have hdt := timeGrid_sub_pred Δt hn1
  have hS0 : 0 ≤ S0 := by rw [hS0_eq]; positivity
  have hhm : 0 ≤ h * M := mul_nonneg (meshStep_nonneg P s) (by linarith only [hM1])
  have hdm : 0 ≤ M * Δt := mul_nonneg (by linarith only [hM1]) hΔt.le
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  have hd2 : (M * Δt) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg h, sq_nonneg M]
  have hhd : (h * M) * (M * Δt) ≤ S0 := by
    rw [hS0_eq]; nlinarith only [sq_nonneg (h - Δt), sq_nonneg M]
  have hτ_u_g := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_u hreg.deriv_ut
    fun t ht ↦ (hM_bd t ht).2.2.1
  have hτ_ut_g := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_ut hreg.deriv_utt
    fun t ht ↦ (hM_bd t ht).2.2.2.1
  have hτ_φ_g := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_φ hreg.deriv_φt
    fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.1
  have hτ_φ_v := norm_ritzTrunc_val_le P hs hΔt hNT hn1 hnN hreg.deriv_φ hreg.deriv_φt
    fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.1
  have hdg : ‖backwardDiff Δt g₁ g₀‖ ≤ P.b * (h * M) := by
    dsimp only [g₁, g₀]; rw [eq1GradResidual_def, eq1GradResidual_def]
    have hsm := smul_backwardDiff_smul Δt (1 : ℝ) P.b
      (h10ValL P.l (φ tn - ritzProjL P hs (φ tn)))
      (h10ValL P.l (φ tp - ritzProjL P hs (φ tp)))
    rw [one_smul, one_mul] at hsm; rw [hsm, norm_smul, Real.norm_of_nonneg P.b_pos.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_ritzProjL_bd_le P hs hΔt hdt htp htn hreg.deriv_φ
      fun t ht ↦ (hM_bd t ht).2.2.2.2.2.1) P.b_pos.le
  have hHg : ‖Hg‖ ≤ (P.J + P.b + P.d) * (h * M) := by
    have hb1 := sub_ritz_smul_norm_le P hs P.J_pos (hM_bd _ htn).2.2.1
    have hb2 := sub_ritz_smul_norm_le P hs P.b_pos (hM_bd _ htn).1
    have hb3 := sub_ritz_smul_norm_le P hs P.d_pos (hM_bd _ htn).2.2.2.2.2.2.2.1
    dsimp only [Hg]; rw [eq2GradResidual_def]
    have hs1 := norm_sub_le (P.J • h10ValL P.l (u_tt tn - ritzProjL P hs (u_tt tn)) -
        P.b • h10ValL P.l (u tn - ritzProjL P hs (u tn)))
      (P.d • h10ValL P.l (w tn - ritzProjL P hs (w tn)))
    have hs2 := norm_sub_le (P.J • h10ValL P.l (u_tt tn - ritzProjL P hs (u_tt tn)))
      (P.b • h10ValL P.l (u tn - ritzProjL P hs (u tn)))
    linarith only [hs1, hs2, hb1, hb2, hb3]
  have hHv : ‖Hv‖ ≤ P.ξ * (h * M) := sub_ritz_smul_norm_le P hs P.ξ_pos (hM_bd _ htn).2.2.2.2.1
  have hη₃ := eq3ValResidual_norm_le P hs hΔt hNT hn1 hnN hreg.deriv_w hreg.deriv_wt
    (fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.2.1) (fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.2.2.1)
    fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.2.2.2
  have hg₃ : ‖eq3GradResidual P hs φ_t tn‖ ≤ P.d * (h * M) := by
    rw [eq3GradResidual_def, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos P.d_pos]
    exact mul_le_mul_of_nonneg_left ((norm_h10Val_sub_ritzProjL_le P hs _).trans
      (mul_le_mul_of_nonneg_left (hM_bd _ htn).2.2.2.2.2.1 (meshStep_nonneg P s))) P.d_pos.le
  have h5 := mul_le_mul_of_nonneg_left (inner_le_young (h10GradL P.l (τ_ut : BeamH10 P.l))
    (h10GradL P.l (E₁.2.1 : BeamH10 P.l)) (by norm_num : (0 : ℝ) < 1 / 2))
    (show 0 ≤ P.J * P.μ / P.b by have := P.J_pos; have := P.μ_pos; have := P.b_pos; positivity)
  have h6 := mul_le_mul_of_nonneg_left (inner_le_young (h10GradL P.l (τ_φ : BeamH10 P.l))
    (h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)) zero_lt_one) P.δ_pos.le
  have h7 := inner_le_young (P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) +
    P.b • h10GradL P.l (τ_u : BeamH10 P.l)) (h10ValL P.l (E₁.2.2.2.1 : BeamH10 P.l)) P.ξ_pos
  have h8 := inner_le_young (eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n)
    (h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)) P.α_pos
  have h9 := inner_le_young (eq3GradResidual P hs φ_t tn)
    (h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)) P.κ_pos
  have hK3_Jμb : P.J * P.μ / P.b ≤ K ^ 3 := by
    rw [div_eq_mul_inv]
    exact mul_K3 hK0 P.J_pos.le P.μ_pos.le (inv_nonneg.mpr P.b_pos.le) hKB.hJ hKB.hμ hKB.hbi
  have ht5 : (P.J * P.μ / P.b) * ((1 / (4 * (1 / 2 : ℝ))) *
      ‖h10GradL P.l (τ_ut : BeamH10 P.l)‖ ^ 2) ≤ K ^ 5 * S0 := by
    have h1' : ‖h10GradL P.l (τ_ut : BeamH10 P.l)‖ ^ 2 ≤ S0 :=
      (pow_le_pow_left₀ (norm_nonneg _) hτ_ut_g 2).trans hd2
    have hm : (P.J * P.μ / P.b) * ((1 / (4 * (1 / 2 : ℝ))) *
          ‖h10GradL P.l (τ_ut : BeamH10 P.l)‖ ^ 2) ≤ K ^ 3 * ((1 / 2 : ℝ) * S0) := by
      rw [show (1 / (4 * (1 / 2 : ℝ))) = (1 / 2 : ℝ) by norm_num]
      exact mul_le_mul hK3_Jμb (mul_le_mul_of_nonneg_left h1' (by norm_num))
        (by positivity) (by positivity)
    have : (1 / 2 : ℝ) * K ^ 3 ≤ K ^ 5 := by linarith only [hK_pow 3 5 (by omega), pow_nonneg hK0 3]
    exact hm.trans ((mul_le_mul_of_nonneg_right this hS0).trans_eq' (by ring))
  have ht6 : P.δ * ((1 / (4 * 1 : ℝ)) * ‖h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2) ≤ K ^ 5 * S0 := by
    have h1' : ‖h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2 ≤ S0 :=
      (pow_le_pow_left₀ (norm_nonneg _) hτ_φ_g 2).trans hd2
    have hm : P.δ * ((1 / (4 * 1 : ℝ)) * ‖h10GradL P.l (τ_φ : BeamH10 P.l)‖ ^ 2) ≤
        K * ((1 / 4 : ℝ) * S0) := by
      rw [show (1 / (4 * 1 : ℝ)) = (1 / 4 : ℝ) by norm_num]
      exact mul_le_mul hKB.hδ (mul_le_mul_of_nonneg_left h1' (by norm_num))
        (by positivity) (by positivity)
    have : (1 / 4 : ℝ) * K ≤ K ^ 5 := by linarith only [hK_pow 1 5 (by omega), hK0]
    exact hm.trans ((mul_le_mul_of_nonneg_right this hS0).trans_eq' (by ring))
  have ht7 : (1 / (4 * P.ξ)) * ‖P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) +
      P.b • h10GradL P.l (τ_u : BeamH10 P.l)‖ ^ 2 ≤ K ^ 5 * S0 := by
    have h1' : ‖P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l)‖ ≤ K ^ 2 * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg P.ξ_pos.le]
      have hξl := mul_K2 hK0 P.ξ_pos.le P.l_pos.le hKB.hξ hKB.hl
      exact (mul_le_mul_of_nonneg_left hτ_φ_v P.ξ_pos.le).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hξl hdm))
    have h2' : ‖P.b • h10GradL P.l (τ_u : BeamH10 P.l)‖ ≤ K ^ 2 * (M * Δt) := by
      rw [norm_smul, Real.norm_of_nonneg P.b_pos.le]
      exact (mul_le_mul_of_nonneg_left hτ_u_g P.b_pos.le).trans
        (mul_le_mul_of_nonneg_right (hKB.hb.trans (by nlinarith only [hK1])) hdm)
    have hn : ‖P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) +
        P.b • h10GradL P.l (τ_u : BeamH10 P.l)‖ ^ 2 ≤ 4 * K ^ 4 * S0 := by
      have hs' := (norm_add_le _ _).trans (add_le_add h1' h2')
      calc _ ≤ (2 * K ^ 2 * (M * Δt)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (hs'.trans_eq (by ring)) 2
        _ = 4 * K ^ 4 * (M * Δt) ^ 2 := by ring
        _ ≤ 4 * K ^ 4 * S0 := mul_le_mul_of_nonneg_left hd2 (by positivity)
    have hc : 1 / (4 * P.ξ) ≤ K / 4 := by rw [one_div, mul_inv]; linarith only [hKB.hξi]
    calc _ ≤ (K / 4) * (4 * K ^ 4 * S0) := mul_le_mul hc hn (sq_nonneg _) (by positivity)
      _ = K ^ 5 * S0 := by ring
  have ht8 : (1 / (4 * P.α)) *
      ‖eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n‖ ^ 2 ≤ K ^ 5 * S0 := by
    have hαl := mul_K2 hK0 P.α_pos.le P.l_pos.le hKB.hα hKB.hl
    have hαk : P.α + P.k ≤ 2 * K := by linarith only [hKB.hα, hKB.hk]
    have hle1 : ‖eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n‖ ≤
        (2 * K) * (h * M) + K ^ 2 * (M * Δt) := by
      have heq : P.α * (P.l * M * Δt + h * M) + P.k * (h * M) =
          (P.α + P.k) * (h * M) + (P.α * P.l) * (M * Δt) := by ring
      exact hη₃.trans (heq ▸ add_le_add (mul_le_mul_of_nonneg_right hαk hhm)
        (mul_le_mul_of_nonneg_right hαl hdm))
    have hn : ‖eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n‖ ^ 2 ≤
        (2 * K ^ 4 + 8 * K ^ 2) * S0 := by
      have hsq1 := pow_le_pow_left₀ (norm_nonneg _) hle1 2
      have hsq2 : ((2 * K) * (h * M) + K ^ 2 * (M * Δt)) ^ 2 ≤
          8 * K ^ 2 * (h * M) ^ 2 + 2 * K ^ 4 * (M * Δt) ^ 2 := by
        nlinarith only [sq_nonneg ((2 * K) * (h * M) - K ^ 2 * (M * Δt))]
      have h1' :=
        mul_le_mul_of_nonneg_left hh2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 8) (sq_nonneg K))
      have h2' :=
        mul_le_mul_of_nonneg_left hd2 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (pow_nonneg hK0 4))
      linarith only [hsq1, hsq2, h1', h2']
    have hc : 1 / (4 * P.α) ≤ K / 4 := by rw [one_div, mul_inv]; linarith only [hKB.hαi]
    have hp : (K / 4) * (2 * K ^ 4 + 8 * K ^ 2) ≤ K ^ 5 := by
      have hk24 := hK_pow 2 4 (by omega)
      have h0 : 2 * K ^ 4 + 8 * K ^ 2 ≤ 4 * K ^ 4 := by
        have h15_sq : 8 ≤ 2 * K ^ 2 := by nlinarith only [hKB.ge15, hK1]
        nlinarith only [hk24, h15_sq, sq_nonneg K]
      exact (mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ K / 4)).trans_eq (by ring)
    exact (mul_le_mul hc hn (sq_nonneg _) (by positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hp hS0))
  have ht9 : (1 / (4 * P.κ)) * ‖eq3GradResidual P hs φ_t tn‖ ^ 2 ≤ K ^ 5 * S0 := by
    have hn : ‖eq3GradResidual P hs φ_t tn‖ ^ 2 ≤ K ^ 2 * S0 := by
      have h1' := hg₃.trans (mul_le_mul_of_nonneg_right hKB.hd hhm)
      calc _ ≤ (K * (h * M)) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1' 2
        _ ≤ K ^ 2 * S0 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hh2 (sq_nonneg K)
    have hc : 1 / (4 * P.κ) ≤ K / 4 := by rw [one_div, mul_inv]; linarith only [hKB.hκi]
    have hp : (K / 4) * K ^ 2 ≤ K ^ 5 := by
      linarith only [hK_pow 3 5 (by omega), pow_nonneg hK0 3]
    exact (mul_le_mul hc hn (sq_nonneg _) (by positivity)).trans
      ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right hp hS0))
  have hq1 : (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l),
      h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ ≤ K ^ 3 * S0 := by
    have hjb : 0 ≤ P.J * P.μ / P.b := by
      have := P.J_pos; have := P.μ_pos; have := P.b_pos; positivity
    have hin : ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ ≤ S0 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hτ_u_g hτ_ut_g (norm_nonneg _) hdm).trans
        (by rw [← sq]; exact hd2))
    exact (mul_le_mul_of_nonneg_left hin hjb).trans (mul_le_mul_of_nonneg_right hK3_Jμb hS0)
  have hq2 : -(P.J / P.b) * ⟪backwardDiff Δt g₁ g₀,
      h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ ≤ K * S0 := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm (backwardDiff Δt g₁ g₀)
      (h10GradL P.l (τ_ut : BeamH10 P.l)))
    have hpr : ‖backwardDiff Δt g₁ g₀‖ * ‖h10GradL P.l (τ_ut : BeamH10 P.l)‖ ≤ P.b * S0 :=
      (mul_le_mul hdg hτ_ut_g (norm_nonneg _) (mul_nonneg P.b_pos.le hhm)).trans
        ((le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hhd P.b_pos.le))
    have hjb : 0 ≤ P.J / P.b := div_nonneg P.J_pos.le P.b_pos.le
    calc -(P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ
        = (P.J / P.b) * (-⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ) := by ring
      _ ≤ (P.J / P.b) * (P.b * S0) := mul_le_mul_of_nonneg_left (hcs.trans hpr) hjb
      _ = P.J * S0 := by rw [← mul_assoc, div_mul_cancel₀ P.J P.b_pos.ne']
      _ ≤ K * S0 := mul_le_mul_of_nonneg_right hKB.hJ hS0
  have hq3 : -⟪Hg, h10GradL P.l (τ_φ : BeamH10 P.l)⟫_ℝ ≤ 3 * K * S0 := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm Hg (h10GradL P.l (τ_φ : BeamH10 P.l)))
    have hpr := mul_le_mul hHg hτ_φ_g (norm_nonneg _)
      (by have := P.J_pos; have := P.b_pos; have := P.d_pos; positivity)
    have h3K : P.J + P.b + P.d ≤ 3 * K := by linarith only [hKB.hJ, hKB.hb, hKB.hd]
    exact hcs.trans (hpr.trans ((le_of_eq (by ring)).trans
      (mul_le_mul h3K hhd (mul_nonneg hhm hdm) (by positivity))))
  have hq4 : -⟪Hv, h10ValL P.l (τ_φ : BeamH10 P.l)⟫_ℝ ≤ K ^ 2 * S0 := by
    have hcs := (neg_le_abs _).trans (abs_real_inner_le_norm Hv (h10ValL P.l (τ_φ : BeamH10 P.l)))
    have hpr := mul_le_mul hHv hτ_φ_v (norm_nonneg _) (mul_nonneg P.ξ_pos.le hhm)
    have hξl := mul_K2 hK0 P.ξ_pos.le P.l_pos.le hKB.hξ hKB.hl
    exact hcs.trans (hpr.trans ((le_of_eq (by ring)).trans
      (mul_le_mul hξl hhd (mul_nonneg hhm hdm) (sq_nonneg K))))
  have h5' : (P.J * P.μ / P.b) *
      ⟪h10GradL P.l (τ_ut : BeamH10 P.l), h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ ≤
      K ^ 5 * S0 + (P.J * P.μ / P.b / 2) * ‖h10GradL P.l (E₁.2.1 : BeamH10 P.l)‖ ^ 2 := by
    rw [mul_add] at h5; exact h5.trans (add_le_add ht5 (le_of_eq (by ring)))
  have h6' : P.δ * ⟪h10GradL P.l (τ_φ : BeamH10 P.l),
      h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ ≤
      K ^ 5 * S0 + P.δ * ‖h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)‖ ^ 2 := by
    rw [mul_add] at h6; exact h6.trans (add_le_add ht6 (le_of_eq (by ring)))
  have h7' := h7.trans (add_le_add ht7 le_rfl)
  have h8' := h8.trans (add_le_add ht8 le_rfl)
  have h9' := h9.trans (add_le_add ht9 le_rfl)
  have hsum59 := add_le_add (add_le_add (add_le_add (add_le_add h5' h6') h7') h8') h9'
  have hq_all : ((P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l),
        h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
      (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
      ⟪Hg, h10GradL P.l (τ_φ : BeamH10 P.l)⟫_ℝ - ⟪Hv, h10ValL P.l (τ_φ : BeamH10 P.l)⟫_ℝ) ≤
      6 * K ^ 5 * S0 := by
    have hq2' : -((P.J / P.b) * ⟪backwardDiff Δt g₁ g₀,
        h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ) ≤ K * S0 := by linarith only [hq2]
    have hs := add_le_add (add_le_add (add_le_add hq1 hq2') hq3) hq4
    have hsumK : K ^ 3 + K + 3 * K + K ^ 2 ≤ 6 * K ^ 5 :=
      by linarith only [hK_pow 1 5 (by omega), hK_pow 2 5 (by omega), hK_pow 3 5 (by omega)]
    exact (le_of_eq (by ring)).trans
      ((hs.trans (le_of_eq (by ring))).trans (mul_le_mul_of_nonneg_right hsumK hS0))
  exact (add_le_add hsum59 hq_all).trans_eq (by ring)

private lemma young_K_step_core (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N n : ℕ} (hT : 0 < T) (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hKB : CoeffScaleBound P K) (hM1 : 1 ≤ M)
    (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) (E₁ : DiscreteState P hs) :
    let τ_u := ritzTruncError P hs Δt u u_t n; let τ_ut := ritzTruncError P hs Δt u_t u_tt n
    let τ_φ := ritzTruncError P hs Δt φ φ_t n
    let tn := timeGrid Δt n; let tp := timeGrid Δt (n - 1)
    let η₁ := eq1ValResidual P hs u_tt tn; let η₀ := eq1ValResidual P hs u_tt tp
    let g₁ := eq1GradResidual P hs φ tn; let g₀ := eq1GradResidual P hs φ tp
    let Hg := eq2GradResidual P hs u u_tt w tn; let Hv := eq2ValResidual P hs φ tn
    ⟪η₁ + P.ρ • h10ValL P.l (τ_ut : BeamH10 P.l), h10ValL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪g₁, h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.μ • h10GradL P.l (τ_u : BeamH10 P.l) + P.b • h10ValL P.l (τ_φ : BeamH10 P.l),
        h10GradL P.l (E₁.1 : BeamH10 P.l)⟫_ℝ +
      ⟪(P.J / P.b) • backwardDiff Δt η₁ η₀ + P.J • h10GradL P.l (τ_φ : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.1 : BeamH10 P.l)⟫_ℝ +
      (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_ut : BeamH10 P.l),
        h10GradL P.l (E₁.2.1 : BeamH10 P.l)⟫_ℝ +
      P.δ * ⟪h10GradL P.l (τ_φ : BeamH10 P.l), h10GradL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪P.ξ • h10ValL P.l (τ_φ : BeamH10 P.l) + P.b • h10GradL P.l (τ_u : BeamH10 P.l),
        h10ValL P.l (E₁.2.2.2.1 : BeamH10 P.l)⟫_ℝ +
      ⟪eq3ValResidual P hs Δt w (fun t ↦ h10ValL P.l (w_t t)) n,
        h10ValL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ⟪eq3GradResidual P hs φ_t tn, h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)⟫_ℝ +
      ((P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l (τ_ut : BeamH10 P.l)⟫_ℝ -
        ⟪Hg, h10GradL P.l (τ_φ : BeamH10 P.l)⟫_ℝ - ⟪Hv, h10ValL P.l (τ_φ : BeamH10 P.l)⟫_ℝ) ≤
      errorEnergyZ P hs E₁ + P.κ * ‖h10GradL P.l (E₁.2.2.2.2 : BeamH10 P.l)‖ ^ 2 + K ^ 6 * S0 := by
  have hA := young_K_partA P hs hΔt hNT hn1 hnN hKB hM1 hS0_eq hreg hM_bd E₁
  have hB := young_K_partB P hs hT hΔt hNT hn1 hnN hKB hM1 hS0_eq hreg hM_bd E₁
  have hS0 : 0 ≤ S0 := by rw [hS0_eq]; positivity
  have hK0 : 0 ≤ K := by linarith only [hKB.ge15]
  have h15_le : 15 * K ^ 5 * S0 ≤ K ^ 6 * S0 := by
    have : 15 * K ^ 5 ≤ K ^ 6 := by rw [pow_succ]; nlinarith only [hKB.ge15, pow_nonneg hK0 5]
    exact mul_le_mul_of_nonneg_right this hS0
  have hsum := add_le_add hA hB
  dsimp only at hsum ⊢
  rw [errorEnergyZ_def]
  linarith only [hsum, h15_le]

/-- Single-step discrete energy inequality isolating the non-SBP and SBP error terms. -/
theorem step_nonSBP_bound (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt : ℝ} {N n : ℕ} (hT : 0 < T) (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) {init : DiscreteState P hs} {seq : ℕ → DiscreteState P hs}
    (htraj : DiscreteTrajectoryNP P hs Δt N init seq)
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt) :
    let E₁ := projectedErrorState P hs Δt u u_t u_tt φ w seq n
    let E₀ := projectedErrorState P hs Δt u u_t u_tt φ w seq (n - 1)
    let M := errorH1RegScale P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt
    let dv := backwardDiff Δt (E₁.2.1 : BeamH10 P.l) (E₀.2.1 : BeamH10 P.l)
    let dq := backwardDiff Δt (E₁.2.2.2.1 : BeamH10 P.l) (E₀.2.2.2.1 : BeamH10 P.l)
    let τ_u := ritzTruncError P hs Δt u u_t n
    let g₁ := eq1GradResidual P hs φ (timeGrid Δt n)
    let g₀ := eq1GradResidual P hs φ (timeGrid Δt (n - 1))
    let Hg := eq2GradResidual P hs u u_tt w (timeGrid Δt n)
    let Hv := eq2ValResidual P hs φ (timeGrid Δt n)
    (discreteEnergy P hs E₁ - discreteEnergy P hs E₀) / Δt ≤
      errorEnergyZ P hs E₁ + errorCoeffScale P ^ 6 * M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2) -
      (P.J * P.μ / P.b) * ⟪h10GradL P.l (τ_u : BeamH10 P.l), h10GradL P.l dv⟫_ℝ +
      (P.J / P.b) * ⟪backwardDiff Δt g₁ g₀, h10GradL P.l dv⟫_ℝ +
      ⟪Hg, h10GradL P.l dq⟫_ℝ + ⟪Hv, h10ValL P.l dq⟫_ℝ := by
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have htp := timeGrid_mem_Icc hΔt hNT (by omega : n - 1 ≤ N)
  have hid := error_steps1234_identity (u := u) (u_t := u_t) (u_tt := u_tt) (φ := φ) (φ_t := φ_t)
    (w := w) (w_t := fun t ↦ h10ValL P.l (w_t t)) P hs htraj hn1 hnN
    (hreg.eq1 _ htn) (hreg.eq1 _ htp) (hreg.eq2 _ htn) (hreg.eq3 _ htn)
  have hpol := linearErrorLHS_eq_energy_diff P hs hΔt.ne'
    (projectedErrorState P hs Δt u u_t u_tt φ w seq (n - 1))
    (projectedErrorState P hs Δt u u_t u_tt φ w seq n)
  have hy := young_K_step_core P hs hT hΔt hNT hn1 hnN (coeffScaleBound_self P)
    (errorH1RegScale_ge_one P hT.le hreg) rfl hreg
    (fun t ht ↦ grad_le_errorH1RegScale P hT.le hreg (t := t) ht)
    (projectedErrorState P hs Δt u u_t u_tt φ w seq n)
  have hEd : 0 ≤ Δt * discreteEnergy P hs (backwardDiff Δt
      (projectedErrorState P hs Δt u u_t u_tt φ w seq n)
      (projectedErrorState P hs Δt u u_t u_tt φ w seq (n - 1))) :=
    mul_nonneg hΔt.le (discreteEnergy_nonneg P hs _)
  have hk : 0 ≤ P.k * ‖h10ValL P.l
      ((projectedErrorState P hs Δt u u_t u_tt φ w seq n).2.2.2.2 : BeamH10 P.l)‖ ^ 2 := by
    have := P.k_pos; positivity
  dsimp only at hid hy ⊢; rw [hpol] at hid; linarith only [hid, hy, hEd, hk]

private lemma sbp_A3_bd_core (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hKB : CoeffScaleBound P K) (hM1 : 1 ≤ M) (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) (hn1 : 1 ≤ n) (hnN : n ≤ N) :
    P.δ⁻¹ * ‖backwardDiff Δt (eq2GradResidual P hs u u_tt w (timeGrid Δt n))
      (eq2GradResidual P hs u u_tt w (timeGrid Δt (n - 1)))‖ ^ 2 ≤ 9 * K ^ 3 * S0 := by
  have hdt := timeGrid_sub_pred Δt hn1
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have htp := timeGrid_mem_Icc hΔt hNT (by omega : n - 1 ≤ N)
  set h := meshStep P s
  have hS0 : 0 ≤ S0 := by rw [hS0_eq]; positivity
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  have hsp : backwardDiff Δt (eq2GradResidual P hs u u_tt w (timeGrid Δt n))
        (eq2GradResidual P hs u u_tt w (timeGrid Δt (n - 1))) =
      backwardDiff Δt (P.J • h10ValL P.l (u_tt (timeGrid Δt n) -
          ritzProjL P hs (u_tt (timeGrid Δt n))))
        (P.J • h10ValL P.l (u_tt (timeGrid Δt (n - 1)) -
          ritzProjL P hs (u_tt (timeGrid Δt (n - 1))))) -
      backwardDiff Δt (P.b • h10ValL P.l (u (timeGrid Δt n) -
          ritzProjL P hs (u (timeGrid Δt n))))
        (P.b • h10ValL P.l (u (timeGrid Δt (n - 1)) -
          ritzProjL P hs (u (timeGrid Δt (n - 1))))) -
      backwardDiff Δt (P.d • h10ValL P.l (w (timeGrid Δt n) -
          ritzProjL P hs (w (timeGrid Δt n))))
        (P.d • h10ValL P.l (w (timeGrid Δt (n - 1)) -
          ritzProjL P hs (w (timeGrid Δt (n - 1))))) := by
    rw [eq2GradResidual_def, eq2GradResidual_def]; exact backwardDiff_sub_sub Δt _ _ _ _ _ _
  have hbd (c : ℝ) (hc : 0 < c) {g g' : ℝ → BeamH10 P.l} (hg : HasTimeDerivOn T g g')
      (hM' : ∀ t ∈ Icc 0 T, ‖h10GradL P.l (g' t)‖ ≤ M) :
      ‖backwardDiff Δt (c • h10ValL P.l (g (timeGrid Δt n) - ritzProjL P hs (g (timeGrid Δt n))))
        (c • h10ValL P.l (g (timeGrid Δt (n - 1)) - ritzProjL P hs (g (timeGrid Δt (n - 1)))))‖ ≤
        c * (h * M) := by
    have hsm := smul_backwardDiff_smul Δt 1 c
      (h10ValL P.l (g (timeGrid Δt n) - ritzProjL P hs (g (timeGrid Δt n))))
      (h10ValL P.l (g (timeGrid Δt (n - 1)) - ritzProjL P hs (g (timeGrid Δt (n - 1)))))
    rw [one_smul, one_mul] at hsm; rw [hsm, norm_smul, Real.norm_of_nonneg hc.le]
    exact mul_le_mul_of_nonneg_left (norm_sub_ritzProjL_bd_le P hs hΔt hdt htp htn hg hM') hc.le
  have hsum : P.J + P.b + P.d ≤ 3 * K := by linarith only [hKB.hJ, hKB.hb, hKB.hd]
  have hhm : 0 ≤ h * M := mul_nonneg (meshStep_nonneg P s) (by linarith only [hM1])
  have hd1 := hbd P.J P.J_pos hreg.deriv_utt fun t ht ↦ (hM_bd t ht).2.2.2.1
  have hd2 := hbd P.b P.b_pos hreg.deriv_u fun t ht ↦ (hM_bd t ht).2.1
  have hd3 := hbd P.d P.d_pos hreg.deriv_w fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.2.2.1
  have hK0 : 0 ≤ K := by linarith only [hKB.ge15]
  have hA : ‖backwardDiff Δt (eq2GradResidual P hs u u_tt w (timeGrid Δt n))
      (eq2GradResidual P hs u u_tt w (timeGrid Δt (n - 1)))‖ ≤ (3 * K) * (h * M) := by
    rw [hsp]
    let d1 := backwardDiff Δt (P.J • h10ValL P.l (u_tt (timeGrid Δt n) -
        ritzProjL P hs (u_tt (timeGrid Δt n))))
      (P.J • h10ValL P.l (u_tt (timeGrid Δt (n - 1)) -
        ritzProjL P hs (u_tt (timeGrid Δt (n - 1)))))
    let d2 := backwardDiff Δt (P.b • h10ValL P.l (u (timeGrid Δt n) -
        ritzProjL P hs (u (timeGrid Δt n))))
      (P.b • h10ValL P.l (u (timeGrid Δt (n - 1)) -
        ritzProjL P hs (u (timeGrid Δt (n - 1)))))
    let d3 := backwardDiff Δt (P.d • h10ValL P.l (w (timeGrid Δt n) -
        ritzProjL P hs (w (timeGrid Δt n))))
      (P.d • h10ValL P.l (w (timeGrid Δt (n - 1)) -
        ritzProjL P hs (w (timeGrid Δt (n - 1)))))
    have hs1 := norm_sub_le (d1 - d2) d3
    have hs2 := norm_sub_le d1 d2
    have hmul := mul_le_mul_of_nonneg_right hsum hhm
    linarith only [hs1, hs2, hd1, hd2, hd3, hmul]
  have hK3_nn : 0 ≤ 9 * K ^ 3 := by linarith only [pow_nonneg hK0 3]
  calc _ ≤ K * ((3 * K) * (h * M)) ^ 2 := mul_le_mul hKB.hδi
        (pow_le_pow_left₀ (norm_nonneg _) hA 2) (sq_nonneg _) hK0
    _ = 9 * K ^ 3 * (h * M) ^ 2 := by ring
    _ ≤ 9 * K ^ 3 * S0 := mul_le_mul_of_nonneg_left hh2 hK3_nn

private abbrev SbpA12Bound (P : PorousCoefficients)
    (Δt K S0 : ℝ) (N : ℕ) (A₁ A₂ : ℕ → BeamL2 P.l) : Prop :=
  (∀ n, 1 ≤ n → n ≤ N → (P.J * P.μ / P.b)⁻¹ * ‖A₁ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
  (∀ n, 2 ≤ n → n ≤ N →
    (P.J * P.μ / P.b)⁻¹ * ‖backwardDiff Δt (A₁ n) (A₁ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0) ∧
  (∀ n, 1 ≤ n → n ≤ N → (P.J * P.μ / P.b)⁻¹ * ‖A₂ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
  (∀ n, 2 ≤ n → n ≤ N →
    (P.J * P.μ / P.b)⁻¹ * ‖backwardDiff Δt (A₂ n) (A₂ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0)

private lemma sbp_A1_A2_bd_core (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hKB : CoeffScaleBound P K) (_hM1 : 1 ≤ M) (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) :
    let A₁ : ℕ → BeamL2 P.l := fun n ↦
      (-(P.J * P.μ / P.b)) • h10GradL P.l (ritzTruncError P hs Δt u u_t n : BeamH10 P.l)
    let A₂ : ℕ → BeamL2 P.l := fun n ↦ (P.J / P.b) •
      backwardDiff Δt (eq1GradResidual P hs φ (timeGrid Δt n))
        (eq1GradResidual P hs φ (timeGrid Δt (n - 1)))
    SbpA12Bound P Δt K S0 N A₁ A₂ := by
  intro A₁ A₂
  have hK1 : 1 ≤ K := by linarith only [hKB.ge15]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  set h := meshStep P s
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  have hd2 : (M * Δt) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg h, sq_nonneg M]
  have hJ := P.J_pos; have hμ := P.μ_pos; have hb := P.b_pos
  have hinv_wv : (P.J * P.μ / P.b)⁻¹ = P.b / (P.J * P.μ) := by
    field_simp [hJ.ne', hμ.ne', hb.ne']
  have hK3_Jμb : P.J * P.μ / P.b ≤ K ^ 3 := by
    rw [div_eq_mul_inv]
    exact mul_K3 hK0 hJ.le hμ.le (inv_nonneg.mpr hb.le) hKB.hJ hKB.hμ hKB.hbi
  have hK3_bJμ : P.b * P.J * P.μ⁻¹ ≤ K ^ 3 :=
    mul_K3 hK0 hb.le hJ.le (inv_nonneg.mpr hμ.le) hKB.hb hKB.hJ hKB.hμi
  have hc1 : (P.b / (P.J * P.μ)) * (P.J * P.μ / P.b) ^ 2 = P.J * P.μ / P.b := by
    field_simp [hJ.ne', hμ.ne', hb.ne']
  have hc2 : (P.b / (P.J * P.μ)) * P.J ^ 2 = P.b * P.J * P.μ⁻¹ := by field_simp [hJ.ne', hμ.ne']
  have hbm_nn : 0 ≤ P.b / (P.J * P.μ) := by positivity
  have hjmb_nn : 0 ≤ P.J * P.μ / P.b := by positivity
  have hA2_eq (m : ℕ) : A₂ m = P.J • backwardDiff Δt
      (h10ValL P.l (φ (timeGrid Δt m) - ritzProjL P hs (φ (timeGrid Δt m))))
      (h10ValL P.l (φ (timeGrid Δt (m - 1)) - ritzProjL P hs (φ (timeGrid Δt (m - 1))))) := by
    dsimp only [A₂]; rw [eq1GradResidual_def, eq1GradResidual_def, smul_backwardDiff_smul,
      div_mul_cancel₀ P.J hb.ne']
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n hn1 hnN; rw [hinv_wv]
    have h1 := norm_ritzTrunc_grad_le P hs hΔt hNT hn1 hnN hreg.deriv_u hreg.deriv_ut
      fun t ht ↦ (hM_bd t ht).2.2.1
    have hA : ‖A₁ n‖ ≤ (P.J * P.μ / P.b) * (M * Δt) := by
      dsimp only [A₁]; rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hjmb_nn]
      exact mul_le_mul_of_nonneg_left h1 hjmb_nn
    calc _ ≤ (P.b / (P.J * P.μ)) * ((P.J * P.μ / P.b) * (M * Δt)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hbm_nn
      _ = (P.J * P.μ / P.b) * (M * Δt) ^ 2 := by rw [mul_pow, ← mul_assoc, hc1]
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_Jμb hd2 (sq_nonneg _) (pow_nonneg hK0 3)
  · intro n hn2 hnN; rw [hinv_wv]
    have h1 := norm_bd_ritzTrunc_grad_le P hs hΔt hNT hn2 hnN hreg.deriv_u hreg.deriv_ut
      hreg.deriv_utt fun t ht ↦ (hM_bd t ht).2.2.2.1
    have hA : ‖backwardDiff Δt (A₁ n) (A₁ (n - 1))‖ ≤ (P.J * P.μ / P.b) * (M * Δt) := by
      dsimp only [A₁]; rw [backwardDiff_def, ← smul_sub, smul_comm, ← backwardDiff_def, norm_smul,
        Real.norm_eq_abs, abs_neg, abs_of_nonneg hjmb_nn]
      exact mul_le_mul_of_nonneg_left h1 hjmb_nn
    calc _ ≤ (P.b / (P.J * P.μ)) * ((P.J * P.μ / P.b) * (M * Δt)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hbm_nn
      _ = (P.J * P.μ / P.b) * (M * Δt) ^ 2 := by rw [mul_pow, ← mul_assoc, hc1]
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_Jμb hd2 (sq_nonneg _) (pow_nonneg hK0 3)
  · intro n hn1 hnN; rw [hinv_wv]
    have h1 := norm_sub_ritzProjL_bd_le P hs hΔt (timeGrid_sub_pred Δt hn1)
      (timeGrid_mem_Icc hΔt hNT (by omega)) (timeGrid_mem_Icc hΔt hNT hnN) hreg.deriv_φ
      fun t ht ↦ (hM_bd t ht).2.2.2.2.2.1
    have hA : ‖A₂ n‖ ≤ P.J * (h * M) := by
      rw [hA2_eq n, norm_smul, Real.norm_of_nonneg hJ.le]; exact mul_le_mul_of_nonneg_left h1 hJ.le
    calc _ ≤ (P.b / (P.J * P.μ)) * (P.J * (h * M)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hbm_nn
      _ = (P.b * P.J * P.μ⁻¹) * (h * M) ^ 2 := by rw [mul_pow, ← mul_assoc, hc2]
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_bJμ hh2 (sq_nonneg _) (pow_nonneg hK0 3)
  · intro n hn2 hnN; rw [hinv_wv]
    have hpred : n - 1 - 1 = n - 2 := by omega
    have h1 := norm_sub_ritzProjL_bd2_le P hs hΔt
      (timeGrid_sub_pred Δt (n := n - 1) (by omega)) (timeGrid_sub_pred Δt (n := n) (by omega))
      (timeGrid_mem_Icc hΔt hNT (by omega)) (timeGrid_mem_Icc hΔt hNT hnN) hreg.deriv_φ
      hreg.deriv_φt fun t ht ↦ (hM_bd t ht).2.2.2.2.2.2.1
    have hA : ‖backwardDiff Δt (A₂ n) (A₂ (n - 1))‖ ≤ P.J * (h * M) := by
      rw [hA2_eq n, hA2_eq (n - 1), hpred]
      have hsm := smul_backwardDiff_smul Δt 1 P.J
        (backwardDiff Δt (h10ValL P.l (φ (timeGrid Δt n) - ritzProjL P hs (φ (timeGrid Δt n))))
          (h10ValL P.l (φ (timeGrid Δt (n - 1)) - ritzProjL P hs (φ (timeGrid Δt (n - 1))))))
        (backwardDiff Δt (h10ValL P.l (φ (timeGrid Δt (n - 1)) -
            ritzProjL P hs (φ (timeGrid Δt (n - 1)))))
          (h10ValL P.l (φ (timeGrid Δt (n - 2)) - ritzProjL P hs (φ (timeGrid Δt (n - 2))))))
      rw [one_smul, one_mul] at hsm; rw [hsm, norm_smul, Real.norm_of_nonneg hJ.le]
      exact mul_le_mul_of_nonneg_left h1 hJ.le
    calc _ ≤ (P.b / (P.J * P.μ)) * (P.J * (h * M)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2) hbm_nn
      _ = (P.b * P.J * P.μ⁻¹) * (h * M) ^ 2 := by rw [mul_pow, ← mul_assoc, hc2]
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_bJμ hh2 (sq_nonneg _) (pow_nonneg hK0 3)

private lemma sbp_A3_val_bd_core (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N n : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hKB : CoeffScaleBound P K) (hM1 : 1 ≤ M) (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (_hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) (hnN : n ≤ N) :
    P.δ⁻¹ * ‖eq2GradResidual P hs u u_tt w (timeGrid Δt n)‖ ^ 2 ≤ 9 * K ^ 3 * S0 := by
  have hK0 : 0 ≤ K := by linarith only [hKB.ge15]
  set h := meshStep P s
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  have htn := timeGrid_mem_Icc hΔt hNT hnN
  have hA : ‖eq2GradResidual P hs u u_tt w (timeGrid Δt n)‖ ≤ (3 * K) * (h * M) := by
    have hb1 := sub_ritz_smul_norm_le P hs P.J_pos (hM_bd _ htn).2.2.1
    have hb2 := sub_ritz_smul_norm_le P hs P.b_pos (hM_bd _ htn).1
    have hb3 := sub_ritz_smul_norm_le P hs P.d_pos (hM_bd _ htn).2.2.2.2.2.2.2.1
    have hsum : P.J + P.b + P.d ≤ 3 * K := by linarith only [hKB.hJ, hKB.hb, hKB.hd]
    have hhm : 0 ≤ h * M := mul_nonneg (meshStep_nonneg P s) (by linarith only [hM1])
    rw [eq2GradResidual_def]
    have hs1 := norm_sub_le (P.J • h10ValL P.l (u_tt (timeGrid Δt n) -
        ritzProjL P hs (u_tt (timeGrid Δt n))) -
        P.b • h10ValL P.l (u (timeGrid Δt n) - ritzProjL P hs (u (timeGrid Δt n))))
      (P.d • h10ValL P.l (w (timeGrid Δt n) - ritzProjL P hs (w (timeGrid Δt n))))
    have hs2 := norm_sub_le (P.J • h10ValL P.l (u_tt (timeGrid Δt n) -
        ritzProjL P hs (u_tt (timeGrid Δt n))))
      (P.b • h10ValL P.l (u (timeGrid Δt n) - ritzProjL P hs (u (timeGrid Δt n))))
    have hmul := mul_le_mul_of_nonneg_right hsum hhm
    linarith only [hs1, hs2, hb1, hb2, hb3, hmul]
  have hK3_nn : 0 ≤ 9 * K ^ 3 := by linarith only [pow_nonneg hK0 3]
  calc _ ≤ K * ((3 * K) * (h * M)) ^ 2 := mul_le_mul hKB.hδi
        (pow_le_pow_left₀ (norm_nonneg _) hA 2) (sq_nonneg _) hK0
    _ = 9 * K ^ 3 * (h * M) ^ 2 := by ring
    _ ≤ 9 * K ^ 3 * S0 := mul_le_mul_of_nonneg_left hh2 hK3_nn

private lemma sbp_A4_bd_core (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt K M S0 : ℝ} {N : ℕ} (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    (hKB : CoeffScaleBound P K) (hS0_eq : S0 = M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2))
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt)
    (hM_bd : ∀ t ∈ Icc 0 T,
      ‖h10GradL P.l (u t)‖ ≤ M ∧ ‖h10GradL P.l (u_t t)‖ ≤ M ∧ ‖h10GradL P.l (u_tt t)‖ ≤ M ∧
      ‖h10GradL P.l (u_ttt t)‖ ≤ M ∧ ‖h10GradL P.l (φ t)‖ ≤ M ∧ ‖h10GradL P.l (φ_t t)‖ ≤ M ∧
      ‖h10GradL P.l (φ_tt t)‖ ≤ M ∧ ‖h10GradL P.l (w t)‖ ≤ M ∧ ‖h10GradL P.l (w_t t)‖ ≤ M ∧
      ‖h10GradL P.l (w_tt t)‖ ≤ M) :
    let A₄ : ℕ → BeamL2 P.l := fun n ↦ eq2ValResidual P hs φ (timeGrid Δt n)
    (∀ n, n ≤ N → P.ξ⁻¹ * ‖A₄ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, 1 ≤ n → n ≤ N → P.ξ⁻¹ * ‖backwardDiff Δt (A₄ n) (A₄ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0) := by
  intro A₄
  have hK1 : 1 ≤ K := by linarith only [hKB.ge15]
  have hK0 : 0 ≤ K := by linarith only [hK1]
  have hK3_ξ : P.ξ ≤ K ^ 3 :=
    hKB.hξ.trans ((pow_one K).symm.le.trans (pow_le_pow_right₀ hK1 (by omega)))
  set h := meshStep P s
  have hh2 : (h * M) ^ 2 ≤ S0 := by rw [hS0_eq]; nlinarith only [sq_nonneg Δt, sq_nonneg M]
  refine ⟨?_, ?_⟩
  · intro n hnN; have htn := timeGrid_mem_Icc hΔt hNT hnN
    have hA : ‖A₄ n‖ ≤ P.ξ * (h * M) := sub_ritz_smul_norm_le P hs P.ξ_pos (hM_bd _ htn).2.2.2.2.1
    calc _ ≤ P.ξ⁻¹ * (P.ξ * (h * M)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2)
            (inv_nonneg.mpr P.ξ_pos.le)
      _ = P.ξ * (h * M) ^ 2 := by field_simp [P.ξ_pos.ne']
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_ξ hh2 (sq_nonneg _) (pow_nonneg hK0 3)
  · intro n hn1 hnN
    have h1 := norm_sub_ritzProjL_bd_le P hs hΔt (timeGrid_sub_pred Δt hn1)
      (timeGrid_mem_Icc hΔt hNT (by omega)) (timeGrid_mem_Icc hΔt hNT hnN) hreg.deriv_φ
      fun t ht ↦ (hM_bd t ht).2.2.2.2.2.1
    have hA : ‖backwardDiff Δt (A₄ n) (A₄ (n - 1))‖ ≤ P.ξ * (h * M) := by
      dsimp only [A₄]; rw [eq2ValResidual_def, eq2ValResidual_def]
      have hsm := smul_backwardDiff_smul Δt 1 P.ξ
        (h10ValL P.l (φ (timeGrid Δt n) - ritzProjL P hs (φ (timeGrid Δt n))))
        (h10ValL P.l (φ (timeGrid Δt (n - 1)) - ritzProjL P hs (φ (timeGrid Δt (n - 1)))))
      rw [one_smul, one_mul] at hsm; rw [hsm, norm_smul, Real.norm_of_nonneg P.ξ_pos.le]
      exact mul_le_mul_of_nonneg_left h1 P.ξ_pos.le
    calc _ ≤ P.ξ⁻¹ * (P.ξ * (h * M)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hA 2)
            (inv_nonneg.mpr P.ξ_pos.le)
      _ = P.ξ * (h * M) ^ 2 := by field_simp [P.ξ_pos.ne']
      _ ≤ K ^ 3 * S0 := mul_le_mul hK3_ξ hh2 (sq_nonneg _) (pow_nonneg hK0 3)

/-- Uniform `O(h² + Δt²)` bounds on the four summation-by-parts residual sequences `A₁..A₄`. -/
theorem sbp_sequences_bounds (P : PorousCoefficients) {s : ℕ} (hs : 2 ≤ s)
    {T Δt : ℝ} {N : ℕ} (hT : 0 < T) (hΔt : 0 < Δt) (hNT : (N : ℝ) * Δt ≤ T)
    {u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt : ℝ → BeamH10 P.l}
    (hreg : HasH1ErrorRegularity P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt) :
    let K := errorCoeffScale P; let M := errorH1RegScale P T u u_t u_tt u_ttt φ φ_t φ_tt w w_t w_tt
    let S0 := M ^ 2 * (meshStep P s ^ 2 + Δt ^ 2)
    let A₁ : ℕ → BeamL2 P.l := fun n ↦
      (-(P.J * P.μ / P.b)) • h10GradL P.l (ritzTruncError P hs Δt u u_t n : BeamH10 P.l)
    let A₂ : ℕ → BeamL2 P.l := fun n ↦ (P.J / P.b) •
      backwardDiff Δt (eq1GradResidual P hs φ (timeGrid Δt n))
        (eq1GradResidual P hs φ (timeGrid Δt (n - 1)))
    let A₃ : ℕ → BeamL2 P.l := fun n ↦ eq2GradResidual P hs u u_tt w (timeGrid Δt n)
    let A₄ : ℕ → BeamL2 P.l := fun n ↦ eq2ValResidual P hs φ (timeGrid Δt n)
    (∀ n, 1 ≤ n → n ≤ N → (P.J * P.μ / P.b)⁻¹ * ‖A₁ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, 2 ≤ n → n ≤ N →
      (P.J * P.μ / P.b)⁻¹ * ‖backwardDiff Δt (A₁ n) (A₁ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, 1 ≤ n → n ≤ N → (P.J * P.μ / P.b)⁻¹ * ‖A₂ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, 2 ≤ n → n ≤ N →
      (P.J * P.μ / P.b)⁻¹ * ‖backwardDiff Δt (A₂ n) (A₂ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, n ≤ N → P.δ⁻¹ * ‖A₃ n‖ ^ 2 ≤ 9 * K ^ 3 * S0) ∧
    (∀ n, 1 ≤ n → n ≤ N → P.δ⁻¹ * ‖backwardDiff Δt (A₃ n) (A₃ (n - 1))‖ ^ 2 ≤ 9 * K ^ 3 * S0) ∧
    (∀ n, n ≤ N → P.ξ⁻¹ * ‖A₄ n‖ ^ 2 ≤ K ^ 3 * S0) ∧
    (∀ n, 1 ≤ n → n ≤ N → P.ξ⁻¹ * ‖backwardDiff Δt (A₄ n) (A₄ (n - 1))‖ ^ 2 ≤ K ^ 3 * S0) := by
  let hKB := coeffScaleBound_self P
  let hM1 := errorH1RegScale_ge_one P hT.le hreg
  let hM_bd := fun t ht ↦ grad_le_errorH1RegScale P hT.le hreg (t := t) ht
  obtain ⟨h1, h2, h3, h4⟩ := sbp_A1_A2_bd_core P hs hΔt hNT hKB hM1 rfl hreg hM_bd
  obtain ⟨h7, h8⟩ := sbp_A4_bd_core P hs hΔt hNT hKB rfl hreg hM_bd
  exact ⟨h1, h2, h3, h4,
    fun n hnN ↦ sbp_A3_val_bd_core P hs hΔt hNT hKB hM1 rfl hreg hM_bd hnN,
    fun n hn1 hnN ↦ sbp_A3_bd_core P hs hΔt hNT hKB hM1 rfl hreg hM_bd hn1 hnN, h7, h8⟩

end Papers.arxiv_2205_04337

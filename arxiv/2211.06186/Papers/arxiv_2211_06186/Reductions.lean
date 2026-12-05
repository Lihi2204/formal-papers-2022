module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rasulov Xaydar Raupovich, "Qualitative
   analysis of strictly non-Volterra quadratic dynamical systems with continuous time",
   arXiv:2211.06186v2, https://arxiv.org/abs/2211.06186, DOI: https://doi.org/10.46298/cm.10528.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_06186.System

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.ODE.ScalarLinear

/-!
# Coordinate-Sum ODE, Zero-Sum Plane Reduction, and Reduction to the Abel Equation

This module formalizes Section 3 (equations (2)–(5) and the unnumbered $(v_0, v_1)$ and Abel
equations) of `CiM-798-Rasulov.tex` (`arXiv:2211.06186v2`):

1. **Total-mass ODE `(2)` and closed-form solution `(3)`**: `sumOdeField`, `sumSol`, the five
   invariant phase curves (`0`, `1`, `(-∞, 0)`, `(0, 1)`, `(1, +∞)`), uniqueness of `(3)` among
   all solutions of `(2)`, stability of `0`, instability of `1`, and compatibility of `X ≡ 1`
   alone with `Dynamics.simplex (Fin 3)`.
2. **Zero-sum plane reduction `(4)` and printed sign discrepancy**: the true reduced systems
   `zeroSumReducedField3` and `zeroSumReducedField` on $x_0 + x_1 + x_2 = 0$, its four equilibria
   $N_1, N_2, N_3, N_4$, the second-kind Abel differential equation in $x_1$ derived from `(4)`,
   and compiling counterexamples showing that the printed third equation of `(4)` in the source
   has $+2x_1 x_2$ instead of $-x_1 x_2$, violating zero-sum invariance and failing to vanish at
   $N_3$ and $N_4$.
3. **Unit-sum plane reduction `(5)` and Abel ODE of the second kind**: `unitSumReducedField`, the
   linear change of coordinates $v_0 = 3x_0 + 3x_1, v_1 = x_0 - x_1$, and the exact derivation of
   the second-kind Abel differential equation $v_1 Y Y' = \frac{1}{2}Y^2 - 4v_1 Y +
   \frac{3}{8}v_1^4 - 6v_1^2$.

## Main declarations

* `Papers.arxiv_2211_06186.sumOdeField`, `Papers.arxiv_2211_06186.sumSol`,
  `Papers.arxiv_2211_06186.hasDerivAt_sumSol`,
  `Papers.arxiv_2211_06186.sumOdeField_sign_cases`,
  `Papers.arxiv_2211_06186.eq_sumSol_of_isLocalForwardODESol`,
  `Papers.arxiv_2211_06186.isLocallyAsymptoticallyStable_sumOdeField_zero`,
  `Papers.arxiv_2211_06186.not_isLyapunovStable_sumOdeField_one`,
  `Papers.arxiv_2211_06186.sum_eq_one_of_isGlobalForwardODESol_of_sum_eq_one`,
  `Papers.arxiv_2211_06186.only_unit_sum_compatible_with_simplex`.
* `Papers.arxiv_2211_06186.zeroSumReducedField3`,
  `Papers.arxiv_2211_06186.zeroSumReducedField`,
  `Papers.arxiv_2211_06186.rasulovField_eq_zeroSumReducedField3_of_sum_eq_zero`,
  `Papers.arxiv_2211_06186.zeroSumEquilibria_classification`,
  `Papers.arxiv_2211_06186.abelSecondKind_of_zeroSumSystem`,
  `Papers.arxiv_2211_06186.printedZeroSumField`,
  `Papers.arxiv_2211_06186.printedZeroSumField_eqM4_ne_zero`,
  `Papers.arxiv_2211_06186.printedZeroSumField_eqM7_ne_zero`.
* `Papers.arxiv_2211_06186.unitSumReducedField`, `Papers.arxiv_2211_06186.vSystemField`,
  `Papers.arxiv_2211_06186.hasDerivAt_vTransform`,
  `Papers.arxiv_2211_06186.abelSecondKind_of_vSystem`.

## Source correspondence

* `CiM-798-Rasulov.tex`, Section 3:
  * Equations `(2)`–`(3)` and phase portrait of $X$: `sumOdeField`, `sumSol`, `hasDerivAt_sumSol`,
    `sumSol_neg_bounds`, `sumSol_pos_left_bounds`, `sumSol_pos_right_bounds`,
    `sumOdeField_eq_zero_iff`, `sumOdeField_sign_cases`, `eq_sumSol_of_isLocalForwardODESol`,
    `isLocallyAsymptoticallyStable_sumOdeField_zero`, `not_isLyapunovStable_sumOdeField_one`,
    `sum_eq_one_of_isGlobalForwardODESol_of_sum_eq_one`, `not_nonneg_of_sum_neg`,
    `only_unit_sum_compatible_with_simplex`.
  * System `(4)`, Abel reduction in $x_1$, and equilibria $N_1..N_4$: `zeroSumReducedField3`,
    `zeroSumReducedField`, `rasulovField_eq_zeroSumReducedField3_of_sum_eq_zero`,
    `rasulovField_zeroSum_proj`, `zeroSumEquilibria_classification`,
    `abelSecondKind_of_zeroSumSystem`, `printedZeroSumField`,
    `printedZeroSumField_eqM4_ne_zero`, `printedZeroSumField_eqM7_ne_zero`,
    `printedZeroSumField_sum_ne_zero`.
  * System `(5)`, $(v_0, v_1)$ system, and Abel equation of the second kind:
    `unitSumReducedField`, `rasulovField_eq_unitSumReducedField_of_sum_eq_one`, `vSystemField`,
    `hasDerivAt_vTransform`, `abelSecondKind_of_vSystem`.

## Formalization notes

* Equation `(4)` in `CiM-798-Rasulov.tex` (Section 3) prints
  $\dot{x}_2 = -x_1^2 + \frac{1}{2}x_2^2 + 2x_1 x_2 - x_2$ instead of
  $-x_1^2 + \frac{1}{2}x_2^2 - x_1 x_2 - x_2$; see `printedZeroSumField_eqM4_ne_zero` and
  `printedZeroSumField_eqM7_ne_zero`.
* Section 3 of `CiM-798-Rasulov.tex` notes $X \equiv 0$ and $X \equiv 1$ as formally arising from
  `(3)` at $C = 0$ and $C = \infty$; in `(3)` ($X = 1 / (1 - C e^t)$), $C = 0$ yields $X \equiv 1$
  (`sumSol_zero`).
-/

public section

namespace Papers.arxiv_2211_06186

open Dynamics Filter Function Set
open scoped Topology

/-! ### 1. Total-Mass ODE (2) and Closed-Form Solution (3) -/

section SumODE

/-- Vector field `X ↦ X^2 - X` of the total-mass differential equation `(2)`. -/
@[expose] def sumOdeField (X : ℝ) : ℝ := X ^ 2 - X

theorem sumOdeField_def (X : ℝ) : sumOdeField X = X ^ 2 - X := rfl

@[simp, grind =]
theorem sumOdeField_apply (X : ℝ) : sumOdeField X = X ^ 2 - X := rfl

/-- Closed-form family `X(t) = 1 / (1 - C * exp t)` of solutions `(3)` to equation `(2)`. -/
@[expose] noncomputable def sumSol (C t : ℝ) : ℝ := 1 / (1 - C * Real.exp t)

theorem sumSol_def (C t : ℝ) : sumSol C t = 1 / (1 - C * Real.exp t) := rfl

@[simp, grind =]
theorem sumSol_apply (C t : ℝ) : sumSol C t = 1 / (1 - C * Real.exp t) := rfl

/-- Setting `C = 0` in `sumSol` produces the constant equilibrium `X ≡ 1`. -/
theorem sumSol_zero (t : ℝ) : sumSol 0 t = 1 := by
  simp [sumSol_apply]

/-- Wherever `1 - C * exp t ≠ 0`, `sumSol C` solves `X' = X^2 - X`. -/
theorem hasDerivAt_sumSol {C t : ℝ} (hden : 1 - C * Real.exp t ≠ 0) :
    HasDerivAt (sumSol C) (sumOdeField (sumSol C t)) t := by
  have hd : HasDerivAt (fun s : ℝ ↦ 1 - C * Real.exp s) (-C * Real.exp t) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((Real.hasDerivAt_exp t).const_mul C)).congr_deriv
      (by ring)
  refine (((hasDerivAt_const t (1 : ℝ)).div hd hden).congr_deriv ?_)
  simp only [sumOdeField_apply, sumSol_apply]
  field_simp [hden]
  ring

/-- For any fixed `C < 0`, `sumSol C t` lies strictly inside `(0, 1)` for all `t ∈ ℝ`. -/
theorem sumSol_neg_bounds {C : ℝ} (hC : C < 0) (t : ℝ) :
    0 < sumSol C t ∧ sumSol C t < 1 := by
  have hce : C * Real.exp t < 0 := mul_neg_of_neg_of_pos hC (Real.exp_pos t)
  have hden : 1 < 1 - C * Real.exp t := by linarith
  refine ⟨div_pos zero_lt_one (by linarith), ?_⟩
  rw [sumSol_apply, div_lt_one (by linarith)]
  exact hden

/-- For any fixed `C > 0` and `t < -Real.log C`, `sumSol C t > 1`. -/
theorem sumSol_pos_left_bounds {C t : ℝ} (hC : 0 < C) (ht : t < -Real.log C) :
    1 < sumSol C t := by
  have hlt : Real.exp t < C⁻¹ := by
    rw [← Real.exp_log hC, ← Real.exp_neg, Real.exp_lt_exp]
    exact ht
  have hce : C * Real.exp t < 1 := by
    calc C * Real.exp t < C * C⁻¹ := mul_lt_mul_of_pos_left hlt hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  have hce_pos : 0 < C * Real.exp t := mul_pos hC (Real.exp_pos t)
  rw [sumSol_apply, one_lt_div (by linarith)]
  linarith

/-- For any fixed `C > 0` and `-Real.log C < t`, `sumSol C t < 0`. -/
theorem sumSol_pos_right_bounds {C t : ℝ} (hC : 0 < C) (ht : -Real.log C < t) :
    sumSol C t < 0 := by
  have hgt : C⁻¹ < Real.exp t := by
    rw [← Real.exp_log hC, ← Real.exp_neg, Real.exp_lt_exp]
    exact ht
  have hce : 1 < C * Real.exp t := by
    calc (1 : ℝ) = C * C⁻¹ := (mul_inv_cancel₀ hC.ne').symm
      _ < C * Real.exp t := mul_lt_mul_of_pos_left hgt hC
  rw [sumSol_apply]
  exact div_neg_of_pos_of_neg zero_lt_one (by linarith)

/-- The equilibria of `sumOdeField` are precisely `0` and `1`. -/
theorem sumOdeField_eq_zero_iff (X : ℝ) : sumOdeField X = 0 ↔ X = 0 ∨ X = 1 := by
  rw [sumOdeField_apply, show X ^ 2 - X = X * (X - 1) by ring, mul_eq_zero, sub_eq_zero]

/-- Sign of `sumOdeField X = X^2 - X` on the three open phase intervals `(-∞, 0)`, `(0, 1)`, and
`(1, +∞)`. -/
theorem sumOdeField_sign_cases (X : ℝ) :
    (X < 0 → 0 < sumOdeField X) ∧
      (0 < X → X < 1 → sumOdeField X < 0) ∧
      (1 < X → 0 < sumOdeField X) := by
  refine ⟨fun hneg ↦ ?_, fun h0 h1 ↦ ?_, fun hgt ↦ ?_⟩
  · rw [sumOdeField_apply]
    nlinarith
  · rw [sumOdeField_apply]
    nlinarith
  · rw [sumOdeField_apply]
    nlinarith

private lemma locallyLipschitzOn_sumOdeField : LocallyLipschitzOn Set.univ sumOdeField := by
  intro z _
  have hcd : ContDiff ℝ 1 sumOdeField := by
    rw [show sumOdeField = fun u : ℝ ↦ u ^ 2 - u from funext sumOdeField_apply]
    fun_prop
  obtain ⟨K, U, hU, hK⟩ := hcd.contDiffAt.exists_lipschitzOnWith
  exact ⟨K, U, nhdsWithin_le_nhds hU, hK⟩

/-- Every local forward ODE solution of `sumOdeField` starting at `X₀` coincides on `[0, T]`
with `0` (if `X₀ = 0`), with `1` (if `X₀ = 1`), or with the closed-form family
`sumSol ((X₀ - 1) / X₀)` (if `X₀ ≠ 0`, `X₀ ≠ 1`, and the denominator stays nonzero). -/
theorem eq_sumSol_of_isLocalForwardODESol {X₀ T : ℝ} {X : ℝ → ℝ}
    (hX : ODE.IsLocalForwardODESol sumOdeField Set.univ X₀ T X) :
    (X₀ = 0 → ∀ t ∈ Set.Icc 0 T, X t = 0) ∧
      (X₀ = 1 → ∀ t ∈ Set.Icc 0 T, X t = 1) ∧
      (X₀ ≠ 0 → X₀ ≠ 1 → (∀ t ∈ Set.Icc 0 T, 1 - ((X₀ - 1) / X₀) * Real.exp t ≠ 0) →
        ∀ t ∈ Set.Icc 0 T, X t = sumSol ((X₀ - 1) / X₀) t) := by
  refine ⟨fun h0 ↦ ?_, fun h1 ↦ ?_, fun hne0 _ hden ↦ ?_⟩
  · subst h0
    have hconst : ODE.IsLocalForwardODESol sumOdeField Set.univ 0 T (fun _ ↦ (0 : ℝ)) :=
      ⟨hX.nonneg, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
        simpa [sumOdeField_apply] using hasDerivWithinAt_const t (Set.Icc 0 T) (0 : ℝ)⟩
    exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_sumOdeField hX hconst
  · subst h1
    have hconst : ODE.IsLocalForwardODESol sumOdeField Set.univ 1 T (fun _ ↦ (1 : ℝ)) :=
      ⟨hX.nonneg, rfl, fun _ _ ↦ Set.mem_univ _, fun t _ ↦ by
        simpa [sumOdeField_apply] using hasDerivWithinAt_const t (Set.Icc 0 T) (1 : ℝ)⟩
    exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_sumOdeField hX hconst
  · let C : ℝ := (X₀ - 1) / X₀
    have hinit : sumSol C 0 = X₀ := by
      simp only [sumSol_apply, Real.exp_zero, mul_one, C]
      field_simp [hne0]
      ring
    have hsol : ODE.IsLocalForwardODESol sumOdeField Set.univ X₀ T (sumSol C) :=
      ⟨hX.nonneg, hinit, fun _ _ ↦ Set.mem_univ _, fun t ht ↦
        (hasDerivAt_sumSol (hden t ht)).hasDerivWithinAt⟩
    exact ODE.eqOn_Icc_of_locallyLipschitzOn locallyLipschitzOn_sumOdeField hX hsol

/-- `X = 0` is a locally asymptotically stable (hence Lyapunov stable) equilibrium of
`sumOdeField`. -/
theorem isLocallyAsymptoticallyStable_sumOdeField_zero :
    ODE.IsLocallyAsymptoticallyStable sumOdeField 0 :=
  isLocallyAsymptoticallyStable_real_of_quad_decay (r := 1 / 2) (μ := 1)
    (by norm_num [sumOdeField_apply]) (by norm_num) (by norm_num) fun u hu ↦ by
      rw [sub_zero] at hu ⊢
      have hle := (abs_le.mp hu).2
      rw [sumOdeField_apply]
      nlinarith [sq_nonneg u]

/-- `X = 1` is an unstable equilibrium of `sumOdeField`. -/
theorem not_isLyapunovStable_sumOdeField_one : ¬ ODE.IsLyapunovStable sumOdeField 1 := by
  intro hstab
  obtain ⟨δ, hδ, hδ_stab⟩ := hstab.2 (1 / 2) (by norm_num)
  let s : ℝ := min (δ / 2) (1 / 4)
  have hs : 0 < s := lt_min (half_pos hδ) (by norm_num)
  have hs_lt_half : s < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  let C : ℝ := 1 - 1 / (1 + s)
  have hC_pos : 0 < C := by
    dsimp [C]
    rw [sub_pos, div_lt_one (by linarith)]
    linarith
  let T : ℝ := Real.log (1 / (2 * C))
  have hC_lt_half : C < 1 / 2 := by
    dsimp [C]
    have : (1 : ℝ) / 2 < 1 / (1 + s) := by
      rw [div_lt_div_iff₀ (by norm_num) (by linarith)]
      linarith
    linarith
  have hT_pos : 0 < T := by
    dsimp [T]
    refine Real.log_pos ?_
    rw [one_lt_div (by positivity)]
    linarith
  have hden : ∀ t ∈ Icc 0 T, 1 - C * Real.exp t ≠ 0 := fun t ht ↦ by
    have hexp_le : Real.exp t ≤ 1 / (2 * C) := by
      calc Real.exp t ≤ Real.exp T := Real.exp_le_exp.mpr ht.2
        _ = 1 / (2 * C) := Real.exp_log (by positivity)
    have hce_le : C * Real.exp t ≤ 1 / 2 := by
      calc C * Real.exp t ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left hexp_le hC_pos.le
        _ = 1 / 2 := by field_simp [hC_pos.ne']
    linarith
  have hsol : ODE.IsLocalForwardODESol sumOdeField Set.univ (sumSol C 0) T (sumSol C) :=
    ⟨hT_pos.le, rfl, fun _ _ ↦ Set.mem_univ _, fun t ht ↦
      (hasDerivAt_sumSol (hden t ht)).hasDerivWithinAt⟩
  have hinit_eq : sumSol C 0 = 1 + s := by
    simp only [sumSol_apply, Real.exp_zero, mul_one, C]
    field_simp [show 1 + s ≠ 0 by linarith]
    ring
  have hinit_norm : ‖sumSol C 0 - 1‖ < δ := by
    rw [hinit_eq, add_sub_cancel_left, Real.norm_eq_abs, abs_of_pos hs]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hT_norm := hδ_stab T hT_pos.le (sumSol C) hsol hinit_norm T ⟨hT_pos.le, le_rfl⟩
  have hT_eq : sumSol C T = 2 := by
    simp only [sumSol_apply, T, Real.exp_log (show 0 < 1 / (2 * C) by positivity)]
    field_simp [hC_pos.ne']
    norm_num
  rw [hT_eq, Real.norm_eq_abs] at hT_norm
  norm_num at hT_norm

/-- Along any global forward ODE solution `x` of `rasulovField` whose initial state has unit
coordinate sum `∑ i, x₀ i = 1`, the coordinate sum remains equal to `1` for all `t ≥ 0`. -/
theorem sum_eq_one_of_isGlobalForwardODESol_of_sum_eq_one {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x) (hsum₀ : ∑ i, x₀ i = 1) :
    ∀ t ≥ 0, ∑ i, x t i = 1 := by
  intro t ht
  have hx_loc := hx.restrict_Icc ht
  have hX : ODE.IsLocalForwardODESol sumOdeField Set.univ 1 t (fun s ↦ ∑ i, x s i) := by
    refine ⟨ht, ?_, fun _ _ ↦ Set.mem_univ _, fun s hs ↦ ?_⟩
    · change ∑ i, x 0 i = 1
      rw [hx.apply_zero, hsum₀]
    · simpa only [sumOdeField_apply] using
        hasDerivWithinAt_sum_rasulovField (hx_loc.hasDerivWithinAt hs)
  exact (eq_sumSol_of_isLocalForwardODESol hX).2.1 rfl t ⟨ht, le_rfl⟩

/-- A point with strictly negative coordinate sum cannot have all coordinates nonnegative
(ruling out the phase curve `X < 0` from entering the nonnegative orthant). -/
theorem not_nonneg_of_sum_neg {y : Fin 3 → ℝ} (hsum : ∑ i, y i < 0) :
    ¬ ∀ i, 0 ≤ y i := by
  intro hnn
  have hge : 0 ≤ ∑ i, y i := Finset.sum_nonneg fun i _ ↦ hnn i
  linarith

/-- Among the five phase curves of equation `(2)`, only the constant solution `X ≡ 1` is
compatible with trajectories of system `(1)` remaining in `Dynamics.simplex (Fin 3)`. -/
theorem only_unit_sum_compatible_with_simplex {x₀ : Fin 3 → ℝ} {x : ℝ → Fin 3 → ℝ}
    (hx : ODE.IsGlobalForwardODESol rasulovField Set.univ x₀ x)
    (hmem : ∀ t ≥ 0, x t ∈ simplex (Fin 3)) :
    ∑ i, x₀ i = 1 ∧ (∀ t ≥ 0, ∑ i, x t i = 1) ∧
      ∀ y : Fin 3 → ℝ, ∑ i, y i ≠ 1 → y ∉ simplex (Fin 3) := by
  have hsum₀ : ∑ i, x₀ i = 1 := by
    have h0 := (mem_simplex_iff.mp (hmem 0 le_rfl)).2
    rwa [hx.apply_zero] at h0
  exact ⟨hsum₀, sum_eq_one_of_isGlobalForwardODESol_of_sum_eq_one hx hsum₀,
    fun y hne hy ↦ hne (mem_simplex_iff.mp hy).2⟩

end SumODE

/-! ### 2. Zero-Sum Plane Reduction (4) and Printed Sign Discrepancy -/

section ZeroSumReduction

/-- The true 3-component vector field `(4)` obtained by substituting `x₀ = -x₁ - x₂` into the
second and third equations of system `(1)`, with `-x₁ * x₂` in the third component. -/
@[expose] noncomputable def zeroSumReducedField3 (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
    (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
    -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 - x 2]

theorem zeroSumReducedField3_def (x : Fin 3 → ℝ) :
    zeroSumReducedField3 x =
      ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 - x 2] :=
  rfl

@[simp, grind =]
theorem zeroSumReducedField3_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    zeroSumReducedField3 x i =
      (![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 - x 1 * x 2 - x 2] : Fin 3 → ℝ) i :=
  rfl

/-- The true 2D vector field on `(x₁, x₂)` obtained by substituting `x₀ = -x₁ - x₂` into the
second and third equations of system `(1)`. -/
@[expose] noncomputable def zeroSumReducedField (y : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![(1 / 2 : ℝ) * y 0 ^ 2 - y 1 ^ 2 - y 0 * y 1 - y 0,
    -y 0 ^ 2 + (1 / 2 : ℝ) * y 1 ^ 2 - y 0 * y 1 - y 1]

theorem zeroSumReducedField_def (y : Fin 2 → ℝ) :
    zeroSumReducedField y =
      ![(1 / 2 : ℝ) * y 0 ^ 2 - y 1 ^ 2 - y 0 * y 1 - y 0,
        -y 0 ^ 2 + (1 / 2 : ℝ) * y 1 ^ 2 - y 0 * y 1 - y 1] :=
  rfl

@[simp, grind =]
theorem zeroSumReducedField_apply (y : Fin 2 → ℝ) (i : Fin 2) :
    zeroSumReducedField y i =
      (![(1 / 2 : ℝ) * y 0 ^ 2 - y 1 ^ 2 - y 0 * y 1 - y 0,
        -y 0 ^ 2 + (1 / 2 : ℝ) * y 1 ^ 2 - y 0 * y 1 - y 1] : Fin 2 → ℝ) i :=
  rfl

theorem zeroSumReducedField_zero (y : Fin 2 → ℝ) :
    zeroSumReducedField y 0 = (1 / 2 : ℝ) * y 0 ^ 2 - y 1 ^ 2 - y 0 * y 1 - y 0 := rfl

theorem zeroSumReducedField_one (y : Fin 2 → ℝ) :
    zeroSumReducedField y 1 = -y 0 ^ 2 + (1 / 2 : ℝ) * y 1 ^ 2 - y 0 * y 1 - y 1 := rfl

/-- On the zero-sum plane `x 0 + x 1 + x 2 = 0`, `rasulovField x` coincides with
`zeroSumReducedField3 x`. -/
theorem rasulovField_eq_zeroSumReducedField3_of_sum_eq_zero {x : Fin 3 → ℝ}
    (hsum : x 0 + x 1 + x 2 = 0) :
    rasulovField x = zeroSumReducedField3 x := by
  have hx0 : x 0 = -x 1 - x 2 := by linarith
  ext i
  fin_cases i
  · change rasulovField x 0 = zeroSumReducedField3 x 0
    rw [rasulovField_zero]
    simp [zeroSumReducedField3_apply]
  · change rasulovField x 1 = zeroSumReducedField3 x 1
    rw [rasulovField_one, hx0]
    simp only [zeroSumReducedField3_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · change rasulovField x 2 = zeroSumReducedField3 x 2
    rw [rasulovField_two, hx0]
    simp [zeroSumReducedField3_apply]
    ring

/-- On the zero-sum plane `x 0 + x 1 + x 2 = 0`, `rasulovField x` restricts to
`zeroSumReducedField ![x 1, x 2]` and preserves the zero-sum condition. -/
theorem rasulovField_zeroSum_proj {x : Fin 3 → ℝ} (hsum : x 0 + x 1 + x 2 = 0) :
    rasulovField x 1 = zeroSumReducedField ![x 1, x 2] 0 ∧
      rasulovField x 2 = zeroSumReducedField ![x 1, x 2] 1 ∧
      rasulovField x 0 + rasulovField x 1 + rasulovField x 2 = 0 := by
  have hx0 : x 0 = -x 1 - x 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [rasulovField_one, zeroSumReducedField_zero, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · rw [rasulovField_two, zeroSumReducedField_one, hx0]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  · have hs := sum_rasulovField x
    rw [Fin.sum_univ_three, Fin.sum_univ_three, hsum] at hs
    linarith

/-- On the zero-sum plane `x 0 + x 1 + x 2 = 0`, `rasulovField x = 0` holds if and only if `x` is
one of the four equilibria `eqM1` (`N₁`), `eqM8` (`N₂`), `eqM4` (`N₃`), or `eqM7` (`N₄`), and only
`eqM1` has nonnegative coordinates. -/
theorem zeroSumEquilibria_classification (x : Fin 3 → ℝ) (hsum : x 0 + x 1 + x 2 = 0) :
    (rasulovField x = 0 ↔ x = eqM1 ∨ x = eqM8 ∨ x = eqM4 ∨ x = eqM7) ∧
      (rasulovField x = 0 ∧ (∀ i, 0 ≤ x i) ↔ x = eqM1) := by
  refine ⟨⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · rcases (rasulovField_eq_zero_iff x).mp hz with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exfalso; simp at hsum; norm_num at hsum
    · exfalso; simp at hsum; norm_num at hsum
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exfalso; simp at hsum; norm_num at hsum
    · exfalso; simp at hsum; norm_num at hsum
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inl rfl)
  · rintro (rfl | rfl | rfl | rfl)
    · exact rasulovField_equilibria.1
    · exact rasulovField_equilibria.2.2.2.2.2.2.2
    · exact rasulovField_equilibria.2.2.2.1
    · exact rasulovField_equilibria.2.2.2.2.2.2.1
  · constructor
    · rintro ⟨hz, hnn⟩
      rcases (rasulovField_eq_zero_iff x).mp hz with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exfalso; simp at hsum; norm_num at hsum
      · exfalso; have := hnn 0; simp at this; norm_num at this
      · exfalso; have := hnn 0; simp at this; norm_num at this
      · exfalso; have := hnn 0; simp at this; norm_num at this
      · exfalso; have := hnn 1; simp at this; norm_num at this
      · exfalso; have := hnn 0; simp at this; norm_num at this
      · exfalso; have := hnn 1; simp at this; norm_num at this
    · rintro rfl
      exact ⟨rasulovField_equilibria.1, fun i ↦ by fin_cases i <;> simp⟩

/-- **Abel equation of the second kind on the zero-sum plane** (`CiM-798-Rasulov.tex`, Section
3, following equation `(4)`):
eliminating `x₂` from the second and third equations of the true zero-sum system `(4)` yields
the second-order ODE `x₁'' = -((3/2) x₁ + 3) x₁' + (9/4) x₁^3 - (3/2) x₁^2 - 2 x₁` (i.e., the
second-kind Abel equation `Y (dY/dx₁) = -((3/2) x₁ + 3) Y + (9/4) x₁^3 - (3/2) x₁^2 - 2 x₁`
for `Y = x₁'`). -/
theorem abelSecondKind_of_zeroSumSystem {x₁ x₂ x₁' x₁'' : ℝ → ℝ} {t : ℝ}
    (hx₁ : ∀ s, HasDerivAt x₁ (x₁' s) s)
    (hx₁_eq : ∀ s, x₁' s = (1 / 2 : ℝ) * x₁ s ^ 2 - x₂ s ^ 2 - x₁ s * x₂ s - x₁ s)
    (hx₂ : HasDerivAt x₂ (-x₁ t ^ 2 + (1 / 2 : ℝ) * x₂ t ^ 2 - x₁ t * x₂ t - x₂ t) t)
    (hx₁' : HasDerivAt x₁' (x₁'' t) t) :
    x₁'' t =
      -((3 / 2 : ℝ) * x₁ t + 3) * x₁' t +
        (9 / 4 : ℝ) * x₁ t ^ 3 - (3 / 2 : ℝ) * x₁ t ^ 2 - 2 * x₁ t := by
  have hd : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * x₁ s ^ 2 - x₂ s ^ 2 - x₁ s * x₂ s - x₁ s)
      ((1 / 2 : ℝ) * (2 * x₁ t * x₁' t) -
        2 * x₂ t * (-x₁ t ^ 2 + (1 / 2 : ℝ) * x₂ t ^ 2 - x₁ t * x₂ t - x₂ t) -
        (x₁' t * x₂ t + x₁ t * (-x₁ t ^ 2 + (1 / 2 : ℝ) * x₂ t ^ 2 - x₁ t * x₂ t - x₂ t)) -
        x₁' t) t := by
    have h1 := ((hx₁ t).pow 2).const_mul (1 / 2 : ℝ)
    have h2 := hx₂.pow 2
    have h3 := (hx₁ t).mul hx₂
    have h4 := hx₁ t
    refine (((h1.sub h2).sub h3).sub h4).congr_deriv ?_
    ring
  have hx₁_eq_fun :
      x₁' = fun s ↦ (1 / 2 : ℝ) * x₁ s ^ 2 - x₂ s ^ 2 - x₁ s * x₂ s - x₁ s :=
    funext hx₁_eq
  rw [hx₁_eq_fun] at hx₁'
  have hx₁''_eq := hx₁'.unique hd
  have hx₁'_t := hx₁_eq t
  rw [hx₁''_eq, hx₁'_t]
  ring

/-- **Printed equation `(4)` sign discrepancy**: the right-hand side of equation `(4)` as printed in
`CiM-798-Rasulov.tex` (Section 3), which has `+ 2 * x 1 * x 2` instead
of `- x 1 * x 2` in the third component. -/
@[expose] noncomputable def printedZeroSumField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
    (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
    -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 2]

theorem printedZeroSumField_def (x : Fin 3 → ℝ) :
    printedZeroSumField x =
      ![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 2] :=
  rfl

@[simp, grind =]
theorem printedZeroSumField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    printedZeroSumField x i =
      (![(1 / 2 : ℝ) * x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 0,
        (1 / 2 : ℝ) * x 1 ^ 2 - x 2 ^ 2 - x 1 * x 2 - x 1,
        -x 1 ^ 2 + (1 / 2 : ℝ) * x 2 ^ 2 + 2 * x 1 * x 2 - x 2] : Fin 3 → ℝ) i :=
  rfl

/-- Counterexample to printed equation `(4)`: $N_3 = (-2/3, -2/3, 4/3)$ (`eqM4`) lies on the
zero-sum plane `x 0 + x 1 + x 2 = 0`, yet `printedZeroSumField eqM4 ≠ 0`. -/
theorem printedZeroSumField_eqM4_ne_zero :
    eqM4 0 + eqM4 1 + eqM4 2 = 0 ∧ printedZeroSumField eqM4 ≠ 0 := by
  refine ⟨by simp; norm_num, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  simp only [printedZeroSumField_apply, Matrix.cons_val_two, eqM4_one, eqM4_two,
    Pi.zero_apply] at h2
  norm_num at h2

/-- Counterexample to printed equation `(4)`: $N_4 = (-2/3, 4/3, -2/3)$ (`eqM7`) lies on the
zero-sum plane `x 0 + x 1 + x 2 = 0`, yet `printedZeroSumField eqM7 ≠ 0`. -/
theorem printedZeroSumField_eqM7_ne_zero :
    eqM7 0 + eqM7 1 + eqM7 2 = 0 ∧ printedZeroSumField eqM7 ≠ 0 := by
  refine ⟨by simp; norm_num, fun h ↦ ?_⟩
  have h2 := congrFun h 2
  simp only [printedZeroSumField_apply, Matrix.cons_val_two, eqM7_one, eqM7_two,
    Pi.zero_apply] at h2
  norm_num at h2

/-- Counterexample to zero-sum plane invariance of printed equation `(4)`: at `eqM4`,
`eqM4 0 + eqM4 1 + eqM4 2 = 0`, yet the sum of components of `printedZeroSumField eqM4` is
`-8 / 3 ≠ 0`. -/
theorem printedZeroSumField_sum_ne_zero :
    printedZeroSumField eqM4 0 + printedZeroSumField eqM4 1 + printedZeroSumField eqM4 2 ≠ 0 := by
  simp [printedZeroSumField_apply]
  norm_num

end ZeroSumReduction

/-! ### 3. Unit-Sum Reduction (5) and Reduction to the Abel Equation of the Second Kind -/

section UnitSumAndAbel

/-- The right-hand side of system `(5)` obtained by substituting `x₂ = 1 - x₀ - x₁` into the first
two equations of system `(1)`. -/
@[expose] noncomputable def unitSumReducedField (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 / 2 : ℝ) * x 0 ^ 2 - x 1 ^ 2 - x 0 * x 1 - 2 * x 0 + x 1 + 1 / 2,
    -x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - x 0 * x 1 + x 0 - 2 * x 1 + 1 / 2,
    (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2]

theorem unitSumReducedField_def (x : Fin 3 → ℝ) :
    unitSumReducedField x =
      ![(1 / 2 : ℝ) * x 0 ^ 2 - x 1 ^ 2 - x 0 * x 1 - 2 * x 0 + x 1 + 1 / 2,
        -x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - x 0 * x 1 + x 0 - 2 * x 1 + 1 / 2,
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2] :=
  rfl

@[simp, grind =]
theorem unitSumReducedField_apply (x : Fin 3 → ℝ) (i : Fin 3) :
    unitSumReducedField x i =
      (![(1 / 2 : ℝ) * x 0 ^ 2 - x 1 ^ 2 - x 0 * x 1 - 2 * x 0 + x 1 + 1 / 2,
        -x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 - x 0 * x 1 + x 0 - 2 * x 1 + 1 / 2,
        (1 / 2 : ℝ) * x 0 ^ 2 + (1 / 2 : ℝ) * x 1 ^ 2 + 2 * x 0 * x 1 - x 2] : Fin 3 → ℝ) i :=
  rfl

/-- On the simplex plane `x 0 + x 1 + x 2 = 1`, `rasulovField x` coincides with
`unitSumReducedField x`. -/
theorem rasulovField_eq_unitSumReducedField_of_sum_eq_one {x : Fin 3 → ℝ}
    (hsum : x 0 + x 1 + x 2 = 1) :
    rasulovField x = unitSumReducedField x := by
  have hx2 : x 2 = 1 - x 0 - x 1 := by linarith
  ext i
  fin_cases i
  · change rasulovField x 0 = unitSumReducedField x 0
    rw [rasulovField_zero, hx2]
    simp only [unitSumReducedField_apply, Matrix.cons_val_zero]
    ring
  · change rasulovField x 1 = unitSumReducedField x 1
    rw [rasulovField_one, hx2]
    simp only [unitSumReducedField_apply, Matrix.cons_val_one, Matrix.cons_val_zero]
    ring
  · change rasulovField x 2 = unitSumReducedField x 2
    rw [rasulovField_two]
    simp [unitSumReducedField_apply]

/-- Planar vector field in the transformed coordinates `(v₀, v₁) = (3x₀ + 3x₁, x₀ - x₁)`. -/
@[expose] noncomputable def vSystemField (v : ℝ × ℝ) : ℝ × ℝ :=
  ((3 / 4 : ℝ) * v.2 ^ 2 - (1 / 4 : ℝ) * v.1 ^ 2 - v.1 + 3,
    (1 / 2 : ℝ) * v.1 * v.2 - 3 * v.2)

theorem vSystemField_def (v : ℝ × ℝ) :
    vSystemField v =
      ((3 / 4 : ℝ) * v.2 ^ 2 - (1 / 4 : ℝ) * v.1 ^ 2 - v.1 + 3,
        (1 / 2 : ℝ) * v.1 * v.2 - 3 * v.2) :=
  rfl

@[simp, grind =]
theorem vSystemField_apply (v : ℝ × ℝ) :
    vSystemField v =
      ((3 / 4 : ℝ) * v.2 ^ 2 - (1 / 4 : ℝ) * v.1 ^ 2 - v.1 + 3,
        (1 / 2 : ℝ) * v.1 * v.2 - 3 * v.2) :=
  rfl

/-- Along any differentiable trajectory `(x₀, x₁)` solving the first two equations of system `(5)`,
the linear change of variables `v(t) = (3x₀(t) + 3x₁(t), x₀(t) - x₁(t))` satisfies
`v'(t) = vSystemField (v(t))`. -/
theorem hasDerivAt_vTransform {x₀ x₁ : ℝ → ℝ} {t : ℝ}
    (hx₀ : HasDerivAt x₀
      ((1 / 2 : ℝ) * x₀ t ^ 2 - x₁ t ^ 2 - x₀ t * x₁ t - 2 * x₀ t + x₁ t + 1 / 2) t)
    (hx₁ : HasDerivAt x₁
      (-x₀ t ^ 2 + (1 / 2 : ℝ) * x₁ t ^ 2 - x₀ t * x₁ t + x₀ t - 2 * x₁ t + 1 / 2) t) :
    HasDerivAt (fun s ↦ (3 * x₀ s + 3 * x₁ s, x₀ s - x₁ s))
      (vSystemField (3 * x₀ t + 3 * x₁ t, x₀ t - x₁ t)) t := by
  have hd : HasDerivAt (fun s ↦ (3 * x₀ s + 3 * x₁ s, x₀ s - x₁ s))
      (3 * ((1 / 2 : ℝ) * x₀ t ^ 2 - x₁ t ^ 2 - x₀ t * x₁ t - 2 * x₀ t + x₁ t + 1 / 2) +
        3 * (-x₀ t ^ 2 + (1 / 2 : ℝ) * x₁ t ^ 2 - x₀ t * x₁ t + x₀ t - 2 * x₁ t + 1 / 2),
       ((1 / 2 : ℝ) * x₀ t ^ 2 - x₁ t ^ 2 - x₀ t * x₁ t - 2 * x₀ t + x₁ t + 1 / 2) -
        (-x₀ t ^ 2 + (1 / 2 : ℝ) * x₁ t ^ 2 - x₀ t * x₁ t + x₀ t - 2 * x₁ t + 1 / 2)) t :=
    ((hx₀.const_mul 3).add (hx₁.const_mul 3)).prodMk (hx₀.sub hx₁)
  refine hd.congr_deriv ?_
  simp only [vSystemField_apply]
  ext <;> ring

/-- **Reduction to the Abel equation of the second kind**: if `(v₀, v₁)` solves the `(v₀, v₁)`
system at `t` with second derivative `v₁'' t`, then `Y = v₁' t` and `Y₂ = v₁'' t` (`= Y Y'`)
satisfy the Abel differential equation of the second kind
`v₁ Y₂ = (1/2) Y^2 - 4 v₁ Y + (3/8) v₁^4 - 6 v₁^2`. -/
theorem abelSecondKind_of_vSystem {v₀ v₁ v₁' v₁'' : ℝ → ℝ} {t : ℝ}
    (hv₀ : HasDerivAt v₀ ((3 / 4 : ℝ) * v₁ t ^ 2 - (1 / 4 : ℝ) * v₀ t ^ 2 - v₀ t + 3) t)
    (hv₁ : ∀ s, HasDerivAt v₁ (v₁' s) s)
    (hv₁_eq : ∀ s, v₁' s = (1 / 2 : ℝ) * v₀ s * v₁ s - 3 * v₁ s)
    (hv₁' : HasDerivAt v₁' (v₁'' t) t) :
    v₁ t * v₁'' t =
      (1 / 2 : ℝ) * v₁' t ^ 2 - 4 * v₁ t * v₁' t + (3 / 8 : ℝ) * v₁ t ^ 4 - 6 * v₁ t ^ 2 := by
  have hv₀_prod : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * v₀ s * v₁ s - 3 * v₁ s)
      (((1 / 2 : ℝ) * ((3 / 4 : ℝ) * v₁ t ^ 2 - (1 / 4 : ℝ) * v₀ t ^ 2 - v₀ t + 3)) * v₁ t +
        (1 / 2 : ℝ) * v₀ t * v₁' t - 3 * v₁' t) t := by
    have h1 := ((hv₀.const_mul (1 / 2 : ℝ)).mul (hv₁ t)).sub ((hv₁ t).const_mul 3)
    refine h1.congr_deriv ?_
    ring
  have hv₁_eq_fun : v₁' = fun s ↦ (1 / 2 : ℝ) * v₀ s * v₁ s - 3 * v₁ s := funext hv₁_eq
  rw [hv₁_eq_fun] at hv₁'
  have hv₁''_eq : v₁'' t =
      ((1 / 2 : ℝ) * ((3 / 4 : ℝ) * v₁ t ^ 2 - (1 / 4 : ℝ) * v₀ t ^ 2 - v₀ t + 3)) * v₁ t +
        (1 / 2 : ℝ) * v₀ t * v₁' t - 3 * v₁' t :=
    hv₁'.unique hv₀_prod
  have hlin : v₀ t * v₁ t = 2 * v₁' t + 6 * v₁ t := by
    have h := hv₁_eq t
    linarith
  have hv₀_sq : (v₀ t * v₁ t) ^ 2 = (2 * v₁' t + 6 * v₁ t) ^ 2 := by rw [hlin]
  have h1 : v₁ t * v₁'' t =
      (3 / 8 : ℝ) * v₁ t ^ 4 - (1 / 8 : ℝ) * (v₀ t * v₁ t) ^ 2 -
        (1 / 2 : ℝ) * (v₀ t * v₁ t) * v₁ t +
        (3 / 2 : ℝ) * v₁ t ^ 2 + (1 / 2 : ℝ) * (v₀ t * v₁ t) * v₁' t - 3 * v₁ t * v₁' t := by
    rw [hv₁''_eq]
    ring
  rw [h1, hv₀_sq, hlin]
  ring

end UnitSumAndAbel

end Papers.arxiv_2211_06186

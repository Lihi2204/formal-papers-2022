module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abha Tripathi, S. P. Tiwari, J. Kavikumar,
   "Granular F-transform and its application", arXiv:2211.09700 (v1),
   https://arxiv.org/abs/2211.09700. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_09700.PreyPredatorEquilibria
public import PaperLib.Analysis.ODE.LocalStability

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Variational Matrix, Boundary Instability, and Local Stability Examples

First part of Section 4.2(b) (`abb.tex:482-753`, plus dynamical Theorem 4.1 equivalences) of
`arXiv:2211.09700v1` (*Granular $F$-transform and its application* by Abha Tripathi, S. P. Tiwari,
and J. Kavikumar), formalized under standard Lean axioms. Theorem 4.2 (`abb.tex:754-790`) is
formalized in `Papers.arxiv_2211_09700.PreyPredatorLyapunov`.

## Main declarations

- **Fréchet derivative and Theorem 4.1 dynamical equivalences**:
  `hasFDerivAt_preyPredatorField`, `hasFDerivAt_hmfPreyPredatorField`,
  `exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt`,
  `isFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable`,
  `isDecoupledFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable`,
  `IsLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable`,
  `IsDecoupledLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable`.
- **Boundary instability (i)–(iv) and fuzzy/crisp Hurwitz criteria + Examples 4.1–4.3 (v)–(vii)**:
  `charpoly_jacobian_eqE0`–`charpoly_jacobian_eqE3`, `boundary_equilibria_not_isHurwitzStable`,
  `isFuzzyUnstable_boundary_equilibria`, `isDecoupledFuzzyUnstable_boundary_equilibria`,
  `isHurwitzStable_jacobian_eqE4_iff`–`isHurwitzStable_jacobian_eqE6_iff`,
  `isLocallyAsymptoticallyFuzzyStable_eqE4_iff`–`isLocallyAsymptoticallyFuzzyStable_eqE6_iff`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE4_iff`–
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE6_iff`, `example41Coeff`–`example43Coeff`,
  `example4_1_fuzzyStable_and_table1`–`example4_3_fuzzyStable_and_table3`,
  `example4_1_decoupledFuzzyStable`–`example4_3_decoupledFuzzyStable`.
- **Interior equilibrium $E_7$ (viii), Example 4.4, and non-crisp $\widehat{E}_7$
  witnesses**:
  `det_jacobian_eqE7`, `isHurwitzStable_jacobian_eqE7_iff`,
  `isHurwitzStable_jacobian_eqE7_of_ge_one`, `isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`,
  `stableEqE7Coeff`, `stableEqE7Coeff_isPositive_and_fuzzyStable`,
  `decoupledStableEqE7Coeff`, `decoupledStableEqE7Coeff_isPositive_and_decoupledFuzzyStable`,
  `erratum_eqE7_hurwitz_a1a3_counterexample`, `example44Coeff`,
  `example4_4_hurwitzStable_core_and_lower`, `erratum_example4_4_unstable_at_upper_cut`.

## Source correspondence

From `abb.tex` (`arXiv:2211.09700v1`):
- Theorem 4.1 dynamical equivalences (`abb.tex:475-479`):
  `isFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable`,
  `isDecoupledFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable`,
  `IsLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable`,
  `IsDecoupledLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable`.
- Variational matrices (`abb.tex:482-505`):
  `hasFDerivAt_preyPredatorField`, `hasFDerivAt_hmfPreyPredatorField`.
- Items (i)–(iv) (`abb.tex:506-514`): `charpoly_jacobian_eqE0`–`charpoly_jacobian_eqE3`,
  `boundary_equilibria_not_isHurwitzStable`, `isFuzzyUnstable_boundary_equilibria`,
  `isDecoupledFuzzyUnstable_boundary_equilibria`.
- Item (v) and Example 4.1 (`abb.tex:515-551`):
  `isHurwitzStable_jacobian_eqE4_iff`, `isLocallyAsymptoticallyFuzzyStable_eqE4_iff`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE4_iff`, `example4_1_fuzzyStable_and_table1`,
  `example4_1_decoupledFuzzyStable`.
- Item (vi) and Example 4.2 (`abb.tex:571-608`):
  `isHurwitzStable_jacobian_eqE5_iff`, `isLocallyAsymptoticallyFuzzyStable_eqE5_iff`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE5_iff`, `example4_2_fuzzyStable_and_table2`,
  `example4_2_decoupledFuzzyStable`.
- Item (vii) and Example 4.3 (`abb.tex:629-665`):
  `isHurwitzStable_jacobian_eqE6_iff`, `isLocallyAsymptoticallyFuzzyStable_eqE6_iff`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE6_iff`, `example4_3_fuzzyStable_and_table3`,
  `example4_3_decoupledFuzzyStable`.
- Item (viii) and Example 4.4 (`abb.tex:685-733`):
  `det_jacobian_eqE7`, `isHurwitzStable_jacobian_eqE7_iff`,
  `isHurwitzStable_jacobian_eqE7_of_ge_one`, `isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`,
  `isDecoupledLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`,
  `stableEqE7Coeff_isPositive_and_fuzzyStable`,
  `decoupledStableEqE7Coeff_isPositive_and_decoupledFuzzyStable`,
  `erratum_eqE7_hurwitz_a1a3_counterexample`,
  `example4_4_hurwitzStable_core_and_lower`, `erratum_example4_4_unstable_at_upper_cut`.

## Formalization Notes

1. In item (viii) (`abb.tex:689, 695`), `a₁ * a₃ ≥ 1` does not suffice for Routh–Hurwitz stability
   of $E_7$ (`erratum_eqE7_hurwitz_a1a3_counterexample`); `a₃ ≥ 1` gives valid crisp and fuzzy
   sufficient criteria (`isHurwitzStable_jacobian_eqE7_of_ge_one`,
   `isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one`).
2. In Example 4.4 (`abb.tex:697-733`), at `(α, μ) = (0, 1)`, `a₄ + a₅ = 8 < 9√2 = a₃√(a₁a₂)`, so
   `det J(E_7) > 0` and $E_7$ is unstable (`erratum_example4_4_unstable_at_upper_cut`). See
   `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2211_09700

open NumericalAnalysis Polynomial

/-! ### Variational matrix as exact Fréchet derivative -/

private lemma forall_fin_three' {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption⟩

/-- The variational matrix `preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x` is the exact
Fréchet derivative of `preyPredatorField a₁ a₂ a₃ a₄ a₅` at every state `x : Fin 3 → ℝ`. -/
theorem hasFDerivAt_preyPredatorField (a₁ a₂ a₃ a₄ a₅ : ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (preyPredatorField a₁ a₂ a₃ a₄ a₅)
      (LinearMap.toContinuousLinearMap
        (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x).mulVecLin) x := by
  let L := LinearMap.toContinuousLinearMap (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ x).mulVecLin
  let p₀ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
  let p₁ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
  let p₂ : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 2
  have hp₀ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 0) p₀ x := p₀.hasFDerivAt
  have hp₁ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 1) p₁ x := p₁.hasFDerivAt
  have hp₂ : HasFDerivAt (fun y : Fin 3 → ℝ ↦ y 2) p₂ x := p₂.hasFDerivAt
  have hpi : ∀ i : Fin 3, HasFDerivAt (fun y ↦ preyPredatorField a₁ a₂ a₃ a₄ a₅ y i)
      ((ContinuousLinearMap.proj i).comp L) x := by
    rw [forall_fin_three']
    refine ⟨?_, ?_, ?_⟩
    · have h0 := (((hp₀.const_mul a₁).mul ((hasFDerivAt_const (1 : ℝ) x).sub hp₀)).sub
        (hp₀.mul hp₂)).add ((hp₀.mul hp₁).mul hp₂)
      have h0' : HasFDerivAt (fun y ↦ preyPredatorField a₁ a₂ a₃ a₄ a₅ y 0) _ x :=
        h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
      refine h0'.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [L, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · have h1 := (((hp₁.const_mul a₂).mul ((hasFDerivAt_const (1 : ℝ) x).sub hp₁)).sub
        (hp₁.mul hp₂)).add ((hp₀.mul hp₁).mul hp₂)
      have h1' : HasFDerivAt (fun y ↦ preyPredatorField a₁ a₂ a₃ a₄ a₅ y 1) _ x :=
        h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp)
      refine h1'.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [L, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
    · have h2 := (((hp₂.mul hp₂).const_mul (-a₃)).add
        ((hp₀.const_mul a₄).mul hp₂)).add ((hp₁.const_mul a₅).mul hp₂)
      have h2' : HasFDerivAt (fun y ↦ preyPredatorField a₁ a₂ a₃ a₄ a₅ y 2) _ x :=
        h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by simp [sq])
      refine h2'.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp [L, p₀, p₁, p₂, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring
  exact (hasFDerivAt_pi.mpr hpi).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by ext i; rfl)

/-- HMF variational matrix (`abb.tex:492-504`) as Fréchet derivative of
`hmfPreyPredatorField`. -/
theorem hasFDerivAt_hmfPreyPredatorField (a : Fin 5 → FuzzyNumber) (α : ℝ)
    (μa : Fin 5 → ℝ) (x : Fin 3 → ℝ) :
    HasFDerivAt (hmfPreyPredatorField a α μa)
      (LinearMap.toContinuousLinearMap
        (hmfPreyPredatorJacobian a α μa x).mulVecLin) x := by
  rw [hmfPreyPredatorField_def, hmfPreyPredatorJacobian_def]
  exact hasFDerivAt_preyPredatorField _ _ _ _ _ x

/-- Poincaré–Lyapunov nonlinear local exponential ODE decay around any Hurwitz-stable equilibrium
of `preyPredatorField`. -/
theorem exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt
    {a₁ a₂ a₃ a₄ a₅ : ℝ} {xe : Fin 3 → ℝ} {r : ℝ} (hr : 0 < r)
    (hstab : IsPointwiseHurwitzStableAt a₁ a₂ a₃ a₄ a₅ xe) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ γ > (0 : ℝ),
      ∀ x : ℝ → Fin 3 → ℝ, ContinuousOn x (Set.Ici 0) →
        (∀ t ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt x (preyPredatorField a₁ a₂ a₃ a₄ a₅ (x t)) (Set.Ici 0) t) →
        ‖x 0 - xe‖ < δ →
        ∀ t ≥ (0 : ℝ), ‖x t - xe‖ < r ∧
          ‖x t - xe‖ ≤ K * Real.exp (-γ * t) * ‖x 0 - xe‖ := by
  obtain ⟨heq, hJ⟩ := (isPointwiseHurwitzStableAt_def a₁ a₂ a₃ a₄ a₅ xe).mp hstab
  exact ODE.exists_ball_localExpDecay_of_hasFDerivAt_matrix_isHurwitzStable hr
    ((isPreyPredatorEquilibrium_def a₁ a₂ a₃ a₄ a₅ xe).mp heq)
    (hasFDerivAt_preyPredatorField a₁ a₂ a₃ a₄ a₅ xe) hJ

private lemma isHurwitzStable_iff_isUniformlyAsymptoticallyStable {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) :
    A.IsHurwitzStable ↔
      ODE.IsUniformlyAsymptoticallyStable (LinearMap.toContinuousLinearMap A.mulVecLin) 0 0 := by
  set L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) := LinearMap.toContinuousLinearMap A.mulVecLin
  constructor
  · intro hA
    exact ODE.isUniformlyAsymptoticallyStable_of_isHurwitzStable
      ((Matrix.isHurwitzStable_toContinuousLinearMap_mulVecLin_iff A).mpr hA)
      (ODE.isLinearSol_zero_zero L)
  · intro huas
    by_contra hnot
    obtain ⟨z, hz_root, hz_re⟩ : ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ 0 ≤ z.re := by
      simpa [Matrix.isHurwitzStable_iff] using hnot
    have haeval : Polynomial.aeval z A.charpoly = (A.map (algebraMap ℝ ℂ)).charpoly.eval z := by
      rw [Matrix.charpoly_map, Polynomial.eval_map_algebraMap]
    rw [haeval, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hz_root
    obtain ⟨v, hv_ne, hmv0⟩ := hz_root
    have hmv : (A.map (algebraMap ℝ ℂ)).mulVec v = z • v := by
      simpa [Matrix.sub_mulVec, Matrix.scalar_apply, sub_eq_zero, eq_comm] using hmv0
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
    obtain ⟨_, δ₀, hδ₀, hattr⟩ := ODE.isUniformlyAsymptoticallyStable_iff.mp huas
    set c : ℝ := δ₀ / (2 * (‖v‖ + 1))
    have hc : 0 < c := by positivity
    set w : Fin m → ℂ := fun j ↦ (c : ℂ) * v j
    have hw_ne : w i₀ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hc.ne') hi₀
    have hw_norm_lt : ‖w‖ < δ₀ := by
      have hle : ‖w‖ ≤ c * ‖v‖ := by
        rw [pi_norm_le_iff_of_nonneg (mul_nonneg hc.le (norm_nonneg v))]
        intro j
        simpa [w, abs_of_pos hc] using mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) hc.le
      have hlt : c * ‖v‖ < δ₀ := by
        dsimp only [c]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith [norm_nonneg v]
      exact hle.trans_lt hlt
    set u : Fin m → ℝ := fun j ↦ (w j).re
    set q : Fin m → ℝ := fun j ↦ (w j).im
    have heig_re_im : ∀ j : Fin m,
        (∑ k : Fin m, A j k * u k = z.re * u j - z.im * q j) ∧
        (∑ k : Fin m, A j k * q k = z.im * u j + z.re * q j) := fun j ↦ by
      have hj := congr_fun hmv j
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Complex.coe_algebraMap,
        Pi.smul_apply, smul_eq_mul] at hj
      have hjw : ∑ k : Fin m, (A j k : ℂ) * w k = z * w j := by
        calc ∑ k : Fin m, (A j k : ℂ) * w k
            = (c : ℂ) * ∑ k : Fin m, (A j k : ℂ) * v k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by dsimp only [w]; ring
          _ = z * w j := by rw [hj]; dsimp only [w]; ring
      have hre := congrArg Complex.re hjw
      have him := congrArg Complex.im hjw
      simp only [Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero] at hre him
      exact ⟨hre, by dsimp only [u, q]; linarith⟩
    set y₁ : ℝ → Fin m → ℝ := fun t j ↦
      Real.exp (z.re * t) * (Real.cos (z.im * t) * u j - Real.sin (z.im * t) * q j)
    set y₂ : ℝ → Fin m → ℝ := fun t j ↦
      Real.exp (z.re * t) * (Real.sin (z.im * t) * u j + Real.cos (z.im * t) * q j)
    have hderiv_base : ∀ t : ℝ,
        HasDerivAt (fun τ ↦ Real.exp (z.re * τ)) (z.re * Real.exp (z.re * t)) t ∧
        HasDerivAt (fun τ ↦ Real.cos (z.im * τ)) (-z.im * Real.sin (z.im * t)) t ∧
        HasDerivAt (fun τ ↦ Real.sin (z.im * τ)) (z.im * Real.cos (z.im * t)) t := fun t ↦
      ⟨(((hasDerivAt_id t).const_mul z.re).exp).congr_deriv (by simp [mul_comm]),
       (((hasDerivAt_id t).const_mul z.im).cos).congr_deriv (by simp; ring),
       (((hasDerivAt_id t).const_mul z.im).sin).congr_deriv (by simp; ring)⟩
    have hsol₁ : ODE.IsLinearSol L 0 y₁ := by
      rw [ODE.isLinearSol_iff]; intro t; rw [hasDerivAt_pi]; intro j
      obtain ⟨hexp, hcos, hsin⟩ := hderiv_base t
      refine (hexp.mul ((hcos.mul_const (u j)).sub (hsin.mul_const (q j)))).congr_deriv ?_
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Pi.zero_apply, Pi.sub_apply, add_zero]
      have hsum : ∑ k : Fin m, A j k * y₁ t k =
          Real.exp (z.re * t) * (Real.cos (z.im * t) * ∑ k : Fin m, A j k * u k -
            Real.sin (z.im * t) * ∑ k : Fin m, A j k * q k) := by
        simp only [y₁, Finset.mul_sum, mul_sub]; rw [Finset.sum_sub_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ by ring)
      rw [hsum, (heig_re_im j).1, (heig_re_im j).2]; ring
    have hsol₂ : ODE.IsLinearSol L 0 y₂ := by
      rw [ODE.isLinearSol_iff]; intro t; rw [hasDerivAt_pi]; intro j
      obtain ⟨hexp, hcos, hsin⟩ := hderiv_base t
      refine (hexp.mul ((hsin.mul_const (u j)).add (hcos.mul_const (q j)))).congr_deriv ?_
      simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
        dotProduct, Pi.zero_apply, Pi.add_apply, add_zero]
      have hsum : ∑ k : Fin m, A j k * y₂ t k =
          Real.exp (z.re * t) * (Real.sin (z.im * t) * ∑ k : Fin m, A j k * u k +
            Real.cos (z.im * t) * ∑ k : Fin m, A j k * q k) := by
        simp only [y₂, Finset.mul_sum, mul_add]; rw [Finset.sum_add_distrib]
        congr 1 <;> (refine Finset.sum_congr rfl fun k _ ↦ by ring)
      rw [hsum, (heig_re_im j).1, (heig_re_im j).2]; ring
    have hy₁0 : ‖y₁ 0 - 0‖ < δ₀ := by
      have hle : ‖y₁ 0 - 0‖ ≤ ‖w‖ := by
        rw [sub_zero, pi_norm_le_iff_of_nonneg (norm_nonneg w)]; intro j
        simpa [y₁, u] using (Complex.abs_re_le_norm (w j)).trans (norm_le_pi_norm w j)
      exact hle.trans_lt hw_norm_lt
    have hy₂0 : ‖y₂ 0 - 0‖ < δ₀ := by
      have hle : ‖y₂ 0 - 0‖ ≤ ‖w‖ := by
        rw [sub_zero, pi_norm_le_iff_of_nonneg (norm_nonneg w)]; intro j
        simpa [y₂, q] using (Complex.abs_im_le_norm (w j)).trans (norm_le_pi_norm w j)
      exact hle.trans_lt hw_norm_lt
    have hpos_sq : 0 < (u i₀) ^ 2 + (q i₀) ^ 2 := by
      by_contra hle
      have hu0 : u i₀ = 0 := by nlinarith [sq_nonneg (u i₀), sq_nonneg (q i₀)]
      have hq0 : q i₀ = 0 := by nlinarith [sq_nonneg (u i₀), sq_nonneg (q i₀)]
      exact hw_ne (Complex.ext hu0 hq0)
    set ε : ℝ := Real.sqrt (((u i₀) ^ 2 + (q i₀) ^ 2) / 3)
    have hε : 0 < ε := Real.sqrt_pos.mpr (by positivity)
    obtain ⟨T, hT, hsmall⟩ := hattr ε hε
    have hb₁ : |y₁ T i₀| < ε :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₁ T) i₀)
        (by simpa using hsmall 0 y₁ hsol₁ hy₁0 T (by linarith))
    have hb₂ : |y₂ T i₀| < ε :=
      lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y₂ T) i₀)
        (by simpa using hsmall 0 y₂ hsol₂ hy₂0 T (by linarith))
    have hsq_lt : (y₁ T i₀) ^ 2 + (y₂ T i₀) ^ 2 < 2 * ε ^ 2 := by
      have hs1 : (y₁ T i₀) ^ 2 < ε ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hb₁ (abs_nonneg _) two_ne_zero
      have hs2 : (y₂ T i₀) ^ 2 < ε ^ 2 := by
        simpa [sq_abs] using pow_lt_pow_left₀ hb₂ (abs_nonneg _) two_ne_zero
      linarith
    have hε_sq : ε ^ 2 = ((u i₀) ^ 2 + (q i₀) ^ 2) / 3 := Real.sq_sqrt (by positivity)
    have hexp_ge : 1 ≤ (Real.exp (z.re * T)) ^ 2 := by
      have h1 : 1 ≤ Real.exp (z.re * T) := Real.one_le_exp (mul_nonneg hz_re hT)
      nlinarith
    have hid : (y₁ T i₀) ^ 2 + (y₂ T i₀) ^ 2 =
        (Real.exp (z.re * T)) ^ 2 * ((u i₀) ^ 2 + (q i₀) ^ 2) := by
      calc (y₁ T i₀) ^ 2 + (y₂ T i₀) ^ 2
          = (Real.exp (z.re * T)) ^ 2 *
              ((Real.cos (z.im * T)) ^ 2 + (Real.sin (z.im * T)) ^ 2) *
              ((u i₀) ^ 2 + (q i₀) ^ 2) := by dsimp only [y₁, y₂]; ring
        _ = (Real.exp (z.re * T)) ^ 2 * ((u i₀) ^ 2 + (q i₀) ^ 2) := by
              rw [Real.cos_sq_add_sin_sq, mul_one]
    nlinarith

/-- Theorem 4.1 (linear part, `abb.tex:475-479`): a fuzzy matrix `M` is fuzzy
Hurwitz stable (`IsFuzzyMatrixStable M`) if and only if for every `(α, μ) ∈ [0, 1]²`, the origin
of the specialized HMF linear ODE `y' = (hmfMatrix M α μ) y` is uniformly asymptotically stable
(`ODE.IsUniformlyAsymptoticallyStable`). -/
theorem isFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable {m : ℕ}
    (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        ODE.IsUniformlyAsymptoticallyStable
          (LinearMap.toContinuousLinearMap (hmfMatrix M α μ).mulVecLin) 0 0 := by
  rw [isFuzzyMatrixStable_def]
  exact forall₂_congr fun α _ ↦ forall₂_congr fun μ _ ↦
    isHurwitzStable_iff_isUniformlyAsymptoticallyStable (hmfMatrix M α μ)

/-- Theorem 4.1 (nonlinear dynamical implication, `abb.tex:475-479`): if `xe` is
locally asymptotically fuzzy stable (`IsLocallyAsymptoticallyFuzzyStable a xe`), then for every
`(α, μ) ∈ [0, 1]²`, `xe α μ` is dynamically locally asymptotically stable (both Lyapunov stable
and locally attractive) for the HMF prey-predator ODE `hmfPreyPredatorField a α (fun _ ↦ μ)`. -/
theorem IsLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → ℝ → Fin 3 → ℝ}
    (hstab : IsLocallyAsymptoticallyFuzzyStable a xe) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      IsDynamicallyLocallyAsymptoticallyStable
        (hmfPreyPredatorField a α (fun _ ↦ μ)) (xe α μ) := by
  intro α hα μ hμ
  rw [isDynamicallyLocallyAsymptoticallyStable_def]
  have hpt := (isLocallyAsymptoticallyFuzzyStable_iff a xe).mp hstab α hα μ hμ
  refine ⟨((isLocallyAsymptoticallyFuzzyStable_def a xe).mp hstab α hα μ hμ).1,
    fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, _, _, _, _, hdec⟩ :=
      exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt hε hpt
    refine ⟨δ, hδ.1, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
    rw [hmfPreyPredatorField_def] at hx_deriv
    exact (hdec x hx_cont hx_deriv hx0 t ht).1
  · obtain ⟨δ₀, hδ₀, K, hK, γ, hγ, hdec⟩ :=
      exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt zero_lt_one hpt
    refine ⟨δ₀, hδ₀.1, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
    rw [hmfPreyPredatorField_def] at hx_deriv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-γ * t) * ‖x 0 - xe α μ‖)
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) Filter.tendsto_id)
      simpa using (hexp.const_mul K).mul_const ‖x 0 - xe α μ‖
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ norm_nonneg _⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hdec x hx_cont hx_deriv hx0 t ht).2⟩) hzero

/-! ### Items (i)–(iv): Boundary characteristic polynomials and fuzzy instability -/

/-- (i) Characteristic polynomial at $E_0 = (0, 0, 0)$ (`abb.tex:507-508`): eigenvalues
`0, a₁, a₂`. -/
theorem charpoly_jacobian_eqE0 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE0).charpoly =
      X * (X - C a₁) * (X - C a₂) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp [map_add, map_mul]; ring

/-- (ii) Characteristic polynomial at $E_1 = (1, 0, 0)$ (`abb.tex:509-510`): eigenvalues
`-a₁, a₂, a₄`. -/
theorem charpoly_jacobian_eqE1 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE1).charpoly =
      (X + C a₁) * (X - C a₂) * (X - C a₄) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp [map_add, map_mul, map_ofNat]; ring

/-- (iii) Characteristic polynomial at $E_2 = (0, 1, 0)$ (`abb.tex:511-512`): eigenvalues
`a₁, -a₂, a₅`. -/
theorem charpoly_jacobian_eqE2 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE2).charpoly =
      (X - C a₁) * (X + C a₂) * (X - C a₅) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp [map_add, map_mul, map_ofNat]; ring

/-- (iv) Characteristic polynomial at $E_3 = (1, 1, 0)$ (`abb.tex:513-514`): eigenvalues
`-a₁, -a₂, a₄ + a₅`. -/
theorem charpoly_jacobian_eqE3 (a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE3).charpoly =
      (X + C a₁) * (X + C a₂) * (X - C (a₄ + a₅)) := by
  rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
  simp [map_add, map_mul, map_ofNat]; ring

/-- Boundary equilibria $E_0, E_1, E_2, E_3$ are all non-Hurwitz for positive parameters. -/
theorem boundary_equilibria_not_isHurwitzStable {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE0).IsHurwitzStable ∧
      ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE1).IsHurwitzStable ∧
      ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE2).IsHurwitzStable ∧
      ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ eqE3).IsHurwitzStable := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hn := Matrix.isHurwitzStable_iff.mp h (a₁ : ℂ) (by rw [charpoly_jacobian_eqE0]; simp)
    simp only [Complex.ofReal_re] at hn; linarith
  · have hn := Matrix.isHurwitzStable_iff.mp h (a₂ : ℂ) (by rw [charpoly_jacobian_eqE1]; simp)
    simp only [Complex.ofReal_re] at hn; linarith
  · have hn := Matrix.isHurwitzStable_iff.mp h (a₁ : ℂ) (by rw [charpoly_jacobian_eqE2]; simp)
    simp only [Complex.ofReal_re] at hn; linarith
  · have hn := Matrix.isHurwitzStable_iff.mp h ((a₄ + a₅ : ℝ) : ℂ)
      (by rw [charpoly_jacobian_eqE3]; simp)
    simp only [Complex.ofReal_re] at hn; linarith

/-- Fuzzy instability of $E_0, E_1, E_2, E_3$ (`abb.tex:507-514`) for any positive fuzzy
parameters `a : Fin 5 → FuzzyNumber`. -/
theorem isFuzzyUnstable_boundary_equilibria {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsFuzzyUnstable a (fun _ _ ↦ eqE0) ∧
      IsFuzzyUnstable a (fun _ _ ↦ eqE1) ∧
      IsFuzzyUnstable a (fun _ _ ↦ eqE2) ∧
      IsFuzzyUnstable a (fun _ _ ↦ eqE3) := by
  simp only [isFuzzyUnstable_def]
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hp : ∀ k, 0 < (a k).hmf 0 0 := fun k ↦ (ha k).hmf_pos 0 h0
  refine ⟨⟨0, h0, 0, h0, ((a 0).hmf 0 0 : ℂ), ?_, by simp only [Complex.ofReal_re]; exact hp 0⟩,
    ⟨0, h0, 0, h0, ((a 1).hmf 0 0 : ℂ), ?_, by simp only [Complex.ofReal_re]; exact hp 1⟩,
    ⟨0, h0, 0, h0, ((a 0).hmf 0 0 : ℂ), ?_, by simp only [Complex.ofReal_re]; exact hp 0⟩,
    ⟨0, h0, 0, h0, (((a 3).hmf 0 0 + (a 4).hmf 0 0 : ℝ) : ℂ), ?_,
      by simp only [Complex.ofReal_re]; exact add_pos (hp 3) (hp 4)⟩⟩
  · rw [hmfPreyPredatorJacobian_def, charpoly_jacobian_eqE0]; simp
  · rw [hmfPreyPredatorJacobian_def, charpoly_jacobian_eqE1]; simp
  · rw [hmfPreyPredatorJacobian_def, charpoly_jacobian_eqE2]; simp
  · rw [hmfPreyPredatorJacobian_def, charpoly_jacobian_eqE3]; simp

/-! ### Items (v)–(vii): Routh–Hurwitz criteria and Examples 4.1–4.3 for $E_4, E_5, E_6$ -/

private lemma block_hurwitz_iff {M : Matrix (Fin 3) (Fin 3) ℝ} {lam τ δ : ℝ}
    (hτ : τ < 0) (htr : M.trace = lam + τ)
    (hpms : M.principalMinorSum 2 = lam * τ + δ) (hdet : M.det = lam * δ) :
    M.IsHurwitzStable ↔ 0 < δ ∧ lam < 0 := by
  rw [Matrix.isHurwitzStable_fin_three_iff_minimal, htr, hpms, hdet]
  constructor
  · rintro ⟨_, hdet_neg, hrh⟩
    have hgap : 0 < -τ * (lam ^ 2 + lam * τ + δ) := by linarith
    have hquad : 0 < lam ^ 2 + lam * τ + δ :=
      (mul_pos_iff_of_pos_left (neg_pos.mpr hτ)).mp hgap
    have hlam : lam < 0 := by
      by_contra hge
      push Not at hge
      rcases eq_or_lt_of_le hge with rfl | hpos
      · simp at hdet_neg
      · have hδ_neg : δ < 0 := by nlinarith
        nlinarith
    exact ⟨by nlinarith, hlam⟩
  · rintro ⟨hδ, hlam⟩
    refine ⟨by linarith, mul_neg_of_neg_of_pos hlam hδ, ?_⟩
    have hquad : 0 < lam ^ 2 + lam * τ + δ :=
      add_pos (add_pos (sq_pos_of_neg hlam) (mul_pos_of_neg_of_neg hlam hτ)) hδ
    have hprod : 0 < -τ * (lam ^ 2 + lam * τ + δ) := mul_pos (neg_pos.mpr hτ) hquad
    linarith [show lam * δ - (lam + τ) * (lam * τ + δ) = -τ * (lam ^ 2 + lam * τ + δ) by ring]

/-- (v) Exact Routh–Hurwitz local stability criterion for $E_4$ (`abb.tex:515-517`). -/
theorem isHurwitzStable_jacobian_eqE4_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (_ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (_ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE4 a₂ a₃ a₅)).IsHurwitzStable ↔
      a₁ < a₂ * a₅ ^ 2 / (a₂ * a₃ + a₅) ^ 2 := by
  set M := preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE4 a₂ a₃ a₅)
  set D := a₂ * a₃ + a₅
  have hD : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD.ne'
  set lam := a₁ - a₂ * a₅ ^ 2 / D ^ 2
  set τ := -(a₂ * (a₂ * a₃ / D) + a₃ * (a₂ * a₅ / D))
  set δ := (a₂ * a₃ / D) * (a₂ * a₅ / D) * D
  have hτ : τ < 0 := neg_lt_zero.mpr (by positivity)
  have hδ : 0 < δ := by positivity
  have htr : M.trace = lam + τ := by
    rw [Matrix.trace_fin_three]; dsimp only [M, lam, τ, D]; simp; field_simp; ring
  have hpms : M.principalMinorSum 2 = lam * τ + δ := by
    rw [Matrix.principalMinorSum_two_fin_three]; dsimp only [M, lam, τ, δ, D]; simp
    field_simp; ring
  have hdet : M.det = lam * δ := by
    rw [Matrix.det_fin_three]; dsimp only [M, lam, δ, D]; simp; field_simp; ring
  rw [block_hurwitz_iff hτ htr hpms hdet]
  exact ⟨fun h ↦ sub_neg.mp h.2, fun h ↦ ⟨hδ, sub_neg.mpr h⟩⟩

/-- (vi) Exact Routh–Hurwitz local stability criterion for $E_5$ (`abb.tex:571-574`). -/
theorem isHurwitzStable_jacobian_eqE5_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (_ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (_ha₅ : 0 < a₅) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE5 a₁ a₃ a₄)).IsHurwitzStable ↔
      a₂ < a₁ * a₄ ^ 2 / (a₁ * a₃ + a₄) ^ 2 := by
  set M := preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE5 a₁ a₃ a₄)
  set D := a₁ * a₃ + a₄
  have hD : 0 < D := by positivity
  have hD_ne : D ≠ 0 := hD.ne'
  set lam := a₂ - a₁ * a₄ ^ 2 / D ^ 2
  set τ := -(a₁ * (a₁ * a₃ / D) + a₃ * (a₁ * a₄ / D))
  set δ := (a₁ * a₃ / D) * (a₁ * a₄ / D) * D
  have hτ : τ < 0 := neg_lt_zero.mpr (by positivity)
  have hδ : 0 < δ := by positivity
  have htr : M.trace = lam + τ := by
    rw [Matrix.trace_fin_three]; dsimp only [M, lam, τ, D]; simp; field_simp; ring
  have hpms : M.principalMinorSum 2 = lam * τ + δ := by
    rw [Matrix.principalMinorSum_two_fin_three]; dsimp only [M, lam, τ, δ, D]; simp
    field_simp; ring
  have hdet : M.det = lam * δ := by
    rw [Matrix.det_fin_three]; dsimp only [M, lam, δ, D]; simp; field_simp; ring
  rw [block_hurwitz_iff hτ htr hpms hdet]
  exact ⟨fun h ↦ sub_neg.mp h.2, fun h ↦ ⟨hδ, sub_neg.mpr h⟩⟩

/-- (vii) Exact Routh–Hurwitz local stability criterion for $E_6$ (`abb.tex:629-632`). -/
theorem isHurwitzStable_jacobian_eqE6_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE6 a₃ a₄ a₅)).IsHurwitzStable ↔
      (a₄ + a₅) ^ 2 / a₃ ^ 2 < a₁ * a₂ := by
  set M := preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE6 a₃ a₄ a₅)
  have ha₃_ne : a₃ ≠ 0 := ha₃.ne'
  set lam := -(a₄ + a₅)
  set τ := -(a₁ + a₂)
  set δ := a₁ * a₂ - (a₄ + a₅) ^ 2 / a₃ ^ 2
  have hlam : lam < 0 := by dsimp only [lam]; linarith
  have hτ : τ < 0 := by dsimp only [τ]; linarith
  have htr : M.trace = lam + τ := by
    rw [Matrix.trace_fin_three]; dsimp only [M, lam, τ]; simp; field_simp; ring
  have hpms : M.principalMinorSum 2 = lam * τ + δ := by
    rw [Matrix.principalMinorSum_two_fin_three]; dsimp only [M, lam, τ, δ]; simp; field_simp; ring
  have hdet : M.det = lam * δ := by
    rw [Matrix.det_fin_three]; dsimp only [M, lam, δ]; simp; field_simp; ring
  rw [block_hurwitz_iff hτ htr hpms hdet]
  exact ⟨fun h ↦ sub_pos.mp h.1, fun h ↦ ⟨sub_pos.mpr h, hlam⟩⟩

/-- (v) General fuzzy-parameter local stability criterion for $\widehat{E}_4$ (`abb.tex:517`):
for positive fuzzy parameters `a`, $\widehat{E}_4$ is locally asymptotically fuzzy stable iff
`(a 0).hmf α μ < (a 1).hmf α μ * ((a 4).hmf α μ)² /`
`((a 1).hmf α μ * (a 2).hmf α μ + (a 4).hmf α μ)²` across all `(α, μ) ∈ [0, 1]²`. -/
theorem isLocallyAsymptoticallyFuzzyStable_eqE4_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsLocallyAsymptoticallyFuzzyStable a
        (fun α μ ↦ eqE4 ((a 1).hmf α μ) ((a 2).hmf α μ) ((a 4).hmf α μ)) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        (a 0).hmf α μ < (a 1).hmf α μ * ((a 4).hmf α μ) ^ 2 /
          ((a 1).hmf α μ * (a 2).hmf α μ + (a 4).hmf α μ) ^ 2 := by
  rw [isLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μ hμ ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α μ := fun k ↦ (ha k).hmf_pos α hμ
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE4 _ _ (hp 1) (hp 2) (hp 4))]
  exact isHurwitzStable_jacobian_eqE4_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

/-- (vi) General fuzzy-parameter local stability criterion for $\widehat{E}_5$ (`abb.tex:574`):
for positive fuzzy parameters `a`, $\widehat{E}_5$ is locally asymptotically fuzzy stable iff
`(a 1).hmf α μ < (a 0).hmf α μ * ((a 3).hmf α μ)² /`
`((a 0).hmf α μ * (a 2).hmf α μ + (a 3).hmf α μ)²` across all `(α, μ) ∈ [0, 1]²`. -/
theorem isLocallyAsymptoticallyFuzzyStable_eqE5_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsLocallyAsymptoticallyFuzzyStable a
        (fun α μ ↦ eqE5 ((a 0).hmf α μ) ((a 2).hmf α μ) ((a 3).hmf α μ)) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        (a 1).hmf α μ < (a 0).hmf α μ * ((a 3).hmf α μ) ^ 2 /
          ((a 0).hmf α μ * (a 2).hmf α μ + (a 3).hmf α μ) ^ 2 := by
  rw [isLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μ hμ ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α μ := fun k ↦ (ha k).hmf_pos α hμ
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE5 _ _ (hp 0) (hp 2) (hp 3))]
  exact isHurwitzStable_jacobian_eqE5_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

/-- (vii) General fuzzy-parameter local stability criterion for $\widehat{E}_6$ (`abb.tex:632`):
for positive fuzzy parameters `a`, $\widehat{E}_6$ is locally asymptotically fuzzy stable iff
`((a 3).hmf α μ + (a 4).hmf α μ)² / ((a 2).hmf α μ)² < (a 0).hmf α μ * (a 1).hmf α μ` across all
`(α, μ) ∈ [0, 1]²`. -/
theorem isLocallyAsymptoticallyFuzzyStable_eqE6_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsLocallyAsymptoticallyFuzzyStable a
        (fun α μ ↦ eqE6 ((a 2).hmf α μ) ((a 3).hmf α μ) ((a 4).hmf α μ)) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
        ((a 3).hmf α μ + (a 4).hmf α μ) ^ 2 / ((a 2).hmf α μ) ^ 2 <
          (a 0).hmf α μ * (a 1).hmf α μ := by
  rw [isLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μ hμ ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α μ := fun k ↦ (ha k).hmf_pos α hμ
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE6 _ _ _ _ (hp 2))]
  exact isHurwitzStable_jacobian_eqE6_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

private lemma hmf_tri_00 {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) :
    (FuzzyNumber.triangular l m r hlm hmr).hmf 0 0 = l := by
  rw [FuzzyNumber.hmf_triangular_of_mem_Icc hlm hmr ⟨le_rfl, zero_le_one⟩]; ring

@[simp]
private lemma hmf_tri_1 {l m r : ℝ} (hlm : l ≤ m) (hmr : m ≤ r) (μ : ℝ) :
    (FuzzyNumber.triangular l m r hlm hmr).hmf 1 μ = m := by
  rw [FuzzyNumber.hmf_triangular_of_mem_Icc hlm hmr ⟨zero_le_one, le_rfl⟩]; ring

private lemma tri_hmf_pos_bounds {l m r : ℝ} (hl : 0 < l) (hlm : l ≤ m) (hmr : m ≤ r)
    {α μ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    0 < (FuzzyNumber.triangular l m r hlm hmr).hmf α μ ∧
      l ≤ (FuzzyNumber.triangular l m r hlm hmr).hmf α μ ∧
      (FuzzyNumber.triangular l m r hlm hmr).hmf α μ ≤ r := by
  have hle : l ≤ (FuzzyNumber.triangular l m r hlm hmr).hmf α μ ∧
      (FuzzyNumber.triangular l m r hlm hmr).hmf α μ ≤ r := by
    rw [FuzzyNumber.hmf_triangular_of_mem_Icc hlm hmr hα μ]
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have h2 : (r - l) * (1 - α) * μ ≤ (r - l) * (1 - α) * 1 :=
      mul_le_mul_of_nonneg_left hμ.2 (mul_nonneg (by linarith) h1)
    have h3 : 0 ≤ (r - l) * (1 - α) * μ := mul_nonneg (mul_nonneg (by linarith) h1) hμ.1
    constructor <;> nlinarith [hα.1, hα.2]
  exact ⟨lt_of_lt_of_le hl hle.1, hle⟩

private lemma tri_hmf_pos_bounds_eq (a : FuzzyNumber) {l m r : ℝ} (hl : 0 < l) {hlm : l ≤ m}
    {hmr : m ≤ r} (ha : a = FuzzyNumber.triangular l m r hlm hmr) {α μ : ℝ}
    (hα : α ∈ Set.Icc (0 : ℝ) 1) (hμ : μ ∈ Set.Icc (0 : ℝ) 1) :
    0 < a.hmf α μ ∧ l ≤ a.hmf α μ ∧ a.hmf α μ ≤ r := by
  subst ha; exact tri_hmf_pos_bounds hl hlm hmr hα hμ

/-- Triangular fuzzy coefficients for Example 4.1 (`abb.tex:518-528`). -/
noncomputable def example41Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular (1 / 100) (2 / 100) (3 / 100) (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular (1 / 10) (2 / 10) (3 / 10) (by norm_num) (by norm_num),
    FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)]

/-- Example 4.1 (`abb.tex:518-551`): $E_4$ is locally asymptotically fuzzy stable
across all `(α, μ) ∈ [0, 1]²`, with exact rational Table 1 values at `(0, 0)`, `(1, μ)`,
`(0, 1)`. -/
theorem example4_1_fuzzyStable_and_table1 :
    IsLocallyAsymptoticallyFuzzyStable example41Coeff
      (fun α μ ↦ eqE4 ((example41Coeff 1).hmf α μ) ((example41Coeff 2).hmf α μ)
        ((example41Coeff 4).hmf α μ)) ∧
      eqE4 ((example41Coeff 1).hmf 0 0) ((example41Coeff 2).hmf 0 0)
        ((example41Coeff 4).hmf 0 0) = ![0, 1 / 6, 5 / 3] ∧
      (∀ μ : ℝ, eqE4 ((example41Coeff 1).hmf 1 μ) ((example41Coeff 2).hmf 1 μ)
        ((example41Coeff 4).hmf 1 μ) = ![0, 2 / 7, 20 / 7]) ∧
      eqE4 ((example41Coeff 1).hmf 0 1) ((example41Coeff 2).hmf 0 1)
        ((example41Coeff 4).hmf 0 1) = ![0, 3 / 8, 15 / 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLocallyAsymptoticallyFuzzyStable_iff]
    intro α hα μ hμ
    obtain ⟨h0p, _, h0u⟩ : 0 < (example41Coeff 0).hmf α μ ∧
      1 / 100 ≤ (example41Coeff 0).hmf α μ ∧ (example41Coeff 0).hmf α μ ≤ 3 / 100 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h1p, h1l, h1u⟩ : 0 < (example41Coeff 1).hmf α μ ∧
      2 ≤ (example41Coeff 1).hmf α μ ∧ (example41Coeff 1).hmf α μ ≤ 6 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h2p, _, h2u⟩ : 0 < (example41Coeff 2).hmf α μ ∧
      1 / 10 ≤ (example41Coeff 2).hmf α μ ∧ (example41Coeff 2).hmf α μ ≤ 3 / 10 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h3p, _, _⟩ : 0 < (example41Coeff 3).hmf α μ ∧
      3 ≤ (example41Coeff 3).hmf α μ ∧ (example41Coeff 3).hmf α μ ≤ 5 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h4p, h4l, h4u⟩ : 0 < (example41Coeff 4).hmf α μ ∧
      1 ≤ (example41Coeff 4).hmf α μ ∧ (example41Coeff 4).hmf α μ ≤ 3 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    rw [isPointwiseHurwitzStableAt_def]
    refine ⟨isPreyPredatorEquilibrium_eqE4 _ _ h1p h2p h4p,
      (isHurwitzStable_jacobian_eqE4_iff h0p h1p h2p h3p h4p).mpr ?_⟩
    set d := (example41Coeff 1).hmf α μ * (example41Coeff 2).hmf α μ +
      (example41Coeff 4).hmf α μ
    have hd_pos : 0 < d := by positivity
    have hd_le : d ≤ 24 / 5 := by dsimp only [d]; nlinarith
    have hd2_le : d ^ 2 ≤ (24 / 5) ^ 2 := by nlinarith
    have h4_sq : 1 ≤ ((example41Coeff 4).hmf α μ) ^ 2 := by nlinarith
    rw [lt_div_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith
  · ext c; fin_cases c <;> simp [example41Coeff] <;> norm_num
  · intro μ; ext c; fin_cases c <;> simp [example41Coeff] <;> norm_num
  · ext c; fin_cases c <;> simp [example41Coeff] <;> norm_num

/-- Triangular fuzzy coefficients for Example 4.2 (`abb.tex:575-585`). -/
noncomputable def example42Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular (1 / 100) (2 / 100) (3 / 100) (by norm_num) (by norm_num),
    FuzzyNumber.triangular (1 / 10) (2 / 10) (3 / 10) (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num)]

/-- Example 4.2 (`abb.tex:575-608`): $E_5$ is locally asymptotically fuzzy stable
across all `(α, μ) ∈ [0, 1]²`, with exact rational Table 2 values at `(0, 0)`, `(1, μ)`,
`(0, 1)`. -/
theorem example4_2_fuzzyStable_and_table2 :
    IsLocallyAsymptoticallyFuzzyStable example42Coeff
      (fun α μ ↦ eqE5 ((example42Coeff 0).hmf α μ) ((example42Coeff 2).hmf α μ)
        ((example42Coeff 3).hmf α μ)) ∧
      eqE5 ((example42Coeff 0).hmf 0 0) ((example42Coeff 2).hmf 0 0)
        ((example42Coeff 3).hmf 0 0) = ![1 / 6, 0, 5 / 3] ∧
      (∀ μ : ℝ, eqE5 ((example42Coeff 0).hmf 1 μ) ((example42Coeff 2).hmf 1 μ)
        ((example42Coeff 3).hmf 1 μ) = ![2 / 7, 0, 20 / 7]) ∧
      eqE5 ((example42Coeff 0).hmf 0 1) ((example42Coeff 2).hmf 0 1)
        ((example42Coeff 3).hmf 0 1) = ![3 / 8, 0, 15 / 4] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLocallyAsymptoticallyFuzzyStable_iff]
    intro α hα μ hμ
    obtain ⟨h0p, h0l, h0u⟩ : 0 < (example42Coeff 0).hmf α μ ∧
      2 ≤ (example42Coeff 0).hmf α μ ∧ (example42Coeff 0).hmf α μ ≤ 6 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h1p, _, h1u⟩ : 0 < (example42Coeff 1).hmf α μ ∧
      1 / 100 ≤ (example42Coeff 1).hmf α μ ∧ (example42Coeff 1).hmf α μ ≤ 3 / 100 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h2p, _, h2u⟩ : 0 < (example42Coeff 2).hmf α μ ∧
      1 / 10 ≤ (example42Coeff 2).hmf α μ ∧ (example42Coeff 2).hmf α μ ≤ 3 / 10 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h3p, h3l, h3u⟩ : 0 < (example42Coeff 3).hmf α μ ∧
      1 ≤ (example42Coeff 3).hmf α μ ∧ (example42Coeff 3).hmf α μ ≤ 3 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h4p, _, _⟩ : 0 < (example42Coeff 4).hmf α μ ∧
      3 ≤ (example42Coeff 4).hmf α μ ∧ (example42Coeff 4).hmf α μ ≤ 5 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    rw [isPointwiseHurwitzStableAt_def]
    refine ⟨isPreyPredatorEquilibrium_eqE5 _ _ h0p h2p h3p,
      (isHurwitzStable_jacobian_eqE5_iff h0p h1p h2p h3p h4p).mpr ?_⟩
    set d := (example42Coeff 0).hmf α μ * (example42Coeff 2).hmf α μ +
      (example42Coeff 3).hmf α μ
    have hd_pos : 0 < d := by positivity
    have hd_le : d ≤ 24 / 5 := by dsimp only [d]; nlinarith
    have hd2_le : d ^ 2 ≤ (24 / 5) ^ 2 := by nlinarith
    have h3_sq : 1 ≤ ((example42Coeff 3).hmf α μ) ^ 2 := by nlinarith
    rw [lt_div_iff₀ (sq_pos_of_pos hd_pos)]; nlinarith
  · ext c; fin_cases c <;> simp [example42Coeff] <;> norm_num
  · intro μ; ext c; fin_cases c <;> simp [example42Coeff] <;> norm_num
  · ext c; fin_cases c <;> simp [example42Coeff] <;> norm_num

/-- Triangular fuzzy coefficients for Example 4.3 (`abb.tex:633-642`). -/
noncomputable def example43Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular (1 / 100) (2 / 100) (3 / 100) (by norm_num) (by norm_num)]

/-- Example 4.3 (`abb.tex:633-665`): $E_6$ is locally asymptotically fuzzy stable
across all `(α, μ) ∈ [0, 1]²`, with exact rational Table 3 values at `(0, 0)`, `(1, μ)`,
`(0, 1)`. -/
theorem example4_3_fuzzyStable_and_table3 :
    IsLocallyAsymptoticallyFuzzyStable example43Coeff
      (fun α μ ↦ eqE6 ((example43Coeff 2).hmf α μ) ((example43Coeff 3).hmf α μ)
        ((example43Coeff 4).hmf α μ)) ∧
      eqE6 ((example43Coeff 2).hmf 0 0) ((example43Coeff 3).hmf 0 0)
        ((example43Coeff 4).hmf 0 0) = ![1, 1, 101 / 300] ∧
      (∀ μ : ℝ, eqE6 ((example43Coeff 2).hmf 1 μ) ((example43Coeff 3).hmf 1 μ)
        ((example43Coeff 4).hmf 1 μ) = ![1, 1, 101 / 200]) ∧
      eqE6 ((example43Coeff 2).hmf 0 1) ((example43Coeff 3).hmf 0 1)
        ((example43Coeff 4).hmf 0 1) = ![1, 1, 303 / 500] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isLocallyAsymptoticallyFuzzyStable_iff]
    intro α hα μ hμ
    obtain ⟨h0p, h0l, _⟩ : 0 < (example43Coeff 0).hmf α μ ∧
      3 ≤ (example43Coeff 0).hmf α μ ∧ (example43Coeff 0).hmf α μ ≤ 5 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h1p, h1l, _⟩ : 0 < (example43Coeff 1).hmf α μ ∧
      2 ≤ (example43Coeff 1).hmf α μ ∧ (example43Coeff 1).hmf α μ ≤ 6 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h2p, h2l, _⟩ : 0 < (example43Coeff 2).hmf α μ ∧
      3 ≤ (example43Coeff 2).hmf α μ ∧ (example43Coeff 2).hmf α μ ≤ 5 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h3p, _, h3u⟩ : 0 < (example43Coeff 3).hmf α μ ∧
      1 ≤ (example43Coeff 3).hmf α μ ∧ (example43Coeff 3).hmf α μ ≤ 3 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    obtain ⟨h4p, _, h4u⟩ : 0 < (example43Coeff 4).hmf α μ ∧
      1 / 100 ≤ (example43Coeff 4).hmf α μ ∧ (example43Coeff 4).hmf α μ ≤ 3 / 100 :=
      tri_hmf_pos_bounds (by norm_num) _ _ hα hμ
    rw [isPointwiseHurwitzStableAt_def]
    refine ⟨isPreyPredatorEquilibrium_eqE6 _ _ _ _ h2p,
      (isHurwitzStable_jacobian_eqE6_iff h0p h1p h2p h3p h4p).mpr ?_⟩
    have hprod : 6 ≤ (example43Coeff 0).hmf α μ * (example43Coeff 1).hmf α μ := by nlinarith
    have hsq : 9 ≤ ((example43Coeff 2).hmf α μ) ^ 2 := by nlinarith
    have hsum : ((example43Coeff 3).hmf α μ + (example43Coeff 4).hmf α μ) ^ 2 ≤
      (303 / 100) ^ 2 := by nlinarith
    rw [div_lt_iff₀ (sq_pos_of_pos h2p)]; nlinarith
  · ext c; fin_cases c <;> simp [example43Coeff]; norm_num
  · intro μ; ext c; fin_cases c <;> simp [example43Coeff]; norm_num
  · ext c; fin_cases c <;> simp [example43Coeff]; norm_num

/-! ### Item (viii): $E_7$ Routh–Hurwitz criterion, repaired theorem, and Example 4.4 -/

private lemma jacobian_eqE7_alg {a₁ a₂ a₃ a₄ a₅ p q r s : ℝ}
    (ha₂ : a₂ = a₁ * s ^ 2) (hr : r = a₁ * s)
    (h1p : 1 - p = s * (1 - q)) (hrel : (a₅ + a₄ * s) * (1 - q) = a₄ + a₅ - a₃ * r) :
    ((-a₁ * p) * (-a₂ * q) - (p * r) * (q * r)) +
        ((-a₁ * p) * (-a₃ * r) - (-p + p * q) * (a₄ * r)) +
        ((-a₂ * q) * (-a₃ * r) - (-q + p * q) * (a₅ * r)) =
      r * (a₁ * a₃ * p + a₄ * p * (1 - q) + a₂ * a₃ * q + a₅ * q * (1 - p)) ∧
    (-a₁ * p) * (-a₂ * q) * (-a₃ * r) - (-a₁ * p) * (-q + p * q) * (a₅ * r) -
        (p * r) * (q * r) * (-a₃ * r) + (p * r) * (-q + p * q) * (a₄ * r) +
        (-p + p * q) * (q * r) * (a₅ * r) - (-p + p * q) * (-a₂ * q) * (a₄ * r) =
      2 * p * q * r ^ 2 * (a₃ * r - (a₄ + a₅)) := by
  subst ha₂; subst hr
  refine ⟨by ring, ?_⟩
  rw [show -q + p * q = -q * (s * (1 - q)) by linear_combination -q * h1p]
  linear_combination -2 * p * q * (a₁ * s) ^ 2 * hrel

private lemma jacobian_eqE7_invariants {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    let J := preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)
    let p := eqE7 a₁ a₂ a₃ a₄ a₅ 0
    let q := eqE7 a₁ a₂ a₃ a₄ a₅ 1
    let r := eqE7 a₁ a₂ a₃ a₄ a₅ 2
    J.trace = -a₁ * p - a₂ * q - a₃ * r ∧
      J.principalMinorSum 2 =
        r * (a₁ * a₃ * p + a₄ * p * (1 - q) + a₂ * a₃ * q + a₅ * q * (1 - p)) ∧
      J.det = 2 * p * q * r ^ 2 * (a₃ * Real.sqrt (a₁ * a₂) - (a₄ + a₅)) := by
  intro J p q r
  obtain ⟨hrel, h1p, _⟩ := eqE7_structural_relations a₃ ha₁ ha₂ ha₄ ha₅
  obtain ⟨hf0, hf1, hf2⟩ := eqE7_factor_equations a₃ ha₁ ha₂ ha₄ ha₅
  set s := Real.sqrt (a₂ / a₁)
  have hs_sq : s ^ 2 = a₂ / a₁ := Real.sq_sqrt (div_pos ha₂ ha₁).le
  have ha₂_eq : a₂ = a₁ * s ^ 2 := by rw [hs_sq]; field_simp
  have hr_eq : r = a₁ * s := by
    have hprod : a₁ * a₂ = a₁ ^ 2 * (a₂ / a₁) := by field_simp
    dsimp only [r]; rw [eqE7_two, hprod, Real.sqrt_mul (sq_nonneg a₁), Real.sqrt_sq ha₁.le]
  have h00 : J 0 0 = -a₁ * p := by dsimp only [J]; rw [preyPredatorJacobian_00]; linarith
  have h11 : J 1 1 = -a₂ * q := by dsimp only [J]; rw [preyPredatorJacobian_11]; linarith
  have h22 : J 2 2 = -a₃ * r := by dsimp only [J]; rw [preyPredatorJacobian_22]; linarith
  obtain ⟨hpms_alg, hdet_alg⟩ := jacobian_eqE7_alg ha₂_eq hr_eq h1p hrel
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.trace_fin_three, h00, h11, h22]; ring
  · rw [Matrix.principalMinorSum_two_fin_three, h00, h11, h22]
    dsimp only [J]; simp only [preyPredatorJacobian_01, preyPredatorJacobian_10,
      preyPredatorJacobian_02, preyPredatorJacobian_20, preyPredatorJacobian_12,
      preyPredatorJacobian_21]
    exact hpms_alg
  · rw [Matrix.det_fin_three, h00, h11, h22, ← eqE7_two a₁ a₂ a₃ a₄ a₅]
    dsimp only [J]; simp only [preyPredatorJacobian_01, preyPredatorJacobian_10,
      preyPredatorJacobian_02, preyPredatorJacobian_20, preyPredatorJacobian_12,
      preyPredatorJacobian_21]
    exact hdet_alg

/-- Exact determinant formula for the variational matrix at `eqE7`. -/
theorem det_jacobian_eqE7 {a₁ a₂ : ℝ} (a₃ : ℝ) {a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).det =
      2 * eqE7 a₁ a₂ a₃ a₄ a₅ 0 * eqE7 a₁ a₂ a₃ a₄ a₅ 1 *
        (eqE7 a₁ a₂ a₃ a₄ a₅ 2) ^ 2 * (a₃ * Real.sqrt (a₁ * a₂) - (a₄ + a₅)) :=
  (jacobian_eqE7_invariants a₃ ha₁ ha₂ ha₄ ha₅).2.2

/-- Exact Routh–Hurwitz iff characterization at a positive interior equilibrium $E_7$. -/
theorem isHurwitzStable_jacobian_eqE7_iff {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (ha₃ : 0 < a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hp : 0 < eqE7 a₁ a₂ a₃ a₄ a₅ 0) (hq : 0 < eqE7 a₁ a₂ a₃ a₄ a₅ 1) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).IsHurwitzStable ↔
      a₃ * Real.sqrt (a₁ * a₂) < a₄ + a₅ ∧
        (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).trace *
          (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).principalMinorSum 2 <
          (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).det := by
  obtain ⟨htr, _, hdet⟩ := jacobian_eqE7_invariants a₃ ha₁ ha₂ ha₄ ha₅
  have hr : 0 < eqE7 a₁ a₂ a₃ a₄ a₅ 2 := by
    rw [eqE7_two]; exact Real.sqrt_pos.mpr (mul_pos ha₁ ha₂)
  have htr_neg : (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).trace < 0 := by
    rw [htr]; nlinarith
  have hfac : 0 < 2 * eqE7 a₁ a₂ a₃ a₄ a₅ 0 * eqE7 a₁ a₂ a₃ a₄ a₅ 1 *
      (eqE7 a₁ a₂ a₃ a₄ a₅ 2) ^ 2 := by positivity
  rw [Matrix.isHurwitzStable_fin_three_iff_minimal]
  refine ⟨fun ⟨_, hdet_neg, hrh⟩ ↦ ⟨?_, hrh⟩, fun ⟨hlt, hrh⟩ ↦ ⟨htr_neg, ?_, hrh⟩⟩
  · rw [hdet] at hdet_neg
    have hneg : a₃ * Real.sqrt (a₁ * a₂) - (a₄ + a₅) < 0 := by nlinarith
    linarith
  · rw [hdet]; exact mul_neg_of_pos_of_neg hfac (sub_neg.mpr hlt)

private lemma eqE7_rh_gap_alg {a₁ a₂ a₃ a₄ a₅ p q r s u : ℝ}
    (ha₂ : a₂ = a₁ * s ^ 2) (hr : r = a₁ * s)
    (h1p : 1 - p = s * u) (hsum : a₁ * a₃ * s = a₄ * p + a₅ * q) :
    -2 * p * q * r ^ 2 * (a₅ + a₄ * s) * u -
      (-a₁ * p - a₂ * q - a₃ * r) *
        (r * (a₁ * a₃ * p + a₄ * p * u + a₂ * a₃ * q + a₅ * q * (1 - p))) =
      a₁ ^ 2 * a₅ * s ^ 2 * q * u * (a₃ * s - p) +
        a₁ ^ 2 * a₄ * s ^ 3 * p * q * (a₃ - u) +
        a₁ ^ 2 * s * (a₁ * a₃ * p ^ 2 + a₄ * p ^ 2 * u + 2 * a₁ * a₃ * s ^ 2 * p * q +
          a₁ * a₃ * s ^ 4 * q ^ 2 + a₅ * s ^ 3 * q ^ 2 * u + a₁ * a₃ ^ 2 * s * p +
          a₃ * a₄ * s * p * u + a₃ * a₅ * s ^ 2 * q ^ 2) := by
  subst ha₂; subst hr; rw [h1p]
  linear_combination a₁ ^ 2 * a₃ * s ^ 3 * q * hsum

/-- Repaired algebraic sufficient theorem for Hurwitz stability of $E_7$ (`abb.tex:685-690` with
`1 ≤ a₃` replacing `1 ≤ a₁ * a₃`). -/
theorem isHurwitzStable_jacobian_eqE7_of_ge_one {a₁ a₂ a₃ a₄ a₅ : ℝ}
    (ha₁ : 0 < a₁) (ha₁₂ : a₁ ≤ a₂) (ha₃ : 1 ≤ a₃) (ha₄ : 0 < a₄) (ha₅ : 0 < a₅)
    (hp : 0 < eqE7 a₁ a₂ a₃ a₄ a₅ 0) (hq : 0 < eqE7 a₁ a₂ a₃ a₄ a₅ 1)
    (hcap : a₃ * Real.sqrt (a₁ * a₂) < a₄ + a₅) :
    (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).IsHurwitzStable := by
  have ha₂ : 0 < a₂ := lt_of_lt_of_le ha₁ ha₁₂
  have ha₃_pos : 0 < a₃ := lt_of_lt_of_le zero_lt_one ha₃
  rw [isHurwitzStable_jacobian_eqE7_iff ha₁ ha₂ ha₃_pos ha₄ ha₅ hp hq]
  refine ⟨hcap, ?_⟩
  obtain ⟨hrel, h1p, hsum⟩ := eqE7_structural_relations a₃ ha₁ ha₂ ha₄ ha₅
  obtain ⟨htr, hpms, hdet⟩ := jacobian_eqE7_invariants a₃ ha₁ ha₂ ha₄ ha₅
  set p := eqE7 a₁ a₂ a₃ a₄ a₅ 0
  set q := eqE7 a₁ a₂ a₃ a₄ a₅ 1
  set r := eqE7 a₁ a₂ a₃ a₄ a₅ 2
  set s := Real.sqrt (a₂ / a₁)
  have hs_ge_one : 1 ≤ s := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ((one_le_div ha₁).mpr ha₁₂)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge_one
  have hs_sq : s ^ 2 = a₂ / a₁ := Real.sq_sqrt (div_pos ha₂ ha₁).le
  have ha₂_eq : a₂ = a₁ * s ^ 2 := by rw [hs_sq]; field_simp
  have hr_eq : r = a₁ * s := by
    have hprod : a₁ * a₂ = a₁ ^ 2 * (a₂ / a₁) := by field_simp
    dsimp only [r]; rw [eqE7_two, hprod, Real.sqrt_mul (sq_nonneg a₁), Real.sqrt_sq ha₁.le]
  obtain ⟨hp_lt, hq_lt⟩ := (eqE7_lt_one_iff ha₁ ha₂ ha₄ ha₅).mpr hcap
  set u := 1 - q
  have hu_pos : 0 < u := sub_pos.mpr hq_lt
  have hdet' : (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ (eqE7 a₁ a₂ a₃ a₄ a₅)).det =
      -2 * p * q * r ^ 2 * (a₅ + a₄ * s) * u := by
    rw [hdet, ← eqE7_two a₁ a₂ a₃ a₄ a₅]
    change _ = -2 * p * q * r ^ 2 * (a₅ + a₄ * s) * (1 - q)
    linear_combination 2 * p * q * r ^ 2 * hrel
  rw [htr, hpms, hdet']
  have hsum' : a₁ * a₃ * s = a₄ * p + a₅ * q := by
    calc a₁ * a₃ * s = a₃ * (a₁ * s) := by ring
      _ = a₄ * p + a₅ * q := by rw [← hr_eq, hsum]
  have hid := eqE7_rh_gap_alg ha₂_eq hr_eq h1p hsum'
  have h_as_gt : 0 < a₃ * s - p := by nlinarith
  have h_au_gt : 0 < a₃ - u := by dsimp only [u]; linarith
  have h1 : 0 < a₁ ^ 2 * a₅ * s ^ 2 * q * u * (a₃ * s - p) := by positivity
  have h2 : 0 < a₁ ^ 2 * a₄ * s ^ 3 * p * q * (a₃ - u) := by positivity
  have h3 : 0 ≤ a₁ ^ 2 * s * (a₁ * a₃ * p ^ 2 + a₄ * p ^ 2 * u + 2 * a₁ * a₃ * s ^ 2 * p * q +
      a₁ * a₃ * s ^ 4 * q ^ 2 + a₅ * s ^ 3 * q ^ 2 * u + a₁ * a₃ ^ 2 * s * p +
      a₃ * a₄ * s * p * u + a₃ * a₅ * s ^ 2 * q ^ 2) := by positivity
  linarith

/-- Counterexample to `abb.tex:687-689`: `(a₁, a₂, a₃, a₄, a₅) = (578, 648, 1 / 400, 24, 1)`
gives a strictly positive equilibrium $E_7$ satisfying `a₃ * √(a₁ * a₂) < a₄ + a₅`, `a₁ ≤ a₂`,
and `1 ≤ a₁ * a₃`, yet `preyPredatorJacobian` at $E_7$ is not Hurwitz stable. -/
theorem erratum_eqE7_hurwitz_a1a3_counterexample :
    let a₁ : ℝ := 578
    let a₂ : ℝ := 648
    let a₃ : ℝ := 1 / 400
    let a₄ : ℝ := 24
    let a₅ : ℝ := 1
    let xe := eqE7 a₁ a₂ a₃ a₄ a₅
    (∀ c, 0 < xe c) ∧
      a₄ * Real.sqrt (a₂ / a₁) < a₁ * a₃ + a₄ ∧
      a₅ * Real.sqrt (a₁ / a₂) < a₂ * a₃ + a₅ ∧
      a₃ * Real.sqrt (a₁ * a₂) < a₄ + a₅ ∧
      a₁ ≤ a₂ ∧
      1 ≤ a₁ * a₃ ∧
      ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ xe).IsHurwitzStable := by
  have hprod : Real.sqrt (578 * 648) = 612 := by
    rw [show (578 * 648 : ℝ) = 612 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv1 : Real.sqrt (648 / 578) = 18 / 17 := by
    rw [show (648 / 578 : ℝ) = (18 / 17) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv2 : Real.sqrt (578 / 648) = 17 / 18 := by
    rw [show (578 / 648 : ℝ) = (17 / 18) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  dsimp only
  rw [forall_fin_three', Matrix.isHurwitzStable_fin_three_iff_minimal,
    Matrix.trace_fin_three, Matrix.principalMinorSum_two_fin_three, Matrix.det_fin_three]
  simp only [preyPredatorJacobian_00, preyPredatorJacobian_01, preyPredatorJacobian_02,
    preyPredatorJacobian_10, preyPredatorJacobian_11, preyPredatorJacobian_12,
    preyPredatorJacobian_20, preyPredatorJacobian_21, preyPredatorJacobian_22,
    eqE7_zero, eqE7_one, eqE7_two]
  rw [hprod, hdiv1, hdiv2]; norm_num

/-- Triangular fuzzy coefficients for Example 4.4 (`abb.tex:697-706`). -/
noncomputable def example44Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 3 4 5 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)]

private lemma sqrt_two_bounds :
    (5 / 4 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 2 ∧
      Real.sqrt 8 = 2 * Real.sqrt 2 ∧ Real.sqrt 18 = 3 * Real.sqrt 2 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (5 / 4 : ℝ) = Real.sqrt (25 / 16) by
      rw [show (25 / 16 : ℝ) = (5 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (2 : ℝ) = Real.sqrt 4 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  · rw [show (18 : ℝ) = 3 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]

/-- Example 4.4: $E_7$ is positive and Hurwitz stable at the crisp core `α = 1`
(for all `μ`) and at the lower cut `(α, μ) = (0, 0)`. -/
theorem example4_4_hurwitzStable_core_and_lower :
    (∀ μ : ℝ, (preyPredatorJacobian
      ((example44Coeff 0).hmf 1 μ) ((example44Coeff 1).hmf 1 μ)
      ((example44Coeff 2).hmf 1 μ) ((example44Coeff 3).hmf 1 μ)
      ((example44Coeff 4).hmf 1 μ)
      (eqE7 ((example44Coeff 0).hmf 1 μ) ((example44Coeff 1).hmf 1 μ)
        ((example44Coeff 2).hmf 1 μ) ((example44Coeff 3).hmf 1 μ)
        ((example44Coeff 4).hmf 1 μ))).IsHurwitzStable) ∧
    (preyPredatorJacobian
      ((example44Coeff 0).hmf 0 0) ((example44Coeff 1).hmf 0 0)
      ((example44Coeff 2).hmf 0 0) ((example44Coeff 3).hmf 0 0)
      ((example44Coeff 4).hmf 0 0)
      (eqE7 ((example44Coeff 0).hmf 0 0) ((example44Coeff 1).hmf 0 0)
        ((example44Coeff 2).hmf 0 0) ((example44Coeff 3).hmf 0 0)
        ((example44Coeff 4).hmf 0 0))).IsHurwitzStable := by
  obtain ⟨hs2_gt, hs2_lt, hs8, _⟩ := sqrt_two_bounds
  have hs8_lt : Real.sqrt 8 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨fun μ ↦ ?_, ?_⟩
  · simp only [example44Coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hmf_tri_1]
    refine isHurwitzStable_jacobian_eqE7_of_ge_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [eqE7_zero]; norm_num; exact div_pos (by linarith) (by positivity)
    · rw [eqE7_one]; norm_num [hs8]; exact div_pos (by linarith) (by positivity)
    · norm_num; linarith
  · simp only [example44Coeff, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      hmf_tri_00]
    refine isHurwitzStable_jacobian_eqE7_of_ge_one
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_ ?_ ?_
    · rw [eqE7_zero]; norm_num; exact div_pos (by linarith) (by positivity)
    · rw [eqE7_one]; norm_num; exact div_pos (by linarith) (by positivity)
    · norm_num; linarith

/-- Counterexample in Example 4.4 (`abb.tex:697-733`): at the upper cut `(α, μ) = (0, 1)`,
`(a₁, a₂, a₃, a₄, a₅) = (3, 6, 3, 5, 3)` yields `a₄ + a₅ = 8 < 3√18`, `det J(E_7) > 0`, and
instability (`¬ IsLocallyAsymptoticallyFuzzyStable`). -/
theorem erratum_example4_4_unstable_at_upper_cut :
    let a₁ := (example44Coeff 0).hmf 0 1
    let a₂ := (example44Coeff 1).hmf 0 1
    let a₃ := (example44Coeff 2).hmf 0 1
    let a₄ := (example44Coeff 3).hmf 0 1
    let a₅ := (example44Coeff 4).hmf 0 1
    let xe := eqE7 a₁ a₂ a₃ a₄ a₅
    a₄ + a₅ < a₃ * Real.sqrt (a₁ * a₂) ∧
      0 < (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ xe).det ∧
      ¬ (preyPredatorJacobian a₁ a₂ a₃ a₄ a₅ xe).IsHurwitzStable ∧
      ¬ IsLocallyAsymptoticallyFuzzyStable example44Coeff
        (fun α μ ↦ eqE7 ((example44Coeff 0).hmf α μ) ((example44Coeff 1).hmf α μ)
          ((example44Coeff 2).hmf α μ) ((example44Coeff 3).hmf α μ)
          ((example44Coeff 4).hmf α μ)) := by
  obtain ⟨hs2_gt, hs2_lt, _, hs18⟩ := sqrt_two_bounds
  have hgt8 : (8 / 3 : ℝ) < Real.sqrt 18 := by
    rw [show (8 / 3 : ℝ) = Real.sqrt (64 / 9) by
      rw [show (64 / 9 : ℝ) = (8 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hev : (example44Coeff 0).hmf 0 1 = 3 ∧ (example44Coeff 1).hmf 0 1 = 6 ∧
      (example44Coeff 2).hmf 0 1 = 3 ∧ (example44Coeff 3).hmf 0 1 = 5 ∧
      (example44Coeff 4).hmf 0 1 = 3 := by simp [example44Coeff]
  obtain ⟨h0, h1, h2, h3, h4⟩ := hev
  dsimp only
  rw [h0, h1, h2, h3, h4]
  have hcap : (5 : ℝ) + 3 < 3 * Real.sqrt (3 * 6) := by norm_num; linarith
  have hp : 0 < eqE7 3 6 3 5 3 0 := by
    rw [eqE7_zero, show (6 / 3 : ℝ) = 2 by norm_num]
    exact div_pos (by linarith) (by positivity)
  have hq : 0 < eqE7 3 6 3 5 3 1 := by
    rw [eqE7_one, show (6 / 3 : ℝ) = 2 by norm_num, show (3 * 6 : ℝ) = 18 by norm_num, hs18]
    exact div_pos (by linarith) (by positivity)
  have hr : 0 < eqE7 3 6 3 5 3 2 := by rw [eqE7_two]; positivity
  have hdet_pos : 0 < (preyPredatorJacobian 3 6 3 5 3 (eqE7 3 6 3 5 3)).det := by
    rw [det_jacobian_eqE7 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    exact mul_pos (by positivity) (sub_pos.mpr hcap)
  have hnot_hurwitz : ¬ (preyPredatorJacobian 3 6 3 5 3 (eqE7 3 6 3 5 3)).IsHurwitzStable :=
    fun hh ↦ by linarith [hh.det_neg_of_odd (by decide)]
  refine ⟨hcap, hdet_pos, hnot_hurwitz, fun hstab ↦ hnot_hurwitz ?_⟩
  have h01 := ((isLocallyAsymptoticallyFuzzyStable_def _ _).mp hstab
    0 ⟨le_rfl, zero_le_one⟩ 1 ⟨zero_le_one, le_rfl⟩).2
  rwa [hmfPreyPredatorJacobian_def, h0, h1, h2, h3, h4] at h01

/-- (viii) Repaired general fuzzy-parameter local stability theorem for $\widehat{E}_7$
(`abb.tex:692-696` with `1 ≤ a 2` replacing `1 ≤ a 0 * a 2`): for positive fuzzy parameters `a`
with `a 0 ≤ a 1`, `(1 : FuzzyNumber) ≤ a 2`, pointwise positivity of $\widehat{E}_7$, and
`(a 2).hmf α μ * √((a 0).hmf α μ * (a 1).hmf α μ) < (a 3).hmf α μ + (a 4).hmf α μ` on `[0, 1]²`,
$\widehat{E}_7$ is locally asymptotically fuzzy stable. -/
theorem isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) (ha₁₂ : a 0 ≤ a 1) (ha₃ : (1 : FuzzyNumber) ≤ a 2)
    (hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ c,
      0 < eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ)
        ((a 3).hmf α μ) ((a 4).hmf α μ) c)
    (hcap : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1,
      (a 2).hmf α μ * Real.sqrt ((a 0).hmf α μ * (a 1).hmf α μ) <
        (a 3).hmf α μ + (a 4).hmf α μ) :
    IsLocallyAsymptoticallyFuzzyStable a
      (fun α μ ↦ eqE7 ((a 0).hmf α μ) ((a 1).hmf α μ) ((a 2).hmf α μ)
        ((a 3).hmf α μ) ((a 4).hmf α μ)) := by
  rw [isLocallyAsymptoticallyFuzzyStable_iff]
  intro α hα μ hμ
  have hp : ∀ k, 0 < (a k).hmf α μ := fun k ↦ (ha k).hmf_pos α hμ
  have h12 : (a 0).hmf α μ ≤ (a 1).hmf α μ := FuzzyNumber.le_iff_hmf.mp ha₁₂ α hα μ hμ
  have h3 : 1 ≤ (a 2).hmf α μ := by
    simpa [FuzzyNumber.hmf_one] using FuzzyNumber.le_iff_hmf.mp ha₃ α hα μ hμ
  rw [isPointwiseHurwitzStableAt_def]
  exact ⟨isPreyPredatorEquilibrium_eqE7 _ (hp 0) (hp 1) (hp 3) (hp 4),
    isHurwitzStable_jacobian_eqE7_of_ge_one (hp 0) h12 h3 (hp 3) (hp 4)
      (hpos α hα μ hμ 0) (hpos α hα μ hμ 1) (hcap α hα μ hμ)⟩

/-- Concrete strictly positive non-crisp triangular fuzzy parameter tuple
`![(1, 2, 3), (2, 4, 6), (1, 2, 3), (18, 19, 20), (1, 2, 3)]` on which $\widehat{E}_7$ is positive
and locally asymptotically fuzzy stable across all `(α, μ) ∈ [0, 1]²`. -/
noncomputable def stableEqE7Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 2 4 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 18 19 20 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num)]

/-- Core value `(stableEqE7Coeff k).hmf 1 μ` across all `μ : ℝ`. -/
theorem stableEqE7Coeff_hmf_one (μ : ℝ) :
    (stableEqE7Coeff 0).hmf 1 μ = 2 ∧
      (stableEqE7Coeff 1).hmf 1 μ = 4 ∧
      (stableEqE7Coeff 2).hmf 1 μ = 2 ∧
      (stableEqE7Coeff 3).hmf 1 μ = 19 ∧
      (stableEqE7Coeff 4).hmf 1 μ = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [stableEqE7Coeff]

/-- Intended-domain non-crisp positive fuzzy witness for $\widehat{E}_7$: `stableEqE7Coeff` has
strictly positive non-crisp triangular components and satisfies pointwise $\widehat{E}_7$
positivity and `IsLocallyAsymptoticallyFuzzyStable` across `[0, 1]²`. -/
theorem stableEqE7Coeff_isPositive_and_fuzzyStable :
    (∀ k, (stableEqE7Coeff k).IsPositive ∧
      (stableEqE7Coeff k).lower 0 < (stableEqE7Coeff k).upper 0) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ c,
      0 < eqE7 ((stableEqE7Coeff 0).hmf α μ) ((stableEqE7Coeff 1).hmf α μ)
        ((stableEqE7Coeff 2).hmf α μ) ((stableEqE7Coeff 3).hmf α μ)
        ((stableEqE7Coeff 4).hmf α μ) c) ∧
    IsLocallyAsymptoticallyFuzzyStable stableEqE7Coeff
      (fun α μ ↦ eqE7 ((stableEqE7Coeff 0).hmf α μ) ((stableEqE7Coeff 1).hmf α μ)
        ((stableEqE7Coeff 2).hmf α μ) ((stableEqE7Coeff 3).hmf α μ)
        ((stableEqE7Coeff 4).hmf α μ)) := by
  have hk : ∀ k, (stableEqE7Coeff k).IsPositive ∧
      (stableEqE7Coeff k).lower 0 < (stableEqE7Coeff k).upper 0 := fun k ↦ by
    fin_cases k <;>
      exact ⟨(FuzzyNumber.isPositive_triangular_iff _ _).mpr (by norm_num),
        by dsimp [stableEqE7Coeff]; norm_num⟩
  obtain ⟨hs2_gt, hs2_lt, _, _⟩ := sqrt_two_bounds
  have hhmf_rel : ∀ {α μ : ℝ}, α ∈ Set.Icc (0 : ℝ) 1 → μ ∈ Set.Icc (0 : ℝ) 1 →
      1 ≤ (stableEqE7Coeff 0).hmf α μ ∧ (stableEqE7Coeff 0).hmf α μ ≤ 3 ∧
      (stableEqE7Coeff 1).hmf α μ = 2 * (stableEqE7Coeff 0).hmf α μ ∧
      (stableEqE7Coeff 2).hmf α μ = (stableEqE7Coeff 0).hmf α μ ∧
      18 ≤ (stableEqE7Coeff 3).hmf α μ ∧
      (stableEqE7Coeff 4).hmf α μ = (stableEqE7Coeff 0).hmf α μ := fun {α μ} hα hμ ↦ by
    obtain ⟨_, h0l, h0u⟩ : 0 < (stableEqE7Coeff 0).hmf α μ ∧
        1 ≤ (stableEqE7Coeff 0).hmf α μ ∧ (stableEqE7Coeff 0).hmf α μ ≤ 3 :=
      tri_hmf_pos_bounds (by norm_num) (by norm_num) (by norm_num) hα hμ
    obtain ⟨_, h3l, _⟩ : 0 < (stableEqE7Coeff 3).hmf α μ ∧
        18 ≤ (stableEqE7Coeff 3).hmf α μ ∧ (stableEqE7Coeff 3).hmf α μ ≤ 20 :=
      tri_hmf_pos_bounds (by norm_num) (by norm_num) (by norm_num) hα hμ
    refine ⟨h0l, h0u, ?_, rfl, h3l, rfl⟩
    simp only [stableEqE7Coeff, Matrix.cons_val_zero, Matrix.cons_val_one,
      FuzzyNumber.hmf_triangular_of_mem_Icc _ _ hα]; ring
  have hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μ ∈ Set.Icc (0 : ℝ) 1, ∀ c,
      0 < eqE7 ((stableEqE7Coeff 0).hmf α μ) ((stableEqE7Coeff 1).hmf α μ)
        ((stableEqE7Coeff 2).hmf α μ) ((stableEqE7Coeff 3).hmf α μ)
        ((stableEqE7Coeff 4).hmf α μ) c := fun α hα μ hμ c ↦ by
    obtain ⟨hs_l, hs_u, h1, h2, ht_l, h4⟩ := hhmf_rel hα hμ
    set s := (stableEqE7Coeff 0).hmf α μ; set t := (stableEqE7Coeff 3).hmf α μ
    have hs_pos : 0 < s := by linarith
    have hdiv : 2 * s / s = 2 := by field_simp [hs_pos.ne']
    have hmul_sqrt : Real.sqrt (s * (2 * s)) = s * Real.sqrt 2 := by
      rw [show s * (2 * s) = s ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
    rw [h1, h2, h4]
    fin_cases c
    · change 0 < eqE7 s (2 * s) s t s 0
      rw [eqE7_zero, hdiv]; exact div_pos (by nlinarith) (by positivity)
    · change 0 < eqE7 s (2 * s) s t s 1
      rw [eqE7_one, hdiv, hmul_sqrt]
      have hterm1 : 0 < s * (s * Real.sqrt 2) := by positivity
      have hterm2 : 0 < -t * (1 - Real.sqrt 2) := by nlinarith
      exact div_pos (by linarith) (by positivity)
    · change 0 < eqE7 s (2 * s) s t s 2; rw [eqE7_two, hmul_sqrt]; positivity
  refine ⟨hk, hpos, isLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one (fun k ↦ (hk k).1)
    (FuzzyNumber.le_iff_hmf.mpr fun α hα μ hμ ↦ by
      obtain ⟨hs_l, _, h1, _, _, _⟩ := hhmf_rel hα hμ; linarith)
    (FuzzyNumber.le_iff_hmf.mpr fun α hα μ hμ ↦ by
      obtain ⟨hs_l, _, _, h2, _, _⟩ := hhmf_rel hα hμ; rw [FuzzyNumber.hmf_one, h2]; exact hs_l)
    hpos fun α hα μ hμ ↦ ?_⟩
  obtain ⟨hs_l, hs_u, h1, h2, ht_l, h4⟩ := hhmf_rel hα hμ
  set s := (stableEqE7Coeff 0).hmf α μ; set t := (stableEqE7Coeff 3).hmf α μ
  have hs_pos : 0 < s := by linarith
  have hmul_sqrt : Real.sqrt (s * (2 * s)) = s * Real.sqrt 2 := by
    rw [show s * (2 * s) = s ^ 2 * 2 by ring, Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs_pos.le]
  rw [h1, h2, h4, hmul_sqrt]
  have hsq : s * (s * Real.sqrt 2) ≤ 9 * Real.sqrt 2 := by
    have : s * s ≤ 9 := by nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  linarith

/-! ### Decoupled-RDM Theorem 4.1, boundary instability, $E_4$–$E_7$ criteria, and examples -/

/-- Decoupled-RDM Theorem 4.1 (linear part, `abb.tex:475-479`): `IsDecoupledFuzzyMatrixStable M`
holds iff for every `α ∈ [0, 1]` and independent entrywise RDM matrix `μM : Fin m → Fin m → [0, 1]`,
the origin of `y' = (hmfMatrixDecoupled M α μM) y` is uniformly asymptotically stable. -/
theorem isDecoupledFuzzyMatrixStable_iff_isUniformlyAsymptoticallyStable {m : ℕ}
    (M : Matrix (Fin m) (Fin m) FuzzyNumber) :
    IsDecoupledFuzzyMatrixStable M ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μM : Fin m → Fin m → ℝ,
        (∀ i j, μM i j ∈ Set.Icc (0 : ℝ) 1) →
          ODE.IsUniformlyAsymptoticallyStable
            (LinearMap.toContinuousLinearMap (hmfMatrixDecoupled M α μM).mulVecLin) 0 0 := by
  rw [isDecoupledFuzzyMatrixStable_def]
  exact forall₂_congr fun _ _ ↦ forall₂_congr fun μM _ ↦
    isHurwitzStable_iff_isUniformlyAsymptoticallyStable (hmfMatrixDecoupled M _ μM)

/-- Decoupled-RDM Theorem 4.1 (nonlinear dynamical implication, `abb.tex:475-479`): if `xe` is
decoupled locally asymptotically fuzzy stable (`IsDecoupledLocallyAsymptoticallyFuzzyStable a xe`),
then for every `α ∈ [0, 1]` and independent `μa : Fin 5 → [0, 1]`, `xe α μa` is dynamically
locally asymptotically stable for the HMF prey-predator ODE `hmfPreyPredatorField a α μa`. -/
theorem IsDecoupledLocallyAsymptoticallyFuzzyStable.isDynamicallyLocallyAsymptoticallyStable
    {a : Fin 5 → FuzzyNumber} {xe : ℝ → (Fin 5 → ℝ) → Fin 3 → ℝ}
    (hstab : IsDecoupledLocallyAsymptoticallyFuzzyStable a xe) :
    ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
      IsDynamicallyLocallyAsymptoticallyStable (hmfPreyPredatorField a α μa) (xe α μa) := by
  intro α hα μa hμa
  rw [isDynamicallyLocallyAsymptoticallyStable_def]
  have hpt := (isDecoupledLocallyAsymptoticallyFuzzyStable_iff a xe).mp hstab α hα μa hμa
  refine ⟨((isDecoupledLocallyAsymptoticallyFuzzyStable_def a xe).mp hstab α hα μa hμa).1,
    fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨δ, hδ, _, _, _, _, hdec⟩ :=
      exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt hε hpt
    refine ⟨δ, hδ.1, fun x hx_cont hx_deriv hx0 t ht ↦ ?_⟩
    rw [hmfPreyPredatorField_def] at hx_deriv
    exact (hdec x hx_cont hx_deriv hx0 t ht).1
  · obtain ⟨δ₀, hδ₀, K, hK, γ, hγ, hdec⟩ :=
      exists_ball_localExpDecay_of_isPointwiseHurwitzStableAt zero_lt_one hpt
    refine ⟨δ₀, hδ₀.1, fun x hx_cont hx_deriv hx0 ↦ ?_⟩
    rw [hmfPreyPredatorField_def] at hx_deriv
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hzero : Filter.Tendsto (fun t : ℝ ↦ K * Real.exp (-γ * t) * ‖x 0 - xe α μa‖)
        Filter.atTop (nhds 0) := by
      have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp
          (Filter.Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ) Filter.tendsto_id)
      simpa using (hexp.const_mul K).mul_const ‖x 0 - xe α μa‖
    refine squeeze_zero' (Filter.eventually_atTop.mpr ⟨0, fun t _ ↦ norm_nonneg _⟩)
      (Filter.eventually_atTop.mpr ⟨0, fun t ht ↦ (hdec x hx_cont hx_deriv hx0 t ht).2⟩) hzero

/-- Decoupled fuzzy instability of boundary equilibria $E_0, E_1, E_2, E_3$ (`abb.tex:507-514`)
for any positive fuzzy parameters `a : Fin 5 → FuzzyNumber`. -/
theorem isDecoupledFuzzyUnstable_boundary_equilibria {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsDecoupledFuzzyUnstable a (fun _ _ ↦ eqE0) ∧
      IsDecoupledFuzzyUnstable a (fun _ _ ↦ eqE1) ∧
      IsDecoupledFuzzyUnstable a (fun _ _ ↦ eqE2) ∧
      IsDecoupledFuzzyUnstable a (fun _ _ ↦ eqE3) :=
  let h := isFuzzyUnstable_boundary_equilibria ha
  ⟨h.1.isDecoupledFuzzyUnstable, h.2.1.isDecoupledFuzzyUnstable,
    h.2.2.1.isDecoupledFuzzyUnstable, h.2.2.2.isDecoupledFuzzyUnstable⟩

/-- (v) Decoupled-RDM general fuzzy-parameter local stability criterion for $\widehat{E}_4$. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_eqE4_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a
        (fun α μa ↦ eqE4 ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2)) ((a 4).hmf α (μa 4))) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        (a 0).hmf α (μa 0) < (a 1).hmf α (μa 1) * ((a 4).hmf α (μa 4)) ^ 2 /
          ((a 1).hmf α (μa 1) * (a 2).hmf α (μa 2) + (a 4).hmf α (μa 4)) ^ 2 := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μa hμa ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE4 _ _ (hp 1) (hp 2) (hp 4))]
  exact isHurwitzStable_jacobian_eqE4_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

/-- (vi) Decoupled-RDM general fuzzy-parameter local stability criterion for $\widehat{E}_5$. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_eqE5_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a
        (fun α μa ↦ eqE5 ((a 0).hmf α (μa 0)) ((a 2).hmf α (μa 2)) ((a 3).hmf α (μa 3))) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        (a 1).hmf α (μa 1) < (a 0).hmf α (μa 0) * ((a 3).hmf α (μa 3)) ^ 2 /
          ((a 0).hmf α (μa 0) * (a 2).hmf α (μa 2) + (a 3).hmf α (μa 3)) ^ 2 := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μa hμa ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE5 _ _ (hp 0) (hp 2) (hp 3))]
  exact isHurwitzStable_jacobian_eqE5_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

/-- (vii) Decoupled-RDM general fuzzy-parameter local stability criterion for $\widehat{E}_6$. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_eqE6_iff {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a
        (fun α μa ↦ eqE6 ((a 2).hmf α (μa 2)) ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4))) ↔
      ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
        ((a 3).hmf α (μa 3) + (a 4).hmf α (μa 4)) ^ 2 / ((a 2).hmf α (μa 2)) ^ 2 <
          (a 0).hmf α (μa 0) * (a 1).hmf α (μa 1) := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]
  refine forall₂_congr fun α hα ↦ forall₂_congr fun μa hμa ↦ ?_
  have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
  rw [isPointwiseHurwitzStableAt_def,
    and_iff_right (isPreyPredatorEquilibrium_eqE6 _ _ _ _ (hp 2))]
  exact isHurwitzStable_jacobian_eqE6_iff (hp 0) (hp 1) (hp 2) (hp 3) (hp 4)

/-- Decoupled-RDM local asymptotic fuzzy stability for Example 4.1 (`abb.tex:518-551`): $E_4$ is
Hurwitz stable across all `α ∈ [0, 1]` and all independent `μa : Fin 5 → [0, 1]`. -/
theorem example4_1_decoupledFuzzyStable :
    IsDecoupledLocallyAsymptoticallyFuzzyStable example41Coeff
      (fun α μa ↦ eqE4 ((example41Coeff 1).hmf α (μa 1)) ((example41Coeff 2).hmf α (μa 2))
        ((example41Coeff 4).hmf α (μa 4))) := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]; intro α hα μa hμa
  obtain ⟨h0p, _, h0u⟩ := tri_hmf_pos_bounds_eq (example41Coeff 0) (by norm_num) rfl hα (hμa 0)
  obtain ⟨h1p, h1l, h1u⟩ := tri_hmf_pos_bounds_eq (example41Coeff 1) (by norm_num) rfl hα (hμa 1)
  obtain ⟨h2p, _, h2u⟩ := tri_hmf_pos_bounds_eq (example41Coeff 2) (by norm_num) rfl hα (hμa 2)
  obtain ⟨h3p, _, _⟩ := tri_hmf_pos_bounds_eq (example41Coeff 3) (by norm_num) rfl hα (hμa 3)
  obtain ⟨h4p, h4l, h4u⟩ := tri_hmf_pos_bounds_eq (example41Coeff 4) (by norm_num) rfl hα (hμa 4)
  rw [isPointwiseHurwitzStableAt_def]
  refine ⟨isPreyPredatorEquilibrium_eqE4 _ _ h1p h2p h4p,
    (isHurwitzStable_jacobian_eqE4_iff h0p h1p h2p h3p h4p).mpr ?_⟩
  set d := (example41Coeff 1).hmf α (μa 1) * (example41Coeff 2).hmf α (μa 2) +
    (example41Coeff 4).hmf α (μa 4)
  have hd_le : d ≤ 24 / 5 := by dsimp only [d]; nlinarith
  have hd2_le : d ^ 2 ≤ (24 / 5) ^ 2 := by nlinarith [show 0 < d by positivity]
  have h4_sq : 1 ≤ ((example41Coeff 4).hmf α (μa 4)) ^ 2 := by nlinarith
  rw [lt_div_iff₀ (sq_pos_of_pos (by positivity))]; nlinarith

/-- Decoupled-RDM local asymptotic fuzzy stability for Example 4.2 (`abb.tex:575-608`): $E_5$ is
Hurwitz stable across all `α ∈ [0, 1]` and all independent `μa : Fin 5 → [0, 1]`. -/
theorem example4_2_decoupledFuzzyStable :
    IsDecoupledLocallyAsymptoticallyFuzzyStable example42Coeff
      (fun α μa ↦ eqE5 ((example42Coeff 0).hmf α (μa 0)) ((example42Coeff 2).hmf α (μa 2))
        ((example42Coeff 3).hmf α (μa 3))) := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]; intro α hα μa hμa
  obtain ⟨h0p, h0l, h0u⟩ := tri_hmf_pos_bounds_eq (example42Coeff 0) (by norm_num) rfl hα (hμa 0)
  obtain ⟨h1p, _, h1u⟩ := tri_hmf_pos_bounds_eq (example42Coeff 1) (by norm_num) rfl hα (hμa 1)
  obtain ⟨h2p, _, h2u⟩ := tri_hmf_pos_bounds_eq (example42Coeff 2) (by norm_num) rfl hα (hμa 2)
  obtain ⟨h3p, h3l, h3u⟩ := tri_hmf_pos_bounds_eq (example42Coeff 3) (by norm_num) rfl hα (hμa 3)
  obtain ⟨h4p, _, _⟩ := tri_hmf_pos_bounds_eq (example42Coeff 4) (by norm_num) rfl hα (hμa 4)
  rw [isPointwiseHurwitzStableAt_def]
  refine ⟨isPreyPredatorEquilibrium_eqE5 _ _ h0p h2p h3p,
    (isHurwitzStable_jacobian_eqE5_iff h0p h1p h2p h3p h4p).mpr ?_⟩
  set d := (example42Coeff 0).hmf α (μa 0) * (example42Coeff 2).hmf α (μa 2) +
    (example42Coeff 3).hmf α (μa 3)
  have hd_le : d ≤ 24 / 5 := by dsimp only [d]; nlinarith
  have hd2_le : d ^ 2 ≤ (24 / 5) ^ 2 := by nlinarith [show 0 < d by positivity]
  have h3_sq : 1 ≤ ((example42Coeff 3).hmf α (μa 3)) ^ 2 := by nlinarith
  rw [lt_div_iff₀ (sq_pos_of_pos (by positivity))]; nlinarith

/-- Decoupled-RDM local asymptotic fuzzy stability for Example 4.3 (`abb.tex:633-665`): $E_6$ is
Hurwitz stable across all `α ∈ [0, 1]` and all independent `μa : Fin 5 → [0, 1]`. -/
theorem example4_3_decoupledFuzzyStable :
    IsDecoupledLocallyAsymptoticallyFuzzyStable example43Coeff
      (fun α μa ↦ eqE6 ((example43Coeff 2).hmf α (μa 2)) ((example43Coeff 3).hmf α (μa 3))
        ((example43Coeff 4).hmf α (μa 4))) := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]; intro α hα μa hμa
  obtain ⟨h0p, h0l, _⟩ := tri_hmf_pos_bounds_eq (example43Coeff 0) (by norm_num) rfl hα (hμa 0)
  obtain ⟨h1p, h1l, _⟩ := tri_hmf_pos_bounds_eq (example43Coeff 1) (by norm_num) rfl hα (hμa 1)
  obtain ⟨h2p, h2l, _⟩ := tri_hmf_pos_bounds_eq (example43Coeff 2) (by norm_num) rfl hα (hμa 2)
  obtain ⟨h3p, _, h3u⟩ := tri_hmf_pos_bounds_eq (example43Coeff 3) (by norm_num) rfl hα (hμa 3)
  obtain ⟨h4p, _, h4u⟩ := tri_hmf_pos_bounds_eq (example43Coeff 4) (by norm_num) rfl hα (hμa 4)
  rw [isPointwiseHurwitzStableAt_def]
  refine ⟨isPreyPredatorEquilibrium_eqE6 _ _ _ _ h2p,
    (isHurwitzStable_jacobian_eqE6_iff h0p h1p h2p h3p h4p).mpr ?_⟩
  have hprod : 6 ≤ (example43Coeff 0).hmf α (μa 0) * (example43Coeff 1).hmf α (μa 1) := by
    nlinarith
  have hsq : 9 ≤ ((example43Coeff 2).hmf α (μa 2)) ^ 2 := by nlinarith
  have hsum : ((example43Coeff 3).hmf α (μa 3) + (example43Coeff 4).hmf α (μa 4)) ^ 2 ≤
    (303 / 100) ^ 2 := by nlinarith
  rw [div_lt_iff₀ (sq_pos_of_pos h2p)]; nlinarith

/-- (viii) Decoupled-RDM repaired fuzzy local stability theorem for $\widehat{E}_7$:
for positive fuzzy parameters `a` with `(a 0).upper 0 ≤ (a 1).lower 0` (ensuring
`a₁.hmf α (μa 0) ≤ a₂.hmf α (μa 1)` for all independent RDM coordinates), `(1 : FuzzyNumber) ≤ a 2`,
pointwise positivity of $\widehat{E}_7$, and
`(a 2).hmf α (μa 2) * √((a 0).hmf α (μa 0) * (a 1).hmf α (μa 1)) < (a 3).hmf α (μa 3) +`
`(a 4).hmf α (μa 4)`, $\widehat{E}_7$ is decoupled locally asymptotically fuzzy stable. -/
theorem isDecoupledLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one {a : Fin 5 → FuzzyNumber}
    (ha : ∀ k, (a k).IsPositive) (ha₁₂ : (a 0).upper 0 ≤ (a 1).lower 0)
    (ha₃ : (1 : FuzzyNumber) ≤ a 2)
    (hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ c,
      0 < eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4)) c)
    (hcap : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) →
      (a 2).hmf α (μa 2) * Real.sqrt ((a 0).hmf α (μa 0) * (a 1).hmf α (μa 1)) <
        (a 3).hmf α (μa 3) + (a 4).hmf α (μa 4)) :
    IsDecoupledLocallyAsymptoticallyFuzzyStable a
      (fun α μa ↦ eqE7 ((a 0).hmf α (μa 0)) ((a 1).hmf α (μa 1)) ((a 2).hmf α (μa 2))
        ((a 3).hmf α (μa 3)) ((a 4).hmf α (μa 4))) := by
  rw [isDecoupledLocallyAsymptoticallyFuzzyStable_iff]; intro α hα μa hμa
  have hp : ∀ k, 0 < (a k).hmf α (μa k) := fun k ↦ (ha k).hmf_pos α (hμa k)
  have h12 : (a 0).hmf α (μa 0) ≤ (a 1).hmf α (μa 1) := by
    have h0le := ((a 0).hmf_mem_Icc_of_le ⟨le_rfl, zero_le_one⟩ hα hα.1 (hμa 0)).2
    have h1ge := ((a 1).hmf_mem_Icc_of_le ⟨le_rfl, zero_le_one⟩ hα hα.1 (hμa 1)).1
    exact h0le.trans (ha₁₂.trans h1ge)
  have h3 : 1 ≤ (a 2).hmf α (μa 2) := by
    simpa [FuzzyNumber.hmf_one] using FuzzyNumber.le_iff_hmf.mp ha₃ α hα (μa 2) (hμa 2)
  rw [isPointwiseHurwitzStableAt_def]
  exact ⟨isPreyPredatorEquilibrium_eqE7 _ (hp 0) (hp 1) (hp 3) (hp 4),
    isHurwitzStable_jacobian_eqE7_of_ge_one (hp 0) h12 h3 (hp 3) (hp 4)
      (hpos α hα μa hμa 0) (hpos α hα μa hμa 1) (hcap α hα μa hμa)⟩

/-- Concrete strictly positive non-crisp triangular fuzzy parameter tuple
`![(1, 2, 3), (4, 5, 6), (1, 2, 3), (18, 19, 20), (1, 3/2, 2)]` on which $\widehat{E}_7$ is
positive and decoupled locally asymptotically fuzzy stable across all independent
`μa : Fin 5 → [0, 1]`. -/
noncomputable def decoupledStableEqE7Coeff : Fin 5 → FuzzyNumber :=
  ![FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 4 5 6 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 2 3 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 18 19 20 (by norm_num) (by norm_num),
    FuzzyNumber.triangular 1 (3 / 2) 2 (by norm_num) (by norm_num)]

/-- Core value `(decoupledStableEqE7Coeff k).hmf 1 μ` across all `μ : ℝ`. -/
theorem decoupledStableEqE7Coeff_hmf_one (μ : ℝ) :
    (decoupledStableEqE7Coeff 0).hmf 1 μ = 2 ∧
      (decoupledStableEqE7Coeff 1).hmf 1 μ = 5 ∧
      (decoupledStableEqE7Coeff 2).hmf 1 μ = 2 ∧
      (decoupledStableEqE7Coeff 3).hmf 1 μ = 19 ∧
      (decoupledStableEqE7Coeff 4).hmf 1 μ = 3 / 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> simp [decoupledStableEqE7Coeff]

/-- Intended-domain decoupled non-crisp positive fuzzy witness for $\widehat{E}_7$:
`decoupledStableEqE7Coeff` has strictly positive non-crisp triangular components and satisfies
pointwise $\widehat{E}_7$ positivity and `IsDecoupledLocallyAsymptoticallyFuzzyStable` across
all `α ∈ [0, 1]` and independent `μa : Fin 5 → [0, 1]`. -/
theorem decoupledStableEqE7Coeff_isPositive_and_decoupledFuzzyStable :
    (∀ k, (decoupledStableEqE7Coeff k).IsPositive ∧
      (decoupledStableEqE7Coeff k).lower 0 < (decoupledStableEqE7Coeff k).upper 0) ∧
    (∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ c,
      0 < eqE7 ((decoupledStableEqE7Coeff 0).hmf α (μa 0))
        ((decoupledStableEqE7Coeff 1).hmf α (μa 1))
        ((decoupledStableEqE7Coeff 2).hmf α (μa 2))
        ((decoupledStableEqE7Coeff 3).hmf α (μa 3))
        ((decoupledStableEqE7Coeff 4).hmf α (μa 4)) c) ∧
    IsDecoupledLocallyAsymptoticallyFuzzyStable decoupledStableEqE7Coeff
      (fun α μa ↦ eqE7 ((decoupledStableEqE7Coeff 0).hmf α (μa 0))
        ((decoupledStableEqE7Coeff 1).hmf α (μa 1))
        ((decoupledStableEqE7Coeff 2).hmf α (μa 2))
        ((decoupledStableEqE7Coeff 3).hmf α (μa 3))
        ((decoupledStableEqE7Coeff 4).hmf α (μa 4))) := by
  have hk : ∀ k, (decoupledStableEqE7Coeff k).IsPositive ∧
      (decoupledStableEqE7Coeff k).lower 0 < (decoupledStableEqE7Coeff k).upper 0 := fun k ↦ by
    fin_cases k <;>
      exact ⟨(FuzzyNumber.isPositive_triangular_iff _ _).mpr (by norm_num),
        by dsimp [decoupledStableEqE7Coeff]; norm_num⟩
  have hpos : ∀ α ∈ Set.Icc (0 : ℝ) 1, ∀ μa : Fin 5 → ℝ, (∀ k, μa k ∈ Set.Icc (0 : ℝ) 1) → ∀ c,
      0 < eqE7 ((decoupledStableEqE7Coeff 0).hmf α (μa 0))
        ((decoupledStableEqE7Coeff 1).hmf α (μa 1)) ((decoupledStableEqE7Coeff 2).hmf α (μa 2))
        ((decoupledStableEqE7Coeff 3).hmf α (μa 3)) ((decoupledStableEqE7Coeff 4).hmf α (μa 4))
        c := fun α hα μa hμa c ↦ by
    obtain ⟨h0p, h0l, h0u⟩ :=
      tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 0) (by norm_num) rfl hα (hμa 0)
    obtain ⟨h1p, h1l, h1u⟩ :=
      tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 1) (by norm_num) rfl hα (hμa 1)
    obtain ⟨h2p, h2l, _⟩ :=
      tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 2) (by norm_num) rfl hα (hμa 2)
    obtain ⟨h3p, h3l, _⟩ :=
      tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 3) (by norm_num) rfl hα (hμa 3)
    obtain ⟨h4p, h4l, h4u⟩ :=
      tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 4) (by norm_num) rfl hα (hμa 4)
    refine (eqE7_pos_iff h0p h1p h2p h3p h4p).mpr ⟨?_, ?_⟩ c
    · have hsq : Real.sqrt ((decoupledStableEqE7Coeff 0).hmf α (μa 0) /
          (decoupledStableEqE7Coeff 1).hmf α (μa 1)) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt ((div_le_one h1p).mpr (by linarith))
      nlinarith
    · have hdiv : (decoupledStableEqE7Coeff 1).hmf α (μa 1) /
          (decoupledStableEqE7Coeff 0).hmf α (μa 0) ≤ 6 := (div_le_iff₀ h0p).mpr (by nlinarith)
      have hsq : Real.sqrt ((decoupledStableEqE7Coeff 1).hmf α (μa 1) /
          (decoupledStableEqE7Coeff 0).hmf α (μa 0)) < 5 / 2 :=
        (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
      nlinarith
  have ha12 : (decoupledStableEqE7Coeff 0).upper 0 ≤ (decoupledStableEqE7Coeff 1).lower 0 := by
    dsimp [decoupledStableEqE7Coeff]
    rw [FuzzyNumber.triangular_upper_of_mem_Icc _ _ ⟨le_rfl, zero_le_one⟩,
      FuzzyNumber.triangular_lower_of_mem_Icc _ _ ⟨le_rfl, zero_le_one⟩]; norm_num
  have ha3 : (1 : FuzzyNumber) ≤ decoupledStableEqE7Coeff 2 :=
    FuzzyNumber.le_iff_hmf.mpr fun α hα μ hμ ↦ by
      rw [FuzzyNumber.hmf_one]
      exact (tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 2) (by norm_num) rfl hα hμ).2.1
  refine ⟨hk, hpos, isDecoupledLocallyAsymptoticallyFuzzyStable_eqE7_of_ge_one
    (fun k ↦ (hk k).1) ha12 ha3 hpos fun α hα μa hμa ↦ ?_⟩
  obtain ⟨_, _, h0u⟩ :=
    tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 0) (by norm_num) rfl hα (hμa 0)
  obtain ⟨_, _, h1u⟩ :=
    tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 1) (by norm_num) rfl hα (hμa 1)
  obtain ⟨h2p, _, h2u⟩ :=
    tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 2) (by norm_num) rfl hα (hμa 2)
  obtain ⟨_, h3l, _⟩ :=
    tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 3) (by norm_num) rfl hα (hμa 3)
  obtain ⟨_, h4l, _⟩ :=
    tri_hmf_pos_bounds_eq (decoupledStableEqE7Coeff 4) (by norm_num) rfl hα (hμa 4)
  have hsq : Real.sqrt ((decoupledStableEqE7Coeff 0).hmf α (μa 0) *
      (decoupledStableEqE7Coeff 1).hmf α (μa 1)) < 5 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by nlinarith)
  nlinarith [h2p.le]

end Papers.arxiv_2211_09700

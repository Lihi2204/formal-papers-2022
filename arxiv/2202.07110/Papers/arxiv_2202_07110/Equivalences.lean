module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilay Duruk Mutlubas, Igor Leite Freire,
   "The Cauchy problem and continuation of periodic solutions for a generalized Camassa-Holm
   equation", arXiv:2202.07110, https://arxiv.org/abs/2202.07110, DOI:
   https://doi.org/10.1080/00036811.2022.2057304. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_07110.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp

/-!
# Functional Bounds, Spectral Commutation, and PDE Equivalences for arXiv:2202.07110

This module proves:
1. Norm equivalence `(1 / 4) * ‖u‖ ^ 2 ≤ functionalI u ≤ (1 / 2) * ‖u‖ ^ 2` for `(4.0.4)` and the
   integral formula for `conservedH2` `(3.0.5)`.
2. Spectral commutation of `PeriodicSobolev.toLower`, `derivL`, `helmholtzL`, and `helmholtzInvL`.
3. Exact equivalence between strong `H^3` solutions of `(1.0.1)` (`IsStrongSolutionOn`),
   momentum transport solutions `(3.0.1)` (`IsMomentumSolutionOn`), and nonlocal solutions
   `(6.0.5)` (`IsNonlocalSolutionOn` at `s = 3`).
4. Time-translation invariance and pointwise temporal differentiability of `IsNonlocalSolutionOn`.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_07110

open Filter MeasureTheory Metric Set Topology
open UnitAddTorus
open scoped ContDiff InnerProductSpace Interval Real

/-! ### 1. Functional Bounds for `(3.0.5)` and `(4.0.4)` -/

section FunctionalBounds

/-- Explicit integral formula for `conservedH2` `(3.0.5)` on `u : PeriodicSobolev 1 1 2`. -/
theorem conservedH2_eq_integral (u : PeriodicSobolev 1 1 2) :
    conservedH2 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) =
      (1 / 2 : ℝ) * ∫ x in (0 : ℝ)..1,
        (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u x ^ 2 +
          deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u) x ^ 2) := by
  rw [conservedH2_def, PeriodicSobolev.norm_sq_succ 0]
  have h0 : ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u x ^ 2 := by
    rw [PeriodicSobolev.norm_zero_order, ← real_inner_self_eq_norm_sq,
      PeriodicSobolev.toL2_toLower, PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 2) (by omega : 1 ≤ 2)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  have h1 : ‖PeriodicSobolev.derivL 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u)‖ ^ 2 =
      ∫ x in (0 : ℝ)..1, deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u) x ^ 2 := by
    rw [PeriodicSobolev.norm_zero_order, ← real_inner_self_eq_norm_sq,
      ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) u,
      PeriodicSobolev.toL2_toLower,
      PeriodicSobolev.inner_toL2_eq_integral_evalLift (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) u x]
    ring
  have hder_cont :
      Continuous fun x ↦ deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u) x :=
    (PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 1) (PeriodicSobolev.derivL 1 u)).congr
      fun x ↦ (PeriodicSobolev.deriv_evalLift (by omega : 1 ≤ 1) u x).symm
  have hi0 : IntervalIntegrable
      (fun x ↦ PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u x ^ 2) volume 0 1 :=
    ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 2) u).pow 2).intervalIntegrable 0 1
  have hi1 : IntervalIntegrable
      (fun x ↦ deriv (PeriodicSobolev.evalLift (by omega : 1 ≤ 2) u) x ^ 2) volume 0 1 :=
    (hder_cont.pow 2).intervalIntegrable 0 1
  rw [h0, h1, ← intervalIntegral.integral_add hi0 hi1]

private lemma norm_sq_h3_decomp (u : PeriodicSobolev 1 1 3) :
    ‖u‖ ^ 2 =
      ‖PeriodicSobolev.toLower (by omega : 0 ≤ 3) u‖ ^ 2 +
        3 * ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 +
        3 * ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 +
        ‖PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := by
  have h3 := PeriodicSobolev.norm_sq_succ 2 u
  have h2u := PeriodicSobolev.norm_sq_succ 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u)
  have h2d := PeriodicSobolev.norm_sq_succ 1 (PeriodicSobolev.derivL 2 u)
  have h1u := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u))
  have h1d := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
  have h1dd := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))
  have hd1 : PeriodicSobolev.derivL 1 (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) =
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) :=
    (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u).symm
  have hd0 : PeriodicSobolev.derivL 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u) :=
    (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 2) u).symm
  have hd0d : PeriodicSobolev.derivL 0
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) :=
    (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 2 u)).symm
  simp only [PeriodicSobolev.toLower_toLower] at h2u h1u h1d
  rw [hd1] at h2u
  rw [hd0] at h1u
  rw [hd0d] at h1d
  linarith

private lemma functionalI_decomp (u : PeriodicSobolev 1 1 3) :
    functionalI u =
      (1 / 4 : ℝ) * ‖PeriodicSobolev.toLower (by omega : 0 ≤ 3) u‖ ^ 2 +
        (3 / 4 : ℝ) *
          ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 +
        ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
          (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 +
        (1 / 2 : ℝ) *
          ‖PeriodicSobolev.derivL 0
            (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := by
  have h1u := PeriodicSobolev.norm_sq_succ 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u)
  have h1d := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u))
  have h1dd := PeriodicSobolev.norm_sq_succ 0
    (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))
  have hd0 : PeriodicSobolev.derivL 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u) :=
    (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 2) u).symm
  have hd0d : PeriodicSobolev.derivL 0
      (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) :=
    (PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1) (PeriodicSobolev.derivL 2 u)).symm
  simp only [PeriodicSobolev.toLower_toLower] at h1u h1d
  rw [hd0] at h1u
  rw [hd0d] at h1d
  rw [functionalI_def]
  linarith

/-- Lower norm bound for `(4.0.4)`: $\frac{1}{4}\|u\|_{H^3}^2 \le I(u)$. -/
theorem functionalI_lower_bound (u : PeriodicSobolev 1 1 3) :
    (1 / 4 : ℝ) * ‖u‖ ^ 2 ≤ functionalI u := by
  rw [norm_sq_h3_decomp u, functionalI_decomp u]
  have h0 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 3) u‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖PeriodicSobolev.derivL 0
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := sq_nonneg _
  linarith

/-- Upper norm bound for `(4.0.4)`: $I(u) \le \frac{1}{2}\|u\|_{H^3}^2$. -/
theorem functionalI_upper_bound (u : PeriodicSobolev 1 1 3) :
    functionalI u ≤ (1 / 2 : ℝ) * ‖u‖ ^ 2 := by
  rw [norm_sq_h3_decomp u, functionalI_decomp u]
  have h0 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 3) u‖ ^ 2 := sq_nonneg _
  have h1 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)‖ ^ 2 :=
    sq_nonneg _
  have h2 : 0 ≤ ‖PeriodicSobolev.toLower (by omega : 0 ≤ 1)
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := sq_nonneg _
  have h3 : 0 ≤ ‖PeriodicSobolev.derivL 0
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u))‖ ^ 2 := sq_nonneg _
  linarith

/-- Non-negativity of `functionalI`. -/
theorem functionalI_nonneg (u : PeriodicSobolev 1 1 3) : 0 ≤ functionalI u :=
  le_trans (by positivity) (functionalI_lower_bound u)

end FunctionalBounds

/-! ### 2. Spectral Commutation of `toLower`, `derivL`, `helmholtzL`, and `helmholtzInvL` -/

section SpectralCommutation

/-- `PeriodicSobolev.toLower` commutes with `PeriodicSobolev.helmholtzL`. -/
theorem toLower_helmholtzL {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev 1 1 (m₂ + 2)) :
    PeriodicSobolev.toLower h (PeriodicSobolev.helmholtzL m₂ u) =
      PeriodicSobolev.helmholtzL m₁ (PeriodicSobolev.toLower (Nat.add_le_add_right h 2) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.val_toLower, PeriodicSobolev.torusCosCoeff_helmholtzL]
  · simp [PeriodicSobolev.val_toLower, PeriodicSobolev.torusSinCoeff_helmholtzL]

/-- `PeriodicSobolev.derivL` commutes with `PeriodicSobolev.helmholtzL`. -/
theorem derivL_helmholtzL (m : ℕ) (u : PeriodicSobolev 1 1 (m + 3)) :
    PeriodicSobolev.derivL m (PeriodicSobolev.helmholtzL (m + 1) u) =
      PeriodicSobolev.helmholtzL m (PeriodicSobolev.derivL (m + 2) u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.torusCosCoeff_derivL, PeriodicSobolev.torusCosCoeff_helmholtzL,
      PeriodicSobolev.torusSinCoeff_helmholtzL]; ring
  · simp [PeriodicSobolev.torusSinCoeff_derivL, PeriodicSobolev.torusCosCoeff_helmholtzL,
      PeriodicSobolev.torusSinCoeff_helmholtzL]; ring

/-- `PeriodicSobolev.derivL` commutes with `PeriodicSobolev.helmholtzInvL`. -/
theorem derivL_helmholtzInvL (m : ℕ) (u : PeriodicSobolev 1 1 (m + 1)) :
    PeriodicSobolev.derivL (m + 2) (PeriodicSobolev.helmholtzInvL (m + 1) u) =
      PeriodicSobolev.helmholtzInvL m (PeriodicSobolev.derivL m u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.torusCosCoeff_derivL, PeriodicSobolev.torusCosCoeff_helmholtzInvL,
      PeriodicSobolev.torusSinCoeff_helmholtzInvL]; ring
  · simp [PeriodicSobolev.torusSinCoeff_derivL, PeriodicSobolev.torusCosCoeff_helmholtzInvL,
      PeriodicSobolev.torusSinCoeff_helmholtzInvL]; ring

/-- `PeriodicSobolev.toLower` commutes with `PeriodicSobolev.helmholtzInvL`. -/
theorem toLower_helmholtzInvL {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (u : PeriodicSobolev 1 1 m₂) :
    PeriodicSobolev.toLower (Nat.add_le_add_right h 2) (PeriodicSobolev.helmholtzInvL m₂ u) =
      PeriodicSobolev.helmholtzInvL m₁ (PeriodicSobolev.toLower h u) := by
  apply PeriodicSobolev.ext
  refine eq_of_torusCoeff_eq_periodic one_pos (fun k ↦ ?_) (fun k ↦ ?_)
  · simp [PeriodicSobolev.val_toLower, PeriodicSobolev.torusCosCoeff_helmholtzInvL]
  · simp [PeriodicSobolev.val_toLower, PeriodicSobolev.torusSinCoeff_helmholtzInvL]

end SpectralCommutation

/-! ### 3. Equivalence Between Strong `(1.0.1)` and Momentum `(3.0.1)` Solutions -/

section MomentumEquivalence

private lemma mulPow_toLower {m₁ m₂ : ℕ} (hm₁ : 1 ≤ m₁) (h : m₁ ≤ m₂)
    (u : PeriodicSobolev 1 1 m₂) (n : ℕ) :
    PeriodicSobolev.mulPow hm₁ (PeriodicSobolev.toLower h u) n =
      PeriodicSobolev.toLower h (PeriodicSobolev.mulPow (hm₁.trans h) u n) := by
  apply PeriodicSobolev.evalLift_injective hm₁
  ext x
  simp only [PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower]

private lemma mul_mulPow_succ {m : ℕ} (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) (n : ℕ) :
    PeriodicSobolev.mul hm (PeriodicSobolev.mulPow hm u n) u =
      PeriodicSobolev.mulPow hm u (n + 1) :=
  (PeriodicSobolev.mulPow_succ hm u n).symm

/-- Pointwise algebraic identity relating the spatial momentum terms in `(3.0.1)` and `(1.0.1)`
for `u : PeriodicSobolev 1 1 3` and `1 ≤ p`. -/
theorem momentum_terms_eq (b c : ℝ) {p : ℕ} (hp : 1 ≤ p) (u : PeriodicSobolev 1 1 3) :
    zeroOrderMulCont
        (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
        (continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
        (fun x ↦ by
          dsimp only
          rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
        (PeriodicSobolev.derivL 0 (momentum u)) +
      b • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
          (momentum u)) =
      (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) -
        b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p u) -
        dispTerm c p u := by
  have hm_eq : momentum u = PeriodicSobolev.toLower (by omega : 1 ≤ 3) u -
      PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u) := by
    rw [momentum_def, PeriodicSobolev.helmholtzL_eq_sub_derivL_comp]
  have hdm : PeriodicSobolev.derivL 0 (momentum u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u) -
        PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) := by
    rw [hm_eq, map_sub, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 2) u]
  have hup_eq :
      zeroOrderMulCont
          (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
          (continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
          (fun x ↦ by
            dsimp only
            rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
          (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)) =
        c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) := by
    have hcongr :
        zeroOrderMulCont
            (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
            (continuous_const.mul
              ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p))
            (fun x ↦ by
              dsimp only
              rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x])
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)) =
          zeroOrderMulCont
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (c • PeriodicSobolev.mulPow (by omega : 1 ≤ 2)
                (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) p))
            (PeriodicSobolev.continuous_evalLift _ _)
            (PeriodicSobolev.periodic_evalLift _ _)
            (PeriodicSobolev.toLower (by omega : 0 ≤ 2) (PeriodicSobolev.derivL 2 u)) := by
      refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) _
      rw [PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mulPow,
        PeriodicSobolev.evalLift_toLower]
    rw [hcongr, zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 2) (by omega : 1 ≤ 2),
      map_smul, PeriodicSobolev.smul_mul, PeriodicSobolev.mul_toLower, map_smul,
      PeriodicSobolev.toLower_toLower, convTerm_def]
  have hconv1 : PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u)) := by
    rw [← PeriodicSobolev.toLower_toLower (by omega : 0 ≤ 1) (by omega : 1 ≤ 2) (convTerm p u)]
    congr 1
    apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 1)
    ext x
    simp only [convTerm_def, PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_mul,
      PeriodicSobolev.evalLift_mulPow]
    have hp1 : p = (p - 1) + 1 := (Nat.sub_add_cancel hp).symm
    conv_lhs => rw [hp1, pow_succ]
    ring
  have hquad : PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 3) u) (p - 1))
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u)))
      (PeriodicSobolev.derivL 1 (PeriodicSobolev.derivL 2 u)) = quadTerm p u := by
    rw [quadTerm_def]
  have ha_cont : Continuous
      (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p) :=
    continuous_const.mul ((PeriodicSobolev.continuous_evalLift (by omega : 1 ≤ 3) u).pow p)
  have ha_per : Function.Periodic
      (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p) 1 := fun x ↦ by
    dsimp only
    rw [PeriodicSobolev.periodic_evalLift (by omega : 1 ≤ 3) u x]
  have hterm0 :
      zeroOrderMulCont
          (fun x ↦ c * PeriodicSobolev.evalLift (by omega : 1 ≤ 3) u x ^ p)
          ha_cont ha_per (PeriodicSobolev.derivL 0 (momentum u)) =
        c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p u) - dispTerm c p u := by
    rw [hdm, zeroOrderMulCont_sub _ ha_cont ha_per, dispTerm_def]
    congr 1
  rw [hterm0, hm_eq, PeriodicSobolev.mul_sub, map_sub, smul_sub, hquad, ← hconv1, add_smul]
  abel

/-- Equivalence between strong $H^3$ solutions of `(1.0.1)` and momentum transport
solutions `(3.0.1)` (`template.tex:249`). -/
theorem isStrongSolutionOn_iff_isMomentumSolutionOn (b c : ℝ) {p : ℕ} (hp : 1 ≤ p)
    (J : Set ℝ) (u : ℝ → PeriodicSobolev 1 1 3) :
    IsStrongSolutionOn b c p J u ↔ IsMomentumSolutionOn b c p J u := by
  rw [isStrongSolutionOn_iff, isMomentumSolutionOn_iff]
  refine and_congr_right fun _ ↦ exists_congr fun ut ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  have hm := momentum_terms_eq b c hp (u t)
  constructor
  · intro h
    rw [add_assoc, hm]
    calc PeriodicSobolev.helmholtzL 0 (ut t) +
          ((b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) -
            b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) -
            dispTerm c p (u t))
        = (PeriodicSobolev.helmholtzL 0 (ut t) +
            (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t))) -
          (b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
            dispTerm c p (u t)) := by abel
      _ = 0 := sub_eq_zero.mpr h
  · intro h
    rw [add_assoc, hm] at h
    exact sub_eq_zero.mp (by
      calc (PeriodicSobolev.helmholtzL 0 (ut t) +
              (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t))) -
            (b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
              dispTerm c p (u t))
          = PeriodicSobolev.helmholtzL 0 (ut t) +
              ((b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) -
                b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) -
                dispTerm c p (u t)) := by abel
        _ = 0 := h)

end MomentumEquivalence

/-! ### 4. Equivalence Between Strong `(1.0.1)` and Nonlocal `(6.0.5)` Solutions -/

section NonlocalEquivalence

private def sobolevNonlocalDensity (b c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 2) :
    PeriodicSobolev 1 1 1 :=
  ((3 * (p : ℝ) * c - b) / 2) •
      PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
          (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) (p - 1))
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.derivL 1 u) (PeriodicSobolev.derivL 1 u)) +
    (b / ((p : ℝ) + 1)) •
      PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) (p + 1)

private def sobolevNonlocalRem (b c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 2) :
    PeriodicSobolev 1 1 1 :=
  if p ≤ 1 then 0
  else (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
    PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
        (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u) (p - 2))
      (PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.derivL 1 u)
        (PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.derivL 1 u) (PeriodicSobolev.derivL 1 u)))

private lemma evalLift_sobolevNonlocalDensity (b c : ℝ) (p : ℕ) (u : PeriodicSobolev 1 1 3)
    (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
        (sobolevNonlocalDensity b c p (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u)) x =
      nonlocalDensity b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) u.toRealFracSobolev x := by
  rw [sobolevNonlocalDensity, PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_smul,
    PeriodicSobolev.evalLift_smul, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mul,
    PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_mulPow,
    PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_toLower]
  rw [nonlocalDensity_apply, fracEval_toRealFracSobolev (by omega : 1 ≤ 3) u x,
    fracDeriv_toRealFracSobolev (by omega : 1 ≤ 2) u,
    fracEval_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) x,
    ← PeriodicSobolev.evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)
      (PeriodicSobolev.derivL 2 u) x,
    ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u]
  ring

private lemma zeroOrderMulCont_const_mul (c : ℝ) (a : ℝ → ℝ) (ha : Continuous a)
    (hper : Function.Periodic a 1) (v : PeriodicSobolev 1 1 0) :
    c • zeroOrderMulCont a ha hper v =
      zeroOrderMulCont (fun x ↦ c * a x) (continuous_const.mul ha)
        (fun x ↦ by dsimp only; rw [hper x]) v := by
  apply PeriodicSobolev.ext; apply Lp.ext
  refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
  let hper_mul : Function.Periodic (fun x ↦ c * a x) 1 := fun x ↦ by dsimp only; rw [hper x]
  have hsm := (ae_periodicBoxMeasure_iff one_pos).mp
    (Lp.coeFn_smul c (zeroOrderMulCont a ha hper v).val)
  filter_upwards [zeroOrderMulCont_ae_eq a ha hper v,
    zeroOrderMulCont_ae_eq (fun x ↦ c * a x) (continuous_const.mul ha)
      hper_mul v, hsm] with z hv hcv hs
  rw [PeriodicSobolev.val_smul]
  rw [hs, Pi.smul_apply, smul_eq_mul, hv, hcv]
  have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
    ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
  conv_lhs => rw [hz0, Fourier.unitCircleLift_coe hper]
  conv_rhs => rw [hz0, Fourier.unitCircleLift_coe hper_mul]
  ring

private lemma evalLift_helmholtzInvL_sobolevNonlocalRem (b c : ℝ) (p : ℕ)
    (u : PeriodicSobolev 1 1 3) (x : ℝ) :
    PeriodicSobolev.evalLift (by omega : 1 ≤ 3)
        (PeriodicSobolev.helmholtzInvL 1
          (sobolevNonlocalRem b c p (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u))) x =
      nonlocalRemainder b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) u.toRealFracSobolev x := by
  rw [sobolevNonlocalRem]
  split_ifs with hp
  · rw [nonlocalRemainder_apply]
    simp [hp]
  · rw [map_smul, PeriodicSobolev.evalLift_smul,
      PeriodicSobolev.evalLift_helmholtzInvL (by omega : 1 ≤ 1)]
    rw [nonlocalRemainder_apply]
    simp only [hp, ↓reduceIte]
    congr 2
    ext y
    rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mul,
      PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
      PeriodicSobolev.evalLift_toLower, PeriodicSobolev.evalLift_toLower,
      fracEval_toRealFracSobolev (by omega : 1 ≤ 3) u y,
      fracDeriv_toRealFracSobolev (by omega : 1 ≤ 2) u,
      fracEval_toLower,
      fracEval_toRealFracSobolev (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 u) y,
      ← PeriodicSobolev.evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2)
        (PeriodicSobolev.derivL 2 u) y,
      ← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) u]
    ring

private lemma mulPow_const_one (m : ℕ) (hm : 1 ≤ m) (u : PeriodicSobolev 1 1 m) :
    PeriodicSobolev.mul hm (PeriodicSobolev.const m 1) u = u := by
  apply PeriodicSobolev.evalLift_injective hm
  ext x
  rw [PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_const, one_mul]

private lemma nonlocal_spatial_helmholtz_eq (b c : ℝ) (p : ℕ) (v : PeriodicSobolev 1 1 3) :
    PeriodicSobolev.helmholtzL 0
        (c • convTerm p v +
          PeriodicSobolev.derivL 2
            (PeriodicSobolev.helmholtzInvL 1
              (sobolevNonlocalDensity b c p (PeriodicSobolev.toLower (by omega : 2 ≤ 3) v))) +
          PeriodicSobolev.toLower (by omega : 2 ≤ 3)
            (PeriodicSobolev.helmholtzInvL 1
              (sobolevNonlocalRem b c p (PeriodicSobolev.toLower (by omega : 2 ≤ 3) v)))) =
      (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) -
        b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) -
        dispTerm c p v := by
  let u₂ : PeriodicSobolev 1 1 2 := PeriodicSobolev.toLower (by omega : 2 ≤ 3) v
  let u₁ : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 3) v
  let vx : PeriodicSobolev 1 1 2 := PeriodicSobolev.derivL 2 v
  let vx₁ : PeriodicSobolev 1 1 1 := PeriodicSobolev.toLower (by omega : 1 ≤ 2) vx
  let vxx : PeriodicSobolev 1 1 1 := PeriodicSobolev.derivL 1 vx
  let vxxx : PeriodicSobolev 1 1 0 := PeriodicSobolev.derivL 0 vxx
  have hd_inv : PeriodicSobolev.helmholtzL 0
      (PeriodicSobolev.derivL 2
        (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalDensity b c p u₂))) =
      PeriodicSobolev.derivL 0 (sobolevNonlocalDensity b c p u₂) := by
    rw [← derivL_helmholtzL 0, PeriodicSobolev.helmholtzL_helmholtzInvL]
  have hr_inv : PeriodicSobolev.helmholtzL 0
      (PeriodicSobolev.toLower (by omega : 2 ≤ 3)
        (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalRem b c p u₂))) =
      PeriodicSobolev.toLower (by omega : 0 ≤ 1) (sobolevNonlocalRem b c p u₂) := by
    rw [← toLower_helmholtzL (by omega : 0 ≤ 1), PeriodicSobolev.helmholtzL_helmholtzInvL]
  rw [map_add, map_add, map_smul, hd_inv, hr_inv,
    PeriodicSobolev.helmholtzL_eq_sub_derivL_comp]
  have hQ_deriv : PeriodicSobolev.derivL 1 (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx) =
      (2 : ℝ) • PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx := by
    rw [PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1) vx vx, PeriodicSobolev.mul_comm _ vxx vx₁,
      ← two_smul ℝ]
  have hpow_succ_lower (n : ℕ) :
      PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ n) =
        PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ n := by
    simpa [u₁, u₂, PeriodicSobolev.toLower_toLower] using
      (mulPow_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 2) u₂ n).symm
  have hden2 : PeriodicSobolev.derivL 0
      (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p + 1)) =
      ((p : ℝ) + 1) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) := by
    have hpow2 : PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (p + 1) =
        PeriodicSobolev.toLower (by omega : 1 ≤ 2)
          (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ (p + 1)) :=
      (hpow_succ_lower (p + 1)).symm
    rw [hpow2, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1),
      PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ p, map_smul,
      show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
        PeriodicSobolev.toLower_toLower _ _ v,
      show PeriodicSobolev.derivL 1 u₂ = vx₁ from
        (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
      ← hpow_succ_lower p, PeriodicSobolev.mul_toLower, PeriodicSobolev.toLower_toLower,
      convTerm_def]
    push_cast
    rfl
  have hp1_nz : ((p : ℝ) + 1) ≠ 0 := by positivity
  have hdisp_eq :
      c • zeroOrderMulCont
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ p))
          (PeriodicSobolev.continuous_evalLift _ _)
          (PeriodicSobolev.periodic_evalLift _ _) vxxx =
        dispTerm c p v := by
    rw [zeroOrderMulCont_const_mul, dispTerm_def]
    refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) vxxx
    rw [PeriodicSobolev.evalLift_mulPow, PeriodicSobolev.evalLift_toLower]
  rcases p with _ | _ | k
  · have hconv0 : convTerm 0 v = PeriodicSobolev.mul (by omega : 1 ≤ 2)
        (PeriodicSobolev.const 2 1) vx := by
      rw [convTerm_def, PeriodicSobolev.mulPow_zero]
    have hconv0_eq : convTerm 0 v = vx := by rw [hconv0, mulPow_const_one]
    have hdconv0 : PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (convTerm 0 v)) =
        vxxx := by
      rw [hconv0_eq]
    have hquad0 : quadTerm 0 v = PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx := by
      rw [quadTerm_def, Nat.zero_sub, PeriodicSobolev.mulPow_zero, mulPow_const_one]
    have hden0 : PeriodicSobolev.derivL 0 (sobolevNonlocalDensity b c 0 u₂) =
        ((3 * ((0 : ℕ) : ℝ) * c - b) / 2) •
            ((2 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 0 v)) +
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 0 v) := by
      rw [sobolevNonlocalDensity, map_add, map_smul, map_smul]
      have hterm1 : PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (0 - 1))
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) =
          PeriodicSobolev.toLower (by omega : 1 ≤ 2)
            (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx) := by
        simp only [Nat.zero_sub, PeriodicSobolev.mulPow_zero]
        rw [mulPow_const_one, PeriodicSobolev.mul_toLower]
      rw [show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
          PeriodicSobolev.toLower_toLower _ _ v,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm]
      rw [hterm1, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hQ_deriv, map_smul,
        hquad0, hden2, smul_smul, smul_smul,
        div_mul_cancel₀ _ (by norm_num : ((0 : ℕ) : ℝ) + 1 ≠ 0)]
    have hrem0 : sobolevNonlocalRem b c 0 u₂ = 0 := by simp [sobolevNonlocalRem]
    have hdisp0 : c • vxxx = dispTerm c 0 v := by
      rw [← hdisp_eq]
      congr 1
      apply PeriodicSobolev.ext; apply Lp.ext
      refine (ae_periodicBoxMeasure_iff one_pos).mpr ?_
      filter_upwards [zeroOrderMulCont_ae_eq
          (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ 0))
          (PeriodicSobolev.continuous_evalLift _ _)
          (PeriodicSobolev.periodic_evalLift _ _) vxxx] with z hz
      rw [hz]
      have hz0 : z = fun _ : Fin 1 ↦ ((Quotient.out (z 0) : ℝ) : UnitAddCircle) := by
        ext i; rw [Subsingleton.elim i 0]; exact (QuotientAddGroup.out_eq' (z 0)).symm
      rw [hz0, Fourier.unitCircleLift_coe (PeriodicSobolev.periodic_evalLift _ _),
        PeriodicSobolev.evalLift_mulPow, pow_zero, one_mul]
    rw [hdconv0, smul_sub, hden0, hrem0, map_zero, add_zero, hdisp0]
    simp only [Nat.cast_zero, mul_zero]
    rw [zero_mul, zero_sub, smul_smul, show (-b / 2) * 2 = -b by ring, neg_smul, add_smul]
    abel
  · have hmul1 : PeriodicSobolev.mul (by omega : 1 ≤ 1)
        (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (1 - 1))
        (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) =
        PeriodicSobolev.toLower (by omega : 1 ≤ 2)
          (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx) := by
      simp only [Nat.sub_self, PeriodicSobolev.mulPow_zero]
      rw [mulPow_const_one, PeriodicSobolev.mul_toLower]
    have hquad1 : quadTerm 1 v = PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx := by
      rw [quadTerm_def, Nat.sub_self, PeriodicSobolev.mulPow_zero, mulPow_const_one]
    have hconv1 : PeriodicSobolev.derivL 1 (convTerm 1 v) =
        PeriodicSobolev.toLower (by omega : 1 ≤ 2) (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx) +
          PeriodicSobolev.mul (by omega : 1 ≤ 1) u₁ vxx := by
      rw [convTerm_def, PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1),
        PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ 0, Nat.cast_add, Nat.cast_zero,
        Nat.cast_one, zero_add, one_smul, PeriodicSobolev.mulPow_zero, mulPow_const_one,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
        ← PeriodicSobolev.mul_toLower, hpow_succ_lower 1, PeriodicSobolev.mulPow_succ,
        PeriodicSobolev.mulPow_zero, mulPow_const_one]
    have hdconv1 : PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (convTerm 1 v)) =
        (3 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
          zeroOrderMulCont
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ 1))
            (PeriodicSobolev.continuous_evalLift _ _)
            (PeriodicSobolev.periodic_evalLift _ _) vxxx := by
      rw [hconv1, map_add, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hQ_deriv, map_smul]
      have hterm2 : PeriodicSobolev.derivL 0 (PeriodicSobolev.mul (by omega : 1 ≤ 1) u₁ vxx) =
          PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
            zeroOrderMulCont
              (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
                (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ 1))
              (PeriodicSobolev.continuous_evalLift _ _)
              (PeriodicSobolev.periodic_evalLift _ _) vxxx := by
        rw [show PeriodicSobolev.mul (by omega : 1 ≤ 1) u₁ vxx =
              PeriodicSobolev.mul (by omega : 1 ≤ 1)
                (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂) vxx from by
              rw [show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
                PeriodicSobolev.toLower_toLower _ _ v],
          derivL_mul_eq_zeroOrderMulCont u₂ vxx,
          zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 1)
            (PeriodicSobolev.derivL 1 u₂) vxx,
          PeriodicSobolev.toLower_refl, PeriodicSobolev.toLower_refl,
          show PeriodicSobolev.derivL 1 u₂ = vx₁ from
            (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
          ← hquad1]
        congr 1
        refine zeroOrderMulCont_congr _ _ _ _ (fun x ↦ ?_) vxxx
        rw [PeriodicSobolev.evalLift_mulPow, pow_one]
      rw [hterm2, hquad1]
      calc (2 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
              (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) +
            (PeriodicSobolev.toLower (by omega : 0 ≤ 1)
                (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) +
              zeroOrderMulCont _ _ _ vxxx)
          = (2 + 1 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
              (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) +
            zeroOrderMulCont _ _ _ vxxx := by rw [add_smul, one_smul]; abel
        _ = (3 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1)
              (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vxx) +
            zeroOrderMulCont _ _ _ vxxx := by norm_num
    have hden1 : PeriodicSobolev.derivL 0 (sobolevNonlocalDensity b c 1 u₂) =
        (3 * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v) := by
      rw [sobolevNonlocalDensity, map_add, map_smul, map_smul,
        show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
          PeriodicSobolev.toLower_toLower _ _ v,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
        hmul1, ← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hQ_deriv, map_smul, hquad1,
        hden2, smul_smul, smul_smul, div_mul_cancel₀ _ hp1_nz]
      simp only [Nat.cast_one, mul_one]
      rw [show (3 * c - b) / 2 * 2 = 3 * c - b by ring]
    have hrem1 : sobolevNonlocalRem b c 1 u₂ = 0 := by simp [sobolevNonlocalRem]
    rw [hdconv1, smul_sub, smul_add, smul_smul, hdisp_eq, hden1, hrem1, map_zero, add_zero]
    have hcoef_add : -(3 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
        (3 * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) =
        (-b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) := by
      rw [← add_smul]; congr 1; ring
    rw [show c * 3 = 3 * c by ring, add_smul]
    calc c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v) -
          ((3 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) + dispTerm c 1 v) +
          ((3 * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
            b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v))
        = (b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v) +
            c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v)) +
          (-(3 * c) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) +
            (3 * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v)) -
          dispTerm c 1 v := by rw [neg_smul]; abel
      _ = b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v) +
            c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm 1 v) -
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm 1 v) - dispTerm c 1 v := by
        rw [hcoef_add, neg_smul]; abel
  · set p := k + 2
    let C₁ : PeriodicSobolev 1 1 2 := PeriodicSobolev.mul (by omega : 1 ≤ 2)
      (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ (k + 1))
      (PeriodicSobolev.mul (by omega : 1 ≤ 2) vx vx)
    let R : PeriodicSobolev 1 1 1 := PeriodicSobolev.mul (by omega : 1 ≤ 1)
      (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ k)
      (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁))
    have hC₁_lower : PeriodicSobolev.toLower (by omega : 1 ≤ 2) C₁ =
        PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mulPow (by omega : 1 ≤ 1) u₁ (k + 1))
          (PeriodicSobolev.mul (by omega : 1 ≤ 1) vx₁ vx₁) := by
      dsimp only [C₁]
      rw [← PeriodicSobolev.mul_toLower, ← PeriodicSobolev.mul_toLower, hpow_succ_lower]
    have hC₁_deriv : PeriodicSobolev.derivL 1 C₁ =
        ((k + 1 : ℕ) : ℝ) • R + (2 : ℝ) • quadTerm p v := by
      dsimp only [C₁]
      rw [PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1),
        PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ k, PeriodicSobolev.smul_mul,
        PeriodicSobolev.mul_assoc, hQ_deriv, PeriodicSobolev.mul_smul, hpow_succ_lower (k + 1),
        show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
          PeriodicSobolev.toLower_toLower _ _ v,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm]
      congr 2
      · rw [← PeriodicSobolev.mul_toLower]
      · rw [quadTerm_def]
        dsimp only [p]
        rw [show (k + 2) - 1 = k + 1 by omega, ← PeriodicSobolev.mul_assoc]
    have hdC₁ : PeriodicSobolev.derivL 0 (PeriodicSobolev.toLower (by omega : 1 ≤ 2) C₁) =
        ((k + 1 : ℕ) : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
          (2 : ℝ) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) := by
      rw [← PeriodicSobolev.toLower_derivL (by omega : 0 ≤ 1), hC₁_deriv, map_add, map_smul,
        map_smul]
    have hconv_deriv : PeriodicSobolev.derivL 1 (convTerm p v) =
        ((p : ℕ) : ℝ) • PeriodicSobolev.toLower (by omega : 1 ≤ 2) C₁ +
          PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.toLower (by omega : 1 ≤ 2)
              (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ p))
            vxx := by
      rw [convTerm_def]
      dsimp only [p]
      rw [PeriodicSobolev.derivL_mul (by omega : 1 ≤ 1),
        PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ (k + 1), PeriodicSobolev.smul_mul,
        show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
          PeriodicSobolev.toLower_toLower _ _ v,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
        PeriodicSobolev.mul_assoc, hC₁_lower]
    have hdconv : PeriodicSobolev.derivL 0 (PeriodicSobolev.derivL 1 (convTerm p v)) =
        (((p : ℝ) * ((k + 1 : ℕ) : ℝ)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
          ((3 * (p : ℝ)) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v))) +
          zeroOrderMulCont
            (PeriodicSobolev.evalLift (by omega : 1 ≤ 2)
              (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ p))
            (PeriodicSobolev.continuous_evalLift _ _)
            (PeriodicSobolev.periodic_evalLift _ _) vxxx := by
      rw [hconv_deriv, map_add, map_smul, hdC₁,
        derivL_mul_eq_zeroOrderMulCont (PeriodicSobolev.mulPow (by omega : 1 ≤ 2) u₂ p) vxx,
        zeroOrderMulCont_evalLift_toLower (by omega : 1 ≤ 1) (by omega : 1 ≤ 1) _ vxx,
        PeriodicSobolev.toLower_refl, PeriodicSobolev.toLower_refl,
        PeriodicSobolev.derivL_mulPow (by omega : 1 ≤ 1) u₂ (k + 1),
        PeriodicSobolev.smul_mul, map_smul]
      have hquad_p : PeriodicSobolev.mul (by omega : 1 ≤ 1)
          (PeriodicSobolev.mul (by omega : 1 ≤ 1)
            (PeriodicSobolev.mulPow (by omega : 1 ≤ 1)
              (PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂) (k + 1))
            (PeriodicSobolev.derivL 1 u₂)) vxx = quadTerm p v := by
        rw [quadTerm_def]
        dsimp only [p]
        rw [show (k + 2) - 1 = k + 1 by omega,
          show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
            PeriodicSobolev.toLower_toLower _ _ v,
          show PeriodicSobolev.derivL 1 u₂ = vx₁ from
            (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm]
      rw [hquad_p, smul_add, smul_smul, smul_smul, ← add_assoc]
      congr 1
      rw [add_assoc, ← add_smul]
      congr 1
      dsimp only [p]; push_cast; ring
    have hden_p : PeriodicSobolev.derivL 0 (sobolevNonlocalDensity b c p u₂) =
        (((3 * (p : ℝ) * c - b) / 2) * ((k + 1 : ℕ) : ℝ)) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
          (3 * (p : ℝ) * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) +
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) := by
      rw [sobolevNonlocalDensity, map_add, map_smul, map_smul,
        show PeriodicSobolev.toLower (by omega : 1 ≤ 2) u₂ = u₁ from
          PeriodicSobolev.toLower_toLower _ _ v,
        show PeriodicSobolev.derivL 1 u₂ = vx₁ from
          (PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v).symm,
        show p - 1 = k + 1 by omega, ← hC₁_lower, hdC₁, hden2, smul_add, smul_smul, smul_smul,
        smul_smul, div_mul_cancel₀ _ hp1_nz,
        show ((3 * (p : ℝ) * c - b) / 2) * 2 = 3 * (p : ℝ) * c - b by ring]
    have hrem_p : sobolevNonlocalRem b c p u₂ =
        (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) • R := by
      rw [sobolevNonlocalRem]
      have hnot : ¬ p ≤ 1 := by omega
      simp only [hnot, ↓reduceIte]
      dsimp only [R, u₁, vx₁, p]
      rw [show (k + 2) - 2 = k by omega]
      congr 2
      · rw [PeriodicSobolev.toLower_toLower]
      · rw [← PeriodicSobolev.toLower_derivL (by omega : 1 ≤ 2) v]
    rw [hdconv, smul_sub, smul_add, smul_add, smul_smul, smul_smul, hdisp_eq, hden_p, hrem_p,
      map_smul, add_smul]
    have hcR : -(c * ((p : ℝ) * ((k + 1 : ℕ) : ℝ))) +
        ((3 * (p : ℝ) * c - b) / 2) * ((k + 1 : ℕ) : ℝ) +
        ((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2 = 0 := by
      dsimp only [p]; push_cast; ring
    have hcQ : -(c * (3 * (p : ℝ))) + (3 * (p : ℝ) * c - b) = -b := by ring
    have hR_sum :
        -(c * ((p : ℝ) * ((k + 1 : ℕ) : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
          (((3 * (p : ℝ) * c - b) / 2) * ((k + 1 : ℕ) : ℝ)) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
          (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) R = 0 := by
      rw [← add_smul, ← add_smul, hcR, zero_smul]
    have hQ_sum :
        -(c * (3 * (p : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) +
          (3 * (p : ℝ) * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) =
          -b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) := by
      rw [← add_smul, hcQ, neg_smul]
    calc c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) -
          ((c * ((p : ℝ) * ((k + 1 : ℕ) : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
            (c * (3 * (p : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) +
            dispTerm c p v) +
          ((((3 * (p : ℝ) * c - b) / 2) * ((k + 1 : ℕ) : ℝ)) •
              PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
            (3 * (p : ℝ) * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) +
            b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v)) +
          (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
            PeriodicSobolev.toLower (by omega : 0 ≤ 1) R
        = (b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) +
            c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v)) +
          (-(c * ((p : ℝ) * ((k + 1 : ℕ) : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
            (((3 * (p : ℝ) * c - b) / 2) * ((k + 1 : ℕ) : ℝ)) •
              PeriodicSobolev.toLower (by omega : 0 ≤ 1) R +
            (((p : ℝ) - 1) * (b - (p : ℝ) * c) / 2) •
              PeriodicSobolev.toLower (by omega : 0 ≤ 1) R) +
          (-(c * (3 * (p : ℝ))) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) +
            (3 * (p : ℝ) * c - b) • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v)) -
          dispTerm c p v := by rw [neg_smul, neg_smul]; abel
      _ = b • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) +
            c • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p v) -
          b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p v) -
          dispTerm c p v := by rw [hR_sum, hQ_sum, add_zero, neg_smul]; abel

private noncomputable def sobolevTwoToFracPred :
    PeriodicSobolev 1 1 2 →L[ℝ] RealFracSobolev (Fin 1) (((3 : ℕ) : ℝ) - 1) :=
  (RealFracSobolev.toLower (by norm_num : (((3 : ℕ) : ℝ) - 1) ≤ (2 : ℕ))).comp
    PeriodicSobolev.toRealFracSobolev

private noncomputable def fracPredToSobolevTwo :
    RealFracSobolev (Fin 1) (((3 : ℕ) : ℝ) - 1) →L[ℝ] PeriodicSobolev 1 1 2 :=
  RealFracSobolev.toPeriodicSobolev.comp
    (RealFracSobolev.toLower (by norm_num : ((2 : ℕ) : ℝ) ≤ ((3 : ℕ) : ℝ) - 1))

private lemma fracPredToSobolevTwo_sobolevTwoToFracPred (v : PeriodicSobolev 1 1 2) :
    fracPredToSobolevTwo (sobolevTwoToFracPred v) = v := by
  simp only [fracPredToSobolevTwo, sobolevTwoToFracPred, ContinuousLinearMap.comp_apply,
    RealFracSobolev.toLower_toLower, RealFracSobolev.toLower_refl,
    RealFracSobolev.toPeriodicSobolev_toRealFracSobolev]

private lemma sobolevTwoToFracPred_fracPredToSobolevTwo
    (w : RealFracSobolev (Fin 1) (((3 : ℕ) : ℝ) - 1)) :
    sobolevTwoToFracPred (fracPredToSobolevTwo w) = w := by
  simp only [fracPredToSobolevTwo, sobolevTwoToFracPred, ContinuousLinearMap.comp_apply,
    RealFracSobolev.toLower_toLower, RealFracSobolev.toLower_refl,
    PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev]

private lemma sobolevTwoToFracPred_toLower (u : PeriodicSobolev 1 1 3) :
    sobolevTwoToFracPred (PeriodicSobolev.toLower (by omega : 2 ≤ 3) u) =
      RealFracSobolev.toLower (by norm_num : (((3 : ℕ) : ℝ) - 1) ≤ (3 : ℕ))
        u.toRealFracSobolev := by
  apply RealFracSobolev.ext
  rw [sobolevTwoToFracPred, ContinuousLinearMap.comp_apply, RealFracSobolev.val_toLower,
    PeriodicSobolev.val_toRealFracSobolev, PeriodicSobolev.val_toLower,
    RealFracSobolev.val_toLower, PeriodicSobolev.val_toRealFracSobolev]

private lemma fracEval_sobolevTwoToFracPred (v : PeriodicSobolev 1 1 2) (x : ℝ) :
    fracEval (((3 : ℕ) : ℝ) - 1) (sobolevTwoToFracPred v) x =
      PeriodicSobolev.evalLift (by omega : 1 ≤ 2) v x := by
  rw [sobolevTwoToFracPred, ContinuousLinearMap.comp_apply, fracEval_toLower,
    fracEval_toRealFracSobolev (by omega : 1 ≤ 2)]

/-- Equivalence between strong $H^3(\mathbb{S})$ solutions of `(1.0.1)` and nonlocal `(6.0.5)`
solutions at regularity $s = 3$ (`template.tex:579`). -/
theorem isStrongSolutionOn_iff_isNonlocalSolutionOn (b c : ℝ) (p : ℕ) (J : Set ℝ)
    (u : ℝ → PeriodicSobolev 1 1 3) :
    IsStrongSolutionOn b c p J u ↔
      IsNonlocalSolutionOn b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) J
        (fun t ↦ (u t).toRealFracSobolev) := by
  have hs3 : (3 / 2 : ℝ) < ((3 : ℕ) : ℝ) := by norm_num
  rw [isStrongSolutionOn_iff, isNonlocalSolutionOn_iff]
  constructor
  · rintro ⟨hcont, ut, hut_cont, hut_deriv, hpde⟩
    refine ⟨PeriodicSobolev.toRealFracSobolev.continuous.comp_continuousOn hcont,
      fun t ↦ sobolevTwoToFracPred (ut t),
      sobolevTwoToFracPred.continuous.comp_continuousOn hut_cont,
      fun t ht ↦ ?_, fun t ht x ↦ ?_⟩
    · simpa only [Function.comp_def, sobolevTwoToFracPred_toLower] using
        sobolevTwoToFracPred.hasFDerivAt.comp_hasDerivWithinAt t (hut_deriv t ht)
    · let u₂ := PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t)
      let W : PeriodicSobolev 1 1 2 :=
        ut t + c • convTerm p (u t) +
          PeriodicSobolev.derivL 2
            (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalDensity b c p u₂)) +
          PeriodicSobolev.toLower (by omega : 2 ≤ 3)
            (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalRem b c p u₂))
      have hHW : PeriodicSobolev.helmholtzL 0 W = 0 := by
        dsimp only [W]
        rw [map_add, map_add, map_add, add_assoc (PeriodicSobolev.helmholtzL 0 (ut t)),
          add_assoc (PeriodicSobolev.helmholtzL 0 (ut t)), ← map_add, ← map_add,
          nonlocal_spatial_helmholtz_eq]
        exact calc PeriodicSobolev.helmholtzL 0 (ut t) +
              ((b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) -
                b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) -
                dispTerm c p (u t))
            = (PeriodicSobolev.helmholtzL 0 (ut t) +
                (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t))) -
              (b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
                dispTerm c p (u t)) := by abel
          _ = 0 := sub_eq_zero.mpr (hpde t ht)
      have hW : W = 0 := by
        rw [← PeriodicSobolev.helmholtzInvL_helmholtzL 0 W, hHW, map_zero]
      have hev : PeriodicSobolev.evalLift (by omega : 1 ≤ 2) W x = 0 := by
        rw [hW, PeriodicSobolev.evalLift_zero]
      dsimp only [W] at hev
      rw [PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_add,
        PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_smul,
        PeriodicSobolev.evalLift_toLower, evalLift_helmholtzInvL_sobolevNonlocalRem,
        PeriodicSobolev.evalLift_derivL_helmholtzInvL (by omega : 1 ≤ 1)] at hev
      have hconv_eval :
          PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm p (u t)) x =
            (fracEval ((3 : ℕ) : ℝ) (u t).toRealFracSobolev x) ^ p *
              fracEval (((3 : ℕ) : ℝ) - 1)
                (fracDeriv hs3 (u t).toRealFracSobolev) x := by
        rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
          PeriodicSobolev.evalLift_toLower, fracEval_toRealFracSobolev (by omega : 1 ≤ 3) (u t) x,
          fracDeriv_toRealFracSobolev (by omega : 1 ≤ 2) (u t), fracEval_toLower,
          fracEval_toRealFracSobolev (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x]
      have hflux_eval :
          Fourier.unitHelmholtzDerivConv
              (PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
                (sobolevNonlocalDensity b c p u₂)) x =
            nonlocalFlux b c p hs3 (u t).toRealFracSobolev x := by
        rw [nonlocalFlux_apply, Fourier.unitHelmholtzDerivConv_apply,
          Fourier.unitHelmholtzDerivConv_apply]
        refine intervalIntegral.integral_congr fun y _ ↦ ?_
        rw [evalLift_sobolevNonlocalDensity]
      rw [hconv_eval, hflux_eval, ← fracEval_sobolevTwoToFracPred (ut t) x] at hev
      linarith
  · rintro ⟨hcont, vt, hvt_cont, hvt_deriv, hpde⟩
    refine ⟨?_, fun t ↦ fracPredToSobolevTwo (vt t),
      fracPredToSobolevTwo.continuous.comp_continuousOn hvt_cont,
      fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simpa only [Function.comp_def, RealFracSobolev.toPeriodicSobolev_toRealFracSobolev] using
        RealFracSobolev.toPeriodicSobolev.continuous.comp_continuousOn hcont
    · have hder := fracPredToSobolevTwo.hasFDerivAt.comp_hasDerivWithinAt t (hvt_deriv t ht)
      simpa only [Function.comp_def, ← sobolevTwoToFracPred_toLower,
        fracPredToSobolevTwo_sobolevTwoToFracPred] using hder
    · let u₂ := PeriodicSobolev.toLower (by omega : 2 ≤ 3) (u t)
      let W : PeriodicSobolev 1 1 2 :=
        fracPredToSobolevTwo (vt t) + c • convTerm p (u t) +
          PeriodicSobolev.derivL 2
            (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalDensity b c p u₂)) +
          PeriodicSobolev.toLower (by omega : 2 ≤ 3)
            (PeriodicSobolev.helmholtzInvL 1 (sobolevNonlocalRem b c p u₂))
      have hW_zero : W = 0 := by
        apply PeriodicSobolev.evalLift_injective (by omega : 1 ≤ 2)
        ext x
        rw [PeriodicSobolev.evalLift_zero]
        dsimp only [W]
        rw [PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_add,
          PeriodicSobolev.evalLift_add, PeriodicSobolev.evalLift_smul,
          PeriodicSobolev.evalLift_toLower, evalLift_helmholtzInvL_sobolevNonlocalRem,
          PeriodicSobolev.evalLift_derivL_helmholtzInvL (by omega : 1 ≤ 1)]
        have hvt_eval :
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (fracPredToSobolevTwo (vt t)) x =
              fracEval (((3 : ℕ) : ℝ) - 1) (vt t) x := by
          rw [← fracEval_sobolevTwoToFracPred (fracPredToSobolevTwo (vt t)) x,
            sobolevTwoToFracPred_fracPredToSobolevTwo]
        have hconv_eval :
            PeriodicSobolev.evalLift (by omega : 1 ≤ 2) (convTerm p (u t)) x =
              (fracEval ((3 : ℕ) : ℝ) (u t).toRealFracSobolev x) ^ p *
                fracEval (((3 : ℕ) : ℝ) - 1)
                  (fracDeriv hs3 (u t).toRealFracSobolev) x := by
          rw [convTerm_def, PeriodicSobolev.evalLift_mul, PeriodicSobolev.evalLift_mulPow,
            PeriodicSobolev.evalLift_toLower,
            fracEval_toRealFracSobolev (by omega : 1 ≤ 3) (u t) x,
            fracDeriv_toRealFracSobolev (by omega : 1 ≤ 2) (u t), fracEval_toLower,
            fracEval_toRealFracSobolev (by omega : 1 ≤ 2) (PeriodicSobolev.derivL 2 (u t)) x]
        have hflux_eval :
            Fourier.unitHelmholtzDerivConv
                (PeriodicSobolev.evalLift (by omega : 1 ≤ 1)
                  (sobolevNonlocalDensity b c p u₂)) x =
              nonlocalFlux b c p hs3 (u t).toRealFracSobolev x := by
          rw [nonlocalFlux_apply, Fourier.unitHelmholtzDerivConv_apply,
            Fourier.unitHelmholtzDerivConv_apply]
          refine intervalIntegral.integral_congr fun y _ ↦ ?_
          rw [evalLift_sobolevNonlocalDensity]
        rw [hvt_eval, hconv_eval, hflux_eval]
        linarith [hpde t ht x]
      have hHW : PeriodicSobolev.helmholtzL 0 W = 0 := by rw [hW_zero, map_zero]
      dsimp only [W] at hHW
      rw [map_add, map_add, map_add,
        add_assoc (PeriodicSobolev.helmholtzL 0 (fracPredToSobolevTwo (vt t))),
        add_assoc (PeriodicSobolev.helmholtzL 0 (fracPredToSobolevTwo (vt t))),
        ← map_add, ← map_add, nonlocal_spatial_helmholtz_eq] at hHW
      have hsub := sub_eq_zero.mp (by
        calc (PeriodicSobolev.helmholtzL 0 (fracPredToSobolevTwo (vt t)) +
                (b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t))) -
              (b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) +
                dispTerm c p (u t))
            = PeriodicSobolev.helmholtzL 0 (fracPredToSobolevTwo (vt t)) +
                ((b + c) • PeriodicSobolev.toLower (by omega : 0 ≤ 2) (convTerm p (u t)) -
                  b • PeriodicSobolev.toLower (by omega : 0 ≤ 1) (quadTerm p (u t)) -
                  dispTerm c p (u t)) := by abel
          _ = 0 := hHW)
      exact hsub

/-- Nonlocal solution equivalence formulated on `u : ℝ → RealFracSobolev (Fin 1) (3 : ℕ)`. -/
theorem isNonlocalSolutionOn_iff_isStrongSolutionOn (b c : ℝ) (p : ℕ) (J : Set ℝ)
    (u : ℝ → RealFracSobolev (Fin 1) (3 : ℕ)) :
    IsNonlocalSolutionOn b c p (by norm_num : (3 / 2 : ℝ) < (3 : ℕ)) J u ↔
      IsStrongSolutionOn b c p J (fun t ↦ (u t).toPeriodicSobolev) := by
  have h := isStrongSolutionOn_iff_isNonlocalSolutionOn b c p J
    (fun t ↦ (u t).toPeriodicSobolev)
  simpa only [PeriodicSobolev.toRealFracSobolev_toPeriodicSobolev] using h.symm

/-- Time-translation invariance of `IsNonlocalSolutionOn` (`template.tex:593`). -/
theorem IsNonlocalSolutionOn.shift {b c : ℝ} {p : ℕ} {s : ℝ} {hs : 3 / 2 < s}
    {J J' : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    (hu : IsNonlocalSolutionOn b c p hs J u) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun t ↦ t + t₀) J' J) :
    IsNonlocalSolutionOn b c p hs J' (fun t ↦ u (t + t₀)) := by
  rw [isNonlocalSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hcont, ut, hut_cont, hut_deriv, hpde⟩
  refine ⟨hcont.comp (continuous_id.add continuous_const).continuousOn hmap,
    fun t ↦ ut (t + t₀),
    hut_cont.comp (continuous_id.add continuous_const).continuousOn hmap,
    fun t ht ↦ ?_, fun t ht x ↦ hpde (t + t₀) (hmap ht) x⟩
  simpa only [Function.comp_def, one_smul] using
    (hut_deriv (t + t₀) (hmap ht)).scomp t
      (show HasDerivWithinAt (fun τ ↦ τ + t₀) 1 J' t from (hasDerivWithinAt_id t J').add_const t₀)
      hmap

/-- Time-translation invariance of `IsStrongSolutionOn`. -/
theorem IsStrongSolutionOn.shift {b c : ℝ} {p : ℕ} {J J' : Set ℝ}
    {u : ℝ → PeriodicSobolev 1 1 3} (hu : IsStrongSolutionOn b c p J u) (t₀ : ℝ)
    (hmap : Set.MapsTo (fun t ↦ t + t₀) J' J) :
    IsStrongSolutionOn b c p J' (fun t ↦ u (t + t₀)) := by
  rw [isStrongSolutionOn_iff] at hu ⊢
  rcases hu with ⟨hcont, ut, hut_cont, hut_deriv, hpde⟩
  refine ⟨hcont.comp (continuous_id.add continuous_const).continuousOn hmap,
    fun t ↦ ut (t + t₀),
    hut_cont.comp (continuous_id.add continuous_const).continuousOn hmap,
    fun t ht ↦ ?_, fun t ht ↦ hpde (t + t₀) (hmap ht)⟩
  simpa only [Function.comp_def, one_smul] using
    (hut_deriv (t + t₀) (hmap ht)).scomp t
      (show HasDerivWithinAt (fun τ ↦ τ + t₀) 1 J' t from (hasDerivWithinAt_id t J').add_const t₀)
      hmap

/-- Pointwise temporal `HasDerivWithinAt` for `fracEval s (u ·) x` of a nonlocal solution. -/
theorem hasDerivWithinAt_fracEval_of_hasDerivWithinAt_toLower {s : ℝ} (hs : 3 / 2 < s)
    {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    {ut : RealFracSobolev (Fin 1) (s - 1)} {t : ℝ}
    (hder : HasDerivWithinAt
      (fun τ ↦ RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ)) ut J t)
    (x : ℝ) :
    HasDerivWithinAt (fun τ ↦ fracEval s (u τ) x) (fracEval (s - 1) ut x) J t := by
  have hs1 : (Fintype.card (Fin 1) : ℝ) / 2 < s - 1 := by
    simp only [Fintype.card_fin]; linarith
  have hcomp :=
    (RealFracSobolev.evalCLM hs1
      (fun _ : Fin 1 ↦ (x : UnitAddCircle))).hasFDerivAt.comp_hasDerivWithinAt t hder
  simpa only [Function.comp_def, RealFracSobolev.evalCLM_apply, ← fracEval_apply,
    fracEval_toLower] using hcomp

/-- At an interior time `t ∈ interior J` of a nonlocal solution, the pointwise time derivative
`deriv (fun τ ↦ fracEval s (u τ) x) t` equals `fracEval (s - 1) (ut t) x`. -/
theorem hasDerivAt_fracEval_of_isNonlocalSolutionOn_interior {s : ℝ}
    {hs : 3 / 2 < s} {J : Set ℝ} {u : ℝ → RealFracSobolev (Fin 1) s}
    {ut : ℝ → RealFracSobolev (Fin 1) (s - 1)}
    (hder : ∀ t ∈ J, HasDerivWithinAt
      (fun τ ↦ RealFracSobolev.toLower (by linarith : s - 1 ≤ s) (u τ)) (ut t) J t)
    {t : ℝ} (ht : J ∈ 𝓝 t) (x : ℝ) :
    HasDerivAt (fun τ ↦ fracEval s (u τ) x) (fracEval (s - 1) (ut t) x) t :=
  (hasDerivWithinAt_fracEval_of_hasDerivWithinAt_toLower hs
    (hder t (mem_of_mem_nhds ht)) x).hasDerivAt ht

end NonlocalEquivalence

end Papers.arxiv_2202_07110

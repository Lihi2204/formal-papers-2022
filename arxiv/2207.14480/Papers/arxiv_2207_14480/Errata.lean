/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Obmann, Markus Haltmeier,
   "Convergence analysis of critical point regularization with non-convex regularizers",
   arXiv:2207.14480 (v2), https://arxiv.org/abs/2207.14480, DOI:
   https://doi.org/10.1088/1361-6420/acdd8d. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2207_14480.RelativeSubdiff

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Mathematical Errata Disproofs for Critical Point Regularization (`arxiv-2207.14480`)

Formal standard-Lean-axioms disproofs of the finite-dimensional, descent, and Section 4.2
mathematical errata in `main.tex`, faithfully matching the
unrepaired source hypotheses and exhibiting explicit counterexamples. Infinite-dimensional `ℓ²`
errata disproofs live in `Papers.arxiv_2207_14480.ErrataL2`.

## Main declarations

* Descent bound errata: `Papers.arxiv_2207_14480.descent_oneBased_false`,
  `Papers.arxiv_2207_14480.descent_missing_lam_false`.
* Differentiable convergence without relative subgradient selection:
  `Papers.arxiv_2207_14480.propConvergence_missing_relSubdiff_counterexample`.
* Section 4.2 double-well and convex-envelope errata:
  `Papers.arxiv_2207_14480.not_exists_bound_doubleWellGrad_const_one`,
  `Papers.arxiv_2207_14480.exists_doubleWell_critPoint_missed_by_source_branch`,
  `Papers.arxiv_2207_14480.not_convexOn_doubleWellConvexEnvelopeSource`,
  `Papers.arxiv_2207_14480.not_continuous_doubleWellConvexEnvelopeSource`.

## Source correspondence

* Theorem 2.7 (`main.tex:464-470`): `descent_oneBased_false`, `descent_missing_lam_false`.
* Proposition 3.8 (`main.tex:662-674`): `propConvergence_missing_relSubdiff_counterexample`.
* Section 4.2 (`main.tex:735-795`): `not_exists_bound_doubleWellGrad_const_one`,
  `exists_doubleWell_critPoint_missed_by_source_branch`,
  `not_convexOn_doubleWellConvexEnvelopeSource`, `not_continuous_doubleWellConvexEnvelopeSource`.

## Formalization Notes

All source discrepancies in this module are documented and disproved under standard Lean axioms
without repairs.
-/

public section

namespace Papers.arxiv_2207_14480

open Filter Set VariationalAnalysis
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Descent bound discrepancies (Theorem 2.7) -/

section DescentErrata

private lemma half_sq_mem_relSubdiff (t : ℝ) :
    InnerProductSpace.toDual ℝ ℝ t ∈ relSubdiff (fun s : ℝ ↦ s ^ 2 / 2) (fun _ ↦ 0) t := by
  rw [mem_relSubdiff_iff]; intro u
  simp only [InnerProductSpace.toDual_apply_apply, RCLike.inner_apply, conj_trivial, add_zero]
  nlinarith [sq_nonneg (u - t)]

private noncomputable def errDescentX : ℕ → ℝ
  | 0 => 1
  | n + 1 =>
    errDescentX n - 10 * (if n = 0 then 1 else errDescentX n / (20 * (|errDescentX n| + 1)))

private lemma errDescentX_ne_zero : ∀ n : ℕ, errDescentX n ≠ 0
  | 0 => by simp [errDescentX]
  | n + 1 => by
    by_cases hn : n = 0
    · subst hn; simp only [errDescentX, ↓reduceIte]; norm_num
    · have hle : (1 : ℝ) / (2 * (|errDescentX n| + 1)) ≤ 1 / 2 :=
        one_div_le_one_div_of_le two_pos (by linarith [abs_nonneg (errDescentX n)])
      have hpos : 0 < 1 - 10 / (20 * (|errDescentX n| + 1)) := by
        have : 10 / (20 * (|errDescentX n| + 1)) = 1 / (2 * (|errDescentX n| + 1)) := by
          field_simp; ring
        linarith
      have hmul : errDescentX (n + 1) =
          errDescentX n * (1 - 10 / (20 * (|errDescentX n| + 1))) := by
        simp only [errDescentX, hn, ↓reduceIte]; ring
      exact hmul ▸ mul_ne_zero (errDescentX_ne_zero n) hpos.ne'

/-- Disproof of the literal 1-based indexing bound for relative subgradient descent: over `X = ℝ`
with `F t = t ^ 2 / 2`, `φ = 0`, `x 0 = 1`, `g 0 = 1`, `η ≡ 10`, `C = 1`, and `u = 1`, at `N = 1`
the 1-based minimum `F (x 1) = 81 / 2` exceeds `F 1 + 0 + (0 + 1 ^ 2 * 10 ^ 2) / (2 * 10) = 11 / 2`.
-/
theorem descent_oneBased_false :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (F φ : X → ℝ) (x g : ℕ → X) (gStar : ℕ → StrongDual ℝ X) (η lam : ℕ → ℝ) (C : ℝ) (N : ℕ),
      IsRelSubdiff F φ → (∀ v : X, 0 ≤ φ v) → IsRelSubgradientDescent x g η →
      (∀ n : ℕ, gStar n ∈ relSubdiff F φ (x n)) →
      (∀ n : ℕ, InnerProductSpace.toDual ℝ X (g n) = lam n • gStar n) →
      (∀ n : ℕ, 0 < η n) → (∀ n : ℕ, 0 < lam n) →
      (∀ n : ℕ, 0 < ⟪g n, (InnerProductSpace.toDual ℝ X).symm (gStar n)⟫_ℝ) →
      (∀ n : ℕ, ‖g n‖ ≤ C) → (hN : 0 < N) → ∀ u : X,
        ((Finset.Icc 1 N).image (fun i ↦ F (x i))).min'
            (Finset.image_nonempty.mpr ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hN⟩⟩) ≤
          F u + φ u + (‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.Icc 1 N, η j ^ 2) /
            (2 * ∑ j ∈ Finset.Icc 1 N, η j) := by
  intro hall
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else errDescentX n / (20 * (|errDescentX n| + 1))
  let lam : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 1 / (20 * (|errDescentX n| + 1))
  let gStar : ℕ → StrongDual ℝ ℝ := fun n ↦ InnerProductSpace.toDual ℝ ℝ (errDescentX n)
  have hlam (n : ℕ) : 0 < lam n := by
    by_cases hn : n = 0 <;> simp only [lam, hn, ↓reduceIte] <;> positivity
  have hbound := hall ℝ (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0) errDescentX g gStar (fun _ ↦ 10) lam 1 1
    (isRelSubdiff_iff.mpr fun t ↦ ⟨_, half_sq_mem_relSubdiff t⟩) (fun _ ↦ le_rfl)
    (isRelSubgradientDescent_iff.mpr fun n ↦ by simp [errDescentX, g])
    (fun n ↦ half_sq_mem_relSubdiff (errDescentX n))
    (fun n ↦ ContinuousLinearMap.ext fun v ↦ by
      by_cases hn : n = 0
      · subst hn; simp [g, lam, gStar, errDescentX]
      · simp only [g, lam, gStar, hn, ↓reduceIte, InnerProductSpace.toDual_apply_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring)
    (fun _ ↦ by norm_num) hlam
    (fun n ↦ by
      have hgn : g n = lam n * errDescentX n := by
        by_cases hn : n = 0; · simp [g, lam, hn, errDescentX]
        · simp only [g, lam, hn, ↓reduceIte]; field_simp
      simp only [gStar, LinearIsometryEquiv.symm_apply_apply, hgn, RCLike.inner_apply, conj_trivial]
      nlinarith [mul_self_pos.mpr (errDescentX_ne_zero n), hlam n])
    (fun n ↦ by
      by_cases hn : n = 0; · simp [g, hn]
      · simp only [g, hn, ↓reduceIte, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : 0 < 20 * (|errDescentX n| + 1))]
        rw [div_le_one (by positivity)]; linarith [abs_nonneg (errDescentX n)]) one_pos 1
  simp only [Finset.Icc_self, Finset.image_singleton, Finset.min'_singleton, Finset.sum_singleton,
    errDescentX, ↓reduceIte, sub_self, norm_zero, one_pow] at hbound; norm_num at hbound

/-- Disproof of the scaled descent bound with missing `lam j` in the denominator
`2 * ∑ j ∈ Finset.range N, η j`: over `X = ℝ` with `F t = t ^ 2 / 2`, `φ = 0`, `x 0 = 1`,
`gStar n = toDual ℝ ℝ (x n)`, `lam ≡ 1 / 1000`, `g n = (1 / 1000) * x n`, `η ≡ 10`,
`C = 1 / 1000`, and `u = 0`, at `N = 1` the minimum `F (x 0) = 1 / 2` exceeds
`(1 + (1 / 1000) ^ 2 * 10 ^ 2) / 20 = 10001 / 200000`. -/
theorem descent_missing_lam_false :
    ¬ ∀ (X : Type) [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
      (F φ : X → ℝ) (x g : ℕ → X) (gStar : ℕ → StrongDual ℝ X) (η lam : ℕ → ℝ) (C : ℝ) (N : ℕ),
      IsRelSubdiff F φ → (∀ v : X, 0 ≤ φ v) → IsRelSubgradientDescent x g η →
      (∀ n : ℕ, gStar n ∈ relSubdiff F φ (x n)) →
      (∀ n : ℕ, InnerProductSpace.toDual ℝ X (g n) = lam n • gStar n) →
      (∀ n : ℕ, 0 < η n) → (∀ n : ℕ, 0 < lam n) →
      (∀ n : ℕ, 0 < ⟪g n, (InnerProductSpace.toDual ℝ X).symm (gStar n)⟫_ℝ) →
      (∀ n : ℕ, ‖g n‖ ≤ C) → (hN : 0 < N) → ∀ u : X,
        ((Finset.range N).image (fun i ↦ F (x i))).min'
            (Finset.image_nonempty.mpr ⟨0, Finset.mem_range.mpr hN⟩) ≤
          F u + φ u + (‖x 0 - u‖ ^ 2 + C ^ 2 * ∑ j ∈ Finset.range N, η j ^ 2) /
            (2 * ∑ j ∈ Finset.range N, η j) := by
  intro hall; let x : ℕ → ℝ := fun n ↦ (99 / 100 : ℝ) ^ n
  let g : ℕ → ℝ := fun n ↦ (1 / 1000 : ℝ) * x n
  let gStar : ℕ → StrongDual ℝ ℝ := fun n ↦ InnerProductSpace.toDual ℝ ℝ (x n)
  have hbound := hall ℝ (fun t ↦ t ^ 2 / 2) (fun _ ↦ 0) x g gStar (fun _ ↦ 10)
    (fun _ ↦ 1 / 1000) (1 / 1000) 1 (isRelSubdiff_iff.mpr fun t ↦ ⟨_, half_sq_mem_relSubdiff t⟩)
    (fun _ ↦ le_rfl)
    (isRelSubgradientDescent_iff.mpr fun n ↦ by simp only [x, g, smul_eq_mul, pow_succ]; ring)
    (fun n ↦ half_sq_mem_relSubdiff (x n))
    (fun n ↦ ContinuousLinearMap.ext fun v ↦ by
      simp only [g, gStar, InnerProductSpace.toDual_apply_apply, FunLike.coe_smul,
        Pi.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]; ring)
    (fun _ ↦ by norm_num) (fun _ ↦ by norm_num)
    (fun n ↦ by
      simp only [g, gStar, LinearIsometryEquiv.symm_apply_apply, RCLike.inner_apply, conj_trivial]
      positivity)
    (fun n ↦ by
      have hx_le : x n ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      simp only [g, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 1000),
        abs_of_nonneg (by positivity : 0 ≤ x n)]; nlinarith) one_pos 0
  simp only [x, Finset.range_one, Finset.image_singleton, Finset.min'_singleton,
    Finset.sum_singleton, pow_zero, sub_zero, norm_one, one_pow, add_zero] at hbound
  norm_num at hbound

end DescentErrata

/-! ### 2. Differentiable convergence without `R' x ∈ relSubdiff R φ x` (Proposition 3.8) -/

section PropConvergenceMissingRelSubdiff

private lemma tendsto_of_tendsto_toWeakSpace_fin2
    {x₀ : EuclideanSpace ℝ (Fin 2)} {xSeq : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hx : Tendsto (fun n ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) (xSeq n)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin 2)) x₀))) : Tendsto xSeq atTop (𝓝 x₀) := by
  have hc (i : Fin 2) :=
    TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx (PiLp.proj 2 _ i)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun n ↦ ‖xSeq n - x₀‖ ^ 2) atTop (𝓝 0) := by
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] using
      (((hc 0).sub_const (x₀ 0)).norm.pow 2).add (((hc 1).sub_const (x₀ 1)).norm.pow 2)
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using
    (Real.continuous_sqrt.tendsto 0).comp hsq

private lemma sqrt_sq_add_one_tangent_le (x u : ℝ) :
    Real.sqrt (x ^ 2 + 1) + (x / Real.sqrt (x ^ 2 + 1)) * (u - x) ≤ Real.sqrt (u ^ 2 + 1) := by
  have hx_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  rw [← mul_le_mul_iff_right₀ hx_pos]
  have hlhs : Real.sqrt (x ^ 2 + 1) *
      (Real.sqrt (x ^ 2 + 1) + (x / Real.sqrt (x ^ 2 + 1)) * (u - x)) = x * u + 1 := by
    have hsq := Real.mul_self_sqrt (by positivity : 0 ≤ x ^ 2 + 1)
    field_simp [hx_pos.ne']; nlinarith [hsq]
  rw [hlhs]; by_cases hxu : x * u + 1 ≤ 0
  · exact hxu.trans (mul_nonneg hx_pos.le (Real.sqrt_nonneg _))
  · push Not at hxu
    rw [← abs_of_pos hxu, ← abs_of_nonneg (mul_nonneg hx_pos.le (Real.sqrt_nonneg _)), ← sq_le_sq,
      mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (x - u)]

private lemma inv_sqrt_sq_add_one_tendsto_zero {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    Tendsto (fun k ↦ -1 + t k / Real.sqrt (t k ^ 2 + 1)) atTop (𝓝 0) := by
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht))
  filter_upwards [ht.eventually_ge_atTop 1] with k hk
  have ht_pos : 0 < t k := lt_of_lt_of_le one_pos hk
  have hs_pos : 0 < Real.sqrt (t k ^ 2 + 1) := Real.sqrt_pos.mpr (by positivity)
  have ht_le_s : t k ≤ Real.sqrt (t k ^ 2 + 1) :=
    (Real.le_sqrt (by positivity) (by positivity)).mpr (by linarith)
  have hle1 : t k / Real.sqrt (t k ^ 2 + 1) ≤ 1 := (div_le_one hs_pos).mpr ht_le_s
  rw [Real.norm_eq_abs, abs_of_nonpos (by linarith)]
  have hsq : Real.sqrt (t k ^ 2 + 1) ≤ t k + 1 / t k := by
    rw [Real.sqrt_le_left (by positivity)]
    calc t k ^ 2 + 1 ≤ t k ^ 2 + 2 + 1 / t k ^ 2 := by
          linarith [show (0 : ℝ) ≤ 1 / t k ^ 2 by positivity]
      _ = (t k + 1 / t k) ^ 2 := by field_simp [ht_pos.ne']; ring
  calc -(-1 + t k / Real.sqrt (t k ^ 2 + 1))
      = (Real.sqrt (t k ^ 2 + 1) - t k) / Real.sqrt (t k ^ 2 + 1) := by
        field_simp [hs_pos.ne']; ring
    _ ≤ (1 / t k) / t k := by gcongr; linarith
    _ ≤ 1 / t k := by
      rw [div_div, ← sq]; exact div_le_div_of_nonneg_left zero_le_one ht_pos (by nlinarith)

/-- Counterexample showing that differentiable convergence fails without requiring the derivative
selection `R' x` to lie in `relSubdiff R φ x`: on `X = EuclideanSpace ℝ (Fin 2)`, `Y = ℝ`,
`S ((x₀, x₁), y) = (x₀ - y) ^ 2 / 2`, `R (x₀, x₁) = x₀ ^ 2 + cos x₁ + sqrt (x₁ ^ 2 + 1)`, and
`φ (u₀, u₁) = |u₁| + 2` satisfy `CriticalPointRegCond X Y S R φ 2`, `S` and `R` are everywhere
Fréchet differentiable with weakly sequentially continuous derivatives, `(0, 0) ∈ solSet S 0`,
`α = 1 > 0`, `y_k = 0`, and `x_k = (0, π / 2 + 2π k)` satisfies
`z_k = S'(x_k, 0) + R'(x_k) → 0` and `z_k (x_k) ≤ 0`, yet `(x_k)` has no weakly convergent
subsequence. -/
theorem propConvergence_missing_relSubdiff_counterexample :
    let X := EuclideanSpace ℝ (Fin 2)
    let S : X → ℝ → ℝ := fun x y ↦ (x 0 - y) ^ 2 / 2
    let R : X → ℝ := fun x ↦ x 0 ^ 2 + Real.cos (x 1) + Real.sqrt (x 1 ^ 2 + 1)
    let φ : X → ℝ := fun u ↦ |u 1| + 2
    let e0 : StrongDual ℝ X := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
    let e1 : StrongDual ℝ X := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
    let S' : X → ℝ → StrongDual ℝ X := fun x y ↦ (x 0 - y) • e0
    let R' : X → StrongDual ℝ X := fun x ↦
      (2 * x 0) • e0 + (-Real.sin (x 1) + x 1 / Real.sqrt (x 1 ^ 2 + 1)) • e1
    let xSeq : ℕ → X := fun k ↦ WithLp.toLp 2 ![0, Real.pi / 2 + (k : ℝ) * (2 * Real.pi)]
    CriticalPointRegCond X ℝ S R φ 2 ∧
      (∀ x y, HasFDerivAt (fun z ↦ S z y) (S' x y) x) ∧ (∀ x, HasFDerivAt R (R' x) x) ∧
      (∀ ⦃x : X⦄ ⦃y : ℝ⦄ ⦃xs : ℕ → X⦄ ⦃ys : ℕ → ℝ⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xs n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto ys atTop (𝓝 y) → Tendsto (fun n ↦ S' (xs n) (ys n)) atTop (𝓝 (S' x y))) ∧
      (∀ ⦃x : X⦄ ⦃xs : ℕ → X⦄,
        Tendsto (fun n ↦ toWeakSpace ℝ X (xs n)) atTop (𝓝 (toWeakSpace ℝ X x)) →
        Tendsto (fun n ↦ R' (xs n)) atTop (𝓝 (R' x))) ∧
      ((0 : X) ∈ solSet S 0) ∧ (0 < (1 : ℝ)) ∧ Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0) ∧
      Tendsto (fun k ↦ S' (xSeq k) 0 + (1 : ℝ) • R' (xSeq k)) atTop (𝓝 0) ∧
      (∀ k : ℕ, (S' (xSeq k) 0 + (1 : ℝ) • R' (xSeq k)) (xSeq k) ≤ 0) ∧
      ¬ ∃ (σ : ℕ → ℕ) (xPlus : X), StrictMono σ ∧
        Tendsto (fun k ↦ toWeakSpace ℝ X (xSeq (σ k))) atTop (𝓝 (toWeakSpace ℝ X xPlus)) := by
  intro X S R φ e0 e1 S' R' xSeq
  have hS_fd (x : X) (y : ℝ) : HasFDerivAt (fun z ↦ S z y) (S' x y) x :=
    (by convert (((hasDerivAt_id' (e0 x)).sub_const y).fun_pow 2).div_const 2 using 1; ring :
      HasDerivAt (fun t : ℝ ↦ (t - y) ^ 2 / 2) (e0 x - y) (e0 x)).comp_hasFDerivAt x e0.hasFDerivAt
  have hR_fd (x : X) : HasFDerivAt R (R' x) x := by
    have h0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * e0 x) (e0 x) := by
      simpa using (hasDerivAt_id' (e0 x)).fun_pow 2
    have harg : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * e1 x) (e1 x) := by
      simpa using ((hasDerivAt_id' (e1 x)).fun_pow 2).add_const 1
    have h1 : HasDerivAt (fun t : ℝ ↦ Real.cos t + Real.sqrt (t ^ 2 + 1))
        (-Real.sin (e1 x) + e1 x / Real.sqrt (e1 x ^ 2 + 1)) (e1 x) := by
      convert (Real.hasDerivAt_cos (e1 x)).fun_add (harg.sqrt (by positivity)) using 1
      have hs_ne : Real.sqrt (e1 x ^ 2 + 1) ≠ 0 := by positivity
      field_simp [hs_ne]
    exact ((h0.comp_hasFDerivAt x e0.hasFDerivAt).fun_add
      (h1.comp_hasFDerivAt x e1.hasFDerivAt)).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        dsimp only [R, e0, e1, Function.comp_def]; rw [add_assoc]; rfl) |>.congr_fderiv
      (ContinuousLinearMap.ext fun v ↦ rfl)
  have hcond : CriticalPointRegCond X ℝ S R φ 2 :=
    CriticalPointRegCond.intro TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace
      (fun x ↦ by
        have hsqrt : 1 ≤ Real.sqrt (x 1 ^ 2 + 1) :=
          (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [sq_nonneg (x 1)])
        dsimp [R]; linarith [sq_nonneg (x 0), Real.neg_one_le_cos (x 1)])
      (fun _ ↦ by positivity) (fun _ _ ↦ by dsimp [S]; positivity)
      (TauCeti.isWeakSeqLowerSemicontinuous_iff.mpr fun x u hu ↦ by
        have hRf : Continuous R := ((e0.continuous.pow 2).add
          (Real.continuous_cos.comp e1.continuous)).add (((e1.continuous.pow 2).add
            continuous_const).sqrt)
        exact ((continuous_coe_real_ereal.tendsto (R x)).comp
          (hRf.tendsto x |>.comp (tendsto_of_tendsto_toWeakSpace_fin2 hu))).liminf_eq.ge)
      (isRelSubdiff_iff.mpr fun x ↦ ⟨(2 * x 0) • e0 + (x 1 / Real.sqrt (x 1 ^ 2 + 1)) • e1,
        mem_relSubdiff_iff.mpr fun u ↦ by
          have h0 : x 0 ^ 2 + 2 * x 0 * (u 0 - x 0) ≤ u 0 ^ 2 := by
            nlinarith [sq_nonneg (u 0 - x 0)]
          change x 0 ^ 2 + Real.cos (x 1) + Real.sqrt (x 1 ^ 2 + 1) +
              (2 * x 0 * (u 0 - x 0) + (x 1 / Real.sqrt (x 1 ^ 2 + 1)) * (u 1 - x 1)) ≤
              u 0 ^ 2 + Real.cos (u 1) + Real.sqrt (u 1 ^ 2 + 1) + (|u 1| + 2)
          linarith [sqrt_sq_add_one_tangent_le (x 1) (u 1), Real.cos_le_one (x 1),
            Real.neg_one_le_cos (u 1), abs_nonneg (u 1)]⟩)
      (fun x y xs ys hxs hys ↦ by
        have hSf : Continuous (fun p : X × ℝ ↦ S p.1 p.2) :=
          (((e0.continuous.comp continuous_fst).sub continuous_snd).pow 2).div_const 2
        exact ((continuous_coe_real_ereal.tendsto (S x y)).comp ((hSf.tendsto (x, y)).comp
          ((tendsto_of_tendsto_toWeakSpace_fin2 hxs).prodMk_nhds hys))).liminf_eq.ge)
      (fun y ↦ ⟨convex_univ, fun x _ z _ a b ha hb hab ↦ by
        have h1 : (a • x + b • z) 0 = a * x 0 + b * z 0 := rfl
        have heq : (a • x + b • z) 0 - y = a * (x 0 - y) + b * (z 0 - y) := by
          rw [h1]; linear_combination y * hab
        have hsq : 0 ≤ a * b * ((x 0 - y) - (z 0 - y)) ^ 2 := by positivity
        dsimp [S]; rw [heq]; nlinarith [hab]⟩)
      (fun _ ↦ (((continuous_const.sub continuous_id).pow 2).div_const 2)) (by norm_num)
      ⟨2, by norm_num, fun z y yδ ↦ by
        rw [Real.dist_eq, Real.rpow_two, sq_abs]; dsimp [S]
        nlinarith [sq_nonneg (z 0 - 2 * yδ + y)]⟩
      (fun α hα yδ ↦ TauCeti.isNormCoercive_of_rpow_norm_le (α := α) (β := 5 / 4 * α) (p := 1) hα
        le_rfl fun x ↦ EReal.coe_le_coe_iff.mpr <| by
          rw [Real.rpow_one]
          have hnorm : ‖x‖ ≤ |x 0| + |x 1| := by
            have hsq : ‖x‖ ^ 2 ≤ (|x 0| + |x 1|) ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
              nlinarith [mul_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 1)),
                sq_abs (x 0), sq_abs (x 1)]
            have h2 := Real.sqrt_le_sqrt hsq
            rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h2
          have h0 : |x 0| ≤ x 0 ^ 2 + 1 / 4 := by
            nlinarith [sq_abs (x 0), sq_nonneg (|x 0| - 1 / 2)]
          have h1 : |x 1| ≤ Real.sqrt (x 1 ^ 2 + 1) := by
            rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
          have hS : 0 ≤ S x yδ := by dsimp [S]; positivity
          have hle : ‖x‖ - 5 / 4 ≤ R x := by dsimp [R]; linarith [Real.neg_one_le_cos (x 1)]
          nlinarith)
  have hz_eq (k : ℕ) : S' (xSeq k) 0 + (1 : ℝ) • R' (xSeq k) =
      (-1 + (Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) /
        Real.sqrt ((Real.pi / 2 + (k : ℝ) * (2 * Real.pi)) ^ 2 + 1)) • e1 := by
    have hx0 : xSeq k 0 = 0 := by simp [xSeq]
    have hx1 : xSeq k 1 = Real.pi / 2 + (k : ℝ) * (2 * Real.pi) := by simp [xSeq]
    have hsin : Real.sin (xSeq k 1) = 1 := by
      rw [hx1, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
    rw [show S' (xSeq k) 0 = (xSeq k 0 - 0) • e0 from rfl,
      show R' (xSeq k) = (2 * xSeq k 0) • e0 +
        (-Real.sin (xSeq k 1) + xSeq k 1 / Real.sqrt (xSeq k 1 ^ 2 + 1)) • e1 from rfl,
      hx0, hsin, hx1]; simp
  have hS_cont : Continuous (fun p : X × ℝ ↦ S' p.1 p.2) :=
    ((e0.continuous.comp continuous_fst).sub continuous_snd).smul continuous_const
  have hR_cont : Continuous R' :=
    ((continuous_const.mul e0.continuous).smul continuous_const).add <|
      ((Real.continuous_sin.comp e1.continuous).neg.add
        (e1.continuous.div ((e1.continuous.pow 2).add continuous_const).sqrt
          fun z ↦ Real.sqrt_ne_zero'.mpr (by dsimp; linarith [sq_nonneg (e1 z)]))).smul
        continuous_const
  refine ⟨hcond, hS_fd, hR_fd,
    fun x y xs ys hxs hys ↦
      (hS_cont.tendsto (x, y)).comp ((tendsto_of_tendsto_toWeakSpace_fin2 hxs).prodMk_nhds hys),
    fun x xs hxs ↦ (hR_cont.tendsto x).comp (tendsto_of_tendsto_toWeakSpace_fin2 hxs),
    by rw [mem_solSet_iff]; dsimp [S]; norm_num, one_pos, tendsto_const_nhds,
    by simp_rw [hz_eq]; exact (inv_sqrt_sq_add_one_tendsto_zero (tendsto_const_nhds.add_atTop
        (tendsto_natCast_atTop_atTop.atTop_mul_const
          (mul_pos two_pos Real.pi_pos)))).smul_const e1 |>.trans_eq (by simp),
    fun k ↦ by
      rw [hz_eq k]; set t : ℝ := Real.pi / 2 + (k : ℝ) * (2 * Real.pi)
      have ht_pos : 0 < t := by
        dsimp [t]; linarith [Real.pi_pos,
          mul_nonneg (Nat.cast_nonneg k) (mul_nonneg two_pos.le Real.pi_pos.le)]
      have ht_le : t / Real.sqrt (t ^ 2 + 1) ≤ 1 := (div_le_one (Real.sqrt_pos.mpr
        (by positivity))).mpr ((Real.le_sqrt ht_pos.le (by positivity)).mpr (by linarith))
      have hx1 : xSeq k 1 = t := by simp [xSeq, t]
      change (-1 + t / Real.sqrt (t ^ 2 + 1)) * xSeq k 1 ≤ 0
      rw [hx1]; exact mul_nonpos_of_nonpos_of_nonneg (by linarith) ht_pos.le,
    by
      rintro ⟨σ, xPlus, hσ, hlim⟩
      have hc := TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim e1
      obtain ⟨K, hK⟩ := eventually_atTop.mp (hc.eventually (Iio_mem_nhds (lt_add_one (e1 xPlus))))
      obtain ⟨k, hk⟩ := exists_nat_gt (max (K : ℝ) (e1 xPlus + 1))
      have hkK : K ≤ k := by exact_mod_cast (le_max_left (K : ℝ) (e1 xPlus + 1) |>.trans hk.le)
      have hkσ : (k : ℝ) ≤ (σ k : ℝ) := Nat.cast_le.mpr (hσ.id_le k)
      have hmul : (σ k : ℝ) ≤ (σ k : ℝ) * (2 * Real.pi) :=
        le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [Real.two_le_pi])
      have hev : e1 (xSeq (σ k)) = Real.pi / 2 + (σ k : ℝ) * (2 * Real.pi) := rfl
      linarith [mem_Iio.mp (hK k hkK), le_max_right (K : ℝ) (e1 xPlus + 1), Real.pi_pos]⟩

end PropConvergenceMissingRelSubdiff

/-! ### 3. Section 4.2 double-well and convex-envelope errata -/

section Section42Errata

/-- For `q = 3 / 4` and constant weights `w ≡ 1`, the coordinatewise double-well gradient on
`lp (fun _ : ℕ ↦ ℝ) 2` cannot lie in `relSubdiff` for any global nonnegative bound `φ : ℓ² → ℝ`
(reflecting the missing `w ∈ ℓ²` assumption): evaluating at `x_N = ∑ i ∈ Finset.range N,
lp.single 2 i (3 / 4 + 1 / (N + 1))` against `u = 0` yields
`∑' i, r_i(x_N i) + r_i'(x_N i)(0 - x_N i) ≥ N / 4` for all `N ≥ 3`, exceeding `φ 0` for
large `N`. -/
theorem not_exists_bound_doubleWellGrad_const_one :
    ¬ ∃ φ : lp (fun _ : ℕ ↦ ℝ) 2 → ℝ,
      (∀ u, 0 ≤ φ u) ∧
        ∀ x : lp (fun _ : ℕ ↦ ℝ) 2,
          (∑' i : ℕ, doubleWellAtom (3 / 4) 1 (x i)) +
              (∑' i : ℕ, doubleWellDeriv (3 / 4) 1 (x i) * (0 - x i)) ≤
            (∑' _ : ℕ, doubleWellAtom (3 / 4) 1 (0 : ℝ)) + φ 0 := by
  rintro ⟨φ, _, hbound⟩; obtain ⟨N0, hN0⟩ := exists_nat_gt (4 * φ 0)
  let N : ℕ := max N0 3; let t : ℝ := 3 / 4 + 1 / ((N : ℝ) + 1)
  let x : lp (fun _ : ℕ ↦ ℝ) 2 := ∑ i ∈ Finset.range N, lp.single 2 i t
  have hx_val (i : ℕ) : x i = if i < N then t else 0 := by
    simp only [x, lp.coeFn_sum, lp.coeFn_single, Finset.sum_apply, Finset.sum_pi_single,
      Finset.mem_range]
  have ht_gt : (3 / 4 : ℝ) * 1 < t := by
    dsimp [t]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
  have ht_le : t ≤ 1 := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast le_max_right N0 3
    have hinv : 1 / ((N : ℝ) + 1) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    dsimp [t]; linarith
  have h1_sum : ∑' i : ℕ, doubleWellAtom (3 / 4) 1 (x i) =
      (N : ℝ) * ((t - 1) ^ 2 / 2 + 1 / 4) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hsc : ∑ i ∈ Finset.range N, doubleWellAtom (3 / 4) 1 (x i) =
          ∑ _i ∈ Finset.range N, ((t - 1) ^ 2 / 2 + 1 / 4) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx_val i, ite_eq_left (Finset.mem_range.mp hi), doubleWellAtom_of_gt ht_gt]; norm_num
      rw [hsc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro i hi; rw [hx_val i, ite_eq_right (fun h ↦ hi (Finset.mem_range.mpr h)),
        doubleWellAtom_of_le (by norm_num)]; norm_num
  have h2_sum : ∑' i : ℕ, doubleWellDeriv (3 / 4) 1 (x i) * (0 - x i) =
      (N : ℝ) * ((t - 1) * (-t)) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · have hsc : ∑ i ∈ Finset.range N, doubleWellDeriv (3 / 4) 1 (x i) * (0 - x i) =
          ∑ _i ∈ Finset.range N, ((t - 1) * (-t)) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [hx_val i, ite_eq_left (Finset.mem_range.mp hi), doubleWellDeriv_of_gt ht_gt]; ring
      rw [hsc, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    · intro i hi; rw [hx_val i, ite_eq_right (fun h ↦ hi (Finset.mem_range.mpr h)),
        doubleWellDeriv_of_le (by norm_num)]; norm_num
  have h0_sum : (∑' _ : ℕ, doubleWellAtom (3 / 4) 1 (0 : ℝ)) = 0 := by
    rw [doubleWellAtom_of_le (by norm_num)]; simp
  have hcomb : (N : ℝ) / 4 ≤ (N : ℝ) * ((t - 1) ^ 2 / 2 + 1 / 4) + (N : ℝ) * ((t - 1) * (-t)) := by
    have hid : ((t - 1) ^ 2 / 2 + 1 / 4) + (t - 1) * (-t) = 1 / 4 + (1 - t ^ 2) / 2 := by ring
    have hnn : 0 ≤ (1 - t ^ 2) / 2 := by nlinarith [show 0 ≤ t by linarith]
    nlinarith [show (0 : ℝ) ≤ N by positivity, hid]
  have hN_gt : 4 * φ 0 < (N : ℝ) := hN0.trans_le (by exact_mod_cast le_max_left N0 3)
  have hineq := hbound x; rw [h1_sum, h2_sum, h0_sum, zero_add] at hineq; linarith

/-- Witness showing that the source branch characterization of `k * (k * t - y) + α * r'(t) = 0`
misses solutions in the overlap interval: for `q = 3 / 4`, `w = 1`, `k = 1`, `α = 1`, `y = 7 / 5`,
and `t = 6 / 5`, `t` solves the critical-point equation yet `k * y / (k ^ 2 + α) = 7 / 10 ≤ q * w`
and `t ≠ 7 / 10`. -/
theorem exists_doubleWell_critPoint_missed_by_source_branch :
    ∃ (q w k α y t : ℝ),
      1 / 2 ≤ q ∧ q < 1 ∧ 0 < w ∧ 0 < α ∧ k ≠ 0 ∧
      k * (k * t - y) + α * doubleWellDeriv q w t = 0 ∧
      ¬ (q * w < k * y / (k ^ 2 + α)) ∧ t ≠ k * y / (k ^ 2 + α) :=
  ⟨3 / 4, 1, 1, 1, 7 / 5, 6 / 5, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by rw [doubleWellDeriv_of_gt (by norm_num)]; norm_num, by norm_num, by norm_num⟩

/-- Disproof of convexity of the unrepaired source convex-envelope formula
`doubleWellConvexEnvelopeSource (3 / 4) 2` (missing the factor `* w` in the middle linear branch):
at `x = 0` and `y = 1`, the midpoint `1 / 2` has value `1 / 8 > 1 / 16`. -/
theorem not_convexOn_doubleWellConvexEnvelopeSource :
    ¬ ConvexOn ℝ Set.univ (doubleWellConvexEnvelopeSource (3 / 4) 2) := by
  intro hconv
  have hmid := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  have h0 : doubleWellConvexEnvelopeSource (3 / 4) 2 0 = 0 := by
    rw [doubleWellConvexEnvelopeSource_def, ite_eq_left (by norm_num)]; norm_num
  have h1 : doubleWellConvexEnvelopeSource (3 / 4) 2 1 = 1 / 8 := by
    rw [doubleWellConvexEnvelopeSource_mid (by norm_num) (by norm_num)]; norm_num
  have hhalf : doubleWellConvexEnvelopeSource (3 / 4) 2 ((1 / 2 : ℝ) • 0 + (1 / 2 : ℝ) • 1) =
      1 / 8 := by
    have heq : (1 / 2 : ℝ) • (0 : ℝ) + (1 / 2 : ℝ) • (1 : ℝ) = 1 / 2 := by norm_num
    rw [heq, doubleWellConvexEnvelopeSource_def, ite_eq_left (by norm_num)]; norm_num
  rw [hhalf, h0, h1] at hmid; norm_num at hmid

/-- Disproof of continuity of the unrepaired source convex-envelope formula
`doubleWellConvexEnvelopeSource (3 / 4) 2`: along `t_n = 1 / 2 + 1 / (n + 3) → 1 / 2`, the
values converge to `0` while `doubleWellConvexEnvelopeSource (3 / 4) 2 (1 / 2) = 1 / 8`. -/
theorem not_continuous_doubleWellConvexEnvelopeSource :
    ¬ Continuous (doubleWellConvexEnvelopeSource (3 / 4) 2) := by
  intro hcont
  let f := doubleWellConvexEnvelopeSource (3 / 4) 2
  let t : ℕ → ℝ := fun n ↦ 1 / 2 + 1 / ((n : ℝ) + 3)
  have hinv : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ 1 / ((n : ℝ) + 3)) = fun n : ℕ ↦ 1 / (((n + 2 : ℕ) : ℝ) + 1) :=
      funext fun n ↦ by push_cast; ring_nf
    rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 2)
  have ht_lim : Tendsto t atTop (𝓝 (1 / 2)) := by
    simpa [t] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv
  have hf_lim : Tendsto (fun n ↦ f (t n)) atTop (𝓝 (f (1 / 2))) :=
    (hcont.tendsto (1 / 2)).comp ht_lim
  have hf_t (n : ℕ) : f (t n) = (1 / 2 + 1 / ((n : ℝ) + 3)) * (1 / 4) - 1 / 8 := by
    have h1 : (3 / 4 - 1 / 2 : ℝ) * 2 < t n := by
      dsimp [t]; linarith [show 0 < 1 / ((n : ℝ) + 3) by positivity]
    have h2 : t n < (3 / 4 + 1 / 2 : ℝ) * 2 := by
      have : 1 / ((n : ℝ) + 3) ≤ 1 / 3 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      dsimp [t]; linarith
    dsimp [f]; rw [doubleWellConvexEnvelopeSource_mid h1 h2]; norm_num [t]
  have hf_0 : Tendsto (fun n ↦ f (t n)) atTop (𝓝 0) := by
    have h0_eq : (0 : ℝ) = (1 / 2 + 0) * (1 / 4) - 1 / 8 := by norm_num
    rw [h0_eq]
    simpa [hf_t] using (((tendsto_const_nhds (x := (1 / 2 : ℝ))).add hinv).mul_const
      (1 / 4 : ℝ)).sub_const (1 / 8 : ℝ)
  have hf_half : f (1 / 2) = 1 / 8 := by
    dsimp [f]; rw [doubleWellConvexEnvelopeSource_def, ite_eq_left (by norm_num)]; norm_num
  have heq := tendsto_nhds_unique hf_lim hf_0; rw [hf_half] at heq; norm_num at heq

end Section42Errata

end Papers.arxiv_2207_14480

end

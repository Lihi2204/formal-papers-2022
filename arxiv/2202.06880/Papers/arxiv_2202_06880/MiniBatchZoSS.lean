module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos E. Nikolakakis, Farzin
   Haddadpour, Dionysios S. Kalogerias, Amin Karbasi, "Black-Box Generalization: Stability of
   Zeroth-Order Learning", arXiv:2202.06880 (v1), https://arxiv.org/abs/2202.06880. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_06880.SingleQueryStabilityAux

import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Independence.CondExp
import TauCeti.Probability.UniformSampling

/-!
# Mini-Batch Zeroth-Order Stochastic Search: Growth Recursions and Stability

Formalization of the mini-batch ZoSS algorithm, growth recursions, and batch-size-independent
stability theorems from Nikolakakis, Haddadpour, Kalogerias, and Karbasi,
*Black-Box Generalization: Stability of Zeroth-Order Learning* (`arXiv:2202.06880v2`):

- **Mini-batch ZoSS oracle & update rule**: `zossMiniBatchDir`, `zossMiniBatchStep`,
  `zossMiniBatchIterate`, exact reduction to single-query `zossStep` when `m = 1`
  (`zossMiniBatchStep_one_eq_zossStep`), average decomposition `zossMiniBatchStep_sub_eq_avg`,
  measurability, and `L¹` integrability.
- **Mini-batch SGD growth recursion (Lemma 5)**: `miniBatchGradStep` and
  `lemma5_minibatch_sgd_growth_recursion` covering both identical-batch `(1 + β α)`-expansivity
  and differing-batch `(1 + ((m - 1) / m) β α, (2 / m) L α)` sensitivity.
- **Mini-batch ZoSS growth recursion (Lemma 4)**: `lemma4_minibatch_zoss_growth_recursion`,
  `lemma4_minibatch_zoss_growth_recursion_convex`, `lemma4_minibatch_zoss_growth_recursion_same`,
  `lemma4_minibatch_zoss_growth_recursion_same_convex`, and
  `lemma4_minibatch_zoss_growth_recursion_diff`.
- **Mini-batch ZoSS conditional & unconditional stability (Theorem 5)**:
  `theorem5_minibatch_zoss_stability`, `theorem5_minibatch_convex_zoss_stability`,
  `theorem5_minibatch_withoutReplacement`, and `theorem5_minibatch_withReplacement`, proving that
  the final iterate discrepancy bound is completely independent of mini-batch size `m` for both
  without-replacement (`Fin m ↪ Fin n`) and with-replacement (`Fin m → Fin n`) uniform sampling.

## Source correspondence

- Mini-batch update rule:
  `zossMiniBatchDir`, `zossMiniBatchStep`, `zossMiniBatchIterate`.
- Lemma 4 ( & ):
  `lemma4_minibatch_zoss_growth_recursion`, `lemma4_minibatch_zoss_growth_recursion_convex`,
  `lemma4_minibatch_zoss_growth_recursion_same`,
  `lemma4_minibatch_zoss_growth_recursion_same_convex`,
  `lemma4_minibatch_zoss_growth_recursion_diff`.
- Lemma 5:
  `miniBatchGradStep`, `lemma5_minibatch_sgd_growth_recursion`.
- Theorem 5:
  `theorem5_minibatch_zoss_stability`, `theorem5_minibatch_convex_zoss_stability`,
  `theorem5_minibatch_withoutReplacement`, `theorem5_minibatch_withReplacement`.

## Formalization Notes

None for mini-batch ZoSS results in this file.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set PaperLib
open scoped BigOperators ENNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2202_06880

/-! ### Section 1: Mini-Batch ZoSS Smoothed Gradient and Update Rule -/

section MiniBatchDefinitions

private lemma continuous_sum_univ {X E : Type*} [TopologicalSpace X] [TopologicalSpace E]
    [AddCommMonoid E] [ContinuousAdd E] {ι : Type*} [Fintype ι] {f : ι → X → E}
    (hf : ∀ i : ι, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i : ι, f i x) := by
  classical
  have hfin : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, f i x) := fun s ↦ by
    induction s using Finset.induction with
    | empty =>
      simpa only [Finset.sum_empty] using (continuous_const : Continuous fun _ : X ↦ (0 : E))
    | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hf a).add ih
  exact hfin Finset.univ

private lemma integrable_sum_finset {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    {φ : ι → Ω → ℝ} (hφ : ∀ i : ι, Integrable (φ i) P) (s : Finset ι) :
    Integrable (fun ω ↦ ∑ i ∈ s, φ i ω) P := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact integrable_zero Ω ℝ P
  | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hφ a).add ih

private lemma integrable_sum_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    [Fintype ι] {φ : ι → Ω → ℝ} (hφ : ∀ i : ι, Integrable (φ i) P) :
    Integrable (fun ω ↦ ∑ i : ι, φ i ω) P :=
  integrable_sum_finset P hφ Finset.univ

private lemma integral_sum_univ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ι : Type*}
    [Fintype ι] {φ : ι → Ω → ℝ} (hφ : ∀ i : ι, Integrable (φ i) P) :
    (∫ ω, ∑ i : ι, φ i ω ∂P) = ∑ i : ι, ∫ ω, φ i ω ∂P := by
  classical
  have hfin : ∀ s : Finset ι,
      (∫ ω, ∑ i ∈ s, φ i ω ∂P) = ∑ i ∈ s, ∫ ω, φ i ω ∂P := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [Finset.sum_empty]
    | insert a s ha ih =>
      have hadd := MeasureTheory.integral_add (hφ a) (integrable_sum_finset P hφ s)
      simp_rw [Finset.sum_insert ha]; exact hadd.trans (congrArg _ ih)
  exact hfin Finset.univ

/-- Mini-batch ZoSS smoothed gradient estimator of batch size `m` and `K` Gaussian directions:
`(1 / (m * K)) ∑_{i=1}^m ∑_{k=1}^K ((f(w + μ U_{i,k}, S_{J_i}) - f(w, S_{J_i})) / μ) U_{i,k}`. -/
noncomputable def zossMiniBatchDir {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (1 / ((m * K : ℕ) : ℝ)) • ∑ i : Fin m, ∑ k : Fin K,
    ((f (w + μ_sm • U i k) (S (J i)) - f w (S (J i))) / μ_sm) • U i k

/-- Defining equation for `zossMiniBatchDir`. -/
theorem zossMiniBatchDir_def {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchDir f μ_sm S J U w =
      (1 / ((m * K : ℕ) : ℝ)) • ∑ i : Fin m, ∑ k : Fin K,
        ((f (w + μ_sm • U i k) (S (J i)) - f w (S (J i))) / μ_sm) • U i k := rfl

/-- Pointwise evaluation of `zossMiniBatchDir`. -/
@[simp, grind =]
theorem zossMiniBatchDir_apply {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchDir f μ_sm S J U w =
      (1 / ((m * K : ℕ) : ℝ)) • ∑ i : Fin m, ∑ k : Fin K,
        ((f (w + μ_sm • U i k) (S (J i)) - f w (S (J i))) / μ_sm) • U i k := rfl

/-- Exact representation of `zossMiniBatchDir` as the sample-slot average `(1 / m) ∑ i zossDir`. -/
theorem zossMiniBatchDir_eq_avg_zossDir {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchDir f μ_sm S J U w =
      (1 / (m : ℝ)) • ∑ i : Fin m, zossDir f K μ_sm w (S (J i)) (U i) := by
  rw [zossMiniBatchDir_def]
  simp only [zossDir_def, ← Finset.smul_sum, smul_smul, Nat.cast_mul]
  congr 1
  ring

/-- One mini-batch ZoSS parameter update `w - α • zossMiniBatchDir f μ_sm S J U w`. -/
noncomputable def zossMiniBatchStep {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm α : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  w - α • zossMiniBatchDir f μ_sm S J U w

/-- Defining equation for `zossMiniBatchStep`. -/
theorem zossMiniBatchStep_def {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm α : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchStep f μ_sm α S J U w =
      w - α • zossMiniBatchDir f μ_sm S J U w := rfl

/-- Pointwise evaluation of `zossMiniBatchStep`. -/
@[simp, grind =]
theorem zossMiniBatchStep_apply {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm α : ℝ)
    (S : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchStep f μ_sm α S J U w =
      w - α • zossMiniBatchDir f μ_sm S J U w := rfl

/-- Exact decomposition of the difference of two mini-batch ZoSS steps into the slotwise average of
single-query ZoSS step differences for `1 ≤ m`. -/
theorem zossMiniBatchStep_sub_eq_avg {d m n K : ℕ} {Z : Type*} (hm : 1 ≤ m)
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm α : ℝ)
    (S S' : Fin n → Z) (J : Fin m → Fin n)
    (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d))
    (w w' : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchStep f μ_sm α S J U w - zossMiniBatchStep f μ_sm α S' J U w' =
      (1 / (m : ℝ)) • ∑ i : Fin m,
        (zossStep f K μ_sm α (S (J i)) (U i) w -
          zossStep f K μ_sm α (S' (J i)) (U i) w') := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [zossMiniBatchStep_apply, zossMiniBatchDir_eq_avg_zossDir, zossStep_apply]
  have hS : (1 / (m : ℝ)) • ∑ i : Fin m, (w - α • zossDir f K μ_sm w (S (J i)) (U i)) =
      w - α • ((1 / (m : ℝ)) • ∑ i : Fin m, zossDir f K μ_sm w (S (J i)) (U i)) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m w,
        smul_smul, one_div_mul_cancel hm0, one_smul]
    · rw [← Finset.smul_sum, smul_comm]
  have hS' : (1 / (m : ℝ)) • ∑ i : Fin m, (w' - α • zossDir f K μ_sm w' (S' (J i)) (U i)) =
      w' - α • ((1 / (m : ℝ)) • ∑ i : Fin m, zossDir f K μ_sm w' (S' (J i)) (U i)) := by
    rw [Finset.sum_sub_distrib, smul_sub]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m w',
        smul_smul, one_div_mul_cancel hm0, one_smul]
    · rw [← Finset.smul_sum, smul_comm]
  rw [Finset.sum_sub_distrib, smul_sub, hS, hS']

/-- At batch size `m = 1`, `zossMiniBatchStep` reduces definitionally to single-query `zossStep`. -/
theorem zossMiniBatchStep_one_eq_zossStep {d n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm α : ℝ)
    (S : Fin n → Z) (J : Fin 1 → Fin n)
    (U : Fin 1 → Fin K → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchStep f μ_sm α S J U w =
      zossStep f K μ_sm α (S (J 0)) (U 0) w := by
  rw [zossMiniBatchStep_apply, zossMiniBatchDir_eq_avg_zossDir, zossStep_apply]
  simp

/-- `T`-step mini-batch ZoSS parameter iterate sequence starting from `w₀`. -/
noncomputable def zossMiniBatchIterate {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ) (α : ℕ → ℝ)
    (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d))
    (JSeq : ℕ → Fin m → Fin n) (USeq : ℕ → Fin m → Fin K → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => w₀
  | t + 1 => zossMiniBatchStep f μ_sm (α (t + 1)) S (JSeq (t + 1)) (USeq (t + 1))
      (zossMiniBatchIterate f μ_sm α S w₀ JSeq USeq t)

/-- Base case `t = 0` of `zossMiniBatchIterate`. -/
@[simp]
theorem zossMiniBatchIterate_zero {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ) (α : ℕ → ℝ)
    (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d))
    (JSeq : ℕ → Fin m → Fin n) (USeq : ℕ → Fin m → Fin K → EuclideanSpace ℝ (Fin d)) :
    zossMiniBatchIterate f μ_sm α S w₀ JSeq USeq 0 = w₀ := rfl

/-- Recursive step `t + 1` of `zossMiniBatchIterate`. -/
@[simp]
theorem zossMiniBatchIterate_succ {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ) (μ_sm : ℝ) (α : ℕ → ℝ)
    (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d))
    (JSeq : ℕ → Fin m → Fin n) (USeq : ℕ → Fin m → Fin K → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    zossMiniBatchIterate f μ_sm α S w₀ JSeq USeq (t + 1) =
      zossMiniBatchStep f μ_sm (α (t + 1)) S (JSeq (t + 1)) (USeq (t + 1))
        (zossMiniBatchIterate f μ_sm α S w₀ JSeq USeq t) := rfl

/-- Pointwise Lipschitzean norm difference bound for mini-batch ZoSS steps. -/
theorem norm_zossMiniBatchStep_sub_le_of_lipschitz {d m n K : ℕ} {Z : Type*} (hm : 1 ≤ m)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ} {L μ_sm : ℝ}
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℝ) (S S' : Fin n → Z) (J : Fin m → Fin n)
    (w w' : EuclideanSpace ℝ (Fin d)) (U : Fin m → Fin K → EuclideanSpace ℝ (Fin d)) :
    ‖zossMiniBatchStep f μ_sm α S J U w - zossMiniBatchStep f μ_sm α S' J U w'‖ ≤
      ‖w - w'‖ + (2 * |α| * (L / ((m : ℝ) * (K : ℝ)))) *
        ∑ i : Fin m, ∑ k : Fin K, ‖U i k‖ ^ 2 := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [zossMiniBatchStep_sub_eq_avg hm, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hslot : ∀ i : Fin m,
      ‖zossStep f K μ_sm α (S (J i)) (U i) w -
          zossStep f K μ_sm α (S' (J i)) (U i) w'‖ ≤
        ‖w - w'‖ + (2 * |α| * (L / (K : ℝ))) * ∑ k : Fin K, ‖U i k‖ ^ 2 := by
    intro i
    rw [zossStep_apply, zossStep_apply]
    set d₁ := zossDir f K μ_sm w (S (J i)) (U i)
    set d₂ := zossDir f K μ_sm w' (S' (J i)) (U i)
    have hsplit : (w - α • d₁) - (w' - α • d₂) = (w - w') - α • (d₁ - d₂) := by
      rw [smul_sub]; abel
    have hd_bound : ∀ z : Z, ∀ x : EuclideanSpace ℝ (Fin d), ∀ v : Fin K → EuclideanSpace ℝ (Fin d),
        ‖zossDir f K μ_sm x z v‖ ≤ (L / (K : ℝ)) * ∑ k : Fin K, ‖v k‖ ^ 2 := by
      intro z x v
      rw [zossDir_def, norm_smul, Real.norm_of_nonneg (by positivity)]
      have hsum : ‖∑ k : Fin K, ((f (x + μ_sm • v k) z - f x z) / μ_sm) • v k‖ ≤
          ∑ k : Fin K, L * ‖v k‖ ^ 2 := by
        refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hμ]
        have hlip := hL z (x + μ_sm • v k) x
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hμ.le] at hlip
        have hdiv : |f (x + μ_sm • v k) z - f x z| / μ_sm ≤ L * ‖v k‖ := by
          rw [div_le_iff₀ hμ]; linarith [mul_comm L (μ_sm * ‖v k‖)]
        calc
          (|f (x + μ_sm • v k) z - f x z| / μ_sm) * ‖v k‖
              ≤ (L * ‖v k‖) * ‖v k‖ := mul_le_mul_of_nonneg_right hdiv (norm_nonneg (v k))
          _ = L * ‖v k‖ ^ 2 := by ring
      calc
        (1 / (K : ℝ)) * ‖∑ k : Fin K, ((f (x + μ_sm • v k) z - f x z) / μ_sm) • v k‖
            ≤ (1 / (K : ℝ)) * ∑ k : Fin K, L * ‖v k‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = (L / (K : ℝ)) * ∑ k : Fin K, ‖v k‖ ^ 2 := by rw [← Finset.mul_sum]; ring
    have hd₁ := hd_bound (S (J i)) w (U i)
    have hd₂ := hd_bound (S' (J i)) w' (U i)
    have hd12 : ‖d₁ - d₂‖ ≤ 2 * (L / (K : ℝ)) * ∑ k : Fin K, ‖U i k‖ ^ 2 := by
      linarith [norm_sub_le d₁ d₂]
    change ‖(w - α • d₁) - (w' - α • d₂)‖ ≤ _
    rw [hsplit]
    calc
      ‖(w - w') - α • (d₁ - d₂)‖
          ≤ ‖w - w'‖ + ‖α • (d₁ - d₂)‖ := norm_sub_le _ _
      _ = ‖w - w'‖ + |α| * ‖d₁ - d₂‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ ‖w - w'‖ + |α| * (2 * (L / (K : ℝ)) * ∑ k : Fin K, ‖U i k‖ ^ 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hd12 (abs_nonneg α)) _
      _ = ‖w - w'‖ + (2 * |α| * (L / (K : ℝ))) * ∑ k : Fin K, ‖U i k‖ ^ 2 := by ring
  have hsum : ‖∑ i : Fin m, (zossStep f K μ_sm α (S (J i)) (U i) w -
      zossStep f K μ_sm α (S' (J i)) (U i) w')‖ ≤
      ∑ i : Fin m, (‖w - w'‖ + (2 * |α| * (L / (K : ℝ))) * ∑ k : Fin K, ‖U i k‖ ^ 2) :=
    (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ hslot i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
  refine hmul.trans_eq ?_
  field_simp

/-- Joint continuity of `(w, J, U) ↦ zossMiniBatchStep f μ_sm α S J U w` when `f (·, z)` is
continuous for every `z`. -/
theorem continuous_zossMiniBatchStep_prod {d m n K : ℕ} {Z : Type*}
    (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (hf : ∀ z : Z, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ f w z)
    (μ_sm α : ℝ) (S : Fin n → Z) :
    Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
        ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦
      zossMiniBatchStep f μ_sm α S q.2.1 q.2.2 q.1) := by
  simp only [zossMiniBatchStep_apply, zossMiniBatchDir_apply]
  have hfst : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
      ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦ q.1) :=
    continuous_fst
  refine hfst.sub ((continuous_const : Continuous fun _ ↦ α).smul
    ((continuous_const : Continuous fun _ ↦ (1 / ((m * K : ℕ) : ℝ))).smul
      (continuous_sum_univ fun i ↦ continuous_sum_univ fun k ↦ ?_)))
  have hu : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
      ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦ q.2.2 i k) :=
    (continuous_apply k).comp ((continuous_apply i).comp continuous_snd.snd)
  have hj : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
      ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦ q.2.1 i) :=
    (continuous_apply i).comp continuous_snd.fst
  have hfi : ∀ j : Fin n, Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
      ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦
      ((f (q.1 + μ_sm • q.2.2 i k) (S j) - f q.1 (S j)) / μ_sm)) := fun j ↦
    (((hf (S j)).comp (hfst.add ((continuous_const : Continuous fun _ ↦ μ_sm).smul hu))).sub
      ((hf (S j)).comp hfst)).div_const μ_sm
  have hcoord : Continuous (fun q : EuclideanSpace ℝ (Fin d) ×
      ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦
      ((f (q.1 + μ_sm • q.2.2 i k) (S (q.2.1 i)) - f q.1 (S (q.2.1 i))) / μ_sm)) :=
    continuous_iff_continuousAt.2 fun q ↦ by
      have hopen : IsOpen ((fun p : EuclideanSpace ℝ (Fin d) ×
          ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) ↦ p.2.1 i) ⁻¹'
          {q.2.1 i}) :=
        (isOpen_discrete {q.2.1 i}).preimage hj
      exact ContinuousOn.continuousAt
        ((hfi (q.2.1 i)).continuousOn.congr fun p hp ↦ by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hp; rw [hp])
        (hopen.mem_nhds rfl)
  exact hcoord.smul hu

/-- Filtration measurability of `zossMiniBatchIterate` when past steps are `mPast`-measurable. -/
theorem measurable_zossMiniBatchIterate_of_continuous_le {Ω Batch : Type*}
    {mPast : MeasurableSpace Ω} {d m n K : ℕ} (coe : Batch → Fin m → Fin n)
    {Z : Type*} {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    (hf : ∀ z : Z, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ f w z)
    (μ_sm : ℝ) (α : ℕ → ℝ) (S : Fin n → Z) (w₀ : EuclideanSpace ℝ (Fin d))
    {J : ℕ → Ω → Batch} {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)} (t : ℕ)
    (hJ_le : ∀ s ∈ Finset.Icc 1 t, Measurable[mPast] (fun ω ↦ coe (J s ω)))
    (hU_le : ∀ s ∈ Finset.Icc 1 t, ∀ i : Fin m, ∀ k : Fin K, Measurable[mPast] (U s i k)) :
    Measurable[mPast]
      (fun ω ↦ zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ coe (J s ω))
        (fun s i k ↦ U s i k ω) t) := by
  induction t with
  | zero => exact measurable_const
  | succ s ih =>
    have hs_mem : s + 1 ∈ Finset.Icc 1 (s + 1) := Finset.mem_Icc.2 ⟨Nat.succ_pos s, le_rfl⟩
    have ih' := ih
      (fun r hr ↦ hJ_le r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr))
      (fun r hr i k ↦ hU_le r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr) i k)
    have hU_step : Measurable[mPast] (fun ω (i : Fin m) (k : Fin K) ↦ U (s + 1) i k ω) :=
      measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 fun k ↦ hU_le (s + 1) hs_mem i k
    have harg : Measurable[mPast]
        (fun ω ↦ (zossMiniBatchIterate f μ_sm α S w₀ (fun r ↦ coe (J r ω))
          (fun r i k ↦ U r i k ω) s,
          (fun i ↦ coe (J (s + 1) ω) i, fun i k ↦ U (s + 1) i k ω))) :=
      ih'.prodMk ((hJ_le (s + 1) hs_mem).prodMk hU_step)
    exact (continuous_zossMiniBatchStep_prod f hf μ_sm (α (s + 1)) S).measurable.comp harg

/-- `L¹` integrability of the norm discrepancy between two mini-batch ZoSS iterate trajectories. -/
theorem integrable_zossMiniBatchIterate_norm_sub {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {d m n K : ℕ} (hm : 1 ≤ m) {Z : Type*}
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (α : ℕ → ℝ) (S S' : Fin n → Z) (w₀ w₀' : EuclideanSpace ℝ (Fin d))
    (J : ℕ → Ω → Fin m → Fin n) (U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d))
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k)) (t : ℕ)
    (hU_law : ∀ s ∈ Finset.Icc 1 t, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U s i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    Integrable (fun ω ↦
      ‖zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ J s ω) (fun s i k ↦ U s i k ω) t -
        zossMiniBatchIterate f μ_sm α S' w₀' (fun s ↦ J s ω) (fun s i k ↦ U s i k ω) t‖) P := by
  have hf_cont : ∀ z : Z, Continuous fun w : EuclideanSpace ℝ (Fin d) ↦ f w z :=
    fun z ↦ (hsmooth z).continuous
  have hW_meas : ∀ S₀ : Fin n → Z, ∀ w_init : EuclideanSpace ℝ (Fin d), ∀ s : ℕ,
      Measurable (fun ω ↦
        zossMiniBatchIterate f μ_sm α S₀ w_init (fun r ↦ J r ω) (fun r i k ↦ U r i k ω) s) :=
    fun S₀ w_init s ↦
      measurable_zossMiniBatchIterate_of_continuous_le id hf_cont μ_sm α S₀ w_init s
        (fun r _ ↦ hJ_meas r) (fun r _ i k ↦ hU_meas r i k)
  induction t with
  | zero => simp only [zossMiniBatchIterate_zero]; exact integrable_const _
  | succ s ih =>
    have ih' := ih fun r hr i k ↦ hU_law r (Finset.Icc_subset_Icc_right (Nat.le_succ s) hr) i k
    have haesm : AEStronglyMeasurable (fun ω ↦
        ‖zossMiniBatchIterate f μ_sm α S w₀ (fun r ↦ J r ω) (fun r i k ↦ U r i k ω) (s + 1) -
          zossMiniBatchIterate f μ_sm α S' w₀'
            (fun r ↦ J r ω) (fun r i k ↦ U r i k ω) (s + 1)‖) P :=
      ((hW_meas S w₀ (s + 1)).sub (hW_meas S' w₀' (s + 1))).norm.aestronglyMeasurable
    have hu_sq : ∀ i : Fin m, ∀ k : Fin K, Integrable (fun ω ↦ ‖U (s + 1) i k ω‖ ^ 2) P :=
      fun i k ↦ (hU_law (s + 1) (Finset.mem_Icc.2 ⟨Nat.succ_pos s, le_rfl⟩) i k).integrable_fun_comp
        (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)
    have hdom : Integrable (fun ω ↦
        ‖zossMiniBatchIterate f μ_sm α S w₀ (fun r ↦ J r ω) (fun r i k ↦ U r i k ω) s -
          zossMiniBatchIterate f μ_sm α S' w₀' (fun r ↦ J r ω) (fun r i k ↦ U r i k ω) s‖ +
        (2 * |α (s + 1)| * (L / ((m : ℝ) * (K : ℝ)))) *
          ∑ i : Fin m, ∑ k : Fin K, ‖U (s + 1) i k ω‖ ^ 2) P :=
      ih'.add ((integrable_sum_univ P fun i ↦
        integrable_sum_univ P fun k ↦ hu_sq i k).const_mul _)
    refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _), zossMiniBatchIterate_succ, zossMiniBatchIterate_succ]
    exact norm_zossMiniBatchStep_sub_le_of_lipschitz hm hL hμ (α (s + 1)) S S' (J (s + 1) ω)
      _ _ (fun i k ↦ U (s + 1) i k ω)

/-- Mini-batch burn-in event `ℰ_{δ_{t₀}}`: the differing sample coordinate `iStar` does not appear
in any of the first `min t₀ T` sampled mini-batches. -/
def eventDeltaZeroMiniBatch {Ω Batch : Type*} (T t₀ m : ℕ) {n : ℕ}
    (coe : Batch → Fin m → Fin n) (iStar : Fin n) (J : ℕ → Ω → Batch) : Set Ω :=
  {ω | ∀ t ∈ Finset.Icc 1 (min t₀ T), iStar ∉ Set.range (coe (J t ω))}

/-- Defining equation for `eventDeltaZeroMiniBatch`. -/
theorem eventDeltaZeroMiniBatch_def {Ω Batch : Type*} (T t₀ m : ℕ) {n : ℕ}
    (coe : Batch → Fin m → Fin n) (iStar : Fin n) (J : ℕ → Ω → Batch) :
    eventDeltaZeroMiniBatch T t₀ m coe iStar J =
      {ω | ∀ t ∈ Finset.Icc 1 (min t₀ T), iStar ∉ Set.range (coe (J t ω))} := rfl

/-- Membership characterization for `eventDeltaZeroMiniBatch`. -/
@[simp, grind =]
theorem mem_eventDeltaZeroMiniBatch_iff {Ω Batch : Type*} (T t₀ m : ℕ) {n : ℕ}
    (coe : Batch → Fin m → Fin n) (iStar : Fin n) (J : ℕ → Ω → Batch) (ω : Ω) :
    ω ∈ eventDeltaZeroMiniBatch T t₀ m coe iStar J ↔
      ∀ t ∈ Finset.Icc 1 (min t₀ T), iStar ∉ Set.range (coe (J t ω)) := Iff.rfl

/-- At `t₀ = 0`, `eventDeltaZeroMiniBatch T 0 m coe iStar J = Set.univ`. -/
theorem eventDeltaZeroMiniBatch_zero {Ω Batch : Type*} (T m : ℕ) {n : ℕ}
    (coe : Batch → Fin m → Fin n) (iStar : Fin n) (J : ℕ → Ω → Batch) :
    eventDeltaZeroMiniBatch T 0 m coe iStar J = Set.univ := by
  ext ω
  simp [mem_eventDeltaZeroMiniBatch_iff]

/-- Conditional measure `P[|eventDeltaZeroMiniBatch T 0 m coe iStar J]` equals `P`. -/
theorem cond_eventDeltaZeroMiniBatch_zero {Ω Batch : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (T m : ℕ) {n : ℕ} (coe : Batch → Fin m → Fin n)
    (iStar : Fin n) (J : ℕ → Ω → Batch) :
    P[|eventDeltaZeroMiniBatch T 0 m coe iStar J] = P := by
  rw [eventDeltaZeroMiniBatch_zero, ProbabilityTheory.cond_univ]

/-- Equality of mini-batch iterates on `S` and `S'` throughout `ω ∈ eventDeltaZeroMiniBatch` for all
`t ≤ min t₀ T`. -/
theorem zossMiniBatchIterate_eq_on_eventDeltaZeroMiniBatch {Ω Batch : Type*} {d m n K : ℕ}
    {Z : Type*} (coe : Batch → Fin m → Fin n) (f : EuclideanSpace ℝ (Fin d) → Z → ℝ)
    (μ_sm : ℝ) (α : ℕ → ℝ) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (w₀ : EuclideanSpace ℝ (Fin d))
    (J : ℕ → Ω → Batch) (U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d))
    {T t₀ t : ℕ} (ht : t ≤ min t₀ T) {ω : Ω}
    (hω : ω ∈ eventDeltaZeroMiniBatch T t₀ m coe iStar J) :
    zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ coe (J s ω)) (fun s i k ↦ U s i k ω) t =
      zossMiniBatchIterate f μ_sm α S' w₀ (fun s ↦ coe (J s ω)) (fun s i k ↦ U s i k ω) t := by
  induction t with
  | zero => rfl
  | succ s ih =>
    have ih' := ih (Nat.le_trans (Nat.le_succ s) ht)
    rw [zossMiniBatchIterate_succ, zossMiniBatchIterate_succ, ih']
    have hs_mem : s + 1 ∈ Finset.Icc 1 (min t₀ T) := Finset.mem_Icc.2 ⟨Nat.succ_pos s, ht⟩
    have hnot : iStar ∉ Set.range (coe (J (s + 1) ω)) :=
      (mem_eventDeltaZeroMiniBatch_iff T t₀ m coe iStar J ω).1 hω (s + 1) hs_mem
    simp only [zossMiniBatchStep_apply, zossMiniBatchDir_apply]
    congr 3
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : coe (J (s + 1) ω) i ≠ iStar := fun heq ↦ hnot ⟨i, heq⟩
    rw [hdiff (coe (J (s + 1) ω) i) hne]

end MiniBatchDefinitions

/-! ### Section 2: Mini-Batch SGD and ZoSS Growth Recursions (Lemmas 5 and 4) -/

section MiniBatchGrowthRecursion

/-- One deterministic mini-batch gradient descent step `w - (α / m) • ∑ i, g i w`. -/
noncomputable def miniBatchGradStep {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (α : ℝ) (g : Fin m → E → E) (w : E) : E :=
  w - (α / (m : ℝ)) • ∑ i : Fin m, g i w

/-- Defining equation for `miniBatchGradStep`. -/
theorem miniBatchGradStep_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m : ℕ}
    (α : ℝ) (g : Fin m → E → E) (w : E) :
    miniBatchGradStep α g w = w - (α / (m : ℝ)) • ∑ i : Fin m, g i w := rfl

/-- Pointwise evaluation of `miniBatchGradStep`. -/
@[simp, grind =]
theorem miniBatchGradStep_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {m : ℕ} (α : ℝ) (g : Fin m → E → E) (w : E) :
    miniBatchGradStep α g w = w - (α / (m : ℝ)) • ∑ i : Fin m, g i w := rfl

private lemma miniBatchGradStep_sub_eq_avg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) (α : ℝ) (g g' : Fin m → E → E) (w w' : E) :
    miniBatchGradStep α g w - miniBatchGradStep α g' w' =
      (1 / (m : ℝ)) • ∑ i : Fin m, (Optimization.gradStep α (g i) w -
        Optimization.gradStep α (g' i) w') := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [miniBatchGradStep_apply, Optimization.gradStep_apply, Finset.sum_sub_distrib]
  have hL : (1 / (m : ℝ)) • ((∑ _i : Fin m, w) - ∑ i : Fin m, α • g i w) =
      w - (α / (m : ℝ)) • ∑ i : Fin m, g i w := by
    rw [smul_sub]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m w,
        smul_smul, one_div_mul_cancel hm0, one_smul]
    · rw [← Finset.smul_sum, smul_smul, one_div_mul_eq_div]
  have hR : (1 / (m : ℝ)) • ((∑ _i : Fin m, w') - ∑ i : Fin m, α • g' i w') =
      w' - (α / (m : ℝ)) • ∑ i : Fin m, g' i w' := by
    rw [smul_sub]
    congr 1
    · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m w',
        smul_smul, one_div_mul_cancel hm0, one_smul]
    · rw [← Finset.smul_sum, smul_smul, one_div_mul_eq_div]
  rw [smul_sub, hL, hR]

/-- **Mini-Batch SGD Growth Recursion (Lemma 5):**
for `β`-smooth potentials with gradients `g i` (`1 ≤ m`) and nonnegative stepsize `α ≥ 0`:
1. On identical batches (`g' = g`), `‖G_J(w) - G_J(w')‖ ≤ (1 + β α) ‖w - w'‖`.
2. When at most one slot `iStar : Fin m` differs and `‖g iStar w - g' iStar w'‖ ≤ β ‖w - w'‖ + 2 L`,
   `‖G_J(w) - G'_{J'}(w')‖ ≤ (1 + ((m - 1) / m) β α) ‖w - w'‖ + (2 / m) L α`. -/
theorem lemma5_minibatch_sgd_growth_recursion {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (hm : 1 ≤ m) {β L α : ℝ} (hα : 0 ≤ α)
    (f : Fin m → E → ℝ) (g g' : Fin m → E → E)
    (hsmooth : ∀ i : Fin m, TauCeti.HasLipschitzGrad β (f i) (g i))
    (hL : ∀ i : Fin m, ∀ x : E, ‖g i x‖ ≤ L ∧ ‖g' i x‖ ≤ L) (w w' : E) :
    ‖miniBatchGradStep α g w - miniBatchGradStep α g w'‖ ≤ (1 + β * α) * ‖w - w'‖ ∧
      (∀ iStar : Fin m, (∀ i : Fin m, i ≠ iStar → g i = g' i) →
        ‖miniBatchGradStep α g w - miniBatchGradStep α g' w'‖ ≤
          (1 + (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α) * ‖w - w'‖ + (2 / (m : ℝ)) * L * α) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  refine ⟨?_, ?_⟩
  · rw [miniBatchGradStep_sub_eq_avg hm α g g w w', norm_smul, Real.norm_of_nonneg (by positivity)]
    have hslot : ∀ i : Fin m,
        ‖Optimization.gradStep α (g i) w - Optimization.gradStep α (g i) w'‖ ≤
          (1 + β * α) * ‖w - w'‖ := fun i ↦
      (Optimization.norm_gradStep_sub_le_of_hasLipschitzGrad (hsmooth i) hα w w').trans_eq
        (by ring)
    have hsum : ‖∑ i : Fin m, (Optimization.gradStep α (g i) w -
        Optimization.gradStep α (g i) w')‖ ≤
        ∑ _i : Fin m, (1 + β * α) * ‖w - w'‖ :=
      (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun i _ ↦ hslot i)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    exact hmul.trans_eq (by field_simp)
  · intro iStar hdiff
    rw [miniBatchGradStep_sub_eq_avg hm α g g' w w', norm_smul, Real.norm_of_nonneg (by positivity)]
    have hne : ∀ i ∈ Finset.univ.erase iStar,
        ‖Optimization.gradStep α (g i) w - Optimization.gradStep α (g' i) w'‖ ≤
          (1 + β * α) * ‖w - w'‖ := by
      intro i hi
      rw [← hdiff i (Finset.mem_erase.1 hi).1]
      exact (Optimization.norm_gradStep_sub_le_of_hasLipschitzGrad (hsmooth i) hα w w').trans_eq
        (by ring)
    have heq :
        ‖Optimization.gradStep α (g iStar) w - Optimization.gradStep α (g' iStar) w'‖ ≤
          ‖w - w'‖ + 2 * L * α := by
      simp only [Optimization.gradStep_apply]
      have hsplit : (w - α • g iStar w) - (w' - α • g' iStar w') =
          (w - w') - α • (g iStar w - g' iStar w') := by rw [smul_sub]; abel
      rw [hsplit]
      have hg : ‖g iStar w - g' iStar w'‖ ≤ 2 * L :=
        linarith_norm_sub (hL iStar w).1 (hL iStar w').2
      calc
        ‖(w - w') - α • (g iStar w - g' iStar w')‖
            ≤ ‖w - w'‖ + ‖α • (g iStar w - g' iStar w')‖ := norm_sub_le _ _
        _ = ‖w - w'‖ + α * ‖g iStar w - g' iStar w'‖ := by rw [norm_smul, Real.norm_of_nonneg hα]
        _ ≤ ‖w - w'‖ + α * (2 * L) := add_le_add_right (mul_le_mul_of_nonneg_left hg hα) _
        _ = ‖w - w'‖ + 2 * L * α := by ring
    have hsum_split : ∑ i : Fin m,
          ‖Optimization.gradStep α (g i) w - Optimization.gradStep α (g' i) w'‖ =
        ‖Optimization.gradStep α (g iStar) w - Optimization.gradStep α (g' iStar) w'‖ +
          ∑ i ∈ Finset.univ.erase iStar,
            ‖Optimization.gradStep α (g i) w - Optimization.gradStep α (g' i) w'‖ :=
      (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iStar)).symm
    have hsum_ne : ∑ i ∈ Finset.univ.erase iStar,
          ‖Optimization.gradStep α (g i) w - Optimization.gradStep α (g' i) w'‖ ≤
        ((m - 1 : ℕ) : ℝ) * ((1 + β * α) * ‖w - w'‖) := by
      have h := Finset.sum_le_sum hne
      rwa [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ iStar), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at h
    have htot := (norm_sum_le Finset.univ _).trans (hsum_split.symm ▸ add_le_add heq hsum_ne)
    have hmul := mul_le_mul_of_nonneg_left htot (by positivity : (0 : ℝ) ≤ 1 / (m : ℝ))
    refine hmul.trans_eq ?_
    have hm1 : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      rw [Nat.cast_sub hm, Nat.cast_one]
      ring
    have hcoeff : (1 / (m : ℝ)) * (‖w - w'‖ + ((m - 1 : ℕ) : ℝ) * ((1 + β * α) * ‖w - w'‖)) =
        (1 + (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α) * ‖w - w'‖ := by
      calc
        (1 / (m : ℝ)) * (‖w - w'‖ + ((m - 1 : ℕ) : ℝ) * ((1 + β * α) * ‖w - w'‖))
            = (((((m - 1 : ℕ) : ℝ) + 1) / (m : ℝ)) +
                (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α) * ‖w - w'‖ := by ring
        _ = (1 + (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α) * ‖w - w'‖ := by
            rw [hm1, div_self hm0]
    calc
      (1 / (m : ℝ)) * (‖w - w'‖ + 2 * L * α + ((m - 1 : ℕ) : ℝ) * ((1 + β * α) * ‖w - w'‖))
          = (1 / (m : ℝ)) * (‖w - w'‖ + ((m - 1 : ℕ) : ℝ) * ((1 + β * α) * ‖w - w'‖)) +
              (2 / (m : ℝ)) * L * α := by ring
      _ = (1 + (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α) * ‖w - w'‖ + (2 / (m : ℝ)) * L * α := by
          rw [hcoeff]
where
  linarith_norm_sub {x y : E} (hx : ‖x‖ ≤ L) (hy : ‖y‖ ≤ L) : ‖x - y‖ ≤ 2 * L :=
    (norm_sub_le x y).trans (by linarith)

private lemma lemma4_minibatch_zoss_growth_recursion_aux {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α c_miss : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d))
    (hmiss : ∀ i : Fin m, J i ≠ iStar →
      ∫ ω, ‖zossStep f K μ_sm α (S (J i)) (fun k ↦ U i k ω) w -
          zossStep f K μ_sm α (S (J i)) (fun k ↦ U i k ω) w'‖ ∂P ≤
        (1 + β * α * c_miss) * ‖w - w'‖ +
          μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + (((m : ℝ) - (Optimization.batchHitCount J iStar : ℝ)) / (m : ℝ)) *
          β * α * c_miss) * ‖w - w'‖ +
        (2 * (Optimization.batchHitCount J iStar : ℝ) * L * α / (m : ℝ)) * gammaKd d K +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  let stepDiff : Fin m → Ω → ℝ := fun i ω ↦
    ‖zossStep f K μ_sm α (S (J i)) (fun k ↦ U i k ω) w -
      zossStep f K μ_sm α (S' (J i)) (fun k ↦ U i k ω) w'‖
  have hstep_int : ∀ i : Fin m, Integrable (stepDiff i) P := fun i ↦ by
    have h1 := integrable_zossMiniBatchIterate_norm_sub le_rfl hsmooth hL hμ
      (fun _ ↦ α) S S' w w' (fun _ _ _ ↦ J i) (fun _ _ k ω ↦ U i k ω)
      (fun _ ↦ measurable_const) (fun _ _ k ↦ hU_meas i k) 1
      (fun _ _ _ k ↦ hU_law i k)
    refine h1.congr (Eventually.of_forall fun ω ↦ ?_)
    simp only [stepDiff, zossMiniBatchIterate_succ, zossMiniBatchIterate_zero,
      zossMiniBatchStep_one_eq_zossStep]
  have hpt : ∀ ω : Ω,
      ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ≤
      (1 / (m : ℝ)) * ∑ i : Fin m, stepDiff i ω := by
    intro ω
    rw [zossMiniBatchStep_sub_eq_avg hm, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ _) (by positivity)
  have hmain_int : Integrable (fun ω ↦
      ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖) P := by
    have h1 := integrable_zossMiniBatchIterate_norm_sub hm hsmooth hL hμ
      (fun _ ↦ α) S S' w w' (fun _ _ ↦ J) (fun _ i k ω ↦ U i k ω)
      (fun _ ↦ measurable_const) (fun _ i k ↦ hU_meas i k) 1 (fun _ _ i k ↦ hU_law i k)
    exact h1.congr (Eventually.of_forall fun ω ↦ rfl)
  have hint_le :
      ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
          zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
        (1 / (m : ℝ)) * ∑ i : Fin m, ∫ ω, stepDiff i ω ∂P := by
    have h1 := integral_mono hmain_int
      ((integrable_sum_univ P hstep_int).const_mul (1 / (m : ℝ))) hpt
    rwa [integral_const_mul, integral_sum_univ P hstep_int] at h1
  set A : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ J i = iStar
  have hA_card : A.card = Optimization.batchHitCount J iStar :=
    (Optimization.batchHitCount_apply J iStar).symm
  have hAc_card : Aᶜ.card = m - Optimization.batchHitCount J iStar := by
    rw [Finset.card_compl, Fintype.card_fin, hA_card]
  have hslot_hit : ∀ i ∈ A,
      ∫ ω, stepDiff i ω ∂P ≤
        ‖w - w'‖ + 2 * α * L * gammaKd d K + μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) :=
    fun i _ ↦ lemma2_zoss_growth_recursion_diff hd hK (hsmooth (S (J i))) (hsmooth (S' (J i)))
      hL_nn (hL (S (J i))) (hL (S' (J i))) hμ hα (hUk_indep i) (hU_law i) w w'
  have hslot_miss : ∀ i ∈ Aᶜ,
      ∫ ω, stepDiff i ω ∂P ≤
        (1 + β * α * c_miss) * ‖w - w'‖ +
          μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
    intro i hi
    have hne : J i ≠ iStar := by simpa [A] using hi
    have hSi : S' (J i) = S (J i) := (hdiff (J i) hne).symm
    have heq : (fun ω ↦ stepDiff i ω) = fun ω ↦
        ‖zossStep f K μ_sm α (S (J i)) (fun k ↦ U i k ω) w -
          zossStep f K μ_sm α (S (J i)) (fun k ↦ U i k ω) w'‖ := by
      ext ω; simp [stepDiff, hSi]
    rw [heq]
    exact hmiss i hne
  have hsum_part : ∑ i : Fin m, ∫ ω, stepDiff i ω ∂P =
      (∑ i ∈ A, ∫ ω, stepDiff i ω ∂P) + (∑ i ∈ Aᶜ, ∫ ω, stepDiff i ω ∂P) :=
    (Finset.sum_add_sum_compl A (fun i ↦ ∫ ω, stepDiff i ω ∂P)).symm
  have hsum_hit : ∑ i ∈ A, ∫ ω, stepDiff i ω ∂P ≤
      (Optimization.batchHitCount J iStar : ℝ) *
        (‖w - w'‖ + 2 * α * L * gammaKd d K +
          μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
    have h := Finset.sum_le_sum hslot_hit
    rwa [Finset.sum_const, hA_card, nsmul_eq_mul] at h
  have hsum_miss : ∑ i ∈ Aᶜ, ∫ ω, stepDiff i ω ∂P ≤
      ((m - Optimization.batchHitCount J iStar : ℕ) : ℝ) *
        ((1 + β * α * c_miss) * ‖w - w'‖ +
          μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) := by
    have h := Finset.sum_le_sum hslot_miss
    rwa [Finset.sum_const, hAc_card, nsmul_eq_mul] at h
  have hr_le : Optimization.batchHitCount J iStar ≤ m := by
    rw [Optimization.batchHitCount_apply]
    exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin m)
  have hcast_sub : ((m - Optimization.batchHitCount J iStar : ℕ) : ℝ) =
      (m : ℝ) - (Optimization.batchHitCount J iStar : ℝ) := Nat.cast_sub hr_le
  have htot :
      (1 / (m : ℝ)) * ∑ i : Fin m, ∫ ω, stepDiff i ω ∂P ≤
        (1 / (m : ℝ)) *
          ((Optimization.batchHitCount J iStar : ℝ) *
            (‖w - w'‖ + 2 * α * L * gammaKd d K +
              μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) +
          ((m : ℝ) - (Optimization.batchHitCount J iStar : ℝ)) *
            ((1 + β * α * c_miss) * ‖w - w'‖ +
              μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2))) := by
    rw [hsum_part, ← hcast_sub]
    exact mul_le_mul_of_nonneg_left (add_le_add hsum_hit hsum_miss) (by positivity)
  refine hint_le.trans (htot.trans_eq ?_)
  field_simp
  ring

/-- **Mini-Batch ZoSS Growth Recursion (Lemma 4 — General Hit Count):**
for any fixed mini-batch map `J : Fin m → Fin n` (`1 ≤ m`) and datasets `S, S'` differing in one
entry `iStar` with hit multiplicity `r = Optimization.batchHitCount J iStar`, the single-step
expected norm difference is bounded by
`(1 + (((m : ℝ) - r) / m) β α Γ_K^d) ‖w - w'‖ + (2 r L α / m) Γ_K^d + μ_sm β α (3 + d)^{3/2}`. -/
theorem lemma4_minibatch_zoss_growth_recursion {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + (((m : ℝ) - (Optimization.batchHitCount J iStar : ℝ)) / (m : ℝ)) *
          β * α * gammaKd d K) * ‖w - w'‖ +
        (2 * (Optimization.batchHitCount J iStar : ℝ) * L * α / (m : ℝ)) * gammaKd d K +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) :=
  lemma4_minibatch_zoss_growth_recursion_aux hd hm hK hsmooth hL_nn hL hμ hα hdiff J
    hU_meas hUk_indep hU_law w w' fun i _ ↦
    (lemma2_zoss_growth_recursion_same hd hK (hsmooth (S (J i))) hμ hα
      (hUk_indep i) (hU_law i) w w').trans_eq (by rw [gammaKd_def]; ring)

/-- **Mini-Batch ZoSS Growth Recursion (Lemma 4 — Convex General Hit Count):**
under convexity of `f (·, z)` and stepsize condition `α * β ≤ 2`, non-hitting slots contract
with factor `1 + β α √((3 d - 1) / K)` instead of `1 + β α Γ_K^d`. -/
theorem lemma4_minibatch_zoss_growth_recursion_convex {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ}
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) (hαβ : α * β ≤ 2) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + (((m : ℝ) - (Optimization.batchHitCount J iStar : ℝ)) / (m : ℝ)) *
          β * α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) * ‖w - w'‖ +
        (2 * (Optimization.batchHitCount J iStar : ℝ) * L * α / (m : ℝ)) * gammaKd d K +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) :=
  lemma4_minibatch_zoss_growth_recursion_aux hd hm hK hsmooth hL_nn hL hμ hα hdiff J
    hU_meas hUk_indep hU_law w w' fun i _ ↦
    (lemma2_zoss_growth_recursion_same_convex hd hK (hconv (S (J i))) (hsmooth (S (J i)))
      hμ hα hαβ (hUk_indep i) (hU_law i) w w').trans_eq (by ring)

/-- **Mini-Batch ZoSS Growth Recursion (Lemma 4 — Same-Batch Branch):**
when `iStar ∉ Set.range J` (zero batch hits on the differing sample),
`E[‖W_{t+1} - W'_{t+1}‖] ≤ (1 + β α Γ_K^d) ‖w - w'‖ + μ_sm β α (3 + d)^{3/2}`. -/
theorem lemma4_minibatch_zoss_growth_recursion_same {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    (hJ_miss : iStar ∉ Set.range J) {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + β * α * gammaKd d K) * ‖w - w'‖ +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr0 : Optimization.batchHitCount J iStar = 0 := by
    rw [Optimization.batchHitCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ heq
    exact hJ_miss ⟨i, heq⟩
  have h := lemma4_minibatch_zoss_growth_recursion hd hm hK hsmooth hL_nn hL hμ hα hdiff J
    hU_meas hUk_indep hU_law w w'
  refine h.trans_eq ?_
  rw [hr0]
  simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul, zero_div, add_zero]
  rw [div_self hm0, one_mul]

/-- **Mini-Batch ZoSS Growth Recursion (Lemma 4 — Convex Same-Batch Branch):**
under convexity of `f (·, z)`, `α * β ≤ 2`, and `iStar ∉ Set.range J`,
`E[‖W_{t+1} - W'_{t+1}‖] ≤ (1 + β α √((3 d - 1) / K)) ‖w - w'‖ + μ_sm β α (3 + d)^{3/2}`. -/
theorem lemma4_minibatch_zoss_growth_recursion_same_convex {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ}
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) (hαβ : α * β ≤ 2) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    (hJ_miss : iStar ∉ Set.range J) {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + β * α * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) * ‖w - w'‖ +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hr0 : Optimization.batchHitCount J iStar = 0 := by
    rw [Optimization.batchHitCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro i _ heq
    exact hJ_miss ⟨i, heq⟩
  have h := lemma4_minibatch_zoss_growth_recursion_convex hd hm hK hconv hsmooth hL_nn hL hμ hα
    hαβ hdiff J hU_meas hUk_indep hU_law w w'
  refine h.trans_eq ?_
  rw [hr0]
  simp only [Nat.cast_zero, sub_zero, mul_zero, zero_mul, zero_div, add_zero]
  rw [div_self hm0, one_mul]

/-- **Mini-Batch ZoSS Growth Recursion (Lemma 4 — Without-Replacement Differing-Batch Branch):**
for an injective batch map `J : Fin m → Fin n` hitting `iStar` (`iStar ∈ Set.range J`),
the step error is bounded by
`(1 + ((m - 1) / m) β α Γ_K^d) ‖w - w'‖ + (2 L α / m) Γ_K^d + μ_sm β α (3 + d)^{3/2}`. -/
theorem lemma4_minibatch_zoss_growth_recursion_diff {Ω Z : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {d m n K : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hK : 1 ≤ K) {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm α : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) (hα : 0 ≤ α) {S S' : Fin n → Z} {iStar : Fin n}
    (hdiff : differInOneEntry S S' iStar) (J : Fin m → Fin n)
    (hJ_inj : Function.Injective J) (hJ_hit : iStar ∈ Set.range J)
    {U : Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : ∀ i : Fin m, ∀ k : Fin K, Measurable (U i k))
    (hUk_indep : ∀ i : Fin m, iIndepFun (fun (k : Fin K) ω ↦ U i k ω) P)
    (hU_law : ∀ i : Fin m, ∀ k : Fin K, HasLaw (U i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (w w' : EuclideanSpace ℝ (Fin d)) :
    ∫ ω, ‖zossMiniBatchStep f μ_sm α S J (fun i k ↦ U i k ω) w -
        zossMiniBatchStep f μ_sm α S' J (fun i k ↦ U i k ω) w'‖ ∂P ≤
      (1 + (((m - 1 : ℕ) : ℝ) / (m : ℝ)) * β * α * gammaKd d K) * ‖w - w'‖ +
        (2 * L * α / (m : ℝ)) * gammaKd d K +
        μ_sm * β * α * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
  have hr_le : Optimization.batchHitCount J iStar ≤ 1 :=
    Optimization.batchHitCount_le_one_of_injective hJ_inj iStar
  have hr_ge : 1 ≤ Optimization.batchHitCount J iStar := by
    obtain ⟨i₀, hi₀⟩ := hJ_hit
    rw [Optimization.batchHitCount_apply, Nat.succ_le_iff, Finset.card_pos]
    exact ⟨i₀, Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀⟩⟩
  have hr1 : Optimization.batchHitCount J iStar = 1 := le_antisymm hr_le hr_ge
  have h := lemma4_minibatch_zoss_growth_recursion hd hm hK hsmooth hL_nn hL hμ hα hdiff J
    hU_meas hUk_indep hU_law w w'
  refine h.trans_eq ?_
  rw [hr1, Nat.cast_one, Nat.cast_sub hm, Nat.cast_one]
  ring

end MiniBatchGrowthRecursion

/-! ### Section 3: Mini-Batch ZoSS Stability (Theorem 5) -/

section MiniBatchStability

private lemma measurableSet_eventDeltaZeroMiniBatch {Ω Batch : Type*}
    {mPast : MeasurableSpace Ω} (T t₀ m : ℕ) {n : ℕ} (coe : Batch → Fin m → Fin n)
    (iStar : Fin n) {J : ℕ → Ω → Batch}
    (hJ_le : ∀ s ∈ Finset.Icc 1 (min t₀ T), Measurable[mPast] (fun ω ↦ coe (J s ω))) :
    MeasurableSet[mPast] (eventDeltaZeroMiniBatch T t₀ m coe iStar J) := by
  have heq : eventDeltaZeroMiniBatch T t₀ m coe iStar J =
      ⋂ t ∈ Finset.Icc 1 (min t₀ T),
        (fun ω ↦ coe (J t ω)) ⁻¹' {σ : Fin m → Fin n | iStar ∉ Set.range σ} := by
    ext ω
    simp [eventDeltaZeroMiniBatch]
  rw [heq]
  exact MeasurableSet.biInter (Finset.Icc 1 (min t₀ T)).countable_toSet fun t ht ↦
    hJ_le t ht .of_discrete

private lemma uniformOfFinset_univ_isProbabilityMeasure {Batch : Type*} [Fintype Batch]
    [Nonempty Batch] [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch] :
    IsProbabilityMeasure (Measure.uniformOfFinset (Finset.univ : Finset Batch)) := by
  refine ⟨?_⟩
  rw [Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ]
  exact ENNReal.div_self (Nat.cast_ne_zero.2 Fintype.card_pos.ne')
    (ENNReal.natCast_ne_top (Fintype.card Batch))

private lemma integral_uniformOfFinset_univ_fintype {Batch : Type*} [Fintype Batch]
    [Nonempty Batch] [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch] (φ : Batch → ℝ) :
    ∫ b : Batch, φ b ∂(Measure.uniformOfFinset (Finset.univ : Finset Batch)) =
      (1 / ((Fintype.card Batch : ℕ) : ℝ)) * ∑ b : Batch, φ b := by
  have hprob := uniformOfFinset_univ_isProbabilityMeasure (Batch := Batch)
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [measureReal_def, Measure.uniformOfFinset_apply_singleton_of_mem (Finset.mem_univ b),
    Finset.card_univ, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul, one_div]

private lemma minibatch_zoss_stability_aux {Ω Batch : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {Z : Type*} {d m n K T t₀ : ℕ} (coe : Batch → Fin m → Fin n)
    (hm : 1 ≤ m) (hn : 1 ≤ n) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm c_miss : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (h_mean_hit : (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → Batch}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P)
    (hc_nn : 0 ≤ c_miss)
    (hstep_miss : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ b : Batch,
      ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      ∫ ω, ‖zossMiniBatchStep f μ_sm (α t) S (coe b) (fun i k ↦ U t i k ω) p.1 -
          zossMiniBatchStep f μ_sm (α t) S' (coe b) (fun i k ↦ U t i k ω) p.2‖ ∂P ≤
        (1 + (((m : ℝ) - (Optimization.batchHitCount (coe b) iStar : ℝ)) / (m : ℝ)) *
            β * α t * c_miss) * ‖p.1 - p.2‖ +
          (2 * (Optimization.batchHitCount (coe b) iStar : ℝ) * L * α t / (m : ℝ)) *
            gammaKd d K +
          μ_sm * β * α t * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
        ∂(P[|eventDeltaZeroMiniBatch T t₀ m coe iStar J]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * c_miss * (1 - 1 / (n : ℝ))) := by
  classical
  let E₀ : Set Ω := eventDeltaZeroMiniBatch T t₀ m coe iStar J
  let W : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ zossMiniBatchIterate f μ_sm α S w₀ (fun s ↦ coe (J s ω)) (fun s i k ↦ U s i k ω) t
  let W' : ℕ → Ω → EuclideanSpace ℝ (Fin d) :=
    fun t ω ↦ zossMiniBatchIterate f μ_sm α S' w₀ (fun s ↦ coe (J s ω))
      (fun s i k ↦ U s i k ω) t
  let R : ℕ → ℝ := fun j ↦ 1 + β * α j * c_miss * (1 - 1 / (n : ℝ))
  let C₀ : ℝ := (2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hβ_nn : 0 ≤ β := (hsmooth (S ⟨0, hn⟩)).nonneg
  have hγ_nn : 0 ≤ gammaKd d K := zero_le_one.trans (one_le_gammaKd d K)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  have h1n : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
  have hR_nn : ∀ j ∈ Finset.Icc (t₀ + 1) T, 0 ≤ R j := fun j hj ↦
    add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg hβ_nn (hα j hj)) hc_nn) h1n)
  have hrhs_nn : 0 ≤ C₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T, R j :=
    mul_nonneg hC₀_nn (Finset.sum_nonneg fun t ht ↦ mul_nonneg (hα t ht) (Finset.prod_nonneg
      fun j hj ↦ hR_nn j (Finset.Icc_subset_Icc_left (Nat.le_trans (Finset.mem_Icc.1 ht).1
        (Nat.le_succ t)) hj)))
  by_cases hPE₀ : P E₀ = 0
  · rw [ProbabilityTheory.cond, Measure.restrict_eq_zero.2 hPE₀, smul_zero, integral_zero_measure]
    exact hrhs_nn
  · have hf_cont : ∀ z : Z, Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ f x z :=
      fun z ↦ (hsmooth z).continuous
    have hW_int : ∀ t : ℕ, t ≤ T → Integrable (fun ω ↦ ‖W t ω - W' t ω‖) P := fun t ht ↦
      integrable_zossMiniBatchIterate_norm_sub hm hsmooth hL hμ α S S' w₀ w₀
        (fun s ω ↦ coe (J s ω)) U hJ_meas hU_meas t
        fun s hs i k ↦ hU_law s (Finset.Icc_subset_Icc_right ht hs) i k
    let stepRV : ℕ → Ω → (Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d)) :=
      fun s ω ↦ (coe (J s ω), fun i k ↦ U s i k ω)
    have hstep_meas : ∀ s : ℕ, Measurable (stepRV s) := fun s ↦
      (hJ_meas s).prodMk (measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 (hU_meas s i))
    let mStep : ℕ → MeasurableSpace Ω := fun s ↦ MeasurableSpace.comap (stepRV s) inferInstance
    have hmStep_le : ∀ s : ℕ, mStep s ≤ mΩ := fun s ↦ (hstep_meas s).comap_le
    let ℱ : ℕ → MeasurableSpace Ω := fun t ↦ ⨆ s ∈ (Finset.Icc 1 t : Set ℕ), mStep s
    have hℱ_le : ∀ t : ℕ, ℱ t ≤ mΩ := fun t ↦ iSup₂_le fun s _ ↦ hmStep_le s
    have hstep_self : ∀ s : ℕ, Measurable[mStep s] (stepRV s) :=
      fun _ ↦ measurable_iff_comap_le.2 le_rfl
    have hJ_ℱ : ∀ s t : ℕ, 1 ≤ s → s ≤ t → Measurable[ℱ t] (fun ω ↦ coe (J s ω)) :=
      fun s t h1 hst ↦ (measurable_fst.comp (hstep_self s)).mono
        (le_iSup₂_of_le s (Finset.mem_Icc.2 ⟨h1, hst⟩) le_rfl) le_rfl
    have hU_ℱ : ∀ s t : ℕ, 1 ≤ s → s ≤ t → ∀ i : Fin m, ∀ k : Fin K,
        Measurable[ℱ t] (U s i k) := fun s t h1 hst i k ↦
      have h1m : Measurable[mStep s] (fun ω ↦ (stepRV s ω).2 i k) :=
        (measurable_pi_apply k).comp
          ((measurable_pi_apply i).comp (measurable_snd.comp (hstep_self s)))
      h1m.mono (le_iSup₂_of_le s (Finset.mem_Icc.2 ⟨h1, hst⟩) le_rfl) le_rfl
    have hW_meas_ℱ : ∀ S₀ : Fin n → Z, ∀ t : ℕ, Measurable[ℱ t]
        (fun ω ↦ zossMiniBatchIterate f μ_sm α S₀ w₀ (fun s ↦ coe (J s ω))
          (fun s i k ↦ U s i k ω) t) := fun S₀ t ↦
      measurable_zossMiniBatchIterate_of_continuous_le coe hf_cont μ_sm α S₀ w₀ t
        (fun s hs ↦ hJ_ℱ s t (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2)
        (fun s hs i k ↦ hU_ℱ s t (Finset.mem_Icc.1 hs).1 (Finset.mem_Icc.1 hs).2 i k)
    have hE₀_ℱ : ∀ t : ℕ, t₀ ≤ t → MeasurableSet[ℱ t] E₀ := by
      intro t ht
      refine measurableSet_eventDeltaZeroMiniBatch T t₀ m coe iStar fun s hs ↦ ?_
      have hs_icc := Finset.mem_Icc.1 hs
      exact hJ_ℱ s t hs_icc.1 (le_trans hs_icc.2 (le_trans (min_le_left t₀ T) ht))
    have hindep_step : ∀ t : ℕ, @Indep Ω (mStep (t + 1)) (ℱ t) mΩ P := fun t ↦ by
      have hdisj : Disjoint ({t + 1} : Set ℕ) (Finset.Icc 1 t : Set ℕ) := by
        rw [Set.disjoint_left]; intro x hx1 hx2
        rw [Set.mem_singleton_iff] at hx1; rw [Finset.mem_coe, Finset.mem_Icc] at hx2; omega
      have hind := indep_iSup_of_disjoint hmStep_le hstep_indep.iIndep hdisj
      rwa [_root_.iSup_singleton] at hind
    let ν_B : Measure Batch := Measure.uniformOfFinset (Finset.univ : Finset Batch)
    have hν_B_prob : IsProbabilityMeasure ν_B := uniformOfFinset_univ_isProbabilityMeasure
    let x : ℕ → ℝ := fun t ↦ ∫ ω in E₀, ‖W t ω - W' t ω‖ ∂P
    have hrec_step : ∀ t ∈ Finset.Ico t₀ T,
        x (t + 1) ≤ R (t + 1) * x t + (α (t + 1) * C₀) * P.real E₀ := by
      intro t ht_ico
      have ht_bounds := Finset.mem_Ico.1 ht_ico
      have ht_mem : t + 1 ∈ Finset.Icc (t₀ + 1) T := Finset.mem_Icc.2 ⟨by omega, ht_bounds.2⟩
      have ht1_1T : t + 1 ∈ Finset.Icc 1 T := Finset.mem_Icc.2 ⟨by omega, ht_bounds.2⟩
      set s := t + 1
      let X : Ω → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) := fun ω ↦ (W t ω, W' t ω)
      let Y : Ω → (Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d)) := stepRV s
      have hY_meas : Measurable Y := hstep_meas s
      let Ψ : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          ((Fin m → Fin n) × (Fin m → Fin K → EuclideanSpace ℝ (Fin d))) → ℝ :=
        fun p ↦ ‖zossMiniBatchStep f μ_sm (α s) S p.2.1 p.2.2 p.1.1 -
          zossMiniBatchStep f μ_sm (α s) S' p.2.1 p.2.2 p.1.2‖
      have hΨ_cont : Continuous Ψ :=
        (((continuous_zossMiniBatchStep_prod f hf_cont μ_sm (α s) S).comp
          ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).sub
          ((continuous_zossMiniBatchStep_prod f hf_cont μ_sm (α s) S').comp
          ((continuous_snd.comp continuous_fst).prodMk continuous_snd))).norm
      have hW_next_eq : (fun ω ↦ ‖W (t + 1) ω - W' (t + 1) ω‖) = fun ω ↦ Ψ (X ω, Y ω) :=
        rfl
      have hce := TauCeti.Probability.condExp_comp_prodMk_ae_eq_integral_of_indep
        (hℱ_le t) ((hW_meas_ℱ S t).prodMk (hW_meas_ℱ S' t)) hY_meas (hindep_step t)
        hΨ_cont.stronglyMeasurable (hW_next_eq ▸ hW_int s (by omega))
      have hU_meas_s : Measurable (fun ω (i : Fin m) (k : Fin K) ↦ U s i k ω) :=
        measurable_pi_iff.2 fun i ↦ measurable_pi_iff.2 (hU_meas s i)
      have hY_indep := hJU_indep s ht_mem
      have hpoint_bound : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
          ∫ y, Ψ (p, y) ∂(P.map Y) ≤ R s * ‖p.1 - p.2‖ + α s * C₀ := by
        intro p
        have hmapY : P.map Y = (ν_B.map coe).prod
            (P.map (fun ω (i : Fin m) (k : Fin K) ↦ U s i k ω)) := by
          rw [(indepFun_iff_map_prod_eq_prod_map_map
            (hJ_meas s).aemeasurable hU_meas_s.aemeasurable).1 hY_indep,
            (hJ_law s ht_mem).map_eq]
        rw [hmapY]
        set ν_Us := P.map (fun ω (i : Fin m) (k : Fin K) ↦ U s i k ω)
        have hν_Us_prob : IsProbabilityMeasure ν_Us := ⟨by
          dsimp only [ν_Us]
          rw [Measure.map_apply hU_meas_s MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
        have hΨ_int : Integrable (fun y ↦ Ψ (p, y)) ((ν_B.map coe).prod ν_Us) := by
          have hcomp : Integrable (fun ω ↦ Ψ (p, (coe (J s ω), fun i k ↦ U s i k ω))) P := by
            have haesm : AEStronglyMeasurable
                (fun ω ↦ Ψ (p, (coe (J s ω), fun i k ↦ U s i k ω))) P :=
              (hΨ_cont.measurable.comp
                (measurable_const.prodMk (hstep_meas s))).aestronglyMeasurable
            have hu_sq : ∀ i : Fin m, ∀ k : Fin K, Integrable (fun ω ↦ ‖U s i k ω‖ ^ 2) P :=
              fun i k ↦ (hU_law s ht1_1T i k).integrable_fun_comp
                (ProbabilityTheory.integrable_norm_pow_stdGaussian 2)
            have hdom : Integrable (fun ω ↦
                ‖p.1 - p.2‖ + (2 * |α s| * (L / ((m : ℝ) * (K : ℝ)))) *
                  ∑ i : Fin m, ∑ k : Fin K, ‖U s i k ω‖ ^ 2) P :=
              (integrable_const ‖p.1 - p.2‖).add ((integrable_sum_univ P fun i ↦
                integrable_sum_univ P fun k ↦ hu_sq i k).const_mul _)
            refine hdom.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
            rw [Real.norm_of_nonneg (norm_nonneg _)]
            exact norm_zossMiniBatchStep_sub_le_of_lipschitz hm hL hμ (α s) S S' (coe (J s ω))
              p.1 p.2 (fun i k ↦ U s i k ω)
          have hΨ_aem : AEStronglyMeasurable (fun y ↦ Ψ (p, y)) ((ν_B.map coe).prod ν_Us) :=
            (hΨ_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
          rw [← hmapY] at hΨ_aem ⊢
          exact (integrable_map_measure hΨ_aem hY_meas.aemeasurable).2 hcomp
        rw [integral_prod _ hΨ_int]
        have hcoe_meas : AEMeasurable coe ν_B := Measurable.of_discrete.aemeasurable
        have hmap_aem : AEStronglyMeasurable
            (fun σ ↦ ∫ u, Ψ (p, (σ, u)) ∂ν_Us) (ν_B.map coe) :=
          Measurable.of_discrete.aestronglyMeasurable
        have hmap_eq :
            ∫ σ, (∫ u, Ψ (p, (σ, u)) ∂ν_Us) ∂(ν_B.map coe) =
              ∫ b : Batch, (∫ u, Ψ (p, (coe b, u)) ∂ν_Us) ∂ν_B :=
          integral_map hcoe_meas hmap_aem
        rw [hmap_eq, integral_uniformOfFinset_univ_fintype]
        have hb_bound : ∀ b : Batch,
            ∫ u, Ψ (p, (coe b, u)) ∂ν_Us ≤
              (1 + (((m : ℝ) - (Optimization.batchHitCount (coe b) iStar : ℝ)) / (m : ℝ)) *
                  β * α s * c_miss) * ‖p.1 - p.2‖ +
                (2 * (Optimization.batchHitCount (coe b) iStar : ℝ) * L * α s / (m : ℝ)) *
                  gammaKd d K +
                μ_sm * β * α s * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by
          intro b
          have hrew_aem : AEStronglyMeasurable
              (fun u : Fin m → Fin K → EuclideanSpace ℝ (Fin d) ↦ Ψ (p, (coe b, u))) ν_Us :=
            (hΨ_cont.comp (continuous_const.prodMk
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable
          have hrew :
              ∫ u, Ψ (p, (coe b, u)) ∂ν_Us =
                ∫ ω, ‖zossMiniBatchStep f μ_sm (α s) S (coe b) (fun i k ↦ U s i k ω) p.1 -
                  zossMiniBatchStep f μ_sm (α s) S' (coe b) (fun i k ↦ U s i k ω) p.2‖ ∂P :=
            integral_map hU_meas_s.aemeasurable hrew_aem
          rw [hrew]
          exact hstep_miss s ht_mem b p
        have hsum_le :
            (1 / ((Fintype.card Batch : ℕ) : ℝ)) * ∑ b : Batch, ∫ u, Ψ (p, (coe b, u)) ∂ν_Us ≤
              (1 / ((Fintype.card Batch : ℕ) : ℝ)) * ∑ b : Batch,
                ((1 + (((m : ℝ) - (Optimization.batchHitCount (coe b) iStar : ℝ)) / (m : ℝ)) *
                    β * α s * c_miss) * ‖p.1 - p.2‖ +
                  (2 * (Optimization.batchHitCount (coe b) iStar : ℝ) * L * α s / (m : ℝ)) *
                    gammaKd d K +
                  μ_sm * β * α s * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦ hb_bound b) (by positivity)
        refine hsum_le.trans_eq ?_
        set c₀ : ℝ := (1 + β * α s * c_miss) * ‖p.1 - p.2‖ +
          μ_sm * β * α s * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)
        set c₁ : ℝ := (2 * L * α s / (m : ℝ)) * gammaKd d K -
          (1 / (m : ℝ)) * β * α s * c_miss * ‖p.1 - p.2‖
        have hterm_eq : ∀ b : Batch,
            (1 + (((m : ℝ) - (Optimization.batchHitCount (coe b) iStar : ℝ)) / (m : ℝ)) *
                β * α s * c_miss) * ‖p.1 - p.2‖ +
              (2 * (Optimization.batchHitCount (coe b) iStar : ℝ) * L * α s / (m : ℝ)) *
                gammaKd d K +
              μ_sm * β * α s * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) =
            c₀ + (Optimization.batchHitCount (coe b) iStar : ℝ) * c₁ := fun b ↦ by
          dsimp only [c₀, c₁]; field_simp [hm0]; ring
        have hsum_fn :
            ∑ b : Batch,
              ((1 + (((m : ℝ) - (Optimization.batchHitCount (coe b) iStar : ℝ)) / (m : ℝ)) *
                  β * α s * c_miss) * ‖p.1 - p.2‖ +
                (2 * (Optimization.batchHitCount (coe b) iStar : ℝ) * L * α s / (m : ℝ)) *
                  gammaKd d K +
                μ_sm * β * α s * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) =
              ((Fintype.card Batch : ℕ) : ℝ) * c₀ +
                (∑ b : Batch, (Optimization.batchHitCount (coe b) iStar : ℝ)) * c₁ := by
          rw [Finset.sum_congr rfl (fun b _ ↦ hterm_eq b), Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul]
        have hcardB : ((Fintype.card Batch : ℕ) : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.2 Fintype.card_pos.ne'
        rw [hsum_fn, mul_add, ← mul_assoc, one_div_mul_cancel hcardB, one_mul, ← mul_assoc,
          h_mean_hit]
        dsimp only [c₀, c₁, R, C₀]
        field_simp [hm0, hn_pos.ne']
        ring
      have hce_ae : P[fun ω ↦ ‖W (t + 1) ω - W' (t + 1) ω‖ | ℱ t] ≤ᵐ[P]
          fun ω ↦ R s * ‖W t ω - W' t ω‖ + α s * C₀ := by
        refine hce.mono fun ω hω ↦ ?_
        rw [hW_next_eq, hω]
        exact hpoint_bound (X ω)
      have hce_int : Integrable (P[fun ω ↦ ‖W (t + 1) ω - W' (t + 1) ω‖ | ℱ t]) P :=
        integrable_condExp
      have hbound_int : Integrable (fun ω ↦ R s * ‖W t ω - W' t ω‖ + α s * C₀) P :=
        ((hW_int t (by omega)).const_mul (R s)).add (integrable_const (α s * C₀))
      have hmono := integral_mono_ae (hce_int.integrableOn (s := E₀))
        (hbound_int.integrableOn (s := E₀)) (ae_restrict_of_ae hce_ae)
      rwa [setIntegral_condExp (hℱ_le t) (hW_int s (by omega)) (hE₀_ℱ t ht_bounds.1),
        integral_add ((hW_int t (by omega)).const_mul (R s)).integrableOn
          (integrable_const (α s * C₀)).integrableOn,
        integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (P.real E₀)] at hmono
    have hx₀ : x t₀ = 0 := setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      have heq := zossMiniBatchIterate_eq_on_eventDeltaZeroMiniBatch coe f μ_sm α hdiff
        w₀ J U (le_of_eq (min_eq_left ht₀).symm) hω
      simp only [W, W', heq, sub_self, norm_zero]
    let a_step : ℕ → ℝ := fun j ↦ if hj : j ∈ Finset.Ico t₀ T then R (j + 1) else 0
    have ha_nn : ∀ j : ℕ, 0 ≤ a_step j := fun j ↦ by
      dsimp only [a_step]; by_cases hj : j ∈ Finset.Ico t₀ T
      · have hj1 := (Finset.mem_Ico.1 hj).1; rw [dite_eq_left hj]
        exact hR_nn (j + 1) (Finset.mem_Icc.2 ⟨by omega, (Finset.mem_Ico.1 hj).2⟩)
      · rw [dite_eq_right hj]
    have hx_rec : ∀ t ∈ Finset.Ico t₀ T,
        x (t + 1) ≤ a_step t * x t + (α (t + 1) * C₀) * P.real E₀ := fun t ht ↦ by
      dsimp only [a_step]; rw [dite_eq_left ht]; exact hrec_step t ht
    have hunroll := Optimization.unroll_linear_recurrence_Ico_zero ha_nn hx_rec ht₀ hx₀
    have hreindex :
        ∑ t ∈ Finset.Ico t₀ T, ((α (t + 1) * C₀) * P.real E₀) *
            ∏ j ∈ Finset.Ico (t + 1) T, a_step j =
          (C₀ * ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T, R j) *
            P.real E₀ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_bij (fun t _ ↦ t + 1)
        (fun t ht ↦ Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Finset.mem_Ico.1 ht).1,
          (Finset.mem_Ico.1 ht).2⟩)
        (fun _ _ _ _ h ↦ Nat.succ_inj.1 h)
        (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.2 ⟨Nat.le_sub_of_add_le'
          (by have h := (Finset.mem_Icc.1 hs).1; omega),
          lt_of_lt_of_le (Nat.sub_lt (by have h := (Finset.mem_Icc.1 hs).1; omega) zero_lt_one)
            (Finset.mem_Icc.1 hs).2⟩,
          Nat.sub_add_cancel (by have h := (Finset.mem_Icc.1 hs).1; omega)⟩)
        fun t ht ↦ ?_
      have hprod_eq : ∏ j ∈ Finset.Ico (t + 1) T, a_step j =
          ∏ j ∈ Finset.Icc ((t + 1) + 1) T, R j := by
        refine Finset.prod_bij (fun j _ ↦ j + 1)
          (fun j hj ↦ Finset.mem_Icc.2 ⟨Nat.succ_le_succ (Finset.mem_Ico.1 hj).1,
            (Finset.mem_Ico.1 hj).2⟩)
          (fun _ _ _ _ h ↦ Nat.succ_inj.1 h)
          (fun s hs ↦ ⟨s - 1, Finset.mem_Ico.2 ⟨Nat.le_sub_of_add_le'
            (by have h := (Finset.mem_Icc.1 hs).1; omega),
            lt_of_lt_of_le (Nat.sub_lt (by have h := (Finset.mem_Icc.1 hs).1; omega) zero_lt_one)
              (Finset.mem_Icc.1 hs).2⟩,
            Nat.sub_add_cancel (by have h := (Finset.mem_Icc.1 hs).1; omega)⟩)
          fun j hj ↦ ?_
        have hj_mem : j ∈ Finset.Ico t₀ T := Finset.mem_Ico.2
          ⟨le_trans (Finset.mem_Ico.1 ht).1 (le_trans (Nat.le_succ t) (Finset.mem_Ico.1 hj).1),
            (Finset.mem_Ico.1 hj).2⟩
        dsimp only [a_step]; rw [dite_eq_left hj_mem]
      rw [hprod_eq]; ring
    have hxT := hunroll.trans_eq hreindex
    have hPE₀_pos : 0 < P.real E₀ := ENNReal.toReal_pos hPE₀ (measure_ne_top P E₀)
    rw [ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv, ← measureReal_def,
      smul_eq_mul, inv_mul_le_iff₀ hPE₀_pos]
    exact hxT.trans_eq (mul_comm _ _)

/-- **Unified Mini-Batch ZoSS Conditional Stability Theorem (Theorem 5 / Eq. (61)):**
for any finite batch space `Batch` with uniform sampling, slot map `coe : Batch → Fin m → Fin n`
(`1 ≤ m`, `1 ≤ n`), and marginal slot-hit expectation `m / n` (satisfied identically by both
without-replacement embeddings `Fin m ↪ Fin n` and with-replacement tuples `Fin m → Fin n`),
conditional on `eventDeltaZeroMiniBatch T t₀ m coe iStar J` (`t₀ ≤ T`), the expected iterate
discrepancy satisfies the batch-size-independent bound
`((2 L/n) Γ_K^d + μ_sm β (3+d)^{3/2}) * ∑_{t=t₀+1}^T α_t ∏_{j=t+1}^T (1 + β α_j Γ_K^d (1-1/n))`. -/
theorem theorem5_minibatch_zoss_stability {Ω Batch : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {Z : Type*} {d m n K T t₀ : ℕ} (coe : Batch → Fin m → Fin n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (h_mean_hit : (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → Batch}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
        ∂(P[|eventDeltaZeroMiniBatch T t₀ m coe iStar J]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) :=
  minibatch_zoss_stability_aux coe hm hn ht₀ hsmooth hL_nn hL hμ hα hdiff h_mean_hit w₀
    hJ_meas hU_meas hstep_indep hJU_indep hJ_law hU_law (zero_le_one.trans (one_le_gammaKd d K))
    fun t ht b p ↦
      lemma4_minibatch_zoss_growth_recursion hd hm hK hsmooth hL_nn hL hμ (hα t ht) hdiff (coe b)
        (hU_meas t) (hUi_indep t ht) (fun i k ↦ hU_law t (Finset.Icc_subset_Icc_left (by omega) ht)
        i k) p.1 p.2

/-- **Unified Mini-Batch ZoSS Conditional Stability Theorem (Convex Case):**
under convexity of `f (·, z)` and stepsize condition `α t * β ≤ 2`, conditional on
`eventDeltaZeroMiniBatch T t₀ m coe iStar J`, the expected iterate discrepancy satisfies the
tighter batch-size-independent convex bound
`((2 L/n) Γ_K^d + μ_sm β (3+d)^{3/2}) * ∑_{t=t₀+1}^T α_t ∏_{j=t+1}^T (1 + β α_j √((3d-1)/K))`.
-/
theorem theorem5_minibatch_convex_zoss_stability {Ω Batch : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype Batch] [Nonempty Batch]
    [MeasurableSpace Batch] [DiscreteMeasurableSpace Batch]
    {Z : Type*} {d m n K T t₀ : ℕ} (coe : Batch → Fin m → Fin n)
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hconv : ∀ z : Z, ConvexOn ℝ Set.univ (fun w ↦ f w z))
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    (hαβ : ∀ t ∈ Finset.Icc (t₀ + 1) T, α t * β ≤ 2)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (h_mean_hit : (1 / ((Fintype.card Batch : ℕ) : ℝ)) *
      ∑ σ : Batch, (Optimization.batchHitCount (coe σ) iStar : ℝ) = (m : ℝ) / (n : ℝ))
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → Batch}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ coe (J t ω)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (coe (J t ω), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      IndepFun (fun ω ↦ coe (J t ω)) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (fun ω ↦ coe (J t ω))
        ((Measure.uniformOfFinset (Finset.univ : Finset Batch)).map coe) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ coe (J t ω)) (fun t i k ↦ U t i k ω) T‖
        ∂(P[|eventDeltaZeroMiniBatch T t₀ m coe iStar J]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)
  have hβ_nn : 0 ≤ β := (hsmooth (S ⟨0, hn⟩)).nonneg
  have hγ_nn : 0 ≤ gammaKd d K := zero_le_one.trans (one_le_gammaKd d K)
  have hC₀_nn : 0 ≤ (2 * L / (n : ℝ)) * gammaKd d K +
      μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2) := by positivity
  have h1n_nn : (0 : ℝ) ≤ 1 - 1 / (n : ℝ) :=
    sub_nonneg.2 (div_le_one_of_le₀ (Nat.one_le_cast.2 hn) hn_pos.le)
  have h1n_le1 : 1 - 1 / (n : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  have haux := minibatch_zoss_stability_aux coe hm hn ht₀ hsmooth hL_nn hL hμ hα hdiff h_mean_hit
    w₀ hJ_meas hU_meas hstep_indep hJU_indep hJ_law hU_law (Real.sqrt_nonneg _) fun t ht b p ↦
      lemma4_minibatch_zoss_growth_recursion_convex hd hm hK hconv hsmooth hL_nn hL hμ (hα t ht)
        (hαβ t ht) hdiff (coe b) (hU_meas t) (hUi_indep t ht)
        (fun i k ↦ hU_law t (Finset.Icc_subset_Icc_left (by omega) ht) i k) p.1 p.2
  refine haux.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t ht ↦
    mul_le_mul_of_nonneg_left (prod_Icc_le_prod_Icc (fun j hj ↦ ?_) (fun j hj ↦ ?_))
      (hα t ht)) hC₀_nn)
  · have hj_mem : j ∈ Finset.Icc (t₀ + 1) T :=
      Finset.Icc_subset_Icc_left (Nat.le_trans (Finset.mem_Icc.1 ht).1 (Nat.le_succ t)) hj
    exact add_nonneg zero_le_one (mul_nonneg (mul_nonneg (mul_nonneg hβ_nn (hα j hj_mem))
      (Real.sqrt_nonneg _)) h1n_nn)
  · have hj_mem : j ∈ Finset.Icc (t₀ + 1) T :=
      Finset.Icc_subset_Icc_left (Nat.le_trans (Finset.mem_Icc.1 ht).1 (Nat.le_succ t)) hj
    have hmul_nn : 0 ≤ β * α j * Real.sqrt ((3 * (d : ℝ) - 1) / (K : ℝ)) :=
      mul_nonneg (mul_nonneg hβ_nn (hα j hj_mem)) (Real.sqrt_nonneg _)
    linarith [mul_le_of_le_one_right hmul_nn h1n_le1]

/-- **Theorem 5 — Without-Replacement Mini-Batch ZoSS Stability (Eq. (61)):**
for without-replacement uniform mini-batch embeddings `coe = (⇑· : (Fin m ↪ Fin n) → Fin m → Fin n)`
(`1 ≤ m ≤ n`), conditional on `eventDeltaZeroMiniBatch T t₀ m (⇑·) iStar J`, the iterate
discrepancy bound is independent of mini-batch size `m`. -/
theorem theorem5_minibatch_withoutReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Type*} {d m n K T t₀ : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hmn : m ≤ n) (hK : 1 ≤ K) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → (Fin m ↪ Fin n)}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (fun ω ↦ (J t ω : Fin m → Fin n)))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun
      (fun t : ℕ ↦ fun ω ↦ ((J t ω : Fin m → Fin n), fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      IndepFun (fun ω ↦ (J t ω : Fin m → Fin n))
        (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (fun ω ↦ (J t ω : Fin m → Fin n))
        (@Measure.map _ _ ⊤ _ DFunLike.coe
          (@Measure.uniformOfFinset _ ⊤ (Finset.univ : Finset (Fin m ↪ Fin n)))) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ (J t ω : Fin m → Fin n))
          (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ (J t ω : Fin m → Fin n))
          (fun t i k ↦ U t i k ω) T‖
        ∂(P[|eventDeltaZeroMiniBatch T t₀ m DFunLike.coe iStar J]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) := by
  let _ : MeasurableSpace (Fin m ↪ Fin n) := ⊤
  have _ : DiscreteMeasurableSpace (Fin m ↪ Fin n) := ⟨fun _ ↦ trivial⟩
  have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
  have hn : 1 ≤ n := le_trans hm hmn
  have hmean : (1 / ((Fintype.card (Fin m ↪ Fin n) : ℕ) : ℝ)) *
      ∑ σ : Fin m ↪ Fin n, (Optimization.batchHitCount (σ : Fin m → Fin n) iStar : ℝ) =
      (m : ℝ) / (n : ℝ) := by
    let F : Finset (Fin m ↪ Fin n) := Finset.univ.filter fun σ : Fin m ↪ Fin n ↦ ∃ k, σ k = iStar
    have hhit_ind : ∀ σ : Fin m ↪ Fin n,
        Optimization.batchHitCount (σ : Fin m → Fin n) iStar = if σ ∈ F then 1 else 0 := by
      intro σ; split_ifs with hσ
      · obtain ⟨k₀, _, huniq⟩ := Optimization.unique_pos_of_mem_range_embedding σ
          (by simpa [F] using hσ)
        rw [Optimization.batchHitCount_apply]
        have hsing : Finset.univ.filter (fun k : Fin m ↦ σ k = iStar) = {k₀} := by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          exact ⟨fun h ↦ huniq k h, fun h ↦ h ▸ by
            obtain ⟨k₁, hk₁⟩ := (by simpa [F] using hσ : ∃ k, σ k = iStar)
            exact (huniq k₁ hk₁) ▸ hk₁⟩
        rw [hsing, Finset.card_singleton]
      · rw [Optimization.batchHitCount_apply, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun k _ hk ↦ hσ (Finset.mem_filter.2 ⟨Finset.mem_univ σ, k, hk⟩)
    have hsum : ∑ σ : Fin m ↪ Fin n, Optimization.batchHitCount (σ : Fin m → Fin n) iStar =
        F.card := by simp_rw [hhit_ind, ← Finset.card_filter]; congr 1; ext σ; simp
    have hcard_pos : 0 < Fintype.card (Fin m ↪ Fin n) := Fintype.card_pos
    rw [← Nat.cast_sum, hsum]
    have hcast : (F.card : ℝ) * (n : ℝ) = (m : ℝ) * (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
      exact_mod_cast Optimization.card_filter_mem_range_embedding m n iStar
    field_simp [Nat.cast_ne_zero.2 hcard_pos.ne', Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
    linarith [hcast]
  exact theorem5_minibatch_zoss_stability DFunLike.coe hd hm hn hK ht₀ hsmooth hL_nn hL hμ hα
    hdiff hmean w₀ hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law

/-- **Theorem 5 — With-Replacement Mini-Batch ZoSS Stability (Eq. (61)):**
for with-replacement uniform mini-batch tuples `J t : Ω → Fin m → Fin n` (`1 ≤ m`, `1 ≤ n`),
conditional on `eventDeltaZeroMiniBatch T t₀ m id iStar J`, the iterate discrepancy bound is
independent of mini-batch size `m`. -/
theorem theorem5_minibatch_withReplacement {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Type*} {d m n K T t₀ : ℕ}
    (hd : 1 ≤ d) (hm : 1 ≤ m) (hn : 1 ≤ n) (hK : 1 ≤ K) (ht₀ : t₀ ≤ T)
    {f : EuclideanSpace ℝ (Fin d) → Z → ℝ}
    {g : EuclideanSpace ℝ (Fin d) → Z → EuclideanSpace ℝ (Fin d)} {β L μ_sm : ℝ}
    (hsmooth : ∀ z : Z, TauCeti.HasLipschitzGrad β (fun w ↦ f w z) (fun w ↦ g w z))
    (hL_nn : 0 ≤ L)
    (hL : ∀ z : Z, ∀ w₁ w₂ : EuclideanSpace ℝ (Fin d), |f w₁ z - f w₂ z| ≤ L * ‖w₁ - w₂‖)
    (hμ : 0 < μ_sm) {α : ℕ → ℝ} (hα : ∀ t ∈ Finset.Icc (t₀ + 1) T, 0 ≤ α t)
    {S S' : Fin n → Z} {iStar : Fin n} (hdiff : differInOneEntry S S' iStar)
    (w₀ : EuclideanSpace ℝ (Fin d)) {J : ℕ → Ω → (Fin m → Fin n)}
    {U : ℕ → Fin m → Fin K → Ω → EuclideanSpace ℝ (Fin d)}
    (hJ_meas : ∀ t : ℕ, Measurable (J t))
    (hU_meas : ∀ t : ℕ, ∀ i : Fin m, ∀ k : Fin K, Measurable (U t i k))
    (hstep_indep : iIndepFun (fun t : ℕ ↦ fun ω ↦ (J t ω, fun i k ↦ U t i k ω)) P)
    (hJU_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      IndepFun (J t) (fun ω (i : Fin m) (k : Fin K) ↦ U t i k ω) P)
    (hUi_indep : ∀ t ∈ Finset.Icc (t₀ + 1) T, ∀ i : Fin m,
      iIndepFun (fun (k : Fin K) ω ↦ U t i k ω) P)
    (hJ_law : ∀ t ∈ Finset.Icc (t₀ + 1) T,
      HasLaw (J t) ((Measure.uniformOfFinset (Finset.univ : Finset (Fin m → Fin n))).map id) P)
    (hU_law : ∀ t ∈ Finset.Icc 1 T, ∀ i : Fin m, ∀ k : Fin K,
      HasLaw (U t i k) (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    ∫ ω, ‖zossMiniBatchIterate f μ_sm α S w₀ (fun t ↦ J t ω) (fun t i k ↦ U t i k ω) T -
        zossMiniBatchIterate f μ_sm α S' w₀ (fun t ↦ J t ω) (fun t i k ↦ U t i k ω) T‖
        ∂(P[|eventDeltaZeroMiniBatch T t₀ m id iStar J]) ≤
      ((2 * L / (n : ℝ)) * gammaKd d K + μ_sm * β * (3 + (d : ℝ)) ^ ((3 : ℝ) / 2)) *
        ∑ t ∈ Finset.Icc (t₀ + 1) T, α t * ∏ j ∈ Finset.Icc (t + 1) T,
          (1 + β * α j * gammaKd d K * (1 - 1 / (n : ℝ))) := by
  have : Nonempty (Fin m → Fin n) := ⟨fun _ ↦ ⟨0, hn⟩⟩
  have hmean : (1 / ((Fintype.card (Fin m → Fin n) : ℕ) : ℝ)) *
      ∑ σ : Fin m → Fin n, (Optimization.batchHitCount σ iStar : ℝ) = (m : ℝ) / (n : ℝ) := by
    have hcard : Fintype.card (Fin m → Fin n) = n * n ^ (m - 1) := by
      rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← Nat.pow_succ', Nat.succ_eq_add_one, Nat.sub_add_cancel hm]
    rw [← Nat.cast_sum, Optimization.sum_batchHitCount_finFun m n iStar, hcard, Nat.cast_mul,
      Nat.cast_mul]
    have hpow_ne : ((n ^ (m - 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (pow_ne_zero _ (by omega))
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  exact theorem5_minibatch_zoss_stability id hd hm hn hK ht₀ hsmooth hL_nn hL hμ hα
    hdiff hmean w₀ hJ_meas hU_meas hstep_indep hJU_indep hUi_indep hJ_law hU_law
end MiniBatchStability
end Papers.arxiv_2202_06880

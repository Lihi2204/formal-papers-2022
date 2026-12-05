module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yihan Zhang, Nir Weinberger, "Mean
   Estimation in High-Dimensional Binary Markov Gaussian Mixture Models", arXiv:2206.02455,
   https://arxiv.org/abs/2206.02455. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_02455.Spectral

import PaperLib.Probability.Concentration.GaussianQuadraticForm
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.SubGaussian
import TauCeti.Probability.Moments.Bernstein

/-!
# Flip Probability Upper Bounds for Mismatched and Known Mean Parameters

High-probability upper bounds for estimating the Markov flip probability `δ` from `n = 2 * m`
observations in the binary Markov Gaussian mixture model of *Mean Estimation in High-Dimensional
Binary Markov Gaussian Mixture Models* (`arXiv:2206.02455`):

1. **Mismatched-mean plug-in flip estimation**: concentration of `flipEstimator` around `δ`
   (`thm3_flip_estimation_error`, `thm3_flip_estimation_error_of_norm_le_two`,
   `thm3_flip_estimation_error_simplified`) and a counterexample
   (`not_thm3_tiny_pos_delta_unbounded_mean`) showing why `1 / (2 * m) ≤ δ ∨ δ = 0` or bounded
   `‖θsharp‖` is needed.
2. **Known-mean dimension-free flip estimation**: projection onto `‖θsharp‖⁻¹ • θsharp`
   (`gaussianMarkovMeasure_map_inner_unit`) and `O(log n / (‖θ‖^2 √n))` estimation with constant
   `18` (`cor4_flip_estimation_known_mean_oneDim`, `cor4_flip_estimation_known_mean`).

## Source correspondence

- `markov-estimation-arxiv.tex`:
  - Section 3, Theorem `\ref{thm: estimation error of delta for mismatched delta}` and Eq.
    `\eqref{eq: delta estimation error for joint estimation}`: `thm3_flip_estimation_error`,
    `thm3_flip_estimation_error_of_norm_le_two`, `thm3_flip_estimation_error_simplified`,
    `not_thm3_tiny_pos_delta_unbounded_mean`.
  - Section 3, Corollary `\ref{cor: estimation error of delta for mismatched delta known mean}`:
    `gaussianMarkovMeasure_map_inner_unit`, `cor4_flip_estimation_known_mean_oneDim`,
    `cor4_flip_estimation_known_mean`.

## Formalization Notes

In `arXiv:2206.02455v1`, Appendix D.1 (Eq. (88)–(90)) invokes `δ ≥ 1 / n` when absorbing the linear
Bernstein tail `(8 / (3 n)) log(2 / ε)` into `√(δ / n)`, without listing `δ ≥ 1 / n` (or `δ = 0`,
or bounded `‖θ_♯‖`) in Theorem `\ref{thm: estimation error of delta for mismatched delta}`. When
`0 < δ ≪ 1 / n` and `‖θ_*‖ = ‖θ_♯‖` is arbitrarily large, a single flip creates deviation `≈ 2 / n`
with probability `≈ m δ ≫ 8 / n` while Eq. (11)'s bound is strictly smaller
(`not_thm3_tiny_pos_delta_unbounded_mean`). Both sharp forms (`thm3_flip_estimation_error` and
`thm3_flip_estimation_error_of_norm_le_two`) are proved under standard Lean axioms.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Complex
open scoped ENNReal NNReal BigOperators InnerProductSpace Matrix.Norms.L2Operator

namespace Papers.arxiv_2206_02455

/-! ### 1. Algebraic Decomposition and Concentration of `flipEstimator` -/

section FlipConcentration

/-- Exact factor-of-`1/2` relation between `flipEstimator` error and `corrEstimator` error. -/
lemma abs_flipEstimator_sub_eq {d m : ℕ} (θsharp : EuclideanSpace ℝ (Fin d)) (δ : ℝ)
    (X : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) :
    |flipEstimator m θsharp X - δ| = (1 / 2) * |corrEstimator m θsharp X - markovCorr δ| := by
  have h : flipEstimator m θsharp X - δ = -(1 / 2) * (corrEstimator m θsharp X - markovCorr δ) := by
    rw [flipEstimator_def, markovCorr_def]; ring
  rw [h, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]

/-- Exact factor-of-`1/2` relation between `oneDimFlipEstimator` and `oneDimCorrEstimator` error. -/
lemma abs_oneDimFlipEstimator_sub_eq (m : ℕ) (t δ : ℝ) (U : Fin (2 * m) → ℝ) :
    |oneDimFlipEstimator m t U - δ| = (1 / 2) * |oneDimCorrEstimator m t U - markovCorr δ| := by
  have h : oneDimFlipEstimator m t U - δ =
      -(1 / 2) * (oneDimCorrEstimator m t U - markovCorr δ) := by
    rw [oneDimFlipEstimator_def, markovCorr_def]; ring
  rw [h, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2)]

private def evenOddEquiv (m : ℕ) : Fin m ⊕ Fin m ≃ Fin (2 * m) where
  toFun | Sum.inl i => ⟨2 * i.val, by omega⟩ | Sum.inr i => ⟨2 * i.val + 1, by omega⟩
  invFun j := if hj : j.val % 2 = 0 then Sum.inl ⟨j.val / 2, by omega⟩
    else Sum.inr ⟨j.val / 2, by omega⟩
  left_inv x := by
    rcases x with i | i
    · have h : (2 * i.val) % 2 = 0 := Nat.mul_mod_right 2 i.val
      simp only [h, dite_true, Sum.inl.injEq]; ext; dsimp; omega
    · have h : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [h, dite_false, Sum.inr.injEq]; ext; dsimp; omega
  right_inv j := by
    by_cases hj : j.val % 2 = 0 <;> simp only [hj, dite_true, dite_false] <;> ext <;> dsimp <;>
      omega

@[simp] private lemma evenOddEquiv_inl {m : ℕ} (i : Fin m) :
    evenOddEquiv m (Sum.inl i) = ⟨2 * i.val, by omega⟩ := rfl

@[simp] private lemma evenOddEquiv_inr {m : ℕ} (i : Fin m) :
    evenOddEquiv m (Sum.inr i) = ⟨2 * i.val + 1, by omega⟩ := rfl

private lemma dim_pos_of_ne_zero {d : ℕ} {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) : 1 ≤ d :=
  Nat.pos_of_ne_zero fun hd0 ↦ by subst hd0; exact hv (Subsingleton.elim _ _)

private lemma one_sub_eight_div_nonpos {m : ℕ} (hm : 1 ≤ m) (hm4 : ¬ 5 ≤ m) :
    1 - 8 / (2 * (m : ℝ)) ≤ 0 := by
  have hn_pos : (0 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hle : 2 * (m : ℝ) ≤ 8 := by exact_mod_cast (by omega : 2 * m ≤ 8)
  linarith [(one_le_div hn_pos).mpr hle]

private lemma one_div_le_sqrt_div {n d : ℝ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    1 / n ≤ Real.sqrt (d / n) := by
  have hn_pos : 0 < n := by linarith
  calc 1 / n ≤ 1 / Real.sqrt n := by
        rw [one_div_le_one_div hn_pos (Real.sqrt_pos.mpr hn_pos)]
        exact (Real.sqrt_le_sqrt (by nlinarith : n ≤ n ^ 2)).trans_eq (Real.sqrt_sq hn_pos.le)
    _ = Real.sqrt (1 / n) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ Real.sqrt (d / n) := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd hn_pos.le)

private lemma log_two_mul_gt_two_point_two {m : ℕ} (hm : 5 ≤ m) :
    (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := by
  have h10 : (10 : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : 10 ≤ 2 * m)
  have h2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have h5 : (1.609 : ℝ) < Real.log 5 := by linarith [(abs_sub_le_iff.mp Real.log_five_near_10).2]
  have hmul : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  exact (by linarith : (9 / 4 : ℝ) < Real.log 10).trans_le (Real.log_le_log (by positivity) h10)

private lemma log_ten_lt_two_point_four : Real.log (10 : ℝ) < 12 / 5 := by
  have h2 : Real.log 2 < 0.694 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have h5 : Real.log 5 < 1.610 := by linarith [(abs_sub_le_iff.mp Real.log_five_near_10).1]
  have hmul : Real.log (10 : ℝ) = Real.log 2 + Real.log 5 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  linarith

private noncomputable def signPairAvg (m : ℕ) (s : Fin (2 * m + 1) → Bool) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m,
    signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩)

private noncomputable def crossCorrTerm {d : ℕ} (m : ℕ) (θ θsharp : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) : ℝ :=
  (‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) * ∑ i : Fin m,
    (signVal (sz.1 ⟨2 * i.val + 2, by omega⟩) * ⟪θ, sz.2 ⟨2 * i.val, by omega⟩⟫_ℝ +
      signVal (sz.1 ⟨2 * i.val + 1, by omega⟩) * ⟪θ, sz.2 ⟨2 * i.val + 1, by omega⟩⟫_ℝ))

private noncomputable def noiseCorrTerm {d : ℕ} (m : ℕ) (θsharp : EuclideanSpace ℝ (Fin d))
    (Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) *
    ∑ i : Fin m, ⟪Z ⟨2 * i.val + 1, by omega⟩, Z ⟨2 * i.val, by omega⟩⟫_ℝ)

private lemma corrEstimator_gaussianMarkovSample_eq {d m : ℕ}
    (θ θsharp : EuclideanSpace ℝ (Fin d))
    (sz : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :
    corrEstimator m θsharp (gaussianMarkovSample θ sz) =
      (‖θ‖ ^ 2 / ‖θsharp‖ ^ 2) * signPairAvg m sz.1 +
        crossCorrTerm m θ θsharp sz + noiseCorrTerm m θsharp sz.2 := by
  simp only [corrEstimator_def, signPairAvg, crossCorrTerm, noiseCorrTerm]
  have hterm (i : Fin m) :
      ⟪gaussianMarkovSample θ sz ⟨2 * i.val + 1, by omega⟩,
          gaussianMarkovSample θ sz ⟨2 * i.val, by omega⟩⟫_ℝ =
        signVal (sz.1 ⟨2 * i.val + 2, by omega⟩) * signVal (sz.1 ⟨2 * i.val + 1, by omega⟩) *
            ‖θ‖ ^ 2 +
          (signVal (sz.1 ⟨2 * i.val + 2, by omega⟩) * ⟪θ, sz.2 ⟨2 * i.val, by omega⟩⟫_ℝ +
            signVal (sz.1 ⟨2 * i.val + 1, by omega⟩) * ⟪θ, sz.2 ⟨2 * i.val + 1, by omega⟩⟫_ℝ) +
          ⟪sz.2 ⟨2 * i.val + 1, by omega⟩, sz.2 ⟨2 * i.val, by omega⟩⟫_ℝ := by
    simp only [gaussianMarkovSample_apply, Fin.succ_mk, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    rw [real_inner_comm (sz.2 ⟨2 * i.val + 1, by omega⟩) θ]; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]; ring

private lemma abs_signPairAvg_le_one {m : ℕ} (s : Fin (2 * m + 1) → Bool) :
    |signPairAvg m s| ≤ 1 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [signPairAvg]
  · rw [signPairAvg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
    refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans_eq ?_
    simp only [abs_mul, abs_signVal, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_one]
    exact one_div_mul_cancel (Nat.cast_ne_zero.mpr hm.ne')

private lemma flipEstimator_error_decomp_le {d m : ℕ} {θ θsharp : EuclideanSpace ℝ (Fin d)}
    (hsharp : θsharp ≠ 0) (δ : ℝ)
    (sz : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :
    |flipEstimator m θsharp (gaussianMarkovSample θ sz) - δ| ≤
      (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) +
        (1 / 2) * |signPairAvg m sz.1 - markovCorr δ| +
        (1 / 2) * |crossCorrTerm m θ θsharp sz| +
        (1 / 2) * |noiseCorrTerm m θsharp sz.2| := by
  have hns : ‖θsharp‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hsharp)
  rw [abs_flipEstimator_sub_eq, corrEstimator_gaussianMarkovSample_eq]
  have hsplit : (‖θ‖ ^ 2 / ‖θsharp‖ ^ 2) * signPairAvg m sz.1 +
        crossCorrTerm m θ θsharp sz + noiseCorrTerm m θsharp sz.2 - markovCorr δ =
      ((‖θ‖ ^ 2 - ‖θsharp‖ ^ 2) / ‖θsharp‖ ^ 2) * signPairAvg m sz.1 +
        (signPairAvg m sz.1 - markovCorr δ) +
        crossCorrTerm m θ θsharp sz + noiseCorrTerm m θsharp sz.2 := by field_simp [hns]; ring
  rw [hsplit]
  have h1 : |((‖θ‖ ^ 2 - ‖θsharp‖ ^ 2) / ‖θsharp‖ ^ 2) * signPairAvg m sz.1| ≤
      |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos (norm_pos_iff.mpr hsharp))]
    exact mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (sq_nonneg _))
      (abs_signPairAvg_le_one sz.1)
  linarith [abs_add_le (((‖θ‖ ^ 2 - ‖θsharp‖ ^ 2) / ‖θsharp‖ ^ 2) * signPairAvg m sz.1 +
      (signPairAvg m sz.1 - markovCorr δ) + crossCorrTerm m θ θsharp sz)
      (noiseCorrTerm m θsharp sz.2),
    abs_add_le (((‖θ‖ ^ 2 - ‖θsharp‖ ^ 2) / ‖θsharp‖ ^ 2) * signPairAvg m sz.1 +
      (signPairAvg m sz.1 - markovCorr δ)) (crossCorrTerm m θ θsharp sz),
    abs_add_le (((‖θ‖ ^ 2 - ‖θsharp‖ ^ 2) / ‖θsharp‖ ^ 2) * signPairAvg m sz.1)
      (signPairAvg m sz.1 - markovCorr δ)]

private lemma signPair_markovPathFromInnovations {m : ℕ}
    (sf : Bool × (Fin (2 * m) → Bool)) (i : Fin m) :
    signVal (markovPathFromInnovations sf ⟨2 * i.val + 2, by omega⟩) *
        signVal (markovPathFromInnovations sf ⟨2 * i.val + 1, by omega⟩) =
      -signVal (sf.2 ⟨2 * i.val + 1, by omega⟩) := by
  let j : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
  change signVal (markovPathFromInnovations sf j.succ) *
    signVal (markovPathFromInnovations sf j.castSucc) = -signVal (sf.2 j)
  rw [markovPathFromInnovations_succ, signVal_xor]
  linear_combination
    (-signVal (sf.2 j)) * signVal_mul_self (markovPathFromInnovations sf j.castSucc)

private lemma boolBernoulli_true_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {true} = p := by
  let s₁ : Fin 2 → Bool := markovPathFromInnovations (false, fun _ : Fin 1 ↦ true)
  let s₂ : Fin 2 → Bool := markovPathFromInnovations (true, fun _ : Fin 1 ↦ true)
  have hs1 : (markovSignMeasure 1 p).real {s₁} = (1 / 2) * p := by
    rw [markovSignMeasure_real_singleton hp0 hp1, Fin.prod_univ_one]
    have h1 : s₁ (0 : Fin 1).succ = true := rfl
    have h0 : s₁ (0 : Fin 1).castSucc = false := rfl
    rw [h1, h0]; simp
  have hs2 : (markovSignMeasure 1 p).real {s₂} = (1 / 2) * p := by
    rw [markovSignMeasure_real_singleton hp0 hp1, Fin.prod_univ_one]
    have h1 : s₂ (0 : Fin 1).succ = false := rfl
    have h0 : s₂ (0 : Fin 1).castSucc = true := rfl
    rw [h1, h0]; simp
  have hne : s₁ ≠ s₂ := fun h ↦ by have := congrFun h 0; simp [s₁, s₂] at this
  have hpre : markovPathFromInnovations ⁻¹' ({s₁} ∪ {s₂}) =
      Set.univ ×ˢ Set.univ.pi (fun _ : Fin 1 ↦ ({true} : Set Bool)) := by
    ext ⟨b, f⟩
    simp only [Set.mem_preimage, Set.mem_union, Set.mem_singleton_iff,
      (markovPathFromInnovations_bijective 1).1.eq_iff, s₁, s₂, Prod.mk.injEq, Set.mem_prod,
      Set.mem_univ, true_and, Set.mem_univ_pi]
    refine ⟨?_, fun hf ↦ ?_⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) _ <;> rfl
    · have hfeq : f = fun _ ↦ true := funext hf
      cases b <;> simp [hfeq]
  have hunion : (markovSignMeasure 1 p).real ({s₁} ∪ {s₂}) = p := by
    rw [measureReal_union (Set.disjoint_singleton.mpr hne) (.of_discrete), hs1, hs2]; ring
  rw [markovSignMeasure_def,
    map_measureReal_apply (markovPathFromInnovations_measurable 1) (.of_discrete), hpre,
    markovInnovationMeasure_def, Measure.real, Measure.prod_prod, measure_univ, one_mul,
    Measure.pi_pi, Fin.prod_univ_one] at hunion
  exact hunion

private lemma boolBernoulli_false_real {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (boolBernoulli p).real {false} = 1 - p := by
  have hc : ({true} : Set Bool)ᶜ = {false} := by ext b; cases b <;> simp
  have h := probReal_compl_eq_one_sub (μ := boolBernoulli p) (s := {true}) (.of_discrete)
  rwa [hc, boolBernoulli_true_real hp0 hp1] at h

private lemma integral_centered_flip_zero {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∫ b : Bool, (-signVal b - markovCorr δ) ∂(boolBernoulli δ) = 0 := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, signVal_true, signVal_false, neg_neg,
    boolBernoulli_true_real h0 h1, boolBernoulli_false_real h0 h1, markovCorr_def]; ring

private lemma integral_centered_flip_sq {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    ∫ b : Bool, (-signVal b - markovCorr δ) ^ 2 ∂(boolBernoulli δ) = 4 * δ * (1 - δ) := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  simp only [smul_eq_mul, signVal_true, signVal_false, neg_neg,
    boolBernoulli_true_real h0 h1, boolBernoulli_false_real h0 h1, markovCorr_def]; ring

private lemma signPairAvg_bernstein_tail {m : ℕ} (hm : 5 ≤ m) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) :
    (markovSignMeasure (2 * m) δ).real
        {s | Real.sqrt (4 * δ * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) +
            (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) <
          (1 / 2) * |signPairAvg m s - markovCorr δ|} ≤
      2 / (2 * (m : ℝ)) := by
  set n : ℝ := 2 * (m : ℝ); set L : ℝ := Real.log n
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hL_pos : 0 < L := lt_trans (by norm_num) (log_two_mul_gt_two_point_two hm)
  set ε : ℝ := Real.sqrt (8 * (m : ℝ) * δ * L) + (4 / 3) * L
  let μf : Measure (Fin (2 * m) → Bool) := Measure.pi fun _ : Fin (2 * m) ↦ boolBernoulli δ
  let X : Fin m → (Fin (2 * m) → Bool) → ℝ :=
    fun i f ↦ -signVal (f ⟨2 * i.val + 1, by omega⟩) - markovCorr δ
  have hind : iIndepFun X μf := by
    have hinj : Function.Injective (fun i : Fin m ↦ (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m))) := by
      intro i₁ i₂ h; ext; have hv := congrArg Fin.val h; dsimp at hv; omega
    exact ((iIndepFun_pi (μ := fun _ : Fin (2 * m) ↦ boolBernoulli δ)
      fun _ ↦ measurable_id.aemeasurable).precomp hinj).comp
      (fun _ b ↦ -signVal b - markovCorr δ) (fun _ ↦ .of_discrete)
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin m)), μf[X i] = 0 := fun i _ ↦ by
    let idx : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
    have hid := integral_map (μ := μf) (Measurable.aemeasurable .of_discrete)
      (Measurable.aestronglyMeasurable .of_discrete)
      (f := fun b : Bool ↦ -signVal b - markovCorr δ) (φ := fun f ↦ f idx)
    rw [(measurePreserving_eval (fun _ : Fin (2 * m) ↦ boolBernoulli δ) idx).map_eq] at hid
    exact hid.symm.trans (integral_centered_flip_zero h0 h1)
  have hb : ∀ i ∈ (Finset.univ : Finset (Fin m)), ∀ᵐ f ∂μf, |X i f| ≤ 2 := fun i _ ↦
    ae_of_all _ fun f ↦ by
      dsimp [X]; cases f ⟨2 * i.val + 1, by omega⟩ <;>
        (rw [abs_le, markovCorr_def]; simp; constructor <;> linarith)
  have hv_eq : ∑ i : Fin m, ∫ f, X i f ^ 2 ∂μf = (m : ℝ) * (4 * δ * (1 - δ)) := by
    have hterm : ∀ i : Fin m, ∫ f, X i f ^ 2 ∂μf = 4 * δ * (1 - δ) := fun i ↦ by
      let idx : Fin (2 * m) := ⟨2 * i.val + 1, by omega⟩
      have hid := integral_map (μ := μf) (Measurable.aemeasurable .of_discrete)
        (Measurable.aestronglyMeasurable .of_discrete)
        (f := fun b : Bool ↦ (-signVal b - markovCorr δ) ^ 2) (φ := fun f ↦ f idx)
      rw [(measurePreserving_eval (fun _ : Fin (2 * m) ↦ boolBernoulli δ) idx).map_eq] at hid
      exact hid.symm.trans (integral_centered_flip_sq h0 h1)
    simp [hterm]
  have hbern := hind.measureReal_abs_sum_ge_le_of_abs_le (s := Finset.univ) (b := 2) (ε := ε)
    (fun _ _ ↦ Measurable.aemeasurable .of_discrete) hmean hb (by dsimp [ε]; positivity)
  have hmap_eq : (markovSignMeasure (2 * m) δ).real
        {s | Real.sqrt (4 * δ * L / n) + (4 / 3) * L / n <
          (1 / 2) * |signPairAvg m s - markovCorr δ|} ≤
      μf.real {f | ε ≤ |∑ i : Fin m, X i f|} := by
    rw [markovSignMeasure_def, map_measureReal_apply (markovPathFromInnovations_measurable _)
      (.of_discrete), markovInnovationMeasure_def]
    have hpre : markovPathFromInnovations ⁻¹'
        {s | Real.sqrt (4 * δ * L / n) + (4 / 3) * L / n <
          (1 / 2) * |signPairAvg m s - markovCorr δ|} ⊆
        Set.univ ×ˢ {f : Fin (2 * m) → Bool | ε ≤ |∑ i : Fin m, X i f|} := by
      rintro ⟨s₀, f⟩ hsf; refine ⟨trivial, ?_⟩
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hsf ⊢
      have hsum_eq : signPairAvg m (markovPathFromInnovations (s₀, f)) - markovCorr δ =
          (1 / (m : ℝ)) * ∑ i : Fin m, X i f := by
        simp only [signPairAvg, signPair_markovPathFromInnovations, X, Finset.sum_sub_distrib,
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hm_pos.ne']
      rw [hsum_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))] at hsf
      have hsq : Real.sqrt (8 * (m : ℝ) * δ * L) / n = Real.sqrt (4 * δ * L / n) := by
        rw [div_eq_iff hn_pos.ne']
        refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
        rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
        dsimp [n]; field_simp [hm_pos.ne']; ring
      have h1 : ε / n < |∑ i : Fin m, X i f| / n := by
        calc ε / n = Real.sqrt (4 * δ * L / n) + (4 / 3) * L / n := by dsimp [ε]; rw [add_div, hsq]
          _ < (1 / 2) * ((1 / (m : ℝ)) * |∑ i : Fin m, X i f|) := hsf
          _ = |∑ i : Fin m, X i f| / n := by dsimp [n]; field_simp [hm_pos.ne']
      exact ((div_lt_div_iff_of_pos_right hn_pos).mp h1).le
    refine (measureReal_mono hpre).trans_eq ?_
    rw [Measure.real, Measure.prod_prod, measure_univ, one_mul]; rfl
  refine hmap_eq.trans (hbern.trans ?_)
  set v : ℝ := ∑ i : Fin m, ∫ f, X i f ^ 2 ∂μf
  have hv_le : v ≤ 4 * (m : ℝ) * δ := by
    rw [hv_eq]; nlinarith [mul_nonneg (mul_nonneg hm_pos.le h0) h0]
  have hv_nonneg : 0 ≤ v := by
    rw [hv_eq]; exact mul_nonneg hm_pos.le (mul_nonneg (by positivity) (sub_nonneg.mpr h1))
  have hexp_le : -ε ^ 2 / (2 * (v + 2 * ε / 3)) ≤ -L := by
    rw [div_le_iff₀ (by positivity : 0 < 2 * (v + 2 * ε / 3))]
    have hsq_ε : ε ^ 2 = 8 * (m : ℝ) * δ * L +
        2 * Real.sqrt (8 * (m : ℝ) * δ * L) * ((4 / 3) * L) + (16 / 9) * L ^ 2 := by
      dsimp [ε]; nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 8 * (m : ℝ) * δ * L)]
    have hlin_ε : 2 * L * (4 * (m : ℝ) * δ + 2 * ε / 3) =
        8 * (m : ℝ) * δ * L + (4 / 3) * L * Real.sqrt (8 * (m : ℝ) * δ * L) +
          (16 / 9) * L ^ 2 := by dsimp [ε]; ring
    nlinarith [mul_nonneg (Real.sqrt_nonneg (8 * (m : ℝ) * δ * L)) hL_pos.le]
  calc 2 * Real.exp (-ε ^ 2 / (2 * (v + 2 * ε / 3)))
      ≤ 2 * Real.exp (-L) := by gcongr
    _ = 2 / n := by dsimp [L]; rw [Real.exp_neg, Real.exp_log hn_pos, div_eq_mul_inv]

private lemma signPairAvg_zero_flip_tail {m : ℕ} (hm : 1 ≤ m) :
    (markovSignMeasure (2 * m) 0).real
        {s | 0 < (1 / 2) * |signPairAvg m s - markovCorr 0|} = 0 := by
  rw [measureReal_eq_zero_iff, markovSignMeasure_def,
    Measure.map_apply (markovPathFromInnovations_measurable _) (.of_discrete)]
  have hsub : markovPathFromInnovations ⁻¹'
        {s | 0 < (1 / 2) * |signPairAvg m s - markovCorr 0|} ⊆
      ⋃ j : Fin (2 * m), {sf : Bool × (Fin (2 * m) → Bool) | sf.2 j = true} := by
    rintro ⟨s₀, f⟩ hsf; simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hsf
    by_contra hall; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, not_exists] at hall
    have hf_false : ∀ j : Fin (2 * m), f j = false := fun j ↦ by
      cases hfj : f j
      · rfl
      · exact absurd hfj (hall j)
    have havg : signPairAvg m (markovPathFromInnovations (s₀, f)) = 1 := by
      simp only [signPairAvg, signPair_markovPathFromInnovations, hf_false, signVal_false, neg_neg,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one]
      exact one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega))
    rw [havg, markovCorr_def] at hsf; norm_num at hsf
  refine measure_mono_null hsub (measure_iUnion_null fun j ↦ ?_)
  rw [markovInnovationMeasure_def]
  have heq : {sf : Bool × (Fin (2 * m) → Bool) | sf.2 j = true} =
      Set.univ ×ˢ (Function.eval j ⁻¹' ({true} : Set Bool)) := by ext ⟨a, f⟩; simp
  rw [heq, Measure.prod_prod, measure_univ, one_mul,
    (measurePreserving_eval (fun _ : Fin (2 * m) ↦ boolBernoulli 0) j).measure_preimage
      (measurableSet_singleton true).nullMeasurableSet]
  exact (measureReal_eq_zero_iff (μ := boolBernoulli 0) (s := {true})).mp
    (boolBernoulli_true_real le_rfl zero_le_one)

private lemma measurable_crossCorrTerm {d m : ℕ} (θ θsharp : EuclideanSpace ℝ (Fin d)) :
    Measurable (crossCorrTerm m θ θsharp) := by
  unfold crossCorrTerm
  refine Measurable.const_mul (Measurable.const_mul ?_ _) _
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  let Ω := (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))
  have hs1 : Measurable (fun sz : Ω ↦ signVal (sz.1 ⟨2 * i.val + 2, by omega⟩)) :=
    measurable_signVal.comp ((measurable_pi_apply _).comp measurable_fst)
  have hs2 : Measurable (fun sz : Ω ↦ signVal (sz.1 ⟨2 * i.val + 1, by omega⟩)) :=
    measurable_signVal.comp ((measurable_pi_apply _).comp measurable_fst)
  have hz1 : Measurable (fun sz : Ω ↦ ⟪θ, sz.2 ⟨2 * i.val, by omega⟩⟫_ℝ) :=
    (innerSL ℝ θ).continuous.measurable.comp ((measurable_pi_apply _).comp measurable_snd)
  have hz2 : Measurable (fun sz : Ω ↦ ⟪θ, sz.2 ⟨2 * i.val + 1, by omega⟩⟫_ℝ) :=
    (innerSL ℝ θ).continuous.measurable.comp ((measurable_pi_apply _).comp measurable_snd)
  exact (hs1.mul hz1).add (hs2.mul hz2)

private lemma crossCorrTerm_tail {d m : ℕ} (hm : 5 ≤ m)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0)
    (δ : ℝ) :
    (gaussianMarkovJointMeasure (2 * m) d δ).real
        {sz | (‖θ‖ / ‖θsharp‖ ^ 2) *
            Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) <
          (1 / 2) * |crossCorrTerm m θ θsharp sz|} ≤
      2 / (2 * (m : ℝ)) := by
  set n : ℝ := 2 * (m : ℝ); set L : ℝ := Real.log n
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hn_pos : 0 < n := by dsimp [n]; positivity
  have hL_pos : 0 < L := lt_trans (by norm_num) (log_two_mul_gt_two_point_two hm)
  have hns : 0 < ‖θsharp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsharp)
  by_cases hθ : θ = 0
  · subst hθ
    have hemp : {sz : (Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) |
        (‖(0 : EuclideanSpace ℝ (Fin d))‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n) <
          (1 / 2) * |crossCorrTerm m 0 θsharp sz|} = ∅ := by ext sz; simp [crossCorrTerm]
    rw [hemp, measureReal_empty]; positivity
  have hθ_pos : 0 < ‖θ‖ := norm_pos_iff.mpr hθ
  set q : ℝ := (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n)
  let E : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :=
    {sz | q < (1 / 2) * |crossCorrTerm m θ θsharp sz|}
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const
      (Measurable.const_mul (continuous_abs.measurable.comp (measurable_crossCorrTerm θ θsharp)) _)
  have hslice : ∀ s : Fin (2 * m + 1) → Bool,
      (stdGaussianNoiseMeasure (2 * m) d) (Prod.mk s ⁻¹' E) ≤ ENNReal.ofReal (2 / n) := by
    intro s
    let σ : Fin (2 * m) → ℝ := fun j ↦
      if hj : j.val % 2 = 0 then signVal (s ⟨j.val + 2, by omega⟩)
      else signVal (s ⟨j.val, by omega⟩)
    let Y : Fin (2 * m) → (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) → ℝ := fun j Z ↦ σ j * ⟪θ, Z j⟫_ℝ
    have hsum_eq : ∀ Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d),
        ∑ j : Fin (2 * m), Y j Z = ∑ i : Fin m,
          (signVal (s ⟨2 * i.val + 2, by omega⟩) * ⟪θ, Z ⟨2 * i.val, by omega⟩⟫_ℝ +
            signVal (s ⟨2 * i.val + 1, by omega⟩) * ⟪θ, Z ⟨2 * i.val + 1, by omega⟩⟫_ℝ) :=
      fun Z ↦ by
        rw [← Equiv.sum_comp (evenOddEquiv m), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [Y, σ, Nat.mul_mod_right 2 i.val]
    let c₀ : ℝ≥0 := (‖θ‖ ^ 2).toNNReal
    have hind : iIndepFun Y (stdGaussianNoiseMeasure (2 * m) d) := by
      rw [stdGaussianNoiseMeasure_def]
      exact (iIndepFun_pi (μ := fun _ : Fin (2 * m) ↦ stdGaussian (EuclideanSpace ℝ (Fin d)))
        fun _ ↦ measurable_id.aemeasurable).comp (fun j z ↦ σ j * ⟪θ, z⟫_ℝ)
        (fun j ↦ (continuous_const.mul (innerSL ℝ θ).continuous).measurable)
    have hsubG : ∀ j ∈ (Finset.univ : Finset (Fin (2 * m))),
        HasSubgaussianMGF (Y j) c₀ (stdGaussianNoiseMeasure (2 * m) d) := fun j _ ↦ by
      let Lj : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ (σ j • θ)
      have hL_norm : ‖Lj‖ = ‖θ‖ := by
        have hσ_abs : |σ j| = 1 := by dsimp [σ]; split_ifs <;> exact abs_signVal _
        rw [show ‖Lj‖ = ‖σ j • θ‖ from (InnerProductSpace.toDual ℝ _).norm_map _,
          norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hlaw : HasLaw (Y j) (gaussianReal 0 c₀) (stdGaussianNoiseMeasure (2 * m) d) := by
        have hmp := measurePreserving_eval
          (fun _ : Fin (2 * m) ↦ stdGaussian (EuclideanSpace ℝ (Fin d))) j
        rw [show Y j = Lj ∘ (fun Z ↦ Z j) by ext Z; simp [Y, Lj]]
        refine ⟨(Lj.continuous.measurable.comp (measurable_pi_apply j)).aemeasurable, ?_⟩
        rw [← Measure.map_map Lj.continuous.measurable (measurable_pi_apply j),
          stdGaussianNoiseMeasure_def, hmp.map_eq, IsGaussian.map_eq_gaussianReal Lj,
          integral_strongDual_stdGaussian, variance_dual_stdGaussian, hL_norm]
      exact ⟨fun t ↦ by
          have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := c₀) t
          rwa [← hlaw.map_eq, integrable_map_measure (by fun_prop) hlaw.aemeasurable] at hi,
        fun t ↦ by rw [mgf_gaussianReal hlaw t]; simp [c₀, Real.coe_toNNReal _ (sq_nonneg ‖θ‖)]⟩
    set τ : ℝ := ‖θ‖ * Real.sqrt (2 * n * L)
    have hup := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind hsubG (by positivity : 0 ≤ τ)
    have hlow := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun
      (hind.comp (fun _ ↦ Neg.neg) (fun _ ↦ measurable_neg))
      (fun j hj ↦ (hsubG j hj).neg) (by positivity : 0 ≤ τ)
    have hsub_set : Prod.mk s ⁻¹' E ⊆
        {Z | τ ≤ ∑ j : Fin (2 * m), Y j Z} ∪ {Z | τ ≤ ∑ j : Fin (2 * m), (-Y j) Z} := by
      intro Z hZ
      simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, crossCorrTerm, ← hsum_eq Z] at hZ
      have hscale : (1 / 2) * |(‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) * ∑ j : Fin (2 * m), Y j Z)| =
          |∑ j : Fin (2 * m), Y j Z| / (n * ‖θsharp‖ ^ 2) := by
        rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hns),
          abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
        dsimp [n]; field_simp [hm_pos.ne', hns.ne']
      have hq_eq : q = τ / (n * ‖θsharp‖ ^ 2) := by
        dsimp [q, τ]
        have hrad : Real.sqrt (2 * L / n) = Real.sqrt (2 * n * L) / n := by
          rw [eq_div_iff hn_pos.ne']
          refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
          rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hn_pos.ne']
        rw [hrad]; field_simp [hn_pos.ne', hns.ne']
      rw [hscale, hq_eq, div_lt_div_iff_of_pos_right (mul_pos hn_pos hns)] at hZ
      rcases le_abs.mp hZ.le with h1 | h2
      · exact Or.inl h1
      · exact Or.inr (by simpa [Pi.neg_apply, Finset.sum_neg_distrib] using h2)
    have hexp_eq : Real.exp (-τ ^ 2 / (2 * ↑(∑ _j : Fin (2 * m), c₀))) = 1 / n := by
      have hsum_c : (↑(∑ _j : Fin (2 * m), c₀) : ℝ) = n * ‖θ‖ ^ 2 := by
        simp [c₀, n, Real.coe_toNNReal _ (sq_nonneg ‖θ‖), mul_assoc]
      have hτ2 : τ ^ 2 = ‖θ‖ ^ 2 * (2 * n * L) := by
        dsimp [τ]; rw [mul_pow, Real.sq_sqrt (by positivity)]
      rw [hsum_c, show -τ ^ 2 / (2 * (n * ‖θ‖ ^ 2)) = -L by
        rw [hτ2]; field_simp [hn_pos.ne', hθ_pos.ne'], Real.exp_neg, Real.exp_log hn_pos, one_div]
    have hreal : (stdGaussianNoiseMeasure (2 * m) d).real (Prod.mk s ⁻¹' E) ≤ 2 / n :=
      ((measureReal_mono hsub_set).trans (measureReal_union_le _ _)).trans
        ((add_le_add hup hlow).trans_eq (by rw [hexp_eq]; ring))
    rw [← ofReal_measureReal (measure_ne_top _ _)]; exact ENNReal.ofReal_le_ofReal hreal
  have hprod : gaussianMarkovJointMeasure (2 * m) d δ E ≤ ENNReal.ofReal (2 / n) := by
    rw [gaussianMarkovJointMeasure_def, Measure.prod_apply hE_meas]
    exact (lintegral_mono hslice).trans_eq (by simp)
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hprod).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private noncomputable def pairNoiseCombo {d : ℕ} (m : ℕ) (εsign : ℝ)
    (Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin m × Fin d) :=
  WithLp.toLp 2 fun p : Fin m × Fin d ↦
    ((Z ⟨2 * p.1.val + 1, by omega⟩).ofLp p.2 +
      εsign * (Z ⟨2 * p.1.val, by omega⟩).ofLp p.2) / Real.sqrt 2

private lemma hasLaw_pairNoiseCombo {d m : ℕ} {εsign : ℝ} (hε : εsign ^ 2 = 1) :
    HasLaw (pairNoiseCombo (d := d) m εsign) (stdGaussian (EuclideanSpace ℝ (Fin m × Fin d)))
      (stdGaussianNoiseMeasure (2 * m) d) := by
  have hm_meas : Measurable (pairNoiseCombo (d := d) m εsign) := by
    refine (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun p ↦ ?_)
    have h1 : Measurable (fun Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d) ↦
        (Z ⟨2 * p.1.val + 1, by omega⟩).ofLp p.2) :=
      (EuclideanSpace.proj p.2).continuous.measurable.comp (measurable_pi_apply _)
    have h2 : Measurable (fun Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d) ↦
        (Z ⟨2 * p.1.val, by omega⟩).ofLp p.2) :=
      (EuclideanSpace.proj p.2).continuous.measurable.comp (measurable_pi_apply _)
    exact (h1.add (measurable_const.mul h2)).div_const (Real.sqrt 2)
  refine ⟨hm_meas.aemeasurable, Measure.ext_of_charFun ?_⟩
  ext t
  rw [charFun_stdGaussian, charFun_apply, integral_map hm_meas.aemeasurable (by fun_prop)]
  let u : Fin (2 * m) → EuclideanSpace ℝ (Fin d) := fun j ↦
    WithLp.toLp 2 fun a : Fin d ↦
      if hj : j.val % 2 = 0 then (εsign * t.ofLp (⟨j.val / 2, by omega⟩, a)) / Real.sqrt 2
      else t.ofLp (⟨j.val / 2, by omega⟩, a) / Real.sqrt 2
  have hu_inl : ∀ (i : Fin m) (a : Fin d),
      (u (evenOddEquiv m (Sum.inl i))).ofLp a = (εsign * t.ofLp (i, a)) / Real.sqrt 2 :=
    fun i a ↦ by
      have hev : (2 * i.val) % 2 = 0 := Nat.mul_mod_right 2 i.val
      have hd0 : (2 * i.val) / 2 = i.val := by omega
      simp [u, hev, hd0]
  have hu_inr : ∀ (i : Fin m) (a : Fin d),
      (u (evenOddEquiv m (Sum.inr i))).ofLp a = t.ofLp (i, a) / Real.sqrt 2 := fun i a ↦ by
    have hod : (2 * i.val + 1) % 2 ≠ 0 := by omega
    have hd1 : (2 * i.val + 1) / 2 = i.val := by omega
    simp [u, hd1]
  have hinner : ∀ Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d),
      ⟪pairNoiseCombo m εsign Z, t⟫_ℝ = ∑ j : Fin (2 * m), ⟪Z j, u j⟫_ℝ := fun Z ↦ by
    rw [PiLp.inner_apply, Fintype.sum_prod_type,
      ← Equiv.sum_comp (evenOddEquiv m), Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PiLp.inner_apply, PiLp.inner_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [pairNoiseCombo, RCLike.inner_apply, conj_trivial]
    rw [hu_inl, hu_inr, evenOddEquiv_inl, evenOddEquiv_inr]; ring
  have hnorm_u : ∑ j : Fin (2 * m), ‖u j‖ ^ 2 = ‖t‖ ^ 2 := by
    rw [← Equiv.sum_comp (evenOddEquiv m), Fintype.sum_sum_type, ← Finset.sum_add_distrib,
      EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [hu_inl, hu_inr, Real.norm_eq_abs, sq_abs]
    rw [div_pow, div_pow, Real.sq_sqrt zero_le_two, mul_pow, hε]; ring
  have hprod_pt : ∀ Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d),
      cexp (↑⟪pairNoiseCombo m εsign Z, t⟫_ℝ * I) =
        ∏ j : Fin (2 * m), cexp (↑⟪Z j, u j⟫_ℝ * I) := fun Z ↦ by
    rw [hinner Z, ofReal_sum, Finset.sum_mul, Complex.exp_sum]
  simp_rw [hprod_pt, stdGaussianNoiseMeasure_def]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (f := fun j z ↦ cexp (↑⟪z, u j⟫_ℝ * I))]
  have hfac : ∀ j : Fin (2 * m),
      (∫ z, cexp (↑⟪z, u j⟫_ℝ * I) ∂stdGaussian (EuclideanSpace ℝ (Fin d))) =
        cexp (-↑(‖u j‖ ^ 2) / 2) := fun j ↦ by rw [← charFun_apply, charFun_stdGaussian]; norm_cast
  simp_rw [hfac, ← Complex.exp_sum]
  congr 1
  rw [← Finset.sum_div, Finset.sum_neg_distrib, ← ofReal_sum, hnorm_u]
  push_cast; rfl

private lemma noiseCorrTerm_tail {d m : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d)
    {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0) :
    (stdGaussianNoiseMeasure (2 * m) d).real
        {Z | 3 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) *
            Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) <
          (1 / 2) * |noiseCorrTerm m θsharp Z|} ≤
      4 / (2 * (m : ℝ)) := by
  set n : ℝ := 2 * (m : ℝ); set L : ℝ := Real.log n
  have hm_ge5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hL_gt : (9 / 4 : ℝ) < L := log_two_mul_gt_two_point_two hm
  have hL_nonneg : 0 ≤ L := by linarith
  have hns : 0 < ‖θsharp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hsharp)
  let S : Matrix (Fin m × Fin d) (Fin m × Fin d) ℝ := 1
  have hS_tr : S.trace = (m : ℝ) * (d : ℝ) := by simp [S, Matrix.trace, Fintype.card_prod]
  have hS2_tr : (S * S).trace = (m : ℝ) * (d : ℝ) := by simp [S, Matrix.trace, Fintype.card_prod]
  have hS_op : ‖S‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp [S]
  have hquad_id : ∀ x : EuclideanSpace ℝ (Fin m × Fin d),
      ⟪x, S.toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 := fun x ↦ by simp [S]
  have hlaw_p := hasLaw_pairNoiseCombo (d := d) (m := m) (εsign := 1) (by norm_num)
  have hlaw_m := hasLaw_pairNoiseCombo (d := d) (m := m) (εsign := -1) (by norm_num)
  have ht1 := hlaw_p.measureReal_inner_toEuclideanLin_gt_stdGaussian_le Matrix.PosSemidef.one
    hL_nonneg
  have ht2 := hlaw_p.measureReal_inner_toEuclideanLin_lt_stdGaussian_le Matrix.PosSemidef.one
    hL_nonneg
  have ht3 := hlaw_m.measureReal_inner_toEuclideanLin_gt_stdGaussian_le Matrix.PosSemidef.one
    hL_nonneg
  have ht4 := hlaw_m.measureReal_inner_toEuclideanLin_lt_stdGaussian_le Matrix.PosSemidef.one
    hL_nonneg
  set B : ℝ := 2 * Real.sqrt ((m : ℝ) * (d : ℝ) * L) + 2 * L
  have hpol : ∀ Z : Fin (2 * m) → EuclideanSpace ℝ (Fin d),
      ∑ i : Fin m, ⟪Z ⟨2 * i.val + 1, by omega⟩, Z ⟨2 * i.val, by omega⟩⟫_ℝ =
        ((‖pairNoiseCombo m 1 Z‖ ^ 2 - (m : ℝ) * (d : ℝ)) -
          (‖pairNoiseCombo m (-1) Z‖ ^ 2 - (m : ℝ) * (d : ℝ))) / 2 := fun Z ↦ by
    have hdiff : ‖pairNoiseCombo m 1 Z‖ ^ 2 - ‖pairNoiseCombo m (-1) Z‖ ^ 2 =
        2 * ∑ i : Fin m, ⟪Z ⟨2 * i.val + 1, by omega⟩, Z ⟨2 * i.val, by omega⟩⟫_ℝ := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_sub_distrib,
        Fintype.sum_prod_type, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.inner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [pairNoiseCombo, Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
      rw [div_pow, div_pow, Real.sq_sqrt zero_le_two]; ring
    linarith
  have hB_le : B / (n * ‖θsharp‖ ^ 2) ≤ 3 * (L / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) := by
    have h1 : 2 * Real.sqrt ((m : ℝ) * (d : ℝ) * L) / n =
        Real.sqrt (2 * L) * Real.sqrt ((d : ℝ) / n) := by
      rw [div_eq_iff hn_pos.ne']
      refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      dsimp [n]; field_simp [hm_pos.ne']
    have hradL : Real.sqrt (2 * L) ≤ L := by rw [Real.sqrt_le_iff]; exact ⟨hL_nonneg, by nlinarith⟩
    have hn_le_sqrt : 1 / n ≤ Real.sqrt ((d : ℝ) / n) :=
      one_div_le_sqrt_div (by dsimp [n]; linarith) (by exact_mod_cast hd1)
    rw [show B / (n * ‖θsharp‖ ^ 2) =
      (2 * Real.sqrt ((m : ℝ) * (d : ℝ) * L) / n + 2 * L * (1 / n)) / ‖θsharp‖ ^ 2 by
      dsimp [B]; field_simp [hn_pos.ne', hns.ne'], h1]
    have hnum : Real.sqrt (2 * L) * Real.sqrt ((d : ℝ) / n) + 2 * L * (1 / n) ≤
        3 * L * Real.sqrt ((d : ℝ) / n) := by
      nlinarith [Real.sqrt_nonneg ((d : ℝ) / n), mul_le_mul_of_nonneg_left hn_le_sqrt hL_nonneg]
    exact (div_le_div_of_nonneg_right hnum hns.le).trans_eq (by ring)
  have hsub : {Z | 3 * (L / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) <
        (1 / 2) * |noiseCorrTerm m θsharp Z|} ⊆
      ({Z | S.trace + 2 * Real.sqrt ((S * S).trace * L) + 2 * ‖S‖ * L <
          ⟪pairNoiseCombo m 1 Z, S.toEuclideanLin (pairNoiseCombo m 1 Z)⟫_ℝ} ∪
        {Z | ⟪pairNoiseCombo m 1 Z, S.toEuclideanLin (pairNoiseCombo m 1 Z)⟫_ℝ <
          S.trace - 2 * Real.sqrt ((S * S).trace * L)}) ∪
      ({Z | S.trace + 2 * Real.sqrt ((S * S).trace * L) + 2 * ‖S‖ * L <
          ⟪pairNoiseCombo m (-1) Z, S.toEuclideanLin (pairNoiseCombo m (-1) Z)⟫_ℝ} ∪
        {Z | ⟪pairNoiseCombo m (-1) Z, S.toEuclideanLin (pairNoiseCombo m (-1) Z)⟫_ℝ <
          S.trace - 2 * Real.sqrt ((S * S).trace * L)}) := by
    intro Z hZ; by_contra hnot
    simp only [Set.mem_union, not_or, Set.mem_ofPred_eq, not_lt, hS_tr, hS2_tr, hquad_id] at hnot
    rcases hnot with ⟨⟨h1u, h1l⟩, ⟨h2u, h2l⟩⟩
    have hopL : 2 * ‖S‖ * L ≤ 2 * L := by nlinarith
    have habs1 : |‖pairNoiseCombo m 1 Z‖ ^ 2 - (m : ℝ) * (d : ℝ)| ≤ B :=
      abs_le.mpr ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
    have habs2 : |‖pairNoiseCombo m (-1) Z‖ ^ 2 - (m : ℝ) * (d : ℝ)| ≤ B :=
      abs_le.mpr ⟨by dsimp [B]; linarith, by dsimp [B]; linarith⟩
    have hsum_le : |∑ i : Fin m, ⟪Z ⟨2 * i.val + 1, by omega⟩, Z ⟨2 * i.val, by omega⟩⟫_ℝ| ≤ B := by
      rw [hpol Z, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2)]
      linarith [abs_sub (‖pairNoiseCombo m 1 Z‖ ^ 2 - (m : ℝ) * (d : ℝ))
        (‖pairNoiseCombo m (-1) Z‖ ^ 2 - (m : ℝ) * (d : ℝ))]
    have hnoise_le : (1 / 2) * |noiseCorrTerm m θsharp Z| ≤ B / (n * ‖θsharp‖ ^ 2) := by
      simp only [noiseCorrTerm]
      rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hns),
        abs_of_pos (by positivity : (0 : ℝ) < 1 / (m : ℝ))]
      calc (1 / 2) * ((‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) *
              |∑ i : Fin m, ⟪Z ⟨2 * i.val + 1, by omega⟩, Z ⟨2 * i.val, by omega⟩⟫_ℝ|))
          ≤ (1 / 2) * ((‖θsharp‖ ^ 2)⁻¹ * ((1 / (m : ℝ)) * B)) := by gcongr
        _ = B / (n * ‖θsharp‖ ^ 2) := by dsimp [n]; field_simp [hm_pos.ne', hns.ne']
    simp only [Set.mem_ofPred_eq] at hZ; linarith
  have hexp : Real.exp (-L) = 1 / n := by
    dsimp [L]; rw [Real.exp_neg, Real.exp_log hn_pos, one_div]
  exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))).trans
    ((add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)).trans_eq (by rw [hexp]; ring))

private lemma cross_term_absorb_le {d m : ℕ} (hm : 5 ≤ m) (hd1 : 1 ≤ d)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0) :
    (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) ≤
      (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) +
        3 * Real.log (2 * (m : ℝ)) * (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
        (4 / 3) * Real.log (2 * (m : ℝ)) * (1 / ‖θsharp‖ ^ 2) *
          Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) := by
  set n : ℝ := 2 * (m : ℝ); set L : ℝ := Real.log n
  have hm_ge5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : 0 < n := by dsimp [n]; linarith
  have hL_gt : (9 / 4 : ℝ) < L := log_two_mul_gt_two_point_two hm
  have hs_pos : 0 < ‖θsharp‖ := norm_pos_iff.mpr hsharp
  have hns : 0 < ‖θsharp‖ ^ 2 := sq_pos_of_pos hs_pos
  have hbias_nonneg : 0 ≤ (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) := by positivity
  by_cases hle : ‖θ‖ ≤ 2 * ‖θsharp‖
  · have hrad : Real.sqrt (2 * L / n) = Real.sqrt (2 * L) * Real.sqrt (1 / n) := by
      rw [show 2 * L / n = (2 * L) * (1 / n) by ring, Real.sqrt_mul (by positivity)]
    have h2L : 2 * Real.sqrt (2 * L) ≤ 3 * L :=
      (sq_le_sq₀ (by positivity) (by positivity)).mp
        (by rw [mul_pow, Real.sq_sqrt (by positivity)]; nlinarith)
    have hmain : (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n) ≤
        3 * L * (1 / ‖θsharp‖) * Real.sqrt (1 / n) := by
      calc (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n)
          ≤ (2 * ‖θsharp‖ / ‖θsharp‖ ^ 2) * (Real.sqrt (2 * L) * Real.sqrt (1 / n)) := by
            rw [hrad]
            exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hns.le) (by positivity)
        _ = (2 * Real.sqrt (2 * L)) * (1 / ‖θsharp‖) * Real.sqrt (1 / n) := by
            field_simp [hs_pos.ne']
        _ ≤ (3 * L) * (1 / ‖θsharp‖) * Real.sqrt (1 / n) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2L (by positivity)) (by positivity)
    linarith [show 0 ≤ (4 / 3) * L * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) by positivity]
  · push Not at hle
    set x : ℝ := ‖θ‖ / ‖θsharp‖; set y : ℝ := (1 / ‖θsharp‖) * Real.sqrt (2 * L / n)
    have hxy : x * y = (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n) := by
      dsimp [x, y]; field_simp [hs_pos.ne']
    have hamgm : x * y ≤ (3 / 8) * x ^ 2 + (2 / 3) * y ^ 2 := by
      nlinarith [sq_nonneg (x - (4 / 3) * y)]
    have hx2 : (3 / 8) * x ^ 2 ≤ (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) := by
      have hdiff : (3 / 4) * ‖θ‖ ^ 2 ≤ |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| :=
        (by nlinarith : (3 / 4) * ‖θ‖ ^ 2 ≤ ‖θ‖ ^ 2 - ‖θsharp‖ ^ 2).trans (le_abs_self _)
      calc (3 / 8) * x ^ 2 = (1 / 2) * (((3 / 4) * ‖θ‖ ^ 2) / ‖θsharp‖ ^ 2) := by
            dsimp [x]; field_simp [hs_pos.ne']; ring
        _ ≤ (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff hns.le) (by positivity)
    have hn_le_sqrt : 1 / n ≤ Real.sqrt ((d : ℝ) / n) :=
      one_div_le_sqrt_div (by dsimp [n]; linarith) (by exact_mod_cast hd1)
    have hy2 : (2 / 3) * y ^ 2 ≤ (4 / 3) * L * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) := by
      have hy_sq : y ^ 2 = (1 / ‖θsharp‖ ^ 2) * (2 * L / n) := by
        dsimp [y]; rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
      calc (2 / 3) * y ^ 2 = (4 / 3) * L * (1 / ‖θsharp‖ ^ 2) * (1 / n) := by rw [hy_sq]; ring
        _ ≤ (4 / 3) * L * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) :=
            mul_le_mul_of_nonneg_left hn_le_sqrt (by positivity)
    linarith [show 0 ≤ 3 * L * (1 / ‖θsharp‖) * Real.sqrt (1 / n) by positivity]

private lemma flipEstimator_union_bound {d m : ℕ} (hm : 5 ≤ m)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0)
    {δ B1 R : ℝ}
    (hB1 : (markovSignMeasure (2 * m) δ).real
      {s | B1 < (1 / 2) * |signPairAvg m s - markovCorr δ|} ≤ 2 / (2 * (m : ℝ)))
    (hR : (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) + B1 +
        (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) +
        3 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) *
          Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) ≤ R) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) d δ θ).real {X | |flipEstimator m θsharp X - δ| ≤ R} := by
  have hd1 : 1 ≤ d := dim_pos_of_ne_zero hsharp
  set n : ℝ := 2 * (m : ℝ); set L : ℝ := Real.log n
  let T : Set (Fin (2 * m) → EuclideanSpace ℝ (Fin d)) := {X | |flipEstimator m θsharp X - δ| ≤ R}
  have hT_meas : MeasurableSet T :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_flipEstimator θsharp).sub measurable_const))
      measurable_const
  rw [gaussianMarkovMeasure_def, map_measureReal_apply (measurable_gaussianMarkovSample θ) hT_meas]
  let E1 : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :=
    {s | B1 < (1 / 2) * |signPairAvg m s - markovCorr δ|} ×ˢ Set.univ
  let E2 : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :=
    {sz | (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * L / n) < (1 / 2) * |crossCorrTerm m θ θsharp sz|}
  let E3 : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin d))) :=
    Set.univ ×ˢ {Z | 3 * (L / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) <
      (1 / 2) * |noiseCorrTerm m θsharp Z|}
  have hcompl_sub : (gaussianMarkovSample θ ⁻¹' T)ᶜ ⊆ (E1 ∪ E2) ∪ E3 := by
    intro sz hsz; by_contra hnot
    simp only [Set.mem_union, not_or, E1, E2, E3, Set.mem_prod, Set.mem_univ, and_true, true_and,
      Set.mem_ofPred_eq, not_lt] at hnot
    rcases hnot with ⟨⟨h1, h2⟩, h3⟩
    have hdec := flipEstimator_error_decomp_le (θ := θ) hsharp δ sz
    exact hsz (by linarith : |flipEstimator m θsharp (gaussianMarkovSample θ sz) - δ| ≤ R)
  have hE1 : (gaussianMarkovJointMeasure (2 * m) d δ).real E1 ≤ 2 / n := by
    have heq : (gaussianMarkovJointMeasure (2 * m) d δ).real E1 =
        (markovSignMeasure (2 * m) δ).real
          {s | B1 < (1 / 2) * |signPairAvg m s - markovCorr δ|} := by
      rw [gaussianMarkovJointMeasure_def, Measure.real, Measure.prod_prod, measure_univ, mul_one]
      rfl
    exact heq.trans_le hB1
  have hE2 := crossCorrTerm_tail hm θ hsharp δ
  have hE3 : (gaussianMarkovJointMeasure (2 * m) d δ).real E3 ≤ 4 / n := by
    have heq : (gaussianMarkovJointMeasure (2 * m) d δ).real E3 =
        (stdGaussianNoiseMeasure (2 * m) d).real
          {Z | 3 * (L / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / n) <
            (1 / 2) * |noiseCorrTerm m θsharp Z|} := by
      rw [gaussianMarkovJointMeasure_def, Measure.real, Measure.prod_prod, measure_univ, one_mul]
      rfl
    exact heq.trans_le (noiseCorrTerm_tail hm hd1 hsharp)
  have hbad : (gaussianMarkovJointMeasure (2 * m) d δ).real (gaussianMarkovSample θ ⁻¹' T)ᶜ ≤
      8 / n :=
    ((measureReal_mono (μ := gaussianMarkovJointMeasure (2 * m) d δ) hcompl_sub).trans
      ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))).trans
      ((add_le_add (add_le_add hE1 hE2) hE3).trans_eq (by ring))
  have hprob := probReal_compl_eq_one_sub (μ := gaussianMarkovJointMeasure (2 * m) d δ)
    (hT_meas.preimage (measurable_gaussianMarkovSample θ))
  linarith

private lemma sqrt_four_mul_log_le {m : ℕ} (hm : 5 ≤ m) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    Real.sqrt (4 * δ * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) ≤
      2 * Real.log (2 * (m : ℝ)) * Real.sqrt (δ / (2 * (m : ℝ))) := by
  have hm_ge5 : (5 : ℝ) ≤ m := by exact_mod_cast hm
  have hn_pos : (0 : ℝ) < 2 * (m : ℝ) := by linarith
  have hL_gt : (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := log_two_mul_gt_two_point_two hm
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
  have hmul := mul_le_mul_of_nonneg_right
    (by nlinarith : Real.log (2 * (m : ℝ)) ≤ Real.log (2 * (m : ℝ)) ^ 2) (div_nonneg hδ0 hn_pos.le)
  linarith [show 4 * δ * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
    4 * (Real.log (2 * (m : ℝ)) * (δ / (2 * (m : ℝ)))) by ring,
    show (2 * Real.log (2 * (m : ℝ))) ^ 2 * (δ / (2 * (m : ℝ))) =
    4 * (Real.log (2 * (m : ℝ)) ^ 2 * (δ / (2 * (m : ℝ)))) by ring]

private lemma thm3_combine_rhs {d m : ℕ} (hm5 : 5 ≤ m) (θ : EuclideanSpace ℝ (Fin d))
    {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0) {δ B1 : ℝ}
    (hB1_le : B1 ≤ 16 * Real.log (2 * (m : ℝ)) * Real.sqrt (δ / (2 * (m : ℝ))) +
      13 * Real.log (2 * (m : ℝ)) * ((1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))))) :
    (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) + B1 +
        (‖θ‖ / ‖θsharp‖ ^ 2) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) +
        3 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) ≤
      |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 +
        16 * Real.log (2 * (m : ℝ)) *
          (Real.sqrt (δ / (2 * (m : ℝ))) + (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
            (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ)))) := by
  have hd1 : 1 ≤ d := dim_pos_of_ne_zero hsharp
  have hL_gt : (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := log_two_mul_gt_two_point_two hm5
  have habs := cross_term_absorb_le hm5 hd1 θ hsharp
  linarith [show 0 ≤ Real.log (2 * (m : ℝ)) *
      ((1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ)))) by positivity,
    show 0 ≤ (1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2) by positivity,
    show |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 =
      2 * ((1 / 2) * (|‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2)) by ring,
    show 3 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) =
      3 * (Real.log (2 * (m : ℝ)) * ((1 / ‖θsharp‖ ^ 2) *
        Real.sqrt ((d : ℝ) / (2 * (m : ℝ))))) by ring]

/-- High-probability error bound for the plug-in flip probability estimator `flipEstimator` under a
mismatched mean `θsharp ≠ 0`, when `1 / (2 * m) ≤ δ ∨ δ = 0`. Notice that the bound holds for all
ambient dimensions `d` (generalizing the `d ≤ 2 * m` regime of interest). -/
theorem thm3_flip_estimation_error {d m : ℕ} (hm : 1 ≤ m)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hδ_regime : 1 / (2 * (m : ℝ)) ≤ δ ∨ δ = 0) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) d δ θ).real
        {X | |flipEstimator m θsharp X - δ| ≤
          |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 +
            16 * Real.log (2 * (m : ℝ)) *
              (Real.sqrt (δ / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))))} := by
  by_cases hm5 : 5 ≤ m; swap
  · exact (one_sub_eight_div_nonpos hm hm5).trans measureReal_nonneg
  have hL_gt : (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := log_two_mul_gt_two_point_two hm5
  rcases hδ_regime with hδ_ge | rfl
  · refine flipEstimator_union_bound hm5 θ hsharp (signPairAvg_bernstein_tail hm5 hδ0 hδ1)
      (thm3_combine_rhs hm5 θ hsharp ?_)
    have h1 := sqrt_four_mul_log_le hm5 hδ0
    have hn_le : 1 / (2 * (m : ℝ)) ≤ Real.sqrt (δ / (2 * (m : ℝ))) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))]
      refine Real.sqrt_le_sqrt ?_
      have hmul := mul_le_mul_of_nonneg_right hδ_ge (by positivity : 0 ≤ 1 / (2 * (m : ℝ)))
      linarith [show (1 / (2 * (m : ℝ))) ^ 2 = (1 / (2 * (m : ℝ))) * (1 / (2 * (m : ℝ))) by ring,
        show δ * (1 / (2 * (m : ℝ))) = δ / (2 * (m : ℝ)) by ring]
    have h2 : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) ≤
        (4 / 3) * Real.log (2 * (m : ℝ)) * Real.sqrt (δ / (2 * (m : ℝ))) :=
      (by ring : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
        (4 / 3) * Real.log (2 * (m : ℝ)) * (1 / (2 * (m : ℝ)))).trans_le
        (mul_le_mul_of_nonneg_left hn_le (by positivity))
    linarith [show 0 ≤ Real.log (2 * (m : ℝ)) * Real.sqrt (δ / (2 * (m : ℝ))) by positivity,
      show 0 ≤ Real.log (2 * (m : ℝ)) *
        ((1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ)))) by positivity]
  · refine flipEstimator_union_bound hm5 θ hsharp (B1 := 0)
      (by rw [signPairAvg_zero_flip_tail hm]; positivity)
      (thm3_combine_rhs hm5 θ hsharp (by positivity))

/-- High-probability error bound for `flipEstimator` under a mismatched mean satisfying
`‖θsharp‖ ≤ 2`, valid unconditionally for **all** `δ ∈ [0, 1]`. -/
theorem thm3_flip_estimation_error_of_norm_le_two {d m : ℕ} (hm : 1 ≤ m)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0)
    (hnorm : ‖θsharp‖ ≤ 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) d δ θ).real
        {X | |flipEstimator m θsharp X - δ| ≤
          |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 +
            16 * Real.log (2 * (m : ℝ)) *
              (Real.sqrt (δ / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))))} := by
  by_cases hm5 : 5 ≤ m; swap
  · exact (one_sub_eight_div_nonpos hm hm5).trans measureReal_nonneg
  have hm_ge5 : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have hL_gt : (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := log_two_mul_gt_two_point_two hm5
  have hs_pos : 0 < ‖θsharp‖ := norm_pos_iff.mpr hsharp
  refine flipEstimator_union_bound hm5 θ hsharp (signPairAvg_bernstein_tail hm5 hδ0 hδ1)
    (thm3_combine_rhs hm5 θ hsharp ?_)
  have h1 := sqrt_four_mul_log_le hm5 hδ0
  have hn_le : 1 / (2 * (m : ℝ)) ≤ Real.sqrt (1 / (2 * (m : ℝ))) :=
    one_div_le_sqrt_div (by linarith) le_rfl
  have hinv2 : 1 ≤ 2 * (1 / ‖θsharp‖) := by rw [mul_one_div, one_le_div hs_pos]; exact hnorm
  have h2 : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) ≤
      (8 / 3) * Real.log (2 * (m : ℝ)) * ((1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ)))) :=
    (by ring : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
      (4 / 3) * Real.log (2 * (m : ℝ)) * 1 * (1 / (2 * (m : ℝ)))).trans_le
      ((mul_le_mul (mul_le_mul_of_nonneg_left hinv2 (by positivity)) hn_le
        (by positivity) (by positivity)).trans_eq (by ring))
  linarith [show 0 ≤ Real.log (2 * (m : ℝ)) * Real.sqrt (δ / (2 * (m : ℝ))) by positivity,
    show 0 ≤ Real.log (2 * (m : ℝ)) *
      ((1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ)))) by positivity]

/-- Simplified bounded-norm corollary (`‖θsharp‖ ≤ 2`) used in the three-step unknown-`δ`
estimation procedure, absorbing all stochastic fluctuation terms into
`112 * (log (2 * m) / ‖θsharp‖^2) * √(d / (2 * m))`. -/
theorem thm3_flip_estimation_error_simplified {d m : ℕ} (hm : 1 ≤ m)
    (θ : EuclideanSpace ℝ (Fin d)) {θsharp : EuclideanSpace ℝ (Fin d)} (hsharp : θsharp ≠ 0)
    (hnorm : ‖θsharp‖ ≤ 2) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) d δ θ).real
        {X | |flipEstimator m θsharp X - δ| ≤
          |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 +
            112 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) *
              Real.sqrt ((d : ℝ) / (2 * (m : ℝ)))} := by
  have hd1 : 1 ≤ d := dim_pos_of_ne_zero hsharp
  refine (thm3_flip_estimation_error_of_norm_le_two hm θ hsharp hnorm hδ0 hδ1).trans
    (measureReal_mono fun X hX ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hX ⊢
  have hn_pos : (0 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
  have hL_nonneg : 0 ≤ Real.log (2 * (m : ℝ)) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ 2 * m))
  have hs_pos : 0 < ‖θsharp‖ := norm_pos_iff.mpr hsharp
  have hd_ge1 : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hrad_δ := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (hδ1.trans hd_ge1) hn_pos.le)
  have hrad_1 := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hd_ge1 hn_pos.le)
  have hinv_sq : 1 ≤ 4 * (1 / ‖θsharp‖ ^ 2) := by
    rw [mul_one_div, one_le_div (sq_pos_of_pos hs_pos)]; nlinarith
  have hinv_lin : 1 / ‖θsharp‖ ≤ 2 * (1 / ‖θsharp‖ ^ 2) :=
    (one_mul (1 / ‖θsharp‖)).symm.trans_le
      ((mul_le_mul_of_nonneg_right ((one_le_div hs_pos).mpr hnorm) (by positivity)).trans_eq
        (by ring))
  have ht1 : Real.sqrt (δ / (2 * (m : ℝ))) ≤
      4 * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) :=
    hrad_δ.trans ((one_mul _).symm.trans_le
      ((mul_le_mul_of_nonneg_right hinv_sq (by positivity)).trans_eq (by ring)))
  have ht2 : (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) ≤
      2 * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) :=
    mul_le_mul hinv_lin hrad_1 (by positivity) (by positivity)
  have hbr : Real.sqrt (δ / (2 * (m : ℝ))) + (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
        (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) ≤
      7 * (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))) := by linarith
  have hsum := (mul_le_mul_of_nonneg_left hbr
    (by positivity : 0 ≤ 16 * Real.log (2 * (m : ℝ)))).trans_eq (by ring :
      16 * Real.log (2 * (m : ℝ)) * (7 * (1 / ‖θsharp‖ ^ 2) *
        Real.sqrt ((d : ℝ) / (2 * (m : ℝ)))) =
        112 * (Real.log (2 * (m : ℝ)) / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))))
  linarith

/-! ### 2. Counterexample Without `1 / (2 * m) ≤ δ` or Bounded `‖θsharp‖` -/

private lemma one_sub_pow_le_quad {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ k : ℕ, (1 - x) ^ k ≤ 1 - (k : ℝ) * x + (k : ℝ) ^ 2 * x ^ 2
  | 0 => by simp
  | k + 1 => by
    have ih := one_sub_pow_le_quad hx0 hx1 k
    refine (pow_succ _ _).trans_le ((mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr hx1)).trans ?_)
    push_cast
    nlinarith [show 0 ≤ (k : ℝ) ^ 2 * x ^ 3 by positivity,
      show 0 ≤ ((k : ℝ) + 1) * x ^ 2 by positivity]

private lemma counterexample_at_params {m : ℕ} (hm_eq : m = 50000000) {δ : ℝ}
    (hδ_eq : δ = (1 : ℝ) / 10 ^ 14) {θ : EuclideanSpace ℝ (Fin 1)} (hθ_norm : ‖θ‖ = 10 ^ 17) :
    (gaussianMarkovMeasure (2 * m) 1 δ θ).real
      {X | |flipEstimator m θ X - δ| ≤
        |‖θ‖ ^ 2 - ‖θ‖ ^ 2| / ‖θ‖ ^ 2 +
          16 * Real.log (2 * (m : ℝ)) *
            (Real.sqrt (δ / (2 * (m : ℝ))) +
              (1 / ‖θ‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
              (1 / ‖θ‖ ^ 2) * Real.sqrt (((1 : ℕ) : ℝ) / (2 * (m : ℝ))))} <
      1 - 8 / (2 * (m : ℝ)) := by
  have hm5 : 5 ≤ m := by omega
  have hm_real : (m : ℝ) = 50000000 := by exact_mod_cast hm_eq
  have hδ0 : 0 ≤ δ := by rw [hδ_eq]; positivity
  have hδ1 : δ ≤ 1 := by rw [hδ_eq]; norm_num
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ_norm]; positivity)
  have hn_val : 2 * (m : ℝ) = 10 ^ 8 := by rw [hm_real]; norm_num
  have hL_lt : Real.log (2 * (m : ℝ)) < 20 := by
    have hlog_pow : Real.log (2 * (m : ℝ)) = 8 * Real.log 10 := by
      rw [hn_val, Real.log_pow]; norm_num
    linarith [log_ten_lt_two_point_four]
  have hL_pos : 0 < Real.log (2 * (m : ℝ)) :=
    lt_trans (by norm_num) (log_two_mul_gt_two_point_two hm5)
  let RHS : ℝ := |‖θ‖ ^ 2 - ‖θ‖ ^ 2| / ‖θ‖ ^ 2 +
    16 * Real.log (2 * (m : ℝ)) *
      (Real.sqrt (δ / (2 * (m : ℝ))) + (1 / ‖θ‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
        (1 / ‖θ‖ ^ 2) * Real.sqrt (((1 : ℕ) : ℝ) / (2 * (m : ℝ))))
  have hRHS_lt : RHS < 5 / 1000000000 := by
    have hs1 : Real.sqrt (δ / (2 * (m : ℝ))) = 1 / 10 ^ 11 := by
      rw [hδ_eq, hn_val, show (1 : ℝ) / 10 ^ 14 / 10 ^ 8 = (1 / 10 ^ 11) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    have hs2 : Real.sqrt (1 / (2 * (m : ℝ))) = 1 / 10 ^ 4 := by
      rw [hn_val, show (1 : ℝ) / 10 ^ 8 = (1 / 10 ^ 4) ^ 2 by norm_num,
        Real.sqrt_sq (by positivity)]
    dsimp [RHS]; rw [Nat.cast_one, sub_self, abs_zero, zero_div, zero_add, hθ_norm, hs1, hs2]
    linarith
  let Fs : Set (Fin (2 * m + 1) → Bool) :=
    {s | ∃ i : Fin m, signVal (s ⟨2 * i.val + 2, by omega⟩) *
      signVal (s ⟨2 * i.val + 1, by omega⟩) = -1}
  have hFs_prob : (49 : ℝ) / 100000000 < (markovSignMeasure (2 * m) δ).real Fs := by
    have hcompl_eq : (markovSignMeasure (2 * m) δ).real Fsᶜ = (1 - δ) ^ m := by
      rw [markovSignMeasure_def, map_measureReal_apply (markovPathFromInnovations_measurable _)
        (.of_discrete), markovInnovationMeasure_def]
      let U : Fin (2 * m) → Set Bool := fun j ↦ if j.val % 2 = 1 then {false} else Set.univ
      have hpre : markovPathFromInnovations ⁻¹' Fsᶜ = Set.univ ×ˢ Set.univ.pi U := by
        ext ⟨s₀, f⟩
        simp only [Set.mem_preimage, Set.mem_compl_iff, Fs, Set.mem_ofPred_eq,
          signPair_markovPathFromInnovations, not_exists, Set.mem_prod, Set.mem_univ, true_and,
          Set.mem_univ_pi]
        refine ⟨fun hall j ↦ ?_, fun hpi i ↦ ?_⟩
        · dsimp [U]; split_ifs with hj
          · let i : Fin m := ⟨j.val / 2, by omega⟩
            have hne := hall i
            rw [show (⟨2 * i.val + 1, by omega⟩ : Fin (2 * m)) = j by ext; dsimp [i]; omega] at hne
            cases hfj : f j
            · exact Set.mem_singleton false
            · exfalso; apply hne; simp [hfj]
          · trivial
        · have hmem := hpi ⟨2 * i.val + 1, by omega⟩
          simp only [U, show (2 * i.val + 1) % 2 = 1 by omega, ite_true,
            Set.mem_singleton_iff] at hmem
          rw [hmem, signVal_false]; norm_num
      rw [hpre, Measure.real, Measure.prod_prod, measure_univ, one_mul, Measure.pi_pi,
        ENNReal.toReal_prod, ← Equiv.prod_comp (evenOddEquiv m), Fintype.prod_sum_type]
      have hev_prod : (∏ i : Fin m,
          ((boolBernoulli δ) (U (evenOddEquiv m (Sum.inl i)))).toReal) = 1 :=
        Finset.prod_eq_one fun i _ ↦ by
          simp only [evenOddEquiv_inl, U, Nat.mul_mod_right 2 i.val, zero_ne_one, ite_false,
            measure_univ, ENNReal.toReal_one]
      have hod_prod : (∏ i : Fin m,
          ((boolBernoulli δ) (U (evenOddEquiv m (Sum.inr i)))).toReal) = (1 - δ) ^ m := by
        have hfac : ∀ i : Fin m,
            ((boolBernoulli δ) (U (evenOddEquiv m (Sum.inr i)))).toReal = 1 - δ := fun i ↦ by
          simp only [evenOddEquiv_inr, U, show (2 * i.val + 1) % 2 = 1 by omega, ite_true]
          exact boolBernoulli_false_real hδ0 hδ1
        simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hev_prod, hod_prod, one_mul]
    have hprob_compl := probReal_compl_eq_one_sub (μ := markovSignMeasure (2 * m) δ)
      (s := Fs) (.of_discrete)
    have hpow := one_sub_pow_le_quad hδ0 hδ1 m
    rw [hcompl_eq] at hprob_compl; rw [hm_real] at hpow
    have hval : 1 - 50000000 * δ + 50000000 ^ 2 * δ ^ 2 < 1 - 49 / 100000000 := by
      rw [hδ_eq]; norm_num
    linarith
  have hFs_dev : ∀ s ∈ Fs, (19 : ℝ) / 1000000000 < (1 / 2) * (markovCorr δ - signPairAvg m s) := by
    rintro s ⟨i₀, hi₀⟩
    have hsum_le : ∑ i : Fin m,
        signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩) ≤
        (m : ℝ) - 2 := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), hi₀]
      have herase : ∑ i ∈ Finset.univ.erase i₀,
          signVal (s ⟨2 * i.val + 2, by omega⟩) * signVal (s ⟨2 * i.val + 1, by omega⟩) ≤
          ∑ _i ∈ Finset.univ.erase i₀, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (by simp [abs_mul])
      have hcard : ∑ _i ∈ (Finset.univ.erase i₀ : Finset (Fin m)), (1 : ℝ) = (m : ℝ) - 1 := by
        rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ,
          Fintype.card_fin, nsmul_one, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
      linarith
    have hm_pos : (0 : ℝ) < m := by rw [hm_real]; positivity
    have havg_le : signPairAvg m s ≤ 1 - 2 / (m : ℝ) :=
      (mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (m : ℝ))).trans_eq
        (by field_simp [hm_pos.ne'])
    rw [markovCorr_def]; rw [hm_real] at havg_le; rw [hδ_eq]; linarith
  let Good : Set (Fin (2 * m) → EuclideanSpace ℝ (Fin 1)) := {X | |flipEstimator m θ X - δ| ≤ RHS}
  have hGood_meas : MeasurableSet Good :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_flipEstimator θ).sub measurable_const))
      measurable_const
  rw [gaussianMarkovMeasure_def,
    map_measureReal_apply (measurable_gaussianMarkovSample θ) hGood_meas]
  let E_flip : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin 1))) :=
    Fs ×ˢ Set.univ
  let E_cross : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin 1))) :=
    {sz | (‖θ‖ / ‖θ‖ ^ 2) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) <
      (1 / 2) * |crossCorrTerm m θ θ sz|}
  let E_noise : Set ((Fin (2 * m + 1) → Bool) × (Fin (2 * m) → EuclideanSpace ℝ (Fin 1))) :=
    Set.univ ×ˢ {Z | 3 * (Real.log (2 * (m : ℝ)) / ‖θ‖ ^ 2) *
        Real.sqrt (((1 : ℕ) : ℝ) / (2 * (m : ℝ))) < (1 / 2) * |noiseCorrTerm m θ Z|}
  have hsub_bad : E_flip \ (E_cross ∪ E_noise) ⊆ (gaussianMarkovSample θ ⁻¹' Good)ᶜ := by
    rintro sz ⟨⟨hsFs, _⟩, hnot_cn⟩ hgood
    simp only [Set.mem_union, not_or, E_cross, E_noise, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_ofPred_eq, not_lt] at hnot_cn
    rcases hnot_cn with ⟨hc_le, hn_le⟩
    have hc_small : (1 / 2) * |crossCorrTerm m θ θ sz| < 1 / 1000000000 := by
      have hrad : Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) < 1 / 1000 := by
        rw [Real.sqrt_lt' (by positivity), div_lt_iff₀ (by rw [hn_val]; positivity)]
        linarith
      exact (hc_le.trans_lt (by
        rw [hθ_norm]; exact mul_lt_mul_of_pos_left hrad (by positivity))).trans (by norm_num)
    have hn_small : (1 / 2) * |noiseCorrTerm m θ sz.2| < 1 / 1000000000 := by
      have hs : Real.sqrt (((1 : ℕ) : ℝ) / (2 * (m : ℝ))) = 1 / 10000 := by
        rw [Nat.cast_one, hn_val, show (1 : ℝ) / 10 ^ 8 = (1 / 10000) ^ 2 by norm_num,
          Real.sqrt_sq (by positivity)]
      exact (hn_le.trans_eq (by rw [hθ_norm, hs])).trans_lt (by linarith)
    have hcorr_eq := corrEstimator_gaussianMarkovSample_eq θ θ sz
    rw [div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr hθ_ne)), one_mul] at hcorr_eq
    have herr_ge : (17 : ℝ) / 1000000000 < |flipEstimator m θ (gaussianMarkovSample θ sz) - δ| := by
      rw [abs_flipEstimator_sub_eq, abs_sub_comm, hcorr_eq]
      have hpos_diff : (17 : ℝ) / 1000000000 <
          (1 / 2) * (markovCorr δ -
            (signPairAvg m sz.1 + crossCorrTerm m θ θ sz + noiseCorrTerm m θ sz.2)) := by
        linarith [hFs_dev sz.1 hsFs, le_abs_self (crossCorrTerm m θ θ sz),
          le_abs_self (noiseCorrTerm m θ sz.2)]
      exact hpos_diff.trans_le (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
    have hgood' : |flipEstimator m θ (gaussianMarkovSample θ sz) - δ| ≤ RHS := hgood
    linarith
  have hEf_real : (gaussianMarkovJointMeasure (2 * m) 1 δ).real E_flip =
      (markovSignMeasure (2 * m) δ).real Fs := by
    rw [gaussianMarkovJointMeasure_def, Measure.real, Measure.prod_prod, measure_univ, mul_one]; rfl
  have hEc_le : (gaussianMarkovJointMeasure (2 * m) 1 δ).real E_cross ≤ 2 / (2 * (m : ℝ)) :=
    crossCorrTerm_tail hm5 θ hθ_ne δ
  have hEn_le : (gaussianMarkovJointMeasure (2 * m) 1 δ).real E_noise ≤ 4 / (2 * (m : ℝ)) := by
    have heq : (gaussianMarkovJointMeasure (2 * m) 1 δ).real E_noise =
        (stdGaussianNoiseMeasure (2 * m) 1).real
          {Z | 3 * (Real.log (2 * (m : ℝ)) / ‖θ‖ ^ 2) *
              Real.sqrt (((1 : ℕ) : ℝ) / (2 * (m : ℝ))) < (1 / 2) * |noiseCorrTerm m θ Z|} := by
      rw [gaussianMarkovJointMeasure_def, Measure.real, Measure.prod_prod, measure_univ, one_mul]
      rfl
    exact heq.trans_le (noiseCorrTerm_tail hm5 le_rfl hθ_ne)
  have hcov : E_flip ⊆ (E_flip \ (E_cross ∪ E_noise)) ∪ (E_cross ∪ E_noise) := fun x hx ↦
    if h : x ∈ E_cross ∪ E_noise then Or.inr h else Or.inl ⟨hx, h⟩
  have hdiff_gt : 8 / (2 * (m : ℝ)) <
      (gaussianMarkovJointMeasure (2 * m) 1 δ).real (E_flip \ (E_cross ∪ E_noise)) := by
    have hunion := (measureReal_mono (μ := gaussianMarkovJointMeasure (2 * m) 1 δ) hcov).trans
      ((measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_union_le _ _)))
    rw [hEf_real] at hunion
    have hn_num : (2 : ℝ) * (m : ℝ) = 100000000 := by rw [hm_real]; norm_num
    have hEc_num := hEc_le.trans_eq (by rw [hn_num])
    have hEn_num := hEn_le.trans_eq (by rw [hn_num])
    rw [hn_num]; linarith
  have hbad_gt := hdiff_gt.trans_le (measureReal_mono hsub_bad)
  have hprob := probReal_compl_eq_one_sub (μ := gaussianMarkovJointMeasure (2 * m) 1 δ)
    (hGood_meas.preimage (measurable_gaussianMarkovSample θ))
  linarith

/-- Compiling counterexample demonstrating that when `0 < δ < 1 / (2 * m)` and `‖θsharp‖` is
unbounded (even with zero mean mismatch `θsharp = θ`), the literal inequality of Eq. (11) fails to
hold with probability at least `1 - 8 / (2 * m)`. -/
theorem not_thm3_tiny_pos_delta_unbounded_mean :
    ∃ (m d : ℕ) (δ : ℝ) (θ θsharp : EuclideanSpace ℝ (Fin d)),
      1 ≤ m ∧ 1 ≤ d ∧ d ≤ 2 * m ∧ θsharp = θ ∧ θsharp ≠ 0 ∧ 0 < δ ∧ δ ≤ 1 ∧
      (gaussianMarkovMeasure (2 * m) d δ θ).real
        {X | |flipEstimator m θsharp X - δ| ≤
          |‖θ‖ ^ 2 - ‖θsharp‖ ^ 2| / ‖θsharp‖ ^ 2 +
            16 * Real.log (2 * (m : ℝ)) *
              (Real.sqrt (δ / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖) * Real.sqrt (1 / (2 * (m : ℝ))) +
                (1 / ‖θsharp‖ ^ 2) * Real.sqrt ((d : ℝ) / (2 * (m : ℝ))))} <
        1 - 8 / (2 * (m : ℝ)) := by
  let θ : EuclideanSpace ℝ (Fin 1) := (10 ^ 17 : ℝ) • EuclideanSpace.single 0 1
  have hθ_norm : ‖θ‖ = 10 ^ 17 := by
    rw [norm_smul, show ‖(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 1))‖ = 1 by simp,
      mul_one, Real.norm_of_nonneg (by positivity)]
  have hθ_ne : θ ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ_norm]; positivity)
  exact ⟨50000000, 1, (1 : ℝ) / 10 ^ 14, θ, θ, by omega, le_rfl, by omega, rfl, hθ_ne,
    by positivity, by norm_num, counterexample_at_params rfl rfl hθ_norm⟩

/-! ### 3. Known-Mean Projection and Dimension-Free Flip Estimation -/

/-- Orthogonal projection onto `‖θsharp‖⁻¹ • θsharp` reduces the `d`-dimensional observation law
`gaussianMarkovMeasure n d δ θ` to `oneDimMarkovMeasure n δ ‖θ‖` whenever `θ ≠ 0` and
`θsharp = ±θ`. -/
theorem gaussianMarkovMeasure_map_inner_unit {d n : ℕ} (δ : ℝ)
    {θ θsharp : EuclideanSpace ℝ (Fin d)} (hθ0 : θ ≠ 0) (hsharp : θsharp = θ ∨ θsharp = -θ) :
    (gaussianMarkovMeasure n d δ θ).map (fun X j ↦ ⟪‖θsharp‖⁻¹ • θsharp, X j⟫_ℝ) =
      oneDimMarkovMeasure n δ ‖θ‖ := by
  let u : EuclideanSpace ℝ (Fin d) := ‖θsharp‖⁻¹ • θsharp
  have hu_norm : ‖u‖ = 1 := by
    have hs_ne : ‖θsharp‖ ≠ 0 := by
      rcases hsharp with hsharp | hsharp <;> simp [hsharp, norm_ne_zero_iff.mpr hθ0]
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ hs_ne]
  let Lu : StrongDual ℝ (EuclideanSpace ℝ (Fin d)) := innerSL ℝ u
  have hLu_std : (stdGaussian (EuclideanSpace ℝ (Fin d))).map Lu = gaussianReal 0 1 := by
    have hnormL : ‖Lu‖ = 1 := by
      rw [show ‖Lu‖ = ‖u‖ from (InnerProductSpace.toDual ℝ _).norm_map u, hu_norm]
    rw [IsGaussian.map_eq_gaussianReal Lu, integral_strongDual_stdGaussian,
      variance_dual_stdGaussian, hnormL]; simp
  have hproj_meas : Measurable (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun j ↦ Lu (X j)) :=
    measurable_pi_iff.mpr fun j ↦ Lu.continuous.measurable.comp (measurable_pi_apply j)
  have hpi_map : (stdGaussianNoiseMeasure n d).map (fun X j ↦ Lu (X j)) =
      Measure.pi (fun _ : Fin n ↦ gaussianReal 0 1) := by
    rw [stdGaussianNoiseMeasure_def,
      Measure.pi_map_pi (fun _ ↦ Lu.continuous.measurable.aemeasurable)]
    simp_rw [hLu_std]
  change (gaussianMarkovMeasure n d δ θ).map (fun X j ↦ Lu (X j)) = oneDimMarkovMeasure n δ ‖θ‖
  rw [gaussianMarkovMeasure_def, Measure.map_map hproj_meas (measurable_gaussianMarkovSample θ)]
  rcases hsharp with hsharp | hsharp
  · subst θsharp
    have huθ : ⟪u, θ⟫_ℝ = ‖θ‖ := by
      simp only [u, real_inner_smul_left, real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hθ0]
    have hcomm : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun j ↦ Lu (X j)) ∘
        gaussianMarkovSample θ = oneDimMarkovSample ‖θ‖ ∘ Prod.map id (fun X j ↦ Lu (X j)) := by
      ext sz j
      change Lu (gaussianMarkovSample θ sz j) =
        oneDimMarkovSample ‖θ‖ (sz.1, fun k ↦ Lu (sz.2 k)) j
      dsimp only [Lu]
      rw [gaussianMarkovSample_apply, innerSL_apply_apply, inner_add_right, real_inner_smul_right,
        huθ, oneDimMarkovSample_def]
      dsimp only; rw [innerSL_apply_apply]; ring
    rw [hcomm, ← Measure.map_map (measurable_oneDimMarkovSample _)
        (Measurable.prodMap measurable_id hproj_meas),
      gaussianMarkovJointMeasure_def, ← Measure.map_prod_map _ _ measurable_id hproj_meas,
      Measure.map_id, hpi_map, ← oneDimMarkovJointMeasure_def, ← oneDimMarkovMeasure_def]
  · subst θsharp
    have huθ : ⟪u, θ⟫_ℝ = -‖θ‖ := by
      simp only [u, norm_neg, smul_neg, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq]
      field_simp [norm_ne_zero_iff.mpr hθ0]
    let negS : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool) := fun s k ↦ !s k
    have hcomm : (fun X : Fin n → EuclideanSpace ℝ (Fin d) ↦ fun j ↦ Lu (X j)) ∘
        gaussianMarkovSample θ = oneDimMarkovSample ‖θ‖ ∘ Prod.map negS (fun X j ↦ Lu (X j)) := by
      ext sz j
      change Lu (gaussianMarkovSample θ sz j) =
        oneDimMarkovSample ‖θ‖ (negS sz.1, fun k ↦ Lu (sz.2 k)) j
      dsimp only [Lu, negS]
      rw [gaussianMarkovSample_apply, innerSL_apply_apply, inner_add_right, real_inner_smul_right,
        huθ, oneDimMarkovSample_def]
      dsimp only; rw [innerSL_apply_apply, signVal_not]; ring
    rw [hcomm, ← Measure.map_map (measurable_oneDimMarkovSample _)
        (Measurable.prodMap .of_discrete hproj_meas),
      gaussianMarkovJointMeasure_def, ← Measure.map_prod_map _ _ .of_discrete hproj_meas,
      markovSignMeasure_map_neg, hpi_map, ← oneDimMarkovJointMeasure_def, ← oneDimMarkovMeasure_def]

/-- High-probability error bound for `oneDimFlipEstimator` on the one-dimensional Markov Gaussian
mixture model `U_i = t * S_i + W_i` (`0 < t ≤ 1`) with exact constant `18`, valid for all
`δ ∈ [0, 1]`. -/
theorem cor4_flip_estimation_known_mean_oneDim {m : ℕ} (hm : 1 ≤ m) {t : ℝ}
    (ht0 : 0 < t) (ht1 : t ≤ 1) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (oneDimMarkovMeasure (2 * m) δ t).real
        {U | |oneDimFlipEstimator m t U - δ| ≤
          (18 * Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ)))} := by
  by_cases hm5 : 5 ≤ m; swap
  · exact (one_sub_eight_div_nonpos hm hm5).trans measureReal_nonneg
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let θ1 : EuclideanSpace ℝ (Fin 1) := t • e0
  have hθ1_norm : ‖θ1‖ = t := by
    rw [norm_smul, show ‖e0‖ = 1 by simp [e0], mul_one, Real.norm_of_nonneg ht0.le]
  have hθ1_ne : θ1 ≠ 0 := norm_ne_zero_iff.mp (by rw [hθ1_norm]; exact ht0.ne')
  have hm_ge5 : (5 : ℝ) ≤ m := by exact_mod_cast hm5
  have hL_gt : (9 / 4 : ℝ) < Real.log (2 * (m : ℝ)) := log_two_mul_gt_two_point_two hm5
  have ht_inv : 1 ≤ 1 / t ^ 2 := (one_le_div (sq_pos_of_pos ht0)).mpr (by nlinarith)
  have ht_lin : 1 / t ≤ 1 / t ^ 2 :=
    (one_mul (1 / t)).symm.trans_le
      ((mul_le_mul_of_nonneg_right ((one_le_div ht0).mpr ht1) (by positivity)).trans_eq (by ring))
  set R : ℝ := (18 * Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ)))
  have hbound1D : 1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) 1 δ θ1).real {X | |flipEstimator m θ1 X - δ| ≤ R} := by
    refine flipEstimator_union_bound hm5 θ1 hθ1_ne (signPairAvg_bernstein_tail hm5 hδ0 hδ1) ?_
    rw [sub_self, abs_zero, zero_div, mul_zero, zero_add, hθ1_norm, Nat.cast_one]
    have h1 : Real.sqrt (4 * δ * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) ≤
        2 * (Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ))) := by
      have hrad1 := (sqrt_four_mul_log_le hm5 hδ0).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
          (div_le_div_of_nonneg_right hδ1 (by positivity))) (by positivity))
      exact hrad1.trans ((by ring : 2 * Real.log (2 * (m : ℝ)) * Real.sqrt (1 / (2 * (m : ℝ))) =
        2 * Real.log (2 * (m : ℝ)) * 1 * Real.sqrt (1 / (2 * (m : ℝ)))).trans_le
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ht_inv (by positivity))
          (by positivity)).trans_eq (by ring)))
    have h2 : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) ≤
        (4 / 3) * (Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ))) :=
      (by ring : (4 / 3) * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
        (4 / 3) * Real.log (2 * (m : ℝ)) * 1 * (1 / (2 * (m : ℝ)))).trans_le
        ((mul_le_mul (mul_le_mul_of_nonneg_left ht_inv (by positivity))
          (one_div_le_sqrt_div (by linarith) le_rfl) (by positivity) (by positivity)).trans_eq
          (by ring))
    have h3 : (t / t ^ 2) * Real.sqrt (2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ))) ≤
        (Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ))) := by
      rw [show 2 * Real.log (2 * (m : ℝ)) / (2 * (m : ℝ)) =
          (2 * Real.log (2 * (m : ℝ))) * (1 / (2 * (m : ℝ))) by ring,
        Real.sqrt_mul (by positivity), show t / t ^ 2 = 1 / t by field_simp [ht0.ne']]
      have h2L : Real.sqrt (2 * Real.log (2 * (m : ℝ))) ≤ Real.log (2 * (m : ℝ)) := by
        rw [Real.sqrt_le_iff]; exact ⟨by linarith, by nlinarith⟩
      exact (mul_le_mul ht_lin (mul_le_mul_of_nonneg_right h2L (by positivity))
        (by positivity) (by positivity)).trans_eq (by ring)
    rw [show R = 18 * ((Real.log (2 * (m : ℝ)) / t ^ 2) * Real.sqrt (1 / (2 * (m : ℝ)))) by
      dsimp [R]; ring]
    linarith [show 0 ≤ (Real.log (2 * (m : ℝ)) / t ^ 2) *
      Real.sqrt (1 / (2 * (m : ℝ))) by positivity]
  have hmeasU : MeasurableSet {U : Fin (2 * m) → ℝ | |oneDimFlipEstimator m t U - δ| ≤ R} :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_oneDimFlipEstimator m t).sub measurable_const))
      measurable_const
  have hm_proj : Measurable (fun X : Fin (2 * m) → EuclideanSpace ℝ (Fin 1) ↦
      fun j ↦ ⟪‖θ1‖⁻¹ • θ1, X j⟫_ℝ) :=
    measurable_pi_iff.mpr fun j ↦
      (innerSL ℝ (‖θ1‖⁻¹ • θ1)).continuous.measurable.comp (measurable_pi_apply j)
  have hmap : (gaussianMarkovMeasure (2 * m) 1 δ θ1).map (fun X j ↦ ⟪‖θ1‖⁻¹ • θ1, X j⟫_ℝ) =
      oneDimMarkovMeasure (2 * m) δ t := by
    rw [gaussianMarkovMeasure_map_inner_unit (n := 2 * m) δ hθ1_ne (Or.inl rfl), hθ1_norm]
  rw [← hmap, map_measureReal_apply hm_proj hmeasU]
  refine hbound1D.trans_eq ?_
  congr 1; ext X
  have hu_eq : ‖θ1‖⁻¹ • θ1 = e0 := by
    rw [hθ1_norm]; dsimp [θ1]; rw [smul_smul, inv_mul_cancel₀ ht0.ne', one_smul]
  have hest_eq : oneDimFlipEstimator m t (fun j ↦ ⟪‖θ1‖⁻¹ • θ1, X j⟫_ℝ) =
      flipEstimator m θ1 X := by
    have hcorr_eq : oneDimCorrEstimator m t (fun j ↦ ⟪e0, X j⟫_ℝ) = corrEstimator m θ1 X := by
      rw [oneDimCorrEstimator_def, corrEstimator_def, hθ1_norm]
      congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
        Finset.univ_unique (α := Fin 1), Fin.default_eq_zero, Finset.sum_singleton]
      simp [e0, mul_comm]
    rw [hu_eq, oneDimFlipEstimator_def, flipEstimator_def, hcorr_eq]
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, hest_eq]

/-- High-probability error bound for flip estimation when `θ ≠ 0` (`‖θ‖ ≤ 1`) is known up to sign
(`θsharp = ±θ`), achieved by projecting observations onto `‖θsharp‖⁻¹ • θsharp`. -/
theorem cor4_flip_estimation_known_mean {d m : ℕ} (hm : 1 ≤ m)
    {θ θsharp : EuclideanSpace ℝ (Fin d)} (hθ0 : θ ≠ 0) (hθ1 : ‖θ‖ ≤ 1)
    (hsharp : θsharp = θ ∨ θsharp = -θ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    1 - 8 / (2 * (m : ℝ)) ≤
      (gaussianMarkovMeasure (2 * m) d δ θ).real
        {X | |oneDimFlipEstimator m ‖θsharp‖ (fun j ↦ ⟪‖θsharp‖⁻¹ • θsharp, X j⟫_ℝ) - δ| ≤
          (18 * Real.log (2 * (m : ℝ)) / ‖θ‖ ^ 2) * Real.sqrt (1 / (2 * (m : ℝ)))} := by
  have hs_norm : ‖θsharp‖ = ‖θ‖ := by rcases hsharp with rfl | rfl <;> simp
  have h1D := cor4_flip_estimation_known_mean_oneDim hm (norm_pos_iff.mpr hθ0) hθ1 hδ0 hδ1
  have hmeasU : MeasurableSet {U : Fin (2 * m) → ℝ |
      |oneDimFlipEstimator m ‖θ‖ U - δ| ≤
        (18 * Real.log (2 * (m : ℝ)) / ‖θ‖ ^ 2) * Real.sqrt (1 / (2 * (m : ℝ)))} :=
    measurableSet_le
      (continuous_abs.measurable.comp ((measurable_oneDimFlipEstimator m ‖θ‖).sub measurable_const))
      measurable_const
  have hm_proj : Measurable (fun X : Fin (2 * m) → EuclideanSpace ℝ (Fin d) ↦
      fun j ↦ ⟪‖θsharp‖⁻¹ • θsharp, X j⟫_ℝ) :=
    measurable_pi_iff.mpr fun j ↦
      (innerSL ℝ (‖θsharp‖⁻¹ • θsharp)).continuous.measurable.comp (measurable_pi_apply j)
  rw [← gaussianMarkovMeasure_map_inner_unit (n := 2 * m) δ hθ0 hsharp,
    map_measureReal_apply hm_proj hmeasU] at h1D
  refine h1D.trans_eq ?_; congr 1; ext X; simp [hs_norm]

end FlipConcentration

end Papers.arxiv_2206_02455

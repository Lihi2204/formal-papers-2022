module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fengnan Gao, Tengyao Wang, "Sparse change
   detection in high-dimensional linear regression", arXiv:2208.06326,
   https://arxiv.org/abs/2208.06326. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_06326.SketchedGramConcentration

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Moments.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Chi.Gaussian

/-!
# Sketched Gaussian Noise, Sample-Split Noise, and Off-Support Spherical Tail Bounds

This module proves the high-probability tail bounds on sketched Gaussian noise projections and
off-support orthogonally invariant sketched Gram coordinates needed in Section 5 of Gao and Wang
(`arXiv:2208.06326v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2208_06326.measureReal_sampleSplit_sketchedNoise_ge_le`: sample-split projected
  sketched noise supremum tail bounds over `burnInGrid n α` and `Finset.Icc 1 (n - 1)`
  (`cpreg.tex:1111-1119`).
* `Papers.arxiv_2208_06326.measureReal_burnInGrid_sketchedNoise_linf_ge_le`: sketched Gaussian
  noise `ℓ_∞` tail bound over `burnInGrid n α` (`cpreg.tex:945-958`).
* `Papers.arxiv_2208_06326.measureReal_offSupport_sketchedGram_linf_ge_le`: off-support
  `O(d)`-invariant spherical `ℓ_∞` tail bound for `(W_t^\top W_z θ)_{S^c}`
  (`cpreg.tex:939-944`).

## Source correspondence

* `cpreg.tex`:
  * Lines 939–944:
    `measureReal_offSupport_sketchedGram_linf_ge_le`.
  * Lines 945–958:
    `measureReal_burnInGrid_sketchedNoise_linf_ge_le`.
  * Lines 1111–1119:
    `measureReal_sampleSplit_sketchedNoise_ge_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix

/-! ### 1. Conditional Gaussian Inner-Product and Sketched-Vector Norm Bounds -/

private theorem measure_abs_inner_stdGaussian_ge_le {n : ℕ} (w : EuclideanSpace ℝ (Fin n))
    {x : ℝ} (hx : 0 ≤ x) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))) {ξ | x ≤ |⟪w, ξ⟫_ℝ|} ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * ‖w‖ ^ 2))) := by
  by_cases hw0 : w = 0
  · subst hw0
    by_cases hx0 : x = 0
    · subst hx0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
        mul_zero, div_zero, neg_zero, Real.exp_zero, mul_one]
      exact (measure_mono (Set.subset_univ _)).trans (by simp)
    · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      have hemp :
          {ξ : EuclideanSpace ℝ (Fin n) | x ≤ |⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ|} =
            ∅ := by
        ext ξ; simp [not_le.mpr hpos]
      rw [hemp]; simp
  · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    let L : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := innerSL ℝ w
    have hL_norm : ‖L‖ = ‖w‖ := innerSL_apply_norm ℝ w
    let v : ℝ≥0 := ⟨‖w‖ ^ 2, sq_nonneg ‖w‖⟩
    have hv_coe : (v : ℝ) = ‖w‖ ^ 2 := rfl
    have hmap : (stdGaussian (EuclideanSpace ℝ (Fin n))).map L = gaussianReal 0 v := by
      rw [IsGaussian.map_eq_gaussianReal L, integral_strongDual_stdGaussian,
        variance_dual_stdGaussian, hL_norm]
      congr 1; ext; simp [Real.toNNReal_of_nonneg (sq_nonneg _), hv_coe]
    have hlaw_L : HasLaw L (gaussianReal 0 v) (stdGaussian (EuclideanSpace ℝ (Fin n))) :=
      ⟨L.continuous.measurable.aemeasurable, hmap⟩
    have hlaw_negL :
        HasLaw (fun ξ ↦ -L ξ) (gaussianReal 0 v) (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      have h := gaussianReal_neg hlaw_L
      rw [neg_zero, show (-⇑L : EuclideanSpace ℝ (Fin n) → ℝ) = fun ξ ↦ -L ξ from
        funext fun ξ ↦ Pi.neg_apply L ξ] at h
      exact h
    let s : ℝ := x / ‖w‖ ^ 2
    have hs0 : 0 ≤ s := by positivity
    have hint_L : Integrable (fun ξ ↦ Real.exp (s * L ξ))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := v) s
      rw [← hlaw_L.map_eq] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable hlaw_L.aemeasurable).mp hi
    have hint_negL : Integrable (fun ξ ↦ Real.exp (s * (-L ξ)))
        (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
      have hi := integrable_exp_mul_gaussianReal (μ := 0) (v := v) s
      rw [← hlaw_negL.map_eq] at hi
      exact (integrable_map_measure hi.aestronglyMeasurable hlaw_negL.aemeasurable).mp hi
    have hup : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {ξ | x ≤ L ξ} ≤
        Real.exp (-x ^ 2 / (2 * ‖w‖ ^ 2)) :=
      (measure_ge_le_exp_mul_mgf x hs0 hint_L).trans_eq (by
        rw [mgf_gaussianReal hlaw_L s, ← Real.exp_add]; congr 1
        dsimp [s]; simp only [zero_mul, zero_add, hv_coe]
        field_simp [hwn.ne']; ring)
    have hlow : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {ξ | x ≤ -L ξ} ≤
        Real.exp (-x ^ 2 / (2 * ‖w‖ ^ 2)) :=
      (measure_ge_le_exp_mul_mgf x hs0 hint_negL).trans_eq (by
        rw [mgf_gaussianReal hlaw_negL s, ← Real.exp_add]; congr 1
        dsimp [s]; simp only [zero_mul, zero_add, hv_coe]
        field_simp [hwn.ne']; ring)
    have hreal : (stdGaussian (EuclideanSpace ℝ (Fin n))).real {ξ | x ≤ |⟪w, ξ⟫_ℝ|} ≤
        2 * Real.exp (-x ^ 2 / (2 * ‖w‖ ^ 2)) := by
      have h1 : {ξ : EuclideanSpace ℝ (Fin n) | x ≤ |⟪w, ξ⟫_ℝ|} = {ξ | x ≤ |L ξ|} := rfl
      rw [h1]
      exact TauCeti.measureReal_le_abs_le_add.trans ((add_le_add hup hlow).trans_eq (by ring))
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal

private theorem measureReal_prod_cond_inner_stdGaussian_le {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {n : ℕ}
    {W : α → EuclideanSpace ℝ (Fin n)} (hW : Measurable W)
    {G : Set α} (hG : MeasurableSet G) {B x : ℝ} (_hB : 0 < B) (hx : 0 ≤ x)
    (hW_bound : ∀ z ∈ G, ‖W z‖ ^ 2 ≤ B) :
    (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).real
        {p : α × EuclideanSpace ℝ (Fin n) | p.1 ∈ G ∧ x ≤ |⟪W p.1, p.2⟫_ℝ|} ≤
      2 * Real.exp (-x ^ 2 / (2 * B)) := by
  let S : Set (α × EuclideanSpace ℝ (Fin n)) := {p | p.1 ∈ G ∧ x ≤ |⟪W p.1, p.2⟫_ℝ|}
  have hS_meas : MeasurableSet S := by
    have hm : Measurable (fun p : α × EuclideanSpace ℝ (Fin n) ↦ |⟪W p.1, p.2⟫_ℝ|) := by
      have heq : (fun p : α × EuclideanSpace ℝ (Fin n) ↦ |⟪W p.1, p.2⟫_ℝ|) =
          fun p ↦ |∑ i : Fin n, W p.1 i * p.2 i| := by
        funext p; simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
      rw [heq]
      refine continuous_abs.measurable.comp (Finset.measurable_sum _ fun i _ ↦ ?_)
      have h1 : Measurable (fun p : α × EuclideanSpace ℝ (Fin n) ↦ W p.1 i) :=
        (continuous_apply i).measurable.comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp (hW.comp measurable_fst))
      have h2 : Measurable (fun p : α × EuclideanSpace ℝ (Fin n) ↦ p.2 i) :=
        (continuous_apply i).measurable.comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp measurable_snd)
      exact h1.mul h2
    exact (hG.preimage measurable_fst).inter (measurableSet_le measurable_const hm)
  have htonelli : (ν.prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) S ≤
      ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * B))) := by
    rw [← lintegral_indicator_one hS_meas,
      lintegral_prod _ (measurable_one.indicator hS_meas).aemeasurable]
    have hslice : ∀ z : α,
        (∫⁻ ξ, S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, ξ)
          ∂stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
          ENNReal.ofReal (2 * Real.exp (-x ^ 2 / (2 * B))) := fun z ↦ by
      by_cases hz : z ∈ G
      · have hsec : (fun ξ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, ξ)) =
            {ξ : EuclideanSpace ℝ (Fin n) | x ≤ |⟪W z, ξ⟫_ℝ|}.indicator
              (fun _ ↦ (1 : ℝ≥0∞)) := by
          funext ξ; by_cases hξ : x ≤ |⟪W z, ξ⟫_ℝ| <;> simp [S, hz, hξ]
        have hmeas_sec : MeasurableSet {ξ : EuclideanSpace ℝ (Fin n) | x ≤ |⟪W z, ξ⟫_ℝ|} :=
          measurableSet_le measurable_const
            (continuous_abs.measurable.comp (innerSL ℝ (W z)).continuous.measurable)
        rw [hsec, lintegral_indicator_const hmeas_sec, one_mul]
        by_cases hw0 : W z = 0
        · rw [hw0]
          by_cases hx0 : x = 0
          · subst hx0
            simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
              neg_zero, Real.exp_zero, mul_one]
            exact (measure_mono (Set.subset_univ _)).trans (by simp)
          · have hpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
            have hemp : {ξ : EuclideanSpace ℝ (Fin n) |
                x ≤ |⟪(0 : EuclideanSpace ℝ (Fin n)), ξ⟫_ℝ|} = ∅ := by
              ext ξ; simp [not_le.mpr hpos]
            rw [hemp]; simp
        · have hw_pos : 0 < ‖W z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hw0)
          refine (measure_abs_inner_stdGaussian_ge_le (W z) hx).trans (ENNReal.ofReal_le_ofReal ?_)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
            rw [neg_div, neg_div, neg_le_neg_iff]
            exact div_le_div_of_nonneg_left (sq_nonneg x) (by positivity)
              (mul_le_mul_of_nonneg_left (hW_bound z hz) zero_le_two))) zero_le_two
      · have h0 : (fun ξ ↦ S.indicator (fun _ ↦ (1 : ℝ≥0∞)) (z, ξ)) = 0 := by
          funext ξ; simp [S, hz]
        rw [h0, Pi.zero_def, lintegral_zero]; simp
    refine (lintegral_mono hslice).trans ?_
    simp
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem norm_A_sketchedDesign_le {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hX : (Xᵀ * X).PosDef) (t : ℕ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖(canonicalSketch X).toEuclideanLin
        ((sketchedDesign (canonicalSketch X) X t).toEuclideanLin v)‖ ≤
      2 * ‖WithLp.toLp 2 fun i : Fin n ↦ if i.val < t then (X.toEuclideanLin v) i else 0‖ ∧
    ‖(canonicalSketch X).toEuclideanLin
        ((sketchedDesign (canonicalSketch X) X t).toEuclideanLin v)‖ ≤
      2 * ‖WithLp.toLp 2 fun i : Fin n ↦ if t ≤ i.val then (X.toEuclideanLin v) i else 0‖ := by
  let A := canonicalSketch X
  have hA := isComplementarySketch_canonicalSketch hX
  have hA_orth : A.IsOrthonormalCols := (isComplementarySketch_iff.mp hA).1
  have hnorm_eq : ∀ w : EuclideanSpace ℝ (Fin (n - p)), ‖A.toEuclideanLin w‖ = ‖w‖ := fun w ↦ by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    have h1 := norm_transpose_toEuclideanLin_sq Aᵀ w
    rw [Matrix.transpose_transpose, Matrix.isOrthonormalCols_iff.mp hA_orth,
      show (1 : Matrix (Fin (n - p)) (Fin (n - p)) ℝ).toEuclideanLin w = w by ext k; simp,
      real_inner_self_eq_norm_sq] at h1
    exact h1
  rw [hnorm_eq]
  have h1 : ‖(sketchedDesign A X t).toEuclideanLin v‖ ≤
      2 * ‖WithLp.toLp 2 fun i : Fin n ↦ if i.val < t then (X.toEuclideanLin v) i else 0‖ := by
    have hsq := quadForm_sketchedDesign_eq_four_mul hA t v
    have hmul : ((sketchedDesign A X t)ᵀ * sketchedDesign A X t).toEuclideanLin v =
        (sketchedDesign A X t)ᵀ.toEuclideanLin ((sketchedDesign A X t).toEuclideanLin v) := by
      ext j; exact (congrFun (Matrix.mulVec_mulVec v.ofLp _ _) j).symm
    rw [hmul, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      real_inner_self_eq_norm_sq] at hsq
    have hle : ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 fun i : Fin n ↦
        if i.val < t then (X.toEuclideanLin v) i else 0)‖ ≤
        ‖WithLp.toLp 2 fun i : Fin n ↦ if i.val < t then (X.toEuclideanLin v) i else 0‖ := by
      rw [← Matrix.vecL2Norm_eq_norm_toLp, ← Matrix.vecL2Norm_eq_norm_toLp]
      exact hA_orth.vecL2Norm_transpose_mulVec_le _
    refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
    calc ‖(sketchedDesign A X t).toEuclideanLin v‖ * ‖(sketchedDesign A X t).toEuclideanLin v‖
        = 4 * ‖Aᵀ.toEuclideanLin (WithLp.toLp 2 fun i : Fin n ↦
            if i.val < t then (X.toEuclideanLin v) i else 0)‖ ^ 2 := by rw [← sq, hsq]
      _ ≤ (2 * ‖WithLp.toLp 2 fun i : Fin n ↦
            if i.val < t then (X.toEuclideanLin v) i else 0‖) *
          (2 * ‖WithLp.toLp 2 fun i : Fin n ↦
            if i.val < t then (X.toEuclideanLin v) i else 0‖) := by
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hle 2
          linarith
  refine ⟨h1, ?_⟩
  let yBot : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if t ≤ i.val then (X.toEuclideanLin v) i else 0
  have hW_bot : (sketchedDesign A X t).toEuclideanLin v = (-2 : ℝ) • Aᵀ.toEuclideanLin yBot := by
    have hAX : Aᵀ * X = 0 := (isComplementarySketch_iff.mp hA).2
    have h0 : Aᵀ.toEuclideanLin (X.toEuclideanLin v) = 0 := by
      ext k; change (Aᵀ *ᵥ (X *ᵥ v.ofLp)) k = 0; rw [Matrix.mulVec_mulVec, hAX]; simp
    let yTop : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 fun i : Fin n ↦ if i.val < t then (X.toEuclideanLin v) i else 0
    have hsum_y : yTop + yBot = X.toEuclideanLin v := by
      ext i; by_cases hi : i.val < t
      · simp [yTop, yBot, hi, Nat.not_le.mpr hi]
      · simp [yTop, yBot, hi, Nat.le_of_not_lt hi]
    have hW_top : (sketchedDesign A X t).toEuclideanLin v = (2 : ℝ) • Aᵀ.toEuclideanLin yTop := by
      rw [sketchedDesign_eq_two_sum hAX t]; ext k
      change (((2 : ℝ) • ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t),
        Matrix.vecMulVec (A i) (X i)) *ᵥ v.ofLp) k = 2 * (Aᵀ *ᵥ yTop.ofLp) k
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.sum_apply,
        Matrix.vecMulVec_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, Matrix.transpose_apply,
        yTop]
      rw [Finset.sum_comm, Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i.val < t
      · simp only [hi, ↓reduceIte]
        change ∑ j : Fin p, 2 * (A i k * X i j) * v.ofLp j = 2 * (A i k * (X *ᵥ v.ofLp) i)
        simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · simp [hi]
    have hA_top : Aᵀ.toEuclideanLin yTop = -Aᵀ.toEuclideanLin yBot :=
      eq_neg_of_add_eq_zero_left (by rw [← map_add, hsum_y, h0])
    rw [hW_top, hA_top, smul_neg, neg_smul]
  rw [hW_bot, norm_smul, Real.norm_eq_abs, show |(-2 : ℝ)| = 2 by norm_num]
  refine mul_le_mul_of_nonneg_left ?_ zero_le_two
  rw [← Matrix.vecL2Norm_eq_norm_toLp, ← Matrix.vecL2Norm_eq_norm_toLp]
  exact hA_orth.vecL2Norm_transpose_mulVec_le _

/-! ### 2. Measurability Helpers for Canonical Sketched Maps -/

private theorem measurableSet_posDef_gram (n p : ℕ) :
    MeasurableSet {M : Matrix (Fin n) (Fin p) ℝ | (Mᵀ * M).PosDef} := by
  convert (measurable_gramSym p n).comp continuous_id.matrix_transpose.measurable
    (measurableSet_posDefMatrix p) using 1
  ext M; simp [coe_gramSym]

private theorem measurable_matrix_mul_real {α m l k : Type*} [MeasurableSpace α] [Fintype l]
    {A : α → Matrix m l ℝ} {B : α → Matrix l k ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable (fun a ↦ A a * B a) := by
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum _ fun s _ ↦
    ((Matrix.measurable_apply (i := i) (j := s)).comp hA).mul
      ((Matrix.measurable_apply (i := s) (j := j)).comp hB)

private theorem measurable_sketchedDesign_canonical (n p t : ℕ) :
    Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦ sketchedDesign (canonicalSketch M) M t) := by
  simp_rw [sketchedDesign_def]
  exact measurable_matrix_mul_real
    (measurable_matrix_mul_real
      (continuous_id.matrix_transpose.measurable.comp (measurable_canonicalSketch n p))
      measurable_const)
    measurable_id

private theorem measurable_sketchedInner (n p t : ℕ) :
    Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      ⟪q.1, (sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ.toEuclideanLin
        ((canonicalSketch q.2.1)ᵀ.toEuclideanLin q.2.2)⟫_ℝ) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin p) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      ⟪q.1, (sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ.toEuclideanLin
        ((canonicalSketch q.2.1)ᵀ.toEuclideanLin q.2.2)⟫_ℝ) =
      fun q ↦ ∑ j : Fin p,
        (∑ k : Fin (n - p),
          sketchedDesign (canonicalSketch q.2.1) q.2.1 t k j *
            ∑ i : Fin n, canonicalSketch q.2.1 i k * q.2.2.ofLp i) * q.1.ofLp j := by
    funext q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hm : ((sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ.toEuclideanLin
        ((canonicalSketch q.2.1)ᵀ.toEuclideanLin q.2.2)) j =
      ∑ k : Fin (n - p), sketchedDesign (canonicalSketch q.2.1) q.2.1 t k j *
        ∑ i : Fin n, canonicalSketch q.2.1 i k * q.2.2.ofLp i := by
      change ((sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ *ᵥ
        ((canonicalSketch q.2.1)ᵀ *ᵥ q.2.2.ofLp)) j = _
      simp [Matrix.mulVec, dotProduct]
    rw [← hm]
  rw [heq]
  have hW : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      sketchedDesign (canonicalSketch q.2.1) q.2.1 t) :=
    (measurable_sketchedDesign_canonical n p t).comp (measurable_fst.comp measurable_snd)
  have hA : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      canonicalSketch q.2.1) :=
    (measurable_canonicalSketch n p).comp (measurable_fst.comp measurable_snd)
  have hv : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦ q.1) := measurable_fst
  have hξ : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦ q.2.2) :=
    measurable_snd.comp measurable_snd
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  have hterm1 : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
      ∑ k : Fin (n - p), sketchedDesign (canonicalSketch q.2.1) q.2.1 t k j *
        ∑ i : Fin n, canonicalSketch q.2.1 i k * q.2.2.ofLp i) := by
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    have hWkj := (Matrix.measurable_apply (i := k) (j := j)).comp hW
    have hsumi : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦
        ∑ i : Fin n, canonicalSketch q.2.1 i k * q.2.2.ofLp i) := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
      exact ((Matrix.measurable_apply (i := i) (j := k)).comp hA).mul
        ((continuous_apply i).measurable.comp
          ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).measurable.comp hξ))
    exact hWkj.mul hsumi
  have hterm2 : Measurable (fun q : EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) ↦ q.1.ofLp j) :=
    (continuous_apply j).measurable.comp
      ((PiLp.continuous_ofLp 2 (fun _ : Fin p ↦ ℝ)).measurable.comp hv)
  exact hterm1.mul hterm2

/-! ### 3. Sample-Split Projected Sketched Noise Tail Bounds -/

private theorem measureReal_slice_sketchedNoise_le {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p < n)
    {v₀ : EuclideanSpace ℝ (Fin p)} (hv₀ : ‖v₀‖ = 1) {t : ℕ} (ht1 : 1 ≤ t) (htn : t ≤ n - 1)
    {c_thr B : ℝ} (hc0 : 0 ≤ c_thr) (hB : 0 < B)
    (hB_lo : 4 * (2 * ((min t (n - t) : ℕ) : ℝ) + 20 * Real.log (p : ℝ)) ≤ B)
    (hc_sq : 5 * (2 * B) * Real.log (p : ℝ) ≤
      c_thr ^ 2 * ((t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ))) :
    ((stdGaussianMatrix n p).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))).real
        {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
          c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪v₀, (sketchedDesign (canonicalSketch q.1) q.1 t)ᵀ.toEuclideanLin
              ((canonicalSketch q.1)ᵀ.toEuclideanLin q.2)⟫_ℝ|} ≤
      3 * (p : ℝ) ^ (-5 : ℝ) := by
  let ν_M : Measure (Matrix (Fin n) (Fin p) ℝ) := stdGaussianMatrix n p
  let ν_ε : Measure (EuclideanSpace ℝ (Fin n)) := stdGaussian (EuclideanSpace ℝ (Fin n))
  let P : Measure (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) := ν_M.prod ν_ε
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have ht_lt : t < n := by omega
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) := sub_pos.mpr (by exact_mod_cast ht_lt)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let m : ℕ := min t (n - t)
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  let f_row : Fin m → Fin n := if ht : t ≤ n - t then
    fun i ↦ ⟨i.val, by dsimp [m] at i; omega⟩
  else
    fun i ↦ ⟨t + i.val, by dsimp [m] at i; omega⟩
  have hf_inj : Function.Injective f_row := by
    by_cases ht : t ≤ n - t <;> intro i₁ i₂ h
    · simp only [f_row, ht, ↓reduceDIte, Fin.ext_iff] at h; exact Fin.ext h
    · simp only [f_row, ht, ↓reduceDIte, Fin.ext_iff] at h; ext; omega
  let y_m : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin m) :=
    fun M ↦ (M.submatrix f_row id).toEuclideanLin v₀
  have hy_law : HasLaw y_m (stdGaussian (EuclideanSpace ℝ (Fin m))) ν_M :=
    hasLaw_toEuclideanLin_stdGaussianMatrix
      (hasLaw_submatrix_rows_stdGaussianMatrix hf_inj (HasLaw.id (μ := ν_M))) hv₀
  let G_M : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {M | (Mᵀ * M).PosDef ∧ ‖y_m M‖ ^ 2 < 2 * (m : ℝ) + 20 * Real.log (p : ℝ)}
  have hy_meas : Measurable y_m :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ by
      change Measurable fun M : Matrix (Fin n) (Fin p) ℝ ↦
        ∑ j : Fin p, M (f_row i) j * v₀.ofLp j
      exact Finset.measurable_sum _ fun j _ ↦
        (Matrix.measurable_apply (i := f_row i) (j := j)).mul measurable_const)
  have hGM_meas : MeasurableSet G_M :=
    (measurableSet_posDef_gram n p).inter
      (measurableSet_lt ((continuous_pow 2).measurable.comp
        (continuous_norm.measurable.comp hy_meas)) measurable_const)
  have hGM_compl : ν_M.real G_Mᶜ ≤ (p : ℝ) ^ (-5 : ℝ) := by
    let N₁ : Set (Matrix (Fin n) (Fin p) ℝ) := {M | ¬ (Mᵀ * M).PosDef}
    let N₂ : Set (Matrix (Fin n) (Fin p) ℝ) :=
      {M | 2 * (m : ℝ) + 20 * Real.log (p : ℝ) ≤ ‖y_m M‖ ^ 2}
    have hsub : G_Mᶜ ⊆ N₁ ∪ N₂ := fun M hM ↦ by
      simp only [Set.mem_compl_iff, G_M, Set.mem_ofPred_eq, not_and, not_lt] at hM
      by_cases hpos : (Mᵀ * M).PosDef
      · exact Or.inr (hM hpos)
      · exact Or.inl hpos
    have hN1 : ν_M.real N₁ = 0 := by
      have hae := ae_posDef_gram_stdGaussianMatrix hpn.le (HasLaw.id (μ := ν_M))
      have h0 : ν_M N₁ = 0 := by rwa [ae_iff] at hae
      simp [Measure.real, h0]
    have hN2 : ν_M.real N₂ ≤ (p : ℝ) ^ (-5 : ℝ) := by
      have htail := measureReal_norm_sq_stdGaussian_ge_le_quarter hm1 hy_law (20 * Real.log (p : ℝ))
      refine htail.trans_eq ?_
      rw [show -(20 * Real.log (p : ℝ)) / 4 = (-5 : ℝ) * Real.log (p : ℝ) by ring, mul_comm,
        ← Real.rpow_def_of_pos hp_pos]
    exact (measureReal_mono hsub (measure_ne_top ν_M _)).trans
      ((measureReal_union_le N₁ N₂).trans (by linarith))
  let W_fn : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin n) := fun M ↦
    (canonicalSketch M).toEuclideanLin ((sketchedDesign (canonicalSketch M) M t).toEuclideanLin v₀)
  have hW_meas : Measurable W_fn :=
    (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ by
      change Measurable fun M : Matrix (Fin n) (Fin p) ℝ ↦
        ∑ k : Fin (n - p), canonicalSketch M i k *
          ∑ j : Fin p, sketchedDesign (canonicalSketch M) M t k j * v₀.ofLp j
      exact Finset.measurable_sum _ fun k _ ↦
        ((Matrix.measurable_apply (i := i) (j := k)).comp (measurable_canonicalSketch n p)).mul
          (Finset.measurable_sum _ fun j _ ↦
            ((Matrix.measurable_apply (i := k) (j := j)).comp
              (measurable_sketchedDesign_canonical n p t)).mul measurable_const))
  have hW_bound : ∀ M ∈ G_M, ‖W_fn M‖ ^ 2 ≤ B := fun M ⟨hMpos, hMy⟩ ↦ by
    have hnorm_sq_eq : ‖y_m M‖ ^ 2 =
        if t ≤ n - t then
          ‖WithLp.toLp 2 fun i : Fin n ↦ if i.val < t then (M.toEuclideanLin v₀) i else 0‖ ^ 2
        else
          ‖WithLp.toLp 2 fun i : Fin n ↦ if t ≤ i.val then (M.toEuclideanLin v₀) i else 0‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      by_cases ht : t ≤ n - t
      · simp only [ht, ↓reduceIte, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.val < t)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ i.val < t),
            (if x.val < t then (M.toEuclideanLin v₀) x else 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun i _ ↦ f_row i)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [f_row, ht, ↓reduceDIte]; dsimp [m] at i; omega⟩)
          (fun _ _ _ _ heq ↦ hf_inj heq)
          (fun k hk ↦ ⟨⟨k.val, by dsimp [m]; have := (Finset.mem_filter.mp hk).2; omega⟩,
            Finset.mem_univ _, by ext; simp [f_row, ht]⟩)
          fun i _ ↦ ?_
        have hlt : (f_row i).val < t := by simp only [f_row, ht, ↓reduceDIte]; dsimp [m] at i; omega
        simp only [hlt, ↓reduceIte]; rfl
      · simp only [ht, ↓reduceIte, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ t ≤ i.val)]
        have h0 : ∑ x ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ t ≤ i.val),
            (if t ≤ x.val then (M.toEuclideanLin v₀) x else 0) ^ 2 = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by simp [(Finset.mem_filter.mp hx).2]
        rw [h0, add_zero]
        refine Finset.sum_bij (fun i _ ↦ f_row i)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simp only [f_row, ht, ↓reduceDIte]; omega⟩)
          (fun _ _ _ _ heq ↦ hf_inj heq)
          (fun k hk ↦ ⟨⟨k.val - t, by
            dsimp [m]; have := (Finset.mem_filter.mp hk).2; omega⟩,
            Finset.mem_univ _, by
              ext; simp only [f_row, ht, ↓reduceDIte]
              have := (Finset.mem_filter.mp hk).2; omega⟩)
          fun i _ ↦ ?_
        have hge : t ≤ (f_row i).val := by simp only [f_row, ht, ↓reduceDIte]; omega
        simp only [hge, ↓reduceIte]; rfl
    have hW_le : ‖W_fn M‖ ^ 2 ≤ 4 * ‖y_m M‖ ^ 2 := by
      by_cases ht : t ≤ n - t
      · have hb := (norm_A_sketchedDesign_le hMpos t v₀).1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        have hsub_eq := hnorm_sq_eq
        simp only [ht, ↓reduceIte] at hsub_eq
        rw [← hsub_eq] at hsq
        exact hsq
      · have hb := (norm_A_sketchedDesign_le hMpos t v₀).2
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hb 2
        rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num] at hsq
        have hsub_eq := hnorm_sq_eq
        simp only [ht, ↓reduceIte] at hsub_eq
        rw [← hsub_eq] at hsq
        exact hsq
    exact hW_le.trans ((mul_le_mul_of_nonneg_left hMy.le (by norm_num)).trans hB_lo)
  let s_t : ℝ := √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))))
  have hs_pos : 0 < s_t := by positivity
  let x_thr : ℝ := c_thr / s_t
  have hx_nn : 0 ≤ x_thr := div_nonneg hc0 hs_pos.le
  have hcond := measureReal_prod_cond_inner_stdGaussian_le ν_M hW_meas hGM_meas hB hx_nn hW_bound
  have hcond_le : 2 * Real.exp (-x_thr ^ 2 / (2 * B)) ≤ 2 * (p : ℝ) ^ (-5 : ℝ) := by
    have hx_sq : x_thr ^ 2 = c_thr ^ 2 * ((t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ)) := by
      dsimp [x_thr, s_t]
      rw [div_pow, Real.sq_sqrt (by positivity)]
      field_simp [hn_pos.ne', ht_pos.ne', hnt_pos.ne']
    have hexp : Real.exp (-x_thr ^ 2 / (2 * B)) ≤ (p : ℝ) ^ (-5 : ℝ) := by
      rw [show (p : ℝ) ^ (-5 : ℝ) = Real.exp ((-5 : ℝ) * Real.log (p : ℝ)) by
        rw [mul_comm, ← Real.rpow_def_of_pos hp_pos]]
      refine Real.exp_le_exp.mpr ?_
      have hdiv_le : 5 * Real.log (p : ℝ) ≤ x_thr ^ 2 / (2 * B) := by
        rw [le_div_iff₀ (by positivity)]
        linarith [hx_sq ▸ hc_sq]
      rw [neg_div]
      linarith
    exact mul_le_mul_of_nonneg_left hexp zero_le_two
  have hinner_eq : ∀ (M : Matrix (Fin n) (Fin p) ℝ) (ξ : EuclideanSpace ℝ (Fin n)),
      ⟪v₀, (sketchedDesign (canonicalSketch M) M t)ᵀ.toEuclideanLin
        ((canonicalSketch M)ᵀ.toEuclideanLin ξ)⟫_ℝ = ⟪W_fn M, ξ⟫_ℝ := fun M ξ ↦ by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  let Bad₁ : Set (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) := {q | q.1 ∉ G_M}
  let Bad₂ : Set (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
    {q | q.1 ∈ G_M ∧ x_thr ≤ |⟪W_fn q.1, q.2⟫_ℝ|}
  have hsub : {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
      c_thr < s_t * |⟪v₀, (sketchedDesign (canonicalSketch q.1) q.1 t)ᵀ.toEuclideanLin
        ((canonicalSketch q.1)ᵀ.toEuclideanLin q.2)⟫_ℝ|} ⊆ Bad₁ ∪ Bad₂ := fun q hq ↦ by
    by_cases hqG : q.1 ∈ G_M
    · refine Or.inr ⟨hqG, ?_⟩
      rw [← hinner_eq]
      exact ((div_lt_iff₀ hs_pos).mpr (by simpa [mul_comm] using hq)).le
    · exact Or.inl hqG
  have hBad1 : P.real Bad₁ = ν_M.real G_Mᶜ := by
    have heq : Bad₁ = G_Mᶜ ×ˢ Set.univ := by ext q; simp [Bad₁]
    rw [heq, Measure.real, Measure.real, Measure.prod_prod]
    simp
  exact (measureReal_mono hsub (measure_ne_top P _)).trans
    ((measureReal_union_le Bad₁ Bad₂).trans (by linarith))

private theorem measureReal_sampleSplit_sketchedNoise_of_grid_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p < n)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    {vHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hind_Xε : IndepFun X ε μ) (hv_aem : AEMeasurable vHat μ)
    (hv_unit : ∀ ω, ‖vHat ω‖ = 1) (hind_v : IndepFun vHat (fun ω ↦ (X ω, ε ω)) μ)
    (T : Finset ℕ) (hT_sub : T ⊆ Finset.Icc 1 (n - 1)) {c_thr : ℝ} (hc0 : 0 ≤ c_thr)
    (hc_bound : ∀ t ∈ T, ∃ B > 0,
      4 * (2 * ((min t (n - t) : ℕ) : ℝ) + 20 * Real.log (p : ℝ)) ≤ B ∧
      5 * (2 * B) * Real.log (p : ℝ) ≤
        c_thr ^ 2 * ((t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ))) :
    μ.real {ω | ∃ t ∈ T,
      c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |⟪vHat ω, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
          ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let ν_v : Measure (EuclideanSpace ℝ (Fin p)) := μ.map vHat
  let P : Measure (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) :=
    (stdGaussianMatrix n p).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))
  have : IsProbabilityMeasure ν_v := (Measure.isProbabilityMeasure_map_iff hv_aem).mpr inferInstance
  have hv_law : HasLaw vHat ν_v μ := ⟨hv_aem, rfl⟩
  have hXε_law : HasLaw (fun ω ↦ (X ω, ε ω)) P μ := hind_Xε.hasLaw_prod hX hε
  have hprod_law : HasLaw (fun ω ↦ (vHat ω, (X ω, ε ω))) (ν_v.prod P) μ :=
    hind_v.hasLaw_prod hv_law hXε_law
  let E : Set (EuclideanSpace ℝ (Fin p) ×
      (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n))) :=
    {q | ∃ t ∈ T, c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
      |⟪q.1, (sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ.toEuclideanLin
        ((canonicalSketch q.2.1)ᵀ.toEuclideanLin q.2.2)⟫_ℝ|}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ t ∈ T, {q : EuclideanSpace ℝ (Fin p) ×
        (Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n)) |
        c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪q.1, (sketchedDesign (canonicalSketch q.2.1) q.2.1 t)ᵀ.toEuclideanLin
            ((canonicalSketch q.2.1)ᵀ.toEuclideanLin q.2.2)⟫_ℝ|} := by
      ext q; simp [E]
    rw [heq]
    exact Finset.measurableSet_biUnion T fun t _ ↦
      measurableSet_lt measurable_const
        (measurable_const.mul (continuous_abs.measurable.comp (measurable_sketchedInner n p t)))
  have hmap_eq : μ {ω | ∃ t ∈ T,
      c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |⟪vHat ω, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
          ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} =
      (ν_v.prod P) E := by
    rw [← hprod_law.map_eq, Measure.map_apply_of_aemeasurable hprod_law.aemeasurable hE_meas]; rfl
  have hae_v : ∀ᵐ v₀ ∂ν_v, ‖v₀‖ = 1 := by
    have hms : MeasurableSet {v : EuclideanSpace ℝ (Fin p) | ‖v‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [ae_map_iff hv_aem hms]
    exact Filter.Eventually.of_forall hv_unit
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hslice_ae : ∀ᵐ v₀ ∂ν_v,
      (∫⁻ q, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v₀, q) ∂P) ≤
        ENNReal.ofReal (3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ)) :=
    hae_v.mono fun v₀ hv₀ ↦ by
      have hsec_eq : (fun q ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (v₀, q)) =
          (Prod.mk v₀ ⁻¹' E).indicator
            (1 : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) → ℝ≥0∞) := by
        funext q; by_cases hq : (v₀, q) ∈ E <;> simp [hq]
      have hsec_meas : MeasurableSet (Prod.mk v₀ ⁻¹' E) :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      rw [hsec_eq, lintegral_indicator_one hsec_meas, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsub : Prod.mk v₀ ⁻¹' E = ⋃ t ∈ T,
          {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
            c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪v₀, (sketchedDesign (canonicalSketch q.1) q.1 t)ᵀ.toEuclideanLin
                ((canonicalSketch q.1)ᵀ.toEuclideanLin q.2)⟫_ℝ|} := by
        ext q; simp [E]
      have hpt : ∀ t ∈ T, P.real {q : Matrix (Fin n) (Fin p) ℝ × EuclideanSpace ℝ (Fin n) |
          c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪v₀, (sketchedDesign (canonicalSketch q.1) q.1 t)ᵀ.toEuclideanLin
              ((canonicalSketch q.1)ᵀ.toEuclideanLin q.2)⟫_ℝ|} ≤
          3 * (p : ℝ) ^ (-5 : ℝ) := fun t ht ↦ by
        obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp (hT_sub ht)
        obtain ⟨B, hB, hB_lo, hc_sq⟩ := hc_bound t ht
        exact measureReal_slice_sketchedNoise_le hp2 hpn hv₀ ht1 htn hc0 hB hB_lo hc_sq
      have hcard : (T.card : ℝ) ≤ (n : ℝ) := by
        have hle : T.card ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card hT_sub
        rw [Nat.card_Icc] at hle
        exact_mod_cast hle.trans (by omega : n - 1 + 1 - 1 ≤ n)
      calc P.real (Prod.mk v₀ ⁻¹' E)
          ≤ ∑ t ∈ T, P.real {q | c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪v₀, (sketchedDesign (canonicalSketch q.1) q.1 t)ᵀ.toEuclideanLin
                ((canonicalSketch q.1)ᵀ.toEuclideanLin q.2)⟫_ℝ|} :=
            (measureReal_mono hsub.le (measure_ne_top P _)).trans
              (measureReal_biUnion_finset_le T _)
        _ ≤ (T.card : ℝ) * (3 * (p : ℝ) ^ (-5 : ℝ)) :=
            (Finset.sum_le_sum hpt).trans_eq (by simp)
        _ ≤ 3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
            have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 3 * (p : ℝ) ^ (-5 : ℝ))
            linarith
  have htonelli : (ν_v.prod P) E ≤ ENNReal.ofReal (3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ)) := by
    rw [← lintegral_indicator_one hE_meas,
      lintegral_prod _ (measurable_one.indicator hE_meas).aemeasurable]
    refine (lintegral_mono_ae hslice_ae).trans ?_
    simp
  rw [Measure.real, hmap_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Sample-split projected sketched noise supremum tail bounds on `burnInGrid n α` and across
`Finset.Icc 1 (n - 1)` (`cpreg.tex:1111-1119`). -/
theorem measureReal_sampleSplit_sketchedNoise_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p < n)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    {vHat : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ)
    (hind_Xε : IndepFun X ε μ) (hv_aem : AEMeasurable vHat μ)
    (hv_unit : ∀ ω, ‖vHat ω‖ = 1) (hind_v : IndepFun vHat (fun ω ↦ (X ω, ε ω)) μ) :
    (∀ {α : ℝ}, 0 < α → α < 1 / 2 → Real.log (p : ℝ) ≤ α * (n : ℝ) →
      μ.real {ω | ∃ t ∈ burnInGrid n α,
        (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪vHat ω, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
              ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} ≤
        3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ)) ∧
    μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1),
      96 * Real.log (p : ℝ) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪vHat ω, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
  have hmin_prod : ∀ t ∈ Finset.Icc 1 (n - 1),
      ((min t (n - t) : ℕ) : ℝ) / 2 ≤ (t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ) := fun t ht ↦ by
    obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
    have ht_lt : t < n := by omega
    rw [div_le_div_iff₀ zero_lt_two hn_pos]
    by_cases hle : t ≤ n - t
    · have hm : ((min t (n - t) : ℕ) : ℝ) = (t : ℝ) := by exact_mod_cast Nat.min_eq_left hle
      have hnt : (n : ℝ) ≤ 2 * ((n : ℝ) - (t : ℝ)) := by
        have : (t : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
          rw [← Nat.cast_sub ht_lt.le]; exact_mod_cast hle
        linarith
      rw [hm]; nlinarith [show (0 : ℝ) ≤ (t : ℝ) by positivity]
    · have hm : ((min t (n - t) : ℕ) : ℝ) = (n : ℝ) - (t : ℝ) := by
        rw [Nat.min_eq_right (Nat.le_of_not_ge hle), Nat.cast_sub ht_lt.le]
      have ht2 : (n : ℝ) ≤ 2 * (t : ℝ) := by
        have : (n : ℝ) - (t : ℝ) ≤ (t : ℝ) := by
          rw [← Nat.cast_sub ht_lt.le]; exact_mod_cast Nat.le_of_not_ge hle
        linarith
      rw [hm]; nlinarith [show (0 : ℝ) ≤ (n : ℝ) - (t : ℝ) by linarith]
  refine ⟨fun {α} hα0 hα_half hlog ↦ ?_, ?_⟩
  · have hα_prod_pos : 0 < α * (1 - α) := mul_pos hα0 (by linarith)
    have hα_prod_le : α * (1 - α) ≤ 1 / 4 := by nlinarith [sq_nonneg (α - 1 / 2)]
    refine measureReal_sampleSplit_sketchedNoise_of_grid_le hp2 hpn hX hε hind_Xε hv_aem hv_unit
      hind_v (burnInGrid n α) (fun t ht ↦ Finset.mem_Icc.mpr (mem_burnInGrid_iff.mp ht).1)
      (by positivity) fun t ht ↦ ?_
    obtain ⟨ht_icc, ht_lo, ht_hi⟩ := mem_burnInGrid_iff.mp ht
    have ht_lt : t < n := by omega
    let m := min t (n - t)
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hlog_le_m : Real.log (p : ℝ) ≤ (m : ℝ) := by
      have hm_ge : α * (n : ℝ) ≤ (m : ℝ) := by
        by_cases hle : t ≤ n - t
        · simpa [m, Nat.min_eq_left hle] using ht_lo
        · have hm_eq : (m : ℝ) = (n : ℝ) - (t : ℝ) := by
            dsimp [m]; rw [Nat.min_eq_right (Nat.le_of_not_ge hle), Nat.cast_sub ht_lt.le]
          rw [hm_eq]; linarith
      exact hlog.trans hm_ge
    refine ⟨88 * (m : ℝ), by positivity, by linarith, ?_⟩
    have hc_sq_ge : 2304 * Real.log (p : ℝ) ≤
        ((24 / √(α * (1 - α))) * √(Real.log (p : ℝ))) ^ 2 := by
      rw [mul_pow, div_pow, Real.sq_sqrt hα_prod_pos.le, Real.sq_sqrt hlog_pos.le]
      have hdiv : 4 ≤ 1 / (α * (1 - α)) := (le_div_iff₀ hα_prod_pos).mpr (by linarith)
      have hmul : (24 : ℝ) ^ 2 / (α * (1 - α)) * Real.log (p : ℝ) =
          (576 * (1 / (α * (1 - α)))) * Real.log (p : ℝ) := by ring
      rw [hmul]
      nlinarith
    have hm_prod := hmin_prod t (Finset.mem_Icc.mpr ht_icc)
    calc 5 * (2 * (88 * (m : ℝ))) * Real.log (p : ℝ)
        = 880 * (m : ℝ) * Real.log (p : ℝ) := by ring
      _ ≤ 1152 * (m : ℝ) * Real.log (p : ℝ) := by
          have : 0 ≤ (m : ℝ) * Real.log (p : ℝ) := by positivity
          linarith
      _ = (2304 * Real.log (p : ℝ)) * ((m : ℝ) / 2) := by ring
      _ ≤ ((24 / √(α * (1 - α))) * √(Real.log (p : ℝ))) ^ 2 *
            ((t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ)) :=
          mul_le_mul hc_sq_ge hm_prod (by positivity) (by positivity)
  · have h1_le_2log : 1 ≤ 2 * Real.log (p : ℝ) := by
      have hexp4 : Real.exp 1 ≤ (4 : ℝ) := by linarith [Real.exp_one_lt_d9]
      have hlog4 : (1 : ℝ) ≤ Real.log (2 ^ 2) := by
        simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) (by norm_num [hexp4] :
          Real.exp 1 ≤ (2 : ℝ) ^ 2)
      rw [Real.log_pow, Nat.cast_ofNat] at hlog4
      exact hlog4.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log zero_lt_two (by exact_mod_cast hp2)) zero_le_two)
    refine measureReal_sampleSplit_sketchedNoise_of_grid_le hp2 hpn hX hε hind_Xε hv_aem hv_unit
      hind_v (Finset.Icc 1 (n - 1)) Subset.rfl (by positivity) fun t ht ↦ ?_
    obtain ⟨ht1, htn⟩ := Finset.mem_Icc.mp ht
    let m := min t (n - t)
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
    have hlog_le : Real.log (p : ℝ) ≤ (m : ℝ) * Real.log (p : ℝ) :=
      le_mul_of_one_le_left hlog_pos.le hm_real
    have hm_le : (m : ℝ) ≤ 2 * (m : ℝ) * Real.log (p : ℝ) := by
      nlinarith [show (0 : ℝ) ≤ (m : ℝ) by positivity]
    refine ⟨96 * (m : ℝ) * Real.log (p : ℝ), by positivity, by linarith, ?_⟩
    have hm_prod := hmin_prod t ht
    calc 5 * (2 * (96 * (m : ℝ) * Real.log (p : ℝ))) * Real.log (p : ℝ)
        = 960 * (m : ℝ) * Real.log (p : ℝ) ^ 2 := by ring
      _ ≤ 4608 * (m : ℝ) * Real.log (p : ℝ) ^ 2 := by
          have : 0 ≤ (m : ℝ) * Real.log (p : ℝ) ^ 2 := by positivity
          linarith
      _ = (96 * Real.log (p : ℝ)) ^ 2 * ((m : ℝ) / 2) := by ring
      _ ≤ (96 * Real.log (p : ℝ)) ^ 2 * ((t : ℝ) * ((n : ℝ) - (t : ℝ)) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hm_prod (sq_nonneg _)

/-- Sketched Gaussian noise `ℓ_∞` tail bound over `burnInGrid n α` (`cpreg.tex:945-958`). -/
theorem measureReal_burnInGrid_sketchedNoise_linf_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (hp2 : 2 ≤ p) (hpn : p < n) {α : ℝ} (hα0 : 0 < α)
    (hα_half : α < 1 / 2) (hlog : Real.log (p : ℝ) ≤ α * (n : ℝ))
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} {ε : Ω → EuclideanSpace ℝ (Fin n)}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin n))) μ) (hind : IndepFun X ε μ) :
    μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|} ≤
      3 * (n : ℝ) * (p : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let e : Fin p → EuclideanSpace ℝ (Fin p) := fun j ↦ EuclideanSpace.single j 1
  have he_norm : ∀ j : Fin p, ‖e j‖ = 1 := fun j ↦ by simp [e]
  have he_inner : ∀ (j : Fin p) (w : EuclideanSpace ℝ (Fin p)), ⟪e j, w⟫_ℝ = w j := fun j w ↦ by
    simp [e, PiLp.inner_apply, PiLp.single_apply]
  have hsub : {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
      (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|} ⊆
      ⋃ j : Fin p, {ω | ∃ t ∈ burnInGrid n α,
        (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪e j, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
              ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} := by
    intro ω ⟨t, ht, j, hlt⟩
    refine Set.mem_iUnion.mpr ⟨j, t, ht, ?_⟩
    simpa [he_inner j _] using hlt
  have hpt : ∀ j : Fin p, μ.real {ω | ∃ t ∈ burnInGrid n α,
      (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪e j, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
            ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} ≤
      3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := fun j ↦
    (measureReal_sampleSplit_sketchedNoise_ge_le hp2 hpn hX hε hind aemeasurable_const
      (fun _ ↦ he_norm j) (indepFun_const_left (e j) (fun ω ↦ (X ω, ε ω)))).1
      hα0 hα_half hlog
  calc μ.real {ω | ∃ t ∈ burnInGrid n α, ∃ j : Fin p,
        (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
              ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))) j|}
      ≤ ∑ j ∈ (Finset.univ : Finset (Fin p)), μ.real {ω | ∃ t ∈ burnInGrid n α,
          (24 / √(α * (1 - α))) * √(Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪e j, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ.toEuclideanLin
                ((canonicalSketch (X ω))ᵀ.toEuclideanLin (ε ω))⟫_ℝ|} :=
        (measureReal_mono hsub (measure_ne_top μ _)).trans (by
          simpa using measureReal_biUnion_finset_le (Finset.univ : Finset (Fin p)) _)
    _ ≤ ∑ _j ∈ (Finset.univ : Finset (Fin p)), 3 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = 3 * (n : ℝ) * (p : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by simp; ring

/-! ### 4. Off-Support Spherical Symmetry and `ℓ_∞` Sketched Gram Tail Bound -/

/-- Off-support `O(d)`-invariant spherical `ℓ_∞` tail bound for `(W_t^\top W_z θ)_{S^c}`
across `1 ≤ t ≤ n - 1` (`cpreg.tex:939-944`). -/
theorem measureReal_offSupport_sketchedGram_linf_ge_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p z : ℕ} (hp2 : 2 ≤ p) (hpn : p < n)
    {θ : EuclideanSpace ℝ (Fin p)}
    (hd_log : 96 * Real.log (p : ℝ) ≤ (((l0Support θ)ᶜ).card : ℝ))
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ j ∈ (l0Support θ)ᶜ,
      (5 * √(Real.log (p : ℝ)) / √((((l0Support θ)ᶜ).card : ℝ))) *
        ‖restrictVec (l0Support θ)ᶜ
          (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
        |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ≤
      2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  classical
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let S := l0Support θ
  let d := Sᶜ.card
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by exact_mod_cast hp2)
  have hd_pos_real : (0 : ℝ) < (d : ℝ) := lt_of_lt_of_le (by positivity) hd_log
  have hd1 : 1 ≤ d := Nat.cast_pos.mp hd_pos_real
  have hdp : d ≤ p := by simpa [d] using Finset.card_le_univ Sᶜ
  let emb : Fin d ↪o Fin p := Sᶜ.orderEmbOfFin rfl
  let P_S : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun j ↦ if j ∈ S then 1 else 0
  let E : Matrix (Fin p) (Fin d) ℝ := Matrix.of fun j i ↦ if emb i = j then 1 else 0
  have hEtE : Eᵀ * E = 1 := by
    ext i₁ i₂
    simp only [E, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (emb i₁) (fun j _ hj ↦ by simp [Ne.symm hj])
      (fun h ↦ False.elim (h (Finset.mem_univ _)))]
    simp [emb.injective.eq_iff, eq_comm]
  have hEEt : E * Eᵀ = 1 - P_S := by
    ext j₁ j₂
    simp only [E, P_S, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.sub_apply,
      Matrix.one_apply, Matrix.diagonal_apply]
    by_cases hj : j₁ = j₂
    · subst hj; simp only [↓reduceIte]
      by_cases hjS : j₁ ∈ S
      · simp only [hjS, ↓reduceIte, sub_self]
        exact Finset.sum_eq_zero fun i _ ↦ by
          have hne : emb i ≠ j₁ := fun h ↦
            Finset.mem_compl.mp (h ▸ Finset.orderEmbOfFin_mem Sᶜ rfl i) hjS
          simp [hne]
      · simp only [hjS, ↓reduceIte, sub_zero]
        have hmem : j₁ ∈ Set.range emb := by
          rw [Finset.range_orderEmbOfFin Sᶜ rfl]; exact Finset.mem_compl.mpr hjS
        obtain ⟨i₀, hi₀⟩ := hmem
        rw [Finset.sum_eq_single i₀ (fun i _ hi ↦ by
            have hne : emb i ≠ j₁ := fun h ↦ hi (emb.injective (h.trans hi₀.symm))
            simp [hne])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp [hi₀]
    · simp only [hj, ↓reduceIte, sub_zero]
      exact Finset.sum_eq_zero fun i _ ↦ by
        by_cases h1 : emb i = j₁
        · simp [h1, hj]
        · simp [h1]
  have hPE : P_S * E = 0 := by
    ext j i
    simp only [P_S, E, Matrix.mul_apply, Matrix.of_apply, Matrix.zero_apply]
    by_cases hjS : j ∈ S
    · exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : j = k
        · subst hkj
          have hne : emb i ≠ j := fun h ↦
            Finset.mem_compl.mp (h ▸ Finset.orderEmbOfFin_mem Sᶜ rfl i) hjS
          simp [hne]
        · simp [hkj]
    · exact Finset.sum_eq_zero fun k _ ↦ by
        by_cases hkj : j = k
        · subst hkj; simp [hjS]
        · simp [hkj]
  have hEP : Eᵀ * P_S = 0 := by
    have hP_tr : P_Sᵀ = P_S := Matrix.diagonal_transpose _
    simpa [Matrix.transpose_mul, hP_tr] using congrArg Matrix.transpose hPE
  have hPP : P_S * P_S = P_S := by
    rw [Matrix.diagonal_mul_diagonal]; congr 1; ext j; by_cases hj : j ∈ S <;> simp [hj]
  have hEtθ : Eᵀ.toEuclideanLin θ = 0 := by
    ext i; change (Eᵀ *ᵥ θ.ofLp) i = 0
    simp only [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
    exact Finset.sum_eq_zero fun j _ ↦ by
      by_cases h : emb i = j
      · have hj0 : θ j = 0 := by
          by_contra hne
          exact Finset.mem_compl.mp (h ▸ Finset.orderEmbOfFin_mem Sᶜ rfl i)
            (mem_l0Support_iff.mpr hne)
        simp [h, hj0]
      · simp [h]
  have hPθ : P_S.toEuclideanLin θ = θ := by
    ext j; change (P_S *ᵥ θ.ofLp) j = θ j
    rw [Matrix.mulVec_diagonal]
    by_cases hj : j ∈ S
    · simp [hj]
    · have hj0 : θ j = 0 := by
        by_contra hne; exact hj (mem_l0Support_iff.mpr hne)
      simp [hj, hj0]
  let mkQ : Matrix.orthogonalGroup (Fin d) ℝ → Matrix.orthogonalGroup (Fin p) ℝ := fun U ↦
    let Qm : Matrix (Fin p) (Fin p) ℝ := P_S + E * U.1 * Eᵀ
    have hQtQ : Qmᵀ * Qm = 1 := by
      have hUU : U.1ᵀ * U.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using U.2.1
      have hQ_tr : Qmᵀ = P_S + E * U.1ᵀ * Eᵀ := by
        simp [Qm, P_S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hQ_tr]
      calc (P_S + E * U.1ᵀ * Eᵀ) * (P_S + E * U.1 * Eᵀ)
          = P_S * P_S + P_S * (E * U.1 * Eᵀ) + (E * U.1ᵀ * Eᵀ) * P_S +
              (E * U.1ᵀ * Eᵀ) * (E * U.1 * Eᵀ) := by noncomm_ring
        _ = P_S + 0 + 0 + E * (U.1ᵀ * (Eᵀ * E) * U.1) * Eᵀ := by
              rw [hPP, show P_S * (E * U.1 * Eᵀ) = (P_S * E) * U.1 * Eᵀ by simp [Matrix.mul_assoc],
                hPE, Matrix.zero_mul, Matrix.zero_mul,
                show (E * U.1ᵀ * Eᵀ) * P_S = E * U.1ᵀ * (Eᵀ * P_S) by simp [Matrix.mul_assoc],
                hEP, Matrix.mul_zero]
              congr 1; simp [Matrix.mul_assoc]
        _ = P_S + E * Eᵀ := by rw [hEtE, Matrix.mul_one, hUU, Matrix.mul_one]; abel
        _ = 1 := by rw [hEEt]; abel
    ⟨Qm, Unitary.mem_iff.mpr ⟨by simpa [Matrix.star_eq_conjTranspose] using hQtQ,
      by simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp hQtQ⟩⟩
  have hQ_fix : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ, (mkQ U).1ᵀ.toEuclideanLin θ = θ :=
    fun U ↦ by
      have hQ_tr : (mkQ U).1ᵀ = P_S + E * U.1ᵀ * Eᵀ := by
        simp [mkQ, P_S, Matrix.transpose_add, Matrix.transpose_mul, Matrix.mul_assoc]
      have hmul : (E * U.1ᵀ * Eᵀ).toEuclideanLin θ =
          E.toEuclideanLin (U.1ᵀ.toEuclideanLin (Eᵀ.toEuclideanLin θ)) := by
        ext j; simp only [Matrix.toLpLin_apply, Matrix.mul_assoc]
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hadd : (P_S + E * U.1ᵀ * Eᵀ).toEuclideanLin θ =
          P_S.toEuclideanLin θ + (E * U.1ᵀ * Eᵀ).toEuclideanLin θ := by
        ext j; simp [Matrix.toLpLin_apply]
      rw [hQ_tr, hadd, hPθ, hmul, hEtθ, map_zero, map_zero, add_zero]
  have hEtQ : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ, Eᵀ * (mkQ U).1 = U.1 * Eᵀ := fun U ↦ by
    calc Eᵀ * (P_S + E * U.1 * Eᵀ) = Eᵀ * P_S + (Eᵀ * E) * U.1 * Eᵀ := by
          simp [Matrix.mul_add, Matrix.mul_assoc]
      _ = U.1 * Eᵀ := by rw [hEP, hEtE, zero_add, Matrix.one_mul]
  let δ : ℝ := 2 * (p : ℝ) ^ (-6 : ℝ)
  have hδ_ge : Real.exp (-(d : ℝ) / 16) ≤ δ := by
    have hle : -(d : ℝ) / 16 ≤ -6 * Real.log (p : ℝ) := by linarith
    have hexp : Real.exp (-(d : ℝ) / 16) ≤ (p : ℝ) ^ (-6 : ℝ) :=
      (Real.exp_le_exp.mpr hle).trans_eq (by
        rw [show (-6 : ℝ) * Real.log (p : ℝ) = Real.log (p : ℝ) * (-6 : ℝ) by ring,
          ← Real.rpow_def_of_pos hp_pos])
    exact hexp.trans (by linarith [Real.rpow_nonneg hp_pos.le (-6 : ℝ)])
  have hc_le : √(4 * Real.log (2 / δ) / (d : ℝ)) ≤ 5 * √(Real.log (p : ℝ)) / √(d : ℝ) := by
    have h2div : 2 / δ = (p : ℝ) ^ (6 : ℝ) := by
      dsimp [δ]; rw [div_eq_iff (by positivity)]
      calc (2 : ℝ) = 2 * ((p : ℝ) ^ (6 : ℝ) * (p : ℝ) ^ (-6 : ℝ)) := by
            rw [← Real.rpow_add hp_pos, add_neg_cancel, Real.rpow_zero, mul_one]
        _ = (p : ℝ) ^ (6 : ℝ) * (2 * (p : ℝ) ^ (-6 : ℝ)) := by ring
    have hlog_eq : Real.log (2 / δ) = 6 * Real.log (p : ℝ) := by
      rw [h2div, Real.log_rpow hp_pos]
    have h5_eq : 5 * √(Real.log (p : ℝ)) / √(d : ℝ) = √(25 * Real.log (p : ℝ) / (d : ℝ)) := by
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
        show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hlog_eq, h5_eq]
    exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by linarith) hd_pos_real.le)
  have hdδ_le : (d : ℝ) * δ ≤ 2 * (p : ℝ) ^ (-5 : ℝ) := by
    have hdp_real : (d : ℝ) ≤ (p : ℝ) := by exact_mod_cast hdp
    calc (d : ℝ) * δ ≤ (p : ℝ) * (2 * (p : ℝ) ^ (-6 : ℝ)) :=
          mul_le_mul_of_nonneg_right hdp_real (by positivity)
      _ = 2 * ((p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (-6 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = 2 * (p : ℝ) ^ (-5 : ℝ) := by rw [← Real.rpow_add hp_pos]; norm_num
  let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
  have hNull_zero : μ.real NullPos = 0 := by
    have hae := ae_posDef_gram_stdGaussianMatrix hpn.le hX
    have h0 : μ NullPos = 0 := by rwa [ae_iff] at hae
    simp [Measure.real, h0]
  have hpt_t : ∀ t ∈ Finset.Icc 1 (n - 1),
      μ.real {ω | ∃ j ∈ Sᶜ,
        (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
          ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
          |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ≤
        2 * (p : ℝ) ^ (-5 : ℝ) := fun t _ ↦ by
    let V_fn : Matrix (Fin n) (Fin p) ℝ → EuclideanSpace ℝ (Fin d) := fun M ↦
      if (Mᵀ * M).PosDef then
        Eᵀ.toEuclideanLin (((sketchedDesign (canonicalSketch M) M t)ᵀ *
          sketchedDesign (canonicalSketch M) M z).toEuclideanLin θ)
      else 0
    have hV_meas : Measurable V_fn := by
      have hWt : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
          (sketchedDesign (canonicalSketch M) M t)ᵀ) :=
        continuous_id.matrix_transpose.measurable.comp (measurable_sketchedDesign_canonical n p t)
      have hWz : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
          sketchedDesign (canonicalSketch M) M z) :=
        measurable_sketchedDesign_canonical n p z
      have hP : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
          (sketchedDesign (canonicalSketch M) M t)ᵀ *
            sketchedDesign (canonicalSketch M) M z) :=
        measurable_matrix_mul_real hWt hWz
      have hbr : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
          Eᵀ.toEuclideanLin (((sketchedDesign (canonicalSketch M) M t)ᵀ *
            sketchedDesign (canonicalSketch M) M z).toEuclideanLin θ)) := by
        refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i ↦ ?_)
        change Measurable fun M : Matrix (Fin n) (Fin p) ℝ ↦
          ∑ j : Fin p, E j i *
            ∑ l : Fin p, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
              sketchedDesign (canonicalSketch M) M z) j l * θ.ofLp l
        refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
        exact Finset.measurable_sum _ fun l _ ↦
          ((Matrix.measurable_apply (i := j) (j := l)).comp hP).mul measurable_const
      exact Measurable.ite (measurableSet_posDef_gram n p) hbr measurable_const
    have hV_orth : ∀ (U : Matrix.orthogonalGroup (Fin d) ℝ) (M : Matrix (Fin n) (Fin p) ℝ),
        V_fn (M * (mkQ U).1ᵀ) = U.1.toEuclideanLin (V_fn M) := fun U M ↦ by
      let Q := mkQ U
      have hQQ : Q.1ᵀ * Q.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using Q.2.1
      have hQQt : Q.1 * Q.1ᵀ = 1 := by simpa [Matrix.star_eq_conjTranspose] using Q.2.2
      have hQdet : IsUnit Q.1.det := by
        have h := congrArg Matrix.det hQQt; rw [Matrix.det_mul, Matrix.det_one] at h
        exact IsUnit.of_mul_eq_one _ h
      have hQtdet : IsUnit Q.1ᵀ.det := by rw [Matrix.det_transpose]; exact hQdet
      have hgram_rel : (M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ) = Q.1 * (Mᵀ * M) * Q.1ᵀ := by
        rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
      have hpos_iff : ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)).PosDef ↔ (Mᵀ * M).PosDef := by
        constructor
        · intro hMQ
          have hrel : Mᵀ * M = Q.1ᵀ * ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)) * Q.1 := by
            rw [hgram_rel]
            calc Mᵀ * M = (Q.1ᵀ * Q.1) * (Mᵀ * M) * (Q.1ᵀ * Q.1) := by
                  rw [hQQ, Matrix.one_mul, Matrix.mul_one]
              _ = Q.1ᵀ * (Q.1 * (Mᵀ * M) * Q.1ᵀ) * Q.1 := by simp [Matrix.mul_assoc]
          have hrel' : Mᵀ * M = Q.1ᵀ * ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)) * Q.1 := hrel
          rw [hrel']
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hMQ.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
              ((Matrix.isUnit_iff_isUnit_det _).mpr hQtdet))
        · intro hM
          rw [hgram_rel]
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            hM.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit
              ((Matrix.isUnit_iff_isUnit_det _).mpr hQdet))
      by_cases hpos : (Mᵀ * M).PosDef
      · have hpos' : ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)).PosDef := hpos_iff.mpr hpos
        change (if ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)).PosDef then _ else 0) =
          U.1.toEuclideanLin (if (Mᵀ * M).PosDef then _ else 0)
        simp only [hpos, hpos', ↓reduceIte]
        have hP_eq : canonicalSketch (M * Q.1ᵀ) * (canonicalSketch (M * Q.1ᵀ))ᵀ =
            canonicalSketch M * (canonicalSketch M)ᵀ := by
          rw [(isComplementarySketch_canonicalSketch hpos').mul_transpose_eq_one_sub hpos',
            (isComplementarySketch_canonicalSketch hpos).mul_transpose_eq_one_sub hpos]
          congr 1
          rw [hgram_rel, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv hQQt,
            Matrix.inv_eq_right_inv hQQ]
          calc (M * Q.1ᵀ) * (Q.1 * ((Mᵀ * M)⁻¹ * Q.1ᵀ)) * (M * Q.1ᵀ)ᵀ
              = M * (Q.1ᵀ * Q.1) * (Mᵀ * M)⁻¹ * (Q.1ᵀ * Q.1) * Mᵀ := by
                rw [Matrix.transpose_mul, Matrix.transpose_transpose]; simp [Matrix.mul_assoc]
            _ = M * (Mᵀ * M)⁻¹ * Mᵀ := by rw [hQQ, Matrix.mul_one, Matrix.mul_one]
        have hWtWz : (sketchedDesign (canonicalSketch (M * Q.1ᵀ)) (M * Q.1ᵀ) t)ᵀ *
              sketchedDesign (canonicalSketch (M * Q.1ᵀ)) (M * Q.1ᵀ) z =
            Q.1 * ((sketchedDesign (canonicalSketch M) M t)ᵀ *
              sketchedDesign (canonicalSketch M) M z) * Q.1ᵀ := by
          simp only [sketchedDesign_def]
          calc ((canonicalSketch (M * Q.1ᵀ))ᵀ * signFlipDiag n t * (M * Q.1ᵀ))ᵀ *
                ((canonicalSketch (M * Q.1ᵀ))ᵀ * signFlipDiag n z * (M * Q.1ᵀ))
              = Q.1 * Mᵀ * signFlipDiag n t *
                  (canonicalSketch (M * Q.1ᵀ) * (canonicalSketch (M * Q.1ᵀ))ᵀ) *
                  signFlipDiag n z * M * Q.1ᵀ := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                  signFlipDiag_transpose, Matrix.mul_assoc]
            _ = Q.1 * Mᵀ * signFlipDiag n t * (canonicalSketch M * (canonicalSketch M)ᵀ) *
                  signFlipDiag n z * M * Q.1ᵀ := by rw [hP_eq]
            _ = Q.1 * (((canonicalSketch M)ᵀ * signFlipDiag n t * M)ᵀ *
                  ((canonicalSketch M)ᵀ * signFlipDiag n z * M)) * Q.1ᵀ := by
                simp only [Matrix.transpose_mul, Matrix.transpose_transpose,
                  signFlipDiag_transpose, Matrix.mul_assoc]
        rw [hWtWz]
        have hlin1 : (Q.1 * ((sketchedDesign (canonicalSketch M) M t)ᵀ *
              sketchedDesign (canonicalSketch M) M z) * Q.1ᵀ).toEuclideanLin θ =
            Q.1.toEuclideanLin (((sketchedDesign (canonicalSketch M) M t)ᵀ *
              sketchedDesign (canonicalSketch M) M z).toEuclideanLin (Q.1ᵀ.toEuclideanLin θ)) := by
          ext j
          change ((Q.1 * ((sketchedDesign (canonicalSketch M) M t)ᵀ *
            sketchedDesign (canonicalSketch M) M z) * Q.1ᵀ) *ᵥ θ.ofLp) j =
            (Q.1 *ᵥ (((sketchedDesign (canonicalSketch M) M t)ᵀ *
              sketchedDesign (canonicalSketch M) M z) *ᵥ (Q.1ᵀ *ᵥ θ.ofLp))) j
          rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        rw [hlin1, hQ_fix U]
        have hlin2 : ∀ w : EuclideanSpace ℝ (Fin p),
            Eᵀ.toEuclideanLin (Q.1.toEuclideanLin w) =
              U.1.toEuclideanLin (Eᵀ.toEuclideanLin w) := fun w ↦ by
          ext i; simp only [Matrix.toLpLin_apply]
          rw [Matrix.mulVec_mulVec, hEtQ U, ← Matrix.mulVec_mulVec]
        exact hlin2 _
      · have hpos' : ¬ ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)).PosDef := fun h ↦ hpos (hpos_iff.mp h)
        change (if ((M * Q.1ᵀ)ᵀ * (M * Q.1ᵀ)).PosDef then _ else 0) =
          U.1.toEuclideanLin (if (Mᵀ * M).PosDef then _ else 0)
        simp only [hpos, hpos', ↓reduceIte, map_zero]
    have horth_law : ∀ U : Matrix.orthogonalGroup (Fin d) ℝ,
        HasLaw (fun ω ↦ U.1.toEuclideanLin (V_fn (X ω))) (μ.map (fun ω ↦ V_fn (X ω))) μ :=
      fun U ↦ by
        let Q := mkQ U
        have hQ_orth : (Q.1ᵀ)ᵀ * Q.1ᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Q.2.2
        have hX_rot : HasLaw (fun ω ↦ X ω * Q.1ᵀ) (stdGaussianMatrix n p) μ :=
          (measurePreserving_mul_right_stdGaussianMatrix (m := n) hQ_orth).hasLaw.comp hX
        have heq_fn : (fun ω ↦ U.1.toEuclideanLin (V_fn (X ω))) =
            fun ω ↦ V_fn (X ω * Q.1ᵀ) := by
          funext ω; exact (hV_orth U (X ω)).symm
        rw [heq_fn]
        refine ⟨hV_meas.comp_aemeasurable hX_rot.aemeasurable, ?_⟩
        change μ.map (V_fn ∘ fun ω ↦ X ω * Q.1ᵀ) = μ.map (V_fn ∘ X)
        rw [← AEMeasurable.map_map_of_aemeasurable hV_meas.aemeasurable hX_rot.aemeasurable,
          hX_rot.map_eq,
          ← AEMeasurable.map_map_of_aemeasurable hV_meas.aemeasurable hX.aemeasurable,
          hX.map_eq]
    have hV_aem : AEMeasurable (fun ω ↦ V_fn (X ω)) μ :=
      hV_meas.comp_aemeasurable hX.aemeasurable
    have h_ortho_tail := measureReal_linf_gt_of_ortho_invariant hd1
      (V := fun M : Matrix (Fin n) (Fin p) ℝ ↦ V_fn M) hV_meas
      (μ := stdGaussianMatrix n p) (fun U ↦ by
        let Q := mkQ U
        have hQ_orth : (Q.1ᵀ)ᵀ * Q.1ᵀ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Q.2.2
        have hmp := measurePreserving_mul_right_stdGaussianMatrix (m := n) hQ_orth
        have heq_fn : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ U.1.toEuclideanLin (V_fn M)) =
            V_fn ∘ fun M ↦ M * Q.1ᵀ := by
          funext M; exact (hV_orth U M).symm
        rw [heq_fn]
        exact ⟨(hV_meas.comp hmp.measurable).aemeasurable, by
          rw [← Measure.map_map hV_meas hmp.measurable, hmp.map_eq]⟩)
      hδ_ge
    have hV_norm_eq : ∀ {M : Matrix (Fin n) (Fin p) ℝ}, (Mᵀ * M).PosDef →
        ∀ w : EuclideanSpace ℝ (Fin p),
          (∀ i : Fin d, Eᵀ.toEuclideanLin w i = w (emb i)) ∧
            ‖Eᵀ.toEuclideanLin w‖ = ‖restrictVec Sᶜ w‖ := fun _ w ↦ by
      have happ : ∀ i : Fin d, Eᵀ.toEuclideanLin w i = w (emb i) := fun i ↦ by
        change (Eᵀ *ᵥ w.ofLp) i = w (emb i)
        simp only [E, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply]
        rw [Finset.sum_eq_single (emb i) (fun j _ hj ↦ by simp [Ne.symm hj])
          (fun h ↦ False.elim (h (Finset.mem_univ _)))]
        simp
      have hsq : ‖Eᵀ.toEuclideanLin w‖ ^ 2 = ‖restrictVec Sᶜ w‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, norm_sq_restrictVec]
        simp only [Real.norm_eq_abs, sq_abs]
        refine Finset.sum_bij (fun i _ ↦ emb i)
          (fun i _ ↦ Finset.orderEmbOfFin_mem Sᶜ rfl i)
          (fun _ _ _ _ h ↦ emb.injective h)
          (fun j hj ↦ by
            have hr : j ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin Sᶜ rfl]
            obtain ⟨i, rfl⟩ := hr
            exact ⟨i, Finset.mem_univ _, rfl⟩)
          fun i _ ↦ by rw [happ i]
      exact ⟨happ, (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq⟩
    let SphereEvt : Set (Matrix (Fin n) (Fin p) ℝ) :=
      {M | ∃ i : Fin d, √(4 * Real.log (2 / δ) / (d : ℝ)) * ‖V_fn M‖ < |V_fn M i|}
    have hSphere_meas : MeasurableSet SphereEvt := by
      have heq : SphereEvt = ⋃ i : Fin d,
          {M | √(4 * Real.log (2 / δ) / (d : ℝ)) * ‖V_fn M‖ < |V_fn M i|} := by
        ext M; simp [SphereEvt]
      rw [heq]
      exact MeasurableSet.iUnion fun i ↦ measurableSet_lt
        (continuous_const.measurable.mul (continuous_norm.measurable.comp hV_meas))
        (continuous_abs.measurable.comp ((continuous_apply i).measurable.comp
          ((PiLp.continuous_ofLp 2 _).measurable.comp hV_meas)))
    have hSphere_mu : μ.real (X ⁻¹' SphereEvt) ≤ (d : ℝ) * δ := by
      have heq : μ.real (X ⁻¹' SphereEvt) = (stdGaussianMatrix n p).real SphereEvt := by
        rw [Measure.real, Measure.real, ← hX.map_eq, Measure.map_apply_of_aemeasurable
          hX.aemeasurable hSphere_meas]
      rw [heq]
      exact h_ortho_tail
    have hsub_t : {ω | ∃ j ∈ Sᶜ,
        (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
          ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
          |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ⊆
        NullPos ∪ X ⁻¹' SphereEvt := fun ω ⟨j, hj, hlt⟩ ↦ by
      by_cases hpos : ((X ω)ᵀ * X ω).PosDef
      · refine Or.inr ?_
        have hr : j ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin Sᶜ rfl]
        obtain ⟨i, rfl⟩ := hr
        let w := ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ
        obtain ⟨happ, hnorm⟩ := hV_norm_eq hpos w
        have hV_eq : V_fn (X ω) = Eᵀ.toEuclideanLin w := by simp [V_fn, hpos, w]
        refine ⟨i, ?_⟩
        rw [hV_eq, hnorm, happ i]
        exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)) hlt
      · exact Or.inl hpos
    exact (measureReal_mono hsub_t (measure_ne_top μ _)).trans
      ((measureReal_union_le NullPos (X ⁻¹' SphereEvt)).trans (by linarith))
  have hsub_all : {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ j ∈ Sᶜ,
      (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
        ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
        |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} ⊆
      ⋃ t ∈ Finset.Icc 1 (n - 1), {ω | ∃ j ∈ Sᶜ,
        (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
          ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
          |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} := by
    intro ω ⟨t, ht, j, hj, hlt⟩
    exact Set.mem_biUnion ht ⟨j, hj, hlt⟩
  have hcard : ((Finset.Icc 1 (n - 1)).card : ℝ) ≤ (n : ℝ) := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : n - 1 + 1 - 1 ≤ n)
  calc μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1), ∃ j ∈ Sᶜ,
        (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
          ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
          |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|}
      ≤ ∑ t ∈ Finset.Icc 1 (n - 1), μ.real {ω | ∃ j ∈ Sᶜ,
          (5 * √(Real.log (p : ℝ)) / √(d : ℝ)) *
            ‖restrictVec Sᶜ (((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ)‖ <
            |(((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin θ) j|} :=
        (measureReal_mono hsub_all (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le (Finset.Icc 1 (n - 1)) _)
    _ ≤ ∑ _t ∈ Finset.Icc 1 (n - 1), 2 * (p : ℝ) ^ (-5 : ℝ) := Finset.sum_le_sum hpt_t
    _ ≤ 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        have := mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ 2 * (p : ℝ) ^ (-5 : ℝ))
        linarith

end Papers.arxiv_2208_06326

end

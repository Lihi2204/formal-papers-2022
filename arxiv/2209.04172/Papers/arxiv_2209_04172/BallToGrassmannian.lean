module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Diego Cuevas, Javier Álvarez-Vizoso,
   Carlos Beltrán, Ignacio Santamaría, Vít Tuček, and Gunnar Peters, "Constellations on the Sphere
   with Efficient Encoding-Decoding for Noncoherent Communications", arXiv:2209.04172 (v1),
   https://arxiv.org/abs/2209.04172. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2209_04172.Defs
public import Papers.arxiv_2209_04172.GrassmannianMeasure
public import Papers.arxiv_2209_04172.ThetaMatrix

import TauCeti.Analysis.Matrix.Rpow
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix

/-!
# Measure-Preserving Ball Embeddings $\mathrm{ballToGrassmannian}$ and $\vartheta_3$

This module formalizes Section 3.4 (Corollary 1 `cor:integrales2` and Lemma 4 `cor:integralesM1`)
of Cuevas, Álvarez-Vizoso, Beltrán, Santamaría, Tuček, and Peters, *"Constellations on the Sphere
with Efficient Encoding-Decoding for Noncoherent Communications"* (`arXiv:2209.04172v1`), under
standard Lean axioms:

1. **Measure-preserving embedding for general rank $M$**: measure preservation of
   `ballToGrassmannian M T hMT` from normalized Lebesgue measure on $\mathbb{B}_{\mathrm{op}}$ to
   `grassmannianHaarMeasure M T hMT`, change-of-variables integral formulas for
   `grassmannianVolumeMeasure` and `grassmannianHaarMeasure`, and total mass of
   `grassmannianVolumeMeasure` (Corollary 1).
2. **Rank-$1$ specialization $\vartheta_3$**: agreement of `ballToGrassmannian 1 T` with
   $\vartheta_3$ on $\mathbb{B}_{\mathrm{op}}$, continuity and measure preservation of
   $\vartheta_3$ from `unitBallMeasure (T - 1)` to `grassmannianHaarMeasure 1 T`, and the
   Bochner integral change-of-variables identity (Lemma 4).

## Main declarations

* `grassmannianVolumeMeasure_eq_smul_haar`, `measurePreserving_ballToGrassmannian`,
  `integral_grassmannianVolumeMeasure_eq_ballToGrassmannian`,
  `integral_grassmannianHaarMeasure_eq_ballToGrassmannian`, `grassmannianVolumeMeasure_univ_eq`.
* `ballToGrassmannian_one_eq_vartheta3`, `continuous_vartheta3`, `measurePreserving_vartheta3`,
  `hasLaw_vartheta3_unitBallMeasure`, `integral_vartheta3_eq`.

## Source correspondence

* Section 3.4: `grassmannianVolumeMeasure_eq_smul_haar`, `measurePreserving_ballToGrassmannian`,
  `integral_grassmannianVolumeMeasure_eq_ballToGrassmannian`,
  `integral_grassmannianHaarMeasure_eq_ballToGrassmannian`, `grassmannianVolumeMeasure_univ_eq`.
* Section 3.4: `ballToGrassmannian_one_eq_vartheta3`,
  `measurePreserving_vartheta3`, `hasLaw_vartheta3_unitBallMeasure`, `integral_vartheta3_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set Module Filter Matrix NormedSpace
open scoped Topology ENNReal NNReal ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2209_04172

/-- The intrinsic affine-chart Riemannian volume measure `grassmannianVolumeMeasure M T hMT`
equals the $U(T)$-invariant Haar probability measure scaled by the Lebesgue volume of
`opUnitBall (T - M) M`. -/
theorem grassmannianVolumeMeasure_eq_smul_haar (M T : ℕ) (hMT : M ≤ T) :
    grassmannianVolumeMeasure M T hMT =
      (matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M)) •
        grassmannianHaarMeasure M T hMT := by
  let c := matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M)
  have hc_pos : 0 < c := matrixLebesgueMeasure_opUnitBall_pos (T - M) M
  have hc_lt : c < ⊤ := matrixLebesgueMeasure_opUnitBall_lt_top (T - M) M
  let ν : Measure (TauCeti.finiteGrassmannian ℂ M T) := c⁻¹ • grassmannianVolumeMeasure M T hMT
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    rw [smul_apply, smul_eq_mul, ← map_ballToGrassmannian_matrixLebesgueMeasure M T hMT,
      Measure.map_apply (measurable_ballToGrassmannian M T hMT) MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      ENNReal.inv_mul_cancel hc_pos.ne' hc_lt.ne]⟩
  have hν_eq := eq_grassmannianHaarMeasure_of_smulInvariant M T hMT ν fun U => by
    rw [Measure.map_smul _ (continuous_const_smul U).measurable.aemeasurable,
      map_smul_grassmannianVolumeMeasure M T hMT U]
  rw [← hν_eq, smul_smul, ENNReal.mul_inv_cancel hc_pos.ne' hc_lt.ne, one_smul]

/-- Normalized restricted Lebesgue measure on `opUnitBall (T - M) M` is measure-preserving
into `(TauCeti.finiteGrassmannian ℂ M T, grassmannianHaarMeasure M T hMT)` (**Corollary 1**,
`cor:integrales2`). -/
theorem measurePreserving_ballToGrassmannian (M T : ℕ) (hMT : M ≤ T) :
    MeasurePreserving (ballToGrassmannian M T hMT)
      (((matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M))⁻¹) •
        (matrixLebesgueMeasure (T - M) M).restrict (opUnitBall (T - M) M))
      (grassmannianHaarMeasure M T hMT) := by
  refine ⟨measurable_ballToGrassmannian M T hMT, ?_⟩
  set c := matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M)
  have hc_pos : 0 < c := matrixLebesgueMeasure_opUnitBall_pos (T - M) M
  have hc_lt : c < ⊤ := matrixLebesgueMeasure_opUnitBall_lt_top (T - M) M
  rw [Measure.map_smul _ (measurable_ballToGrassmannian M T hMT).aemeasurable.restrict,
    map_ballToGrassmannian_matrixLebesgueMeasure M T hMT,
    grassmannianVolumeMeasure_eq_smul_haar, smul_smul, ENNReal.inv_mul_cancel hc_pos.ne' hc_lt.ne,
    one_smul]

/-- Bochner integral change-of-variables formula for `grassmannianVolumeMeasure` (**Corollary 1**,
`cor:integrales2`). -/
theorem integral_grassmannianVolumeMeasure_eq_ballToGrassmannian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M T : ℕ) (hMT : M ≤ T)
    (f : TauCeti.finiteGrassmannian ℂ M T → E) :
    ∫ X, f X ∂(grassmannianVolumeMeasure M T hMT) =
      ∫ W in opUnitBall (T - M) M, f (ballToGrassmannian M T hMT W)
        ∂(matrixLebesgueMeasure (T - M) M) := by
  let q := T - M
  let μ := matrixLebesgueMeasure q M
  let s := opUnitBall q M
  have hs : MeasurableSet s := (isOpen_opUnitBall q M).measurableSet
  have hEmb : MeasurableEmbedding (s.domRestrict (ballToGrassmannian M T hMT)) :=
    (continuousOn_ballToGrassmannian M T hMT).measurableEmbedding hs
      (injOn_ballToGrassmannian M T hMT)
  have hmap : grassmannianVolumeMeasure M T hMT =
      (μ.comap Subtype.val).map (s.domRestrict (ballToGrassmannian M T hMT)) := by
    rw [← map_ballToGrassmannian_matrixLebesgueMeasure M T hMT,
      ← map_comap_subtype_coe hs μ, Measure.map_map (measurable_ballToGrassmannian M T hMT)
        measurable_subtype_coe]
    rfl
  rw [hmap, hEmb.integral_map f, ← integral_subtype_comap hs]
  rfl

/-- Bochner integral change-of-variables formula for `grassmannianHaarMeasure` (**Corollary 1**,
`cor:integrales2`). -/
theorem integral_grassmannianHaarMeasure_eq_ballToGrassmannian
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (M T : ℕ) (hMT : M ≤ T)
    (f : TauCeti.finiteGrassmannian ℂ M T → E) :
    ∫ X, f X ∂(grassmannianHaarMeasure M T hMT) =
      (matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M)).toReal⁻¹ •
        ∫ W in opUnitBall (T - M) M, f (ballToGrassmannian M T hMT W)
          ∂(matrixLebesgueMeasure (T - M) M) := by
  set c := matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M)
  have hc_pos : 0 < c := matrixLebesgueMeasure_opUnitBall_pos (T - M) M
  have hc_lt : c < ⊤ := matrixLebesgueMeasure_opUnitBall_lt_top (T - M) M
  have hc_real : 0 < c.toReal := ENNReal.toReal_pos hc_pos.ne' hc_lt.ne
  rw [← integral_grassmannianVolumeMeasure_eq_ballToGrassmannian M T hMT f,
    grassmannianVolumeMeasure_eq_smul_haar, integral_smul_measure, inv_smul_smul₀ hc_real.ne']

/-- The total mass of `grassmannianVolumeMeasure M T hMT` equals the Lebesgue volume of
`opUnitBall (T - M) M`. -/
theorem grassmannianVolumeMeasure_univ_eq (M T : ℕ) (hMT : M ≤ T) :
    grassmannianVolumeMeasure M T hMT Set.univ =
      matrixLebesgueMeasure (T - M) M (opUnitBall (T - M) M) := by
  rw [← map_ballToGrassmannian_matrixLebesgueMeasure M T hMT,
    Measure.map_apply (measurable_ballToGrassmannian M T hMT) MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

/-! ### 6. Rank-$1$ Specialization $\vartheta_3$ (Lemma 4) -/

private lemma matRpow_fin_one_eq_sqrt {r : ℝ} (hr : 0 < r) :
    matRpow (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))) (1 / 2 : ℝ) =
      Matrix.diagonal (fun _ : Fin 1 => ((Real.sqrt r : ℝ) : ℂ)) := by
  have hD : (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))).PosDef :=
    Matrix.PosDef.diagonal fun _ => Complex.zero_lt_real.2 hr
  let L : Matrix (Fin 1) (Fin 1) ℂ := Matrix.diagonal fun _ => ((Real.log r : ℝ) : ℂ)
  have hL : L.IsHermitian := by
    ext i j
    fin_cases i
    fin_cases j
    simp [L]
  have hexpL : NormedSpace.exp L = Matrix.diagonal (fun _ : Fin 1 => (r : ℂ)) := by
    rw [Matrix.exp_diagonal]
    ext i j
    fin_cases i
    fin_cases j
    simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
    exact (RCLike.exp_ofReal (Real.log r)).trans (congrArg Complex.ofReal (Real.exp_log hr))
  have hlog : cfc Real.log (Matrix.diagonal (fun _ : Fin 1 => (r : ℂ))) = L := by
    rw [← hexpL, hL.cfc_log_exp]
  rw [matRpow_eq_exp_smul_cfc_log hD, hlog]
  have hsL : (1 / 2 : ℝ) • L =
      Matrix.diagonal fun _ : Fin 1 => (((1 / 2 : ℝ) * Real.log r : ℝ) : ℂ) := by
    ext i j
    fin_cases i
    fin_cases j
    simp [L, Complex.real_smul]
  rw [hsL, Matrix.exp_diagonal]
  ext i j
  fin_cases i
  fin_cases j
  simp only [Matrix.diagonal_apply_eq, Pi.exp_def]
  exact (RCLike.exp_ofReal ((1 / 2) * Real.log r)).trans
    (congrArg (algebraMap ℝ ℂ) (by rw [mul_comm, ← Real.rpow_def_of_pos hr, ← Real.sqrt_eq_rpow]))

/-- On `opUnitBall (T - 1) 1`, `ballToGrassmannian 1 T hT W` coincides with
`vartheta3 T hT (fun k => W k 0)`. -/
theorem ballToGrassmannian_one_eq_vartheta3 (T : ℕ) (hT : 1 ≤ T)
    (W : Matrix (Fin (T - 1)) (Fin 1) ℂ) (hW : W ∈ opUnitBall (T - 1) 1) :
    ballToGrassmannian 1 T hT W = vartheta3 T hT (fun k => W k 0) := by
  let w : Fin (T - 1) → ℂ := fun k => W k 0
  have hgram : (1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W =
      Matrix.diagonal (fun _ : Fin 1 => ((1 - euclidNormSq (T - 1) w : ℝ) : ℂ)) := by
    ext i j
    fin_cases i
    fin_cases j
    have h0 : (⟨0, Nat.zero_lt_one⟩ : Fin 1) = 0 := rfl
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.diagonal_apply_eq, euclidNormSq_def, w, h0, Complex.star_def, Complex.conj_mul',
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_sum, Complex.ofReal_pow]
  have hpos_mat : ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W).PosDef :=
    posDef_one_sub_conjTranspose_mul_self hW
  have hpos_r : 0 < 1 - euclidNormSq (T - 1) w := by
    have hdet := (RCLike.pos_iff.1 hpos_mat.det_pos).1
    simpa [hgram, Matrix.det_fin_one] using hdet
  have hw_ball : w ∈ complexUnitBall (T - 1) :=
    (mem_complexUnitBall_iff_normSq w).2 (sub_pos.1 hpos_r)
  have hS : matRpow ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W) (1 / 2 : ℝ) =
      Matrix.diagonal (fun _ : Fin 1 => ((Real.sqrt (1 - euclidNormSq (T - 1) w) : ℝ) : ℂ)) := by
    rw [hgram, matRpow_fin_one_eq_sqrt hpos_r]
  rw [ballToGrassmannian_of_mem hT hW, vartheta3_of_mem hT hw_ball]
  apply TauCeti.finiteGrassmannian.toEuclidean_injective
  rw [TauCeti.finiteGrassmannian.toEuclidean_ofOrthonormalCols,
    TauCeti.finiteGrassmannian.toEuclidean_ofUnitVec, Set.range_unique]
  congr 2
  ext t
  by_cases ht : t.1 < 1
  · have ht0 : t = ⟨0, hT⟩ := Fin.ext (Nat.lt_one_iff.1 ht)
    rw [ht0]
    change blockTopBottom hT (matRpow ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W) (1 / 2 : ℝ)) W
      ⟨(0 : Fin 1).1, lt_of_lt_of_le (0 : Fin 1).2 hT⟩ 0 = theta3Vec T hT w ⟨0, hT⟩
    rw [blockTopBottom_top, hS, theta3Vec_def, vecCons_zero]
    simp
  · obtain ⟨k, hk⟩ : ∃ k : Fin (T - 1), t = ⟨k.1 + 1, by omega⟩ :=
      ⟨⟨t.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
    have hk' : t = ⟨1 + k.1, by omega⟩ := by
      rw [hk]
      exact Fin.ext (Nat.add_comm k.1 1)
    rw [hk']
    change blockTopBottom hT (matRpow ((1 : Matrix (Fin 1) (Fin 1) ℂ) - Wᴴ * W) (1 / 2 : ℝ)) W
      ⟨1 + k.1, by omega⟩ 0 = theta3Vec T hT w ⟨1 + k.1, by omega⟩
    rw [blockTopBottom_bottom]
    have hk'' : (⟨1 + k.1, by omega⟩ : Fin T) = ⟨k.1 + 1, by omega⟩ := Fin.ext (Nat.add_comm 1 k.1)
    rw [hk'', theta3Vec_def, vecCons_succ]

private def colVecCLE (q : ℕ) : Matrix (Fin q) (Fin 1) ℂ ≃L[ℝ] (Fin q → ℂ) where
  toFun W k := W k 0
  invFun w := Matrix.of fun k _ => w k
  left_inv W := by
    ext k j
    fin_cases j
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  continuous_toFun := continuous_pi fun k => continuous_apply 0 |>.comp (continuous_apply k)
  continuous_invFun := continuous_pi fun k => continuous_pi fun _ => continuous_apply k

private lemma matOpNorm_fin_one_eq {q : ℕ} (W : Matrix (Fin q) (Fin 1) ℂ) :
    matOpNorm W = ‖euclidVec q (colVecCLE q W)‖ := by
  rw [matOpNorm_def]
  let T : EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin q) :=
    (Matrix.toEuclideanLin (𝕜 := ℂ) (m := Fin q) (n := Fin 1)).trans
      LinearMap.toContinuousLinearMap W
  change ‖T‖ = ‖euclidVec q (colVecCLE q W)‖
  have hTx : ∀ x : EuclideanSpace ℂ (Fin 1),
      T x = x 0 • euclidVec q (colVecCLE q W) := fun x => by
    ext k
    change (W *ᵥ x.ofLp) k = x.ofLp 0 * W k 0
    simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton]
    ring
  have hnorm_x : ∀ x : EuclideanSpace ℂ (Fin 1), ‖x‖ = ‖x 0‖ := fun x => by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x => ?_
    rw [hTx x, norm_smul, hnorm_x x, mul_comm]
  · let x₀ : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 (fun _ => (1 : ℂ))
    have hx₀ : ‖x₀‖ = 1 := by
      rw [hnorm_x x₀]
      simp [x₀]
    have hle := T.le_opNorm x₀
    rw [hTx x₀, hx₀, mul_one] at hle
    simpa [x₀] using hle

private lemma colVecCLE_mem_complexUnitBall_iff {q : ℕ} (W : Matrix (Fin q) (Fin 1) ℂ) :
    colVecCLE q W ∈ complexUnitBall q ↔ W ∈ opUnitBall q 1 := by
  rw [mem_complexUnitBall_iff, mem_opUnitBall_iff, matOpNorm_fin_one_eq]

private lemma measurePreserving_colVecCLE (q : ℕ) :
    MeasurePreserving (colVecCLE q) (matrixLebesgueMeasure q 1)
      (volume : Measure (Fin q → ℂ)) := by
  rw [matrixLebesgueMeasure_def, MeasureTheory.volume_pi]
  let e1 : (Fin 1 → ℂ) ≃ᵐ ℂ := MeasurableEquiv.funUnique (Fin 1) ℂ
  have he1 : MeasurePreserving e1 (Measure.pi fun _ : Fin 1 => (volume : Measure ℂ))
      (volume : Measure ℂ) :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℂ
  have hePi : MeasurePreserving (fun (W : Fin q → Fin 1 → ℂ) (k : Fin q) => e1 (W k))
      (Measure.pi fun _ : Fin q => Measure.pi fun _ : Fin 1 => (volume : Measure ℂ))
      (Measure.pi fun _ : Fin q => (volume : Measure ℂ)) :=
    MeasureTheory.measurePreserving_pi
      (fun _ : Fin q => Measure.pi fun _ : Fin 1 => (volume : Measure ℂ))
      (fun _ : Fin q => (volume : Measure ℂ)) (fun _ => he1)
  exact hePi

/-- Continuity of $\vartheta_3 : \mathbb{C}^{T-1} \to \mathbb{G}(1, \mathbb{C}^T)$ for `1 ≤ T`. -/
theorem continuous_vartheta3 (T : ℕ) (hT : 1 ≤ T) : Continuous (vartheta3 T hT) := by
  let v : (Fin (T - 1) → ℂ) → EuclideanSpace ℂ (Fin T) :=
    fun w => euclidVec T (theta3Vec T hT w)
  have hv_cont : Continuous v := by
    refine PiLp.continuous_toLp 2 (fun _ : Fin T => ℂ) |>.comp (continuous_pi fun t => ?_)
    by_cases ht : t.1 < 1
    · have heq : (fun w => theta3Vec T hT w t) =
          fun w => (Real.sqrt (1 - ∑ k : Fin (T - 1), ‖w k‖ ^ 2) : ℂ) := by
        ext1 w
        have ht0 : t = ⟨0, hT⟩ := Fin.ext (Nat.lt_one_iff.1 ht)
        rw [ht0, theta3Vec_def, vecCons_zero, euclidNormSq_def]
      rw [heq]
      refine Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub ?_))
      fun_prop
    · obtain ⟨k, hk⟩ : ∃ k : Fin (T - 1), t = ⟨k.1 + 1, by omega⟩ :=
        ⟨⟨t.1 - 1, by omega⟩, Fin.ext (by simp; omega)⟩
      have heq : (fun w => theta3Vec T hT w t) = fun w => w k := by
        ext1 w
        rw [hk, theta3Vec_def, vecCons_succ]
      rw [heq]
      exact continuous_apply k
  have hv_ne : ∀ w, v w ≠ 0 := fun w h0 => by
    have h1 := norm_normalized_theta3Vec hT w
    change ‖‖v w‖⁻¹ • v w‖ = 1 at h1
    simp [h0] at h1
  let u : (Fin (T - 1) → ℂ) → TauCeti.finiteFullRankFrame ℂ 1 T := fun w =>
    (TauCeti.finiteOrthonormalFrame.toFullRankFrame
      ⟨fun _ => (‖v w‖⁻¹ • v w).ofLp, by
        rw [orthonormal_iff_ite]
        intro i j
        fin_cases i
        fin_cases j
        simp only [↓reduceIte]
        have hn := norm_normalized_theta3Vec hT w
        change ‖‖v w‖⁻¹ • v w‖ = 1 at hn
        rw [WithLp.toLp_ofLp, inner_self_eq_norm_sq_to_K, hn]
        simp⟩)
  have hu_cont : Continuous u := by
    refine TauCeti.finiteOrthonormalFrame.continuous_toFullRankFrame.comp
      (Continuous.subtype_mk (continuous_pi fun _ => ?_) _)
    exact (PiLp.continuous_ofLp 2 (fun _ : Fin T => ℂ)).comp
      ((Continuous.inv₀ (continuous_norm.comp hv_cont)
        (fun w => norm_ne_zero_iff.2 (hv_ne w))).smul hv_cont)
  exact (TauCeti.finiteGrassmannian.continuous_frameSpan.comp hu_cont).congr fun w => by
    rw [vartheta3_def]
    rfl

/-- For `1 ≤ T`, $\vartheta_3 : \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1) \to
\mathbb{G}(1, \mathbb{C}^T)$ is measure-preserving from `unitBallMeasure (T - 1)` to
`grassmannianHaarMeasure 1 T hT` (**Lemma 4**, `cor:integralesM1`). -/
theorem measurePreserving_vartheta3 (T : ℕ) (hT : 1 ≤ T) :
    MeasurePreserving (vartheta3 T hT) (unitBallMeasure (T - 1))
      (grassmannianHaarMeasure 1 T hT) := by
  let q := T - 1
  have hmeas_ϑ3 : Measurable (vartheta3 T hT) := (continuous_vartheta3 T hT).measurable
  have hmp_col := measurePreserving_colVecCLE q
  have hpre_ball : (colVecCLE q) ⁻¹' complexUnitBall q = opUnitBall q 1 := by
    ext W
    exact colVecCLE_mem_complexUnitBall_iff W
  have hmeas_cball : MeasurableSet (complexUnitBall q) :=
    (isOpen_lt (continuous_norm.comp (PiLp.continuous_toLp 2 (fun _ : Fin q => ℂ)))
      continuous_const).measurableSet
  have hvol_eq : (volume : Measure (Fin q → ℂ)) (complexUnitBall q) =
      matrixLebesgueMeasure q 1 (opUnitBall q 1) := by
    rw [← hmp_col.map_eq, Measure.map_apply (colVecCLE q).continuous.measurable hmeas_cball,
      hpre_ball]
  have hres_eq :
      ((matrixLebesgueMeasure q 1).restrict (opUnitBall q 1)).map (colVecCLE q) =
        (volume : Measure (Fin q → ℂ)).restrict (complexUnitBall q) := by
    have h1 := (hmp_col.restrict_preimage hmeas_cball).map_eq
    rwa [hpre_ball] at h1
  let eLp : EuclideanSpace ℂ (Fin q) ≃ᵐ (Fin q → ℂ) :=
    (MeasurableEquiv.toLp 2 (Fin q → ℂ)).symm
  have heLp_mp : MeasurePreserving eLp volume (volume : Measure (Fin q → ℂ)) :=
    PiLp.volume_preserving_symm_measurableEquiv_toLp (fun _ : Fin q => ℂ)
  have hpre_lp : eLp ⁻¹' complexUnitBall q = Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1 := by
    ext x
    rw [Set.mem_preimage, mem_complexUnitBall_iff]
    change ‖(MeasurableEquiv.toLp 2 (Fin q → ℂ)) (eLp x)‖ < 1 ↔
      x ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1
    rw [MeasurableEquiv.apply_symm_apply, mem_ball_zero_iff]
  have hub_eq : unitBallMeasure q =
      ((matrixLebesgueMeasure q 1 (opUnitBall q 1))⁻¹) •
        ((matrixLebesgueMeasure q 1).restrict (opUnitBall q 1)).map (colVecCLE q) := by
    rw [unitBallMeasure_def, TauCeti.Probability.uniformBallMeasure_of_ne_zero one_ne_zero,
      ProbabilityTheory.cond]
    have hcoe : (WithLp.linearEquiv 2 ℂ (Fin q → ℂ) :
        EuclideanSpace ℂ (Fin q) → (Fin q → ℂ)) = eLp := rfl
    have hmap_lp :
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1)).map eLp =
          (volume : Measure (Fin q → ℂ)).restrict (complexUnitBall q) := by
      have h1 := (heLp_mp.restrict_preimage hmeas_cball).map_eq
      rwa [hpre_lp] at h1
    have hvol_lp : volume (Metric.ball (0 : EuclideanSpace ℂ (Fin q)) 1) =
        matrixLebesgueMeasure q 1 (opUnitBall q 1) := by
      rw [← hvol_eq, ← heLp_mp.map_eq,
        Measure.map_apply eLp.measurable hmeas_cball, hpre_lp]
    rw [hcoe, Measure.map_smul _ eLp.measurable.aemeasurable.restrict, hmap_lp, hvol_lp, hres_eq]
  refine ⟨hmeas_ϑ3, ?_⟩
  rw [hub_eq]
  conv_lhs => rw [Measure.map_smul _ hmeas_ϑ3.aemeasurable]
  rw [Measure.map_map hmeas_ϑ3 (colVecCLE q).continuous.measurable]
  have hae : (fun W : Matrix (Fin q) (Fin 1) ℂ => vartheta3 T hT (colVecCLE q W)) =ᵐ[
      (matrixLebesgueMeasure q 1).restrict (opUnitBall q 1)]
      ballToGrassmannian 1 T hT := by
    filter_upwards [ae_restrict_mem (isOpen_opUnitBall q 1).measurableSet] with W hW
    exact (ballToGrassmannian_one_eq_vartheta3 T hT W hW).symm
  change ((matrixLebesgueMeasure q 1 (opUnitBall q 1))⁻¹) •
      Measure.map (fun W : Matrix (Fin q) (Fin 1) ℂ => vartheta3 T hT (colVecCLE q W))
        ((matrixLebesgueMeasure q 1).restrict (opUnitBall q 1)) =
    grassmannianHaarMeasure 1 T hT
  rw [Measure.map_congr hae,
    ← Measure.map_smul _ (measurable_ballToGrassmannian 1 T hT).aemeasurable.restrict]
  exact (measurePreserving_ballToGrassmannian 1 T hT).map_eq

/-- If $\mathbf{W}$ has law `unitBallMeasure (T - 1)` (`1 ≤ T`), then $\vartheta_3(\mathbf{W})$
has law `grassmannianHaarMeasure 1 T hT` (**Lemma 4**, `cor:integralesM1`, `HasLaw` form). -/
theorem hasLaw_vartheta3_unitBallMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : ℕ} (hT : 1 ≤ T) {W : Ω → Fin (T - 1) → ℂ}
    (hW : HasLaw W (unitBallMeasure (T - 1)) P) :
    HasLaw (fun ω => vartheta3 T hT (W ω)) (grassmannianHaarMeasure 1 T hT) P :=
  (HasLaw.mk (continuous_vartheta3 T hT).measurable.aemeasurable
    (measurePreserving_vartheta3 T hT).map_eq).fun_comp hW

/-- Bochner integral change-of-variables identity for $\vartheta_3$: for `1 ≤ T` and any
measurable function $G : \mathbb{G}(1, \mathbb{C}^T) \to E$ into a real Banach space,
$$\int_{[\mathbf{x}] \in \mathbb{G}(1, \mathbb{C}^T)} G([\mathbf{x}])\,d[\mathbf{x}] =
\int_{\mathbf{w} \in \mathbb{B}_{\mathbb{C}^{T-1}}(0, 1)} G(\vartheta_3(\mathbf{w}))
\,d\mathbf{w}$$
with respect to the normalized uniform measures `grassmannianHaarMeasure 1 T hT` and
`unitBallMeasure (T - 1)`. -/
theorem integral_vartheta3_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℕ) (hT : 1 ≤ T) {G : TauCeti.finiteGrassmannian ℂ 1 T → E}
    (hG : AEStronglyMeasurable G (grassmannianHaarMeasure 1 T hT)) :
    ∫ X, G X ∂(grassmannianHaarMeasure 1 T hT) =
      ∫ w, G (vartheta3 T hT w) ∂(unitBallMeasure (T - 1)) := by
  have hmp := measurePreserving_vartheta3 T hT
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hG)]

end Papers.arxiv_2209_04172

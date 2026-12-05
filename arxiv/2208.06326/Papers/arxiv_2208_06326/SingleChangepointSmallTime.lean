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

public import Papers.arxiv_2208_06326.Algorithms
public import Papers.arxiv_2208_06326.PropositionWtWz

import PaperLib.LinearAlgebra.Matrix.Woodbury
import PaperLib.Probability.RandomMatrix.GaussianComparison
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Small- and Large-Time Boundary Bilinear Gram Bounds for Sample-Split Estimation

This module establishes the Woodbury factorization and row-block splitting tail bound controlling
`√(n / (t (n - t))) |vHat^\top W_t^\top W_z v₀|` uniformly over boundary times
`t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀` for an independent random unit vector `vHat`,
completing the boundary analysis omitted in `Thm:LocalisationRate3` (`cpreg.tex:1090-1136`).

## Main declarations

* `Papers.arxiv_2208_06326.exists_offBurnInGrid_sampleSplit_gram_bound`: uniform tail bound over
  `Finset.Icc 1 (n - 1) \ burnInGrid n α₀` for `√(n / (t (n - t))) |⟨vHat, W_t^\top W_z v₀⟩|`.

## Source correspondence

* `cpreg.tex`:
  * Lines 476–482, 1090–1136:
    `exists_offBurnInGrid_sampleSplit_gram_bound`.

## Formalization Notes

None in this module (provides the explicit boundary Woodbury and row-split proof required for
full-grid sample-split localization in Theorem 5).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix
open scoped Matrix.Norms.L2Operator

private theorem spectralNorm_capacitance_inv_le_one {t p : ℕ}
    {P : Matrix (Fin p) (Fin p) ℝ} (hP : P.PosDef) (U : Matrix (Fin t) (Fin p) ℝ) :
    Matrix.spectralNorm (((1 : Matrix (Fin t) (Fin t) ℝ) + U * P⁻¹ * Uᵀ)⁻¹) ≤ 1 := by
  let C : Matrix (Fin t) (Fin t) ℝ := 1 + U * P⁻¹ * Uᵀ
  have hpsd : (U * P⁻¹ * Uᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hP.inv.posSemidef.mul_mul_conjTranspose_same U
  have hC_pos : C.PosDef := (Matrix.PosDef.one (n := Fin t)).add_posSemidef hpsd
  have hquad_pos : ∀ x : EuclideanSpace ℝ (Fin t), 0 ≤ ⟪x, (U * P⁻¹ * Uᵀ).toEuclideanLin x⟫_ℝ := by
    intro x
    have hdot : 0 ≤ dotProduct (star x.ofLp) ((U * P⁻¹ * Uᵀ) *ᵥ x.ofLp) :=
      hpsd.dotProduct_mulVec_nonneg x.ofLp
    simpa [PiLp.inner_apply, RCLike.inner_apply, dotProduct, mul_comm, Matrix.mul_assoc] using hdot
  refine (Matrix.spectralNorm_le_iff zero_le_one).mpr fun y ↦ ?_
  let x := C⁻¹.toEuclideanLin y
  have hCx : C.toEuclideanLin x = y := by
    have hmul : (C * C⁻¹).toEuclideanLin y = C.toEuclideanLin x := by
      ext i; exact (congrFun (Matrix.mulVec_mulVec y.ofLp C C⁻¹) i).symm
    rw [← hmul, Matrix.mul_nonsing_inv C hC_pos.det_pos.ne'.isUnit]
    ext i; simp
  have hx_sq : ‖x‖ ^ 2 ≤ ‖x‖ * ‖y‖ := by
    have hCx_split : C.toEuclideanLin x = x + (U * P⁻¹ * Uᵀ).toEuclideanLin x := by
      ext i
      change ((1 + U * P⁻¹ * Uᵀ) *ᵥ x.ofLp) i = x i + ((U * P⁻¹ * Uᵀ) *ᵥ x.ofLp) i
      simp [Matrix.add_mulVec]
    have h1 : ‖x‖ ^ 2 ≤ ⟪x, C.toEuclideanLin x⟫_ℝ := by
      rw [hCx_split, inner_add_right, real_inner_self_eq_norm_sq]
      linarith [hquad_pos x]
    rw [hCx] at h1
    exact h1.trans (real_inner_le_norm x y)
  by_cases hx0 : ‖x‖ = 0
  · rw [one_mul, show C⁻¹.toEuclideanLin y = x from rfl, hx0]; exact norm_nonneg y
  · have hxn : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
    rw [one_mul]
    nlinarith

private theorem split_row_gram_identities {n p t z : ℕ} (htn : t ≤ n) (htz : t ≤ z) (hzn : z ≤ n)
    (M : Matrix (Fin n) (Fin p) ℝ) :
    let U : Matrix (Fin t) (Fin p) ℝ := M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id
    let Xbot : Matrix (Fin (n - t)) (Fin p) ℝ :=
      M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id
    Uᵀ * U = partialGram M 0 t ∧
      Xbotᵀ * Xbot = partialGram M t n ∧
      partialGram M 0 n = Xbotᵀ * Xbot + Uᵀ * U ∧
      partialGram M z n = partialGram Xbot (z - t) (n - t) := by
  intro U Xbot
  have hU : Uᵀ * U = partialGram M 0 t := by
    ext j₁ j₂; rw [partialGram_def]
    simp only [U, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_bij (fun i _ ↦ (⟨i.val, by omega⟩ : Fin n))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, i.isLt⟩)
      (fun _ _ _ _ h ↦ by ext; simpa [Fin.ext_iff] using h)
      (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2.2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  have hB : Xbotᵀ * Xbot = partialGram M t n := by
    ext j₁ j₂; rw [partialGram_def]
    simp only [Xbot, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.sum_apply, Matrix.vecMulVec_apply]
    exact Finset.sum_bij
      (fun (i : Fin (n - t)) _ ↦ (⟨t + i.val, by have := i.isLt; omega⟩ : Fin n))
      (fun (i : Fin (n - t)) _ ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Nat.le_add_right t i.val, by have := i.isLt; omega⟩)
      (fun (i₁ : Fin (n - t)) _ (i₂ : Fin (n - t)) _ h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun (k : Fin n) hk ↦ ⟨⟨k.val - t, by
          have hk' := (Finset.mem_filter.mp hk).2; have hkl := k.isLt; omega⟩,
        Finset.mem_univ _, Fin.ext (by
          dsimp; have hk' := (Finset.mem_filter.mp hk).2.1; omega)⟩)
      (fun _ _ ↦ rfl)
  have hadd : partialGram M 0 n = Xbotᵀ * Xbot + Uᵀ * U := by
    rw [hU, hB, add_comm]
    exact (partialGram_add M (Nat.zero_le t) htn).symm
  have hSz : partialGram M z n = partialGram Xbot (z - t) (n - t) := by
    ext j₁ j₂; rw [partialGram_def, partialGram_def]
    simp only [Xbot, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.submatrix_apply, id_eq]
    symm
    refine Finset.sum_bij
      (fun (i : Fin (n - t)) _ ↦ (⟨t + i.val, by have := i.isLt; omega⟩ : Fin n))
      (fun (i : Fin (n - t)) hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; have := (Finset.mem_filter.mp hi).2; omega, by
        dsimp only; have := i.isLt; omega⟩)
      (fun (i₁ : Fin (n - t)) _ (i₂ : Fin (n - t)) _ h ↦ Fin.ext (by
        have hv := congrArg Fin.val h; dsimp at hv; omega))
      (fun (k : Fin n) hk ↦ ⟨⟨k.val - t, by
          have := (Finset.mem_filter.mp hk).2; have hkl := k.isLt; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          dsimp only; have := (Finset.mem_filter.mp hk).2; omega, by
          dsimp only; have := (Finset.mem_filter.mp hk).2; have hkl := k.isLt; omega⟩,
        Fin.ext (by dsimp; have := (Finset.mem_filter.mp hk).2; omega)⟩)
      (fun _ _ ↦ rfl)
  exact ⟨hU, hB, hadd, hSz⟩

private theorem woodbury_sketched_bilinear_bound {n p t z : ℕ} (htn : t ≤ n) (htz : t ≤ z)
    (hzn : z ≤ n) {M : Matrix (Fin n) (Fin p) ℝ}
    (hP : ((M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id)ᵀ *
      M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id).PosDef)
    (u v₀ : EuclideanSpace ℝ (Fin p)) :
    let U : Matrix (Fin t) (Fin p) ℝ := M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id
    let Xbot : Matrix (Fin (n - t)) (Fin p) ℝ :=
      M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id
    let P := Xbotᵀ * Xbot
    let Sz := partialGram Xbot (z - t) (n - t)
    let q := (P⁻¹ * Sz).toEuclideanLin v₀
    ((Mᵀ * M).PosDef ∧
      |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
        sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ| ≤
        4 * ‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin q‖) := by
  intro U Xbot P Sz q
  obtain ⟨hU, hB, hadd, hSz⟩ := split_row_gram_identities htn htz hzn M
  have hM_eq : Mᵀ * M = P + Uᵀ * U := by
    rw [← partialGram_zero_full, hadd]
  have hpos_M : (Mᵀ * M).PosDef := by
    rw [hM_eq]
    exact hP.add_posSemidef (by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.posSemidef_conjTranspose_mul_self U)
  refine ⟨hpos_M, ?_⟩
  let C : Matrix (Fin t) (Fin t) ℝ := 1 + U * P⁻¹ * Uᵀ
  have h1inv : (1 : Matrix (Fin t) (Fin t) ℝ)⁻¹ = 1 :=
    Matrix.inv_eq_right_inv (Matrix.mul_one 1)
  have hC_pos : C.PosDef := by
    have h := hP.woodbury_capacitance_posDef (Matrix.PosDef.one (n := Fin t)) U
    rw [h1inv, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  have hC_inv : C * C⁻¹ = 1 := Matrix.mul_nonsing_inv C hC_pos.det_pos.ne'.isUnit
  have hWood : (P + Uᵀ * U)⁻¹ = P⁻¹ - P⁻¹ * Uᵀ * C⁻¹ * U * P⁻¹ := by
    have h := hP.woodbury_inv_eq_sub (Matrix.PosDef.one (n := Fin t)) U
    rw [h1inv, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_one] at h
    exact h
  have hU_mul : (Uᵀ * U) * (P + Uᵀ * U)⁻¹ = Uᵀ * C⁻¹ * U * P⁻¹ := by
    rw [hWood, Matrix.mul_sub]
    have hterm1 : (Uᵀ * U) * (P⁻¹ * Uᵀ * C⁻¹ * U * P⁻¹) =
        Uᵀ * ((U * P⁻¹ * Uᵀ) * C⁻¹) * U * P⁻¹ := by
      simp only [Matrix.mul_assoc]
    have hdiff : (Uᵀ * U) * P⁻¹ - Uᵀ * ((U * P⁻¹ * Uᵀ) * C⁻¹) * U * P⁻¹ =
        Uᵀ * (1 - (C - 1) * C⁻¹) * U * P⁻¹ := by
      have hUPU : U * P⁻¹ * Uᵀ = C - 1 := by dsimp [C]; abel
      rw [hUPU]
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    have hcap : (1 : Matrix (Fin t) (Fin t) ℝ) - (C - 1) * C⁻¹ = C⁻¹ := by
      rw [Matrix.sub_mul, Matrix.one_mul, hC_inv]; abel
    rw [hterm1, hdiff, hcap]
  have hWtWz : (sketchedDesign (canonicalSketch M) M t)ᵀ *
      sketchedDesign (canonicalSketch M) M z =
      (4 : ℝ) • (Uᵀ * C⁻¹ * U * (P⁻¹ * Sz)) := by
    have hU' : partialGram M 0 t = Uᵀ * U := hU.symm
    have hSz' : partialGram M z n = Sz := hSz
    rw [sketchedDesign_transpose_mul_of_le (isComplementarySketch_canonicalSketch hpos_M)
        hpos_M htz hzn,
      hU', partialGram_zero_full, hM_eq, hU_mul, hSz']
    simp only [Matrix.mul_assoc]
  rw [hWtWz]
  have heq : ⟪u, ((4 : ℝ) • (Uᵀ * C⁻¹ * U * (P⁻¹ * Sz))).toEuclideanLin v₀⟫_ℝ =
      4 * ⟪U.toEuclideanLin u, C⁻¹.toEuclideanLin (U.toEuclideanLin q)⟫_ℝ := by
    have hmul : ((4 : ℝ) • (Uᵀ * C⁻¹ * U * (P⁻¹ * Sz))).toEuclideanLin v₀ =
        (4 : ℝ) • (Uᵀ.toEuclideanLin (C⁻¹.toEuclideanLin (U.toEuclideanLin q))) := by
      ext r
      change (((4 : ℝ) • (Uᵀ * C⁻¹ * U * (P⁻¹ * Sz))) *ᵥ v₀.ofLp) r =
        4 * (Uᵀ *ᵥ (C⁻¹ *ᵥ (U *ᵥ ((P⁻¹ * Sz) *ᵥ v₀.ofLp)))) r
      simp only [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.mul_assoc,
        Matrix.mulVec_mulVec]
    rw [hmul, real_inner_smul_right, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hcs := abs_real_inner_le_norm (U.toEuclideanLin u) (C⁻¹.toEuclideanLin (U.toEuclideanLin q))
  have hC_le : ‖C⁻¹.toEuclideanLin (U.toEuclideanLin q)‖ ≤ ‖U.toEuclideanLin q‖ :=
    (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
      ((mul_le_mul_of_nonneg_right (spectralNorm_capacitance_inv_le_one hP U)
        (norm_nonneg _)).trans_eq (one_mul _))
  calc 4 * |⟪U.toEuclideanLin u, C⁻¹.toEuclideanLin (U.toEuclideanLin q)⟫_ℝ|
      ≤ 4 * (‖U.toEuclideanLin u‖ * ‖C⁻¹.toEuclideanLin (U.toEuclideanLin q)‖) :=
        mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ 4 * (‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin q‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC_le (norm_nonneg _)) (by norm_num)
    _ = 4 * ‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin q‖ := by ring

private theorem splitRows_law_eq {n p t : ℕ} (htn : t ≤ n) :
    (stdGaussianMatrix n p).map
        (fun M : Matrix (Fin n) (Fin p) ℝ ↦
          (M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id,
           M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id)) =
      (stdGaussianMatrix t p).prod (stdGaussianMatrix (n - t) p) := by
  let e : Fin (t + (n - t)) ≃ Fin n := finCongr (by omega : t + (n - t) = n)
  have h1 : HasLaw (fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix e id)
      (stdGaussianMatrix (t + (n - t)) p) (stdGaussianMatrix n p) :=
    hasLaw_submatrix_rows_stdGaussianMatrix e.injective (HasLaw.id (μ := stdGaussianMatrix n p))
  have hmp := measurePreserving_splitRows_stdGaussianMatrix t (n - t) p
  have hcomp : (fun M : Matrix (Fin n) (Fin p) ℝ ↦
      (M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id,
       M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id)) =
      (fun G : Matrix (Fin (t + (n - t))) (Fin p) ℝ ↦
        (G.submatrix (Fin.castAdd (n - t)) id, G.submatrix (Fin.natAdd t) id)) ∘
        fun M ↦ M.submatrix e id := by
    funext M
    refine Prod.ext (Matrix.ext fun i j ↦ ?_) (Matrix.ext fun i j ↦ ?_) <;>
      (dsimp [e]; congr 1)
  rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmp.measurable.aemeasurable h1.aemeasurable,
    h1.map_eq, hmp.map_eq]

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

private theorem measurable_sketchedDesign_gram_inner (n p t z : ℕ)
    (u v₀ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
      ⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
        sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ) := by
  have heq : (fun M : Matrix (Fin n) (Fin p) ℝ ↦
      ⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
        sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ) =
      fun M ↦ ∑ j : Fin p, u.ofLp j * ∑ r : Fin p,
        (∑ k : Fin (n - p), sketchedDesign (canonicalSketch M) M t k j *
          sketchedDesign (canonicalSketch M) M z k r) * v₀.ofLp r := by
    funext M
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; congr 1
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ measurable_const.mul ?_
  refine Finset.measurable_sum _ fun r _ ↦ ?_
  refine (Finset.measurable_sum _ fun k _ ↦ ?_).mul measurable_const
  exact ((Matrix.measurable_apply (i := k) (j := j)).comp
    (measurable_sketchedDesign_canonical n p t)).mul
    ((Matrix.measurable_apply (i := k) (j := r)).comp (measurable_sketchedDesign_canonical n p z))

private theorem small_t_pointwise_bound {n p z t : ℕ} {α₀ ν_const : ℝ}
    (hα₀_pos : 0 < α₀) (hν_pos : 0 < ν_const)
    (hp1 : 1 ≤ p) (htn : t ≤ n) (htz : t < z) (hzn : z ≤ n) (ht1 : 1 ≤ t)
    (ht_lt : (t : ℝ) < α₀ * (n : ℝ)) (hm₂_gt : (3 / 4 : ℝ) * (n : ℝ) < ((n - t : ℕ) : ℝ))
    {M : Matrix (Fin n) (Fin p) ℝ}
    {U : Matrix (Fin t) (Fin p) ℝ} {Xbot : Matrix (Fin (n - t)) (Fin p) ℝ}
    (hU_sub : M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id = U)
    (hB_sub' : M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id = Xbot)
    (hP_pos : (Xbotᵀ * Xbot).PosDef)
    {u v₀ q w : EuclideanSpace ℝ (Fin p)}
    (hq_def : q = ((Xbotᵀ * Xbot)⁻¹ * partialGram Xbot (z - t) (n - t)).toEuclideanLin v₀)
    (hq_norm : ‖q‖ ≤ 2 * ν_const)
    (hq_norm_eq : ‖U.toEuclideanLin q‖ = ‖q‖ * ‖U.toEuclideanLin w‖)
    (hu_lt : ‖U.toEuclideanLin u‖ ^ 2 < 2 * (t : ℝ) + 20 * Real.log (p : ℝ))
    (hw_lt : ‖U.toEuclideanLin w‖ ^ 2 < 2 * (t : ℝ) + 20 * Real.log (p : ℝ)) :
    √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
      |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
        sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ| ≤
      (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) := by
  have hP_M : ((M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id)ᵀ *
      M.submatrix (fun i : Fin (n - t) ↦ ⟨t + i.val, by omega⟩) id).PosDef := by
    simpa [hB_sub'] using hP_pos
  have hwood := (woodbury_sketched_bilinear_bound htn htz.le hzn hP_M u v₀).2
  rw [hU_sub, hB_sub', ← hq_def] at hwood
  have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp1)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hnt_pos : (0 : ℝ) < (n : ℝ) - (t : ℝ) :=
    sub_pos.mpr (by exact_mod_cast (lt_of_lt_of_le htz hzn))
  have h2tlog_nn : 0 ≤ 2 * (t : ℝ) + 20 * Real.log (p : ℝ) :=
    add_nonneg (mul_nonneg zero_le_two ht_pos.le) (mul_nonneg (by norm_num) hlog_nn)
  have hUu_norm : ‖U.toEuclideanLin u‖ ≤ √(2 * (t : ℝ) + 20 * Real.log (p : ℝ)) :=
    Real.le_sqrt_of_sq_le hu_lt.le
  have hUw_norm : ‖U.toEuclideanLin w‖ ≤ √(2 * (t : ℝ) + 20 * Real.log (p : ℝ)) :=
    Real.le_sqrt_of_sq_le hw_lt.le
  have hbilin_le : |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
      sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ| ≤
      8 * ν_const * (2 * (t : ℝ) + 20 * Real.log (p : ℝ)) := by
    have hprod_uu : ‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin w‖ ≤
        2 * (t : ℝ) + 20 * Real.log (p : ℝ) :=
      (mul_le_mul hUu_norm hUw_norm (norm_nonneg _) (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt h2tlog_nn)
    calc |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
          sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ|
        ≤ 4 * ‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin q‖ := hwood
      _ = 4 * ‖q‖ * (‖U.toEuclideanLin u‖ * ‖U.toEuclideanLin w‖) := by rw [hq_norm_eq]; ring
      _ ≤ 4 * (2 * ν_const) * (2 * (t : ℝ) + 20 * Real.log (p : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hq_norm (by norm_num)) hprod_uu
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (by linarith)
      _ = 8 * ν_const * (2 * (t : ℝ) + 20 * Real.log (p : ℝ)) := by ring
  have hs_t_pos : 0 < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) :=
    Real.sqrt_pos.mpr (div_pos hn_pos (mul_pos ht_pos hnt_pos))
  have hnt_ge : (3 / 4 : ℝ) * (n : ℝ) ≤ (n : ℝ) - (t : ℝ) := by
    rw [← Nat.cast_sub htn]; exact hm₂_gt.le
  have hn_div_nt : (n : ℝ) / ((n : ℝ) - (t : ℝ)) ≤ 4 / 3 := (div_le_iff₀ hnt_pos).mpr (by linarith)
  have hsqrt_43_eq : √(4 / 3 : ℝ) = 2 / √3 := by
    rw [Real.sqrt_div zero_le_four, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
  have hs_mul_t : √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * (t : ℝ) ≤
      (2 / √3) * √α₀ * √(n : ℝ) := by
    have hinv_t : √(((t : ℝ))⁻¹) * (t : ℝ) = √(t : ℝ) := by
      calc √(((t : ℝ))⁻¹) * (t : ℝ)
          = √(((t : ℝ))⁻¹) * (√(t : ℝ) * √(t : ℝ)) := by rw [Real.mul_self_sqrt ht_pos.le]
        _ = (√(((t : ℝ))⁻¹) * √(t : ℝ)) * √(t : ℝ) := by ring
        _ = √(((t : ℝ))⁻¹ * (t : ℝ)) * √(t : ℝ) := by
            rw [← Real.sqrt_mul (inv_nonneg.mpr ht_pos.le)]
        _ = √(t : ℝ) := by rw [inv_mul_cancel₀ ht_pos.ne', Real.sqrt_one, one_mul]
    have hdiv_eq : (n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))) =
        ((n : ℝ) / ((n : ℝ) - (t : ℝ))) * ((t : ℝ))⁻¹ := by
      field_simp [ht_pos.ne', hnt_pos.ne']
    have hs_eq : √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * (t : ℝ) =
        √((n : ℝ) / ((n : ℝ) - (t : ℝ))) * √(t : ℝ) := by
      rw [hdiv_eq, Real.sqrt_mul (div_nonneg hn_pos.le hnt_pos.le), mul_assoc, hinv_t]
    have hsqrt_t : √(t : ℝ) ≤ √α₀ * √(n : ℝ) := by
      rw [← Real.sqrt_mul hα₀_pos.le]; exact Real.sqrt_le_sqrt ht_lt.le
    have hsqrt_43 : √((n : ℝ) / ((n : ℝ) - (t : ℝ))) ≤ 2 / √3 :=
      (Real.sqrt_le_sqrt hn_div_nt).trans_eq hsqrt_43_eq
    rw [hs_eq]
    exact (mul_le_mul hsqrt_43 hsqrt_t (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)
  have hs_le_43 : √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) ≤ 2 / √3 := by
    have h1 : (n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ))) ≤ 4 / 3 := by
      calc (n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))
          ≤ (n : ℝ) / (1 * ((n : ℝ) - (t : ℝ))) :=
            div_le_div_of_nonneg_left hn_pos.le (mul_pos one_pos hnt_pos)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast ht1) hnt_pos.le)
        _ = (n : ℝ) / ((n : ℝ) - (t : ℝ)) := by rw [one_mul]
        _ ≤ 4 / 3 := hn_div_nt
    exact (Real.sqrt_le_sqrt h1).trans_eq hsqrt_43_eq
  have h32_le : (32 * ν_const / √3) * (√α₀ * √(n : ℝ)) ≤
      (320 * ν_const / √3) * (√α₀ * √(n : ℝ)) := by
    have hnn : 0 ≤ (ν_const / √3) * (√α₀ * √(n : ℝ)) := by positivity
    calc (32 * ν_const / √3) * (√α₀ * √(n : ℝ))
        = 32 * ((ν_const / √3) * (√α₀ * √(n : ℝ))) := by ring
      _ ≤ 320 * ((ν_const / √3) * (√α₀ * √(n : ℝ))) := mul_le_mul_of_nonneg_right (by norm_num) hnn
      _ = (320 * ν_const / √3) * (√α₀ * √(n : ℝ)) := by ring
  calc √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
          sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ|
      ≤ √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          (8 * ν_const * (2 * (t : ℝ) + 20 * Real.log (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hbilin_le hs_t_pos.le
    _ = 16 * ν_const * (√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * (t : ℝ)) +
        160 * ν_const * (√((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) * Real.log (p : ℝ)) := by ring
    _ ≤ 16 * ν_const * ((2 / √3) * √α₀ * √(n : ℝ)) +
        160 * ν_const * ((2 / √3) * Real.log (p : ℝ)) :=
        add_le_add (mul_le_mul_of_nonneg_left hs_mul_t (by linarith))
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le_43 hlog_nn) (by linarith))
    _ = (32 * ν_const / √3) * (√α₀ * √(n : ℝ)) + (320 * ν_const / √3) * Real.log (p : ℝ) := by ring
    _ ≤ (320 * ν_const / √3) * (√α₀ * √(n : ℝ)) + (320 * ν_const / √3) * Real.log (p : ℝ) :=
        add_le_add h32_le le_rfl
    _ = (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) := by ring

private theorem left_small_t_tail_single {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ ν_const > 0, ∃ c_tail > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z t : ℕ} {α₀ : ℝ},
        α₀ ≤ min (τ₀ / 2) (min (η₀ / 4) (1 / 4)) →
        2 ≤ p → p < n →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        1 ≤ t → (t : ℝ) < α₀ * (n : ℝ) →
        ∀ {u v₀ : EuclideanSpace ℝ (Fin p)}, ‖u‖ = 1 → ‖v₀‖ = 1 →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        μ.real {ω | (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} ≤
          6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ) := by
  obtain ⟨ν_const, hν_pos, c_tail, hc_tail, homega⟩ :=
    exists_gram_inv_and_omegaNu_bound (div_pos hτ₀ zero_lt_two) (div_pos hη₀ zero_lt_two)
  refine ⟨ν_const, hν_pos, c_tail, hc_tail, ?_⟩
  intro Ω _ μ n p z t α₀ hα₀_le hp2 hpn hη hz_lo hz_hi ht1 ht_lt u v₀ hu hv₀ X hX
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hα₀_pos : 0 < α₀ := by
    have : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
    by_contra hle
    have h0 := le_of_not_gt hle
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h0 hn_pos.le]
  have hα₀_τ : α₀ ≤ τ₀ / 2 := hα₀_le.trans (min_le_left _ _)
  have hα₀_η : α₀ ≤ η₀ / 4 := hα₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα₀_quarter : α₀ ≤ 1 / 4 := hα₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have htz : t < z := by
    have : (t : ℝ) < (z : ℝ) := ht_lt.trans_le
      ((mul_le_mul_of_nonneg_right (by linarith : α₀ ≤ τ₀) hn_pos.le).trans hz_lo)
    exact_mod_cast this
  let m₂ : ℕ := n - t
  let z' : ℕ := z - t
  have hzn_lt : z < n := Nat.cast_lt.mp (lt_of_le_of_lt hz_hi (by nlinarith [hn_pos, hτ₀]))
  have hzn : z ≤ n := hzn_lt.le
  have htn : t ≤ n := by omega
  have hm₂_gt : (3 / 4 : ℝ) * (n : ℝ) < (m₂ : ℝ) := by
    have : (t : ℝ) < (1 / 4 : ℝ) * (n : ℝ) := ht_lt.trans_le (by nlinarith)
    dsimp [m₂]; rw [Nat.cast_sub htn]; linarith
  have hm₂_pos : (0 : ℝ) < (m₂ : ℝ) := by linarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hn_pos]
  have hm₂_le_n : (m₂ : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n t
  have hη_bot : η₀ / 2 ≤ ((m₂ : ℝ) - (p : ℝ)) / (m₂ : ℝ) := by
    rw [le_div_iff₀ hm₂_pos]
    have hp_le : (p : ℝ) ≤ (1 - η₀) * (n : ℝ) := by
      linarith [(le_div_iff₀ hn_pos).mp hη]
    have hm_low : (1 - α₀) * (n : ℝ) ≤ (m₂ : ℝ) := by
      dsimp [m₂]; rw [Nat.cast_sub htn]; linarith
    have h1_sub : 0 ≤ 1 - η₀ / 2 := by
      have : η₀ ≤ 1 := hη.trans ((div_le_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) p]))
      linarith
    calc (η₀ / 2) * (m₂ : ℝ)
        ≤ (m₂ : ℝ) - (1 - η₀ / 2) * ((1 - α₀) * (n : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hm_low h1_sub]
      _ ≤ (m₂ : ℝ) - (1 - η₀) * (n : ℝ) := by
          have : η₀ * α₀ / 2 ≥ 0 := by positivity
          nlinarith
      _ ≤ (m₂ : ℝ) - (p : ℝ) := by linarith
  have hpm₂ : p < m₂ := by
    have : (0 : ℝ) < (m₂ : ℝ) - (p : ℝ) :=
      lt_of_lt_of_le (mul_pos (div_pos hη₀ zero_lt_two) hm₂_pos) ((le_div_iff₀ hm₂_pos).mp hη_bot)
    exact_mod_cast (by linarith : (p : ℝ) < (m₂ : ℝ))
  have hz'_lo : (τ₀ / 2) * (m₂ : ℝ) ≤ (z' : ℝ) := by
    have ht_le_half : (t : ℝ) ≤ (τ₀ / 2) * (n : ℝ) := ht_lt.le.trans (by nlinarith)
    dsimp [z']; rw [Nat.cast_sub htz.le]
    nlinarith [mul_le_mul_of_nonneg_left hm₂_le_n (div_pos hτ₀ zero_lt_two).le]
  have hz'_hi : (z' : ℝ) ≤ (1 - τ₀ / 2) * (m₂ : ℝ) := by
    dsimp [z', m₂]; rw [Nat.cast_sub htz.le, Nat.cast_sub htn]
    nlinarith [mul_le_mul_of_nonneg_left hm₂_le_n (div_pos hτ₀ zero_lt_two).le]
  have hz'1 : 1 ≤ z' := by
    have : (0 : ℝ) < (z' : ℝ) := lt_of_lt_of_le (mul_pos (div_pos hτ₀ zero_lt_two) hm₂_pos) hz'_lo
    exact Nat.cast_pos.mp this
  have hz'_lt : z' < m₂ := by dsimp [z', m₂]; omega
  let BadM : Set (Matrix (Fin n) (Fin p) ℝ) :=
    {M | (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
      √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |⟪u, ((sketchedDesign (canonicalSketch M) M t)ᵀ *
          sketchedDesign (canonicalSketch M) M z).toEuclideanLin v₀⟫_ℝ|}
  have hBadM_meas : MeasurableSet BadM :=
    measurableSet_lt measurable_const
      (measurable_const.mul (continuous_abs.measurable.comp
        (measurable_sketchedDesign_gram_inner n p t z u v₀)))
  have hlaw_eq : μ.real {ω | (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} =
      (stdGaussianMatrix n p).real BadM := by
    change μ.real (X ⁻¹' BadM) = _
    rw [Measure.real, Measure.real, ← hX.map_eq, Measure.map_apply_of_aemeasurable hX.aemeasurable
      hBadM_meas]
  rw [hlaw_eq]
  let joinRows : Matrix (Fin t) (Fin p) ℝ × Matrix (Fin m₂) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ :=
    fun (U, Xbot) ↦ Matrix.of fun i j ↦
      if hi : i.val < t then U ⟨i.val, hi⟩ j else Xbot ⟨i.val - t, by omega⟩ j
  have hjoin_meas : Measurable joinRows := by
    refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
    simp only [joinRows, Matrix.of_apply]
    by_cases hi : i.val < t
    · simp only [hi, ↓reduceDIte]
      exact (Matrix.measurable_apply (i := (⟨i.val, hi⟩ : Fin t)) (j := j)).comp measurable_fst
    · simp only [hi, ↓reduceDIte]
      exact (Matrix.measurable_apply (i := (⟨i.val - t, by omega⟩ : Fin m₂)) (j := j)).comp
        measurable_snd
  have hjoin_split : ∀ M : Matrix (Fin n) (Fin p) ℝ,
      joinRows (M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id,
        M.submatrix (fun i : Fin m₂ ↦ ⟨t + i.val, by omega⟩) id) = M := fun M ↦ by
    ext i j
    simp only [joinRows, Matrix.of_apply, Matrix.submatrix_apply, id_eq]
    by_cases hi : i.val < t
    · simp [hi]
    · simp only [hi, ↓reduceDIte]
      congr 1; ext; dsimp; omega
  let BadPair : Set (Matrix (Fin t) (Fin p) ℝ × Matrix (Fin m₂) (Fin p) ℝ) :=
    joinRows ⁻¹' BadM
  have hBadPair_meas : MeasurableSet BadPair := hBadM_meas.preimage hjoin_meas
  have hmap_pair : (stdGaussianMatrix n p).real BadM =
      ((stdGaussianMatrix t p).prod (stdGaussianMatrix m₂ p)).real BadPair := by
    have heq : BadM = (fun M : Matrix (Fin n) (Fin p) ℝ ↦
        (M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id,
         M.submatrix (fun i : Fin m₂ ↦ ⟨t + i.val, by omega⟩) id)) ⁻¹' BadPair := by
      ext M; simp [BadPair, hjoin_split M]
    have hsplit_meas : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦
        (M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id,
         M.submatrix (fun i : Fin m₂ ↦ ⟨t + i.val, by omega⟩) id)) := by
      refine Measurable.prodMk ?_ ?_
      · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          Matrix.measurable_apply (i := (⟨i.val, by omega⟩ : Fin n)) (j := j)
      · exact Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
          Matrix.measurable_apply (i := (⟨t + i.val, by omega⟩ : Fin n)) (j := j)
    rw [heq, Measure.real, Measure.real, ← splitRows_law_eq htn,
      Measure.map_apply hsplit_meas hBadPair_meas]
  rw [hmap_pair]
  let νU : Measure (Matrix (Fin t) (Fin p) ℝ) := stdGaussianMatrix t p
  let νB : Measure (Matrix (Fin m₂) (Fin p) ℝ) := stdGaussianMatrix m₂ p
  let f₁ : Fin z' → Fin m₂ := fun i ↦ ⟨i.val, lt_trans i.isLt hz'_lt⟩
  have hf₁_inj : Function.Injective f₁ := fun _ _ h ↦ by simpa [f₁, Fin.ext_iff] using h
  let e₀ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hg_law : HasLaw (fun Xbot : Matrix (Fin m₂) (Fin p) ℝ ↦
      (Xbot.submatrix f₁ id).toEuclideanLin e₀)
      (stdGaussian (EuclideanSpace ℝ (Fin z'))) νB :=
    hasLaw_toEuclideanLin_stdGaussianMatrix
      (hasLaw_submatrix_rows_stdGaussianMatrix hf₁_inj (HasLaw.id (μ := νB))) he₀_norm
  let BadBot₁ : Set (Matrix (Fin m₂) (Fin p) ℝ) :=
    {Xbot | ¬ ((Xbotᵀ * Xbot).PosDef ∧
      Matrix.spectralNorm ((partialGram Xbot 0 m₂)⁻¹ * partialGram Xbot z' m₂) *
        Matrix.spectralNorm (((z' : ℝ))⁻¹ • partialGram Xbot 0 z') ≤ ν_const)}
  let BadBot₂ : Set (Matrix (Fin m₂) (Fin p) ℝ) :=
    {Xbot | (z' : ℝ) / 2 ≤ |‖(Xbot.submatrix f₁ id).toEuclideanLin e₀‖ ^ 2 - (z' : ℝ)|}
  let BadBot : Set (Matrix (Fin m₂) (Fin p) ℝ) := BadBot₁ ∪ BadBot₂
  have hBadBot₁ : νB.real BadBot₁ ≤ 4 * Real.exp (-c_tail * (p : ℝ)) :=
    homega (by omega) hpm₂ hη_bot hz'_lo hz'_hi (HasLaw.id (μ := νB))
  have hBadBot₂ : νB.real BadBot₂ ≤ 2 * Real.exp (-(τ₀ / 64) * (p : ℝ)) := by
    have htail := measureReal_abs_norm_sq_sub_stdGaussian_ge_le hz'1
      (g := fun Xbot : Matrix (Fin m₂) (Fin p) ℝ ↦ (Xbot.submatrix f₁ id).toEuclideanLin e₀)
      hg_law (ε := 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hmul_eq : (z' : ℝ) * (1 / 2 : ℝ) = (z' : ℝ) / 2 := by ring
    rw [hmul_eq] at htail
    refine htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have hzp : (τ₀ / 2) * (p : ℝ) ≤ (z' : ℝ) :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hpm₂.le) (div_pos hτ₀ zero_lt_two).le).trans
        hz'_lo
    exact (by linarith : -(z' : ℝ) * (1 / 2 : ℝ) ^ 2 / 8 ≤ -(τ₀ / 64) * (p : ℝ))
  have hBadBot_le : νB.real BadBot ≤ 6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) := by
    have h1 : Real.exp (-c_tail * (p : ℝ)) ≤ Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _))
        (Nat.cast_nonneg p))
    have h2 : Real.exp (-(τ₀ / 64) * (p : ℝ)) ≤ Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _))
        (Nat.cast_nonneg p))
    exact (measureReal_union_le BadBot₁ BadBot₂).trans (by linarith)
  let B : Set (Matrix (Fin m₂) (Fin p) ℝ) := toMeasurable νB BadBot
  have hB_meas : MeasurableSet B := measurableSet_toMeasurable νB BadBot
  have hB_sub : BadBot ⊆ B := subset_toMeasurable νB BadBot
  have hB_meas_le : νB B ≤ ENNReal.ofReal (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top νB B)]
    refine ENNReal.ofReal_le_ofReal ?_
    change νB.real B ≤ _
    rw [Measure.real, measure_toMeasurable]
    exact hBadBot_le
  have hslice_good : ∀ Xbot ∉ B,
      (∫⁻ U : Matrix (Fin t) (Fin p) ℝ,
        BadPair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (U, Xbot) ∂νU) ≤
        ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) := fun Xbot hXbot ↦ by
    have hnot_bad : Xbot ∉ BadBot := fun h ↦ hXbot (hB_sub h)
    have h1 : Xbot ∉ BadBot₁ := fun h ↦ hnot_bad (Or.inl h)
    have h2 : Xbot ∉ BadBot₂ := fun h ↦ hnot_bad (Or.inr h)
    simp only [BadBot₁, Set.mem_ofPred_eq, not_not] at h1
    simp only [BadBot₂, Set.mem_ofPred_eq, not_le] at h2
    obtain ⟨hP_pos, hOmega_le⟩ := h1
    let P := Xbotᵀ * Xbot
    let Sz := partialGram Xbot z' m₂
    let q : EuclideanSpace ℝ (Fin p) := (P⁻¹ * Sz).toEuclideanLin v₀
    let w : EuclideanSpace ℝ (Fin p) := if q = 0 then e₀ else ‖q‖⁻¹ • q
    have hw_norm : ‖w‖ = 1 := by
      dsimp [w]
      split_ifs with hq0
      · exact he₀_norm
      · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hqn, inv_mul_cancel₀ hqn.ne']
    have hspec_half : 1 / 2 ≤ Matrix.spectralNorm (((z' : ℝ))⁻¹ • partialGram Xbot 0 z') := by
      have hinner_eq : ‖(Xbot.submatrix f₁ id).toEuclideanLin e₀‖ ^ 2 =
          ⟪e₀, (partialGram Xbot 0 z').toEuclideanLin e₀⟫_ℝ := by
        rw [EuclideanSpace.norm_sq_eq]
        have hlhs : ∑ i : Fin z', ‖((Xbot.submatrix f₁ id).toEuclideanLin e₀) i‖ ^ 2 =
            ∑ i : Fin z', Xbot (f₁ i) ⟨0, by omega⟩ * Xbot (f₁ i) ⟨0, by omega⟩ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hei : ((Xbot.submatrix f₁ id).toEuclideanLin e₀) i = Xbot (f₁ i) ⟨0, by omega⟩ := by
            change ((Xbot.submatrix f₁ id) *ᵥ e₀.ofLp) i = _
            simp [e₀, Matrix.mulVec, dotProduct]
          rw [hei, Real.norm_eq_abs, sq_abs, sq]
        have hrhs : ⟪e₀, (partialGram Xbot 0 z').toEuclideanLin e₀⟫_ℝ =
            partialGram Xbot 0 z' ⟨0, by omega⟩ ⟨0, by omega⟩ := by
          simp only [e₀, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.single_apply]
          rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun j _ hj ↦ by simp [hj])
            (fun h ↦ False.elim (h (Finset.mem_univ _)))]
          change ((partialGram Xbot 0 z') *ᵥ (EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)).ofLp)
            ⟨0, by omega⟩ * 1 = _
          simp [Matrix.mulVec, dotProduct]
        rw [hlhs, hrhs, partialGram_def]
        simp only [Matrix.sum_apply, Matrix.vecMulVec_apply]
        exact Finset.sum_bij (fun i _ ↦ f₁ i)
          (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_le _, i.isLt⟩)
          (fun _ _ _ _ h ↦ hf₁_inj h)
          (fun k hk ↦ ⟨⟨k.val, (Finset.mem_filter.mp hk).2.2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ ↦ rfl)
      have hgt_half : (z' : ℝ) / 2 < ‖(Xbot.submatrix f₁ id).toEuclideanLin e₀‖ ^ 2 := by
        linarith [(abs_lt.mp h2).1]
      have hz'_pos : (0 : ℝ) < (z' : ℝ) := by exact_mod_cast hz'1
      have hlow_inner :
          1 / 2 ≤ ⟪e₀, (((z' : ℝ))⁻¹ • partialGram Xbot 0 z').toEuclideanLin e₀⟫_ℝ := by
        have hid : (((z' : ℝ))⁻¹ • partialGram Xbot 0 z').toEuclideanLin e₀ =
            ((z' : ℝ))⁻¹ • (partialGram Xbot 0 z').toEuclideanLin e₀ := by
          ext j
          change (((z' : ℝ)⁻¹ • partialGram Xbot 0 z') *ᵥ e₀.ofLp) j = _
          simp [Matrix.smul_mulVec]
        rw [hid, real_inner_smul_right, ← hinner_eq]
        rw [show (1 / 2 : ℝ) = ((z' : ℝ))⁻¹ * ((z' : ℝ) / 2) by field_simp [hz'_pos.ne']]
        exact mul_le_mul_of_nonneg_left hgt_half.le (inv_nonneg.mpr hz'_pos.le)
      have hnorm_op : ‖(((z' : ℝ))⁻¹ • partialGram Xbot 0 z').toEuclideanLin e₀‖ ≤
          Matrix.spectralNorm (((z' : ℝ))⁻¹ • partialGram Xbot 0 z') :=
        (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans_eq (by rw [he₀_norm, mul_one])
      exact hlow_inner.trans ((le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
        (by rw [he₀_norm, one_mul]; exact hnorm_op)))
    have hPS_le : Matrix.spectralNorm (P⁻¹ * Sz) ≤ 2 * ν_const := by
      have h1 : (1 / 2 : ℝ) * Matrix.spectralNorm (P⁻¹ * Sz) ≤
          Matrix.spectralNorm (P⁻¹ * Sz) *
            Matrix.spectralNorm (((z' : ℝ))⁻¹ • partialGram Xbot 0 z') := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hspec_half (Matrix.spectralNorm_nonneg _)
      have hOmega' : Matrix.spectralNorm (P⁻¹ * Sz) *
          Matrix.spectralNorm (((z' : ℝ))⁻¹ • partialGram Xbot 0 z') ≤ ν_const := by
        simpa only [P, Sz, partialGram_zero_full] using hOmega_le
      linarith
    have hq_norm : ‖q‖ ≤ 2 * ν_const :=
      (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans
        ((mul_le_mul_of_nonneg_right hPS_le (norm_nonneg _)).trans_eq (by rw [hv₀, mul_one]))
    let Eu : Set (Matrix (Fin t) (Fin p) ℝ) :=
      {U | 2 * (t : ℝ) + 20 * Real.log (p : ℝ) ≤ ‖U.toEuclideanLin u‖ ^ 2}
    let Ew : Set (Matrix (Fin t) (Fin p) ℝ) :=
      {U | 2 * (t : ℝ) + 20 * Real.log (p : ℝ) ≤ ‖U.toEuclideanLin w‖ ^ 2}
    have hEu : νU.real Eu ≤ (p : ℝ) ^ (-5 : ℝ) := by
      have htail := measureReal_norm_sq_stdGaussian_ge_le_quarter ht1
        (hasLaw_toEuclideanLin_stdGaussianMatrix (HasLaw.id (μ := νU)) hu)
        (20 * Real.log (p : ℝ))
      refine htail.trans_eq ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [show -(20 * Real.log (p : ℝ)) / 4 = (-5 : ℝ) * Real.log (p : ℝ) by ring, mul_comm,
        ← Real.rpow_def_of_pos hp_pos]
    have hEw : νU.real Ew ≤ (p : ℝ) ^ (-5 : ℝ) := by
      have htail := measureReal_norm_sq_stdGaussian_ge_le_quarter ht1
        (hasLaw_toEuclideanLin_stdGaussianMatrix (HasLaw.id (μ := νU)) hw_norm)
        (20 * Real.log (p : ℝ))
      refine htail.trans_eq ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      rw [show -(20 * Real.log (p : ℝ)) / 4 = (-5 : ℝ) * Real.log (p : ℝ) by ring, mul_comm,
        ← Real.rpow_def_of_pos hp_pos]
    have hslice_sub : {U : Matrix (Fin t) (Fin p) ℝ | (U, Xbot) ∈ BadPair} ⊆ Eu ∪ Ew := by
      intro U hU
      by_contra hnot
      simp only [Set.mem_union, not_or, Eu, Ew, Set.mem_ofPred_eq, not_le] at hnot
      obtain ⟨hu_lt, hw_lt⟩ := hnot
      let M := joinRows (U, Xbot)
      have hU_sub : M.submatrix (fun i : Fin t ↦ ⟨i.val, by omega⟩) id = U := by
        ext i j; simp [M, joinRows, i.isLt]
      have hB_sub' : M.submatrix (fun i : Fin m₂ ↦ ⟨t + i.val, by omega⟩) id = Xbot := by
        ext i j
        have hno : ¬ (t + i.val < t) := by omega
        simp [M, joinRows, hno]
      have hq_norm_eq : ‖U.toEuclideanLin q‖ = ‖q‖ * ‖U.toEuclideanLin w‖ := by
        by_cases hq0 : q = 0
        · simp [hq0]
        · have hqn : 0 < ‖q‖ := norm_pos_iff.mpr hq0
          have hw_eq : w = ‖q‖⁻¹ • q := by simp [w, hq0]
          calc ‖U.toEuclideanLin q‖ = ‖U.toEuclideanLin (‖q‖ • w)‖ := by
                rw [hw_eq, smul_smul, mul_inv_cancel₀ hqn.ne', one_smul]
            _ = ‖q‖ * ‖U.toEuclideanLin w‖ := by
                rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hqn]
      have hfinal := small_t_pointwise_bound hα₀_pos hν_pos (by omega) htn htz hzn ht1 ht_lt
        hm₂_gt hU_sub hB_sub' hP_pos rfl hq_norm hq_norm_eq hu_lt hw_lt
      exact absurd hU (not_lt.mpr hfinal)
    have hsec_eq : (fun U : Matrix (Fin t) (Fin p) ℝ ↦
        BadPair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (U, Xbot)) =
        {U | (U, Xbot) ∈ BadPair}.indicator (1 : Matrix (Fin t) (Fin p) ℝ → ℝ≥0∞) := by
      funext U; by_cases h : (U, Xbot) ∈ BadPair <;> simp [h]
    have hsec_meas : MeasurableSet {U : Matrix (Fin t) (Fin p) ℝ | (U, Xbot) ∈ BadPair} :=
      hBadPair_meas.preimage (measurable_id.prodMk measurable_const)
    rw [hsec_eq, lintegral_indicator_one hsec_meas, ← ENNReal.ofReal_toReal (measure_ne_top νU _)]
    refine ENNReal.ofReal_le_ofReal ?_
    change νU.real {U | (U, Xbot) ∈ BadPair} ≤ 2 * (p : ℝ) ^ (-5 : ℝ)
    exact (measureReal_mono hslice_sub (measure_ne_top νU _)).trans
      ((measureReal_union_le Eu Ew).trans (by linarith))
  have htonelli : (νU.prod νB) BadPair ≤
      ENNReal.ofReal
        (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ)) := by
    rw [← lintegral_indicator_one hBadPair_meas,
      lintegral_prod_symm _ (measurable_one.indicator hBadPair_meas).aemeasurable]
    let g : Matrix (Fin m₂) (Fin p) ℝ → ℝ≥0∞ := fun Xbot ↦
      ∫⁻ U, BadPair.indicator (fun _ ↦ (1 : ℝ≥0∞)) (U, Xbot) ∂νU
    have hg_le1 : ∀ Xbot, g Xbot ≤ 1 := fun Xbot ↦ by
      calc g Xbot
          ≤ ∫⁻ _U, (1 : ℝ≥0∞) ∂νU := lintegral_mono fun U ↦ by
            by_cases h : (U, Xbot) ∈ BadPair <;> simp [h]
        _ = 1 := by simp
    change ∫⁻ Xbot, g Xbot ∂νB ≤ _
    rw [← lintegral_add_compl g hB_meas]
    have hpart1 : ∫⁻ Xbot in B, g Xbot ∂νB ≤
        ENNReal.ofReal (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ))) :=
      (setLIntegral_mono' hB_meas fun Xbot _ ↦ hg_le1 Xbot).trans
        (by simpa using hB_meas_le)
    have hpart2 : ∫⁻ Xbot in Bᶜ, g Xbot ∂νB ≤ ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) := by
      have hm := setLIntegral_mono' (μ := νB) hB_meas.compl fun Xbot hXbot ↦ hslice_good Xbot hXbot
      calc ∫⁻ Xbot in Bᶜ, g Xbot ∂νB
          ≤ ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) * νB Bᶜ := by
            simpa [mul_comm] using hm
        _ ≤ ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left ((measure_mono (Set.subset_univ _)).trans_eq measure_univ)
              (by positivity)
        _ = ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) := mul_one _
    calc ∫⁻ Xbot in B, g Xbot ∂νB + ∫⁻ Xbot in Bᶜ, g Xbot ∂νB
        ≤ ENNReal.ofReal (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ))) +
          ENNReal.ofReal (2 * (p : ℝ) ^ (-5 : ℝ)) := add_le_add hpart1 hpart2
      _ = ENNReal.ofReal (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) +
          2 * (p : ℝ) ^ (-5 : ℝ)) := (ENNReal.ofReal_add (by positivity) (by positivity)).symm
  rw [Measure.real]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

private theorem offBurnInGrid_small_t_consts {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_off > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z : ℕ} {α₀ : ℝ},
        α₀ ≤ min (τ₀ / 2) (min (η₀ / 4) (1 / 4)) →
        2 ≤ p → p < n →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {u v₀ : EuclideanSpace ℝ (Fin p)}, ‖u‖ = 1 → ‖v₀‖ = 1 →
        ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ}, HasLaw X (stdGaussianMatrix n p) μ →
        μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀,
          C_off * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} ≤
          6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  obtain ⟨ν_const, hν_pos, c_tail, hc_tail, hleft⟩ := left_small_t_tail_single hτ₀ hη₀
  refine ⟨320 * ν_const / √3, by positivity, min c_tail (τ₀ / 64), by positivity, ?_⟩
  intro Ω _ μ n p z α₀ hα₀_le hp2 hpn hη hz_lo hz_hi u v₀ hu hv₀ X hX
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hzn : z ≤ n := by
    have : (z : ℝ) ≤ (n : ℝ) := hz_hi.trans (by nlinarith [hn_pos, hτ₀])
    exact_mod_cast this
  let T := Finset.Icc 1 (n - 1) \ burnInGrid n α₀
  have hsub_eq : {ω : Ω | ∃ t ∈ T,
      (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
        √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
            sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} =
      ⋃ t ∈ T, {ω : Ω |
        (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} := by
    ext ω; simp [T]
  have hpt : ∀ t ∈ T,
      μ.real {ω : Ω |
        (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} ≤
        6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ) := by
    intro t ht
    obtain ⟨ht_icc, ht_not⟩ := Finset.mem_sdiff.mp ht
    obtain ⟨ht1, htn1⟩ := Finset.mem_Icc.mp ht_icc
    have hnot_cond : ¬ (α₀ * (n : ℝ) ≤ (t : ℝ) ∧ (t : ℝ) ≤ (1 - α₀) * (n : ℝ)) := fun h ↦
      ht_not (mem_burnInGrid_iff.mpr ⟨⟨ht1, htn1⟩, h⟩)
    rcases not_and_or.mp hnot_cond with hlt | hgt
    · exact hleft hα₀_le hp2 hpn hη hz_lo hz_hi ht1 (lt_of_not_ge hlt) hu hv₀ hX
    · have ht_gt := lt_of_not_ge hgt
      have htn : t ≤ n := by omega
      let t' : ℕ := n - t
      let z' : ℕ := n - z
      have ht'1 : 1 ≤ t' := by dsimp [t']; omega
      have ht'_lt : (t' : ℝ) < α₀ * (n : ℝ) := by
        dsimp [t']; rw [Nat.cast_sub htn]; linarith
      have hz'_lo : τ₀ * (n : ℝ) ≤ (z' : ℝ) := by
        dsimp [z']; rw [Nat.cast_sub hzn]; linarith
      have hz'_hi : (z' : ℝ) ≤ (1 - τ₀) * (n : ℝ) := by
        dsimp [z']; rw [Nat.cast_sub hzn]; linarith
      let X_rev : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ (X ω).submatrix (revRow n) id
      have hX_rev : HasLaw X_rev (stdGaussianMatrix n p) μ :=
        hasLaw_submatrix_rows_stdGaussianMatrix (revRow_injective n) hX
      let NullPos : Set Ω := {ω | ¬ ((X ω)ᵀ * X ω).PosDef}
      have hNull : μ.real NullPos = 0 := by
        have hae := ae_posDef_gram_stdGaussianMatrix hpn.le hX
        have h0 : μ NullPos = 0 := by rwa [ae_iff] at hae
        simp [Measure.real, h0]
      let BadR : Set Ω := {ω | (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
        √((n : ℝ) / ((t' : ℝ) * ((n : ℝ) - (t' : ℝ)))) *
          |⟪u, ((sketchedDesign (canonicalSketch (X_rev ω)) (X_rev ω) t')ᵀ *
            sketchedDesign (canonicalSketch (X_rev ω)) (X_rev ω) z').toEuclideanLin v₀⟫_ℝ|}
      have hBadR := hleft hα₀_le hp2 hpn hη hz'_lo hz'_hi ht'1 ht'_lt hu hv₀ hX_rev
      have hsub : {ω : Ω |
          (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} ⊆
          NullPos ∪ BadR := by
        intro ω hω
        by_cases hpos : ((X ω)ᵀ * X ω).PosDef
        · right
          have hrev := rev_sketchedDesign_transpose_mul hpos htn hzn
          have hfac : (t' : ℝ) * ((n : ℝ) - (t' : ℝ)) = (t : ℝ) * ((n : ℝ) - (t : ℝ)) := by
            dsimp [t']; rw [Nat.cast_sub htn]; ring
          change _ < _ at hω
          change _ < _
          rw [hfac]
          simpa [X_rev, t', z', hrev] using hω
        · exact Or.inl hpos
      exact (measureReal_mono hsub (measure_ne_top μ _)).trans
        ((measureReal_union_le NullPos BadR).trans (by linarith))
  have hcard : (T.card : ℝ) ≤ (n : ℝ) := by
    have hle : T.card ≤ (Finset.Icc 1 (n - 1)).card := Finset.card_le_card Finset.sdiff_subset
    rw [Nat.card_Icc] at hle
    exact_mod_cast hle.trans (by omega : n - 1 + 1 - 1 ≤ n)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  calc μ.real {ω | ∃ t ∈ T,
        (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
          √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
            |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
              sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|}
      ≤ ∑ t ∈ T, μ.real {ω |
          (320 * ν_const / √3) * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
            √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
              |⟪u, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} := by
        rw [hsub_eq]; exact measureReal_biUnion_finset_le T _
    _ ≤ ∑ _t ∈ T,
          (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ)) :=
        Finset.sum_le_sum hpt
    _ = (T.card : ℝ) *
          (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (n : ℝ) *
          (6 * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) + 2 * (p : ℝ) ^ (-5 : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = 6 * (n : ℝ) * Real.exp (-(min c_tail (τ₀ / 64)) * (p : ℝ)) +
          2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by ring

private theorem measurable_sketchedDesign_gram_prod_inner (n p t z : ℕ)
    (v₀ : EuclideanSpace ℝ (Fin p)) :
    Measurable (fun q : EuclideanSpace ℝ (Fin p) × Matrix (Fin n) (Fin p) ℝ ↦
      ⟪q.1, ((sketchedDesign (canonicalSketch q.2) q.2 t)ᵀ *
        sketchedDesign (canonicalSketch q.2) q.2 z).toEuclideanLin v₀⟫_ℝ) := by
  have heq : (fun q : EuclideanSpace ℝ (Fin p) × Matrix (Fin n) (Fin p) ℝ ↦
      ⟪q.1, ((sketchedDesign (canonicalSketch q.2) q.2 t)ᵀ *
        sketchedDesign (canonicalSketch q.2) q.2 z).toEuclideanLin v₀⟫_ℝ) =
      fun q ↦ ∑ j : Fin p, q.1 j * ∑ r : Fin p,
        (∑ k : Fin (n - p), sketchedDesign (canonicalSketch q.2) q.2 t k j *
          sketchedDesign (canonicalSketch q.2) q.2 z k r) * v₀.ofLp r := by
    funext q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [mul_comm]; congr 1
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  refine ((PiLp.continuous_apply 2 (fun _ : Fin p ↦ ℝ) j).measurable.comp measurable_fst).mul ?_
  refine Finset.measurable_sum _ fun r _ ↦ ?_
  refine (Finset.measurable_sum _ fun k _ ↦ ?_).mul measurable_const
  exact ((Matrix.measurable_apply (i := k) (j := j)).comp
    ((measurable_sketchedDesign_canonical n p t).comp measurable_snd)).mul
    ((Matrix.measurable_apply (i := k) (j := r)).comp
      ((measurable_sketchedDesign_canonical n p z).comp measurable_snd))

/-- Uniform off-burn-in sample-split sketched Gram bilinear bound over
`Finset.Icc 1 (n - 1) \ burnInGrid n α₀` (`cpreg.tex:1090-1136`).
Controls `√(n / (t (n - t))) |⟨vHat, W_t^\top W_z v₀⟩|` via Woodbury capacitance contraction
and row-block splitting whenever `vHat` is unit and independent of `X`. -/
theorem exists_offBurnInGrid_sampleSplit_gram_bound {τ₀ η₀ : ℝ} (hτ₀ : 0 < τ₀) (hη₀ : 0 < η₀) :
    ∃ C_off > 0, ∃ c_exp > 0,
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p z : ℕ} {α₀ : ℝ},
        α₀ ≤ min (τ₀ / 2) (min (η₀ / 4) (1 / 4)) →
        2 ≤ p → p < n →
        η₀ ≤ ((n : ℝ) - (p : ℝ)) / (n : ℝ) →
        τ₀ * (n : ℝ) ≤ (z : ℝ) → (z : ℝ) ≤ (1 - τ₀) * (n : ℝ) →
        ∀ {vHat : Ω → EuclideanSpace ℝ (Fin p)} {v₀ : EuclideanSpace ℝ (Fin p)},
          AEMeasurable vHat μ → (∀ ω, ‖vHat ω‖ = 1) → ‖v₀‖ = 1 →
          ∀ {X : Ω → Matrix (Fin n) (Fin p) ℝ},
            HasLaw X (stdGaussianMatrix n p) μ → IndepFun vHat X μ →
            μ.real {ω | ∃ t ∈ Finset.Icc 1 (n - 1) \ burnInGrid n α₀,
              C_off * (√α₀ * √(n : ℝ) + Real.log (p : ℝ)) <
                √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
                  |⟪vHat ω, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
                    sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} ≤
              6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ) := by
  obtain ⟨C_off, hC_off, c_exp, hc_exp, hfixed⟩ := offBurnInGrid_small_t_consts hτ₀ hη₀
  refine ⟨C_off, hC_off, c_exp, hc_exp, ?_⟩
  intro Ω _ μ n p z α₀ hα₀_le hp2 hpn hη hz_lo hz_hi vHat v₀ hv_aem hv_unit hv₀ X hX hind
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  let ν_v : Measure (EuclideanSpace ℝ (Fin p)) := μ.map vHat
  let P : Measure (Matrix (Fin n) (Fin p) ℝ) := stdGaussianMatrix n p
  have : IsProbabilityMeasure ν_v := (Measure.isProbabilityMeasure_map_iff hv_aem).mpr inferInstance
  have hv_law : HasLaw vHat ν_v μ := ⟨hv_aem, rfl⟩
  have hprod_law : HasLaw (fun ω ↦ (vHat ω, X ω)) (ν_v.prod P) μ :=
    hind.hasLaw_prod hv_law hX
  let T := Finset.Icc 1 (n - 1) \ burnInGrid n α₀
  let c_thr : ℝ := C_off * (√α₀ * √(n : ℝ) + Real.log (p : ℝ))
  let E : Set (EuclideanSpace ℝ (Fin p) × Matrix (Fin n) (Fin p) ℝ) :=
    {q | ∃ t ∈ T, c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
      |⟪q.1, ((sketchedDesign (canonicalSketch q.2) q.2 t)ᵀ *
        sketchedDesign (canonicalSketch q.2) q.2 z).toEuclideanLin v₀⟫_ℝ|}
  have hE_meas : MeasurableSet E := by
    have heq : E = ⋃ t ∈ T, {q : EuclideanSpace ℝ (Fin p) × Matrix (Fin n) (Fin p) ℝ |
        c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
          |⟪q.1, ((sketchedDesign (canonicalSketch q.2) q.2 t)ᵀ *
            sketchedDesign (canonicalSketch q.2) q.2 z).toEuclideanLin v₀⟫_ℝ|} := by
      ext q; simp [E]
    rw [heq]
    exact Finset.measurableSet_biUnion T fun t _ ↦
      measurableSet_lt measurable_const
        (measurable_const.mul (continuous_abs.measurable.comp
          (measurable_sketchedDesign_gram_prod_inner n p t z v₀)))
  have hmap_eq : μ {ω | ∃ t ∈ T,
      c_thr < √((n : ℝ) / ((t : ℝ) * ((n : ℝ) - (t : ℝ)))) *
        |⟪vHat ω, ((sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
          sketchedDesign (canonicalSketch (X ω)) (X ω) z).toEuclideanLin v₀⟫_ℝ|} =
      (ν_v.prod P) E := by
    rw [← hprod_law.map_eq, Measure.map_apply_of_aemeasurable hprod_law.aemeasurable hE_meas]; rfl
  have hae_v : ∀ᵐ u ∂ν_v, ‖u‖ = 1 := by
    have hms : MeasurableSet {u : EuclideanSpace ℝ (Fin p) | ‖u‖ = 1} :=
      (isClosed_eq continuous_norm continuous_const).measurableSet
    rw [ae_map_iff hv_aem hms]
    exact Filter.Eventually.of_forall hv_unit
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
  have hslice_ae : ∀ᵐ u ∂ν_v,
      (∫⁻ M, E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, M) ∂P) ≤
        ENNReal.ofReal
          (6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ)) :=
    hae_v.mono fun u hu ↦ by
      have hsec_eq : (fun M ↦ E.indicator (fun _ ↦ (1 : ℝ≥0∞)) (u, M)) =
          (Prod.mk u ⁻¹' E).indicator (1 : Matrix (Fin n) (Fin p) ℝ → ℝ≥0∞) := by
        funext M; by_cases hq : (u, M) ∈ E <;> simp [hq]
      have hsec_meas : MeasurableSet (Prod.mk u ⁻¹' E) :=
        hE_meas.preimage (measurable_const.prodMk measurable_id)
      rw [hsec_eq, lintegral_indicator_one hsec_meas, ← ENNReal.ofReal_toReal (measure_ne_top P _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact hfixed hα₀_le hp2 hpn hη hz_lo hz_hi hu hv₀ (HasLaw.id (μ := P))
  have htonelli : (ν_v.prod P) E ≤
      ENNReal.ofReal
        (6 * (n : ℝ) * Real.exp (-c_exp * (p : ℝ)) + 2 * (n : ℝ) * (p : ℝ) ^ (-5 : ℝ)) := by
    rw [← lintegral_indicator_one hE_meas,
      lintegral_prod _ (measurable_one.indicator hE_meas).aemeasurable]
    refine (lintegral_mono_ae hslice_ae).trans ?_
    simp
  rw [Measure.real, hmap_eq]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top htonelli).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

end Papers.arxiv_2208_06326

end

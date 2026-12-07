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

public import Papers.arxiv_2208_06326.Defs
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.Wishart.Bartlett
public import TauCeti.RepresentationTheory.Compact.Haar
public import TauCeti.Topology.Algebra.OrthogonalGroup

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stiefel Haar Pushforwards, Thin QR, and Generalized Matrix-Variate Beta Laws

This module formalizes `uniformStiefelMeasure`, `rowSliceTop`, and Mitra's density-free
`matrixBetaMeasure`, together with the Borel-measurable thin QR decomposition `(qrQ, qrR)`,
right-inverse and Gram-factor reconstructions (`qrRRightInv`, `gramThinR`), and Lemma 7
(`\label{lemma:generalised-beta}`, `cpreg.tex:1219-1252`) of Gao and Wang (`arXiv:2208.06326v2`).

## Main declarations

* `Papers.arxiv_2208_06326.uniformStiefelMeasure`, `Papers.arxiv_2208_06326.rowSliceTop`,
  `Papers.arxiv_2208_06326.matrixBetaMeasure`: Stiefel Haar pushforward, top-`t` row-slice Gram
  operator, and Mitra's density-free matrix-variate Beta distribution.
* `Papers.arxiv_2208_06326.qrQ`, `Papers.arxiv_2208_06326.qrR`,
  `Papers.arxiv_2208_06326.ae_qr_exists_unique`,
  `Papers.arxiv_2208_06326.hasLaw_qrQ_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.indepFun_qrQ_qrR_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.hasLaw_qrR_diag_sq_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.hasLaw_qrR_offDiag_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.hasLaw_rowSliceTop_qrQ_stdGaussianMatrix`,
  `Papers.arxiv_2208_06326.indepFun_rowSliceTop_qrQ_gram_stdGaussianMatrix`: Borel-measurable thin
  QR decomposition and all claims of Lemma 7 (`cpreg.tex:1219-1252`).
* `Papers.arxiv_2208_06326.qrRRightInv`, `Papers.arxiv_2208_06326.ae_qrRRightInv_spec`,
  `Papers.arxiv_2208_06326.gramThinR`, `Papers.arxiv_2208_06326.ae_gramThinR_eq_qrR`:
  Borel-measurable Moore–Penrose right inverse and Gram-only Cholesky reconstruction of `qrR`.

## Source correspondence

* `cpreg.tex`:
  * Lines 1219–1252: `qrQ`, `qrR`, `ae_qr_exists_unique`,
    `hasLaw_qrQ_stdGaussianMatrix`, `indepFun_qrQ_qrR_stdGaussianMatrix`,
    `hasLaw_qrR_diag_sq_stdGaussianMatrix`, `hasLaw_qrR_offDiag_stdGaussianMatrix`,
    `hasLaw_rowSliceTop_qrQ_stdGaussianMatrix`, `indepFun_rowSliceTop_qrQ_gram_stdGaussianMatrix`.
  * Line 1363: `qrRRightInv`, `ae_qrRRightInv_spec`, `gramThinR`,
    `ae_gramThinR_eq_qrR`.

## Formalization Notes

None in this module (in `cpreg.tex:1222, 1230`, `Q ∈ O^{n×n}` / `O^{p×n}` are typographical slips
for `Q ∈ O^{n×r}` with `r = min(n, p)` as stated on line 1221).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix MatrixOrder

/-! ### 1. Uniform Stiefel Measure, Top-Slice Gram Operator, and Matrix-Variate Beta Law -/
private theorem measurable_matrix_mul_const {l m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun A : Matrix (Fin l) (Fin m) ℝ ↦ A * B) :=
  (continuous_id.matrix_mul continuous_const).measurable
private theorem measurable_const_mul_matrix {l m n : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) :
    Measurable (fun B : Matrix (Fin m) (Fin n) ℝ ↦ A * B) :=
  (continuous_const.matrix_mul continuous_id).measurable
private theorem measurable_matrix_transpose (m n : ℕ) :
    Measurable (Matrix.transpose : Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin m) ℝ) :=
  continuous_id.matrix_transpose.measurable
private theorem measurable_submatrix {m n k l : ℕ} (r : Fin k → Fin m) (c : Fin l → Fin n) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℝ ↦ M.submatrix r c) :=
  Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    Matrix.measurable_apply (i := r i) (j := c j)
private theorem continuous_quadForm {r : ℕ} (v : EuclideanSpace ℝ (Fin r)) :
    Continuous (fun B : Matrix (Fin r) (Fin r) ℝ ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) := by
  have heq : (fun B : Matrix (Fin r) (Fin r) ℝ ↦ ⟪v, B.toEuclideanLin v⟫_ℝ) =
      fun B ↦ ∑ j₁ : Fin r, (∑ j₂ : Fin r, B j₁ j₂ * v.ofLp j₂) * v.ofLp j₁ := by
    funext B; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]; rfl
  rw [heq]; fun_prop
private theorem isProb_map {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) := (Measure.isProbabilityMeasure_map_iff hf).mpr inferInstance
private theorem hasLaw_comp_map {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {ν : Measure α} {ρ : Measure β} {X : Ω → α}
    (hX : HasLaw X ν μ) {g : α → β} (hg : Measurable g) (hmap : ν.map g = ρ) :
    HasLaw (fun ω ↦ g (X ω)) ρ μ :=
  ⟨hg.comp_aemeasurable hX.aemeasurable, by
    change μ.map (g ∘ X) = ρ
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable, hX.map_eq, hmap]⟩
private theorem hasLaw_and_indepFun_of_map_prod {Ω α β : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [MeasurableSpace β] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν₁ : Measure α} [IsProbabilityMeasure ν₁] {ν₂ : Measure β} [IsProbabilityMeasure ν₂]
    {f : Ω → α} {g : Ω → β} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (hprod : μ.map (fun ω ↦ (f ω, g ω)) = ν₁.prod ν₂) :
    HasLaw f ν₁ μ ∧ IndepFun f g μ := by
  have h1 : μ.map f = ν₁ := by
    have heq : f = Prod.fst ∘ fun ω ↦ (f ω, g ω) := rfl
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hf.prodMk hg),
      hprod]
    exact Measure.fst_prod
  have h2 : μ.map g = ν₂ := by
    have heq : g = Prod.snd ∘ fun ω ↦ (f ω, g ω) := rfl
    rw [heq, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hf.prodMk hg),
      hprod]
    exact Measure.snd_prod
  exact ⟨{ aemeasurable := hf, map_eq := h1 },
    (indepFun_iff_map_prod_eq_prod_map_map hf hg).mpr (by rw [hprod, h1, h2])⟩
private theorem mem_orthogonalGroup_of_mul_transpose_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (h : M * Mᵀ = 1) : M ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
  Unitary.mem_iff.mpr ⟨by simpa [Matrix.star_eq_conjTranspose] using mul_eq_one_comm.mp h,
    by simpa [Matrix.star_eq_conjTranspose] using h⟩
private theorem submatrix_one_injective_orthonormalCols {m k : ℕ} {f : Fin k → Fin m}
    (hf : Function.Injective f) :
    ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id f).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]; ext j₁ j₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]
  rw [Finset.sum_eq_single (f j₁)
    (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp [hf.eq_iff]
private theorem submatrix_one_castLE_orthonormalCols {m k : ℕ} (h : k ≤ m) :
    ((1 : Matrix (Fin m) (Fin m) ℝ).submatrix id (Fin.castLE h)).IsOrthonormalCols :=
  submatrix_one_injective_orthonormalCols (Fin.castLE_injective h)
private theorem mul_submatrix_one {l m k : ℕ} (A : Matrix (Fin l) (Fin m) ℝ) (f : Fin k → Fin m) :
    A * (1 : Matrix (Fin m) (Fin m) ℝ).submatrix id f = A.submatrix id f := by
  ext i j; simp only [Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single (f j)
    (fun x _ hx ↦ by simp [hx]) (fun h ↦ False.elim (h (Finset.mem_univ _)))]
  simp
private theorem measurable_dite_subtype {α : Type*} [MeasurableSpace α] {s : Set α}
    [DecidablePred (· ∈ s)] (hs : MeasurableSet s) (base : s) :
    Measurable (fun x : α ↦ if hx : x ∈ s then (⟨x, hx⟩ : s) else base) := by
  classical
  have hemb : MeasurableEmbedding (Subtype.val : s → α) := MeasurableEmbedding.subtype_coe hs
  intro t ht
  have hpre : (fun x : α ↦ if hx : x ∈ s then (⟨x, hx⟩ : s) else base) ⁻¹' t =
      Subtype.val '' t ∪ (sᶜ ∩ if base ∈ t then Set.univ else ∅) := by
    ext x; by_cases hx : x ∈ s
    · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨y, hyt, hyx⟩ ↦ (Subtype.ext hyx : y = ⟨x, hx⟩) ▸ hyt⟩
    · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
      refine ⟨fun hbt ↦ Or.inr (by simp [hbt]), ?_⟩
      rintro (⟨y, _, hyx⟩ | h2)
      · exact absurd (hyx ▸ y.2) hx
      · by_cases hbt : base ∈ t <;> simp_all
  rw [hpre]; refine (hemb.measurableSet_image.mpr ht).union (hs.compl.inter ?_)
  by_cases hbt : base ∈ t <;> simp [hbt]

/-- Uniform distribution on the Stiefel manifold `O^{n × r}` (`r ≤ n`), defined as the pushforward
of normalized Haar measure on `O(n)` onto the first `r` columns (`Measure.dirac 0` if `n < r`). -/
def uniformStiefelMeasure (n r : ℕ) : Measure (Matrix (Fin n) (Fin r) ℝ) :=
  if h : r ≤ n then
    (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map (fun H ↦ H.1.submatrix id (Fin.castLE h))
  else Measure.dirac 0
theorem uniformStiefelMeasure_def (n r : ℕ) : uniformStiefelMeasure n r =
      if h : r ≤ n then
        (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map (fun H ↦ H.1.submatrix id (Fin.castLE h))
      else Measure.dirac 0 := by rfl
theorem uniformStiefelMeasure_of_le {n r : ℕ} (h : r ≤ n) : uniformStiefelMeasure n r =
      (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map
        (fun H ↦ H.1.submatrix id (Fin.castLE h)) := by simp [uniformStiefelMeasure, h]
private theorem measurable_stiefelProj {n r : ℕ} (h : r ≤ n) :
    Measurable (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) :=
  (measurable_submatrix id (Fin.castLE h)).comp measurable_subtype_coe
instance isProbabilityMeasure_uniformStiefelMeasure (n r : ℕ) :
    IsProbabilityMeasure (uniformStiefelMeasure n r) := by
  by_cases h : r ≤ n
  · rw [uniformStiefelMeasure_of_le h]; exact isProb_map (measurable_stiefelProj h).aemeasurable
  · simp only [uniformStiefelMeasure, h, ↓reduceDIte]; infer_instance

theorem ae_isOrthonormalCols_uniformStiefelMeasure {n r : ℕ} (h : r ≤ n) :
    ∀ᵐ Q ∂uniformStiefelMeasure n r, Q.IsOrthonormalCols := by
  have hclosed : IsClosed {Q : Matrix (Fin n) (Fin r) ℝ | Q.IsOrthonormalCols} := by
    simp only [Matrix.isOrthonormalCols_iff]
    exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  rw [uniformStiefelMeasure_of_le h,
    ae_map_iff (measurable_stiefelProj h).aemeasurable hclosed.measurableSet]
  refine Filter.Eventually.of_forall fun H ↦ Matrix.isOrthonormalCols_iff.mpr ?_
  have hHH : H.1ᵀ * H.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using H.2.1
  ext j₁ j₂
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
    congr_fun (congr_fun hHH (Fin.castLE h j₁)) (Fin.castLE h j₂)
private theorem exists_orthogonalGroup_submatrix_eq {n r : ℕ} (h : r ≤ n)
    {Q₀ : Matrix (Fin n) (Fin r) ℝ} (hQ₀ : Q₀.IsOrthonormalCols) :
    ∃ H₀ : Matrix.orthogonalGroup (Fin n) ℝ, H₀.1.submatrix id (Fin.castLE h) = Q₀ := by
  obtain ⟨Q_perp, _, _, hsum⟩ := Matrix.exists_isOrthonormalCols_compl_of_fintype hQ₀
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦
    if hj : j.val < r then Q₀ i ⟨j.val, hj⟩
    else Q_perp i ⟨j.val - r, by simp [Fintype.card_fin]; omega⟩
  have hMMt : M * Mᵀ = 1 := by
    rw [← hsum]; ext i₁ i₂
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.add_apply]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n ↦ j.val < r)]
    congr 1
    · exact Finset.sum_bij (fun j hj ↦ ⟨j.val, (Finset.mem_filter.mp hj).2⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ heq ↦ by simpa [Fin.ext_iff] using heq)
        (fun l _ ↦ ⟨Fin.castLE h l, Finset.mem_filter.mpr ⟨Finset.mem_univ _, l.isLt⟩, rfl⟩)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
    · exact Finset.sum_bij
        (fun j hj ↦ ⟨j.val - r, by
          have := (Finset.mem_filter.mp hj).2; simp [Fintype.card_fin]; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ heq ↦ by
          have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
          have hv : j₁.val - r = j₂.val - r := by simpa [Fin.ext_iff] using heq
          ext; omega)
        (fun l _ ↦ ⟨⟨r + l.val, by have := l.isLt; simp [Fintype.card_fin] at this; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by ext; dsimp; omega⟩)
        fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2]
  exact ⟨⟨M, mem_orthogonalGroup_of_mul_transpose_self hMMt⟩, by ext i j; simp [M]⟩

theorem measurePreserving_mul_left_uniformStiefelMeasure {n r : ℕ}
    (U : Matrix.orthogonalGroup (Fin n) ℝ) :
    MeasurePreserving (fun Q : Matrix (Fin n) (Fin r) ℝ ↦ U.1 * Q)
      (uniformStiefelMeasure n r) (uniformStiefelMeasure n r) := by
  refine ⟨measurable_const_mul_matrix U.1, ?_⟩
  by_cases h : r ≤ n
  · rw [uniformStiefelMeasure_of_le h,
      Measure.map_map (measurable_const_mul_matrix U.1) (measurable_stiefelProj h)]
    have hcomp : (fun Q : Matrix (Fin n) (Fin r) ℝ ↦ U.1 * Q) ∘
        (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) =
        (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) ∘ (U * ·) := by
      funext H; ext i j; simp [Matrix.mul_apply]
    rw [hcomp, ← Measure.map_map (measurable_stiefelProj h) (measurable_const_mul U),
      (measurePreserving_mul_left (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) U).map_eq]
  · simp [uniformStiefelMeasure, h, Measure.map_dirac' (measurable_const_mul_matrix U.1)]

theorem measurePreserving_mul_right_uniformStiefelMeasure {n r : ℕ}
    (V : Matrix.orthogonalGroup (Fin r) ℝ) :
    MeasurePreserving (fun Q : Matrix (Fin n) (Fin r) ℝ ↦ Q * V.1)
      (uniformStiefelMeasure n r) (uniformStiefelMeasure n r) := by
  refine ⟨measurable_matrix_mul_const V.1, ?_⟩
  by_cases h : r ≤ n
  · rw [uniformStiefelMeasure_of_le h,
      Measure.map_map (measurable_matrix_mul_const V.1) (measurable_stiefelProj h)]
    let E : Matrix (Fin n) (Fin r) ℝ := (1 : Matrix (Fin n) (Fin n) ℝ).submatrix id (Fin.castLE h)
    have hEV_orth : (E * V.1).IsOrthonormalCols := by
      have hVV : V.1ᵀ * V.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using V.2.1
      rw [Matrix.isOrthonormalCols_iff,
        (submatrix_one_castLE_orthonormalCols h).transpose_mul_self_mul, hVV]
    obtain ⟨B, hB⟩ := exists_orthogonalGroup_submatrix_eq h hEV_orth
    have hcomp : (fun Q : Matrix (Fin n) (Fin r) ℝ ↦ Q * V.1) ∘
        (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) =
        (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) ∘ (· * B) := by
      funext H
      have hsub : (H * B).1.submatrix id (Fin.castLE h) = H.1 * B.1.submatrix id (Fin.castLE h) :=
        by ext i j; simp [Matrix.mul_apply]
      have hHE : H.1 * E = H.1.submatrix id (Fin.castLE h) := by
        ext i j; simp [E, Matrix.mul_apply, Matrix.one_apply]
      rw [Function.comp_apply, Function.comp_apply, hsub, hB, ← Matrix.mul_assoc, hHE]
    rw [hcomp, ← Measure.map_map (measurable_stiefelProj h) (measurable_mul_const B),
      (measurePreserving_mul_right (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) B).map_eq]
  · simp [uniformStiefelMeasure, h, Measure.map_dirac' (measurable_matrix_mul_const V.1)]
private theorem map_mul_stiefel_haarProb {n r : ℕ} (h : r ≤ n)
    {Q₀ : Matrix (Fin n) (Fin r) ℝ} (hQ₀ : Q₀.IsOrthonormalCols) :
    (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)).map (fun H ↦ H.1 * Q₀) =
      uniformStiefelMeasure n r := by
  obtain ⟨H₀, hH₀⟩ := exists_orthogonalGroup_submatrix_eq h hQ₀
  have hcomp : (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1 * Q₀) =
      (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1.submatrix id (Fin.castLE h)) ∘ (· * H₀) := by
    funext H; rw [← hH₀]; ext i j; simp [Matrix.mul_apply]
  rw [uniformStiefelMeasure_of_le h, hcomp,
    ← Measure.map_map (measurable_stiefelProj h) (measurable_mul_const H₀),
    (measurePreserving_mul_right (haarProb (Matrix.orthogonalGroup (Fin n) ℝ)) H₀).map_eq]
private def sliceRows {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) :
    Matrix (Fin n) (Fin p) ℝ := Matrix.of fun i j ↦ if a ≤ i.val ∧ i.val < b then X i j else 0
private theorem transpose_sliceRows_mul_self {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (a b : ℕ) :
    (sliceRows X a b)ᵀ * sliceRows X a b = partialGram X a b := by
  ext j₁ j₂; rw [partialGram_def]
  simp only [sliceRows, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
    Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases h : a ≤ i.val ∧ i.val < b <;> simp [h]
private theorem sliceRows_mul_right {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (a b : ℕ) :
    sliceRows (X * M) a b = sliceRows X a b * M := by
  ext i k; simp only [sliceRows, Matrix.of_apply, Matrix.mul_apply]
  by_cases hi : a ≤ i.val ∧ i.val < b <;> simp [hi]

/-- Top-`t` row-slice Gram matrix `Q_{(0,t]}^\top Q_{(0,t]} = ∑_{i < t} q_i q_i^\top`. -/
def rowSliceTop {n r : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), Matrix.vecMulVec (Q i) (Q i)
theorem rowSliceTop_def {n r : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ) : rowSliceTop t Q =
      ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), Matrix.vecMulVec (Q i) (Q i) := by rfl

@[simp]
theorem rowSliceTop_eq_partialGram {n r : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    rowSliceTop t Q = partialGram Q 0 t := by rw [rowSliceTop_def, partialGram_def]; simp

theorem rowSliceTop_zero {n r : ℕ} (t : ℕ) :
    rowSliceTop t (0 : Matrix (Fin n) (Fin r) ℝ) = 0 := by
  ext j₁ j₂; simp [rowSliceTop, Matrix.sum_apply, Matrix.vecMulVec_apply]

theorem rowSliceTop_transpose {n r : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ) :
    (rowSliceTop t Q)ᵀ = rowSliceTop t Q := by
  rw [rowSliceTop_eq_partialGram, partialGram_transpose]
theorem continuous_rowSliceTop (n r t : ℕ) :
    Continuous (rowSliceTop (n := n) (r := r) t) := by
  refine continuous_matrix fun j₁ j₂ ↦ ?_
  simp only [rowSliceTop, Matrix.sum_apply, Matrix.vecMulVec_apply]; fun_prop

@[fun_prop]
theorem measurable_rowSliceTop (n r t : ℕ) : Measurable (rowSliceTop (n := n) (r := r) t) :=
  (continuous_rowSliceTop n r t).measurable
theorem partialGram_mul_right {n p q : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (M : Matrix (Fin p) (Fin q) ℝ) (a b : ℕ) :
    partialGram (X * M) a b = Mᵀ * partialGram X a b * M := by
  rw [← transpose_sliceRows_mul_self, ← transpose_sliceRows_mul_self, sliceRows_mul_right,
    Matrix.transpose_mul]
  simp [Matrix.mul_assoc]
theorem rowSliceTop_mul_right {n r s : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (M : Matrix (Fin r) (Fin s) ℝ) :
    rowSliceTop t (Q * M) = Mᵀ * rowSliceTop t Q * M := by
  simp only [rowSliceTop_eq_partialGram, partialGram_mul_right]
private theorem inner_rowSliceTop_self {n r : ℕ} (t : ℕ) (Q : Matrix (Fin n) (Fin r) ℝ)
    (v : EuclideanSpace ℝ (Fin r)) :
    ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ = ‖(sliceRows Q 0 t).toEuclideanLin v‖ ^ 2 ∧
      ‖(sliceRows Q 0 t).toEuclideanLin v‖ ^ 2 =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), ((Q *ᵥ v.ofLp) i) ^ 2 := by
  let S := sliceRows Q 0 t
  have hSS : Sᵀ * S = rowSliceTop t Q := by
    rw [rowSliceTop_eq_partialGram]; exact transpose_sliceRows_mul_self Q 0 t
  have h1 : ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ = ‖S.toEuclideanLin v‖ ^ 2 := by
    rw [← hSS]
    have hmul : (Sᵀ * S).toEuclideanLin v = Sᵀ.toEuclideanLin (S.toEuclideanLin v) := by
      ext j; exact (congrFun (Matrix.mulVec_mulVec v.ofLp Sᵀ S) j).symm
    have hadj : Sᵀ = Sᴴ := by rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    rw [hmul, hadj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  refine ⟨h1, ?_⟩
  rw [EuclideanSpace.norm_sq_eq]; simp only [Real.norm_eq_abs, sq_abs, Finset.sum_filter]
  exact Finset.sum_congr rfl fun i _ ↦ by
    change ((S *ᵥ v.ofLp) i) ^ 2 = if i.val < t then ((Q *ᵥ v.ofLp) i) ^ 2 else 0
    by_cases hi : i.val < t <;> simp [S, sliceRows, Matrix.mulVec, dotProduct, hi]

theorem quadForm_and_spectralNorm_rowSliceTop {n r : ℕ} (t : ℕ) {Q : Matrix (Fin n) (Fin r) ℝ}
    (hQ : Q.IsOrthonormalCols) : (∀ v : EuclideanSpace ℝ (Fin r),
      0 ≤ ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ ∧
        ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2) ∧
      Matrix.spectralNorm (rowSliceTop t Q) ≤ 1 := by
  have hquad : ∀ v : EuclideanSpace ℝ (Fin r), 0 ≤ ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ ∧
        ⟪v, (rowSliceTop t Q).toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2 := fun v ↦ by
    obtain ⟨h1, h2⟩ := inner_rowSliceTop_self t Q v; rw [h1, h2]
    refine ⟨Finset.sum_nonneg fun _ _ ↦ sq_nonneg _, ?_⟩
    calc ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < t), ((Q *ᵥ v.ofLp) i) ^ 2
        ≤ ∑ i : Fin n, ((Q *ᵥ v.ofLp) i) ^ 2 := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      _ = ‖Q.toEuclideanLin v‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun i _ ↦ by
            change ((Q *ᵥ v.ofLp) i) ^ 2 = ‖(Q *ᵥ v.ofLp) i‖ ^ 2; simp [Real.norm_eq_abs]
      _ = ‖v‖ ^ 2 := by rw [hQ.norm_toEuclideanLin]
  refine ⟨hquad, ?_⟩
  let S := sliceRows Q 0 t
  have hSS : Sᵀ * S = rowSliceTop t Q := by
    rw [rowSliceTop_eq_partialGram]; exact transpose_sliceRows_mul_self Q 0 t
  have hspec_S : Matrix.spectralNorm S ≤ 1 := by
    rw [Matrix.spectralNorm_le_iff zero_le_one]; intro v; rw [one_mul]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _)
      (by simpa [sq] using (inner_rowSliceTop_self t Q v).1.symm.trans_le (hquad v).2)
  rw [← hSS, Matrix.spectralNorm_transpose_mul_self]; nlinarith [Matrix.spectralNorm_nonneg S]

/-- Mitra's density-free matrix-variate Beta distribution `Beta_r(t / 2, m / 2)` on
`Matrix (Fin r) (Fin r) ℝ` (`cpreg.tex:1214-1223`). -/
def matrixBetaMeasure (r t m : ℕ) : Measure (Matrix (Fin r) (Fin r) ℝ) :=
  (uniformStiefelMeasure (t + m) r).map (rowSliceTop t)
theorem matrixBetaMeasure_def (r t m : ℕ) :
    matrixBetaMeasure r t m = (uniformStiefelMeasure (t + m) r).map (rowSliceTop t) := by rfl
theorem map_rowSliceTop_uniformStiefelMeasure {n r t : ℕ} (htn : t ≤ n) :
    (uniformStiefelMeasure n r).map (rowSliceTop t) = matrixBetaMeasure r t (n - t) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le htn; rw [Nat.add_sub_cancel_left]; rfl
instance isProbabilityMeasure_matrixBetaMeasure (r t m : ℕ) :
    IsProbabilityMeasure (matrixBetaMeasure r t m) := by
  rw [matrixBetaMeasure_def]; exact isProb_map (measurable_rowSliceTop (t + m) r t).aemeasurable

theorem measurePreserving_conj_matrixBetaMeasure (r t m : ℕ)
    (V : Matrix.orthogonalGroup (Fin r) ℝ) :
    MeasurePreserving (fun B : Matrix (Fin r) (Fin r) ℝ ↦ V.1ᵀ * B * V.1)
      (matrixBetaMeasure r t m) (matrixBetaMeasure r t m) := by
  have hmeas : Measurable (fun B : Matrix (Fin r) (Fin r) ℝ ↦ V.1ᵀ * B * V.1) :=
    ((continuous_const.matrix_mul continuous_id).matrix_mul continuous_const).measurable
  refine ⟨hmeas, ?_⟩
  rw [matrixBetaMeasure_def, Measure.map_map hmeas (measurable_rowSliceTop (t + m) r t)]
  have hcomp : (fun B : Matrix (Fin r) (Fin r) ℝ ↦ V.1ᵀ * B * V.1) ∘
      rowSliceTop (n := t + m) (r := r) t =
      rowSliceTop t ∘ (fun Q : Matrix (Fin (t + m)) (Fin r) ℝ ↦ Q * V.1) :=
    funext fun Q ↦ (rowSliceTop_mul_right t Q V.1).symm
  rw [hcomp, ← Measure.map_map (measurable_rowSliceTop (t + m) r t)
    (measurable_matrix_mul_const V.1), (measurePreserving_mul_right_uniformStiefelMeasure V).map_eq]
theorem hasLaw_conj_matrixBetaMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r t m : ℕ} {B : Ω → Matrix (Fin r) (Fin r) ℝ} (hB : HasLaw B (matrixBetaMeasure r t m) μ)
    (V : Matrix.orthogonalGroup (Fin r) ℝ) :
    HasLaw (fun ω ↦ V.1ᵀ * B ω * V.1) (matrixBetaMeasure r t m) μ :=
  (measurePreserving_conj_matrixBetaMeasure r t m V).hasLaw.comp hB

theorem ae_quadForm_and_spectralNorm_matrixBetaMeasure (r t m : ℕ) : ∀ᵐ B ∂matrixBetaMeasure r t m,
      Bᵀ = B ∧ (∀ v : EuclideanSpace ℝ (Fin r),
          0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ ∧ ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2) ∧
        Matrix.spectralNorm B ≤ 1 := by
  have hclosed_sym : IsClosed {B : Matrix (Fin r) (Fin r) ℝ | Bᵀ = B} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  have hclosed_quad : IsClosed {B : Matrix (Fin r) (Fin r) ℝ | ∀ v : EuclideanSpace ℝ (Fin r),
        0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ ∧ ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2} := by
    have heq : {B : Matrix (Fin r) (Fin r) ℝ | ∀ v : EuclideanSpace ℝ (Fin r),
          0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ ∧ ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2} =
        ⋂ v : EuclideanSpace ℝ (Fin r),
          ({B | 0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ} ∩ {B | ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2}) := by
      ext B; simp
    rw [heq]; exact isClosed_iInter fun v ↦
      (isClosed_le continuous_const (continuous_quadForm v)).inter
        (isClosed_le (continuous_quadForm v) continuous_const)
  have hclosed_spec : IsClosed {B : Matrix (Fin r) (Fin r) ℝ | Matrix.spectralNorm B ≤ 1} := by
    let clmMap : Matrix (Fin r) (Fin r) ℝ →ₗ[ℝ]
        (EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
      LinearMap.toContinuousLinearMap.comp Matrix.toEuclideanLin.toLinearMap
    exact isClosed_le (continuous_norm.comp clmMap.continuous_of_finiteDimensional) continuous_const
  have hms := (hclosed_sym.inter (hclosed_quad.inter hclosed_spec)).measurableSet
  by_cases h : r ≤ t + m
  · rw [matrixBetaMeasure_def, ae_map_iff (p := fun B : Matrix (Fin r) (Fin r) ℝ ↦ Bᵀ = B ∧
        (∀ v : EuclideanSpace ℝ (Fin r),
          0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ ∧ ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2) ∧
        Matrix.spectralNorm B ≤ 1) (measurable_rowSliceTop (t + m) r t).aemeasurable hms]
    exact (ae_isOrthonormalCols_uniformStiefelMeasure h).mono fun Q hQ ↦
      ⟨rowSliceTop_transpose t Q, quadForm_and_spectralNorm_rowSliceTop t hQ⟩
  · rw [matrixBetaMeasure_def]; simp only [uniformStiefelMeasure, h, ↓reduceDIte,
      Measure.map_dirac' (measurable_rowSliceTop (t + m) r t), rowSliceTop_zero]
    change ∀ᵐ B ∂Measure.dirac 0, B ∈ {B : Matrix (Fin r) (Fin r) ℝ | Bᵀ = B ∧
      (∀ v : EuclideanSpace ℝ (Fin r),
        0 ≤ ⟪v, B.toEuclideanLin v⟫_ℝ ∧ ⟪v, B.toEuclideanLin v⟫_ℝ ≤ ‖v‖ ^ 2) ∧
      Matrix.spectralNorm B ≤ 1}
    exact ae_iff.mpr ((Measure.dirac_apply' 0 hms.compl).trans (by simp))
theorem ae_transpose_eq_matrixBetaMeasure (r t m : ℕ) : ∀ᵐ B ∂matrixBetaMeasure r t m, Bᵀ = B :=
  (ae_quadForm_and_spectralNorm_matrixBetaMeasure r t m).mono fun _ hB ↦ hB.1
theorem ae_spectralNorm_le_one_matrixBetaMeasure (r t m : ℕ) :
    ∀ᵐ B ∂matrixBetaMeasure r t m, Matrix.spectralNorm B ≤ 1 :=
  (ae_quadForm_and_spectralNorm_matrixBetaMeasure r t m).mono fun _ hB ↦ hB.2.2

/-! ### 2. Borel-Measurable Thin QR and Generalized Matrix-Variate Beta Law (Lemma 7) -/
/-- Orthogonal factor `Q ∈ ℝ^{n × min n p}` of the Borel-measurable thin QR decomposition of
`X ∈ ℝ^{n × p}` (`0` off the full-rank locus `(X_L^\top X_L).PosDef`). -/
def qrQ {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin n) (Fin (min n p)) ℝ := by
  classical
  let X_L := X.submatrix id (Fin.castLE (Nat.min_le_right n p))
  exact if h : (X_Lᵀ * X_L).PosDef then
    X_L * (((cholesky
      ⟨⟨X_Lᵀ * X_L, Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩).1)ᵀ)⁻¹
  else 0

theorem qrQ_of_posDef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (h : (((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      X.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef) :
    qrQ X = X.submatrix id (Fin.castLE (Nat.min_le_right n p)) *
      (((cholesky ⟨⟨(X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
        X.submatrix id (Fin.castLE (Nat.min_le_right n p)),
        Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩).1)ᵀ)⁻¹ := by
  classical simp only [qrQ, h, ↓reduceDIte]

theorem qrQ_of_not_posDef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (h : ¬ (((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      X.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef) :
    qrQ X = 0 := by
  classical simp only [qrQ, h, ↓reduceDIte]

/-- Upper-triangular factor `R = (qrQ X)^\top X ∈ ℝ^{min n p × p}` of the thin QR decomposition. -/
def qrR {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin (min n p)) (Fin p) ℝ := (qrQ X)ᵀ * X
theorem qrR_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    qrR X = (qrQ X)ᵀ * X := by rfl

private def qrQLeft {n r : ℕ} (M_L : Matrix (Fin n) (Fin r) ℝ) : Matrix (Fin n) (Fin r) ℝ := by
  classical
  exact if h : (M_Lᵀ * M_L).PosDef then
    M_L * (((cholesky
      ⟨⟨M_Lᵀ * M_L, Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩).1)ᵀ)⁻¹
  else 0

private def toPosDefOrOne (r : ℕ) :
    selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) → PosDefMatrix r := fun W ↦ by
  classical
  exact if h : W ∈ {A : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
      (A : Matrix (Fin r) (Fin r) ℝ).PosDef} then ⟨W, h⟩
    else ⟨⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩

private theorem measurable_toPosDefOrOne (r : ℕ) : Measurable (toPosDefOrOne r) := by
  classical
  exact measurable_dite_subtype (measurableSet_posDefMatrix r)
    ⟨⟨1, Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩, Matrix.PosDef.one⟩

private theorem toPosDefOrOne_gramSym_eq {n r : ℕ} {M_L : Matrix (Fin n) (Fin r) ℝ}
    (h : (M_Lᵀ * M_L).PosDef) :
    toPosDefOrOne r (gramSym M_Lᵀ) =
      ⟨⟨M_Lᵀ * M_L, Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩ := by
  classical
  have hm : gramSym M_Lᵀ ∈ {A : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
        (A : Matrix (Fin r) (Fin r) ℝ).PosDef} := by
    change (gramSym M_Lᵀ : Matrix (Fin r) (Fin r) ℝ).PosDef
    simpa [coe_gramSym] using h
  simp only [toPosDefOrOne, hm, ↓reduceDIte]
  exact Subtype.ext (Subtype.ext (by simp [coe_gramSym]))

private theorem measurable_qrQLeft (n r : ℕ) : Measurable (qrQLeft (n := n) (r := r)) := by
  classical
  have hW : Measurable (fun M_L : Matrix (Fin n) (Fin r) ℝ ↦ gramSym M_Lᵀ) :=
    (measurable_gramSym r n).comp (measurable_matrix_transpose n r)
  have hset : MeasurableSet {M_L : Matrix (Fin n) (Fin r) ℝ | (M_Lᵀ * M_L).PosDef} := by
    convert hW (measurableSet_posDefMatrix r) using 1
    ext M_L; simp [coe_gramSym]
  have hchol : Measurable (fun M_L : Matrix (Fin n) (Fin r) ℝ ↦
      (cholesky (toPosDefOrOne r (gramSym M_Lᵀ))).1) :=
    measurable_subtype_coe.comp (measurable_cholesky.comp ((measurable_toPosDefOrOne r).comp hW))
  have hbr : Measurable (fun M_L : Matrix (Fin n) (Fin r) ℝ ↦
      M_L * (((cholesky (toPosDefOrOne r (gramSym M_Lᵀ))).1)ᵀ)⁻¹) := measurable_matrix_mul.comp
      (measurable_id.prodMk (measurable_matrix_inv.comp
        ((measurable_matrix_transpose r r).comp hchol)))
  have heq : qrQLeft (n := n) (r := r) =
      fun M_L ↦ if M_L ∈ {M_L : Matrix (Fin n) (Fin r) ℝ | (M_Lᵀ * M_L).PosDef} then
        M_L * (((cholesky (toPosDefOrOne r (gramSym M_Lᵀ))).1)ᵀ)⁻¹
      else 0 := by
    funext M_L; unfold qrQLeft
    by_cases h : (M_Lᵀ * M_L).PosDef
    · have hm : M_L ∈ {M_L : Matrix (Fin n) (Fin r) ℝ | (M_Lᵀ * M_L).PosDef} := h
      simp only [h, hm, ↓reduceDIte, ↓reduceIte, toPosDefOrOne_gramSym_eq h]
    · have hm : M_L ∉ {M_L : Matrix (Fin n) (Fin r) ℝ | (M_Lᵀ * M_L).PosDef} := h
      simp only [h, hm, ↓reduceDIte, ↓reduceIte]
  rw [heq]; exact Measurable.ite hset hbr measurable_const

@[fun_prop]
theorem measurable_qrQ (n p : ℕ) : Measurable (qrQ (n := n) (p := p)) :=
  (measurable_qrQLeft n (min n p)).comp
    (measurable_submatrix id (Fin.castLE (Nat.min_le_right n p)))

@[fun_prop]
theorem measurable_qrR (n p : ℕ) : Measurable (qrR (n := n) (p := p)) := measurable_matrix_mul.comp
    (((measurable_matrix_transpose n (min n p)).comp (measurable_qrQ n p)).prodMk measurable_id)

theorem qrQ_mul_orthogonal_left {n p : ℕ} (H : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    qrQ (H.1 * X) = H.1 * qrQ X := by
  have hHH : H.1ᵀ * H.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using H.2.1
  let f := Fin.castLE (Nat.min_le_right n p)
  have hsub : (H.1 * X).submatrix id f = H.1 * X.submatrix id f := by
    ext i j; simp [Matrix.mul_apply]
  have hgram : ((H.1 * X).submatrix id f)ᵀ * (H.1 * X).submatrix id f =
      (X.submatrix id f)ᵀ * X.submatrix id f := by
    rw [hsub, Matrix.transpose_mul]
    calc (X.submatrix id f)ᵀ * H.1ᵀ * (H.1 * X.submatrix id f)
        = (X.submatrix id f)ᵀ * (H.1ᵀ * H.1) * X.submatrix id f := by simp [Matrix.mul_assoc]
      _ = (X.submatrix id f)ᵀ * X.submatrix id f := by rw [hHH, Matrix.mul_one]
  by_cases h2 : ((X.submatrix id f)ᵀ * X.submatrix id f).PosDef
  · have h1 : (((H.1 * X).submatrix id f)ᵀ * (H.1 * X).submatrix id f).PosDef := hgram.symm ▸ h2
    rw [qrQ_of_posDef h1, qrQ_of_posDef h2]
    have hchol : (⟨⟨((H.1 * X).submatrix id f)ᵀ * (H.1 * X).submatrix id f,
        Matrix.isHermitian_iff_isSelfAdjoint.mp h1.isHermitian⟩, h1⟩ :
        PosDefMatrix (min n p)) = ⟨⟨(X.submatrix id f)ᵀ * X.submatrix id f,
          Matrix.isHermitian_iff_isSelfAdjoint.mp h2.isHermitian⟩, h2⟩ :=
      Subtype.ext (Subtype.ext hgram)
    dsimp only [f] at hsub hchol
    rw [hchol, hsub, Matrix.mul_assoc]
  · have h1 : ¬ (((H.1 * X).submatrix id f)ᵀ * (H.1 * X).submatrix id f).PosDef :=
      fun hc ↦ h2 (hgram ▸ hc)
    rw [qrQ_of_not_posDef h1, qrQ_of_not_posDef h2, Matrix.mul_zero]

theorem qrR_mul_orthogonal_left {n p : ℕ} (H : Matrix.orthogonalGroup (Fin n) ℝ)
    (X : Matrix (Fin n) (Fin p) ℝ) :
    qrR (H.1 * X) = qrR X := by
  have hHH : H.1ᵀ * H.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using H.2.1
  rw [qrR, qrQ_mul_orthogonal_left, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc H.1ᵀ, hHH, Matrix.one_mul, ← qrR]

private theorem qr_spec_of_posDef {n p : ℕ} {X : Matrix (Fin n) (Fin p) ℝ}
    (hpos : (((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      X.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef) :
    (qrQ X).IsOrthonormalCols ∧ (∀ i : Fin (min n p), ∀ j : Fin p, j.val < i.val → qrR X i j = 0) ∧
      (∀ i : Fin (min n p), 0 < qrR X i (Fin.castLE (Nat.min_le_right n p) i)) ∧ X = qrQ X * qrR X ∧
      (∀ a b : Fin (min n p), qrR X a (Fin.castLE (Nat.min_le_right n p) b) =
          (cholesky ⟨⟨((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
            X.submatrix id (Fin.castLE (Nat.min_le_right n p))),
            Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.isHermitian⟩, hpos⟩).1 b a) ∧
      (∀ Q' : Matrix (Fin n) (Fin (min n p)) ℝ, ∀ R' : Matrix (Fin (min n p)) (Fin p) ℝ,
        Q'.IsOrthonormalCols → (∀ i : Fin (min n p), ∀ j : Fin p, j.val < i.val → R' i j = 0) →
        (∀ i : Fin (min n p), 0 ≤ R' i (Fin.castLE (Nat.min_le_right n p) i)) → X = Q' * R' →
        Q' = qrQ X ∧ R' = qrR X) := by
  let f := Fin.castLE (Nat.min_le_right n p)
  let X_L := X.submatrix id f
  let W : PosDefMatrix (min n p) :=
    ⟨⟨X_Lᵀ * X_L, Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.isHermitian⟩, hpos⟩
  let L := cholesky W
  let R_L : Matrix (Fin (min n p)) (Fin (min n p)) ℝ := L.1ᵀ
  have hRL_gram : R_Lᵀ * R_L = X_Lᵀ * X_L := by simp [R_L, L, W]
  have hL_det : L.1.det ≠ 0 := by
    rw [Matrix.det_of_isLowerTriangular L.1 L.2.1]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (L.2.2 i).ne'
  have hRL_unit : IsUnit R_L.det := by rw [isUnit_iff_ne_zero, Matrix.det_transpose]; exact hL_det
  have hRL_inv_r : R_L * R_L⁻¹ = 1 := Matrix.mul_nonsing_inv R_L hRL_unit
  have hRL_inv_l : R_L⁻¹ * R_L = 1 := Matrix.nonsing_inv_mul R_L hRL_unit
  have hQ_eq : qrQ X = X_L * R_L⁻¹ := qrQ_of_posDef hpos
  have hQ_orth : (qrQ X).IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff, hQ_eq, Matrix.transpose_mul]
    calc (R_L⁻¹)ᵀ * X_Lᵀ * (X_L * R_L⁻¹)
        = (R_L⁻¹)ᵀ * (X_Lᵀ * X_L) * R_L⁻¹ := by simp [Matrix.mul_assoc]
      _ = (R_L * R_L⁻¹)ᵀ * (R_L * R_L⁻¹) := by rw [← hRL_gram]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hRL_inv_r, Matrix.transpose_one, Matrix.mul_one]
  have hQXL : qrQ X * R_L = X_L := by rw [hQ_eq, Matrix.mul_assoc, hRL_inv_l, Matrix.mul_one]
  have hRL_sub : (qrR X).submatrix id f = R_L := by
    have hsub : ((qrQ X)ᵀ * X).submatrix id f = (qrQ X)ᵀ * X_L := by
      ext i j; simp [X_L, Matrix.mul_apply]
    rw [qrR, hsub, ← hQXL, ← Matrix.mul_assoc, Matrix.isOrthonormalCols_iff.mp hQ_orth,
      Matrix.one_mul]
  have htri : ∀ i : Fin (min n p), ∀ j : Fin p, j.val < i.val → qrR X i j = 0 := fun i j hji ↦ by
    let j' : Fin (min n p) := ⟨j.val, lt_trans hji i.isLt⟩
    have hj_eq : f j' = j := by ext; rfl
    rw [← hj_eq, show qrR X i (f j') = R_L i j' from congr_fun (congr_fun hRL_sub i) j']
    exact L.2.1 (Fin.lt_def.mpr hji)
  have hdiag : ∀ i : Fin (min n p), 0 < qrR X i (f i) := fun i ↦ by
    rw [show qrR X i (f i) = R_L i i from congr_fun (congr_fun hRL_sub i) i]; exact L.2.2 i
  have hrec : X = qrQ X * qrR X := by
    by_cases hnp : p ≤ n
    · ext k j
      let j' : Fin (min n p) := ⟨j.val, by omega⟩
      have hj_eq : f j' = j := by ext; rfl
      have hcolR : ∀ l : Fin (min n p), qrR X l (f j') = R_L l j' :=
        fun l ↦ congr_fun (congr_fun hRL_sub l) j'
      rw [← hj_eq, show (qrQ X * qrR X) k (f j') = (qrQ X * R_L) k j' by
        simp [Matrix.mul_apply, hcolR], hQXL]; rfl
    · have hrn : min n p = n := Nat.min_eq_left (le_of_not_ge hnp)
      let Q_sq : Matrix (Fin n) (Fin n) ℝ := (qrQ X).submatrix id (Fin.cast hrn.symm)
      have hQsq_orth : Q_sqᵀ * Q_sq = 1 := by
        ext a b
        simpa [Q_sq, Matrix.mul_apply, Matrix.one_apply, Fin.ext_iff] using
          congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ_orth)
            (Fin.cast hrn.symm a)) (Fin.cast hrn.symm b)
      have hQQT : qrQ X * (qrQ X)ᵀ = 1 := by
        rw [← mul_eq_one_comm.mp hQsq_orth]; ext a b
        simp only [Q_sq, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
        exact (Equiv.sum_comp (finCongr hrn.symm) fun l ↦ qrQ X a l * qrQ X b l).symm
      rw [qrR, ← Matrix.mul_assoc, hQQT, Matrix.one_mul]
  refine ⟨hQ_orth, htri, hdiag, hrec, fun a b ↦ congr_fun (congr_fun hRL_sub a) b,
    fun Q' R' hQ' htri' hdiag' hX' ↦ ?_⟩
  let R'_L : Matrix (Fin (min n p)) (Fin (min n p)) ℝ := R'.submatrix id f
  have hXL' : X_L = Q' * R'_L := by
    ext k j; simpa [X_L, R'_L, Matrix.mul_apply] using congr_fun (congr_fun hX' k) (f j)
  have hgram' : R'_Lᵀ * R'_L = X_Lᵀ * X_L := by rw [hXL', hQ'.transpose_mul_self_mul]
  have htri'_L : R'_Lᵀ.IsLowerTriangular := fun i j hij ↦ htri' j (f i) (Fin.lt_def.mp hij)
  have hdet'_ne : R'_Lᵀ.det ≠ 0 := fun h0 ↦ by
    have hdetW := hpos.det_pos
    rw [← hgram', Matrix.det_mul, h0, zero_mul] at hdetW; exact lt_irrefl 0 hdetW
  have hpos'_diag : ∀ i : Fin (min n p), 0 < R'_Lᵀ i i := fun i ↦ by
    rw [Matrix.det_of_isLowerTriangular R'_Lᵀ htri'_L, Finset.prod_ne_zero_iff] at hdet'_ne
    exact lt_of_le_of_ne (hdiag' i) (hdet'_ne i (Finset.mem_univ i)).symm
  let L' : PosDiagLowerTriangular (min n p) := ⟨R'_Lᵀ, htri'_L, hpos'_diag⟩
  have hrec_eq : choleskyReconstruction L' = W :=
    Subtype.ext (Subtype.ext (by simpa [L', W] using hgram'))
  have hL'_eq : L' = L := by
    change L' = cholesky W; rw [← hrec_eq, cholesky_choleskyReconstruction]
  have hRL_eq : R'_L = R_L := by
    simpa [L', R_L] using congrArg Matrix.transpose (congrArg Subtype.val hL'_eq)
  have hQ'_eq : Q' = qrQ X := by
    calc Q' = (Q' * R'_L) * R'_L⁻¹ := by rw [Matrix.mul_assoc, hRL_eq, hRL_inv_r, Matrix.mul_one]
      _ = qrQ X := by rw [← hXL', hRL_eq, hQ_eq]
  exact ⟨hQ'_eq, by rw [qrR, ← hQ'_eq, hQ'.transpose_mul_of_eq_mul hX']⟩
private theorem map_leftCols_stdGaussianMatrix (n p : ℕ) : (stdGaussianMatrix n p).map
      (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.submatrix id (Fin.castLE (Nat.min_le_right n p))) =
      stdGaussianMatrix n (min n p) := by
  let f := Fin.castLE (Nat.min_le_right n p)
  let E : Matrix (Fin p) (Fin (min n p)) ℝ := (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id f
  have hEE : Eᵀ * E = 1 :=
    Matrix.isOrthonormalCols_iff.mp (submatrix_one_castLE_orthonormalCols (Nat.min_le_right n p))
  have heq : (fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.submatrix id f) = fun X ↦ X * E := by
    funext X; ext i j; simp [E, Matrix.mul_apply, Matrix.one_apply]
  rw [heq]; exact (measurePreserving_mul_right_stdGaussianMatrix hEE).map_eq
private theorem measurableSet_posDef_leftCols (n p : ℕ) :
    MeasurableSet {M : Matrix (Fin n) (Fin p) ℝ |
      (((M.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
        M.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef} := by
  convert ((measurable_gramSym (min n p) n).comp ((measurable_matrix_transpose n (min n p)).comp
      (measurable_submatrix id (Fin.castLE (Nat.min_le_right n p)))))
    (measurableSet_posDefMatrix (min n p)) using 1
  ext M; simp [coe_gramSym]
private theorem ae_posDef_leftCols_stdGaussianMatrix (n p : ℕ) : ∀ᵐ X ∂stdGaussianMatrix n p,
      (((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
        X.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef := by
  let subL := fun X : Matrix (Fin n) (Fin p) ℝ ↦ X.submatrix id (Fin.castLE (Nat.min_le_right n p))
  have hsub_meas : Measurable subL := measurable_submatrix id (Fin.castLE (Nat.min_le_right n p))
  let g := Matrix.transpose ∘ subL
  have hg_meas : Measurable g := (measurable_matrix_transpose n (min n p)).comp hsub_meas
  have hg_map : (stdGaussianMatrix n p).map g = stdGaussianMatrix (min n p) n := by
    rw [← Measure.map_map (measurable_matrix_transpose n (min n p)) hsub_meas,
      map_leftCols_stdGaussianMatrix, map_transpose_stdGaussianMatrix]
  have hms : MeasurableSet {A : Matrix (Fin (min n p)) (Fin n) ℝ | (A * Aᵀ).PosDef} := by
    convert (measurable_gramSym (min n p) n) (measurableSet_posDefMatrix (min n p)) using 1
    ext A; simp [coe_gramSym]
  have hae : ∀ᵐ A ∂(stdGaussianMatrix n p).map g, (A * Aᵀ).PosDef := by
    rw [hg_map]
    exact ae_posDef_mul_transpose_stdGaussianMatrix (Nat.min_le_left n p)
  exact (ae_map_iff (p := fun A : Matrix (Fin (min n p)) (Fin n) ℝ ↦ (A * Aᵀ).PosDef)
    hg_meas.aemeasurable hms).mp hae
private theorem ae_leftCols_posDef_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    ∀ᵐ ω ∂μ, (((X ω).submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      (X ω).submatrix id (Fin.castLE (Nat.min_le_right n p))).PosDef := by
  have hae_map : ∀ᵐ M ∂μ.map X, (((M.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
        M.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef := by
    rw [hX.map_eq]; exact ae_posDef_leftCols_stdGaussianMatrix n p
  exact (ae_map_iff (p := fun M : Matrix (Fin n) (Fin p) ℝ ↦
    (((M.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      M.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef)
    hX.aemeasurable (measurableSet_posDef_leftCols n p)).mp hae_map

/-- **Lemma 7(1) (`\label{lemma:generalised-beta}`, `cpreg.tex:1220-1221`)**: almost-sure existence
and uniqueness of the thin QR decomposition `X = Q R` under `stdGaussianMatrix n p`. -/
theorem ae_qr_exists_unique {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    ∀ᵐ ω ∂μ, (qrQ (X ω)).IsOrthonormalCols ∧
        (∀ i : Fin (min n p), ∀ j : Fin p, j.val < i.val → qrR (X ω) i j = 0) ∧
        (∀ i : Fin (min n p), 0 < qrR (X ω) i (Fin.castLE (Nat.min_le_right n p) i)) ∧
        (∀ i : Fin (min n p), 0 ≤ qrR (X ω) i (Fin.castLE (Nat.min_le_right n p) i)) ∧
        X ω = qrQ (X ω) * qrR (X ω) ∧
        (∀ Q' : Matrix (Fin n) (Fin (min n p)) ℝ, ∀ R' : Matrix (Fin (min n p)) (Fin p) ℝ,
          Q'.IsOrthonormalCols → (∀ i : Fin (min n p), ∀ j : Fin p, j.val < i.val → R' i j = 0) →
          (∀ i : Fin (min n p), 0 ≤ R' i (Fin.castLE (Nat.min_le_right n p) i)) → X ω = Q' * R' →
          Q' = qrQ (X ω) ∧ R' = qrR (X ω)) :=
  (ae_leftCols_posDef_of_hasLaw hX).mono fun _ hpos ↦ by
    obtain ⟨h1, h2, h3, h4, _, h6⟩ := qr_spec_of_posDef hpos
    exact ⟨h1, h2, h3, fun i ↦ (h3 i).le, h4, h6⟩
private theorem map_qrQ_qrR_stdGaussianMatrix (n p : ℕ) :
    (stdGaussianMatrix n p).map (fun X ↦ (qrQ X, qrR X)) =
      (uniformStiefelMeasure n (min n p)).prod ((stdGaussianMatrix n p).map qrR) := by
  let ν := stdGaussianMatrix n p
  let η := haarProb (Matrix.orthogonalGroup (Fin n) ℝ)
  let oneFn : Matrix (Fin n) (Fin (min n p)) ℝ × Matrix (Fin (min n p)) (Fin p) ℝ → ℝ≥0∞ := 1
  have hmeas_pair : Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (qrQ X, qrR X)) :=
    (measurable_qrQ n p).prodMk (measurable_qrR n p)
  ext S hS; rw [Measure.map_apply hmeas_pair hS]
  have hinv : ∀ H : Matrix.orthogonalGroup (Fin n) ℝ, ν ((fun X ↦ (qrQ X, qrR X)) ⁻¹' S) =
        ∫⁻ X, S.indicator oneFn (H.1 * qrQ X, qrR X) ∂ν := fun H ↦ by
    have hHH : H.1ᵀ * H.1 = 1 := by simpa [Matrix.star_eq_conjTranspose] using H.2.1
    have hmp := measurePreserving_mul_left_stdGaussianMatrix (n := p) hHH
    calc ν ((fun X ↦ (qrQ X, qrR X)) ⁻¹' S)
        = (ν.map (fun X ↦ H.1 * X)) ((fun X ↦ (qrQ X, qrR X)) ⁻¹' S) := by
          dsimp [ν]; rw [hmp.map_eq]
      _ = ∫⁻ X, (((fun X ↦ (qrQ X, qrR X)) ∘ fun X ↦ H.1 * X) ⁻¹' S).indicator 1 X ∂ν :=
          (Measure.map_apply hmp.measurable (hmeas_pair hS)).trans
            (lintegral_indicator_one ((hmeas_pair.comp hmp.measurable) hS)).symm
      _ = ∫⁻ X, S.indicator oneFn (H.1 * qrQ X, qrR X) ∂ν := lintegral_congr fun X ↦ by
          change S.indicator oneFn (qrQ (H.1 * X), qrR (H.1 * X)) = _
          rw [qrQ_mul_orthogonal_left, qrR_mul_orthogonal_left]
  have havg : ν ((fun X ↦ (qrQ X, qrR X)) ⁻¹' S) =
      ∫⁻ H, ∫⁻ X, S.indicator oneFn (H.1 * qrQ X, qrR X) ∂ν ∂η := by
    rw [← lintegral_congr hinv]; simp
  have hjoint_meas : Measurable
      (fun p_HX : Matrix.orthogonalGroup (Fin n) ℝ × Matrix (Fin n) (Fin p) ℝ ↦
        S.indicator oneFn (p_HX.1.1 * qrQ p_HX.2, qrR p_HX.2)) := (measurable_one.indicator hS).comp
      ((measurable_matrix_mul.comp ((measurable_subtype_coe.comp measurable_fst).prodMk
          ((measurable_qrQ n p).comp measurable_snd))).prodMk
        ((measurable_qrR n p).comp measurable_snd))
  rw [havg, lintegral_lintegral_swap hjoint_meas.aemeasurable]
  have hae : ∀ᵐ X ∂ν, (∫⁻ H, S.indicator oneFn (H.1 * qrQ X, qrR X) ∂η) =
        ∫⁻ Q, S.indicator oneFn (Q, qrR X) ∂uniformStiefelMeasure n (min n p) :=
    (ae_posDef_leftCols_stdGaussianMatrix n p).mono fun X hpos ↦ by
      calc ∫⁻ H, S.indicator oneFn (H.1 * qrQ X, qrR X) ∂η
          = ∫⁻ H, (fun Q ↦ S.indicator oneFn (Q, qrR X)) (H.1 * qrQ X) ∂η := rfl
        _ = ∫⁻ Q, S.indicator oneFn (Q, qrR X) ∂η.map (fun H ↦ H.1 * qrQ X) :=
            (lintegral_map ((measurable_one.indicator hS).comp
              (measurable_id.prodMk measurable_const))
              ((measurable_matrix_mul_const (qrQ X)).comp measurable_subtype_coe)).symm
        _ = ∫⁻ Q, S.indicator oneFn (Q, qrR X) ∂uniformStiefelMeasure n (min n p) := by
            rw [map_mul_stiefel_haarProb (Nat.min_le_left n p) (qr_spec_of_posDef hpos).1]
  rw [lintegral_congr_ae hae]
  calc ∫⁻ X, ∫⁻ Q, S.indicator oneFn (Q, qrR X) ∂uniformStiefelMeasure n (min n p) ∂ν
      = ∫⁻ X, (fun R ↦ ∫⁻ Q, S.indicator oneFn (Q, R) ∂uniformStiefelMeasure n (min n p))
          (qrR X) ∂ν := rfl
    _ = ∫⁻ R, ∫⁻ Q, S.indicator oneFn (Q, R) ∂uniformStiefelMeasure n (min n p) ∂ν.map qrR :=
        (lintegral_map (measurable_one.indicator hS).lintegral_prod_left' (measurable_qrR n p)).symm
    _ = ((uniformStiefelMeasure n (min n p)).prod (ν.map qrR)) S := by
        rw [← lintegral_prod_symm _ (measurable_one.indicator hS).aemeasurable,
          lintegral_indicator_one hS]
private theorem hasLaw_and_indepFun_qr_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ qrQ (X ω)) (uniformStiefelMeasure n (min n p)) μ ∧
      IndepFun (fun ω ↦ qrQ (X ω)) (fun ω ↦ qrR (X ω)) μ := by
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  have : IsProbabilityMeasure ((stdGaussianMatrix n p).map qrR) :=
    isProb_map (measurable_qrR n p).aemeasurable
  refine hasLaw_and_indepFun_of_map_prod (ν₂ := (stdGaussianMatrix n p).map qrR)
    ((measurable_qrQ n p).comp_aemeasurable hX.aemeasurable)
    ((measurable_qrR n p).comp_aemeasurable hX.aemeasurable) ?_
  change μ.map ((fun M ↦ (qrQ M, qrR M)) ∘ X) = _
  rw [← AEMeasurable.map_map_of_aemeasurable
    ((measurable_qrQ n p).prodMk (measurable_qrR n p)).aemeasurable hX.aemeasurable,
    hX.map_eq, map_qrQ_qrR_stdGaussianMatrix]

/-- **Lemma 7(2a) (`\label{lemma:generalised-beta}`, `cpreg.tex:1222`)**: `qrQ ∘ X` follows
`uniformStiefelMeasure n (min n p)`. -/
theorem hasLaw_qrQ_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ qrQ (X ω)) (uniformStiefelMeasure n (min n p)) μ :=
  (hasLaw_and_indepFun_qr_stdGaussianMatrix hX).1

/-- **Lemma 7(2b) (`\label{lemma:generalised-beta}`, `cpreg.tex:1222`)**: `qrQ ∘ X` and `qrR ∘ X`
are independent. -/
theorem indepFun_qrQ_qrR_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    IndepFun (fun ω ↦ qrQ (X ω)) (fun ω ↦ qrR (X ω)) μ :=
  (hasLaw_and_indepFun_qr_stdGaussianMatrix hX).2
private theorem hasLaw_leftCholesky_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ toPosDefOrOne (min n p) (gramSym
        (((X ω).submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ)))
      ((nonsingularWishartMeasure (p := min n p) (n : ℝ) 1).comap Subtype.val) μ ∧
    (∀ᵐ ω ∂μ, ∀ (a b : Fin (min n p)), qrR (X ω) a (Fin.castLE (Nat.min_le_right n p) b) =
        (cholesky (toPosDefOrOne (min n p) (gramSym
          (((X ω).submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ)))).1 b a) := by
  classical
  let f := Fin.castLE (Nat.min_le_right n p)
  let subL := fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix id f
  have hsub_meas : Measurable subL := measurable_submatrix id f
  let gXL := Matrix.transpose ∘ subL
  have hgXL_meas : Measurable gXL := (measurable_matrix_transpose n (min n p)).comp hsub_meas
  have hgXL_map : (stdGaussianMatrix n p).map gXL = stdGaussianMatrix (min n p) n := by
    rw [← Measure.map_map (measurable_matrix_transpose n (min n p)) hsub_meas,
      map_leftCols_stdGaussianMatrix, map_transpose_stdGaussianMatrix]
  have hW_meas : Measurable (gramSym ∘ gXL) := (measurable_gramSym (min n p) n).comp hgXL_meas
  have hW_map : μ.map ((gramSym ∘ gXL) ∘ X) =
      nonsingularWishartMeasure (p := min n p) (n : ℝ) 1 := by
    rw [← AEMeasurable.map_map_of_aemeasurable hW_meas.aemeasurable hX.aemeasurable, hX.map_eq,
      ← Measure.map_map (measurable_gramSym (min n p) n) hgXL_meas, hgXL_map,
      map_gramSym_stdGaussianMatrix_eq_nonsingularWishartMeasure (Nat.min_le_left n p)]
  let A : Ω → PosDefMatrix (min n p) := (toPosDefOrOne (min n p) ∘ gramSym ∘ gXL) ∘ X
  have hA_ae : AEMeasurable A μ :=
    ((measurable_toPosDefOrOne (min n p)).comp hW_meas).comp_aemeasurable hX.aemeasurable
  refine ⟨{ aemeasurable := hA_ae, map_eq := ?_ }, ?_⟩
  · have hemb : MeasurableEmbedding (Subtype.val : PosDefMatrix (min n p) →
          selfAdjoint.submodule ℝ (Matrix (Fin (min n p)) (Fin (min n p)) ℝ)) :=
      MeasurableEmbedding.subtype_coe (measurableSet_posDefMatrix (min n p))
    have hae_w := ae_posDef_nonsingularWishartMeasure (n : ℝ)
      (1 : Matrix (Fin (min n p)) (Fin (min n p)) ℝ)
    ext s hs; change (μ.map A) s = _
    rw [Measure.map_apply_of_aemeasurable hA_ae hs, hemb.comap_apply]
    have hpre_eq : A ⁻¹' s = ((gramSym ∘ gXL) ∘ X) ⁻¹' (toPosDefOrOne (min n p) ⁻¹' s) := rfl
    rw [hpre_eq, ← Measure.map_apply_of_aemeasurable (hW_meas.comp_aemeasurable hX.aemeasurable)
      (measurable_toPosDefOrOne (min n p) hs), hW_map]
    refine measure_congr (Filter.eventuallyEqSet_iff.mpr (hae_w.mono fun W hp ↦ ?_))
    have hmem : W ∈ {C : selfAdjoint.submodule ℝ (Matrix (Fin (min n p)) (Fin (min n p)) ℝ) |
        (C : Matrix (Fin (min n p)) (Fin (min n p)) ℝ).PosDef} := hp
    simp only [Set.mem_preimage, toPosDefOrOne, hmem, ↓reduceDIte, Set.mem_image]
    exact ⟨fun h ↦ ⟨⟨W, hp⟩, h, rfl⟩, fun ⟨B, hBs, hBW⟩ ↦ (Subtype.ext hBW : B = ⟨W, hp⟩) ▸ hBs⟩
  · refine (ae_leftCols_posDef_of_hasLaw hX).mono fun ω hpos a b ↦ ?_
    rw [toPosDefOrOne_gramSym_eq hpos]; exact (qr_spec_of_posDef hpos).2.2.2.2.1 a b

/-- **Lemma 7(3a) (`\label{lemma:generalised-beta}`, `cpreg.tex:1222`)**: each squared diagonal
entry `(R_{i,i})^2` of `qrR (X ω)` follows `chiSquaredMeasure (n - i.val)`. -/
theorem hasLaw_qrR_diag_sq_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (i : Fin (min n p)) :
    HasLaw (fun ω ↦ (qrR (X ω) i (Fin.castLE (Nat.min_le_right n p) i)) ^ 2)
      (chiSquaredMeasure (n - i.val : ℕ)) μ := by
  have hrn : min n p ≤ n := Nat.min_le_left n p
  have hn_lt : ((min n p : ℕ) : ℝ) - 1 < (n : ℝ) := by
    linarith [show ((min n p : ℕ) : ℝ) ≤ n from mod_cast hrn]
  obtain ⟨hA_law, hae_eq⟩ := hasLaw_leftCholesky_stdGaussianMatrix hX
  have hbart := (bartlett_nonsingularWishartMeasure hn_lt hA_law).2.1 i
  have hcast : ((n - i.val : ℕ) : ℝ) = (n : ℝ) - (i.val : ℝ) :=
    Nat.cast_sub (le_trans i.isLt.le hrn)
  refine ⟨(((continuous_pow 2).measurable.comp
      (Matrix.measurable_apply (i := i) (j := Fin.castLE (Nat.min_le_right n p) i))).comp
      (measurable_qrR n p)).comp_aemeasurable hX.aemeasurable, ?_⟩
  rw [hcast, ← hbart.map_eq]
  exact Measure.map_congr (hae_eq.mono fun ω hω ↦ congrArg (· ^ 2) (hω i i))

/-- **Lemma 7(3b) (`\label{lemma:generalised-beta}`, `cpreg.tex:1222`)**: each strictly
upper-triangular entry `R_{i,j}` (`i.val < j.val`) of `qrR (X ω)` follows `gaussianReal 0 1`. -/
theorem hasLaw_qrR_offDiag_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (i : Fin (min n p)) (j : Fin p) (hij : i.val < j.val) :
    HasLaw (fun ω ↦ qrR (X ω) i j) (gaussianReal 0 1) μ := by
  let f := Fin.castLE (Nat.min_le_right n p)
  have hrn : min n p ≤ n := Nat.min_le_left n p
  have hm_entry : Measurable (fun M : Matrix (Fin n) (Fin p) ℝ ↦ qrR M i j) :=
    (Matrix.measurable_apply (i := i) (j := j)).comp (measurable_qrR n p)
  by_cases hjr : j.val < min n p
  · let j' : Fin (min n p) := ⟨j.val, hjr⟩
    have hj_eq : f j' = j := by ext; rfl
    have hn_lt : ((min n p : ℕ) : ℝ) - 1 < (n : ℝ) := by
      linarith [show ((min n p : ℕ) : ℝ) ≤ n from mod_cast hrn]
    obtain ⟨hA_law, hae_eq⟩ := hasLaw_leftCholesky_stdGaussianMatrix hX
    have hbart := (bartlett_nonsingularWishartMeasure hn_lt hA_law).2.2 j' i (Fin.lt_def.mpr hij)
    refine ⟨hm_entry.comp_aemeasurable hX.aemeasurable, ?_⟩
    rw [← hbart.map_eq]
    exact Measure.map_congr (hae_eq.mono fun ω hω ↦ by
      change qrR (X ω) i j = _; rw [← hj_eq]; exact hω i j')
  · have hge : min n p ≤ j.val := Nat.not_lt.mp hjr
    let qXL := fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix id f
    let colj := fun M : Matrix (Fin n) (Fin p) ℝ ↦ M.submatrix id (fun _ : Fin 1 ↦ j)
    have hqXL_meas : Measurable qXL := measurable_submatrix id f
    have hcolj_meas : Measurable colj := measurable_submatrix id (fun _ ↦ j)
    let sel : Fin (min n p + 1) → Fin p := fun k ↦
      if hk : k.val < min n p then ⟨k.val, lt_of_lt_of_le hk (Nat.min_le_right n p)⟩ else j
    have hsel_inj : Function.Injective sel := fun k₁ k₂ heq ↦ by
      by_cases h1 : k₁.val < min n p <;> by_cases h2 : k₂.val < min n p <;>
        simp only [sel, h1, h2, ↓reduceDIte, Fin.ext_iff] at heq <;> (ext; omega)
    have hsplit_prod : (stdGaussianMatrix n p).map (fun M ↦ (qXL M, colj M)) =
        (stdGaussianMatrix n (min n p)).prod (stdGaussianMatrix n 1) := by
      let E := (1 : Matrix (Fin p) (Fin p) ℝ).submatrix id sel
      have hEE : Eᵀ * E = 1 :=
        Matrix.isOrthonormalCols_iff.mp (submatrix_one_injective_orthonormalCols hsel_inj)
      have hmulE := measurePreserving_mul_right_stdGaussianMatrix (m := n) hEE
      let splitCols := fun M : Matrix (Fin n) (Fin (min n p + 1)) ℝ ↦
        (M.submatrix id (Fin.castAdd 1), M.submatrix id (Fin.natAdd (min n p)))
      have hsplit_mp : MeasurePreserving splitCols (stdGaussianMatrix n (min n p + 1))
          ((stdGaussianMatrix n (min n p)).prod (stdGaussianMatrix n 1)) :=
        ((MeasurePreserving.mk (measurable_matrix_transpose (min n p) n)
          (map_transpose_stdGaussianMatrix (min n p) n)).prod
          ⟨measurable_matrix_transpose 1 n, map_transpose_stdGaussianMatrix 1 n⟩).comp
          ((measurePreserving_splitRows_stdGaussianMatrix (min n p) 1 n).comp
            ⟨measurable_matrix_transpose n (min n p + 1),
              map_transpose_stdGaussianMatrix n (min n p + 1)⟩)
      convert (hsplit_mp.comp hmulE).map_eq using 2
      funext M; dsimp only [Function.comp_apply, E]; rw [mul_submatrix_one]
      refine Prod.ext ?_ ?_
      · ext a b; simp only [qXL, splitCols, Matrix.submatrix_apply, id_eq]
        congr 1; simp only [sel, Fin.val_castAdd, b.isLt, ↓reduceDIte]; rfl
      · ext a b; fin_cases b; simp only [colj, splitCols, Matrix.submatrix_apply, id_eq]
        congr 1; simp only [sel, Fin.val_natAdd, add_zero, lt_irrefl, ↓reduceDIte]
    have hqrQ_left_meas : Measurable (qrQLeft (n := n) (r := min n p)) :=
      measurable_qrQLeft n (min n p)
    have hQ_law_L : (stdGaussianMatrix n (min n p)).map qrQLeft =
        uniformStiefelMeasure n (min n p) := by
      have h1 : (stdGaussianMatrix n p).map (qrQLeft ∘ qXL) = uniformStiefelMeasure n (min n p) :=
        (hasLaw_qrQ_stdGaussianMatrix (HasLaw.id (μ := stdGaussianMatrix n p))).map_eq
      rwa [← Measure.map_map hqrQ_left_meas hqXL_meas, map_leftCols_stdGaussianMatrix] at h1
    have hQC_map : (stdGaussianMatrix n p).map (fun M ↦ (qrQ M, colj M)) =
        (uniformStiefelMeasure n (min n p)).prod (stdGaussianMatrix n 1) := by
      have hcomp : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ (qrQ M, colj M)) =
          Prod.map qrQLeft id ∘ fun M ↦ (qXL M, colj M) := rfl
      rw [hcomp, ← Measure.map_map (hqrQ_left_meas.prodMap measurable_id)
        (hqXL_meas.prodMk hcolj_meas), hsplit_prod,
        ← Measure.map_prod_map _ _ hqrQ_left_meas measurable_id, hQ_law_L, Measure.map_id]
    let evalEntry : Matrix (Fin n) (Fin (min n p)) ℝ × Matrix (Fin n) (Fin 1) ℝ → ℝ :=
      fun p_QC ↦ (p_QC.1ᵀ * p_QC.2) i 0
    have heval_meas : Measurable evalEntry := by
      simp only [evalEntry, Matrix.mul_apply, Matrix.transpose_apply]; fun_prop
    have heval_map : ((uniformStiefelMeasure n (min n p)).prod
        (stdGaussianMatrix n 1)).map evalEntry = gaussianReal 0 1 := by
      ext s hs
      rw [Measure.map_apply heval_meas hs, ← lintegral_indicator_one (heval_meas hs),
        lintegral_prod _ (measurable_one.indicator (heval_meas hs)).aemeasurable]
      have hae_Q : ∀ᵐ Q ∂uniformStiefelMeasure n (min n p),
          (∫⁻ C, (evalEntry ⁻¹' s).indicator 1 (Q, C) ∂stdGaussianMatrix n 1) =
            gaussianReal 0 1 s :=
        (ae_isOrthonormalCols_uniformStiefelMeasure hrn).mono fun Q hQ ↦ by
          have hmp := measurePreserving_transpose_mul_stdGaussianMatrix
            (n := 1) (Matrix.isOrthonormalCols_iff.mp hQ)
          let ap0 : Matrix (Fin (min n p)) (Fin 1) ℝ → ℝ := fun G ↦ G i 0
          have hm_ap : Measurable ap0 := Matrix.measurable_apply (i := i) (j := 0)
          have h1 : (stdGaussianMatrix (min n p) 1).map ap0 = gaussianReal 0 1 := by
            simpa [ap0, stdGaussianMatrix_def] using map_apply_matrixNormalMeasure 0
                (Matrix.PosSemidef.one (n := Fin (min n p)))
                (Matrix.PosSemidef.one (n := Fin 1)) i 0
          have hm_slice : Measurable (ap0 ∘ fun C : Matrix (Fin n) (Fin 1) ℝ ↦ Qᵀ * C) :=
            hm_ap.comp hmp.measurable
          change ∫⁻ C, ((ap0 ∘ fun C ↦ Qᵀ * C) ⁻¹' s).indicator 1 C ∂stdGaussianMatrix n 1 = _
          rw [lintegral_indicator_one (hm_slice hs)]
          exact (Measure.map_apply hmp.measurable (hm_ap hs)).symm.trans
            (by rw [hmp.map_eq, ← Measure.map_apply hm_ap hs, h1])
      rw [lintegral_congr_ae hae_Q]; simp
    have hcomp_R : (fun M : Matrix (Fin n) (Fin p) ℝ ↦ qrR M i j) =
        evalEntry ∘ fun M ↦ (qrQ M, colj M) := by
      funext M; simp [qrR, evalEntry, colj, Matrix.mul_apply]
    refine hasLaw_comp_map hX hm_entry ?_
    rw [hcomp_R, ← Measure.map_map heval_meas ((measurable_qrQ n p).prodMk hcolj_meas),
      hQC_map, heval_map]

/-- **Lemma 7(4a) (`\label{lemma:generalised-beta}`, `cpreg.tex:1223`)**: for `t ≤ n`,
`B = rowSliceTop t (qrQ (X ω))` follows `matrixBetaMeasure (min n p) t (n - t)`. -/
theorem hasLaw_rowSliceTop_qrQ_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t : ℕ} (htn : t ≤ n) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    HasLaw (fun ω ↦ rowSliceTop t (qrQ (X ω))) (matrixBetaMeasure (min n p) t (n - t)) μ :=
  hasLaw_comp_map (hasLaw_qrQ_stdGaussianMatrix hX) (measurable_rowSliceTop n (min n p) t)
    (map_rowSliceTop_uniformStiefelMeasure htn)

/-- **Lemma 7(4b) (`\label{lemma:generalised-beta}`, `cpreg.tex:1223`)**:
`rowSliceTop t (qrQ (X ω))` is independent of `(X ω)^\top (X ω)`. -/
theorem indepFun_rowSliceTop_qrQ_gram_stdGaussianMatrix {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {n p : ℕ} (t : ℕ) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    IndepFun (fun ω ↦ rowSliceTop t (qrQ (X ω))) (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  have hind := (indepFun_qrQ_qrR_stdGaussianMatrix hX).comp (measurable_rowSliceTop n (min n p) t)
    (measurable_matrix_mul.comp ((measurable_matrix_transpose (min n p) p).prodMk measurable_id))
  refine hind.congr Filter.EventuallyEq.rfl ((ae_qr_exists_unique hX).mono fun ω hqr ↦ ?_)
  obtain ⟨hQ, _, _, _, hrec, _⟩ := hqr
  change (qrR (X ω))ᵀ * qrR (X ω) = (X ω)ᵀ * X ω
  conv_rhs => rw [hrec, hQ.transpose_mul_self_mul]

/-! ### 3. Right-Inverse and Gram-Factor Reconstruction of Thin QR -/

/-- Moore–Penrose right inverse `(qrR X)^\top (qrR X (qrR X)^\top)⁻¹` (`cpreg.tex:1363`). -/
def qrRRightInv {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) : Matrix (Fin p) (Fin (min n p)) ℝ :=
  (qrR X)ᵀ * (qrR X * (qrR X)ᵀ)⁻¹
theorem qrRRightInv_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    qrRRightInv X = (qrR X)ᵀ * (qrR X * (qrR X)ᵀ)⁻¹ := by rfl

@[fun_prop]
theorem measurable_qrRRightInv (n p : ℕ) : Measurable (qrRRightInv (n := n) (p := p)) := by
  have hR := measurable_qrR n p
  have hRt := (measurable_matrix_transpose (min n p) p).comp hR
  exact measurable_matrix_mul.comp (hRt.prodMk (measurable_matrix_inv.comp
      (measurable_matrix_mul.comp (hR.prodMk hRt))))
theorem qrRRightInv_spec_of_posDef {n p : ℕ} (t : ℕ) {X : Matrix (Fin n) (Fin p) ℝ}
    (hpos : (((X.submatrix id (Fin.castLE (Nat.min_le_right n p)))ᵀ *
      X.submatrix id (Fin.castLE (Nat.min_le_right n p)))).PosDef) :
    qrR X * qrRRightInv X = 1 ∧
      (qrRRightInv X)ᵀ * partialGram X 0 t * qrRRightInv X = rowSliceTop t (qrQ X) ∧
      (qrR X)ᵀ * rowSliceTop t (qrQ X) * qrR X = partialGram X 0 t := by
  let f := Fin.castLE (Nat.min_le_right n p)
  obtain ⟨hQ, _, _, hrec, _, _⟩ := qr_spec_of_posDef hpos
  let R_L : Matrix (Fin (min n p)) (Fin (min n p)) ℝ := (qrR X).submatrix id f
  have hXL : X.submatrix id f = qrQ X * R_L := by
    ext k j; simpa [R_L, Matrix.mul_apply] using congr_fun (congr_fun hrec k) (f j)
  have hRL_gram : R_Lᵀ * R_L = (X.submatrix id f)ᵀ * X.submatrix id f := by
    rw [hXL, hQ.transpose_mul_self_mul]
  have hRL_det : R_L.det ≠ 0 := fun h0 ↦ by
    have hdet := hpos.det_pos
    rw [← hRL_gram, Matrix.det_mul, h0, mul_zero] at hdet; exact lt_irrefl 0 hdet
  have hinj_R : Function.Injective (qrR X).vecMul := fun u v huv ↦ by
    have hdiff : (u - v) ᵥ* qrR X = 0 := by rw [Matrix.sub_vecMul, sub_eq_zero]; exact huv
    have hdiff_L : (u - v) ᵥ* R_L = 0 := by
      ext j; simpa [R_L, Matrix.vecMul, dotProduct] using congrFun hdiff (f j)
    exact sub_eq_zero.mp (Matrix.vecMul_injective_of_isUnit
      ((Matrix.isUnit_iff_isUnit_det _).mpr hRL_det.isUnit)
      (hdiff_L.trans (Matrix.zero_vecMul R_L).symm))
  have hRRt_pos : (qrR X * (qrR X)ᵀ).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.mul_conjTranspose_self (qrR X) hinj_R
  have hright : qrR X * qrRRightInv X = 1 := by
    rw [qrRRightInv, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hRRt_pos.det_pos.ne'.isUnit]
  have hpgram : (qrR X)ᵀ * rowSliceTop t (qrQ X) * qrR X = partialGram X 0 t := by
    conv_rhs => rw [hrec]
    rw [partialGram_mul_right, rowSliceTop_eq_partialGram]
  refine ⟨hright, ?_, hpgram⟩
  rw [← hpgram]
  calc (qrRRightInv X)ᵀ * ((qrR X)ᵀ * rowSliceTop t (qrQ X) * qrR X) * qrRRightInv X
      = (qrR X * qrRRightInv X)ᵀ * rowSliceTop t (qrQ X) * (qrR X * qrRRightInv X) := by
        simp [Matrix.mul_assoc]
    _ = rowSliceTop t (qrQ X) := by
        rw [hright, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Almost-sure right-inverse reconstruction identities for `(qrQ (X ω), qrR (X ω))` under
`HasLaw X (stdGaussianMatrix n p) μ` (`cpreg.tex:1363`). -/
theorem ae_qrRRightInv_spec {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ} (t : ℕ)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ) :
    ∀ᵐ ω ∂μ, qrR (X ω) * qrRRightInv (X ω) = 1 ∧
        (qrRRightInv (X ω))ᵀ * partialGram (X ω) 0 t * qrRRightInv (X ω) =
          rowSliceTop t (qrQ (X ω)) ∧
        (qrR (X ω))ᵀ * rowSliceTop t (qrQ (X ω)) * qrR (X ω) = partialGram (X ω) 0 t :=
  (ae_leftCols_posDef_of_hasLaw hX).mono fun _ hpos ↦ qrRRightInv_spec_of_posDef t hpos
private def symSelfAdjoint (r : ℕ) (M : Matrix (Fin r) (Fin r) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) :=
  ⟨(2⁻¹ : ℝ) • (M + Mᵀ), Matrix.isHermitian_iff_isSelfAdjoint.mp (by
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, add_comm])⟩

private theorem continuous_symSelfAdjoint (r : ℕ) : Continuous (symSelfAdjoint r) :=
  Continuous.subtype_mk (by fun_prop) _

private theorem measurableSet_posDef_matrix (r : ℕ) :
    MeasurableSet {M : Matrix (Fin r) (Fin r) ℝ | M.PosDef} := by
  have heq : {M : Matrix (Fin r) (Fin r) ℝ | M.PosDef} =
      {M : Matrix (Fin r) (Fin r) ℝ | Mᵀ = M} ∩
        symSelfAdjoint r ⁻¹'
          {A : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
            (A : Matrix (Fin r) (Fin r) ℝ).PosDef} := by
    ext M
    change M.PosDef ↔ Mᵀ = M ∧ ((2⁻¹ : ℝ) • (M + Mᵀ)).PosDef
    refine ⟨fun h ↦ ?_, fun ⟨hsym, hpos⟩ ↦ ?_⟩
    · have hsym : Mᵀ = M := by
        simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian
      refine ⟨hsym, ?_⟩
      rwa [hsym, ← two_smul ℝ M, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    · rwa [hsym, ← two_smul ℝ M, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at hpos
  rw [heq]
  exact (isClosed_eq continuous_id.matrix_transpose continuous_id).measurableSet.inter
    ((continuous_symSelfAdjoint r).measurable (measurableSet_posDefMatrix r))

private theorem toPosDefOrOne_symSelfAdjoint_eq {r : ℕ} {M : Matrix (Fin r) (Fin r) ℝ}
    (h : M.PosDef) :
    toPosDefOrOne r (symSelfAdjoint r M) =
      ⟨⟨M, Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩ := by
  classical
  have hsym : Mᵀ = M := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian
  have hval : (symSelfAdjoint r M : Matrix (Fin r) (Fin r) ℝ) = M := by
    change (2⁻¹ : ℝ) • (M + Mᵀ) = M
    rw [hsym, ← two_smul ℝ M, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  have hm : symSelfAdjoint r M ∈ {A : selfAdjoint.submodule ℝ (Matrix (Fin r) (Fin r) ℝ) |
      (A : Matrix (Fin r) (Fin r) ℝ).PosDef} := by
    change (symSelfAdjoint r M : Matrix (Fin r) (Fin r) ℝ).PosDef
    rwa [hval]
  simp only [toPosDefOrOne, hm, ↓reduceDIte]
  exact Subtype.ext (Subtype.ext hval)

/-- Borel-measurable reconstruction of the thin upper-triangular QR factor `qrR X` directly from
the Gram matrix `S = X^\top X` (`cpreg.tex:1363`). -/
def gramThinR (n p : ℕ) (S : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin (min n p)) (Fin p) ℝ := by
  classical
  let f := Fin.castLE (Nat.min_le_right n p)
  exact if h : (S.submatrix f f).PosDef then
    ((cholesky ⟨⟨S.submatrix f f,
      Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩).1)⁻¹ * S.submatrix f id
  else 0

theorem gramThinR_of_posDef {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (h : (S.submatrix (Fin.castLE (Nat.min_le_right n p))
      (Fin.castLE (Nat.min_le_right n p))).PosDef) :
    gramThinR n p S = ((cholesky ⟨⟨S.submatrix (Fin.castLE (Nat.min_le_right n p))
      (Fin.castLE (Nat.min_le_right n p)),
      Matrix.isHermitian_iff_isSelfAdjoint.mp h.isHermitian⟩, h⟩).1)⁻¹ *
      S.submatrix (Fin.castLE (Nat.min_le_right n p)) id := by
  classical simp only [gramThinR, h, ↓reduceDIte]

theorem gramThinR_of_not_posDef {n p : ℕ} {S : Matrix (Fin p) (Fin p) ℝ}
    (h : ¬ (S.submatrix (Fin.castLE (Nat.min_le_right n p))
      (Fin.castLE (Nat.min_le_right n p))).PosDef) :
    gramThinR n p S = 0 := by
  classical simp only [gramThinR, h, ↓reduceDIte]

@[fun_prop]
theorem measurable_gramThinR (n p : ℕ) : Measurable (gramThinR n p) := by
  classical
  let f := Fin.castLE (Nat.min_le_right n p)
  have hsubFF : Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦ S.submatrix f f) :=
    measurable_submatrix f f
  have hset : MeasurableSet {S : Matrix (Fin p) (Fin p) ℝ | (S.submatrix f f).PosDef} :=
    hsubFF (measurableSet_posDef_matrix (min n p))
  have hchol : Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦
      (cholesky (toPosDefOrOne (min n p) (symSelfAdjoint (min n p) (S.submatrix f f)))).1) :=
    measurable_subtype_coe.comp (measurable_cholesky.comp
      ((measurable_toPosDefOrOne (min n p)).comp
        ((continuous_symSelfAdjoint (min n p)).measurable.comp hsubFF)))
  have hbr : Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦
      ((cholesky (toPosDefOrOne (min n p) (symSelfAdjoint (min n p) (S.submatrix f f)))).1)⁻¹ *
        S.submatrix f id) :=
    measurable_matrix_mul.comp
      ((measurable_matrix_inv.comp hchol).prodMk (measurable_submatrix f id))
  have heq : gramThinR n p =
      fun S ↦ if S ∈ {S : Matrix (Fin p) (Fin p) ℝ | (S.submatrix f f).PosDef} then
        ((cholesky (toPosDefOrOne (min n p) (symSelfAdjoint (min n p) (S.submatrix f f)))).1)⁻¹ *
          S.submatrix f id
      else 0 := by
    funext S
    by_cases h : (S.submatrix f f).PosDef
    · have hm : S ∈ {S : Matrix (Fin p) (Fin p) ℝ | (S.submatrix f f).PosDef} := h
      rw [gramThinR_of_posDef h]; simp only [hm, ↓reduceIte, toPosDefOrOne_symSelfAdjoint_eq h]; rfl
    · have hm : S ∉ {S : Matrix (Fin p) (Fin p) ℝ | (S.submatrix f f).PosDef} := h
      rw [gramThinR_of_not_posDef h]; simp only [hm, ↓reduceIte]
  rw [heq]; exact Measurable.ite hset hbr measurable_const

/-- Deterministic identity `gramThinR n p (X^\top X) = qrR X` for all `X ∈ ℝ^{n × p}`. -/
@[simp]
theorem gramThinR_gram_eq_qrR {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) :
    gramThinR n p (Xᵀ * X) = qrR X := by
  let f := Fin.castLE (Nat.min_le_right n p)
  have hff : (Xᵀ * X).submatrix f f = (X.submatrix id f)ᵀ * X.submatrix id f := by
    ext a b; simp [Matrix.mul_apply]
  have hfi : (Xᵀ * X).submatrix f id = (X.submatrix id f)ᵀ * X := by
    ext a j; simp [Matrix.mul_apply]
  by_cases hpos : ((X.submatrix id f)ᵀ * X.submatrix id f).PosDef
  · have hposS : ((Xᵀ * X).submatrix f f).PosDef := hff.symm ▸ hpos
    rw [gramThinR_of_posDef hposS, qrR_def, qrQ_of_posDef hpos]
    have hchol : (⟨⟨(Xᵀ * X).submatrix f f,
        Matrix.isHermitian_iff_isSelfAdjoint.mp hposS.isHermitian⟩, hposS⟩ :
        PosDefMatrix (min n p)) = ⟨⟨(X.submatrix id f)ᵀ * X.submatrix id f,
          Matrix.isHermitian_iff_isSelfAdjoint.mp hpos.isHermitian⟩, hpos⟩ :=
      Subtype.ext (Subtype.ext hff)
    dsimp only [f] at hfi hchol
    rw [hchol, hfi, Matrix.transpose_mul, Matrix.transpose_nonsing_inv, Matrix.transpose_transpose,
      Matrix.mul_assoc]
  · have hposS : ¬ ((Xᵀ * X).submatrix f f).PosDef := fun hc ↦ hpos (hff ▸ hc)
    rw [gramThinR_of_not_posDef hposS, qrR_def, qrQ_of_not_posDef hpos, Matrix.transpose_zero,
      Matrix.zero_mul]

theorem ae_gramThinR_eq_qrR {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p : ℕ}
    (X : Ω → Matrix (Fin n) (Fin p) ℝ) :
    ∀ᵐ ω ∂μ, gramThinR n p ((X ω)ᵀ * X ω) = qrR (X ω) :=
  Filter.Eventually.of_forall fun ω ↦ gramThinR_gram_eq_qrR (X ω)

end Papers.arxiv_2208_06326

end

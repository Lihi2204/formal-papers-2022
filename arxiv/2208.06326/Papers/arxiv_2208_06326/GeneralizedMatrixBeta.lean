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

public import PaperLib.Probability.Distributions.BetaMarchalArbel
public import Papers.arxiv_2208_06326.MatrixBeta

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gamma.Beta
import TauCeti.Probability.Distributions.Gaussian.Projection

/-!
# Matrix-Variate Beta Projections, Bilinear Tail Bounds, and Covariance Invariance

This module establishes the 1D Beta quadratic-form projection and polarized Marchal–Arbel
sub-Gaussian bilinear tail bounds for `matrixBetaMeasure` (`cpreg.tex:1380-1386`), together with the
covariance-invariant rank-generalized matrix-variate Beta theorem (Corollary 8,
`cpreg.tex:1256-1277`) of Gao and Wang (`arXiv:2208.06326v2`).

## Main declarations

* `Papers.arxiv_2208_06326.hasLaw_quadForm_matrixBetaMeasure`: for `1 ≤ r ≤ n`, `1 ≤ t < n`, and
  any deterministic unit vector `u ∈ ℝ^r`, `u^\top B u ~ Beta(t / 2, (n - t) / 2)`.
* `Papers.arxiv_2208_06326.measureReal_abs_quadForm_sub_matrixBetaMeasure_ge_le`,
  `Papers.arxiv_2208_06326.measureReal_abs_bilinear_sub_matrixBetaMeasure_ge_le`: 1D and
  polarized Marchal–Arbel sub-Gaussian tail bounds for `B - (t / n) I_r`.
* `Papers.arxiv_2208_06326.hasLaw_and_indepFun_generalizedMatrixBeta_of_ae`,
  `Papers.arxiv_2208_06326.hasLaw_generalizedMatrixBeta`,
  `Papers.arxiv_2208_06326.indepFun_generalizedMatrixBeta`,
  `Papers.arxiv_2208_06326.hasLaw_generalizedMatrixBeta_transpose`,
  `Papers.arxiv_2208_06326.indepFun_generalizedMatrixBeta_transpose`,
  `Papers.arxiv_2208_06326.hasLaw_and_indepFun_generalizedMatrixBeta_mul_sqrt`: Corollary 8 under
  both row-whitening (`φ(S) S φ(S)^\top = I_r`) and column-whitening (`ψ(S)^\top S ψ(S) = I_r`)
  conventions.

## Source correspondence

* `cpreg.tex`:
  * Lines 1256–1277: `hasLaw_generalizedMatrixBeta`,
    `indepFun_generalizedMatrixBeta`, `hasLaw_generalizedMatrixBeta_transpose`,
    `indepFun_generalizedMatrixBeta_transpose`.
  * Lines 1380–1386: `hasLaw_quadForm_matrixBetaMeasure`,
    `measureReal_abs_quadForm_sub_matrixBetaMeasure_ge_le`,
    `measureReal_abs_bilinear_sub_matrixBetaMeasure_ge_le`.

## Formalization Notes

None in this module (in `cpreg.tex:1259-1274`, the statement writes `φ : ℝ^{p×p} → ℝ^{p×r}` with
`φ(S) S φ(S)^\top = I_r` whereas the proof writes `φ(S)^\top S φ(S) = I_r`; both conventions are
exported via `hasLaw_generalizedMatrixBeta` and `hasLaw_generalizedMatrixBeta_transpose`).
-/

public section

noncomputable section

namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix MatrixOrder

/-! ### 1. Private Measure-Theoretic and Matrix Helpers -/

private theorem measurable_matrix_mul_const {l m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) :
    Measurable (fun A : Matrix (Fin l) (Fin m) ℝ ↦ A * B) :=
  (continuous_id.matrix_mul continuous_const).measurable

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

/-! ### 2. One-Dimensional Beta Projection and Sub-Gaussian Bilinear Tail Bounds -/

private theorem hasLaw_colZero_norm_sq_gammaMeasure {k r : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r) :
    HasLaw (fun Y : Matrix (Fin k) (Fin r) ℝ ↦ ∑ i : Fin k, (Y i ⟨0, hr⟩) ^ 2)
      (gammaMeasure ((k : ℝ) / 2) (1 / 2)) (stdGaussianMatrix k r) := by
  let j₀ : Fin r := ⟨0, hr⟩
  let col0 : Matrix (Fin k) (Fin r) ℝ → EuclideanSpace ℝ (Fin k) :=
    fun Y ↦ WithLp.toLp 2 fun i ↦ Y i j₀
  have hcol0_meas : Measurable col0 := (WithLp.measurable_toLp 2 _).comp
      (measurable_pi_iff.mpr fun i ↦ Matrix.measurable_apply (i := i) (j := j₀))
  have hz0 : (WithLp.toLp 2 fun _ : Fin k ↦ (0 : ℝ)) = 0 := rfl
  have hcol0_map : (stdGaussianMatrix k r).map col0 = stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    simpa [col0, j₀, stdGaussianMatrix_def, Matrix.one_apply, hz0,
      multivariateGaussian_zero_one] using
      map_col_matrixNormalMeasure 0
        (Matrix.PosSemidef.one (n := Fin k)) (Matrix.PosSemidef.one (n := Fin r)) j₀
  have hZ : HasLaw col0 (stdGaussian (EuclideanSpace ℝ (Fin k))) (stdGaussianMatrix k r) :=
    { aemeasurable := hcol0_meas.aemeasurable, map_eq := hcol0_map }
  have hmap_sq := Submodule.map_norm_sq_starProjection_stdGaussian
    (⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k)))
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [finrank_top, finrank_euclideanSpace_fin, chiSquaredMeasure_eq_gammaMeasure hk_pos] at hmap_sq
  have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin k) ↦
      ‖(⊤ : Submodule ℝ (EuclideanSpace ℝ (Fin k))).starProjection x‖ ^ 2) =
      fun x ↦ ∑ i : Fin k, (x i) ^ 2 := by
    funext x; rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply,
      EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs]
  rw [hnorm_eq] at hmap_sq
  exact hasLaw_comp_map hZ (by fun_prop) hmap_sq

private theorem map_quadForm_matrixBetaMeasure {r t m : ℕ}
    (hr : 1 ≤ r) (hr_tm : r ≤ t + m) (ht : 1 ≤ t) (hm : 1 ≤ m)
    {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) :
    (matrixBetaMeasure r t m).map (fun B ↦ ⟪u, B.toEuclideanLin u⟫_ℝ) =
      betaMeasure ((t : ℝ) / 2) ((m : ℝ) / 2) := by
  let k₀ : Fin r := ⟨0, hr⟩
  let e₀ : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Pi.single k₀ 1)
  let u_mat : Matrix (Fin r) (Fin 1) ℝ := Matrix.of fun i _ ↦ u i
  have hu_orth : u_mat.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b; fin_cases a; fin_cases b
    have h1 : ‖u‖ ^ 2 = 1 := by rw [hu]; norm_num
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [u_mat, Matrix.mul_apply, Real.norm_eq_abs, sq] using h1
  obtain ⟨V, hV⟩ := exists_orthogonalGroup_submatrix_eq hr hu_orth
  have hVi : ∀ i : Fin r, V.1 i k₀ = u i := fun i ↦ by
    have h0 : Fin.castLE hr (0 : Fin 1) = k₀ := by ext; rfl
    simpa [u_mat, h0] using congr_fun (congr_fun hV i) 0
  have hconj_quad : (fun B : Matrix (Fin r) (Fin r) ℝ ↦ ⟪u, B.toEuclideanLin u⟫_ℝ) =
      (fun B : Matrix (Fin r) (Fin r) ℝ ↦ ⟪e₀, B.toEuclideanLin e₀⟫_ℝ) ∘
        fun B ↦ V.1ᵀ * B * V.1 := by
    funext B; simp only [Function.comp_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ j₁ : Fin r, (B *ᵥ u.ofLp) j₁ * u.ofLp j₁) =
      ∑ a : Fin r, ((V.1ᵀ * B * V.1) *ᵥ e₀.ofLp) a * e₀.ofLp a
    symm
    rw [Finset.sum_eq_single k₀
      (fun a _ ha ↦ by have h0 : e₀.ofLp a = 0 := by simp [e₀, ha]
                       rw [h0, mul_zero])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ k₀)))]
    have he0_k0 : e₀.ofLp k₀ = 1 := by simp [e₀]
    have hmulV : V.1 *ᵥ e₀.ofLp = u.ofLp := by
      ext i; simp [Matrix.mulVec, dotProduct, e₀, Pi.single_apply, hVi]
    rw [he0_k0, mul_one, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hmulV]
    simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, hVi, mul_comm]
  rw [hconj_quad, ← Measure.map_map (continuous_quadForm e₀).measurable
    (measurePreserving_conj_matrixBetaMeasure r t m V).measurable,
    (measurePreserving_conj_matrixBetaMeasure r t m V).map_eq]
  let ν := stdGaussianMatrix (t + m) r
  let c : Fin r ≃ Fin (min (t + m) r) := finCongr (Nat.min_eq_right hr_tm).symm
  let Q_re := fun X : Matrix (Fin (t + m)) (Fin r) ℝ ↦ (qrQ X).submatrix id c
  have hQ_re_meas : Measurable Q_re := (measurable_submatrix id c).comp (measurable_qrQ (t + m) r)
  have hstiefel_meas : Measurable (fun H : Matrix.orthogonalGroup (Fin (t + m)) ℝ ↦
      H.1.submatrix id (Fin.castLE (Nat.min_le_left (t + m) r))) :=
    (measurable_submatrix id (Fin.castLE (Nat.min_le_left (t + m) r))).comp measurable_subtype_coe
  have hQ_re_map : ν.map Q_re = uniformStiefelMeasure (t + m) r := by
    have h1 : ν.map qrQ = uniformStiefelMeasure (t + m) (min (t + m) r) :=
      (hasLaw_qrQ_stdGaussianMatrix (HasLaw.id (μ := ν))).map_eq
    have h2 : (uniformStiefelMeasure (t + m) (min (t + m) r)).map (fun Q ↦ Q.submatrix id c) =
        uniformStiefelMeasure (t + m) r := by
      rw [uniformStiefelMeasure_of_le (Nat.min_le_left (t + m) r),
        uniformStiefelMeasure_of_le hr_tm,
        Measure.map_map (measurable_submatrix id c) hstiefel_meas]
      congr 1
    change (ν.map ((fun Q ↦ Q.submatrix id c) ∘ qrQ)) = _
    rw [← Measure.map_map (measurable_submatrix id c) (measurable_qrQ (t + m) r), h1, h2]
  have hB_map : ν.map (rowSliceTop t ∘ Q_re) = matrixBetaMeasure r t m := by
    rw [matrixBetaMeasure_def, ← hQ_re_map,
      Measure.map_map (measurable_rowSliceTop (t + m) r t) hQ_re_meas]
  rw [← hB_map, Measure.map_map (continuous_quadForm e₀).measurable
    ((measurable_rowSliceTop (t + m) r t).comp hQ_re_meas)]
  let G₁ : Matrix (Fin (t + m)) (Fin r) ℝ → ℝ := fun X ↦ ∑ i : Fin t, (X (Fin.castAdd m i) k₀) ^ 2
  let G₂ : Matrix (Fin (t + m)) (Fin r) ℝ → ℝ := fun X ↦ ∑ i : Fin m, (X (Fin.natAdd t i) k₀) ^ 2
  have hG₁_meas : Measurable (fun Y : Matrix (Fin t) (Fin r) ℝ ↦ ∑ i : Fin t, (Y i k₀) ^ 2) := by
    fun_prop
  have hG₂_meas : Measurable (fun Y : Matrix (Fin m) (Fin r) ℝ ↦ ∑ i : Fin m, (Y i k₀) ^ 2) := by
    fun_prop
  have hG_indep : IndepFun G₁ G₂ ν :=
    (indepFun_splitRows_stdGaussianMatrix t m r).comp hG₁_meas hG₂_meas
  have hsplit_mp := measurePreserving_splitRows_stdGaussianMatrix t m r
  have hX₁_law : HasLaw (fun X : Matrix (Fin (t + m)) (Fin r) ℝ ↦ X.submatrix (Fin.castAdd m) id)
      (stdGaussianMatrix t r) ν :=
    hasLaw_comp_map (HasLaw.id (μ := ν)) (measurable_submatrix (Fin.castAdd m) id)
      (by
        have hf : (fun X : Matrix (Fin (t + m)) (Fin r) ℝ ↦ X.submatrix (Fin.castAdd m) id) =
            Prod.fst ∘ fun G ↦ (G.submatrix (Fin.castAdd m) id, G.submatrix (Fin.natAdd t) id) :=
          rfl
        rw [hf, ← Measure.map_map measurable_fst hsplit_mp.measurable, hsplit_mp.map_eq]
        exact Measure.fst_prod)
  have hX₂_law : HasLaw (fun X : Matrix (Fin (t + m)) (Fin r) ℝ ↦ X.submatrix (Fin.natAdd t) id)
      (stdGaussianMatrix m r) ν :=
    hasLaw_comp_map (HasLaw.id (μ := ν)) (measurable_submatrix (Fin.natAdd t) id)
      (by
        have hf : (fun X : Matrix (Fin (t + m)) (Fin r) ℝ ↦ X.submatrix (Fin.natAdd t) id) =
            Prod.snd ∘ fun G ↦ (G.submatrix (Fin.castAdd m) id, G.submatrix (Fin.natAdd t) id) :=
          rfl
        rw [hf, ← Measure.map_map measurable_snd hsplit_mp.measurable, hsplit_mp.map_eq]
        exact Measure.snd_prod)
  have ht_pos : (0 : ℝ) < (t : ℝ) / 2 := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) / 2 := by positivity
  have hratio_law := hasLaw_div_add_gammaMeasure_of_indepFun ht_pos hm_pos
    one_half_pos hG_indep ((hasLaw_colZero_norm_sq_gammaMeasure ht hr).comp hX₁_law)
    ((hasLaw_colZero_norm_sq_gammaMeasure hm hr).comp hX₂_law)
  rw [← hratio_law.map_eq]
  refine Measure.map_congr ((ae_qr_exists_unique (HasLaw.id (μ := ν))).mono fun X hqr ↦ ?_)
  obtain ⟨hQ_orth, htri, hdiag, _, hrec, _⟩ := hqr
  dsimp only [Function.comp_apply, id_eq] at hQ_orth htri hdiag hrec ⊢
  have hk₀_val : (c k₀).val = 0 := rfl
  have hcol0 : ∀ i : Fin (t + m), X i k₀ = Q_re X i k₀ * qrR X (c k₀) k₀ := fun i ↦ by
    have h := congr_fun (congr_fun hrec i) k₀
    rw [h, Matrix.mul_apply, Finset.sum_eq_single (c k₀)]
    · rfl
    · intro l _ hl
      have hpos_l : 0 < l.val := Nat.pos_of_ne_zero fun h0 ↦ hl (Fin.ext (h0.trans hk₀_val.symm))
      rw [htri l k₀ (by simpa [k₀] using hpos_l), mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
  set r₀ := qrR X (c k₀) k₀
  have hr₀_pos : 0 < r₀ := by
    have h := hdiag (c k₀)
    have hf_eq : Fin.castLE (Nat.min_le_right (t + m) r) (c k₀) = k₀ := by ext; rfl
    rwa [hf_eq] at h
  have hsum_Q : ∑ i : Fin (t + m), (Q_re X i k₀) ^ 2 = 1 := by
    simpa [Q_re, Matrix.mul_apply, Matrix.one_apply, sq] using
      congr_fun (congr_fun (Matrix.isOrthonormalCols_iff.mp hQ_orth) (c k₀)) (c k₀)
  have hG_tot : G₁ X + G₂ X = r₀ ^ 2 := by
    calc G₁ X + G₂ X
        = ∑ i : Fin (t + m), (X i k₀) ^ 2 :=
          (Fin.sum_univ_add (f := fun i : Fin (t + m) ↦ (X i k₀) ^ 2)).symm
      _ = ∑ i : Fin (t + m), (Q_re X i k₀) ^ 2 * r₀ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hcol0 i]; ring
      _ = r₀ ^ 2 := by rw [← Finset.sum_mul, hsum_Q, one_mul]
  have hG_top : G₁ X = (∑ i ∈ Finset.univ.filter (fun i : Fin (t + m) ↦ i.val < t),
      (Q_re X i k₀) ^ 2) * r₀ ^ 2 := by
    rw [Finset.sum_filter, Fin.sum_univ_add]
    have h1 : (∑ i : Fin t, if (Fin.castAdd m i).val < t then (Q_re X (Fin.castAdd m i) k₀) ^ 2
        else 0) = ∑ i : Fin t, (Q_re X (Fin.castAdd m i) k₀) ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    have h2 : (∑ i : Fin m, if (Fin.natAdd t i).val < t then (Q_re X (Fin.natAdd t i) k₀) ^ 2
        else 0) = 0 := Finset.sum_eq_zero fun i _ ↦ by simp
    rw [h1, h2, add_zero, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hcol0]; ring
  have hquad_e0 : ⟪e₀, (rowSliceTop t (Q_re X)).toEuclideanLin e₀⟫_ℝ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (t + m) ↦ i.val < t), (Q_re X i k₀) ^ 2 := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    change (∑ j : Fin r, (rowSliceTop t (Q_re X) *ᵥ e₀.ofLp) j * e₀.ofLp j) = _
    rw [Finset.sum_eq_single k₀
      (fun j _ hj ↦ by simp [e₀, hj])
      (fun hnot ↦ False.elim (hnot (Finset.mem_univ k₀)))]
    simp [partialGram_def, e₀, Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, sq]
  rw [hquad_e0, hG_tot, hG_top, mul_div_cancel_right₀ _ (pow_ne_zero 2 hr₀_pos.ne')]

/-- **1D Beta projection (`cpreg.tex:1380`)**: for `1 ≤ r ≤ n`, `1 ≤ t < n`, and any deterministic
unit vector `u ∈ ℝ^r`, `u^\top B u` follows `Beta(t / 2, (n - t) / 2)` when
`B ~ matrixBetaMeasure r t (n - t)`. -/
theorem hasLaw_quadForm_matrixBetaMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n r t : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n) (ht : 1 ≤ t) (htn : t < n)
    {B : Ω → Matrix (Fin r) (Fin r) ℝ} (hB : HasLaw B (matrixBetaMeasure r t (n - t)) μ)
    {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) :
    HasLaw (fun ω ↦ ⟪u, (B ω).toEuclideanLin u⟫_ℝ)
      (betaMeasure ((t : ℝ) / 2) (((n - t : ℕ) : ℝ) / 2)) μ := by
  have hm : 1 ≤ n - t := by omega
  have hr_tm : r ≤ t + (n - t) := by omega
  exact hasLaw_comp_map hB (continuous_quadForm u).measurable
    (map_quadForm_matrixBetaMeasure hr hr_tm ht hm hu)

/-- **1D Marchal–Arbel sub-Gaussian tail bound (`cpreg.tex:1384-1386`)**:
`ℙ(|u^\top (B - (t/n) I_r) u| ≥ y) ≤ 2 exp(-n y^2)` for unit `u ∈ ℝ^r` and `0 ≤ y`. -/
theorem measureReal_abs_quadForm_sub_matrixBetaMeasure_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n r t : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (ht : 1 ≤ t) (htn : t < n)
    {B : Ω → Matrix (Fin r) (Fin r) ℝ} (hB : HasLaw B (matrixBetaMeasure r t (n - t)) μ)
    {u : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) {y : ℝ} (hy : 0 ≤ y) :
    μ.real {ω | y ≤ |⟪u, (B ω - ((t : ℝ) / (n : ℝ)) • 1).toEuclideanLin u⟫_ℝ|} ≤
      2 * Real.exp (-(n : ℝ) * y ^ 2) := by
  have hlaw := hasLaw_quadForm_matrixBetaMeasure hr hrn ht htn hB hu
  have ha : (0 : ℝ) < (t : ℝ) / 2 := by positivity
  have hnt : 1 ≤ n - t := by omega
  have hb : (0 : ℝ) < ((n - t : ℕ) : ℝ) / 2 := by positivity
  have htail := hlaw.measureReal_abs_sub_mean_ge_le_of_betaMeasure ha hb hy
  have hab : (t : ℝ) / 2 + ((n - t : ℕ) : ℝ) / 2 = (n : ℝ) / 2 := by
    have hadd : (t : ℝ) + ((n - t : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le htn.le
    linarith
  have hn_pos_nat : 0 < n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos_nat
  have hmean : ((t : ℝ) / 2) / ((t : ℝ) / 2 + ((n - t : ℕ) : ℝ) / 2) = (t : ℝ) / (n : ℝ) := by
    rw [hab]; field_simp [hn_pos.ne']
  have hset : {ω | y ≤ |⟪u, (B ω - ((t : ℝ) / (n : ℝ)) • 1).toEuclideanLin u⟫_ℝ|} =
      {ω | y ≤ |⟪u, (B ω).toEuclideanLin u⟫_ℝ -
        ((t : ℝ) / 2) / ((t : ℝ) / 2 + ((n - t : ℕ) : ℝ) / 2)|} := by
    ext ω
    have hlin : (B ω - ((t : ℝ) / (n : ℝ)) • 1).toEuclideanLin u =
        (B ω).toEuclideanLin u - ((t : ℝ) / (n : ℝ)) • u := by ext i; simp
    change y ≤ |⟪u, (B ω - ((t : ℝ) / (n : ℝ)) • 1).toEuclideanLin u⟫_ℝ| ↔
      y ≤ |⟪u, (B ω).toEuclideanLin u⟫_ℝ - ((t : ℝ) / 2) / ((t : ℝ) / 2 + ((n - t : ℕ) : ℝ) / 2)|
    rw [hmean, hlin, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hu, one_pow,
      mul_one]
  rw [hset]; refine htail.trans ?_; rw [hab]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg y])) zero_le_two

/-- **Polarized Marchal–Arbel sub-Gaussian bilinear tail bound**:
`ℙ(|u^\top (B - (t/n) I_r) v| ≥ y) ≤ 4 exp(-n y^2)` for unit `u, v ∈ ℝ^r` and `0 ≤ y`. -/
theorem measureReal_abs_bilinear_sub_matrixBetaMeasure_ge_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n r t : ℕ}
    (hr : 1 ≤ r) (hrn : r ≤ n) (ht : 1 ≤ t) (htn : t < n)
    {B : Ω → Matrix (Fin r) (Fin r) ℝ} (hB : HasLaw B (matrixBetaMeasure r t (n - t)) μ)
    {u v : EuclideanSpace ℝ (Fin r)} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {y : ℝ} (hy : 0 ≤ y) :
    μ.real {ω | y ≤ |⟪u, (B ω - ((t : ℝ) / (n : ℝ)) • 1).toEuclideanLin v⟫_ℝ|} ≤
      4 * Real.exp (-(n : ℝ) * y ^ 2) := by
  classical
  have : IsProbabilityMeasure μ := hB.isProbabilityMeasure
  let normVec : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) :=
    fun z ↦ if z = 0 then u else ‖z‖⁻¹ • z
  have hunit_scale : ∀ z : EuclideanSpace ℝ (Fin r), ‖normVec z‖ = 1 ∧
      ∀ M : Matrix (Fin r) (Fin r) ℝ,
        ⟪z, M.toEuclideanLin z⟫_ℝ = ‖z‖ ^ 2 * ⟪normVec z, M.toEuclideanLin (normVec z)⟫_ℝ :=
    fun z ↦ by
      dsimp only [normVec]; split_ifs with h0
      · exact ⟨hu, fun M ↦ by simp [h0]⟩
      · have hn0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr h0
        refine ⟨by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hn0],
          fun M ↦ ?_⟩
        rw [map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial]
        field_simp [hn0]
  let w_pos := normVec (u + v)
  let w_neg := normVec (u - v)
  have hpara : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℝ u v; nlinarith [hu, hv]
  let D : Ω → Matrix (Fin r) (Fin r) ℝ := fun ω ↦ B ω - ((t : ℝ) / (n : ℝ)) • 1
  have hsym_ae : ∀ᵐ ω ∂μ, (B ω)ᵀ = B ω := by
    have hclosed : IsClosed {M : Matrix (Fin r) (Fin r) ℝ | Mᵀ = M} :=
      isClosed_eq continuous_id.matrix_transpose continuous_id
    refine (ae_map_iff (p := fun M : Matrix (Fin r) (Fin r) ℝ ↦ Mᵀ = M)
      hB.aemeasurable hclosed.measurableSet).mp ?_
    rw [hB.map_eq]; exact ae_transpose_eq_matrixBetaMeasure r t (n - t)
  let E_pos : Set Ω := {ω | y ≤ |⟪w_pos, (D ω).toEuclideanLin w_pos⟫_ℝ|}
  let E_neg : Set Ω := {ω | y ≤ |⟪w_neg, (D ω).toEuclideanLin w_neg⟫_ℝ|}
  let N_bad : Set Ω := {ω | (B ω)ᵀ ≠ B ω}
  have hN_zero : μ N_bad = 0 := by rwa [ae_iff] at hsym_ae
  have hsub : {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|} ⊆ (E_pos ∪ E_neg) ∪ N_bad := by
    intro ω hω; by_cases hsym : (B ω)ᵀ = B ω
    · left
      have hDsym : (D ω)ᵀ = D ω := by simp [D, hsym]
      have hlin_sym : ∀ a b : EuclideanSpace ℝ (Fin r),
          ⟪a, (D ω).toEuclideanLin b⟫_ℝ = ⟪b, (D ω).toEuclideanLin a⟫_ℝ := fun a b ↦ by
        have hconj : (D ω)ᴴ = D ω := by
          rw [Matrix.conjTranspose_eq_transpose_of_trivial, hDsym]
        rw [real_inner_comm, ← LinearMap.adjoint_inner_left,
          ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hconj]
      have hpol : ⟪u + v, (D ω).toEuclideanLin (u + v)⟫_ℝ -
          ⟪u - v, (D ω).toEuclideanLin (u - v)⟫_ℝ = 4 * ⟪u, (D ω).toEuclideanLin v⟫_ℝ := by
        simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, hlin_sym v u]; ring
      let q_p := |⟪w_pos, (D ω).toEuclideanLin w_pos⟫_ℝ|
      let q_m := |⟪w_neg, (D ω).toEuclideanLin w_neg⟫_ℝ|
      have h4 : 4 * y ≤ 4 * max q_p q_m := by
        calc 4 * y ≤ 4 * |⟪u, (D ω).toEuclideanLin v⟫_ℝ| := by
              have : y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ| := hω; linarith
          _ = |‖u + v‖ ^ 2 * ⟪w_pos, (D ω).toEuclideanLin w_pos⟫_ℝ -
                ‖u - v‖ ^ 2 * ⟪w_neg, (D ω).toEuclideanLin w_neg⟫_ℝ| := by
              rw [← abs_of_pos (by norm_num : (0 : ℝ) < 4), ← abs_mul, ← hpol,
                (hunit_scale (u + v)).2 (D ω), (hunit_scale (u - v)).2 (D ω)]
          _ ≤ ‖u + v‖ ^ 2 * q_p + ‖u - v‖ ^ 2 * q_m := by
              refine (abs_sub _ _).trans (le_of_eq ?_)
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖u + v‖),
                abs_of_nonneg (sq_nonneg ‖u - v‖)]
          _ ≤ 4 * max q_p q_m := by
              rw [← hpara, add_mul]
              exact add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sq_nonneg _))
                (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
      have hy_max : y ≤ max q_p q_m := by linarith [h4]
      exact le_max_iff.mp hy_max
    · exact Or.inr hsym
  have hN_real : μ.real N_bad = 0 := by simp [Measure.real, hN_zero]
  calc μ.real {ω | y ≤ |⟪u, (D ω).toEuclideanLin v⟫_ℝ|}
      ≤ μ.real (E_pos ∪ E_neg) + μ.real N_bad :=
        (measureReal_mono hsub).trans (measureReal_union_le _ _)
    _ ≤ (μ.real E_pos + μ.real E_neg) + 0 :=
        add_le_add (measureReal_union_le E_pos E_neg) (le_of_eq hN_real)
    _ ≤ 2 * Real.exp (-(n : ℝ) * y ^ 2) + 2 * Real.exp (-(n : ℝ) * y ^ 2) := by
        rw [add_zero]
        exact add_le_add (measureReal_abs_quadForm_sub_matrixBetaMeasure_ge_le hr hrn ht htn hB
            (hunit_scale (u + v)).1 hy)
          (measureReal_abs_quadForm_sub_matrixBetaMeasure_ge_le hr hrn ht htn hB
            (hunit_scale (u - v)).1 hy)
    _ = 4 * Real.exp (-(n : ℝ) * y ^ 2) := by ring

/-! ### 3. Covariance-Invariant Matrix-Variate Beta Law (Corollary 8) -/

private theorem map_twisted_prod {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (ν₁ : Measure α) [IsProbabilityMeasure ν₁]
    (ν₂ : Measure β) [IsProbabilityMeasure ν₂]
    {f : α → β → α} (hf_meas : Measurable (fun p : α × β ↦ f p.1 p.2))
    (hf_mp : ∀ b : β, MeasurePreserving (fun a ↦ f a b) ν₁ ν₁)
    {h : β → γ} (hh_meas : Measurable h) :
    (ν₁.prod ν₂).map (fun p : α × β ↦ (f p.1 p.2, h p.2)) = ν₁.prod (ν₂.map h) := by
  let oneFn : α × γ → ℝ≥0∞ := 1
  have hgh : Measurable (fun p : α × β ↦ (f p.1 p.2, h p.2)) :=
    hf_meas.prodMk (hh_meas.comp measurable_snd)
  ext W hW
  rw [Measure.map_apply hgh hW, ← lintegral_indicator_one (hgh hW),
    lintegral_prod_symm _ (measurable_one.indicator (hgh hW)).aemeasurable]
  have hinner : ∀ b : β,
      (∫⁻ a, ((fun p : α × β ↦ (f p.1 p.2, h p.2)) ⁻¹' W).indicator 1 (a, b) ∂ν₁) =
        ∫⁻ a, W.indicator oneFn (a, h b) ∂ν₁ := fun b ↦ by
    calc ∫⁻ a, ((fun p : α × β ↦ (f p.1 p.2, h p.2)) ⁻¹' W).indicator 1 (a, b) ∂ν₁
        = ∫⁻ a, (fun a' ↦ W.indicator oneFn (a', h b)) (f a b) ∂ν₁ := rfl
      _ = ∫⁻ a, W.indicator oneFn (a, h b) ∂ν₁.map (fun a ↦ f a b) :=
          (lintegral_map ((measurable_one.indicator hW).comp
            (measurable_id.prodMk measurable_const)) (hf_mp b).measurable).symm
      _ = ∫⁻ a, W.indicator oneFn (a, h b) ∂ν₁ := by rw [(hf_mp b).map_eq]
  rw [lintegral_congr hinner]
  calc ∫⁻ b, ∫⁻ a, W.indicator oneFn (a, h b) ∂ν₁ ∂ν₂
      = ∫⁻ b, (fun c ↦ ∫⁻ a, W.indicator oneFn (a, c) ∂ν₁) (h b) ∂ν₂ := rfl
    _ = ∫⁻ c, ∫⁻ a, W.indicator oneFn (a, c) ∂ν₁ ∂ν₂.map h :=
        (lintegral_map (measurable_one.indicator hW).lintegral_prod_left' hh_meas).symm
    _ = (ν₁.prod (ν₂.map h)) W := by
        rw [← lintegral_prod_symm _ (measurable_one.indicator hW).aemeasurable,
          lintegral_indicator_one hW]

private theorem cfcSqrt_posDef_props {p : ℕ} {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef) :
    (CFC.sqrt Cov)ᵀ = CFC.sqrt Cov ∧ CFC.sqrt Cov * CFC.sqrt Cov = Cov ∧
      CFC.sqrt Cov * (CFC.sqrt Cov)⁻¹ = 1 ∧ (CFC.sqrt Cov)⁻¹ * CFC.sqrt Cov = 1 := by
  let M : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt Cov
  have hM_sym : Mᵀ = M := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Cov)).isHermitian.eq
  have hMM : M * M = Cov := CFC.sqrt_mul_sqrt_self Cov hCov.posSemidef.nonneg
  have hM_det : M.det ≠ 0 := fun h0 ↦ by
    have hd := hCov.det_pos
    rw [← hMM, Matrix.det_mul, h0, zero_mul] at hd; exact lt_irrefl 0 hd
  exact ⟨hM_sym, hMM, Matrix.mul_nonsing_inv M hM_det.isUnit,
    Matrix.nonsing_inv_mul M hM_det.isUnit⟩

private theorem whiten_matrixNormalMeasure {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ) :
    ∃ M : Matrix (Fin p) (Fin p) ℝ,
      Mᵀ = M ∧ M * M⁻¹ = 1 ∧ M⁻¹ * M = 1 ∧ (∀ ω, X ω = (X ω * M⁻¹) * M) ∧
        HasLaw (fun ω ↦ X ω * M⁻¹) (stdGaussianMatrix n p) μ := by
  let M : Matrix (Fin p) (Fin p) ℝ := CFC.sqrt Cov
  obtain ⟨hM_sym, hMM, hM_inv_r, hM_inv_l⟩ := cfcSqrt_posDef_props hCov
  have hMinv_sym : (M⁻¹)ᵀ = M⁻¹ := by rw [Matrix.transpose_nonsing_inv, hM_sym]
  refine ⟨M, hM_sym, hM_inv_r, hM_inv_l,
    fun ω ↦ by rw [Matrix.mul_assoc, hM_inv_l, Matrix.mul_one],
    hasLaw_comp_map hX (measurable_matrix_mul_const M⁻¹) ?_⟩
  have hfn : (fun A : Matrix (Fin n) (Fin p) ℝ ↦ A * M⁻¹) =
      fun A ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * A * M⁻¹ + 0 := by funext A; simp
  have hcov : (M⁻¹)ᵀ * Cov * M⁻¹ = 1 := by
    rw [hMinv_sym, ← hMM]
    calc M⁻¹ * (M * M) * M⁻¹ = (M⁻¹ * M) * (M * M⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hM_inv_l, hM_inv_r, Matrix.mul_one]
  rw [hfn, map_mul_mul_add_matrixNormalMeasure 0
    Matrix.PosSemidef.one hCov.posSemidef 1 M⁻¹ 0]
  simp [hcov, stdGaussianMatrix_def]

/-- Master covariance-invariant matrix-variate Beta theorem under an almost-sure right-whitening
condition `φ(S) S φ(S)^\top = 1`. -/
theorem hasLaw_and_indepFun_generalizedMatrixBeta_of_ae
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p t : ℕ} (htn : t ≤ n)
    {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef) {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ)
    {φ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin (min n p)) (Fin p) ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ᵐ ω ∂μ, φ ((X ω)ᵀ * X ω) * ((X ω)ᵀ * X ω) * (φ ((X ω)ᵀ * X ω))ᵀ = 1) :
    HasLaw (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
        (matrixBetaMeasure (min n p) t (n - t)) μ ∧
      IndepFun (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
        (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  classical
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  obtain ⟨M, hM_sym, _, _, hXY, hY_law⟩ := whiten_matrixNormalMeasure hCov hX
  let Y := fun ω ↦ X ω * M⁻¹
  let φ_tilde := fun S_t : Matrix (Fin p) (Fin p) ℝ ↦ φ (M * S_t * M) * M
  have hφt_meas : Measurable φ_tilde := (measurable_matrix_mul_const M).comp
      (hφ_meas.comp (((continuous_const.matrix_mul continuous_id).matrix_mul
        continuous_const).measurable))
  let B := fun ω ↦ rowSliceTop t (qrQ (Y ω))
  let R := fun ω ↦ qrR (Y ω)
  have hB_law : HasLaw B (matrixBetaMeasure (min n p) t (n - t)) μ :=
    hasLaw_rowSliceTop_qrQ_stdGaussianMatrix htn hY_law
  have hBR_indep : IndepFun B R μ := (indepFun_qrQ_qrR_stdGaussianMatrix hY_law).comp
      (measurable_rowSliceTop n (min n p) t) measurable_id
  let orthSet := (Matrix.orthogonalGroup (Fin (min n p)) ℝ :
    Set (Matrix (Fin (min n p)) (Fin (min n p)) ℝ))
  let toOrth : Matrix (Fin (min n p)) (Fin (min n p)) ℝ →
      Matrix.orthogonalGroup (Fin (min n p)) ℝ := fun K ↦ if h : K ∈ orthSet then ⟨K, h⟩ else 1
  have htoOrth_meas : Measurable toOrth := measurable_dite_subtype isClosed_unitary.measurableSet 1
  let V := fun R₀ : Matrix (Fin (min n p)) (Fin p) ℝ ↦ toOrth (R₀ * (φ_tilde (R₀ᵀ * R₀))ᵀ)
  have hV_meas : Measurable V := by
    have hgram_R : Measurable (fun R₀ : Matrix (Fin (min n p)) (Fin p) ℝ ↦ R₀ᵀ * R₀) :=
      measurable_matrix_mul.comp ((measurable_matrix_transpose (min n p) p).prodMk measurable_id)
    exact htoOrth_meas.comp (measurable_matrix_mul.comp (measurable_id.prodMk
        ((measurable_matrix_transpose (min n p) p).comp (hφt_meas.comp hgram_R))))
  let νR := μ.map R
  have hR_meas : AEMeasurable R μ := (measurable_qrR n p).comp_aemeasurable hY_law.aemeasurable
  have : IsProbabilityMeasure νR := isProb_map hR_meas
  have hBR_map : μ.map (fun ω ↦ (B ω, R ω)) =
      (matrixBetaMeasure (min n p) t (n - t)).prod νR := by
    have h := (indepFun_iff_map_prod_eq_prod_map_map hB_law.aemeasurable hR_meas).mp hBR_indep
    rwa [hB_law.map_eq] at h
  let f_act := fun (B₀ : Matrix (Fin (min n p)) (Fin (min n p)) ℝ)
      (R₀ : Matrix (Fin (min n p)) (Fin p) ℝ) ↦ (V R₀).1ᵀ * B₀ * (V R₀).1
  have hf_meas : Measurable (fun q : Matrix (Fin (min n p)) (Fin (min n p)) ℝ ×
      Matrix (Fin (min n p)) (Fin p) ℝ ↦ f_act q.1 q.2) := by
    have hVR : Measurable (fun q : Matrix (Fin (min n p)) (Fin (min n p)) ℝ ×
        Matrix (Fin (min n p)) (Fin p) ℝ ↦ (V q.2).1) :=
      measurable_subtype_coe.comp (hV_meas.comp measurable_snd)
    exact measurable_matrix_mul.comp ((measurable_matrix_mul.comp
        (((measurable_matrix_transpose (min n p) (min n p)).comp hVR).prodMk
          measurable_fst)).prodMk hVR)
  let h_gram := fun R₀ : Matrix (Fin (min n p)) (Fin p) ℝ ↦ M * (R₀ᵀ * R₀) * M
  have hh_meas : Measurable h_gram := ((continuous_const.matrix_mul
      (continuous_id.matrix_transpose.matrix_mul continuous_id)).matrix_mul
      continuous_const).measurable
  have htwist := map_twisted_prod (matrixBetaMeasure (min n p) t (n - t)) νR hf_meas
    (fun R₀ ↦ measurePreserving_conj_matrixBetaMeasure (min n p) t (n - t) (V R₀)) hh_meas
  let U_surr := fun ω ↦ f_act (B ω) (R ω)
  let S_surr := fun ω ↦ h_gram (R ω)
  have hfg_meas : Measurable (fun q : Matrix (Fin (min n p)) (Fin (min n p)) ℝ ×
      Matrix (Fin (min n p)) (Fin p) ℝ ↦ (f_act q.1 q.2, h_gram q.2)) :=
    hf_meas.prodMk (hh_meas.comp measurable_snd)
  have hUS_map : μ.map (fun ω ↦ (U_surr ω, S_surr ω)) =
      (matrixBetaMeasure (min n p) t (n - t)).prod (νR.map h_gram) := by
    change μ.map ((fun q ↦ (f_act q.1 q.2, h_gram q.2)) ∘ fun ω ↦ (B ω, R ω)) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hfg_meas.aemeasurable
      (hB_law.aemeasurable.prodMk hR_meas), hBR_map, htwist]
  have : IsProbabilityMeasure (νR.map h_gram) := isProb_map hh_meas.aemeasurable
  obtain ⟨hU_surr_law, hUS_indep⟩ := hasLaw_and_indepFun_of_map_prod
    (hf_meas.comp_aemeasurable (hB_law.aemeasurable.prodMk hR_meas))
    (hh_meas.comp_aemeasurable hR_meas) hUS_map
  have hae_eq : ∀ᵐ ω ∂μ, φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ = U_surr ω ∧
        (X ω)ᵀ * X ω = S_surr ω := by
    refine (hφ.and ((ae_qr_exists_unique hY_law).and
      (ae_qrRRightInv_spec t hY_law))).mono fun ω ⟨hφ_ω, hqr_ω, hpinv_ω⟩ ↦ ?_
    obtain ⟨hQ_ω, _, _, _, hrec_Y, _⟩ := hqr_ω
    obtain ⟨_, _, hpgram_Y⟩ := hpinv_ω
    have hSX : (X ω)ᵀ * X ω = M * ((R ω)ᵀ * R ω) * M := by
      rw [hXY ω, Matrix.transpose_mul, hM_sym]
      calc M * (Y ω)ᵀ * (Y ω * M) = M * ((Y ω)ᵀ * Y ω) * M := by simp [Matrix.mul_assoc]
        _ = M * ((R ω)ᵀ * R ω) * M := by
          dsimp only [Y, R]; conv_lhs => rw [hrec_Y, hQ_ω.transpose_mul_self_mul]
    have hpgram_X : partialGram (X ω) 0 t = M * ((R ω)ᵀ * B ω * R ω) * M := by
      rw [hXY ω, partialGram_mul_right, hM_sym]; dsimp only [Y, B, R]; rw [hpgram_Y]
    let K := R ω * (φ_tilde ((R ω)ᵀ * R ω))ᵀ
    have hK_eq : K = R ω * M * (φ ((X ω)ᵀ * X ω))ᵀ := by
      dsimp only [K, φ_tilde]; rw [← hSX]; simp [hM_sym, Matrix.mul_assoc]
    have hKtK : Kᵀ * K = 1 := by
      rw [hK_eq, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_mul, hM_sym]
      calc φ ((X ω)ᵀ * X ω) * (M * (R ω)ᵀ) * (R ω * M * (φ ((X ω)ᵀ * X ω))ᵀ)
          = φ ((X ω)ᵀ * X ω) * (M * ((R ω)ᵀ * R ω) * M) * (φ ((X ω)ᵀ * X ω))ᵀ := by
              simp [Matrix.mul_assoc]
        _ = 1 := by rw [← hSX, hφ_ω]
    have hK_orth : K ∈ orthSet :=
      mem_orthogonalGroup_of_mul_transpose_self (mul_eq_one_comm.mp hKtK)
    have hVR_coe : (V (R ω)).1 = K := by simp [V, toOrth, K, hK_orth]
    refine ⟨?_, hSX⟩
    dsimp only [U_surr, f_act]; rw [hVR_coe, hK_eq, hpgram_X]; simp [hM_sym, Matrix.mul_assoc]
  exact ⟨hU_surr_law.congr (hae_eq.mono fun _ h ↦ h.1),
    hUS_indep.congr (hae_eq.mono fun _ h ↦ h.1.symm) (hae_eq.mono fun _ h ↦ h.2.symm)⟩

private theorem ae_posSemidef_and_rank_gram {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p : ℕ} {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ) :
    ∀ᵐ ω ∂μ, ((X ω)ᵀ * X ω).PosSemidef ∧ ((X ω)ᵀ * X ω).rank = min n p := by
  obtain ⟨M, _, hM_inv_r, _, hXY, hY_law⟩ := whiten_matrixNormalMeasure hCov hX
  let Y : Ω → Matrix (Fin n) (Fin p) ℝ := fun ω ↦ X ω * M⁻¹
  refine ((ae_qr_exists_unique hY_law).and (ae_qrRRightInv_spec 0 hY_law)).mono
    fun ω ⟨hqr, hpinv⟩ ↦ ?_
  obtain ⟨hQ, _, _, _, hrec_Y, _⟩ := hqr
  refine ⟨by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self (X ω), ?_⟩
  have hrank_gram : ((X ω)ᵀ * X ω).rank = (X ω).rank := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self (X ω)
  rw [hrank_gram]
  have hle : (X ω).rank ≤ min n p := Nat.le_min.mpr ⟨by simpa using (X ω).rank_le_card_height,
      by simpa using (X ω).rank_le_card_width⟩
  have hfactor : (qrQ (Y ω))ᵀ * X ω * (M⁻¹ * qrRRightInv (Y ω)) = 1 := by
    conv_lhs => enter [1, 2]; rw [hXY ω, hrec_Y]
    dsimp only [Y]
    calc (qrQ (X ω * M⁻¹))ᵀ * (qrQ (X ω * M⁻¹) * qrR (X ω * M⁻¹) * M) *
          (M⁻¹ * qrRRightInv (X ω * M⁻¹))
        = ((qrQ (X ω * M⁻¹))ᵀ * qrQ (X ω * M⁻¹)) * qrR (X ω * M⁻¹) * (M * M⁻¹) *
            qrRRightInv (X ω * M⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.isOrthonormalCols_iff.mp hQ, hM_inv_r, Matrix.one_mul, Matrix.mul_one, hpinv.1]
  have hge : min n p ≤ (X ω).rank := by
    have h1 : (1 : Matrix (Fin (min n p)) (Fin (min n p)) ℝ).rank = min n p := by simp
    rw [← h1, ← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle hge

/-- **Corollary 8(a) (`\label{cor:generalise-betap}`, `cpreg.tex:1256-1261`)**: law of
`φ(S) S_1 φ(S)^\top` under `x_i ~ N_p(0, Cov)`. -/
theorem hasLaw_generalizedMatrixBeta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t : ℕ} (htn : t ≤ n) {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ)
    {φ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin (min n p)) (Fin p) ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → S.rank = min n p → φ S * S * (φ S)ᵀ = 1) :
    HasLaw (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
      (matrixBetaMeasure (min n p) t (n - t)) μ :=
  (hasLaw_and_indepFun_generalizedMatrixBeta_of_ae htn hCov hX hφ_meas
    ((ae_posSemidef_and_rank_gram hCov hX).mono fun _ h ↦ hφ _ h.1 h.2)).1

/-- **Corollary 8(b) (`\label{cor:generalise-betap}`, `cpreg.tex:1256-1261`)**: independence of
`φ(S) S_1 φ(S)^\top` and `S = X^\top X`. -/
theorem indepFun_generalizedMatrixBeta {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t : ℕ} (htn : t ≤ n) {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ)
    {φ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin (min n p)) (Fin p) ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → S.rank = min n p → φ S * S * (φ S)ᵀ = 1) :
    IndepFun (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
      (fun ω ↦ (X ω)ᵀ * X ω) μ :=
  (hasLaw_and_indepFun_generalizedMatrixBeta_of_ae htn hCov hX hφ_meas
    ((ae_posSemidef_and_rank_gram hCov hX).mono fun _ h ↦ hφ _ h.1 h.2)).2

/-- Transposed convention of Corollary 8 (`ψ : ℝ^{p×p} → ℝ^{p×r}` with `ψ(S)^\top S ψ(S) = I_r` as
in `cpreg.tex:1273-1274`): law of `ψ(S)^\top S_1 ψ(S)`. -/
theorem hasLaw_generalizedMatrixBeta_transpose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t : ℕ} (htn : t ≤ n) {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ)
    {ψ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin (min n p)) ℝ} (hψ_meas : Measurable ψ)
    (hψ : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → S.rank = min n p → (ψ S)ᵀ * S * ψ S = 1) :
    HasLaw (fun ω ↦ (ψ ((X ω)ᵀ * X ω))ᵀ * partialGram (X ω) 0 t * ψ ((X ω)ᵀ * X ω))
      (matrixBetaMeasure (min n p) t (n - t)) μ := by
  have hφ_meas : Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦ (ψ S)ᵀ) :=
    (measurable_matrix_transpose p (min n p)).comp hψ_meas
  exact (hasLaw_generalizedMatrixBeta htn hCov hX hφ_meas fun S hpsd hrk ↦ by
    rw [Matrix.transpose_transpose]; exact hψ S hpsd hrk).congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [Matrix.transpose_transpose])

/-- Transposed convention of Corollary 8 (`ψ : ℝ^{p×p} → ℝ^{p×r}`): independence of
`ψ(S)^\top S_1 ψ(S)` and `S = X^\top X`. -/
theorem indepFun_generalizedMatrixBeta_transpose {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t : ℕ} (htn : t ≤ n) {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ)
    {ψ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin p) (Fin (min n p)) ℝ} (hψ_meas : Measurable ψ)
    (hψ : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → S.rank = min n p → (ψ S)ᵀ * S * ψ S = 1) :
    IndepFun (fun ω ↦ (ψ ((X ω)ᵀ * X ω))ᵀ * partialGram (X ω) 0 t * ψ ((X ω)ᵀ * X ω))
      (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  have hφ_meas : Measurable (fun S : Matrix (Fin p) (Fin p) ℝ ↦ (ψ S)ᵀ) :=
    (measurable_matrix_transpose p (min n p)).comp hψ_meas
  exact (indepFun_generalizedMatrixBeta htn hCov hX hφ_meas fun S hpsd hrk ↦ by
    rw [Matrix.transpose_transpose]; exact hψ S hpsd hrk).congr
    (Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [Matrix.transpose_transpose])
    Filter.EventuallyEq.rfl

/-- Explicit `X = X₀ * CFC.sqrt Cov` specialization of Corollary 8 under
`HasLaw X₀ (stdGaussianMatrix n p) μ`. -/
theorem hasLaw_and_indepFun_generalizedMatrixBeta_mul_sqrt
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {n p t : ℕ} (htn : t ≤ n)
    {Cov : Matrix (Fin p) (Fin p) ℝ} (hCov : Cov.PosDef)
    {X₀ : Ω → Matrix (Fin n) (Fin p) ℝ} (hX₀ : HasLaw X₀ (stdGaussianMatrix n p) μ)
    {φ : Matrix (Fin p) (Fin p) ℝ → Matrix (Fin (min n p)) (Fin p) ℝ} (hφ_meas : Measurable φ)
    (hφ : ∀ S : Matrix (Fin p) (Fin p) ℝ, S.PosSemidef → S.rank = min n p → φ S * S * (φ S)ᵀ = 1) :
    let X := fun ω ↦ X₀ ω * CFC.sqrt Cov
    HasLaw (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
        (matrixBetaMeasure (min n p) t (n - t)) μ ∧
      IndepFun (fun ω ↦ φ ((X ω)ᵀ * X ω) * partialGram (X ω) 0 t * (φ ((X ω)ᵀ * X ω))ᵀ)
        (fun ω ↦ (X ω)ᵀ * X ω) μ := by
  let M := CFC.sqrt Cov
  obtain ⟨hM_sym, hMM, _, _⟩ := cfcSqrt_posDef_props hCov
  have hMMt : Mᵀ * M = Cov := by dsimp [M]; rw [hM_sym, hMM]
  have hX_law : HasLaw (fun ω ↦ X₀ ω * M)
      (matrixNormalMeasure 0 (1 : Matrix (Fin n) (Fin n) ℝ) Cov) μ :=
    hasLaw_comp_map hX₀ (measurable_matrix_mul_const M)
      (by
        have hfn : (fun A : Matrix (Fin n) (Fin p) ℝ ↦ A * M) =
            fun A ↦ (1 : Matrix (Fin n) (Fin n) ℝ) * A * M + 0 := by funext A; simp
        rw [stdGaussianMatrix_def, hfn, map_mul_mul_add_matrixNormalMeasure 0
            Matrix.PosSemidef.one Matrix.PosSemidef.one 1 M 0]
        simp [hMMt])
  exact ⟨hasLaw_generalizedMatrixBeta htn hCov hX_law hφ_meas hφ,
    indepFun_generalizedMatrixBeta htn hCov hX_law hφ_meas hφ⟩

end Papers.arxiv_2208_06326

end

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
public import Papers.arxiv_2208_06326.GeneralizedMatrixBeta

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Beta.Basic

/-!
# Sketched Gram Matrix Expectations and Partial-Gram Bilinear Tail Bounds

Formalization of Lemma 9 (`\label{Lemma:WtWz}`, `cpreg.tex:1292-1348`) and Lemma 10
(`\label{lem:S0t-S0z}`, `cpreg.tex:1351-1387`, `871-877`) of Gao and Wang (`arXiv:2208.06326v2`).
-/

public section
noncomputable section
namespace Papers.arxiv_2208_06326

open Filter MeasureTheory Metric ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology InnerProductSpace BigOperators Matrix Matrix.Norms.L2Operator

/-! ### 1. Deterministic Sketched Gram Product Identities (Lemma 9, Part 1) -/

/-- **Lemma 9 (`\label{Lemma:WtWz}`, deterministic identity for `t ≤ z`, `cpreg.tex:1296-1297`)**:
`W_t^\top W_z = 4 S_{0,t} S_{0,n}⁻¹ S_{z,n}` for complementary sketch `A` and `t ≤ z ≤ n`. -/
theorem sketchedDesign_transpose_mul_of_le {n p t z : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {A : Matrix (Fin n) (Fin (n - p)) ℝ}
    (hA : IsComplementarySketch X A) (hpos : (Xᵀ * X).PosDef) (htz : t ≤ z) (hzn : z ≤ n) :
    (sketchedDesign A X t)ᵀ * sketchedDesign A X z =
      (4 : ℝ) • (partialGram X 0 t * (partialGram X 0 n)⁻¹ * partialGram X z n) := by
  have hAX : Aᵀ * X = 0 := (isComplementarySketch_iff.mp hA).2
  let D : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ Matrix.diagonal fun i ↦ if i.val < k then 1 else 0
  have hpG : ∀ k, Xᵀ * D k * X = partialGram X 0 k := fun k ↦ by
    ext j₁ j₂; rw [Matrix.mul_assoc, Matrix.mul_apply, partialGram_def]
    simp only [D, Matrix.sum_apply, Matrix.vecMulVec_apply, Finset.sum_filter, Nat.zero_le,
      true_and, Matrix.transpose_apply, Matrix.diagonal_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  have hWt : sketchedDesign A X t = (2 : ℝ) • (Aᵀ * D t * X) := by
    rw [sketchedDesign_def, show signFlipDiag n t = (2 : ℝ) • D t - 1 by
      ext i j; simp only [signFlipDiag_def, D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> norm_num]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAX]
  let D₂ : Matrix (Fin n) (Fin n) ℝ := 1 - D z
  have hWz : sketchedDesign A X z = -((2 : ℝ) • (Aᵀ * D₂ * X)) := by
    rw [sketchedDesign_def, show signFlipDiag n z = 1 - (2 : ℝ) • D₂ by
      ext i j; simp only [signFlipDiag_def, D₂, D, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul]; split_ifs <;> norm_num]
    simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hAX]
  have hD₁₂ : D t * D₂ = 0 := by
    ext i j; dsimp only [D₂]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      by_cases hit : i.val < t
      · simp [D, hit, hit.trans_le htz]
      · simp [D, hit]
    · simp [D, hij]
  have hpGz : Xᵀ * D₂ * X = partialGram X z n := by
    dsimp only [D₂]; rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hpG z,
      ← partialGram_zero_full]
    exact (eq_sub_of_add_eq' (partialGram_add X (Nat.zero_le z) hzn)).symm
  rw [hWt, hWz, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.diagonal_transpose, Matrix.transpose_transpose]
  calc ((2 : ℝ) • (Xᵀ * (D t * A))) * -((2 : ℝ) • (Aᵀ * D₂ * X))
      = -((4 : ℝ) • (Xᵀ * D t * (A * Aᵀ) * D₂ * X)) := by
        simp [Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; norm_num
    _ = -((4 : ℝ) • (Xᵀ * (D t * D₂) * X -
          (Xᵀ * D t * X) * (partialGram X 0 n)⁻¹ * (Xᵀ * D₂ * X))) := by
        rw [hA.mul_transpose_eq_one_sub hpos, partialGram_zero_full]
        simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = _ := by rw [hD₁₂, hpG t, hpGz]; simp

/-- **Lemma 9 (`\label{Lemma:WtWz}`, transposed identity for `z ≤ t`, `cpreg.tex:1296-1297`)**:
for `z ≤ t ≤ n`, `W_t^\top W_z = 4 S_{t,n} S_{0,n}⁻¹ S_{0,z}`. -/
theorem sketchedDesign_transpose_mul_of_ge {n p t z : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {A : Matrix (Fin n) (Fin (n - p)) ℝ}
    (hA : IsComplementarySketch X A) (hpos : (Xᵀ * X).PosDef) (hzt : z ≤ t) (htn : t ≤ n) :
    (sketchedDesign A X t)ᵀ * sketchedDesign A X z =
      (4 : ℝ) • (partialGram X t n * (partialGram X 0 n)⁻¹ * partialGram X 0 z) := by
  simpa [Matrix.transpose_mul, Matrix.transpose_smul, Matrix.transpose_nonsing_inv,
    partialGram_transpose, Matrix.mul_assoc] using
    congrArg Matrix.transpose (sketchedDesign_transpose_mul_of_le hA hpos hzt htn)

/-! ### 2. Expectation of `W_t^\top W_z` and Exact Closed Form of `η(n, p)` (Lemma 9, Part 2) -/

private def permMat {d : ℕ} (σ : Equiv.Perm (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 : Matrix (Fin d) (Fin d) ℝ).submatrix σ id

private theorem permMat_orth {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    (permMat σ)ᵀ * permMat σ = 1 ∧ permMat σ * (permMat σ)ᵀ = 1 := by
  have h1 : (permMat σ)ᵀ * permMat σ = 1 := by
    ext r s; simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply,
      id_eq, Matrix.one_apply]; rw [← Equiv.sum_comp σ.symm]; simp [eq_comm]
  exact ⟨h1, mul_eq_one_comm.mp h1⟩

private theorem permMat_conj_apply {d : ℕ} (σ : Equiv.Perm (Fin d))
    (M : Matrix (Fin d) (Fin d) ℝ) (a b : Fin d) :
    ((permMat σ)ᵀ * M * permMat σ) a b = M (σ.symm a) (σ.symm b) := by
  simp only [permMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply]; rw [← Equiv.sum_comp σ.symm]
  simp only [Equiv.apply_symm_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]; rw [← Equiv.sum_comp σ.symm]; simp

private theorem card_filter_lt_and_ge {n k : ℕ} (hkn : k ≤ n) :
    (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k ∧
      (Finset.univ.filter fun i : Fin n ↦ k ≤ i.val).card = n - k := by
  have hlt : (Finset.univ.filter fun i : Fin n ↦ i.val < k).card = k := by
    have heq : (Finset.univ.filter fun i : Fin n ↦ i.val < k) =
        Finset.map ⟨Fin.castLE hkn, Fin.castLE_injective hkn⟩ Finset.univ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, by ext; rfl⟩,
        fun ⟨j, hj⟩ ↦ by rw [← hj]; exact j.isLt⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  refine ⟨hlt, Nat.eq_sub_of_add_eq' ?_⟩
  have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (p := fun i : Fin n ↦ i.val < k)
  rw [hlt, Finset.card_univ, Fintype.card_fin] at hsum
  simpa [not_lt] using hsum

private theorem sum_integrable_and_integral {Ω ι E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (s : Finset ι) {f : ι → Ω → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ ∧
      ∫ ω, ∑ i ∈ s, f i ω ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    obtain ⟨ht_int, ht_eq⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hEq : (fun ω ↦ ∑ i ∈ insert a t, f i ω) = fun ω ↦ f a ω + ∑ i ∈ t, f i ω :=
      funext fun _ ↦ Finset.sum_insert ha
    have ha_int := hf a (Finset.mem_insert_self a t)
    exact ⟨hEq ▸ ha_int.add ht_int,
      by rw [hEq, integral_add ha_int ht_int, ht_eq, Finset.sum_insert ha]⟩

private theorem integral_comp_mp_eq {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ω → α} (hmp : MeasurePreserving φ μ ν) {f : α → E} (hf : AEStronglyMeasurable f ν) :
    ∫ ω, f (φ ω) ∂μ = ∫ y, f y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable (hmp.map_eq ▸ hf)]

private theorem integral_hasLaw_eq {Ω α E : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {ν : Measure α} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : Ω → α} (hφ : HasLaw φ ν μ) {f : α → E} (hf : AEStronglyMeasurable f ν) :
    ∫ ω, f (φ ω) ∂μ = ∫ y, f y ∂ν := by
  rw [← hφ.map_eq, integral_map hφ.aemeasurable (hφ.map_eq ▸ hf)]

private theorem hasLaw_comp_measurable {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {ν : Measure α} {ρ : Measure β} {X : Ω → α}
    (hX : HasLaw X ν μ) {g : α → β} (hg : Measurable g) (hmap : ν.map g = ρ) :
    HasLaw (fun ω ↦ g (X ω)) ρ μ :=
  ⟨hg.comp_aemeasurable hX.aemeasurable, by
    change μ.map (g ∘ X) = ρ
    rw [← AEMeasurable.map_map_of_aemeasurable hg.aemeasurable hX.aemeasurable, hX.map_eq, hmap]⟩

@[fun_prop]
private theorem measurable_matrix_nonsing_inv (p : ℕ) :
    Measurable (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) := by
  rw [show (fun M : Matrix (Fin p) (Fin p) ℝ ↦ M⁻¹) = fun M ↦ (M.det)⁻¹ • M.adjugate by
    funext M; ext i j; simp [Matrix.inv_def, Ring.inverse_eq_inv']]
  refine Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ ?_
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.det_apply, Matrix.adjugate_apply]; fun_prop

@[fun_prop]
private theorem measurable_spectralNorm_sq (p : ℕ) :
    Measurable (Matrix.spectralNorm : Matrix (Fin p) (Fin p) ℝ → ℝ) := by
  let L : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ]
      (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :=
    (LinearMap.toContinuousLinearMap :
      (EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p)) ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p))).toLinearMap.comp
      (Matrix.toEuclideanLin : Matrix (Fin p) (Fin p) ℝ ≃ₗ[ℝ]
        (EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin p))).toLinearMap
  have heq : (Matrix.spectralNorm : Matrix (Fin p) (Fin p) ℝ → ℝ) = fun M ↦ ‖L M‖ := by
    funext M; exact Matrix.spectralNorm_def M
  rw [heq]
  exact (continuous_norm.comp L.continuous_of_finiteDimensional).measurable

private theorem integrable_matrix_and_integral_apply {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {F : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hent : ∀ j₁ j₂ : Fin p, Integrable (fun ω ↦ F ω j₁ j₂) μ) :
    Integrable F μ ∧ ∀ j₁ j₂ : Fin p, (∫ ω, F ω ∂μ) j₁ j₂ = ∫ ω, F ω j₁ j₂ ∂μ := by
  have hsum : F = fun ω ↦ ∑ j₁ : Fin p, ∑ j₂ : Fin p, F ω j₁ j₂ • Matrix.single j₁ j₂ (1 : ℝ) := by
    funext ω; ext a b; simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.single_apply,
      smul_eq_mul]; simp_rw [mul_ite, mul_one, mul_zero, ite_and]; simp
  have hint : Integrable F μ := hsum ▸ (sum_integrable_and_integral _ fun j₁ _ ↦
    (sum_integrable_and_integral _ fun j₂ _ ↦ (hent j₁ j₂).smul_const _).1).1
  exact ⟨hint, fun j₁ j₂ ↦ ((LinearMap.toContinuousLinearMap (𝕜 := ℝ)
    (E := Matrix (Fin p) (Fin p) ℝ) ⟨⟨fun M ↦ M j₁ j₂, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
    ).integral_comp_comm hint).symm⟩

private theorem ae_posDef_gram_stdGaussianMatrix {n p : ℕ} (hpn : p ≤ n) :
    ∀ᵐ X ∂stdGaussianMatrix n p,
      (Xᵀ * X).PosDef ∧ qrR X * (partialGram X 0 n)⁻¹ * (qrR X)ᵀ = 1 := by
  have hmin : min n p = p := Nat.min_eq_right hpn
  filter_upwards [ae_qr_exists_unique (HasLaw.id (μ := stdGaussianMatrix n p))]
    with X ⟨hQ, htri, hdiag, _, hrec, _⟩
  dsimp only [id] at hQ htri hdiag hrec; let e := Fin.cast hmin.symm
  let R_sq : Matrix (Fin p) (Fin p) ℝ := (qrR X).submatrix e id
  have hdet_pos : 0 < R_sq.det := by
    have hut : R_sq.IsUpperTriangular := fun a b (hab : b < a) ↦ htri (e a) b hab
    rw [Matrix.det_of_isUpperTriangular hut]
    exact Finset.prod_pos fun a _ ↦ by
      simpa [R_sq, show Fin.castLE (Nat.min_le_right n p) (e a) = a by ext; rfl] using hdiag (e a)
  have hgram : Xᵀ * X = R_sqᵀ * R_sq := by
    calc Xᵀ * X = (qrR X)ᵀ * qrR X := by conv_lhs => rw [hrec, hQ.transpose_mul_self_mul]
      _ = R_sqᵀ * R_sq := by
          ext j₁ j₂; simp only [R_sq, Matrix.mul_apply, Matrix.transpose_apply,
            Matrix.submatrix_apply, id_eq]
          exact (Equiv.sum_comp (finCongr hmin.symm) fun k ↦ qrR X k j₁ * qrR X k j₂).symm
  have hunit : IsUnit R_sq := (Matrix.isUnit_iff_isUnit_det R_sq).mpr hdet_pos.ne'.isUnit
  refine ⟨hgram ▸ by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.PosDef.conjTranspose_mul_self R_sq (Matrix.mulVec_injective_of_isUnit hunit), ?_⟩
  have hinv : (partialGram X 0 n)⁻¹ = R_sq⁻¹ * (R_sq⁻¹)ᵀ := by
    rw [partialGram_zero_full, hgram]; exact Matrix.inv_eq_right_inv (by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc R_sq, Matrix.mul_nonsing_inv _ hdet_pos.ne'.isUnit,
        Matrix.one_mul, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hdet_pos.ne'.isUnit,
        Matrix.transpose_one])
  have hRRinv : ∀ a : Fin (min n p), ∀ k : Fin p,
      (qrR X * R_sq⁻¹) a k = if Fin.cast hmin a = k then 1 else 0 := fun a k ↦ by
    simpa [R_sq, e, Matrix.mul_apply, Matrix.one_apply] using
      congr_fun (congr_fun (Matrix.mul_nonsing_inv R_sq hdet_pos.ne'.isUnit) (Fin.cast hmin a)) k
  rw [hinv, show qrR X * (R_sq⁻¹ * (R_sq⁻¹)ᵀ) * (qrR X)ᵀ =
    (qrR X * R_sq⁻¹) * (qrR X * R_sq⁻¹)ᵀ by simp [Matrix.mul_assoc]]
  ext a b; rw [Matrix.mul_apply]; simp [hRRinv, Matrix.one_apply, Fin.cast_inj]

private def canonSketchedProd {n p : ℕ} (t z : ℕ) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  (sketchedDesign (canonicalSketch X) X t)ᵀ * sketchedDesign (canonicalSketch X) X z

private theorem measurable_canonSketchedProd (n p t z : ℕ) :
    Measurable (canonSketchedProd (n := n) (p := p) t z) := by
  have hc := measurable_canonicalSketch n p
  unfold canonSketchedProd; simp_rw [sketchedDesign_def]; fun_prop

private theorem integrable_canonSketchedProd_apply {n p : ℕ} (hpn : p ≤ n) (t z : ℕ)
    (j₁ j₂ : Fin p) :
    Integrable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ canonSketchedProd t z X j₁ j₂)
      (stdGaussianMatrix n p) := by
  have hsq : ∀ i : Fin n, ∀ j : Fin p,
      Integrable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ (X i j) ^ 2) (stdGaussianMatrix n p) :=
    fun i j ↦ by
      have hmap : (stdGaussianMatrix n p).map (fun X ↦ X i j) = gaussianReal 0 1 := by
        simpa [stdGaussianMatrix_def] using map_apply_matrixNormalMeasure 0
          (Matrix.PosSemidef.one (n := Fin n)) (Matrix.PosSemidef.one (n := Fin p)) i j
      have hg : Integrable (fun x : ℝ ↦ x ^ 2) (gaussianReal 0 1) :=
        (memLp_id_gaussianReal 2).integrable_sq
      rw [← hmap] at hg
      exact (integrable_map_measure hg.aestronglyMeasurable
        (Matrix.measurable_apply (i := i) (j := j)).aemeasurable).mp hg
  refine (sum_integrable_and_integral Finset.univ fun i _ ↦ (hsq i j₁).fun_add (hsq i j₂)).1.mono'
    ((Matrix.measurable_apply.comp (measurable_canonSketchedProd n p t z)).aestronglyMeasurable)
    ((ae_posDef_gram_stdGaussianMatrix hpn).mono fun X ⟨hpos, _⟩ ↦ ?_)
  have horth := (isComplementarySketch_iff.mp (isComplementarySketch_canonicalSketch hpos)).1
  let e₁ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j₁ 1
  let e₂ : EuclideanSpace ℝ (Fin p) := EuclideanSpace.single j₂ 1
  have hcol : ∀ j : Fin p, ‖X.toEuclideanLin (EuclideanSpace.single j 1)‖ ^ 2 =
      ∑ i : Fin n, (X i j) ^ 2 := fun j ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.norm_eq_abs, Matrix.toLpLin_apply]
  rw [Real.norm_eq_abs, show canonSketchedProd t z X j₁ j₂ =
      ⟪(sketchedDesign (canonicalSketch X) X t).toEuclideanLin e₁,
        (sketchedDesign (canonicalSketch X) X z).toEuclideanLin e₂⟫_ℝ by
    simp [canonSketchedProd, e₁, e₂, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mul_apply,
      mul_comm]]
  refine ((abs_real_inner_le_norm _ _).trans (mul_le_mul
    (norm_sketchedDesign_toEuclideanLin_le horth X t e₁)
    (norm_sketchedDesign_toEuclideanLin_le horth X z e₂) (norm_nonneg _) (norm_nonneg _))).trans ?_
  rw [Finset.sum_add_distrib, ← hcol j₁, ← hcol j₂]
  nlinarith [sq_nonneg (‖X.toEuclideanLin e₁‖ - ‖X.toEuclideanLin e₂‖)]

/-- Scalar quantity `η(n, p) = (𝔼[x_1 x_1^\top (n⁻¹ S_{0,n})⁻¹ x_n x_n^\top])_{1,1}` under
`X ~ stdGaussianMatrix n p` (`cpreg.tex:1292`). -/
def sketchedGramEta (n p : ℕ) : ℝ :=
  if h : 1 ≤ p ∧ 2 ≤ n then
    ∫ X, (Matrix.vecMulVec (X ⟨0, by omega⟩) (X ⟨0, by omega⟩) *
      (((n : ℝ)⁻¹ • partialGram X 0 n)⁻¹) *
      Matrix.vecMulVec (X ⟨n - 1, by omega⟩) (X ⟨n - 1, by omega⟩))
        ⟨0, by omega⟩ ⟨0, by omega⟩ ∂stdGaussianMatrix n p
  else 0

theorem sketchedGramEta_def (n p : ℕ) :
    sketchedGramEta n p =
      if h : 1 ≤ p ∧ 2 ≤ n then
        ∫ X, (Matrix.vecMulVec (X ⟨0, by omega⟩) (X ⟨0, by omega⟩) *
          (((n : ℝ)⁻¹ • partialGram X 0 n)⁻¹) *
          Matrix.vecMulVec (X ⟨n - 1, by omega⟩) (X ⟨n - 1, by omega⟩))
            ⟨0, by omega⟩ ⟨0, by omega⟩ ∂stdGaussianMatrix n p
      else 0 := by rfl

private def gramCrossTerm {n p : ℕ} (a b : Fin n) (X : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.vecMulVec (X a) (X a) * (partialGram X 0 n)⁻¹ * Matrix.vecMulVec (X b) (X b)

private theorem integrable_and_integral_gramCrossTerm {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n)
    {a b : Fin n} (hab : a ≠ b) (j₁ j₂ : Fin p) :
    Integrable (fun X ↦ gramCrossTerm a b X j₁ j₂) (stdGaussianMatrix n p) ∧
      ∫ X, gramCrossTerm a b X j₁ j₂ ∂stdGaussianMatrix n p =
        if j₁ = j₂ then (n : ℝ)⁻¹ * sketchedGramEta n p else 0 := by
  have hn2 : 2 ≤ n := by omega
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩; let j₀ : Fin p := ⟨0, hp⟩
  have hi₀₁ : i₀ ≠ i₁ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
  have hint01 : Integrable (fun X ↦ gramCrossTerm i₀ i₁ X j₁ j₂) (stdGaussianMatrix n p) := by
    refine ((integrable_canonSketchedProd_apply hpn.le 1 (n - 1) j₁ j₂).const_mul (4⁻¹ : ℝ)).congr
      ((ae_posDef_gram_stdGaussianMatrix hpn.le).mono fun X ⟨hpos, _⟩ ↦ ?_)
    have hp01 : partialGram X 0 1 = Matrix.vecMulVec (X i₀) (X i₀) := by
      rw [partialGram_def, show Finset.univ.filter (fun i : Fin n ↦ 0 ≤ i.val ∧ i.val < 1) = {i₀}
        by ext i; simp [i₀, Fin.ext_iff], Finset.sum_singleton]
    have hp1n : partialGram X (n - 1) n = Matrix.vecMulVec (X i₁) (X i₁) := by
      rw [partialGram_def, show Finset.univ.filter (fun i : Fin n ↦ n - 1 ≤ i.val ∧ i.val < n) =
        {i₁} by ext i; simp [i₁, Fin.ext_iff]; omega, Finset.sum_singleton]
    have hle := congr_fun (congr_fun (sketchedDesign_transpose_mul_of_le
      (isComplementarySketch_canonicalSketch hpos) hpos (by omega : 1 ≤ n - 1) (by omega)) j₁) j₂
    rw [hp01, hp1n] at hle; dsimp [canonSketchedProd, gramCrossTerm]
    rw [hle, Matrix.smul_apply, smul_eq_mul]; ring
  let σ₁ : Equiv.Perm (Fin n) := Equiv.swap i₀ a
  have hba : σ₁ i₁ ≠ a := fun h ↦ hi₀₁ (σ₁.injective (by simpa [σ₁] using h.symm))
  let σ : Equiv.Perm (Fin n) := Equiv.swap (σ₁ i₁) b * σ₁
  have hσ : σ i₀ = a ∧ σ i₁ = b := ⟨by
    change Equiv.swap (σ₁ i₁) b (σ₁ i₀) = a
    rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hba.symm hab],
    Equiv.swap_apply_left (σ₁ i₁) b⟩
  have hmpσ := measurePreserving_mul_left_stdGaussianMatrix (n := p) (permMat_orth σ).1
  have htermσ : ∀ X : Matrix (Fin n) (Fin p) ℝ,
      gramCrossTerm i₀ i₁ (permMat σ * X) = gramCrossTerm a b X := fun X ↦ by
    have hr : ∀ k : Fin n, (permMat σ * X) k = X (σ k) := fun k ↦ by
      ext j; simp [permMat, Matrix.mul_apply, Matrix.one_apply]
    have hgramσ : partialGram (permMat σ * X) 0 n = partialGram X 0 n := by
      rw [partialGram_zero_full, partialGram_zero_full, Matrix.transpose_mul, Matrix.mul_assoc,
        ← Matrix.mul_assoc (permMat σ)ᵀ, (permMat_orth σ).1, Matrix.one_mul]
    simp [gramCrossTerm, hr i₀, hr i₁, hσ.1, hσ.2, hgramσ]
  have hm_ent : ∀ c d : Fin n, ∀ r s : Fin p,
      Measurable (fun X : Matrix (Fin n) (Fin p) ℝ ↦ gramCrossTerm c d X r s) := fun c d r s ↦ by
    simp only [gramCrossTerm, partialGram_zero_full, Matrix.mul_apply, Matrix.vecMulVec_apply]
    fun_prop
  refine ⟨by
    rw [← hmpσ.map_eq] at hint01
    exact ((integrable_map_measure (hm_ent i₀ i₁ j₁ j₂).aestronglyMeasurable
      hmpσ.measurable.aemeasurable).mp hint01).congr
      (Filter.Eventually.of_forall fun X ↦ congr_fun (congr_fun (htermσ X) j₁) j₂), ?_⟩
  rw [show ∫ X, gramCrossTerm a b X j₁ j₂ ∂stdGaussianMatrix n p =
      ∫ X, gramCrossTerm i₀ i₁ X j₁ j₂ ∂stdGaussianMatrix n p by
    simp_rw [← htermσ]; exact integral_comp_mp_eq hmpσ (hm_ent i₀ i₁ j₁ j₂).aestronglyMeasurable]
  have horth_int : ∀ (U : Matrix (Fin p) (Fin p) ℝ) (r s : Fin p), Uᵀ * U = 1 →
      ∫ X, gramCrossTerm i₀ i₁ X r s ∂stdGaussianMatrix n p =
        ∫ X, (Uᵀ * gramCrossTerm i₀ i₁ X * U) r s ∂stdGaussianMatrix n p := fun U r s hUtU ↦ by
    have hUUt : U * Uᵀ = 1 := mul_eq_one_comm.mp hUtU
    refine (integral_comp_mp_eq (measurePreserving_mul_right_stdGaussianMatrix (m := n) hUtU)
      (hm_ent i₀ i₁ r s).aestronglyMeasurable).symm.trans
      (integral_congr_ae ((ae_posDef_gram_stdGaussianMatrix hpn.le).mono fun X ⟨hpos, _⟩ ↦ ?_))
    have hvec : ∀ l : Fin n, Matrix.vecMulVec ((X * U) l) ((X * U) l) =
        Uᵀ * Matrix.vecMulVec (X l) (X l) * U := fun l ↦ by
      ext k₁ k₂; simp [Matrix.vecMulVec_apply, Matrix.mul_apply, Finset.mul_sum, mul_left_comm,
        mul_comm]
    have hSinvU : (partialGram (X * U) 0 n)⁻¹ = Uᵀ * (partialGram X 0 n)⁻¹ * U := by
      rw [partialGram_zero_full, partialGram_zero_full,
        show (X * U)ᵀ * (X * U) = Uᵀ * (Xᵀ * X) * U by simp [Matrix.mul_assoc]]
      exact Matrix.inv_eq_right_inv (by
        calc (Uᵀ * (Xᵀ * X) * U) * (Uᵀ * (Xᵀ * X)⁻¹ * U)
            = Uᵀ * ((Xᵀ * X) * (U * Uᵀ) * (Xᵀ * X)⁻¹) * U := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hUUt, Matrix.mul_one, Matrix.mul_nonsing_inv _ hpos.det_pos.ne'.isUnit,
              Matrix.mul_one, hUtU])
    exact congr_fun (congr_fun (by
      calc gramCrossTerm i₀ i₁ (X * U)
          = Uᵀ * (Matrix.vecMulVec (X i₀) (X i₀) * (U * Uᵀ) * (partialGram X 0 n)⁻¹ *
              (U * Uᵀ) * Matrix.vecMulVec (X i₁) (X i₁)) * U := by
            rw [gramCrossTerm, hvec i₀, hvec i₁, hSinvU]; simp [Matrix.mul_assoc]
        _ = Uᵀ * gramCrossTerm i₀ i₁ X * U := by simp [hUUt, gramCrossTerm, Matrix.mul_assoc]) r) s
  by_cases hj : j₁ = j₂
  · subst hj; simp only [↓reduceIte]
    have hswap : ∫ X, gramCrossTerm i₀ i₁ X j₁ j₁ ∂stdGaussianMatrix n p =
        ∫ X, gramCrossTerm i₀ i₁ X j₀ j₀ ∂stdGaussianMatrix n p :=
      (integral_congr_ae (Filter.Eventually.of_forall fun X ↦
        ((permMat_conj_apply (Equiv.swap j₀ j₁) (gramCrossTerm i₀ i₁ X) j₀ j₀).trans
          (by simp)).symm)).trans
        (horth_int (permMat (Equiv.swap j₀ j₁)) j₀ j₀ (permMat_orth _).1).symm
    rw [hswap, sketchedGramEta_def]; simp only [hp, hn2, and_self, ↓reduceDIte]
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    have hscale : ∀ᵐ X : Matrix (Fin n) (Fin p) ℝ ∂stdGaussianMatrix n p,
        (Matrix.vecMulVec (X i₀) (X i₀) * (((n : ℝ)⁻¹ • partialGram X 0 n)⁻¹) *
          Matrix.vecMulVec (X i₁) (X i₁)) j₀ j₀ = (n : ℝ) * gramCrossTerm i₀ i₁ X j₀ j₀ :=
      (ae_posDef_gram_stdGaussianMatrix hpn.le).mono fun X ⟨hpos, _⟩ ↦ by
        have hinvS : ((n : ℝ)⁻¹ • partialGram X 0 n)⁻¹ = (n : ℝ) • (partialGram X 0 n)⁻¹ :=
          Matrix.inv_eq_right_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
            inv_mul_cancel₀ hn0, one_smul,
            Matrix.mul_nonsing_inv _ (partialGram_zero_full X ▸ hpos.det_pos.ne'.isUnit)])
        rw [hinvS, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]; rfl
    rw [integral_congr_ae hscale, integral_const_mul, inv_mul_cancel_left₀ hn0]
  · simp only [hj, ↓reduceIte]
    let U : Matrix (Fin p) (Fin p) ℝ := Matrix.diagonal fun k ↦ if k = j₁ then -1 else 1
    have hUtU : Uᵀ * U = 1 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      convert Matrix.diagonal_one using 1; congr 1; funext k; by_cases hk : k = j₁ <;> simp [hk]
    have hneg : ∫ X, gramCrossTerm i₀ i₁ X j₁ j₂ ∂stdGaussianMatrix n p =
        -∫ X, gramCrossTerm i₀ i₁ X j₁ j₂ ∂stdGaussianMatrix n p :=
      (horth_int U j₁ j₂ hUtU).trans ((integral_congr_ae (Filter.Eventually.of_forall fun X ↦ by
        change ((Uᵀ * gramCrossTerm i₀ i₁ X) * U) j₁ j₂ = -gramCrossTerm i₀ i₁ X j₁ j₂
        dsimp only [U]; rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
        simp [Ne.symm hj])).trans (integral_neg _))
    linarith

/-- **Lemma 9 (`\label{Lemma:WtWz}`, expectation identity, `cpreg.tex:1298-1299, 1322`)**:
for `X ~ stdGaussianMatrix n p` with `1 ≤ p < n` and `t ≤ z ≤ n`,
`𝔼[W_t^\top W_z] = ((4 t (n - z) / n) η(n, p)) I_p`. -/
theorem integral_sketchedDesign_transpose_mul {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p t z : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hp : 1 ≤ p) (hpn : p < n) (htz : t ≤ z) (hzn : z ≤ n) :
    ∫ ω, (sketchedDesign (canonicalSketch (X ω)) (X ω) t)ᵀ *
        sketchedDesign (canonicalSketch (X ω)) (X ω) z ∂μ =
      ((4 * (t : ℝ) * ((n - z : ℕ) : ℝ) / (n : ℝ)) * sketchedGramEta n p) •
        (1 : Matrix (Fin p) (Fin p) ℝ) := by
  obtain ⟨_, happly⟩ := integrable_matrix_and_integral_apply
    (F := fun ω ↦ canonSketchedProd t z (X ω)) fun j₁ j₂ ↦ by
      have hg := integrable_canonSketchedProd_apply hpn.le t z j₁ j₂; rw [← hX.map_eq] at hg
      exact (integrable_map_measure hg.aestronglyMeasurable hX.aemeasurable).mp hg
  ext j₁ j₂; change (∫ ω, canonSketchedProd t z (X ω) ∂μ) j₁ j₂ = _
  rw [happly j₁ j₂, integral_hasLaw_eq hX (f := fun M ↦ canonSketchedProd t z M j₁ j₂)
    ((Matrix.measurable_apply.comp (measurable_canonSketchedProd n p t z)).aestronglyMeasurable)]
  let St := Finset.univ.filter fun i : Fin n ↦ i.val < t
  let Sz := Finset.univ.filter fun i : Fin n ↦ z ≤ i.val
  have hae_sum : ∀ᵐ M ∂stdGaussianMatrix n p, canonSketchedProd t z M j₁ j₂ =
      4 * ∑ a ∈ St, ∑ b ∈ Sz, gramCrossTerm a b M j₁ j₂ := by
    filter_upwards [ae_posDef_gram_stdGaussianMatrix hpn.le] with M ⟨hpos, _⟩
    change ((sketchedDesign (canonicalSketch M) M t)ᵀ *
      sketchedDesign (canonicalSketch M) M z) j₁ j₂ = _
    rw [sketchedDesign_transpose_mul_of_le (isComplementarySketch_canonicalSketch hpos) hpos htz
      hzn, show partialGram M 0 t = ∑ a ∈ St, Matrix.vecMulVec (M a) (M a) by
        rw [partialGram_def]; simp [St],
      show partialGram M z n = ∑ b ∈ Sz, Matrix.vecMulVec (M b) (M b) by
        rw [partialGram_def]; congr 1; ext i; simp [Sz],
      Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]; rfl
  have hab_ne : ∀ a ∈ St, ∀ b ∈ Sz, a ≠ b := fun a ha b hb h ↦ by
    have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2; subst h; omega
  rw [integral_congr_ae hae_sum, integral_const_mul,
    (sum_integrable_and_integral St fun a ha ↦ (sum_integrable_and_integral Sz fun b hb ↦
      (integrable_and_integral_gramCrossTerm hp hpn (hab_ne a ha b hb) j₁ j₂).1).1).2,
    Finset.sum_congr rfl fun a ha ↦ by
      rw [(sum_integrable_and_integral Sz fun b hb ↦
        (integrable_and_integral_gramCrossTerm hp hpn (hab_ne a ha b hb) j₁ j₂).1).2,
        Finset.sum_congr rfl fun b hb ↦
          (integrable_and_integral_gramCrossTerm hp hpn (hab_ne a ha b hb) j₁ j₂).2,
        Finset.sum_const, (card_filter_lt_and_ge hzn).2, nsmul_eq_mul],
    Finset.sum_const, (card_filter_lt_and_ge (htz.trans hzn)).1, nsmul_eq_mul]
  by_cases hj : j₁ = j₂
  · simp [hj, Matrix.smul_apply, div_eq_mul_inv]; ring
  · simp [hj, Matrix.smul_apply]

private theorem integral_qrQ_entry {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    ∫ Q, (Q ⟨0, by omega⟩ ⟨0, by omega⟩) ^ 2 *
        (1 - ∑ k : Fin (min n p), (Q ⟨0, by omega⟩ k) ^ 2) ∂uniformStiefelMeasure n (min n p) =
      ((n - p : ℕ) : ℝ) / ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  let r := min n p; let r₀ : Fin r := ⟨0, by omega⟩
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨n - 1, by omega⟩
  let emb : Fin r → Fin n := Fin.castLE (Nat.min_le_left n p)
  let η := haarProb (Matrix.orthogonalGroup (Fin n) ℝ)
  have hent_cont : ∀ i j : Fin n, Continuous (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ H.1 i j) :=
    fun i j ↦ (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
  let stProj : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin r) ℝ :=
    fun H ↦ H.1.submatrix id emb
  have hstProj_meas : Measurable stProj :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ (hent_cont i (emb j)).measurable
  let fQ : Matrix (Fin n) (Fin r) ℝ → ℝ := fun Q ↦ (Q i₀ r₀) ^ 2 * (1 - ∑ k : Fin r, (Q i₀ k) ^ 2)
  have hfQ_meas : Measurable fQ := by dsimp only [fQ]; fun_prop
  let pairFn : Fin n → Matrix.orthogonalGroup (Fin n) ℝ → ℝ :=
    fun m H ↦ (H.1 i₀ i₀) ^ 2 * (H.1 i₀ m) ^ 2
  have hpair_cont : ∀ m, Continuous (pairFn m) := fun m ↦
    ((hent_cont i₀ i₀).pow 2).mul ((hent_cont i₀ m).pow 2)
  have hrow_sum : ∀ H : Matrix.orthogonalGroup (Fin n) ℝ, ∑ m : Fin n, (H.1 i₀ m) ^ 2 = 1 :=
    fun H ↦ by simpa [Matrix.mul_apply, sq, Matrix.star_eq_conjTranspose] using
      congr_fun (congr_fun (Unitary.mem_iff.mp H.2).2 i₀) i₀
  let Sp := Finset.univ.filter fun m : Fin n ↦ p ≤ m.val
  have hlhs : ∫ Q, fQ Q ∂uniformStiefelMeasure n r = ∑ m ∈ Sp, ∫ H, pairFn m H ∂η := by
    rw [uniformStiefelMeasure_of_le (Nat.min_le_left n p),
      integral_map hstProj_meas.aemeasurable hfQ_meas.aestronglyMeasurable,
      ← (sum_integrable_and_integral Sp fun m _ ↦
        (hpair_cont m).integrable_of_hasCompactSupport (.of_compactSpace _)).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun H ↦ ?_)
    have hsplit : ∑ k : Fin r, (H.1 i₀ (emb k)) ^ 2 + ∑ m ∈ Sp, (H.1 i₀ m) ^ 2 = 1 := by
      rw [show ∑ k : Fin r, (H.1 i₀ (emb k)) ^ 2 =
          ∑ m ∈ Finset.univ.filter (fun m : Fin n ↦ ¬ p ≤ m.val), (H.1 i₀ m) ^ 2 by
        rw [← show Finset.map ⟨emb, Fin.castLE_injective _⟩ Finset.univ =
            Finset.univ.filter (fun m : Fin n ↦ ¬ p ≤ m.val) by
          ext m; simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter, not_le]
          exact ⟨fun ⟨k, hk⟩ ↦ by rw [← hk]; have := k.isLt; dsimp [emb, r] at *; omega,
            fun hm ↦ ⟨⟨m.val, by dsimp [r]; omega⟩, by ext; rfl⟩⟩, Finset.sum_map]; rfl,
        add_comm, Finset.sum_filter_add_sum_filter_not, hrow_sum H]
    change (H.1 i₀ i₀) ^ 2 * (1 - ∑ k : Fin r, (H.1 i₀ (emb k)) ^ 2) = ∑ m ∈ Sp, pairFn m H
    rw [show 1 - ∑ k : Fin r, (H.1 i₀ (emb k)) ^ 2 = ∑ m ∈ Sp, (H.1 i₀ m) ^ 2 by linarith,
      Finset.mul_sum]
  have hswap : ∀ m : Fin n, m ≠ i₀ → ∫ H, pairFn m H ∂η = ∫ H, pairFn i₁ H ∂η := fun m hm0 ↦ by
    have hi₁0 : i₁ ≠ i₀ := fun h ↦ by have := congrArg Fin.val h; dsimp [i₀, i₁] at this; omega
    let τ := Equiv.swap i₁ m
    let W : Matrix.orthogonalGroup (Fin n) ℝ := ⟨permMat τ, Unitary.mem_iff.mpr
      ⟨by simpa [Matrix.star_eq_conjTranspose] using (permMat_orth τ).1,
       by simpa [Matrix.star_eq_conjTranspose] using (permMat_orth τ).2⟩⟩
    have hmul : ∀ H : Matrix.orthogonalGroup (Fin n) ℝ, ∀ j : Fin n,
        (H * W).1 i₀ j = H.1 i₀ (τ j) := fun H j ↦ by
      change (H.1 * permMat τ) i₀ j = _; simp only [permMat, Matrix.mul_apply,
        Matrix.submatrix_apply, id_eq, Matrix.one_apply]; rw [← Equiv.sum_comp τ.symm]; simp [τ]
    exact (integral_congr_ae (Filter.Eventually.of_forall fun H ↦ by
      dsimp only [pairFn]
      rw [hmul H i₀, hmul H i₁, Equiv.swap_apply_of_ne_of_ne hi₁0.symm hm0.symm,
        Equiv.swap_apply_left])).symm.trans
      (integral_comp_mp_eq (measurePreserving_mul_right η W) (hpair_cont i₁).aestronglyMeasurable)
  let S1 := Finset.univ.filter fun m : Fin n ↦ m ≠ i₀
  have hS1_sum : ((n - 1 : ℕ) : ℝ) * ∫ H, pairFn i₁ H ∂η =
      ∫ H, ((H.1 i₀ i₀) ^ 2 - ((H.1 i₀ i₀) ^ 2) ^ 2) ∂η := by
    have hS1_eq : S1 = Finset.univ.erase i₀ := by ext m; simp [S1]
    rw [← show S1.card = n - 1 by rw [hS1_eq, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin], ← nsmul_eq_mul, ← Finset.sum_const,
      ← Finset.sum_congr rfl fun m hm ↦ hswap m (Finset.mem_filter.mp hm).2,
      ← (sum_integrable_and_integral S1 fun m _ ↦
        (hpair_cont m).integrable_of_hasCompactSupport (.of_compactSpace _)).2]
    refine integral_congr_ae (Filter.Eventually.of_forall fun H ↦ ?_)
    have h1 := hrow_sum H
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀), ← hS1_eq] at h1
    dsimp only [pairFn]; rw [← Finset.mul_sum, show ∑ m ∈ S1, (H.1 i₀ m) ^ 2 = 1 - (H.1 i₀ i₀) ^ 2
      by linarith]; ring
  let proj1 : Matrix.orthogonalGroup (Fin n) ℝ → Matrix (Fin n) (Fin 1) ℝ :=
    fun H ↦ H.1.submatrix id (Fin.castLE (by omega : 1 ≤ n))
  have hproj1_meas : Measurable proj1 := Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦
    (hent_cont i (Fin.castLE (by omega : 1 ≤ n) j)).measurable
  have hB1_law : HasLaw (fun H ↦ rowSliceTop 1 (proj1 H)) (matrixBetaMeasure 1 1 (n - 1)) η :=
    hasLaw_comp_measurable ⟨hproj1_meas.aemeasurable,
      (uniformStiefelMeasure_of_le (by omega : 1 ≤ n)).symm⟩
      (measurable_rowSliceTop n 1 1) (map_rowSliceTop_uniformStiefelMeasure (by omega))
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have h00_law : HasLaw (fun H : Matrix.orthogonalGroup (Fin n) ℝ ↦ (H.1 i₀ i₀) ^ 2)
      (betaMeasure (((1 : ℕ) : ℝ) / 2) (((n - 1 : ℕ) : ℝ) / 2)) η :=
    (hasLaw_quadForm_matrixBetaMeasure (le_refl 1) (by omega) (le_refl 1) (by omega) hB1_law
      (by simp [e₀] : ‖e₀‖ = 1)).congr (Filter.Eventually.of_forall fun H ↦ by
      dsimp only; rw [rowSliceTop_def, show Finset.univ.filter (fun i : Fin n ↦ i.val < 1) = {i₀}
        by ext i; simp [i₀, Fin.ext_iff], Finset.sum_singleton]
      simp [e₀, PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.vecMulVec_apply, proj1, i₀, sq,
        show Fin.castLE (by omega : 1 ≤ n) 0 = ⟨0, by omega⟩ from rfl])
  have ha : (0 : ℝ) < ((1 : ℕ) : ℝ) / 2 := by norm_num
  have hb : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) / 2 := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
    positivity
  have hc_val : ∫ H, pairFn i₁ H ∂η = 1 / ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn1_ne : ((n - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (by omega : n - 1 ≠ 0)
    rw [integral_hasLaw_eq h00_law (f := fun x : ℝ ↦ x - x ^ 2)
        (continuous_id.sub (continuous_id.pow 2)).aestronglyMeasurable,
      integral_sub (by simpa using integrable_pow_betaMeasure ha hb 1)
        (integrable_pow_betaMeasure ha hb 2),
      integral_id_betaMeasure ha hb, integral_pow_betaMeasure_eq_prod ha hb 2] at hS1_sum
    simp only [Finset.prod_range_succ, Finset.prod_range_zero, one_mul, Nat.cast_zero, add_zero,
      Nat.cast_one] at hS1_sum
    rw [show (1 : ℝ) / 2 + ((n - 1 : ℕ) : ℝ) / 2 = (n : ℝ) / 2 by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring] at hS1_sum
    exact mul_left_cancel₀ hn1_ne (hS1_sum.trans (by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; field_simp [hn_pos.ne']; ring))
  rw [hlhs, Finset.sum_congr rfl fun m hm ↦ hswap m (by
    intro h; subst h; have := (Finset.mem_filter.mp hm).2; dsimp [i₀] at this; omega),
    Finset.sum_const, (card_filter_lt_and_ge hpn.le).2, nsmul_eq_mul, hc_val, mul_one_div]

/-- **Exact closed form of `η(n, p)` (`cpreg.tex:1292, 1301-1302`)**:
for `1 ≤ p < n`, `η(n, p) = n (n - p) / ((n - 1) (n + 2))`. -/
theorem sketchedGramEta_eq {n p : ℕ} (hp : 1 ≤ p) (hpn : p < n) :
    sketchedGramEta n p =
      ((n : ℝ) * ((n - p : ℕ) : ℝ)) / (((n - 1 : ℕ) : ℝ) * ((n + 2 : ℕ) : ℝ)) := by
  let i₀ : Fin n := ⟨0, by omega⟩; let j₀ : Fin p := ⟨0, hp⟩
  let r₀ : Fin (min n p) := ⟨0, by omega⟩
  have h1 := congr_fun (congr_fun (integral_sketchedDesign_transpose_mul
    (HasLaw.id (μ := stdGaussianMatrix n p)) hp hpn (le_refl 1) (by omega)) j₀) j₀
  obtain ⟨_, happly⟩ := integrable_matrix_and_integral_apply (F := fun X ↦ canonSketchedProd 1 1 X)
    fun a b ↦ integrable_canonSketchedProd_apply hpn.le 1 1 a b
  dsimp only [id] at h1
  change (∫ X, canonSketchedProd 1 1 X ∂stdGaussianMatrix n p) j₀ j₀ = _ at h1
  rw [happly j₀ j₀] at h1; simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul,
    mul_one, Nat.cast_one] at h1
  let fQ : Matrix (Fin n) (Fin (min n p)) ℝ → ℝ :=
    fun Q ↦ (Q i₀ r₀) ^ 2 * (1 - ∑ k : Fin (min n p), (Q i₀ k) ^ 2)
  let fR : Matrix (Fin (min n p)) (Fin p) ℝ → ℝ :=
    fun R ↦ (R r₀ (Fin.castLE (Nat.min_le_right n p) r₀)) ^ 2
  have hfQ_meas : Measurable fQ := by dsimp only [fQ]; fun_prop
  have hfR_meas : Measurable fR := by dsimp only [fR]; fun_prop
  have hae_qr : ∀ᵐ X ∂stdGaussianMatrix n p,
      canonSketchedProd 1 1 X j₀ j₀ = 4 * (fQ (qrQ X) * fR (qrR X)) := by
    filter_upwards [ae_posDef_gram_stdGaussianMatrix hpn.le,
      ae_qr_exists_unique (HasLaw.id (μ := stdGaussianMatrix n p))]
      with X ⟨hpos, hM1⟩ ⟨_, htri, _, _, hrec, _⟩
    dsimp only [id] at htri hrec; have hcs := isComplementarySketch_canonicalSketch hpos
    have hW1 : sketchedDesign (canonicalSketch X) X 1 =
        (2 : ℝ) • Matrix.vecMulVec (canonicalSketch X i₀) (X i₀) := by
      rw [sketchedDesign_eq_two_sum (isComplementarySketch_iff.mp hcs).2 1,
        show Finset.univ.filter (fun i : Fin n ↦ i.val < 1) = {i₀} by ext i; simp [i₀, Fin.ext_iff],
        Finset.sum_singleton]
    have hAAt : (canonicalSketch X * (canonicalSketch X)ᵀ) i₀ i₀ =
        1 - ∑ k : Fin (min n p), (qrQ X i₀ k) ^ 2 := by
      let Sinv := (partialGram X 0 n)⁻¹
      rw [hcs.mul_transpose_eq_one_sub hpos, ← partialGram_zero_full,
        show X * (partialGram X 0 n)⁻¹ * Xᵀ = qrQ X * (qrQ X)ᵀ by
          calc X * Sinv * Xᵀ = (qrQ X * qrR X) * Sinv * (qrQ X * qrR X)ᵀ := by conv_lhs => rw [hrec]
            _ = qrQ X * (qrR X * Sinv * (qrR X)ᵀ) * (qrQ X)ᵀ := by simp [Matrix.mul_assoc]
            _ = _ := by rw [hM1, Matrix.mul_one]]
      simp [Matrix.mul_apply, sq]
    have hX00 : X i₀ j₀ = qrQ X i₀ r₀ * qrR X r₀ (Fin.castLE (Nat.min_le_right n p) r₀) := by
      conv_lhs => rw [hrec]
      rw [Matrix.mul_apply, Finset.sum_eq_single r₀ (fun a _ ha ↦ by
        rw [htri a j₀ (by have : a.val ≠ 0 := fun h0 ↦ ha (Fin.ext h0); change 0 < a.val; omega),
          mul_zero]) (by simp)]; rfl
    change ((sketchedDesign (canonicalSketch X) X 1)ᵀ *
      sketchedDesign (canonicalSketch X) X 1) j₀ j₀ = _
    rw [hW1]; simp only [Matrix.transpose_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.vecMulVec_apply]
    rw [show ∑ m : Fin (n - p), 2 * (canonicalSketch X i₀ m * X i₀ j₀) *
          (2 * (canonicalSketch X i₀ m * X i₀ j₀)) =
        4 * ((canonicalSketch X * (canonicalSketch X)ᵀ) i₀ i₀ * (X i₀ j₀) ^ 2) by
      rw [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by rw [Matrix.transpose_apply]; ring, hAAt, hX00]
    dsimp only [fQ, fR]; ring
  have hind : IndepFun (fQ ∘ qrQ) (fR ∘ qrR) (stdGaussianMatrix n p) := by
    simpa [id] using (indepFun_qrQ_qrR_stdGaussianMatrix (X := id)
      (HasLaw.id (μ := stdGaussianMatrix n p))).comp hfQ_meas hfR_meas
  have hQ_int : ∫ x, (fQ ∘ qrQ) x ∂stdGaussianMatrix n p =
      ((n - p : ℕ) : ℝ) / ((n : ℝ) * ((n + 2 : ℕ) : ℝ)) :=
    (integral_hasLaw_eq (hasLaw_qrQ_stdGaussianMatrix (X := id)
      (HasLaw.id (μ := stdGaussianMatrix n p))) hfQ_meas.aestronglyMeasurable).trans
      (integral_qrQ_entry hp hpn)
  have hR_int : ∫ x, (fR ∘ qrR) x ∂stdGaussianMatrix n p = (n : ℝ) := by
    rw [show (∫ x, (fR ∘ qrR) x ∂stdGaussianMatrix n p) =
        ∫ y : ℝ, y ∂chiSquaredMeasure (n - r₀.val : ℕ) from integral_hasLaw_eq
        (hasLaw_qrR_diag_sq_stdGaussianMatrix (X := id)
          (HasLaw.id (μ := stdGaussianMatrix n p)) r₀) continuous_id.aestronglyMeasurable]
    exact integral_id_chiSquaredMeasure (Nat.cast_nonneg n)
  rw [integral_congr_ae hae_qr, integral_const_mul,
    show (∫ X, fQ (qrQ X) * fR (qrR X) ∂stdGaussianMatrix n p) =
      ∫ X, (fQ ∘ qrQ) X * (fR ∘ qrR) X ∂stdGaussianMatrix n p from rfl,
    hind.integral_fun_mul_eq_mul_integral
      (hfQ_meas.comp (measurable_qrQ n p)).aestronglyMeasurable
      (hfR_meas.comp (measurable_qrR n p)).aestronglyMeasurable, hQ_int, hR_int] at h1
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hn2_pos : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
  field_simp [hn1_pos.ne', hn_pos.ne', hn2_pos.ne'] at h1 ⊢; linarith

/-- **Counterexample to the printed `n`-factor in Lemma 9 (`cpreg.tex:1299, 1347`,
`arXiv:2208.06326v2`)**: at `(n, p, z, t) = (2, 1, 1, 1)` under standard Gaussian design,
`η(2, 1) = 1 / 2` and `𝔼[W_1^\top W_1] = I_1 ≠ 4 I_1`. -/
theorem exists_lemma_WtWz_expectation_counterexample :
    ∃ (n p z t : ℕ), 1 ≤ p ∧ p < n ∧ 1 ≤ z ∧ z ≤ n ∧ 1 ≤ t ∧ t ≤ z ∧
      IsGaussianDesign (id : Matrix (Fin n) (Fin p) ℝ → Matrix (Fin n) (Fin p) ℝ)
        (stdGaussianMatrix n p) ∧
      sketchedGramEta n p = 1 / 2 ∧
      ∫ X, (sketchedDesign (canonicalSketch X) X t)ᵀ *
          sketchedDesign (canonicalSketch X) X z ∂stdGaussianMatrix n p =
        (1 : Matrix (Fin p) (Fin p) ℝ) ∧
      ∫ X, (sketchedDesign (canonicalSketch X) X t)ᵀ *
          sketchedDesign (canonicalSketch X) X z ∂stdGaussianMatrix n p ≠
        (4 * (t : ℝ) * ((n - z : ℕ) : ℝ) * (n : ℝ) * sketchedGramEta n p) •
          (1 : Matrix (Fin p) (Fin p) ℝ) := by
  have hexp := integral_sketchedDesign_transpose_mul (HasLaw.id (μ := stdGaussianMatrix 2 1))
    (le_refl 1) (by omega) (le_refl 1) (by omega)
  have heta : sketchedGramEta 2 1 = 1 / 2 := by
    rw [sketchedGramEta_eq (le_refl 1) (by omega)]; norm_num
  have hone : ∫ X, (sketchedDesign (canonicalSketch X) X 1)ᵀ *
      sketchedDesign (canonicalSketch X) X 1 ∂stdGaussianMatrix 2 1 = 1 := by
    dsimp only [id] at hexp; rw [hexp, heta]; ext i j; fin_cases i; fin_cases j; norm_num
  refine ⟨2, 1, 1, 1, by omega, by omega, by omega, by omega, by omega, by omega,
    isGaussianDesign_iff.mpr HasLaw.id, heta, hone, fun h ↦ ?_⟩
  rw [hone, heta] at h; have h00 := congr_fun (congr_fun h 0) 0; norm_num at h00

/-- **Lemma 9 (`\label{Lemma:WtWz}`, asymptotic ratio, `cpreg.tex:1301-1302`)**:
under Condition 2, `η(n, p) / ((n - p) / n) → 1` as `p → ∞`. -/
theorem tendsto_sketchedGramEta_div {n z : ℕ → ℕ} {τ η : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) :
    Tendsto (fun p : ℕ ↦ sketchedGramEta (n p) p / (((n p : ℝ) - (p : ℝ)) / (n p : ℝ)))
      atTop (𝓝 1) := by
  obtain ⟨_, _, _, _, hev, _, _⟩ := isSingleChangepointRegime_iff.mp hreg
  have hinv : Tendsto (fun p : ℕ ↦ (n p : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono' atTop
      (hev.mono fun p hp ↦ (Nat.cast_le.mpr hp.1.le : (p : ℝ) ≤ (n p : ℝ)))
      tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun p : ℕ ↦ (1 : ℝ) / ((1 - (n p : ℝ)⁻¹) * (1 + 2 * (n p : ℝ)⁻¹)))
      atTop (𝓝 1) := by
    have hd1 : Tendsto (fun p : ℕ ↦ (1 : ℝ) - (n p : ℝ)⁻¹) atTop (𝓝 (1 - 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
    have hd2 : Tendsto (fun p : ℕ ↦ (1 : ℝ) + 2 * (n p : ℝ)⁻¹) atTop (𝓝 (1 + 2 * 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).add (hinv.const_mul 2)
    have hd : Tendsto (fun p : ℕ ↦ (1 - (n p : ℝ)⁻¹) * (1 + 2 * (n p : ℝ)⁻¹)) atTop (𝓝 1) := by
      simpa using hd1.mul hd2
    simpa only [one_div, inv_one] using hd.inv₀ one_ne_zero
  refine hlim.congr' ?_; filter_upwards [hev, eventually_ge_atTop 1] with p ⟨hpn, _⟩ hp1
  rw [sketchedGramEta_eq hp1 hpn, Nat.cast_sub hpn.le, Nat.cast_sub (by omega : 1 ≤ n p),
    Nat.cast_one]; push_cast
  have hp_lt : (p : ℝ) < (n p : ℝ) := by exact_mod_cast hpn
  have hn2 : (2 : ℝ) ≤ (n p : ℝ) := by exact_mod_cast (by omega : 2 ≤ n p)
  field_simp [(by linarith : (n p : ℝ) - p ≠ 0), (by linarith : (n p : ℝ) ≠ 0),
    (by linarith : (n p : ℝ) - 1 ≠ 0)]

/-- **Lemma 9 (`\label{Lemma:WtWz}`, asymptotic limit, `cpreg.tex:1302`)**:
under Condition 2, `η(n, p) → η` as `p → ∞`. -/
theorem tendsto_sketchedGramEta {n z : ℕ → ℕ} {τ η : ℝ}
    (hreg : IsSingleChangepointRegime n z τ η) :
    Tendsto (fun p : ℕ ↦ sketchedGramEta (n p) p) atTop (𝓝 η) := by
  obtain ⟨_, _, _, _, hev, _, hη⟩ := isSingleChangepointRegime_iff.mp hreg
  simpa only [one_mul] using ((tendsto_sketchedGramEta_div hreg).mul hη).congr'
    (hev.mono fun p ⟨hpn, _⟩ ↦ by
      have h1 : (p : ℝ) < (n p : ℝ) := by exact_mod_cast hpn
      have h2 : (0 : ℝ) < (n p : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) p]
      exact div_mul_cancel₀ _ (div_ne_zero (by linarith) h2.ne'))

/-! ### 3. Partial-Gram Bilinear Tail Bounds (Lemma 10, `cpreg.tex:1351-1387`, `871-877`) -/

private theorem four_exp_le_fiftyTwo_exp {A D : ℝ} (hA : 0 ≤ A) (hD : 0 < D) :
    4 * Real.exp (-A / D) ≤ 52 * Real.exp (-A / (8 * D)) :=
  mul_le_mul (by norm_num) (Real.exp_le_exp.mpr (by
    simpa [neg_div] using neg_le_neg (div_le_div_of_nonneg_left hA hD (by linarith))))
    (Real.exp_pos _).le (by norm_num)

private def s0tBilinearSet (z t : ℕ) {p : ℕ} (u w : EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    Set ((Matrix (Fin (min z p)) (Fin (min z p)) ℝ × Matrix (Fin p) (Fin p) ℝ) ×
      Matrix (Fin p) (Fin p) ℝ) :=
  {q | x ≤ ((t : ℝ))⁻¹ *
    |⟪(gramThinR z p q.1.2).toEuclideanLin u,
      (q.1.1 - ((t : ℝ) / (z : ℝ)) • 1).toEuclideanLin
        ((gramThinR z p q.1.2 * (q.1.2 + q.2)⁻¹ * q.2).toEuclideanLin w)⟫_ℝ|}

private theorem measurableSet_s0tBilinearSet (z t : ℕ) {p : ℕ}
    (u w : EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    MeasurableSet (s0tBilinearSet z t u w x) := by
  refine measurableSet_le measurable_const ?_
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
    Matrix.mulVec, dotProduct]; fun_prop

private theorem fiber_s0t_bound_of_mul_le {p z t : ℕ} (hz1 : 1 ≤ z) (ht1 : 1 ≤ t) (htz : t ≤ z)
    {u w : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {x M : ℝ} (hx : 0 ≤ x)
    (hM : 0 < M) {Z : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ}
    (hR : (gramThinR z p Z.1)ᵀ * gramThinR z p Z.1 = Z.1)
    (hab_le : Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2) *
      Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1) ≤ M) :
    (matrixBetaMeasure (min z p) t (z - t)).real
        {Bmat | ((Bmat, Z.1), Z.2) ∈ s0tBilinearSet z t u w x} ≤
      4 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) / ((z : ℝ) * M ^ 2)) := by
  have hp1 : 1 ≤ p := by
    by_contra hp0; have hpz : p = 0 := by omega
    subst hpz; have : u = 0 := Subsingleton.elim _ _; simp [this] at hu
  let r := min z p; have hr1 : 1 ≤ r := by omega
  have hrz : r ≤ z := Nat.min_le_left z p; have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
  let uTil : EuclideanSpace ℝ (Fin r) := (gramThinR z p Z.1).toEuclideanLin u
  let w' : EuclideanSpace ℝ (Fin p) := ((Z.1 + Z.2)⁻¹ * Z.2).toEuclideanLin w
  let vTil : EuclideanSpace ℝ (Fin r) := (gramThinR z p Z.1).toEuclideanLin w'
  have hvTil_eq : (gramThinR z p Z.1 * (Z.1 + Z.2)⁻¹ * Z.2).toEuclideanLin w = vTil := by
    simp [vTil, w', Matrix.mul_assoc, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hnormR_sq : ∀ y : EuclideanSpace ℝ (Fin p),
      ‖(gramThinR z p Z.1).toEuclideanLin y‖ ^ 2 ≤ Matrix.spectralNorm Z.1 * ‖y‖ ^ 2 := fun y ↦ by
    rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_right,
      ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial,
      show (gramThinR z p Z.1)ᵀ.toEuclideanLin ((gramThinR z p Z.1).toEuclideanLin y) =
        ((gramThinR z p Z.1)ᵀ * gramThinR z p Z.1).toEuclideanLin y by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec], hR]
    calc ⟪y, Z.1.toEuclideanLin y⟫_ℝ ≤ ‖y‖ * ‖Z.1.toEuclideanLin y‖ := real_inner_le_norm _ _
      _ ≤ ‖y‖ * (Matrix.spectralNorm Z.1 * ‖y‖) := mul_le_mul_of_nonneg_left
          ((LinearMap.toContinuousLinearMap Z.1.toEuclideanLin).le_opNorm y) (norm_nonneg y)
      _ = Matrix.spectralNorm Z.1 * ‖y‖ ^ 2 := by ring
  have hspecZ1 : Matrix.spectralNorm Z.1 =
      (z : ℝ) * Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1) := by
    conv_lhs => rw [show Z.1 = (z : ℝ) • (((z : ℝ))⁻¹ • Z.1) by
      rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]]
    change ‖LinearMap.toContinuousLinearMap (((z : ℝ) • (((z : ℝ))⁻¹ • Z.1)).toEuclideanLin)‖ = _
    rw [map_smul, map_smul, norm_smul, Real.norm_of_nonneg hz_pos.le]; rfl
  let a := Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2)
  let b := Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1); let ψ := ‖uTil‖ * ‖vTil‖
  have hψ_le : ψ ≤ (z : ℝ) * M := by
    have ha_nn : 0 ≤ a := norm_nonneg _; have hb_nn : 0 ≤ b := norm_nonneg _
    have hw'_le : ‖w'‖ ≤ a := by
      have h1 := (LinearMap.toContinuousLinearMap ((Z.1 + Z.2)⁻¹ * Z.2).toEuclideanLin).le_opNorm w
      rwa [hw, mul_one] at h1
    have hu2 : ‖uTil‖ ^ 2 ≤ (z : ℝ) * b := by
      have h1 := hnormR_sq u; rwa [hspecZ1, hu, one_pow, mul_one] at h1
    have hv2 : ‖vTil‖ ^ 2 ≤ (z : ℝ) * b * a ^ 2 := (hspecZ1 ▸ hnormR_sq w').trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hw'_le 2) (by positivity))
    exact (le_of_sq_le_sq (by
      calc ψ ^ 2 = ‖uTil‖ ^ 2 * ‖vTil‖ ^ 2 := mul_pow _ _ 2
        _ ≤ ((z : ℝ) * b) * ((z : ℝ) * b * a ^ 2) :=
            mul_le_mul hu2 hv2 (sq_nonneg _) (by positivity)
        _ = ((z : ℝ) * (a * b)) ^ 2 := by ring) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hab_le hz_pos.le)
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · norm_num; exact measureReal_le_one.trans (by norm_num)
  · rcases eq_or_lt_of_le htz with rfl | htz_lt
    · have hae1 : ∀ᵐ Bmat ∂matrixBetaMeasure r t (t - t),
          Bmat = (1 : Matrix (Fin r) (Fin r) ℝ) := by
        rw [Nat.sub_self, matrixBetaMeasure_def, Nat.add_zero, ae_map_iff
          (p := fun Bmat : Matrix (Fin r) (Fin r) ℝ ↦ Bmat = 1)
          (measurable_rowSliceTop t r t).aemeasurable
          (isClosed_eq continuous_id continuous_const).measurableSet]
        exact (ae_isOrthonormalCols_uniformStiefelMeasure hrz).mono fun Q hQ ↦ by
          rw [rowSliceTop_eq_partialGram, partialGram_zero_full]
          exact Matrix.isOrthonormalCols_iff.mp hQ
      rw [Measure.real, measure_mono_null (t := {Bmat | Bmat ≠ 1}) (fun Bmat hB (h1 : Bmat = 1) ↦ by
        change x ≤ _ at hB
        rw [h1, div_self (by positivity : (t : ℝ) ≠ 0), one_smul, sub_self, map_zero,
          LinearMap.zero_apply, inner_zero_right, abs_zero, mul_zero] at hB
        linarith) (ae_iff.mp hae1), ENNReal.toReal_zero]; positivity
    · rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg uTil) (norm_nonneg vTil) : 0 ≤ ψ)
        with hψ0 | hψ_pos
      · have hemp : {Bmat | ((Bmat, Z.1), Z.2) ∈ s0tBilinearSet z t u w x} = ∅ :=
          eq_empty_of_forall_notMem fun Bmat hB ↦ by
            change x ≤ _ at hB; dsimp only at hB; rw [hvTil_eq] at hB
            change x ≤ ((t : ℝ))⁻¹ *
              |⟪uTil, (Bmat - ((t : ℝ) / (z : ℝ)) • 1).toEuclideanLin vTil⟫_ℝ| at hB
            rcases mul_eq_zero.mp hψ0.symm with hu0 | hv0
            · rw [norm_eq_zero.mp hu0] at hB; simp at hB; linarith
            · rw [norm_eq_zero.mp hv0] at hB; simp at hB; linarith
        rw [hemp, measureReal_empty]; positivity
      · have hu_ne : ‖uTil‖ ≠ 0 := fun h ↦ by rw [h, zero_mul] at hψ_pos; exact lt_irrefl 0 hψ_pos
        have hv_ne : ‖vTil‖ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hψ_pos; exact lt_irrefl 0 hψ_pos
        let uHat : EuclideanSpace ℝ (Fin r) := ‖uTil‖⁻¹ • uTil
        let vHat : EuclideanSpace ℝ (Fin r) := ‖vTil‖⁻¹ • vTil
        have huHat : ‖uHat‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hu_ne]
        have hvHat : ‖vHat‖ = 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hv_ne]
        have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht1
        refine (measureReal_mono fun Bmat hB ↦ (?_ : ((t : ℝ) * x) / ψ ≤
          |⟪uHat, (Bmat - ((t : ℝ) / (z : ℝ)) • 1).toEuclideanLin vHat⟫_ℝ|)).trans
          ((measureReal_abs_bilinear_sub_matrixBetaMeasure_ge_le hr1 hrz ht1 htz_lt
            (HasLaw.id (μ := matrixBetaMeasure r t (z - t))) huHat hvHat
            (div_nonneg (mul_nonneg ht_pos.le hx_pos.le) hψ_pos.le)).trans
            (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)))
        · change x ≤ _ at hB; dsimp only at hB; rw [hvTil_eq] at hB
          change x ≤ ((t : ℝ))⁻¹ *
            |⟪uTil, (Bmat - ((t : ℝ) / (z : ℝ)) • 1).toEuclideanLin vTil⟫_ℝ| at hB
          rw [show uTil = ‖uTil‖ • uHat by simp [uHat, smul_smul, mul_inv_cancel₀ hu_ne],
            show vTil = ‖vTil‖ • vHat by simp [vHat, smul_smul, mul_inv_cancel₀ hv_ne],
            map_smul, inner_smul_left, inner_smul_right, starRingEnd_apply, star_trivial,
            ← mul_assoc, abs_mul, abs_of_pos hψ_pos] at hB
          rw [div_le_iff₀ hψ_pos]
          have h1 := mul_le_mul_of_nonneg_left hB ht_pos.le
          rw [← mul_assoc, mul_inv_cancel₀ ht_pos.ne', one_mul, mul_comm ψ] at h1
          exact h1
        · rw [neg_div, neg_mul]; refine neg_le_neg ?_
          rw [div_pow, show ((t : ℝ) * x) ^ 2 = (t : ℝ) ^ 2 * x ^ 2 by ring, ← mul_div_assoc]
          exact le_trans (by field_simp [hz_pos.ne', hM.ne']; exact le_rfl)
            (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hψ_pos)
              (pow_le_pow_left₀ hψ_pos.le hψ_le 2))

private def zPairMat (n p z : ℕ) (M : Matrix (Fin n) (Fin p) ℝ) :
    Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ :=
  (partialGram M 0 z, partialGram M z n)

private def s0tEventMat {n p : ℕ} (z t : ℕ) (u w : EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    Set (Matrix (Fin n) (Fin p) ℝ) :=
  {M | x ≤ ((t : ℝ))⁻¹ *
    |⟪u, ((partialGram M 0 t - ((t : ℝ) / (z : ℝ)) • partialGram M 0 z) *
      (partialGram M 0 n)⁻¹ * partialGram M z n).toEuclideanLin w⟫_ℝ|}

private theorem measurable_zPairMat (n p z : ℕ) : Measurable (zPairMat n p z) := by
  unfold zPairMat; simp_rw [partialGram_def]; fun_prop

private theorem measurableSet_s0tEventMat {n p : ℕ} (z t : ℕ)
    (u w : EuclideanSpace ℝ (Fin p)) (x : ℝ) :
    MeasurableSet (s0tEventMat (n := n) z t u w x) := by
  refine measurableSet_le measurable_const ?_
  simp only [partialGram_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]; fun_prop

private theorem stdGaussian_s0t_inter_preimage_le {n p z t : ℕ} (htz : t ≤ z) (hzn : z ≤ n)
    (u w : EuclideanSpace ℝ (Fin p)) (x : ℝ)
    {T : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ)} (hT : MeasurableSet T)
    {g : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ → ℝ} (hg : Measurable g)
    {C : ℝ} (hbd : ∀ Z, 0 ≤ g Z ∧ g Z ≤ C)
    (hfib : ∀ Z, (gramThinR z p Z.1)ᵀ * gramThinR z p Z.1 = Z.1 → Z ∈ T →
      (matrixBetaMeasure (min z p) t (z - t)).real
        {Bmat | ((Bmat, Z.1), Z.2) ∈ s0tBilinearSet z t u w x} ≤ g Z) :
    (stdGaussianMatrix n p).real (s0tEventMat z t u w x ∩ zPairMat n p z ⁻¹' T) ≤
      ∫ M in zPairMat n p z ⁻¹' T, g (zPairMat n p z M) ∂stdGaussianMatrix n p := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hzn
  let topM : Matrix (Fin (z + m)) (Fin p) ℝ → Matrix (Fin z) (Fin p) ℝ :=
    fun M ↦ M.submatrix (Fin.castAdd m) id
  let botM : Matrix (Fin (z + m)) (Fin p) ℝ → Matrix (Fin m) (Fin p) ℝ :=
    fun M ↦ M.submatrix (Fin.natAdd z) id
  have htop_meas : Measurable topM :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Matrix.measurable_apply
  have hbot_meas : Measurable botM :=
    Measurable.of_eval fun i ↦ Measurable.of_eval fun j ↦ Matrix.measurable_apply
  have hpG : ∀ M : Matrix (Fin (z + m)) (Fin p) ℝ,
      partialGram M 0 t = partialGram (topM M) 0 t ∧
        partialGram M 0 z = (topM M)ᵀ * topM M ∧
        partialGram M z (z + m) = (botM M)ᵀ * botM M := fun M ↦ by
    have hslice : ∀ k ≤ z, partialGram M 0 k = partialGram (topM M) 0 k := fun k hkz ↦ by
      rw [partialGram_def, partialGram_def, show Finset.univ.filter
          (fun i : Fin (z + m) ↦ 0 ≤ i.val ∧ i.val < k) = Finset.map
          ⟨Fin.castAdd m, Fin.castAdd_injective z m⟩
          (Finset.univ.filter fun i : Fin z ↦ 0 ≤ i.val ∧ i.val < k) by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.zero_le, Finset.mem_map]
        exact ⟨fun hik ↦ ⟨⟨i.val, lt_of_lt_of_le hik hkz⟩, hik, by ext; rfl⟩,
          fun ⟨j, hj, hij⟩ ↦ hij ▸ hj⟩, Finset.sum_map]; rfl
    refine ⟨hslice t htz, (hslice z le_rfl).trans (partialGram_zero_full _), ?_⟩
    ext j₁ j₂; rw [partialGram_def, show Finset.univ.filter
        (fun i : Fin (z + m) ↦ z ≤ i.val ∧ i.val < z + m) =
        Finset.map ⟨Fin.natAdd z, Fin.natAdd_injective m z⟩ Finset.univ by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, and_true,
        Finset.mem_map]
      exact ⟨fun hzi ↦ ⟨⟨i.val - z, by omega⟩, by ext; dsimp; omega⟩,
        fun ⟨k, hk⟩ ↦ by rw [← hk]; dsimp; omega⟩, Finset.sum_map]
    simp [botM, Matrix.sum_apply, Matrix.vecMulVec_apply, Matrix.mul_apply]
  let bFn := fun M₁ : Matrix (Fin z) (Fin p) ℝ ↦ rowSliceTop t (qrQ M₁)
  let g₁ := fun M₁ : Matrix (Fin z) (Fin p) ℝ ↦ M₁ᵀ * M₁
  let g₂ := fun M₂ : Matrix (Fin m) (Fin p) ℝ ↦ M₂ᵀ * M₂
  have hb_meas : Measurable bFn := (measurable_rowSliceTop z (min z p) t).comp (measurable_qrQ z p)
  have hg₁_meas : Measurable g₁ := by dsimp only [g₁]; fun_prop
  have hg₂_meas : Measurable g₂ := by dsimp only [g₂]; fun_prop
  let β := matrixBetaMeasure (min z p) t (z - t)
  let ν₁ := (stdGaussianMatrix z p).map g₁; let ν₂ := (stdGaussianMatrix m p).map g₂
  have : IsProbabilityMeasure ν₁ :=
    (Measure.isProbabilityMeasure_map_iff hg₁_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure ν₂ :=
    (Measure.isProbabilityMeasure_map_iff hg₂_meas.aemeasurable).mpr inferInstance
  have hsplit_mp := measurePreserving_splitRows_stdGaussianMatrix z m p
  let φ : Matrix (Fin (z + m)) (Fin p) ℝ →
      (Matrix (Fin (min z p)) (Fin (min z p)) ℝ × Matrix (Fin p) (Fin p) ℝ) ×
        Matrix (Fin p) (Fin p) ℝ :=
    fun M ↦ ((bFn (topM M), partialGram M 0 z), partialGram M z (z + m))
  have hφ_meas : Measurable φ :=
    ((hb_meas.comp htop_meas).prodMk ((measurable_fst.comp (measurable_zPairMat (z + m) p z)))
      ).prodMk (measurable_snd.comp (measurable_zPairMat (z + m) p z))
  have hφ_map : (stdGaussianMatrix (z + m) p).map φ = (β.prod ν₁).prod ν₂ := by
    have hBG₁ : (stdGaussianMatrix z p).map (fun M₁ ↦ (bFn M₁, g₁ M₁)) = β.prod ν₁ := by
      have hind := (indepFun_iff_map_prod_eq_prod_map_map hb_meas.aemeasurable
        hg₁_meas.aemeasurable).mp
        (indepFun_rowSliceTop_qrQ_gram_stdGaussianMatrix t (HasLaw.id (μ := stdGaussianMatrix z p)))
      have hlaw := (hasLaw_rowSliceTop_qrQ_stdGaussianMatrix htz
        (HasLaw.id (μ := stdGaussianMatrix z p))).map_eq
      dsimp only [id] at hind hlaw; exact hind.trans (by rw [hlaw])
    rw [show φ = Prod.map (fun M₁ ↦ (bFn M₁, g₁ M₁)) g₂ ∘ fun M ↦ (topM M, botM M) from
        funext fun M ↦ by obtain ⟨_, h0z, hzm⟩ := hpG M; simp [φ, h0z, hzm, g₁, g₂],
      ← Measure.map_map ((hb_meas.prodMk hg₁_meas).prodMap hg₂_meas) (htop_meas.prodMk hbot_meas),
      hsplit_mp.map_eq, ← Measure.map_prod_map _ _ (hb_meas.prodMk hg₁_meas) hg₂_meas, hBG₁]
  have hZ_map : (stdGaussianMatrix (z + m) p).map (zPairMat (z + m) p z) = ν₁.prod ν₂ := by
    rw [show zPairMat (z + m) p z = Prod.map g₁ g₂ ∘ fun M ↦ (topM M, botM M) from
        funext fun M ↦ by obtain ⟨_, h0z, hzm⟩ := hpG M; simp [zPairMat, h0z, hzm, g₁, g₂],
      ← Measure.map_map (hg₁_meas.prodMap hg₂_meas) (htop_meas.prodMk hbot_meas),
      hsplit_mp.map_eq, ← Measure.map_prod_map _ _ hg₁_meas hg₂_meas]
  have hX₁_law : HasLaw topM (stdGaussianMatrix z p) (stdGaussianMatrix (z + m) p) :=
    ⟨htop_meas.aemeasurable, by
      change (stdGaussianMatrix (z + m) p).map (Prod.fst ∘ fun M ↦ (topM M, botM M)) = _
      rw [← Measure.map_map measurable_fst (htop_meas.prodMk hbot_meas), hsplit_mp.map_eq]
      exact Measure.fst_prod⟩
  let S := s0tBilinearSet z t u w x ∩ (fun q ↦ (q.1.2, q.2)) ⁻¹' T
  have hS : MeasurableSet S :=
    (measurableSet_s0tBilinearSet z t u w x).inter ((measurable_snd.comp measurable_fst).prodMk
      measurable_snd hT)
  have hinter_ae : (s0tEventMat z t u w x ∩ zPairMat (z + m) p z ⁻¹' T :
      Set (Matrix (Fin (z + m)) (Fin p) ℝ)) =ᵐ[stdGaussianMatrix (z + m) p] φ ⁻¹' S := by
    refine Filter.eventuallyEqSet_iff.mpr ?_
    filter_upwards [ae_qr_exists_unique hX₁_law, ae_qrRRightInv_spec t hX₁_law]
      with M ⟨hQ, _, _, _, hrec, _⟩ ⟨_, _, hpgram⟩
    obtain ⟨h0t, h0z, _⟩ := hpG M
    have hR_gram : (qrR (topM M))ᵀ * qrR (topM M) = partialGram M 0 z := by
      rw [h0z]; conv_rhs => rw [hrec, hQ.transpose_mul_self_mul]
    have hdiff : partialGram M 0 t - ((t : ℝ) / (z : ℝ)) • partialGram M 0 z =
        (qrR (topM M))ᵀ * (bFn (topM M) - ((t : ℝ) / (z : ℝ)) • 1) * qrR (topM M) := by
      rw [h0t, ← hpgram, ← hR_gram]
      simp [bFn, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
    simp only [Set.mem_inter_iff, Set.mem_preimage, S, φ, zPairMat]
    refine and_congr ?_ Iff.rfl; change x ≤ _ ↔ x ≤ _
    rw [hdiff, (partialGram_add M (Nat.zero_le z) hzn).symm,
      show gramThinR z p (partialGram M 0 z) = qrR (topM M) by rw [h0z, gramThinR_gram_eq_qrR]]
    let Rt := (qrR (topM M))ᵀ
    let D := bFn (topM M) - ((t : ℝ) / (z : ℝ)) • (1 : Matrix (Fin (min z p)) (Fin (min z p)) ℝ)
    let K := qrR (topM M) * (partialGram M 0 z + partialGram M z (z + m))⁻¹ *
      partialGram M z (z + m)
    rw [show (Rt * D * qrR (topM M)) * (partialGram M 0 z + partialGram M z (z + m))⁻¹ *
          partialGram M z (z + m) = Rt * (D * K) by simp [Rt, D, K, Matrix.mul_assoc],
      show (Rt * (D * K)).toEuclideanLin w =
        Rt.toEuclideanLin (D.toEuclideanLin (K.toEuclideanLin w)) by
        simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec],
      show Rt = (qrR (topM M)).conjTranspose by
        simp [Rt, Matrix.conjTranspose_eq_transpose_of_trivial],
      Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right]
  have hR_ν₁ : ∀ᵐ Z₁ ∂ν₁, (gramThinR z p Z₁)ᵀ * gramThinR z p Z₁ = Z₁ := by
    have hm_R := measurable_gramThinR z p
    have hm_eq : MeasurableSet {Z₁ : Matrix (Fin p) (Fin p) ℝ |
        (gramThinR z p Z₁)ᵀ * gramThinR z p Z₁ = Z₁} :=
      measurableSet_eq_fun (by fun_prop) measurable_id
    refine (ae_map_iff hg₁_meas.aemeasurable hm_eq).mpr ?_
    exact (ae_qr_exists_unique (HasLaw.id (μ := stdGaussianMatrix z p))).mono
      fun M₁ ⟨hQ, _, _, _, hrec, _⟩ ↦ by
        dsimp only [id] at hQ hrec
        change (gramThinR z p (M₁ᵀ * M₁))ᵀ * gramThinR z p (M₁ᵀ * M₁) = M₁ᵀ * M₁
        rw [gramThinR_gram_eq_qrR]; conv_rhs => rw [hrec, hQ.transpose_mul_self_mul]
  let oneS : (Matrix (Fin (min z p)) (Fin (min z p)) ℝ × Matrix (Fin p) (Fin p) ℝ) ×
    Matrix (Fin p) (Fin p) ℝ → ℝ := 1
  have hintS : Integrable (S.indicator oneS) ((β.prod ν₁).prod ν₂) :=
    (integrable_const (1 : ℝ)).indicator hS
  have hint_g : Integrable (T.indicator g) (ν₁.prod ν₂) :=
    ((integrable_const (max C 0)).mono' hg.aestronglyMeasurable
      (Filter.Eventually.of_forall fun Z ↦ by
        rw [Real.norm_of_nonneg (hbd Z).1]; exact (hbd Z).2.trans (le_max_left C 0))).indicator hT
  rw [Measure.real, measure_congr hinter_ae, ← Measure.map_apply hφ_meas hS, hφ_map,
    ← Measure.real, ← integral_indicator_one hS,
    show ∫ q, S.indicator 1 q ∂(β.prod ν₁).prod ν₂ = ∫ q, S.indicator oneS q ∂(β.prod ν₁).prod ν₂
      from rfl,
    integral_prod_symm (S.indicator oneS) hintS]
  have hrhs_eq : ∫ M in zPairMat (z + m) p z ⁻¹' T, g (zPairMat (z + m) p z M)
        ∂stdGaussianMatrix (z + m) p = ∫ Z₂, ∫ Z₁, T.indicator g (Z₁, Z₂) ∂ν₁ ∂ν₂ := by
    rw [← integral_indicator ((measurable_zPairMat (z + m) p z) hT),
      show (zPairMat (z + m) p z ⁻¹' T).indicator (fun M ↦ g (zPairMat (z + m) p z M)) =
        fun M ↦ T.indicator g (zPairMat (z + m) p z M) by
        funext M; by_cases hM : zPairMat (z + m) p z M ∈ T <;> simp [hM],
      ← integral_map (measurable_zPairMat (z + m) p z).aemeasurable
        (hZ_map ▸ hint_g.aestronglyMeasurable), hZ_map, integral_prod_symm (T.indicator g) hint_g]
  rw [hrhs_eq]
  refine integral_mono_ae hintS.integral_prod_right hint_g.integral_prod_right ?_
  filter_upwards [hintS.prod_left_ae, hint_g.prod_left_ae] with Z₂ hS_Z₂ hg_Z₂
  rw [integral_prod_symm _ hS_Z₂]
  refine integral_mono_ae hS_Z₂.integral_prod_right hg_Z₂ (hR_ν₁.mono fun Z₁ hRZ₁ ↦ ?_)
  dsimp only; by_cases hZT : (Z₁, Z₂) ∈ T
  · have hslice : (fun Bmat ↦ S.indicator oneS ((Bmat, Z₁), Z₂)) =
        {Bmat | ((Bmat, Z₁), Z₂) ∈ s0tBilinearSet z t u w x}.indicator 1 := by
      funext Bmat
      by_cases hB : ((Bmat, Z₁), Z₂) ∈ s0tBilinearSet z t u w x <;> simp [S, oneS, hZT, hB]
    have hm_fib : MeasurableSet {Bmat | ((Bmat, Z₁), Z₂) ∈ s0tBilinearSet z t u w x} :=
      ((measurable_id.prodMk measurable_const).prodMk measurable_const)
        (measurableSet_s0tBilinearSet z t u w x)
    rw [hslice, integral_indicator_one hm_fib, Set.indicator_of_mem hZT]
    exact hfib (Z₁, Z₂) hRZ₁ hZT
  · rw [show (fun Bmat ↦ S.indicator oneS ((Bmat, Z₁), Z₂)) = 0 by funext Bmat; simp [S, hZT],
      Pi.zero_def, integral_const, smul_zero, Set.indicator_of_notMem hZT]

/-- **Lemma 10 (`\label{lem:S0t-S0z}`, conditional tail bound, `cpreg.tex:1355-1357`)**:
for `X ~ stdGaussianMatrix n p`, `1 ≤ t ≤ z ≤ n`, unit `u, w ∈ ℝ^p`, and `0 ≤ x`,
the conditional probability given `(S_{0,z}, S_{z,n})` satisfies the sub-Gaussian bound. -/
theorem lem_S0t_S0z_condExp {Ω : Type*} [m₀ : MeasurableSpace Ω] {μ : Measure Ω} {n p z t : ℕ}
    {X : Ω → Matrix (Fin n) (Fin p) ℝ} (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hz1 : 1 ≤ z) (hzn : z ≤ n) (ht1 : 1 ≤ t) (htz : t ≤ z)
    {u w : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {x : ℝ} (hx : 0 ≤ x) :
    let mZ : MeasurableSpace Ω :=
      MeasurableSpace.comap (fun ω ↦ (partialGram (X ω) 0 z, partialGram (X ω) z n))
        inferInstance
    let E : Set Ω := {ω | x ≤ ((t : ℝ))⁻¹ *
      |⟪u, ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
        (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin w⟫_ℝ|}
    ∀ᵐ ω ∂μ, μ[E.indicator (1 : Ω → ℝ) | mZ] ω ≤
      52 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) /
        (8 * (z : ℝ) *
          (Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n)) ^ 2 *
          (Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z)) ^ 2)) := by
  dsimp only
  let Zpair := fun ω ↦ zPairMat n p z (X ω)
  let E : Set Ω := X ⁻¹' s0tEventMat z t u w x
  change ∀ᵐ ω ∂μ, μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Zpair inferInstance] ω ≤ _
  have : IsProbabilityMeasure μ := hX.isProbabilityMeasure
  by_cases hmZ : MeasurableSpace.comap Zpair inferInstance ≤ m₀
  · have hZ_meas : Measurable Zpair := measurable_iff_comap_le.mpr hmZ
    let g : Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ → ℝ := fun Z ↦
      52 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) /
        (8 * (z : ℝ) * (Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2)) ^ 2 *
          (Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1)) ^ 2))
    have hg_meas : Measurable g := by dsimp only [g]; fun_prop
    have hbd : ∀ Z, 0 ≤ g Z ∧ g Z ≤ 52 := fun Z ↦ ⟨by positivity, by
      have hexp := Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (by positivity : 0 ≤ (t : ℝ) ^ 2 * x ^ 2))
        (by positivity : 0 ≤ 8 * (z : ℝ) * (Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2)) ^ 2 *
          (Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1)) ^ 2))
      linarith⟩
    have hfib : ∀ Z, (gramThinR z p Z.1)ᵀ * gramThinR z p Z.1 = Z.1 →
        (matrixBetaMeasure (min z p) t (z - t)).real
          {Bmat | ((Bmat, Z.1), Z.2) ∈ s0tBilinearSet z t u w x} ≤ g Z := fun Z hRZ ↦ by
      let M := Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2) *
        Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1)
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      rcases eq_or_lt_of_le (mul_nonneg (norm_nonneg _) (norm_nonneg _) : 0 ≤ M) with hM0 | hM_pos
      · have hden : 8 * (z : ℝ) * (Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2)) ^ 2 *
            (Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1)) ^ 2 = 0 := by
          have hM0' : M = 0 := hM0.symm
          calc 8 * (z : ℝ) * (Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2)) ^ 2 *
                (Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1)) ^ 2
              = 8 * (z : ℝ) * M ^ 2 := by dsimp only [M]; ring
            _ = 0 := by rw [hM0']; ring
        dsimp only [g]; rw [hden, div_zero, Real.exp_zero, mul_one]
        exact measureReal_le_one.trans (by norm_num)
      · refine (fiber_s0t_bound_of_mul_le hz1 ht1 htz hu hw hx hM_pos hRZ le_rfl).trans
          ((four_exp_le_fiftyTwo_exp (A := (t : ℝ) ^ 2 * x ^ 2) (D := (z : ℝ) * M ^ 2)
            (by positivity) (by positivity)).trans_eq ?_)
        dsimp only [g, M]; congr 2; ring
    have hE₀_meas := measurableSet_s0tEventMat (n := n) z t u w x
    let oneM : Matrix (Fin n) (Fin p) ℝ → ℝ := 1
    have hintE : Integrable (E.indicator (1 : Ω → ℝ)) μ := by
      have h1 : Integrable ((s0tEventMat (n := n) z t u w x).indicator oneM)
          (stdGaussianMatrix n p) := (integrable_const (1 : ℝ)).indicator hE₀_meas
      rw [← hX.map_eq] at h1
      exact ((integrable_map_measure h1.aestronglyMeasurable hX.aemeasurable).mp h1).congr
        (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : X ω ∈ s0tEventMat z t u w x <;> simp [E, oneM, h])
    let gΩ : Ω → ℝ := fun ω ↦ g (Zpair ω)
    have hgΩ_int : Integrable gΩ μ :=
      (integrable_const (52 : ℝ)).mono' (hg_meas.comp hZ_meas).aestronglyMeasurable
        (Filter.Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (hbd (Zpair ω)).1]; exact (hbd (Zpair ω)).2)
    let diff : Ω → ℝ := fun ω ↦
      gΩ ω - μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Zpair inferInstance] ω
    have hdiff_sm : StronglyMeasurable[MeasurableSpace.comap Zpair inferInstance] diff :=
      (hg_meas.stronglyMeasurable.comp_measurable (comap_measurable Zpair)).sub
        stronglyMeasurable_condExp
    have hae_trim : 0 ≤ᵐ[μ.trim hmZ] diff := by
      refine ae_nonneg_of_forall_setIntegral_nonneg
        ((hgΩ_int.sub integrable_condExp).trim hmZ hdiff_sm) fun s hs _ ↦ ?_
      have hs0 : MeasurableSet (s : Set Ω) := hmZ _ hs
      rcases hs with ⟨T, hT, rfl⟩
      have hs_mZ : MeasurableSet[MeasurableSpace.comap Zpair inferInstance] (Zpair ⁻¹' T) :=
        ⟨T, hT, rfl⟩
      rw [← setIntegral_trim hmZ hdiff_sm hs_mZ,
        integral_sub hgΩ_int.integrableOn integrable_condExp.integrableOn,
        setIntegral_condExp hmZ hintE hs_mZ]
      have hle := stdGaussian_s0t_inter_preimage_le (n := n) htz hzn u w x hT hg_meas hbd
        fun Z hRZ _ ↦ hfib Z hRZ
      have hZT_meas : MeasurableSet (zPairMat n p z ⁻¹' T) := (measurable_zPairMat n p z) hT
      have hlhs : ∫ ω in Zpair ⁻¹' T, E.indicator (1 : Ω → ℝ) ω ∂μ =
          (stdGaussianMatrix n p).real (s0tEventMat z t u w x ∩ zPairMat n p z ⁻¹' T) := by
        have h_ind_meas : Measurable
            ((s0tEventMat (n := n) z t u w x ∩ zPairMat n p z ⁻¹' T).indicator oneM) :=
          measurable_one.indicator (hE₀_meas.inter hZT_meas)
        rw [← integral_indicator hs0,
          show (Zpair ⁻¹' T).indicator (E.indicator (1 : Ω → ℝ)) =
            fun ω ↦ (s0tEventMat z t u w x ∩ zPairMat n p z ⁻¹' T).indicator oneM (X ω) by
            funext ω; by_cases h1 : zPairMat n p z (X ω) ∈ T <;>
              by_cases h2 : X ω ∈ s0tEventMat z t u w x <;> simp [Zpair, E, oneM, h1, h2],
          ← integral_map hX.aemeasurable h_ind_meas.aestronglyMeasurable, hX.map_eq,
          show oneM = 1 from rfl, integral_indicator_one (hE₀_meas.inter hZT_meas)]
      have hrhs : ∫ M in zPairMat n p z ⁻¹' T, g (zPairMat n p z M) ∂stdGaussianMatrix n p =
          ∫ ω in Zpair ⁻¹' T, gΩ ω ∂μ := by
        have h_g_meas : Measurable
            ((zPairMat n p z ⁻¹' T).indicator (fun M ↦ g (zPairMat n p z M))) :=
          (hg_meas.comp (measurable_zPairMat n p z)).indicator hZT_meas
        rw [← integral_indicator hZT_meas, ← hX.map_eq,
          integral_map hX.aemeasurable h_g_meas.aestronglyMeasurable, ← integral_indicator hs0]
        exact integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
          by_cases h : zPairMat n p z (X ω) ∈ T <;> simp [Zpair, gΩ, h])
      linarith
    have hbad_mZ : MeasurableSet[MeasurableSpace.comap Zpair inferInstance] {ω | ¬ 0 ≤ diff ω} :=
      (hdiff_sm.measurable measurableSet_Ici).compl
    refine (ae_iff.mpr (by rw [← trim_measurableSet_eq hmZ hbad_mZ]; exact ae_iff.mp hae_trim)).mono
      fun ω hω ↦ ?_
    have hge : 0 ≤ g (zPairMat n p z (X ω)) -
        μ[E.indicator (1 : Ω → ℝ) | MeasurableSpace.comap Zpair inferInstance] ω := hω
    dsimp only [g, zPairMat] at hge
    rw [partialGram_add (X ω) (Nat.zero_le z) hzn] at hge; linarith
  · rw [condExp_of_not_le hmZ]
    exact Filter.Eventually.of_forall fun _ ↦ by simp only [Pi.zero_apply]; positivity

/-- **Lemma 10 (`\label{lem:S0t-S0z}`, sharp `4 exp` intersection bound on `Ω_ν`,
`cpreg.tex:876-877, 1384-1387`)**: unconditional probability bound on `E ∩ Ω_ν`. -/
theorem measureReal_S0t_S0z_inter_le_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p z t : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hz1 : 1 ≤ z) (hzn : z ≤ n) (ht1 : 1 ≤ t) (htz : t ≤ z)
    {u w : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    let E : Set Ω := {ω | x ≤ ((t : ℝ))⁻¹ *
      |⟪u, ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
        (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin w⟫_ℝ|}
    let OmegaNu : Set Ω := {ω |
      Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
        Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤ ν}
    μ.real (E ∩ OmegaNu) ≤
      4 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) / ((z : ℝ) * ν ^ 2)) := by
  intro E OmegaNu
  let T : Set (Matrix (Fin p) (Fin p) ℝ × Matrix (Fin p) (Fin p) ℝ) :=
    {Z | Matrix.spectralNorm ((Z.1 + Z.2)⁻¹ * Z.2) * Matrix.spectralNorm (((z : ℝ))⁻¹ • Z.1) ≤ ν}
  have hT : MeasurableSet T := measurableSet_le (by fun_prop) measurable_const
  let c := 4 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) / ((z : ℝ) * ν ^ 2))
  have hc_nn : 0 ≤ c := by positivity
  have hmeas_inter : MeasurableSet (s0tEventMat (n := n) z t u w x ∩ zPairMat n p z ⁻¹' T) :=
    (measurableSet_s0tEventMat z t u w x).inter ((measurable_zPairMat n p z) hT)
  have hpre : E ∩ OmegaNu = X ⁻¹' (s0tEventMat z t u w x ∩ zPairMat n p z ⁻¹' T) := by
    ext ω; simp [E, OmegaNu, s0tEventMat, zPairMat, T,
      (partialGram_add (X ω) (Nat.zero_le z) hzn).symm]
  rw [hpre, Measure.real, ← Measure.map_apply_of_aemeasurable hX.aemeasurable hmeas_inter,
    hX.map_eq, ← Measure.real]
  refine (stdGaussian_s0t_inter_preimage_le htz hzn u w x hT measurable_const
    (C := c) (fun _ ↦ ⟨hc_nn, le_rfl⟩)
    (fun Z hRZ hZT ↦ fiber_s0t_bound_of_mul_le hz1 ht1 htz hu hw hx hν hRZ hZT)).trans ?_
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, ← Measure.real]
  exact mul_le_of_le_one_left hc_nn measureReal_le_one

/-- **Lemma 10 (`\label{lem:S0t-S0z}`, `52 exp(- t^2 x^2 / (8 z ν^2))` bound on `E ∩ Ω_ν`,
`cpreg.tex:876-877, 1357`)**: form directly matching the printed constants in Lemma 10 and
Proposition 1. -/
theorem measureReal_S0t_S0z_inter_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {n p z t : ℕ} {X : Ω → Matrix (Fin n) (Fin p) ℝ}
    (hX : HasLaw X (stdGaussianMatrix n p) μ)
    (hz1 : 1 ≤ z) (hzn : z ≤ n) (ht1 : 1 ≤ t) (htz : t ≤ z)
    {u w : EuclideanSpace ℝ (Fin p)} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    {ν x : ℝ} (hν : 0 < ν) (hx : 0 ≤ x) :
    let E : Set Ω := {ω | x ≤ ((t : ℝ))⁻¹ *
      |⟪u, ((partialGram (X ω) 0 t - ((t : ℝ) / (z : ℝ)) • partialGram (X ω) 0 z) *
        (partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n).toEuclideanLin w⟫_ℝ|}
    let OmegaNu : Set Ω := {ω |
      Matrix.spectralNorm ((partialGram (X ω) 0 n)⁻¹ * partialGram (X ω) z n) *
        Matrix.spectralNorm (((z : ℝ))⁻¹ • partialGram (X ω) 0 z) ≤ ν}
    μ.real (E ∩ OmegaNu) ≤
      52 * Real.exp (-((t : ℝ) ^ 2 * x ^ 2) / (8 * (z : ℝ) * ν ^ 2)) := by
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
  refine (measureReal_S0t_S0z_inter_le_four hX hz1 hzn ht1 htz hu hw hν hx).trans ?_
  simpa [mul_assoc] using four_exp_le_fiftyTwo_exp (A := (t : ℝ) ^ 2 * x ^ 2)
    (D := (z : ℝ) * ν ^ 2) (by positivity) (by positivity)

end Papers.arxiv_2208_06326

end

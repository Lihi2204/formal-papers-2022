module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Álvarez-Vizoso, Carlos Beltrán,
   Diego Cuevas, Ignacio Santamarıa, Vit Tucek, Gunnar Peters, "Statistical characterization of
   the chordal product determinant of Grassmannian codes", arXiv:2210.02125 (v1),
   https://arxiv.org/abs/2210.02125. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_02125.GaussianDeterminant
public import TauCeti.LinearAlgebra.Complex.Determinant
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Affine-Chart Integration on the Complex Grassmannian (`arXiv:2210.02125v1`)

This module formalizes Appendix A (`appendix.tex`) and the affine-chart integration identity of
Section 2 (`Gilbert.tex`) of:
* Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría, Vít Tuček, and
  Gunnar Peters, *"Statistical characterization of the chordal product determinant of Grassmannian
  codes"*, `arXiv:2210.02125v1` (2022).

## Main Results

1. **Affine-chart block-triangular disintegration**: under the parameterization
   $G = \binom{B}{\tilde A B}$ on $\mathbb{C}^{T \times M} \cong \mathbb{C}^{M \times M} \times
   \mathbb{C}^{(T-M)\times M}$, the complex Lebesgue measure transforms with real Jacobian
   $|\det B|^{2(T-M)}$.
2. **Lemma 1 (, Appendix A)**:
   `lintegral_one_div_det_one_add_rpow_eq_grassmannianVolume` proves
   $$\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
   \frac{1}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A =
   \mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T)) =
   \frac{\pi^{M(T-M)} \prod_{j=0}^{M-1} j!}{\prod_{j=0}^{M-1} (T - 1 - j)!}.$$
3. **Proposition 1 (, Appendix A, `appendix.tex:15–42`)**:
   `lintegral_grassmannianHaarProb_eq_affineChart`,
   `lintegral_grassmannianVolumeMeasure_eq_affineChart` (`appendix.tex:27`),
   `map_affineChartGrassmannian_withDensity_eq_grassmannianHaarProb`,
   `integral_grassmannianHaarProb_eq_affineChart`, `integral_grassmannianHaarProb_eq_stiefelChart`,
   `integral_grassmannianVolumeMeasure_eq_affineChart` (`appendix.tex:27`), and
   `integral_grassmannianVolumeMeasure_eq_stiefelChart` (`appendix.tex:29`) establish the
   affine-chart integration formulas on $\mathbb{G}r(M, \mathbb{C}^T)$, while
   `complexMatrixTDensity` and `affineChartDensity_eq_complexMatrixTDensity_nu_one`
   (, `appendix.tex:15–18, 21–24`, using $n \times p$ dimensions
   matching $I_p + X^H X$ and $\tilde A \in \mathbb{C}^{(T-M)\times M}$) identify the density with
   the complex matrix-variate $t$-distribution for $\nu = 1$.
4. **Affine-chart moment integral identity (`Gilbert.tex:270`, proof of Theorem 1)**:
   `lintegral_det_div_det_one_add_rpow` evaluates
   $$\frac{1}{\mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T))}
   \int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
   \frac{\det(\tilde A^H \tilde A)^p}{\det(I_M + \tilde A^H \tilde A)^{T + p}} \, d\tilde A =
   \prod_{j=0}^{M-1} \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}$$
   for $2M \le T$ and $p > 2M - T - 1$.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open MeasureTheory ProbabilityTheory Filter Complex Matrix Submodule Module TauCeti
open TauCeti.finiteGrassmannian TauCeti.Probability
open scoped Matrix MatrixOrder ComplexOrder ENNReal RealInnerProductSpace

noncomputable section

variable {M T : ℕ}

/-! ### 1. Complex Matrix Lebesgue Jacobians and Row-Block Splitting -/

private lemma map_mul_right_volume_matrix_complex {r M : ℕ} (B : Matrix (Fin M) (Fin M) ℂ)
    (hB : B.det ≠ 0) :
    Measure.map (fun X : Matrix (Fin r) (Fin M) ℂ ↦ X * B) volume =
      ENNReal.ofReal ((Complex.normSq B.det)⁻¹ ^ r) •
        (volume : Measure (Matrix (Fin r) (Fin M) ℂ)) := by
  let L : (Fin M → ℂ) →ₗ[ℝ] (Fin M → ℂ) := (Bᵀ.mulVecLin).restrictScalars ℝ
  have hdet : LinearMap.det L = Complex.normSq B.det := by
    rw [LinearMap.det_restrictScalars_eq_normSq]
    change Complex.normSq (Matrix.toLin' Bᵀ).det = Complex.normSq B.det
    rw [LinearMap.det_toLin', Matrix.det_transpose]
  have hdet_pos : 0 < Complex.normSq B.det := Complex.normSq_pos.mpr hB
  have hrow : Measure.map Bᵀ.mulVecLin (volume : Measure (Fin M → ℂ)) =
      ENNReal.ofReal (Complex.normSq B.det)⁻¹ • (volume : Measure (Fin M → ℂ)) := by
    change Measure.map L (volume : Measure (Fin M → ℂ)) = _
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume (by rw [hdet]; exact hdet_pos.ne'),
      hdet, abs_of_pos (inv_pos.mpr hdet_pos)]
  have hsf : SigmaFinite (Measure.map Bᵀ.mulVecLin (volume : Measure (Fin M → ℂ))) := by
    rw [hrow, ← ENNReal.coe_toNNReal ENNReal.ofReal_ne_top, Measure.coe_nnreal_smul]
    infer_instance
  have hlin_meas : Measurable (Bᵀ.mulVecLin : (Fin M → ℂ) → (Fin M → ℂ)) :=
    (continuous_const.matrix_mulVec continuous_id).measurable
  let fRow : (Fin r → Fin M → ℂ) → (Fin r → Fin M → ℂ) :=
    fun f i ↦ Bᵀ.mulVecLin (f i)
  have hfRow : Measurable fRow :=
    Measurable.of_eval fun i ↦ hlin_meas.comp (measurable_pi_apply i)
  have hpi : Measure.map fRow
      (Measure.pi fun _ : Fin r ↦ (volume : Measure (Fin M → ℂ))) =
      ENNReal.ofReal ((Complex.normSq B.det)⁻¹ ^ r) •
        (Measure.pi fun _ : Fin r ↦ (volume : Measure (Fin M → ℂ))) := by
    dsimp only [fRow]
    rw [Measure.pi_map_pi (fun _ ↦ hlin_meas.aemeasurable)]
    refine Measure.pi_eq fun s hs ↦ ?_
    simp only [smul_apply, smul_eq_mul, Measure.pi_pi, hrow, Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [ENNReal.ofReal_pow (inv_nonneg.mpr hdet_pos.le)]
  have hof := Matrix.volume_preserving_ofMeasurableEquiv (Fin r) (Fin M) ℂ
  have hcomm : (fun X : Matrix (Fin r) (Fin M) ℂ ↦ X * B) ∘
      Matrix.ofMeasurableEquiv (Fin r) (Fin M) ℂ =
      Matrix.ofMeasurableEquiv (Fin r) (Fin M) ℂ ∘ fRow := by
    funext f; ext i j
    simp only [Function.comp_apply, Matrix.ofMeasurableEquiv_apply, Matrix.mul_apply,
      Matrix.of_apply, fRow, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]
    exact Finset.sum_congr rfl fun l _ ↦ mul_comm _ _
  have hmul_meas : Measurable (fun X : Matrix (Fin r) (Fin M) ℂ ↦ X * B) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [← hof.map_eq,
    Measure.map_map hmul_meas (Matrix.ofMeasurableEquiv (Fin r) (Fin M) ℂ).measurable, hcomm,
    ← Measure.map_map (Matrix.ofMeasurableEquiv (Fin r) (Fin M) ℂ).measurable hfRow]
  simp only [volume_pi] at hpi ⊢
  rw [hpi, Measure.map_smul _ (Matrix.ofMeasurableEquiv (Fin r) (Fin M) ℂ).measurable.aemeasurable]

private def transposeMeasurableEquivComplex (r M : ℕ) :
    Matrix (Fin r) (Fin M) ℂ ≃ᵐ Matrix (Fin M) (Fin r) ℂ where
  toFun X := Xᵀ
  invFun Y := Yᵀ
  left_inv X := Matrix.transpose_transpose X
  right_inv Y := Matrix.transpose_transpose Y
  measurable_toFun := continuous_id.matrix_transpose.measurable
  measurable_invFun := continuous_id.matrix_transpose.measurable

private lemma volume_preserving_transpose_complex (r M : ℕ) :
    MeasurePreserving (transposeMeasurableEquivComplex r M) volume volume := by
  have h1 := (volume_preserving_colToMatrixEquiv r M).symm (colToMatrixEquiv r M)
  have h2 := Matrix.volume_preserving_ofMeasurableEquiv (Fin M) (Fin r) ℂ
  simp only [volume_pi] at h1 h2
  exact (h2.comp h1).congr (transposeMeasurableEquivComplex r M).measurable
    (Eventually.of_forall fun _ ↦ rfl)

private lemma map_mul_left_volume_matrix_complex {N M : ℕ} (A : Matrix (Fin N) (Fin N) ℂ)
    (hA : A.det ≠ 0) :
    Measure.map (fun G : Matrix (Fin N) (Fin M) ℂ ↦ A * G) volume =
      ENNReal.ofReal ((Complex.normSq A.det)⁻¹ ^ M) •
        (volume : Measure (Matrix (Fin N) (Fin M) ℂ)) := by
  have hright := map_mul_right_volume_matrix_complex (r := M) Aᵀ (by rwa [Matrix.det_transpose])
  rw [Matrix.det_transpose] at hright
  have ht1 := volume_preserving_transpose_complex N M
  have ht2 := volume_preserving_transpose_complex M N
  have hcomm : (fun G : Matrix (Fin N) (Fin M) ℂ ↦ A * G) =
      (transposeMeasurableEquivComplex M N) ∘ ((fun X : Matrix (Fin M) (Fin N) ℂ ↦ X * Aᵀ) ∘
        (transposeMeasurableEquivComplex N M)) := by
    funext G; change A * G = (Gᵀ * Aᵀ)ᵀ
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_transpose]
  have hm1 : Measurable (fun X : Matrix (Fin M) (Fin N) ℂ ↦ X * Aᵀ) :=
    (continuous_id.matrix_mul continuous_const).measurable
  rw [hcomm, ← Measure.map_map (transposeMeasurableEquivComplex M N).measurable
      (hm1.comp (transposeMeasurableEquivComplex N M).measurable),
    ← Measure.map_map hm1 (transposeMeasurableEquivComplex N M).measurable, ht1.map_eq, hright,
    Measure.map_smul _ (transposeMeasurableEquivComplex M N).measurable.aemeasurable, ht2.map_eq]

private def splitRowsEquivComplex (T M : ℕ) (hM : M ≤ T) :
    Matrix (Fin T) (Fin M) ℂ ≃ᵐ
      Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ where
  toFun G :=
    (G.submatrix (rowSplitEquiv T M hM ∘ Sum.inl) id,
      G.submatrix (rowSplitEquiv T M hM ∘ Sum.inr) id)
  invFun p := Matrix.of fun i j ↦
    match (rowSplitEquiv T M hM).symm i with
    | Sum.inl r => p.1 r j
    | Sum.inr k => p.2 k j
  left_inv G := by
    ext i j; simp only [Matrix.of_apply]
    cases h : (rowSplitEquiv T M hM).symm i with
    | inl r =>
      have hi : rowSplitEquiv T M hM (Sum.inl r) = i :=
        (congrArg (rowSplitEquiv T M hM) h).symm.trans (Equiv.apply_symm_apply _ i)
      simp [Matrix.submatrix_apply, hi]
    | inr k =>
      have hi : rowSplitEquiv T M hM (Sum.inr k) = i :=
        (congrArg (rowSplitEquiv T M hM) h).symm.trans (Equiv.apply_symm_apply _ i)
      simp [Matrix.submatrix_apply, hi]
  right_inv p := by ext i j <;> simp [Matrix.submatrix_apply, Matrix.of_apply]
  measurable_toFun :=
    (continuous_id.matrix_submatrix _ _).measurable.prodMk
      (continuous_id.matrix_submatrix _ _).measurable
  measurable_invFun := by
    rw [Matrix.measurable_iff]; intro i j
    change Measurable (fun p : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ ↦
      match (rowSplitEquiv T M hM).symm i with
      | Sum.inl r => p.1 r j
      | Sum.inr k => p.2 k j)
    cases (rowSplitEquiv T M hM).symm i with
    | inl r => exact (Matrix.measurable_apply (i := r) (j := j)).comp measurable_fst
    | inr k => exact (Matrix.measurable_apply (i := k) (j := j)).comp measurable_snd

private lemma volume_preserving_splitRowsEquivComplex (T M : ℕ) (hM : M ≤ T) :
    MeasurePreserving (splitRowsEquivComplex T M hM) volume volume := by
  have h1 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin T) (Fin M) ℂ).symm
    (Matrix.ofMeasurableEquiv (Fin T) (Fin M) ℂ)
  have h2 := measurePreserving_piCongrLeft
    (fun _ : Fin M ⊕ Fin (T - M) ↦ (volume : Measure (Fin M → ℂ))) (rowSplitEquiv T M hM).symm
  have h3 := volume_measurePreserving_sumPiEquivProdPi (fun _ : Fin M ⊕ Fin (T - M) ↦ Fin M → ℂ)
  have h4 := (Matrix.volume_preserving_ofMeasurableEquiv (Fin M) (Fin M) ℂ).prod
    (Matrix.volume_preserving_ofMeasurableEquiv (Fin (T - M)) (Fin M) ℂ)
  simp only [volume_pi] at h1 h2 h3 h4
  refine (((h4.comp h3).comp h2).comp h1).congr (splitRowsEquivComplex T M hM).measurable
    (Eventually.of_forall fun G ↦ ?_)
  have hcoord : ∀ (s : Fin M ⊕ Fin (T - M)) (j : Fin M),
      (MeasurableEquiv.piCongrLeft (fun _ : Fin M ⊕ Fin (T - M) ↦ Fin M → ℂ)
        (rowSplitEquiv T M hM).symm) (Matrix.of.symm G) s j = G (rowSplitEquiv T M hM s) j := by
    intro s j
    have hpi := MeasurableEquiv.piCongrLeft_apply_apply
      (β := fun _ : Fin M ⊕ Fin (T - M) ↦ Fin M → ℂ) (rowSplitEquiv T M hM).symm
      (Matrix.of.symm G) (rowSplitEquiv T M hM s)
    rw [Equiv.symm_apply_apply] at hpi; exact congrFun hpi j
  ext i j
  · exact hcoord (Sum.inl i) j
  · exact hcoord (Sum.inr i) j

private lemma affineChartFrameMatrix_eq_symm (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    affineChartFrameMatrix hM tildeA = (splitRowsEquivComplex T M hM).symm (1, tildeA) := by
  ext i j
  simp [affineChartFrameMatrix_apply, splitRowsEquivComplex]
  cases (rowSplitEquiv T M hM).symm i <;> rfl

private lemma measurable_affineChartFrameMatrix (hM : M ≤ T) :
    Measurable (affineChartFrameMatrix hM) := by
  have heq : affineChartFrameMatrix hM =
      fun tildeA ↦ (splitRowsEquivComplex T M hM).symm (1, tildeA) :=
    funext (affineChartFrameMatrix_eq_symm hM)
  rw [heq]
  exact (splitRowsEquivComplex T M hM).symm.measurable.comp
    (measurable_const.prodMk measurable_id)

private lemma measurable_affineChartGrassmannian (hM : M ≤ T) :
    Measurable (affineChartGrassmannian hM) :=
  continuous_frameSpan.measurable.comp
    ((Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      (Matrix.measurable_apply (i := i) (j := j)).comp
        (measurable_affineChartFrameMatrix hM)).subtype_mk)

private lemma measurable_matrix_mul {l m n : ℕ} {α : Type*} [MeasurableSpace α]
    {A : α → Matrix (Fin l) (Fin m) ℂ} {B : α → Matrix (Fin m) (Fin n) ℂ}
    (hA : Measurable A) (hB : Measurable B) :
    Measurable fun x ↦ A x * B x := by
  rw [Matrix.measurable_iff]
  intro i k
  simp only [Matrix.mul_apply]
  exact Finset.measurable_sum Finset.univ fun j _ ↦
    ((Matrix.measurable_apply (i := i) (j := j)).comp hA).mul
      ((Matrix.measurable_apply (i := j) (j := k)).comp hB)

private lemma affineChartFrameMatrix_mul_eq_symm (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) (B : Matrix (Fin M) (Fin M) ℂ) :
    affineChartFrameMatrix hM tildeA * B =
      (splitRowsEquivComplex T M hM).symm (B, tildeA * B) := by
  ext i j
  simp only [affineChartFrameMatrix_apply, splitRowsEquivComplex, MeasurableEquiv.symm_mk,
    MeasurableEquiv.coe_mk, Matrix.mul_apply]
  cases h : (rowSplitEquiv T M hM).symm i with
  | inl r => simp [h, Matrix.one_apply]
  | inr k => simp [h, Matrix.mul_apply]

/-! ### 2. Affine-Chart Block-Triangular Disintegration, Lemma 1, and Proposition 1 -/

private lemma continuous_trace_conjTranspose_mul_self {m n : ℕ} :
    Continuous fun G : Matrix (Fin m) (Fin n) ℂ ↦ (Gᴴ * G).trace.re := by
  unfold Matrix.trace Matrix.diag
  fun_prop

private lemma continuous_trace_quad_posDef {m : ℕ} (S : Matrix (Fin m) (Fin m) ℂ) :
    Continuous fun B : Matrix (Fin m) (Fin m) ℂ ↦ (Bᴴ * S * B).trace.re := by
  unfold Matrix.trace Matrix.diag
  fun_prop

private lemma lintegral_matrix_complex_eq_affineChart (hM : M ≤ T)
    {f : Matrix (Fin T) (Fin M) ℂ → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ G : Matrix (Fin T) (Fin M) ℂ, f G ∂volume =
      ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        ∫⁻ B : Matrix (Fin M) (Fin M) ℂ,
          f (affineChartFrameMatrix hM tildeA * B) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) ∂volume ∂volume := by
  have hmp := (volume_preserving_splitRowsEquivComplex T M hM).symm
  rw [← hmp.map_eq, lintegral_map hf hmp.measurable]
  change ∫⁻ a : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ,
      f ((splitRowsEquivComplex T M hM).symm a) ∂(volume.prod volume) = _
  rw [lintegral_prod (f := fun a ↦ f ((splitRowsEquivComplex T M hM).symm a))
    (hf.comp hmp.measurable).aemeasurable]
  have hinner : ∀ᵐ B : Matrix (Fin M) (Fin M) ℂ ∂volume,
      ∫⁻ Y : Matrix (Fin (T - M)) (Fin M) ℂ,
          f ((splitRowsEquivComplex T M hM).symm (B, Y)) ∂volume =
        ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          f (affineChartFrameMatrix hM tildeA * B) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) ∂volume := by
    filter_upwards [ae_det_ne_zero_volume_matrix M] with B hB
    have hmap := map_mul_right_volume_matrix_complex (r := T - M) B hB
    have hmeasY : Measurable (fun Y : Matrix (Fin (T - M)) (Fin M) ℂ ↦
        f ((splitRowsEquivComplex T M hM).symm (B, Y))) :=
      hf.comp (hmp.measurable.comp (measurable_const.prodMk measurable_id))
    have hmul : Measurable (fun X : Matrix (Fin (T - M)) (Fin M) ℂ ↦ X * B) :=
      (continuous_id.matrix_mul continuous_const).measurable
    have h1 := lintegral_map (μ := (volume : Measure (Matrix (Fin (T - M)) (Fin M) ℂ)))
      hmeasY hmul
    rw [hmap, lintegral_smul_measure, smul_eq_mul] at h1
    have hpos : 0 < Complex.normSq B.det := Complex.normSq_pos.mpr hB
    have hinv_mul : ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) *
        ENNReal.ofReal ((Complex.normSq B.det)⁻¹ ^ (T - M)) = 1 := by
      rw [← ENNReal.ofReal_mul (pow_nonneg hpos.le _), ← mul_pow,
        mul_inv_cancel₀ hpos.ne', one_pow, ENNReal.ofReal_one]
    calc ∫⁻ Y : Matrix (Fin (T - M)) (Fin M) ℂ,
            f ((splitRowsEquivComplex T M hM).symm (B, Y)) ∂volume
        = ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) *
            (ENNReal.ofReal ((Complex.normSq B.det)⁻¹ ^ (T - M)) *
              ∫⁻ Y, f ((splitRowsEquivComplex T M hM).symm (B, Y)) ∂volume) := by
          rw [← mul_assoc, hinv_mul, one_mul]
      _ = ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) *
            ∫⁻ tildeA, f ((splitRowsEquivComplex T M hM).symm (B, tildeA * B)) ∂volume := by
          rw [h1]
      _ = ∫⁻ tildeA, f (affineChartFrameMatrix hM tildeA * B) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) ∂volume := by
          rw [← lintegral_const_mul _
            (f := fun tildeA ↦ f ((splitRowsEquivComplex T M hM).symm (B, tildeA * B)))
            (hmeasY.comp hmul)]
          exact lintegral_congr fun tildeA ↦ by rw [affineChartFrameMatrix_mul_eq_symm, mul_comm]
  rw [lintegral_congr_ae hinner]
  have hchart := measurable_affineChartFrameMatrix hM
  have hjoint : Measurable
      (Function.uncurry fun (B : Matrix (Fin M) (Fin M) ℂ)
          (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) ↦
        f (affineChartFrameMatrix hM tildeA * B) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M))) :=
    (hf.comp (measurable_matrix_mul (hchart.comp measurable_snd) measurable_fst)).mul
      ((((Complex.continuous_normSq.comp continuous_id.matrix_det).pow
        (T - M)).measurable.comp measurable_fst).ennreal_ofReal)
  exact lintegral_lintegral_swap hjoint.aemeasurable

private lemma colSpanOrBase_affineChartFrameMatrix_mul (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) {B : Matrix (Fin M) (Fin M) ℂ}
    (hB : B.det ≠ 0) :
    colSpanOrBase hM (affineChartFrameMatrix hM tildeA * B) =
      affineChartGrassmannian hM tildeA := by
  let f₀ : finiteFullRankFrame ℂ M T :=
    ⟨(affineChartFrameMatrix hM tildeA).col,
      linearIndependent_col_affineChartFrameMatrix hM tildeA⟩
  let uB : GL (Fin M) ℂ :=
    Matrix.GeneralLinearGroup.mkOfDetNeZero Bᵀ (by rwa [Matrix.det_transpose])
  have hcol : (affineChartFrameMatrix hM tildeA * B).col = (uB • f₀).1 := by
    ext j i
    simp [f₀, uB, finiteFullRankFrame.coe_smul, Matrix.col_apply, Matrix.mul_apply, mul_comm]
  have hli : LinearIndependent ℂ (affineChartFrameMatrix hM tildeA * B).col := by
    rw [hcol]; exact (uB • f₀).2
  rw [colSpanOrBase_of_linearIndependent hM hli, affineChartGrassmannian_def]
  have hfeq : (⟨(affineChartFrameMatrix hM tildeA * B).col, hli⟩ : finiteFullRankFrame ℂ M T) =
      uB • f₀ := Subtype.ext hcol
  rw [hfeq, frameSpan_smul]

private lemma det_conjTranspose_mul_self_re_eq_normSq (B : Matrix (Fin M) (Fin M) ℂ) :
    (Bᴴ * B).det.re = Complex.normSq B.det := by
  rw [Matrix.det_mul, Matrix.det_conjTranspose, Complex.star_def,
    Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

private lemma lintegral_exp_trace_posDef_mul_normSq_det_rpow
    {S : Matrix (Fin M) (Fin M) ℂ} (hS : S.PosDef) (s : ℝ) :
    ∫⁻ B : Matrix (Fin M) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ s) ∂volume =
      ENNReal.ofReal ((S.det.re) ^ (-(M : ℝ) - s)) *
        ∫⁻ C : Matrix (Fin M) (Fin M) ℂ,
          ENNReal.ofReal (((Cᴴ * C).det.re) ^ s) ∂(stdComplexGaussianMatrixMeasure M M) := by
  let L : Matrix (Fin M) (Fin M) ℂ := CFC.sqrt S
  have hS_nonneg : 0 ≤ S := hS.posSemidef.nonneg
  have hL_sa : Lᴴ = L := (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg S)).isHermitian.eq
  have hLL : Lᴴ * L = S := by
    rw [hL_sa]; exact CFC.sqrt_mul_sqrt_self S
  have hS_pos : 0 < S.det.re := (Complex.pos_iff.mp hS.det_pos).1
  have hL_normSq : Complex.normSq L.det = S.det.re := by
    have h1 := congrArg (fun A : Matrix (Fin M) (Fin M) ℂ ↦ A.det.re) hLL
    rwa [det_conjTranspose_mul_self_re_eq_normSq] at h1
  have hL_ne : L.det ≠ 0 := Complex.normSq_pos.mp (hL_normSq.symm ▸ hS_pos)
  have hmap := map_mul_left_volume_matrix_complex (N := M) (M := M) L hL_ne
  let g : Matrix (Fin M) (Fin M) ℂ → ℝ≥0∞ := fun C ↦
    ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Cᴴ * C).trace.re)) *
      ENNReal.ofReal ((Complex.normSq C.det) ^ s)
  have htr_meas : Measurable fun C : Matrix (Fin M) (Fin M) ℂ ↦
      ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Cᴴ * C).trace.re)) :=
    (continuous_const.mul
      (Real.continuous_exp.comp
        continuous_trace_conjTranspose_mul_self.neg)).measurable.ennreal_ofReal
  have hg : Measurable g :=
    htr_meas.mul
      ((((Complex.continuous_normSq.comp continuous_id.matrix_det).measurable.pow_const
        s)).ennreal_ofReal)
  have hmul : Measurable (fun B : Matrix (Fin M) (Fin M) ℂ ↦ L * B) :=
    (continuous_const.matrix_mul continuous_id).measurable
  have hchg := lintegral_map (μ := (volume : Measure (Matrix (Fin M) (Fin M) ℂ))) hg hmul
  rw [hmap, lintegral_smul_measure, smul_eq_mul, hL_normSq] at hchg
  have hpt : ∀ B : Matrix (Fin M) (Fin M) ℂ,
      ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ s) =
        ENNReal.ofReal ((S.det.re) ^ (-s)) * g (L * B) := fun B ↦ by
    have htr_eq : (Bᴴ * S * B).trace = ((L * B)ᴴ * (L * B)).trace := by
      rw [← hLL]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    have hdet_eq : (Complex.normSq B.det) ^ s =
        (S.det.re) ^ (-s) * (Complex.normSq (L * B).det) ^ s := by
      rw [Matrix.det_mul, Complex.normSq_mul, hL_normSq,
        Real.mul_rpow hS_pos.le (Complex.normSq_nonneg _), ← mul_assoc,
        ← Real.rpow_add hS_pos, neg_add_cancel, Real.rpow_zero, one_mul]
    simp only [g, htr_eq, hdet_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _)]
    ring
  simp_rw [hpt]
  rw [lintegral_const_mul _ (f := fun B ↦ g (L * B)) (hg.comp hmul), ← hchg, ← mul_assoc,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hS_pos.le _)]
  have hexp : (S.det.re) ^ (-s) * ((S.det.re)⁻¹ ^ M) = (S.det.re) ^ (-(M : ℝ) - s) := by
    rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hS_pos.le, ← Real.rpow_add hS_pos]
    congr 1; ring
  rw [hexp]
  congr 1
  have hm2 : Measurable fun C : Matrix (Fin M) (Fin M) ℂ ↦
      ENNReal.ofReal (((Cᴴ * C).det.re) ^ s) :=
    (((Complex.continuous_re.comp
      (((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id).matrix_det)).measurable.pow_const s)).ennreal_ofReal
  rw [stdComplexGaussianMatrixMeasure_eq_withDensity]
  have hwd := lintegral_withDensity_eq_lintegral_mul₀
    (μ := (volume : Measure (Matrix (Fin M) (Fin M) ℂ))) htr_meas.aemeasurable hm2.aemeasurable
  refine (lintegral_congr fun C ↦ ?_).trans hwd.symm
  simp only [g, Pi.mul_apply, det_conjTranspose_mul_self_re_eq_normSq]

private lemma stdComplexGaussianMatrixMeasure_det_moment_T_sub_M (hM : M ≤ T) :
    ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
        (∫⁻ C : Matrix (Fin M) (Fin M) ℂ,
          ENNReal.ofReal (((Cᴴ * C).det.re) ^ ((T - M : ℕ) : ℝ))
          ∂(stdComplexGaussianMatrixMeasure M M)) =
      ENNReal.ofReal (grassmannianVolume M T)⁻¹ := by
  have hs : -((M - M + 1 : ℕ) : ℝ) < ((T - M : ℕ) : ℝ) := by
    simp only [Nat.sub_self, zero_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (T - M)]
  rw [lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure le_rfl hs,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  rw [grassmannianVolume_def, inv_div]
  have hprod : (∏ j ∈ Finset.range M,
        Real.Gamma ((M - j : ℕ) + ((T - M : ℕ) : ℝ)) / Real.Gamma (M - j : ℕ)) =
      (∏ j ∈ Finset.range M, ((T - 1 - j).factorial : ℝ)) /
        (∏ j ∈ Finset.range M, (j.factorial : ℝ)) := by
    rw [Finset.prod_div_distrib]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hjT : (M - j : ℕ) + ((T - M : ℕ) : ℝ) = ((T - 1 - j : ℕ) : ℝ) + 1 := by
        have hnat : (M - j) + (T - M) = (T - 1 - j) + 1 := by omega
        exact_mod_cast hnat
      rw [hjT, Real.Gamma_nat_eq_factorial]
    · rw [← Finset.prod_range_reflect (fun j ↦ (j.factorial : ℝ)) M]
      refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      have hjM : ((M - j : ℕ) : ℝ) = ((M - 1 - j : ℕ) : ℝ) + 1 := by
        have hnat : M - j = (M - 1 - j) + 1 := by omega
        exact_mod_cast hnat
      rw [hjM, Real.Gamma_nat_eq_factorial]
  rw [hprod]; ring

/-- Lebesgue `ℝ≥0∞` affine-chart integration formula for `grassmannianHaarProb hM`: for $M \le T$
and any measurable function $f : \mathbb{G}r(M, \mathbb{C}^T) \to \mathbb{R}_{\ge 0}^\infty$,
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d\mu_{\mathrm{Gr}}([A]) =
\frac{1}{\mathrm{Vol}(\mathbb{G}r(M,\mathbb{C}^T))}
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([\binom{I_M}{\tilde A}])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem lintegral_grassmannianHaarProb_eq_affineChart (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ V, f V ∂(grassmannianHaarProb hM) =
      ENNReal.ofReal (grassmannianVolume M T)⁻¹ *
        ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          f (affineChartGrassmannian hM tildeA) *
            ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) ∂volume := by
  have hdens_meas : Measurable fun G : Matrix (Fin T) (Fin M) ℂ ↦
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) :=
    (continuous_const.mul
      (Real.continuous_exp.comp
        continuous_trace_conjTranspose_mul_self.neg)).measurable.ennreal_ofReal
  have hwd := lintegral_withDensity_eq_lintegral_mul₀
    (μ := (volume : Measure (Matrix (Fin T) (Fin M) ℂ)))
    hdens_meas.aemeasurable (hf.comp (measurable_colSpanOrBase hM)).aemeasurable
  rw [← map_colSpanOrBase_stdComplexGaussianMatrixMeasure_eq_grassmannianHaarProb hM,
    lintegral_map hf (measurable_colSpanOrBase hM),
    stdComplexGaussianMatrixMeasure_eq_withDensity]
  change ∫⁻ G, (f ∘ colSpanOrBase hM) G ∂(volume.withDensity _) = _
  rw [hwd]
  change ∫⁻ G : Matrix (Fin T) (Fin M) ℂ,
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
        f (colSpanOrBase hM G) ∂volume = _
  rw [lintegral_matrix_complex_eq_affineChart hM
      (f := fun G ↦ ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
        f (colSpanOrBase hM G))
      (hdens_meas.mul (hf.comp (measurable_colSpanOrBase hM)))]
  have hpi_split : (Real.pi ^ (T * M))⁻¹ =
      (Real.pi ^ (M * (T - M)))⁻¹ * (Real.pi ^ (M * M))⁻¹ := by
    have hTM : T * M = M * (T - M) + M * M := by
      have hT : T = (T - M) + M := (Nat.sub_add_cancel hM).symm
      conv_lhs => rw [hT]
      ring
    rw [hTM, pow_add, mul_inv]
  have hinner : ∀ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
      (∫⁻ B : Matrix (Fin M) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
          Real.exp (-((affineChartFrameMatrix hM tildeA * B)ᴴ *
            (affineChartFrameMatrix hM tildeA * B)).trace.re)) *
          f (colSpanOrBase hM (affineChartFrameMatrix hM tildeA * B)) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) ∂volume) =
      (ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
        ∫⁻ C : Matrix (Fin M) (Fin M) ℂ,
          ENNReal.ofReal (((Cᴴ * C).det.re) ^ ((T - M : ℕ) : ℝ))
          ∂(stdComplexGaussianMatrixMeasure M M)) *
        (f (affineChartGrassmannian hM tildeA) *
          ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)))) := fun tildeA ↦ by
    let S : Matrix (Fin M) (Fin M) ℂ := 1 + tildeAᴴ * tildeA
    have hS : S.PosDef := posDef_one_add_conjTranspose_mul_self tildeA
    have hae : ∀ᵐ B : Matrix (Fin M) (Fin M) ℂ ∂volume,
        ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
          Real.exp (-((affineChartFrameMatrix hM tildeA * B)ᴴ *
            (affineChartFrameMatrix hM tildeA * B)).trace.re)) *
          f (colSpanOrBase hM (affineChartFrameMatrix hM tildeA * B)) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) =
        (ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) * f (affineChartGrassmannian hM tildeA)) *
          (ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ ((T - M : ℕ) : ℝ))) := by
      filter_upwards [ae_det_ne_zero_volume_matrix M] with B hB
      rw [colSpanOrBase_affineChartFrameMatrix_mul hM tildeA hB]
      have hgram : (affineChartFrameMatrix hM tildeA * B)ᴴ *
          (affineChartFrameMatrix hM tildeA * B) = Bᴴ * S * B := by
        rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (affineChartFrameMatrix hM tildeA)ᴴ,
          conjTranspose_mul_self_affineChartFrameMatrix, ← Matrix.mul_assoc]
      rw [hgram, hpi_split, mul_assoc ((Real.pi ^ (M * (T - M)))⁻¹),
        ENNReal.ofReal_mul (by positivity), Real.rpow_natCast]
      ring
    have htrS_meas : Measurable fun B : Matrix (Fin M) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) :=
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_trace_quad_posDef S).neg)).measurable.ennreal_ofReal
    have hmeasB : Measurable fun B : Matrix (Fin M) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
          ENNReal.ofReal ((Complex.normSq B.det) ^ ((T - M : ℕ) : ℝ)) :=
      htrS_meas.mul
        ((((Complex.continuous_normSq.comp continuous_id.matrix_det).measurable.pow_const
          ((T - M : ℕ) : ℝ))).ennreal_ofReal)
    have hexpT : -(M : ℝ) - ((T - M : ℕ) : ℝ) = -(T : ℝ) := by
      rw [Nat.cast_sub hM]; ring
    rw [lintegral_congr_ae hae, lintegral_const_mul _ hmeasB,
      lintegral_exp_trace_posDef_mul_normSq_det_rpow hS ((T - M : ℕ) : ℝ), hexpT]
    ring
  simp_rw [hinner, stdComplexGaussianMatrixMeasure_det_moment_T_sub_M hM]
  have hdetA : Measurable fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
      ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) :=
    (((Complex.continuous_re.comp
      ((continuous_const.add ((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id)).matrix_det)).measurable.pow_const (-(T : ℝ)))).ennreal_ofReal
  exact lintegral_const_mul _ ((hf.comp (measurable_affineChartGrassmannian hM)).mul hdetA)

/-- For $M \le T$, the Lebesgue integral of $\det(I_M + \tilde A^H \tilde A)^{-T}$ over
$\tilde A \in \mathbb{C}^{(T-M)\times M}$ equals the Grassmannian volume
`grassmannianVolume M T`. -/
theorem lintegral_one_div_det_one_add_rpow_eq_grassmannianVolume (hM : M ≤ T) :
    ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) ∂volume =
      ENNReal.ofReal (grassmannianVolume M T) := by
  have h := lintegral_grassmannianHaarProb_eq_affineChart hM (f := fun _ ↦ 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul] at h
  have hvol_pos := grassmannianVolume_pos M T
  have hmul := congrArg (fun x ↦ ENNReal.ofReal (grassmannianVolume M T) * x) h.symm
  rwa [← mul_assoc, ← ENNReal.ofReal_mul hvol_pos.le,
    mul_inv_cancel₀ hvol_pos.ne', ENNReal.ofReal_one, one_mul, mul_one] at hmul

/-- The unnormalized affine-chart measure on $\mathbb{G}r(M, \mathbb{C}^T)$ of total mass
$\mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T))$: `grassmannianVolume M T` times the Haar probability
measure `grassmannianHaarProb hM`. -/
def grassmannianVolumeMeasure (hM : M ≤ T) : Measure (finiteGrassmannian ℂ M T) :=
  ENNReal.ofReal (grassmannianVolume M T) • grassmannianHaarProb hM

theorem grassmannianVolumeMeasure_univ (hM : M ≤ T) :
    grassmannianVolumeMeasure hM Set.univ = ENNReal.ofReal (grassmannianVolume M T) := by
  simp [grassmannianVolumeMeasure]

instance instIsFiniteMeasureGrassmannianVolumeMeasure (hM : M ≤ T) :
    IsFiniteMeasure (grassmannianVolumeMeasure hM) where
  measure_univ_lt_top := by
    rw [grassmannianVolumeMeasure_univ]
    exact ENNReal.ofReal_lt_top

/-- Lebesgue `ℝ≥0∞` unnormalized volume integral formula: for $M \le T$ and measurable
$f : \mathbb{G}r(M, \mathbb{C}^T) \to \mathbb{R}_{\ge 0}^\infty$,
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d[A] =
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([\binom{I_M}{\tilde A}])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem lintegral_grassmannianVolumeMeasure_eq_affineChart (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ V, f V ∂(grassmannianVolumeMeasure hM) =
      ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        f (affineChartGrassmannian hM tildeA) *
          ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) ∂volume := by
  have hvol_pos := grassmannianVolume_pos M T
  unfold grassmannianVolumeMeasure
  rw [lintegral_smul_measure, lintegral_grassmannianHaarProb_eq_affineChart hM hf,
    smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul hvol_pos.le, mul_inv_cancel₀ hvol_pos.ne',
    ENNReal.ofReal_one, one_mul]

/-- Pushing forward the Lebesgue measure on $\mathbb{C}^{(T-M)\times M}$ weighted by
$\mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T))^{-1} \det(I_M + \tilde A^H \tilde A)^{-T}$ along
$\tilde A \mapsto [\binom{I_M}{\tilde A}]$ yields `grassmannianHaarProb hM`. -/
theorem map_affineChartGrassmannian_withDensity_eq_grassmannianHaarProb (hM : M ≤ T) :
    ((volume : Measure (Matrix (Fin (T - M)) (Fin M) ℂ)).withDensity fun tildeA ↦
        ENNReal.ofReal
          ((grassmannianVolume M T)⁻¹ *
            ((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)))).map
      (affineChartGrassmannian hM) =
      grassmannianHaarProb hM := by
  have hchart := measurable_affineChartGrassmannian hM
  have hdetA : Measurable fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
      ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) :=
    (((Complex.continuous_re.comp
      ((continuous_const.add ((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id)).matrix_det)).measurable.pow_const (-(T : ℝ)))).ennreal_ofReal
  ext s hs
  rw [Measure.map_apply hchart hs, withDensity_apply _ (hchart hs),
    ← lintegral_indicator (hchart hs)]
  have h1 := lintegral_grassmannianHaarProb_eq_affineChart hM
    (f := s.indicator (1 : finiteGrassmannian ℂ M T → ℝ≥0∞)) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs] at h1
  rw [h1, ← lintegral_const_mul]
  · refine lintegral_congr fun tildeA ↦ ?_
    by_cases hmem : affineChartGrassmannian hM tildeA ∈ s
    · simp only [Set.indicator, Set.mem_preimage, hmem, ↓reduceIte, Pi.one_apply, one_mul]
      exact ENNReal.ofReal_mul (inv_nonneg.mpr (grassmannianVolume_pos M T).le)
    · simp only [Set.indicator, Set.mem_preimage, hmem, ↓reduceIte, zero_mul, mul_zero]
  · exact ((measurable_const.indicator hs).comp hchart).mul hdetA

/-- Pushing forward the Lebesgue measure on $\mathbb{C}^{(T-M)\times M}$ weighted by
$\det(I_M + \tilde A^H \tilde A)^{-T}$ along $\tilde A \mapsto [\binom{I_M}{\tilde A}]$ equals
`grassmannianVolumeMeasure hM`. -/
theorem map_affineChartGrassmannian_withDensity_eq_grassmannianVolumeMeasure (hM : M ≤ T) :
    ((volume : Measure (Matrix (Fin (T - M)) (Fin M) ℂ)).withDensity fun tildeA ↦
        ENNReal.ofReal (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)))).map
      (affineChartGrassmannian hM) =
      grassmannianVolumeMeasure hM := by
  have hchart := measurable_affineChartGrassmannian hM
  ext s hs
  rw [Measure.map_apply hchart hs, withDensity_apply _ (hchart hs),
    ← lintegral_indicator (hchart hs)]
  have h1 := lintegral_grassmannianVolumeMeasure_eq_affineChart hM
    (f := s.indicator (1 : finiteGrassmannian ℂ M T → ℝ≥0∞)) (measurable_const.indicator hs)
  rw [lintegral_indicator_one hs] at h1
  rw [h1]
  refine lintegral_congr fun tildeA ↦ ?_
  by_cases hmem : affineChartGrassmannian hM tildeA ∈ s <;>
    simp [Set.indicator, hmem]

/-- Affine-chart Bochner integral formula for `grassmannianHaarProb hM`: for $M \le T$, any
real normed space $E$, and any function $f : \mathbb{G}r(M, \mathbb{C}^T) \to E$ that is almost
everywhere strongly measurable with respect to `grassmannianHaarProb hM`,
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d\mu_{\mathrm{Gr}}([A]) =
\frac{1}{\mathrm{Vol}(\mathbb{G}r(M,\mathbb{C}^T))}
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([\binom{I_M}{\tilde A}])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem integral_grassmannianHaarProb_eq_affineChart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → E} (hf : AEStronglyMeasurable f (grassmannianHaarProb hM)) :
    ∫ V, f V ∂(grassmannianHaarProb hM) =
      (grassmannianVolume M T)⁻¹ •
        ∫ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) •
            f (affineChartGrassmannian hM tildeA) ∂volume := by
  have hchart := measurable_affineChartGrassmannian hM
  have hdetA : Measurable fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
      ((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)) :=
    (Complex.continuous_re.comp
      ((continuous_const.add ((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id)).matrix_det)).measurable.pow_const (-(T : ℝ))
  have hdens_nonneg : ∀ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
      0 ≤ (grassmannianVolume M T)⁻¹ * ((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)) :=
    fun tildeA ↦ mul_nonneg (inv_nonneg.mpr (grassmannianVolume_pos M T).le)
      (Real.rpow_nonneg
        (Complex.pos_iff.mp (posDef_one_add_conjTranspose_mul_self tildeA).det_pos).1.le _)
  rw [← map_affineChartGrassmannian_withDensity_eq_grassmannianHaarProb hM] at hf ⊢
  rw [integral_map hchart.aemeasurable hf,
    integral_withDensity_eq_integral_toReal_smul (hdetA.const_mul _).ennreal_ofReal
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (hdens_nonneg _), mul_smul]
  rw [integral_smul]

/-- Haar probability Bochner integral formula with Stiefel representative $X(\tilde A)$ for
$M \le T$ and $f : \mathbb{G}r(M, \mathbb{C}^T) \to E$ almost everywhere strongly measurable
into a real normed space $E$:
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d\mu_{\mathrm{Gr}}([A]) =
\frac{1}{\mathrm{Vol}(\mathbb{G}r(M,\mathbb{C}^T))}
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([X(\tilde A)])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem integral_grassmannianHaarProb_eq_stiefelChart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → E} (hf : AEStronglyMeasurable f (grassmannianHaarProb hM)) :
    ∫ V, f V ∂(grassmannianHaarProb hM) =
      (grassmannianVolume M T)⁻¹ •
        ∫ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) •
            f (stiefelToGrassmannian (stiefelChartMatrix hM tildeA)
              (isStiefelMatrix_stiefelChartMatrix hM tildeA)) ∂volume := by
  simp_rw [stiefelToGrassmannian_stiefelChartMatrix]
  exact integral_grassmannianHaarProb_eq_affineChart hM hf

/-- Unnormalized Grassmannian volume Bochner integral formula with affine-chart representative
$\binom{I_M}{\tilde A}$ for $M \le T$ and $f : \mathbb{G}r(M, \mathbb{C}^T) \to E$ almost
everywhere strongly measurable into a real normed space $E$:
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d[A] =
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([\binom{I_M}{\tilde A}])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem integral_grassmannianVolumeMeasure_eq_affineChart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → E}
    (hf : AEStronglyMeasurable f (grassmannianVolumeMeasure hM)) :
    ∫ V, f V ∂(grassmannianVolumeMeasure hM) =
      ∫ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) •
          f (affineChartGrassmannian hM tildeA) ∂volume := by
  have hvol_pos := grassmannianVolume_pos M T
  have hf_haar : AEStronglyMeasurable f (grassmannianHaarProb hM) :=
    hf.mono_ac fun s hs ↦ by
      simpa [grassmannianVolumeMeasure, hvol_pos.not_ge] using hs
  unfold grassmannianVolumeMeasure
  rw [integral_smul_measure, ENNReal.toReal_ofReal hvol_pos.le,
    integral_grassmannianHaarProb_eq_affineChart hM hf_haar,
    smul_smul, mul_inv_cancel₀ hvol_pos.ne', one_smul]

/-- Unnormalized Grassmannian volume Bochner integral formula with Stiefel representative
$X(\tilde A)$ for $M \le T$ and $f : \mathbb{G}r(M, \mathbb{C}^T) \to E$ almost everywhere
strongly measurable into a real normed space $E$:
$$\int_{[A]\in\mathbb{G}r(M,\mathbb{C}^T)} f([A]) \, d[A] =
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{f([X(\tilde A)])}{\det(I_M + \tilde A^H \tilde A)^T} \, d\tilde A.$$ -/
theorem integral_grassmannianVolumeMeasure_eq_stiefelChart {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hM : M ≤ T)
    {f : finiteGrassmannian ℂ M T → E}
    (hf : AEStronglyMeasurable f (grassmannianVolumeMeasure hM)) :
    ∫ V, f V ∂(grassmannianVolumeMeasure hM) =
      ∫ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ))) •
          f (stiefelToGrassmannian (stiefelChartMatrix hM tildeA)
            (isStiefelMatrix_stiefelChartMatrix hM tildeA)) ∂volume := by
  simp_rw [stiefelToGrassmannian_stiefelChartMatrix]
  exact integral_grassmannianVolumeMeasure_eq_affineChart hM hf

/-- The complex matrix-variate $t$-distribution density on $\mathbb{C}^{n \times p}$ with $\nu$
degrees of freedom and normalizing constant $C$:
$$p(X) = C^{-1} \det(I_p + X^H X)^{-(\nu + p + n - 1)}.$$ -/
def complexMatrixTDensity {n p : ℕ} (C ν : ℝ) (X : Matrix (Fin n) (Fin p) ℂ) : ℝ :=
  C⁻¹ * ((1 + Xᴴ * X).det.re) ^ (-((ν + p + n - 1 : ℝ)))

/-- **Matrix-variate $t$-distribution characterization**: for $M \le T$, the affine-chart density
$\frac{1}{\mathrm{Vol}(\mathbb{G}r(M,\mathbb{C}^T)) \det(I_M + \tilde A^H \tilde A)^T}$ on
$\tilde A \in \mathbb{C}^{(T-M)\times M}$ coincides with the complex matrix-variate $t$-density
with $p = M$, $n = T - M$, $\nu = 1$ degree of freedom, and normalizing constant
$C = \mathrm{Vol}(\mathbb{G}r(M, \mathbb{C}^T))$. -/
theorem affineChartDensity_eq_complexMatrixTDensity_nu_one (hM : M ≤ T)
    (tildeA : Matrix (Fin (T - M)) (Fin M) ℂ) :
    (grassmannianVolume M T)⁻¹ * ((1 + tildeAᴴ * tildeA).det.re) ^ (-(T : ℝ)) =
      complexMatrixTDensity (grassmannianVolume M T) 1 tildeA := by
  unfold complexMatrixTDensity
  congr 2
  rw [Nat.cast_sub hM]
  ring

/-! ### 3. Affine-Chart Moment Integral Identity (Section 2) -/

/-- **Affine-chart moment integral identity**: for $2M \le T$ and any real $p > 2M - T - 1$,
$$\frac{1}{\mathrm{Vol}(\mathbb{G}r(M,\mathbb{C}^T))}
\int_{\tilde A \in \mathbb{C}^{(T-M)\times M}}
\frac{\det(\tilde A^H \tilde A)^p}{\det(I_M + \tilde A^H \tilde A)^{T + p}} \, d\tilde A =
\prod_{j=0}^{M-1} \frac{\Gamma(T - j)\Gamma(T + p - j - M)}{\Gamma(T - j - M)\Gamma(T + p - j)}.$$
-/
theorem lintegral_det_div_det_one_add_rpow {M T : ℕ} (h2M : 2 * M ≤ T)
    {p : ℝ} (hp : (2 * M : ℝ) - T - 1 < p) :
    ENNReal.ofReal (grassmannianVolume M T)⁻¹ *
        ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          ENNReal.ofReal
            ((((tildeAᴴ * tildeA).det.re) ^ p) *
              (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) ∂volume =
      ∏ j ∈ Finset.range M,
        ENNReal.ofReal
          ((Real.Gamma (T - j : ℕ) * Real.Gamma ((T - M - j : ℕ) + p)) /
            (Real.Gamma (T - M - j : ℕ) * Real.Gamma ((T - j : ℕ) + p))) := by
  have hM : M ≤ T := by omega
  have hMT : M ≤ T - M := by omega
  have hdens_meas : Measurable fun G : Matrix (Fin T) (Fin M) ℂ ↦
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) :=
    (continuous_const.mul
      (Real.continuous_exp.comp
        continuous_trace_conjTranspose_mul_self.neg)).measurable.ennreal_ofReal
  let lowerBlock : Matrix (Fin T) (Fin M) ℂ → Matrix (Fin (T - M)) (Fin M) ℂ :=
    fun G ↦ (splitRowsEquivComplex T M hM G).2
  have hlower_meas : Measurable lowerBlock :=
    measurable_snd.comp (splitRowsEquivComplex T M hM).measurable
  have hY_det_meas : Measurable fun Y : Matrix (Fin (T - M)) (Fin M) ℂ ↦
      ENNReal.ofReal (((Yᴴ * Y).det.re) ^ p) :=
    (((Complex.continuous_re.comp
      (((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id).matrix_det)).measurable.pow_const p)).ennreal_ofReal
  -- Step 1: Under `G ~ stdComplexGaussianMatrixMeasure T M`, `lowerBlock G` has law
  -- `stdComplexGaussianMatrixMeasure (T - M) M`.
  have hLHS : ∫⁻ G : Matrix (Fin T) (Fin M) ℂ,
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
        ENNReal.ofReal ((((lowerBlock G)ᴴ * lowerBlock G).det.re) ^ p) ∂volume =
      ∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - M - j : ℕ) + p) / Real.Gamma (T - M - j : ℕ)) := by
    have hmp := (volume_preserving_splitRowsEquivComplex T M hM).symm
    rw [← hmp.map_eq,
      lintegral_map
        (f := fun G ↦ ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
          ENNReal.ofReal ((((lowerBlock G)ᴴ * lowerBlock G).det.re) ^ p))
        (hdens_meas.mul (hY_det_meas.comp hlower_meas)) hmp.measurable]
    change ∫⁻ a : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
          Real.exp (-(((splitRowsEquivComplex T M hM).symm a)ᴴ *
            (splitRowsEquivComplex T M hM).symm a).trace.re)) *
          ENNReal.ofReal ((((lowerBlock ((splitRowsEquivComplex T M hM).symm a))ᴴ *
            lowerBlock ((splitRowsEquivComplex T M hM).symm a)).det.re) ^ p)
        ∂(volume.prod volume) = _
    have hpi_split : (Real.pi ^ (T * M))⁻¹ =
        (Real.pi ^ (M * M))⁻¹ * (Real.pi ^ ((T - M) * M))⁻¹ := by
      have hTM : T * M = M * M + (T - M) * M := by
        have hT : T = M + (T - M) := (Nat.add_sub_of_le hM).symm
        conv_lhs => rw [hT]
        ring
      rw [hTM, pow_add, mul_inv]
    have htr_split : ∀ a : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ,
        (((splitRowsEquivComplex T M hM).symm a)ᴴ *
          (splitRowsEquivComplex T M hM).symm a).trace.re =
        (a.1ᴴ * a.1).trace.re + (a.2ᴴ * a.2).trace.re := fun a ↦ by
      have hmul : ((splitRowsEquivComplex T M hM).symm a)ᴴ *
          (splitRowsEquivComplex T M hM).symm a = a.1ᴴ * a.1 + a.2ᴴ * a.2 := by
        ext i j
        rw [Matrix.mul_apply, ← (rowSplitEquiv T M hM).sum_comp, Fintype.sum_sum_type,
          Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
        congr 1 <;> refine Finset.sum_congr rfl fun r _ ↦ ?_ <;>
          simp [splitRowsEquivComplex]
      rw [hmul, Matrix.trace_add, Complex.add_re]
    have hprod_split : ∀ a : Matrix (Fin M) (Fin M) ℂ × Matrix (Fin (T - M)) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
          Real.exp (-(((splitRowsEquivComplex T M hM).symm a)ᴴ *
            (splitRowsEquivComplex T M hM).symm a).trace.re)) *
          ENNReal.ofReal ((((lowerBlock ((splitRowsEquivComplex T M hM).symm a))ᴴ *
            lowerBlock ((splitRowsEquivComplex T M hM).symm a)).det.re) ^ p) =
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(a.1ᴴ * a.1).trace.re)) *
          (ENNReal.ofReal ((Real.pi ^ ((T - M) * M))⁻¹ * Real.exp (-(a.2ᴴ * a.2).trace.re)) *
            ENNReal.ofReal (((a.2ᴴ * a.2).det.re) ^ p)) := fun a ↦ by
      have hlow : lowerBlock ((splitRowsEquivComplex T M hM).symm a) = a.2 := by
        simp [lowerBlock]
      rw [hlow, htr_split, neg_add, Real.exp_add, hpi_split]
      have h1 : (Real.pi ^ (M * M))⁻¹ * (Real.pi ^ ((T - M) * M))⁻¹ *
          (Real.exp (-(a.1ᴴ * a.1).trace.re) * Real.exp (-(a.2ᴴ * a.2).trace.re)) =
          ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(a.1ᴴ * a.1).trace.re)) *
            ((Real.pi ^ ((T - M) * M))⁻¹ * Real.exp (-(a.2ᴴ * a.2).trace.re)) := by ring
      rw [h1, ENNReal.ofReal_mul (by positivity), mul_assoc]
    simp_rw [hprod_split]
    have hmeas1 : Measurable fun B : Matrix (Fin M) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * B).trace.re)) :=
      (continuous_const.mul
        (Real.continuous_exp.comp
          continuous_trace_conjTranspose_mul_self.neg)).measurable.ennreal_ofReal
    have hmeas2 : Measurable fun Y : Matrix (Fin (T - M)) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ ((T - M) * M))⁻¹ * Real.exp (-(Yᴴ * Y).trace.re)) :=
      (continuous_const.mul
        (Real.continuous_exp.comp
          continuous_trace_conjTranspose_mul_self.neg)).measurable.ennreal_ofReal
    rw [lintegral_prod_mul (f := fun B : Matrix (Fin M) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * B).trace.re)))
      (g := fun Y : Matrix (Fin (T - M)) (Fin M) ℂ ↦
        ENNReal.ofReal ((Real.pi ^ ((T - M) * M))⁻¹ * Real.exp (-(Yᴴ * Y).trace.re)) *
          ENNReal.ofReal (((Yᴴ * Y).det.re) ^ p))
      hmeas1.aemeasurable (hmeas2.mul hY_det_meas).aemeasurable]
    have hint1 : ∫⁻ B : Matrix (Fin M) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * B).trace.re)) ∂volume = 1 := by
      rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ,
        ← stdComplexGaussianMatrixMeasure_eq_withDensity M M, measure_univ]
    have hint2 : ∫⁻ Y : Matrix (Fin (T - M)) (Fin M) ℂ,
        ENNReal.ofReal ((Real.pi ^ ((T - M) * M))⁻¹ * Real.exp (-(Yᴴ * Y).trace.re)) *
          ENNReal.ofReal (((Yᴴ * Y).det.re) ^ p) ∂volume =
        ∫⁻ Y : Matrix (Fin (T - M)) (Fin M) ℂ,
          ENNReal.ofReal (((Yᴴ * Y).det.re) ^ p)
          ∂(stdComplexGaussianMatrixMeasure (T - M) M) := by
      have hwd := lintegral_withDensity_eq_lintegral_mul₀
        (μ := (volume : Measure (Matrix (Fin (T - M)) (Fin M) ℂ)))
        hmeas2.aemeasurable hY_det_meas.aemeasurable
      rw [stdComplexGaussianMatrixMeasure_eq_withDensity (T - M) M, hwd]
      rfl
    have hp_cond : -((T - M - M + 1 : ℕ) : ℝ) < p := by
      have hcast : ((T - M - M + 1 : ℕ) : ℝ) = (T : ℝ) - 2 * M + 1 := by
        have hsub : T - M - M = T - 2 * M := by omega
        rw [hsub, Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
      linarith
    rw [hint1, one_mul, hint2,
      lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure hMT hp_cond]
  -- Step 2: Apply the affine-chart block-triangular disintegration `Y = tildeA * B`.
  have hRHS : ∫⁻ G : Matrix (Fin T) (Fin M) ℂ,
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
        ENNReal.ofReal ((((lowerBlock G)ᴴ * lowerBlock G).det.re) ^ p) ∂volume =
      (ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
        ∫⁻ C : Matrix (Fin M) (Fin M) ℂ,
          ENNReal.ofReal (((Cᴴ * C).det.re) ^ (((T - M : ℕ) : ℝ) + p))
          ∂(stdComplexGaussianMatrixMeasure M M)) *
        ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
          ENNReal.ofReal
            ((((tildeAᴴ * tildeA).det.re) ^ p) *
              (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) ∂volume := by
    rw [lintegral_matrix_complex_eq_affineChart hM
      (f := fun G ↦ ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) *
        ENNReal.ofReal ((((lowerBlock G)ᴴ * lowerBlock G).det.re) ^ p))
      (hdens_meas.mul (hY_det_meas.comp hlower_meas))]
    have hpi_split : (Real.pi ^ (T * M))⁻¹ =
        (Real.pi ^ (M * (T - M)))⁻¹ * (Real.pi ^ (M * M))⁻¹ := by
      have hTM : T * M = M * (T - M) + M * M := by
        have hT : T = (T - M) + M := (Nat.sub_add_cancel hM).symm
        conv_lhs => rw [hT]
        ring
      rw [hTM, pow_add, mul_inv]
    have hinner : ∀ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
        (∫⁻ B : Matrix (Fin M) (Fin M) ℂ,
          ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
            Real.exp (-((affineChartFrameMatrix hM tildeA * B)ᴴ *
              (affineChartFrameMatrix hM tildeA * B)).trace.re)) *
            ENNReal.ofReal ((((lowerBlock (affineChartFrameMatrix hM tildeA * B))ᴴ *
              lowerBlock (affineChartFrameMatrix hM tildeA * B)).det.re) ^ p) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) ∂volume) =
        (ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
          ∫⁻ C : Matrix (Fin M) (Fin M) ℂ,
            ENNReal.ofReal (((Cᴴ * C).det.re) ^ (((T - M : ℕ) : ℝ) + p))
            ∂(stdComplexGaussianMatrixMeasure M M)) *
          ENNReal.ofReal
            ((((tildeAᴴ * tildeA).det.re) ^ p) *
              (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) := fun tildeA ↦ by
      let S : Matrix (Fin M) (Fin M) ℂ := 1 + tildeAᴴ * tildeA
      have hS : S.PosDef := posDef_one_add_conjTranspose_mul_self tildeA
      have hA_nonneg : 0 ≤ (tildeAᴴ * tildeA).det.re := by
        rw [← gram_col_eq_conjTranspose_mul_self, ← exteriorPower.norm_ιMulti_sq_complex]
        positivity
      have hae : ∀ᵐ B : Matrix (Fin M) (Fin M) ℂ ∂volume,
          ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ *
            Real.exp (-((affineChartFrameMatrix hM tildeA * B)ᴴ *
              (affineChartFrameMatrix hM tildeA * B)).trace.re)) *
            ENNReal.ofReal ((((lowerBlock (affineChartFrameMatrix hM tildeA * B))ᴴ *
              lowerBlock (affineChartFrameMatrix hM tildeA * B)).det.re) ^ p) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (T - M)) =
          (ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
            ENNReal.ofReal (((tildeAᴴ * tildeA).det.re) ^ p)) *
            (ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
              ENNReal.ofReal ((Complex.normSq B.det) ^ (((T - M : ℕ) : ℝ) + p))) := by
        filter_upwards [ae_det_ne_zero_volume_matrix M] with B hB
        have hB_pos : 0 < Complex.normSq B.det := Complex.normSq_pos.mpr hB
        have hlow : lowerBlock (affineChartFrameMatrix hM tildeA * B) = tildeA * B := by
          rw [affineChartFrameMatrix_mul_eq_symm]; simp [lowerBlock]
        have hdet_low : ((tildeA * B)ᴴ * (tildeA * B)).det.re =
            (tildeAᴴ * tildeA).det.re * Complex.normSq B.det := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc tildeAᴴ tildeA B, Matrix.det_mul, Matrix.det_mul,
            Matrix.det_conjTranspose, mul_left_comm, Complex.star_def,
            Complex.conj_mul', ← Complex.ofReal_pow, Complex.normSq_eq_norm_sq,
            mul_comm _ (Complex.ofReal _), Complex.re_ofReal_mul, mul_comm]
        have hgram : (affineChartFrameMatrix hM tildeA * B)ᴴ *
            (affineChartFrameMatrix hM tildeA * B) = Bᴴ * S * B := by
          rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (affineChartFrameMatrix hM tildeA)ᴴ,
            conjTranspose_mul_self_affineChartFrameMatrix, ← Matrix.mul_assoc]
        rw [hlow, hdet_low, hgram, hpi_split, Real.mul_rpow hA_nonneg hB_pos.le,
          mul_assoc ((Real.pi ^ (M * (T - M)))⁻¹), ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (Real.rpow_nonneg hA_nonneg p),
          ← Real.rpow_natCast (Complex.normSq B.det) (T - M),
          Real.rpow_add hB_pos, ENNReal.ofReal_mul (Real.rpow_nonneg hB_pos.le _)]
        ring
      have htrS_meas : Measurable fun B : Matrix (Fin M) (Fin M) ℂ ↦
          ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) :=
        (continuous_const.mul
          (Real.continuous_exp.comp
            (continuous_trace_quad_posDef S).neg)).measurable.ennreal_ofReal
      have hmeasB : Measurable fun B : Matrix (Fin M) (Fin M) ℂ ↦
          ENNReal.ofReal ((Real.pi ^ (M * M))⁻¹ * Real.exp (-(Bᴴ * S * B).trace.re)) *
            ENNReal.ofReal ((Complex.normSq B.det) ^ (((T - M : ℕ) : ℝ) + p)) :=
        htrS_meas.mul
          ((((Complex.continuous_normSq.comp continuous_id.matrix_det).measurable.pow_const
            (((T - M : ℕ) : ℝ) + p))).ennreal_ofReal)
      have hexpTp : -(M : ℝ) - (((T - M : ℕ) : ℝ) + p) = -(T + p) := by
        rw [Nat.cast_sub hM]; ring
      rw [lintegral_congr_ae hae, lintegral_const_mul _ hmeasB,
        lintegral_exp_trace_posDef_mul_normSq_det_rpow hS (((T - M : ℕ) : ℝ) + p), hexpTp,
        ENNReal.ofReal_mul (Real.rpow_nonneg hA_nonneg p)]
      ring
    simp_rw [hinner]
    have hdetA : Measurable fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
        ENNReal.ofReal
          ((((tildeAᴴ * tildeA).det.re) ^ p) *
            (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) := by
      have h1 : Continuous fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
          (tildeAᴴ * tildeA).det.re :=
        Complex.continuous_re.comp
          (((continuous_id.matrix_conjTranspose).matrix_mul continuous_id).matrix_det)
      have h2 : Continuous fun tildeA : Matrix (Fin (T - M)) (Fin M) ℂ ↦
          (1 + tildeAᴴ * tildeA).det.re :=
        Complex.continuous_re.comp
          ((continuous_const.add ((continuous_id.matrix_conjTranspose).matrix_mul
            continuous_id)).matrix_det)
      exact ((h1.measurable.pow_const p).mul (h2.measurable.pow_const (-(T + p)))).ennreal_ofReal
    exact lintegral_const_mul _ hdetA
  -- Step 3: Solve for the affine-chart integral using the two Gaussian Gram-determinant moments.
  have hEq := hRHS.symm.trans hLHS
  have hs_C : -((M - M + 1 : ℕ) : ℝ) < ((T - M : ℕ) : ℝ) + p := by
    simp only [Nat.sub_self, zero_add, Nat.cast_one, Nat.cast_sub hM]
    have hM_nonneg : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    linarith
  rw [lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure le_rfl hs_C] at hEq
  have hC_rewrite : (∏ j ∈ Finset.range M,
        ENNReal.ofReal
          (Real.Gamma ((M - j : ℕ) + (((T - M : ℕ) : ℝ) + p)) / Real.Gamma (M - j : ℕ))) =
      ∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjT : ((M - j : ℕ) : ℝ) + (((T - M : ℕ) : ℝ) + p) = (T - j : ℕ) + p := by
      have hnat : (M - j) + (T - M) = T - j := by omega
      calc ((M - j : ℕ) : ℝ) + (((T - M : ℕ) : ℝ) + p)
          = (((M - j) + (T - M) : ℕ) : ℝ) + p := by push_cast; ring
        _ = (T - j : ℕ) + p := by rw [hnat]
    rw [hjT]
  rw [hC_rewrite] at hEq
  have hvol_eq := (stdComplexGaussianMatrixMeasure_det_moment_T_sub_M hM).symm
  have hs_C0 : -((M - M + 1 : ℕ) : ℝ) < ((T - M : ℕ) : ℝ) := by
    simp only [Nat.sub_self, zero_add, Nat.cast_one]
    linarith [Nat.cast_nonneg (α := ℝ) (T - M)]
  rw [lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure le_rfl hs_C0] at hvol_eq
  have hC0_rewrite : (∏ j ∈ Finset.range M,
        ENNReal.ofReal
          (Real.Gamma ((M - j : ℕ) + ((T - M : ℕ) : ℝ)) / Real.Gamma (M - j : ℕ))) =
      ∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma (T - j : ℕ) / Real.Gamma (M - j : ℕ)) := by
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hjT : ((M - j : ℕ) : ℝ) + ((T - M : ℕ) : ℝ) = (T - j : ℕ) := by
      exact_mod_cast (by omega : (M - j) + (T - M) = T - j)
    rw [hjT]
  rw [hC0_rewrite] at hvol_eq
  set I_A := ∫⁻ tildeA : Matrix (Fin (T - M)) (Fin M) ℂ,
      ENNReal.ofReal
        ((((tildeAᴴ * tildeA).det.re) ^ p) *
          (((1 + tildeAᴴ * tildeA).det.re) ^ (-(T + p)))) ∂volume
  have hcross : (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) *
      (ENNReal.ofReal (grassmannianVolume M T)⁻¹ * I_A) =
      (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma (T - j : ℕ) / Real.Gamma (M - j : ℕ))) *
      (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - M - j : ℕ) + p) / Real.Gamma (T - M - j : ℕ))) := by
    calc (∏ j ∈ Finset.range M,
            ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) *
          (ENNReal.ofReal (grassmannianVolume M T)⁻¹ * I_A)
        = (∏ j ∈ Finset.range M,
            ENNReal.ofReal (Real.Gamma (T - j : ℕ) / Real.Gamma (M - j : ℕ))) *
          ((ENNReal.ofReal ((Real.pi ^ (M * (T - M)))⁻¹) *
            ∏ j ∈ Finset.range M,
              ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) * I_A) := by
          rw [hvol_eq]; ring
      _ = _ := by rw [hEq]
  have hcancel : (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma (T - j : ℕ) / Real.Gamma (M - j : ℕ))) *
      (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - M - j : ℕ) + p) / Real.Gamma (T - M - j : ℕ))) =
      (∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) *
      (∏ j ∈ Finset.range M,
        ENNReal.ofReal
          ((Real.Gamma (T - j : ℕ) * Real.Gamma ((T - M - j : ℕ) + p)) /
            (Real.Gamma (T - M - j : ℕ) * Real.Gamma ((T - j : ℕ) + p)))) := by
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    rw [Finset.mem_range] at hj
    have hTj_pos : (0 : ℝ) < (T - j : ℕ) := Nat.cast_pos.mpr (by omega)
    have hMj_pos : (0 : ℝ) < (M - j : ℕ) := Nat.cast_pos.mpr (by omega)
    have hTMj_pos : (0 : ℝ) < (T - M - j : ℕ) := Nat.cast_pos.mpr (by omega)
    have hTMjp_pos : (0 : ℝ) < (T - M - j : ℕ) + p := by
      have hle : (T - 2 * M + 1 : ℝ) ≤ (T - M - j : ℕ) := by
        have hnat : T - 2 * M + 1 ≤ T - M - j := by omega
        have h1 : ((T - 2 * M + 1 : ℕ) : ℝ) = (T : ℝ) - 2 * M + 1 := by
          rw [Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith [(Nat.cast_le (α := ℝ)).mpr hnat]
      linarith
    have hTjp_pos : (0 : ℝ) < (T - j : ℕ) + p := by
      have hle : ((T - M - j : ℕ) : ℝ) ≤ (T - j : ℕ) :=
        Nat.cast_le.mpr (by omega)
      linarith
    have hG1 := (Real.Gamma_pos_of_pos hTj_pos).ne'
    have hG2 := (Real.Gamma_pos_of_pos hMj_pos).ne'
    have hG3 := (Real.Gamma_pos_of_pos hTMj_pos).ne'
    have hG4 := (Real.Gamma_pos_of_pos hTMjp_pos).ne'
    have hG5 := (Real.Gamma_pos_of_pos hTjp_pos).ne'
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hcancel] at hcross
  have hprod_ne_zero : (∏ j ∈ Finset.range M,
      ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    rw [Finset.mem_range] at hj
    have hMj_pos : (0 : ℝ) < (M - j : ℕ) := Nat.cast_pos.mpr (by omega)
    have hTjp_pos : (0 : ℝ) < (T - j : ℕ) + p := by
      have hle : (T - 2 * M + 1 : ℝ) ≤ (T - j : ℕ) := by
        have hnat : T - 2 * M + 1 ≤ T - j := by omega
        have h1 : ((T - 2 * M + 1 : ℕ) : ℝ) = (T : ℝ) - 2 * M + 1 := by
          rw [Nat.cast_add, Nat.cast_sub h2M, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
        linarith [(Nat.cast_le (α := ℝ)).mpr hnat]
      linarith
    exact ENNReal.ofReal_ne_zero_iff.mpr
      (div_pos (Real.Gamma_pos_of_pos hTjp_pos) (Real.Gamma_pos_of_pos hMj_pos))
  have hprod_ne_top : (∏ j ∈ Finset.range M,
      ENNReal.ofReal (Real.Gamma ((T - j : ℕ) + p) / Real.Gamma (M - j : ℕ))) ≠ ∞ :=
    ENNReal.prod_ne_top fun _ _ ↦ ENNReal.ofReal_ne_top
  exact (ENNReal.mul_right_inj hprod_ne_zero hprod_ne_top).mp hcross

end

end Papers.arxiv_2210_02125

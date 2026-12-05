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

public import Papers.arxiv_2210_02125.ChordalProduct
public import TauCeti.LinearAlgebra.Complex.Determinant
public import TauCeti.MeasureTheory.Measure.Lebesgue.Matrix
public import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
public import TauCeti.MeasureTheory.Measure.PiWithDensity
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gamma.Basic
public import TauCeti.Probability.Distributions.Gaussian.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
public import TauCeti.RepresentationTheory.Compact.Haar

import Mathlib.LinearAlgebra.Matrix.MvPolynomial
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Unitary-Invariant Grassmannian Haar Measure and Complex Gaussian Gram-Determinant Moments

This module establishes the measure-theoretic foundation for Appendix A and Section 2 of
`arXiv:2210.02125v1` (*Statistical characterization of the chordal product determinant of
Grassmannian codes*, by Javier Álvarez-Vizoso, Carlos Beltrán, Diego Cuevas, Ignacio Santamaría,
Vít Tuček, and Gunnar Peters):

1. **Borel structure and normalized $U(T)$-invariant Haar probability measure on
   $\mathbb{G}r(M, \mathbb{C}^T)$**:
   `instMeasurableSpaceFiniteGrassmannian`, `instBorelSpaceFiniteGrassmannian`,
   `grassmannianHaarProb`, `instIsProbabilityMeasureGrassmannianHaarProb`,
   `measurePreserving_unitary_smul_grassmannianHaarProb`, and uniqueness
   `eq_grassmannianHaarProb_of_unitaryInvariant`.
2. **Standard complex Gaussian matrix law and column-span pushforward**:
   `stdComplexGaussianMatrixMeasure`, `stdComplexGaussianMatrixMeasure_eq_withDensity`,
   left unitary invariance `measurePreserving_unitary_mul_stdComplexGaussianMatrixMeasure`,
   almost-sure full column rank `ae_det_ne_zero_volume_matrix`,
   `ae_linearIndependent_col_stdComplexGaussianMatrixMeasure`,
   measurable column-span map `colSpanOrBase`, and the pushforward theorem
   `map_colSpanOrBase_stdComplexGaussianMatrixMeasure_eq_grassmannianHaarProb`.
3. **Complex Gaussian Gram-determinant moments**:
   `lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure`, proved by column-by-column
   orthogonal projection and `TauCeti.Probability.integral_rpow_gammaMeasure`.
-/

@[expose] public section

namespace Papers.arxiv_2210_02125

open Filter MeasureTheory Metric Module ProbabilityTheory Real Set TauCeti
open TauCeti.finiteGrassmannian TauCeti.Probability Topology
open scoped BigOperators ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator NNReal RealInnerProductSpace

noncomputable section

variable {M T N : ℕ}

/-! ### 1. Borel Structure and Unitary-Invariant Haar Probability Measure on
$\mathbb{G}r(M, \mathbb{C}^T)$ -/

/-- Scoped Borel `MeasurableSpace` on `TauCeti.finiteGrassmannian ℂ M T`. -/
scoped instance instMeasurableSpaceFiniteGrassmannian :
    MeasurableSpace (finiteGrassmannian ℂ M T) :=
  borel (finiteGrassmannian ℂ M T)

/-- Scoped `BorelSpace` instance on `TauCeti.finiteGrassmannian ℂ M T`. -/
scoped instance instBorelSpaceFiniteGrassmannian :
    BorelSpace (finiteGrassmannian ℂ M T) :=
  ⟨rfl⟩

private instance instSecondCountableTopologyUnitaryGroup (n : ℕ) :
    SecondCountableTopology (Matrix.unitaryGroup (Fin n) ℂ) :=
  TopologicalSpace.secondCountableTopology_induced _ (Matrix (Fin n) (Fin n) ℂ) Subtype.val

private instance instMeasurableMul₂UnitaryGroup (n : ℕ) :
    MeasurableMul₂ (Matrix.unitaryGroup (Fin n) ℂ) :=
  ContinuousMul.measurableMul₂

/-- The canonical $U(T)$-invariant uniform (Haar) probability measure on
$\mathbb{G}r(M, \mathbb{C}^T)$ for $M \le T$, obtained by pushing forward the normalized Haar
probability measure `TauCeti.haarProb` on $U(T)$ along the orbit map $U \mapsto U \cdot B_0$
at `basePlane ℂ hM`. -/
def grassmannianHaarProb (hM : M ≤ T) : Measure (finiteGrassmannian ℂ M T) :=
  (haarProb (Matrix.unitaryGroup (Fin T) ℂ)).map (fun U ↦ U • basePlane ℂ hM)

theorem grassmannianHaarProb_def (hM : M ≤ T) :
    grassmannianHaarProb hM =
      (haarProb (Matrix.unitaryGroup (Fin T) ℂ)).map (fun U ↦ U • basePlane ℂ hM) := rfl

theorem measurable_unitary_smul_grassmannian :
    Measurable fun p : Matrix.unitaryGroup (Fin T) ℂ × finiteGrassmannian ℂ M T ↦ p.1 • p.2 :=
  continuous_smul.measurable

theorem measurable_unitary_smul_grassmannian_right (U : Matrix.unitaryGroup (Fin T) ℂ) :
    Measurable fun V : finiteGrassmannian ℂ M T ↦ U • V :=
  (continuous_const_smul U).measurable

theorem measurable_unitary_smul_grassmannian_left (V : finiteGrassmannian ℂ M T) :
    Measurable fun U : Matrix.unitaryGroup (Fin T) ℂ ↦ U • V :=
  (continuous_smul.comp (continuous_id.prodMk continuous_const)).measurable

/-- `grassmannianHaarProb hM` is a probability measure on $\mathbb{G}r(M, \mathbb{C}^T)$. -/
instance instIsProbabilityMeasureGrassmannianHaarProb (hM : M ≤ T) :
    IsProbabilityMeasure (grassmannianHaarProb hM) :=
  (Measure.isProbabilityMeasure_map_iff
    (measurable_unitary_smul_grassmannian_left (basePlane ℂ hM)).aemeasurable).2 inferInstance

/-- Left action by any unitary matrix $U \in U(T)$ preserves `grassmannianHaarProb hM`. -/
theorem measurePreserving_unitary_smul_grassmannianHaarProb (hM : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    MeasurePreserving (fun V : finiteGrassmannian ℂ M T ↦ U • V)
      (grassmannianHaarProb hM) (grassmannianHaarProb hM) where
  measurable := measurable_unitary_smul_grassmannian_right U
  map_eq := by
    let B₀ := basePlane ℂ hM
    rw [grassmannianHaarProb_def,
      Measure.map_map (measurable_unitary_smul_grassmannian_right U)
        (measurable_unitary_smul_grassmannian_left B₀)]
    have hcomp : (fun V : finiteGrassmannian ℂ M T ↦ U • V) ∘ (fun W ↦ W • B₀) =
        (fun W ↦ W • B₀) ∘ (U * ·) := funext fun W ↦ (mul_smul U W B₀).symm
    rw [hcomp, ← Measure.map_map (measurable_unitary_smul_grassmannian_left B₀)
      (measurable_const_mul U), map_mul_left_eq_self]

/-- **Uniqueness of the $U(T)$-invariant probability measure on $\mathbb{G}r(M, \mathbb{C}^T)$**:
any probability measure on `finiteGrassmannian ℂ M T` invariant under $U(T)$ coincides with
`grassmannianHaarProb hM`. -/
theorem eq_grassmannianHaarProb_of_unitaryInvariant (hM : M ≤ T)
    (μ : Measure (finiteGrassmannian ℂ M T)) [IsProbabilityMeasure μ]
    (hinv : ∀ U : Matrix.unitaryGroup (Fin T) ℂ, μ.map (fun V ↦ U • V) = μ) :
    μ = grassmannianHaarProb hM := by
  let γ := haarProb (Matrix.unitaryGroup (Fin T) ℂ)
  let B₀ := basePlane ℂ hM
  ext s hs
  let g : finiteGrassmannian ℂ M T → ℝ≥0∞ := s.indicator (fun _ ↦ 1)
  have hg : Measurable g := measurable_const.indicator hs
  let f : Matrix.unitaryGroup (Fin T) ℂ × finiteGrassmannian ℂ M T → ℝ≥0∞ :=
    fun p ↦ g (p.1 • p.2)
  have hf : Measurable f := hg.comp measurable_unitary_smul_grassmannian
  have hLHS : ∫⁻ U, ∫⁻ V, f (U, V) ∂μ ∂γ = μ s := by
    have hinner : ∀ U : Matrix.unitaryGroup (Fin T) ℂ, ∫⁻ V, f (U, V) ∂μ = μ s := fun U ↦ by
      change ∫⁻ V, g (U • V) ∂μ = μ s
      rw [← lintegral_map hg (measurable_unitary_smul_grassmannian_right U), hinv U]
      exact lintegral_indicator_one hs
    simp_rw [hinner]; simp [γ]
  have hRHS : ∫⁻ V, ∫⁻ U, f (U, V) ∂γ ∂μ = grassmannianHaarProb hM s := by
    have hinner : ∀ V : finiteGrassmannian ℂ M T,
        ∫⁻ U, f (U, V) ∂γ = grassmannianHaarProb hM s := fun V ↦ by
      obtain ⟨R, rfl⟩ := unitaryGroup_smul_basePlane_surjective hM V
      change ∫⁻ U, g (U • (R • B₀)) ∂γ = _
      simp_rw [← mul_smul]
      rw [lintegral_mul_right_eq_self (fun U ↦ g (U • B₀)) R,
        ← lintegral_map hg (measurable_unitary_smul_grassmannian_left B₀)]
      exact lintegral_indicator_one hs
    simp_rw [hinner]; simp
  have hfub := (lintegral_prod (μ := γ) (ν := μ) f hf.aemeasurable).symm.trans
    (lintegral_prod_symm (μ := γ) (ν := μ) f hf.aemeasurable)
  rw [hLHS, hRHS] at hfub; exact hfub

/-! ### 2. Standard Complex Gaussian Matrix Law and Unitary Column-Span Pushforward -/

/-- Measurable equivalence identifying an $M$-tuple of columns in $\mathbb{C}^T$ with a
$T \times M$ complex matrix. -/
def colToMatrixEquiv (T M : ℕ) :
    (Fin M → Fin T → ℂ) ≃ᵐ Matrix (Fin T) (Fin M) ℂ where
  toFun c := Matrix.of fun i j ↦ c j i
  invFun G := G.col
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [Matrix.measurable_iff]
    intro i j
    exact (measurable_pi_apply i).comp (measurable_pi_apply j)
  measurable_invFun :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      Matrix.measurable_apply (i := i) (j := j)

@[simp]
theorem colToMatrixEquiv_apply (c : Fin M → Fin T → ℂ) (i : Fin T) (j : Fin M) :
    colToMatrixEquiv T M c i j = c j i :=
  rfl

theorem volume_preserving_colToMatrixEquiv (T M : ℕ) :
    MeasurePreserving (colToMatrixEquiv T M) volume volume := by
  let e : (Σ _ : Fin M, Fin T) ≃ (Σ _ : Fin T, Fin M) :=
    (Equiv.sigmaEquivProd (Fin M) (Fin T)).trans
      ((Equiv.prodComm (Fin M) (Fin T)).trans (Equiv.sigmaEquivProd (Fin T) (Fin M)).symm)
  have h1 := (TauCeti.measurePreserving_piCurry
    (fun _ : Fin M ↦ fun _ : Fin T ↦ (volume : Measure ℂ))).symm (MeasurableEquiv.piCurry _)
  have h2 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin T, Fin M) ↦ (volume : Measure ℂ)) e
  have h3 := TauCeti.measurePreserving_piCurry
    (fun _ : Fin T ↦ fun _ : Fin M ↦ (volume : Measure ℂ))
  have h4 := Matrix.volume_preserving_ofMeasurableEquiv (Fin T) (Fin M) ℂ
  simp only [volume_pi] at h4 ⊢
  refine (((h4.comp h3).comp h2).comp h1).congr (colToMatrixEquiv T M).measurable
    (Eventually.of_forall fun c ↦ ?_)
  ext i j
  simp only [Function.comp_apply, colToMatrixEquiv_apply,
    Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry]
  have hpi : (MeasurableEquiv.piCurry (fun _ : Fin M ↦ fun _ : Fin T ↦ ℂ)).symm c =
      fun p : (Σ _ : Fin M, Fin T) ↦ c p.1 p.2 := rfl
  rw [hpi]
  have hswap := MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin T, Fin M) ↦ ℂ) e (fun p : (Σ _ : Fin M, Fin T) ↦ c p.1 p.2) ⟨j, i⟩
  simpa [e, Sigma.curry] using hswap

/-- The standard proper complex Gaussian matrix probability measure on
$\mathbb{C}^{T \times M}$, whose columns are i.i.d. $\mathcal{CN}(0, I_T)$. -/
def stdComplexGaussianMatrixMeasure (T M : ℕ) : Measure (Matrix (Fin T) (Fin M) ℂ) :=
  (Measure.pi fun _ : Fin M ↦
    properComplexGaussianMeasure (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)).map
    (colToMatrixEquiv T M)

instance instIsProbabilityMeasureStdComplexGaussianMatrixMeasure (T M : ℕ) :
    IsProbabilityMeasure (stdComplexGaussianMatrixMeasure T M) :=
  (Measure.isProbabilityMeasure_map_iff (colToMatrixEquiv T M).measurable.aemeasurable).2
    inferInstance

private lemma sum_col_dotProduct_eq_trace_re (G : Matrix (Fin T) (Fin M) ℂ) :
    (∑ j : Fin M, (star (G.col j) ⬝ᵥ G.col j).re) = (Gᴴ * G).trace.re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    dotProduct, Matrix.col_apply, Pi.star_apply, Complex.re_sum]

/-- Explicit Lebesgue density of `stdComplexGaussianMatrixMeasure T M`:
$$\pi^{-T M} \exp(-\mathrm{Re}\mathrm{tr}(G^H G)).$$ -/
theorem stdComplexGaussianMatrixMeasure_eq_withDensity (T M : ℕ) :
    stdComplexGaussianMatrixMeasure T M =
      (volume : Measure (Matrix (Fin T) (Fin M) ℂ)).withDensity fun G ↦
        ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) := by
  have hcol : properComplexGaussianMeasure (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ) =
      (volume : Measure (Fin T → ℂ)).withDensity
        (properComplexGaussianPDF (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)) :=
    properComplexGaussianMeasure_eq_withDensity 0 Matrix.PosDef.one
  have : IsProbabilityMeasure
      ((volume : Measure (Fin T → ℂ)).withDensity
        (properComplexGaussianPDF (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ))) := by
    rw [← hcol]; infer_instance
  unfold stdComplexGaussianMatrixMeasure
  have hfam : (fun _ : Fin M ↦
        properComplexGaussianMeasure (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)) =
      fun _ : Fin M ↦ (volume : Measure (Fin T → ℂ)).withDensity
        (properComplexGaussianPDF (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)) :=
    funext fun _ ↦ hcol
  rw [hfam, TauCeti.pi_withDensity (fun _ : Fin M ↦ (volume : Measure (Fin T → ℂ)))
      (fun _ ↦ measurable_properComplexGaussianPDF 0 1)]
  rw [← volume_pi, MeasurableEquiv.map_withDensity,
    (volume_preserving_colToMatrixEquiv T M).map_eq]
  refine withDensity_congr_ae (Eventually.of_forall fun G ↦ ?_)
  change (∏ j : Fin M, properComplexGaussianPDF (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)
      (G.col j)) =
    ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re))
  have hpdf : ∀ j : Fin M,
      properComplexGaussianPDF (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ) (G.col j) =
        ENNReal.ofReal (properComplexGaussianPDFReal (0 : Fin T → ℂ)
          (1 : Matrix (Fin T) (Fin T) ℂ) (G.col j)) := fun j ↦
    congrFun (properComplexGaussianPDF_eq_ofReal 0 1) (G.col j)
  simp_rw [hpdf,
    ← ENNReal.ofReal_prod_of_nonneg (fun j _ ↦ properComplexGaussianPDFReal_nonneg 0 1 (G.col j)),
    properComplexGaussianPDFReal_of_posDef 0 _ (Matrix.PosDef.one (n := Fin T))]
  congr 1
  simp only [sub_zero, inv_one, Matrix.one_mulVec, Fintype.card_fin, Matrix.det_one,
    Complex.one_re, mul_one, div_eq_inv_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, ← inv_pow, ← pow_mul, ← Real.exp_sum, Finset.sum_neg_distrib,
    sum_col_dotProduct_eq_trace_re]

/-- Left multiplication by any unitary matrix $U \in U(T)$ preserves
`stdComplexGaussianMatrixMeasure T M`. -/
theorem measurePreserving_unitary_mul_stdComplexGaussianMatrixMeasure (T M : ℕ)
    (U : Matrix.unitaryGroup (Fin T) ℂ) :
    MeasurePreserving (fun G : Matrix (Fin T) (Fin M) ℂ ↦ (U : Matrix (Fin T) (Fin T) ℂ) * G)
      (stdComplexGaussianMatrixMeasure T M) (stdComplexGaussianMatrixMeasure T M) := by
  let mU : Matrix (Fin T) (Fin T) ℂ → Matrix (Fin T) (Fin M) ℂ → Matrix (Fin T) (Fin M) ℂ :=
    (· * ·)
  have hmU : Measurable (mU (U : Matrix (Fin T) (Fin T) ℂ)) :=
    (continuous_const.matrix_mul continuous_id).measurable
  refine ⟨hmU, ?_⟩
  let μ₀ := properComplexGaussianMeasure (0 : Fin T → ℂ) (1 : Matrix (Fin T) (Fin T) ℂ)
  let fU : (Fin T → ℂ) → (Fin T → ℂ) := fun z ↦ (U : Matrix (Fin T) (Fin T) ℂ) *ᵥ z
  have hfU_meas : Measurable fU := (continuous_const.matrix_mulVec continuous_id).measurable
  let fU_pi : (Fin M → Fin T → ℂ) → (Fin M → Fin T → ℂ) := fun c j ↦ fU (c j)
  have hfU_pi : Measurable fU_pi :=
    Measurable.of_eval fun j ↦ hfU_meas.comp (measurable_pi_apply j)
  have hmap₀ : μ₀.map fU = μ₀ := by
    have h := map_affine_properComplexGaussianMeasure (0 : Fin T → ℂ) Matrix.PosSemidef.one
      (U : Matrix (Fin T) (Fin T) ℂ) 0
    have hUU : (U : Matrix (Fin T) (Fin T) ℂ) * (U : Matrix (Fin T) (Fin T) ℂ)ᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp U.2
    dsimp only [μ₀, fU]
    simpa [hUU] using h
  have : SigmaFinite (μ₀.map fU) := by rw [hmap₀]; infer_instance
  have hpi : (Measure.pi fun _ : Fin M ↦ μ₀).map fU_pi =
      Measure.pi fun _ : Fin M ↦ μ₀ := by
    dsimp only [fU_pi]
    rw [Measure.pi_map_pi (fun _ ↦ hfU_meas.aemeasurable)]
    simp [hmap₀]
  have hcomm : mU (U : Matrix (Fin T) (Fin T) ℂ) ∘ colToMatrixEquiv T M =
      colToMatrixEquiv T M ∘ fU_pi := by
    funext c; ext i j
    simp [mU, fU_pi, colToMatrixEquiv_apply, fU, Matrix.mul_apply, Matrix.mulVec, dotProduct]
  unfold stdComplexGaussianMatrixMeasure
  change ((Measure.pi fun _ : Fin M ↦ μ₀).map (colToMatrixEquiv T M)).map
      (mU (U : Matrix (Fin T) (Fin T) ℂ)) =
    (Measure.pi fun _ : Fin M ↦ μ₀).map (colToMatrixEquiv T M)
  rw [Measure.map_map hmU (colToMatrixEquiv T M).measurable,
    hcomm, ← Measure.map_map (colToMatrixEquiv T M).measurable hfU_pi, hpi]

private lemma nullSingletonClass_volume_complex : NullSingletonClass (volume : Measure ℂ) where
  measure_singleton z :=
    measure_mono_null (fun _ hw ↦ congrArg Complex.re hw) (Complex.volume_setOf_re_eq z.re)

private def prodToMatrixEquivComplex (T M : ℕ) :
    (Fin T × Fin M → ℂ) ≃ᵐ Matrix (Fin T) (Fin M) ℂ where
  toFun f := Matrix.of fun i j ↦ f (i, j)
  invFun G := fun p ↦ G p.1 p.2
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    rw [Matrix.measurable_iff]; intro i j; exact measurable_pi_apply (i, j)
  measurable_invFun :=
    Measurable.of_eval fun p ↦ Matrix.measurable_apply (i := p.1) (j := p.2)

private lemma volume_preserving_prodToMatrixEquivComplex (T M : ℕ) :
    MeasurePreserving (prodToMatrixEquivComplex T M)
      (Measure.pi fun _ : Fin T × Fin M ↦ (volume : Measure ℂ))
      (volume : Measure (Matrix (Fin T) (Fin M) ℂ)) := by
  let e : (Fin T × Fin M) ≃ (Σ _ : Fin T, Fin M) := (Equiv.sigmaEquivProd (Fin T) (Fin M)).symm
  have h1 := measurePreserving_piCongrLeft (fun _ : (Σ _ : Fin T, Fin M) ↦ (volume : Measure ℂ)) e
  have h2 := TauCeti.measurePreserving_piCurry
    (fun _ : Fin T ↦ fun _ : Fin M ↦ (volume : Measure ℂ))
  have h3 := Matrix.volume_preserving_ofMeasurableEquiv (Fin T) (Fin M) ℂ
  simp only [volume_pi] at h3
  refine ((h3.comp h2).comp h1).congr (prodToMatrixEquivComplex T M).measurable
    (Eventually.of_forall fun f ↦ ?_)
  ext i j
  simp only [Function.comp_apply, prodToMatrixEquivComplex, MeasurableEquiv.coe_mk,
    Matrix.of_apply, Matrix.ofMeasurableEquiv_apply, MeasurableEquiv.coe_piCurry, Sigma.curry, e]
  exact (MeasurableEquiv.piCongrLeft_apply_apply
    (β := fun _ : (Σ _ : Fin T, Fin M) ↦ ℂ)
    (Equiv.sigmaEquivProd (Fin T) (Fin M)).symm f ⟨i, j⟩).symm

/-- For $M \le T$, Lebesgue-almost every matrix $G \in \mathbb{C}^{T \times M}$ has nonvanishing
leading $M \times M$ minor. -/
theorem ae_det_leadingMinor_ne_zero_volume {M T : ℕ} (hM : M ≤ T) :
    ∀ᵐ G : Matrix (Fin T) (Fin M) ℂ ∂volume, (G.submatrix (Fin.castLE hM) id).det ≠ 0 := by
  have : NullSingletonClass (volume : Measure ℂ) := nullSingletonClass_volume_complex
  let r : Fin M ↪ Fin T := ⟨Fin.castLE hM, Fin.castLE_injective hM⟩
  let e : Fin M × Fin M ↪ Fin T × Fin M := r.prodMap (Function.Embedding.refl (Fin M))
  let P : MvPolynomial (Fin T × Fin M) ℂ :=
    MvPolynomial.rename e (Matrix.mvPolynomialX (Fin M) (Fin M) ℂ).det
  have hP : P ≠ 0 := fun h0 ↦ Matrix.det_mvPolynomialX_ne_zero (Fin M) ℂ
    (MvPolynomial.rename_injective e e.injective (by simpa only [map_zero] using h0))
  have hae : ∀ᵐ x ∂(Measure.pi fun _ : Fin T × Fin M ↦ (volume : Measure ℂ)),
      MvPolynomial.eval x P ≠ 0 :=
    compl_mem_ae_iff.mpr (MvPolynomial.measure_pi_setOfPred_eval_eq_zero _ P hP)
  have hmeas_set : MeasurableSet {G : Matrix (Fin T) (Fin M) ℂ |
      (G.submatrix (Fin.castLE hM) id).det ≠ 0} :=
    (isClosed_singleton.preimage
      ((continuous_id.matrix_submatrix (Fin.castLE hM) id).matrix_det)).measurableSet.compl
  rw [← (volume_preserving_prodToMatrixEquivComplex T M).map_eq,
    ae_map_iff (prodToMatrixEquivComplex T M).measurable.aemeasurable hmeas_set]
  filter_upwards [hae] with x hx
  have heval : MvPolynomial.eval x P =
      ((prodToMatrixEquivComplex T M x).submatrix (Fin.castLE hM) id).det := by
    rw [MvPolynomial.eval_rename, Matrix.eval_det_mvPolynomialX]; congr 1
  exact fun hzero ↦ hx (heval.trans hzero)

/-- Lebesgue-almost every square complex matrix $B \in \mathbb{C}^{M \times M}$ is nonsingular. -/
theorem ae_det_ne_zero_volume_matrix (M : ℕ) :
    ∀ᵐ B : Matrix (Fin M) (Fin M) ℂ ∂volume, B.det ≠ 0 := by
  simpa using ae_det_leadingMinor_ne_zero_volume (le_rfl : M ≤ M)

private lemma mulVec_eq_sum_col (G : Matrix (Fin T) (Fin M) ℂ) (v : Fin M → ℂ) :
    G *ᵥ v = ∑ j : Fin M, v j • G.col j := by
  ext i
  simp [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm]

/-- A matrix $G \in \mathbb{C}^{T \times M}$ has linearly independent columns if and only if
$(G^H G)$ has nonzero determinant. -/
theorem linearIndependent_col_iff_det_conjTranspose_mul_self_ne_zero
    (G : Matrix (Fin T) (Fin M) ℂ) :
    LinearIndependent ℂ G.col ↔ (Gᴴ * G).det ≠ 0 := by
  rw [Fintype.linearIndependent_iff]
  constructor
  · intro hli
    have hpos : (Gᴴ * G).PosDef := by
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_conjTranspose_mul_self G, fun v hv ↦ ?_⟩
      have hdot : star v ⬝ᵥ (Gᴴ * G) *ᵥ v = star (G *ᵥ v) ⬝ᵥ (G *ᵥ v) := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.star_mulVec]
      have hne : G *ᵥ v ≠ 0 := fun h0 ↦ hv (funext (hli v (by rwa [← mulVec_eq_sum_col])))
      rw [hdot]
      exact Matrix.dotProduct_star_self_pos_iff.mpr hne
    exact hpos.det_pos.ne'
  · intro hdet v hv
    rw [← mulVec_eq_sum_col] at hv
    have h0 : (Gᴴ * G) *ᵥ v = 0 := by rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    have hinv : (Gᴴ * G)⁻¹ *ᵥ ((Gᴴ * G) *ᵥ v) = 0 := by rw [h0, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
      Matrix.one_mulVec] at hinv
    exact congrFun hinv

/-- If the leading $M \times M$ minor of $G \in \mathbb{C}^{T \times M}$ has nonzero determinant,
then the columns of $G$ are linearly independent. -/
theorem linearIndependent_col_of_det_leadingMinor_ne_zero {M T : ℕ} (hM : M ≤ T)
    {G : Matrix (Fin T) (Fin M) ℂ} (hdet : (G.submatrix (Fin.castLE hM) id).det ≠ 0) :
    LinearIndependent ℂ G.col := by
  rw [Fintype.linearIndependent_iff]
  intro v hv
  have hsub : (G.submatrix (Fin.castLE hM) id) *ᵥ v = 0 := by
    ext i
    have hi := congrFun hv (Fin.castLE hM i)
    simpa [Matrix.mulVec, dotProduct, Matrix.col_apply, mul_comm] using hi
  have hinv : (G.submatrix (Fin.castLE hM) id)⁻¹ *ᵥ
      ((G.submatrix (Fin.castLE hM) id) *ᵥ v) = 0 := by
    rw [hsub, Matrix.mulVec_zero]
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
    Matrix.one_mulVec] at hinv
  exact congrFun hinv

private lemma continuous_matrix_trace_re {m : ℕ} :
    Continuous fun A : Matrix (Fin m) (Fin m) ℂ ↦ A.trace.re := by
  change Continuous fun A : Matrix (Fin m) (Fin m) ℂ ↦ (∑ i : Fin m, A i i).re
  fun_prop

/-- For $M \le T$, `stdComplexGaussianMatrixMeasure T M`-almost every matrix $G$ has linearly
independent columns. -/
theorem ae_linearIndependent_col_stdComplexGaussianMatrixMeasure {M T : ℕ} (hM : M ≤ T) :
    ∀ᵐ G ∂stdComplexGaussianMatrixMeasure T M, LinearIndependent ℂ G.col := by
  have hdens_meas : Measurable fun G : Matrix (Fin T) (Fin M) ℂ ↦
      ENNReal.ofReal ((Real.pi ^ (T * M))⁻¹ * Real.exp (-(Gᴴ * G).trace.re)) := by
    have htr : Continuous fun G : Matrix (Fin T) (Fin M) ℂ ↦ (Gᴴ * G).trace.re :=
      continuous_matrix_trace_re.comp
        ((continuous_id.matrix_conjTranspose).matrix_mul continuous_id)
    exact (continuous_const.mul (Real.continuous_exp.comp htr.neg)).measurable.ennreal_ofReal
  rw [stdComplexGaussianMatrixMeasure_eq_withDensity, ae_withDensity_iff hdens_meas]
  filter_upwards [ae_det_leadingMinor_ne_zero_volume hM] with G hG _
  exact linearIndependent_col_of_det_leadingMinor_ne_zero hM hG

/-- The standard coordinate $M$-frame in $\mathbb{C}^T$ for $M \le T$. -/
def standardFullRankFrame (hM : M ≤ T) : finiteFullRankFrame ℂ M T :=
  ⟨fun i ↦ Pi.single (Fin.castLE hM i) 1, by
    simpa [Function.comp_def] using
      (Pi.basisFun ℂ (Fin T)).linearIndependent.comp _ (Fin.castLE_injective hM)⟩

/-- Measurable frame extraction sending $G \in \mathbb{C}^{T \times M}$ to its column frame when
linearly independent, and to `standardFullRankFrame hM` otherwise. -/
def frameOrStd (hM : M ≤ T) (G : Matrix (Fin T) (Fin M) ℂ) :
    finiteFullRankFrame ℂ M T :=
  @dite _ (LinearIndependent ℂ G.col) (Classical.propDecidable _)
    (fun h ↦ ⟨G.col, h⟩) (fun _ ↦ standardFullRankFrame hM)

/-- Measurable column-span map sending a $T \times M$ complex matrix $G$ to the $M$-dimensional
subspace $[G] \in \mathbb{G}r(M, \mathbb{C}^T)$ spanned by its columns when $G$ has full column
rank, and to `basePlane ℂ hM` on the null set of rank-deficient matrices. -/
def colSpanOrBase (hM : M ≤ T) (G : Matrix (Fin T) (Fin M) ℂ) :
    finiteGrassmannian ℂ M T :=
  frameSpan (frameOrStd hM G)

theorem colSpanOrBase_of_linearIndependent (hM : M ≤ T) {G : Matrix (Fin T) (Fin M) ℂ}
    (hG : LinearIndependent ℂ G.col) :
    colSpanOrBase hM G = frameSpan ⟨G.col, hG⟩ := by
  unfold colSpanOrBase frameOrStd
  rw [dite_eq_left hG]

theorem colSpanOrBase_of_not_linearIndependent (hM : M ≤ T) {G : Matrix (Fin T) (Fin M) ℂ}
    (hG : ¬ LinearIndependent ℂ G.col) :
    colSpanOrBase hM G = basePlane ℂ hM := by
  unfold colSpanOrBase frameOrStd
  rw [dite_eq_right hG]
  apply Subtype.ext
  rw [coe_frameSpan, coe_basePlane]; rfl

@[fun_prop]
theorem measurable_colSpanOrBase (hM : M ≤ T) :
    Measurable (colSpanOrBase hM) := by
  classical
  have hS : MeasurableSet {G : Matrix (Fin T) (Fin M) ℂ | LinearIndependent ℂ G.col} := by
    have heq : {G : Matrix (Fin T) (Fin M) ℂ | LinearIndependent ℂ G.col} =
        {G | (Gᴴ * G).det ≠ 0} :=
      Set.ext fun G ↦ linearIndependent_col_iff_det_conjTranspose_mul_self_ne_zero G
    rw [heq]
    exact (isClosed_singleton.preimage
      (((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id).matrix_det)).measurableSet.compl
  have hcol : Measurable (fun G : Matrix (Fin T) (Fin M) ℂ ↦ G.col) :=
    Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
      Matrix.measurable_apply (i := i) (j := j)
  have hval : Measurable (fun G : Matrix (Fin T) (Fin M) ℂ ↦ (frameOrStd hM G).1) := by
    have heq : (fun G : Matrix (Fin T) (Fin M) ℂ ↦ (frameOrStd hM G).1) =
        fun G ↦ if G ∈ {G : Matrix (Fin T) (Fin M) ℂ | LinearIndependent ℂ G.col}
          then G.col else (standardFullRankFrame hM).1 := by
      funext G
      change (if h : LinearIndependent ℂ G.col then (⟨G.col, h⟩ : finiteFullRankFrame ℂ M T)
        else standardFullRankFrame hM).1 =
        if LinearIndependent ℂ G.col then G.col else (standardFullRankFrame hM).1
      split_ifs <;> rfl
    rw [heq]
    exact Measurable.ite hS hcol measurable_const
  exact continuous_frameSpan.measurable.comp hval.subtype_mk

/-- Left-$U(T)$ equivariance of `colSpanOrBase` on full-column-rank matrices. -/
theorem colSpanOrBase_unitary_mul_of_linearIndependent (hM : M ≤ T)
    (U : Matrix.unitaryGroup (Fin T) ℂ) {G : Matrix (Fin T) (Fin M) ℂ}
    (hG : LinearIndependent ℂ G.col) :
    colSpanOrBase hM ((U : Matrix (Fin T) (Fin T) ℂ) * G) = U • colSpanOrBase hM G := by
  let f : finiteFullRankFrame ℂ M T := ⟨G.col, hG⟩
  have hUG_col : ((U : Matrix (Fin T) (Fin T) ℂ) * G).col =
      (finiteFullRankFrame.glMap (Unitary.toUnits U) f).1 := by
    ext j i
    simp [f, finiteFullRankFrame.coe_glMap, Matrix.col_apply, Matrix.mul_apply,
      Matrix.mulVec, dotProduct]
  have hUG : LinearIndependent ℂ ((U : Matrix (Fin T) (Fin T) ℂ) * G).col := by
    rw [hUG_col]; exact (finiteFullRankFrame.glMap (Unitary.toUnits U) f).2
  rw [colSpanOrBase_of_linearIndependent hM hUG, colSpanOrBase_of_linearIndependent hM hG,
    unitaryGroup_smul_def, ← frameSpan_glMap]
  congr 1; exact Subtype.ext hUG_col

/-- **Complex Gaussian column-span pushforward theorem**: for $M \le T$, the column span of a
standard $T \times M$ complex Gaussian matrix is uniformly distributed on
$\mathbb{G}r(M, \mathbb{C}^T)$ according to `grassmannianHaarProb hM`. -/
theorem map_colSpanOrBase_stdComplexGaussianMatrixMeasure_eq_grassmannianHaarProb (hM : M ≤ T) :
    (stdComplexGaussianMatrixMeasure T M).map (colSpanOrBase hM) = grassmannianHaarProb hM := by
  have hmeas := measurable_colSpanOrBase hM
  have : IsProbabilityMeasure ((stdComplexGaussianMatrixMeasure T M).map (colSpanOrBase hM)) :=
    (Measure.isProbabilityMeasure_map_iff hmeas.aemeasurable).2 inferInstance
  refine eq_grassmannianHaarProb_of_unitaryInvariant hM _ fun U ↦ ?_
  rw [Measure.map_map (measurable_unitary_smul_grassmannian_right U) hmeas]
  have hae : ((fun V ↦ U • V) ∘ colSpanOrBase hM) =ᵐ[stdComplexGaussianMatrixMeasure T M]
      (fun G : Matrix (Fin T) (Fin M) ℂ ↦
        colSpanOrBase hM ((U : Matrix (Fin T) (Fin T) ℂ) * G)) := by
    filter_upwards [ae_linearIndependent_col_stdComplexGaussianMatrixMeasure hM] with G hG
    exact (colSpanOrBase_unitary_mul_of_linearIndependent hM U hG).symm
  have hmul := measurePreserving_unitary_mul_stdComplexGaussianMatrixMeasure T M U
  rw [Measure.map_congr hae,
    show (fun G : Matrix (Fin T) (Fin M) ℂ ↦
        colSpanOrBase hM ((U : Matrix (Fin T) (Fin T) ℂ) * G)) =
      colSpanOrBase hM ∘ (fun G ↦ (U : Matrix (Fin T) (Fin T) ℂ) * G) from rfl,
    ← Measure.map_map hmeas hmul.measurable, hmul.map_eq]

/-! ### 3. Complex Gaussian Gram-Determinant Moments via Column-by-Column Projection -/

/-- Recursive Gram determinant formula when appending a vector $x$ to a tuple $u$:
$$\mathrm{Re}\det\mathrm{Gram}(u_0, \dots, u_{p-1}, x) =
\mathrm{Re}\det\mathrm{Gram}(u_0, \dots, u_{p-1}) \cdot \|P_{\mathrm{span}(u)^\perp} x\|^2.$$
-/
theorem det_gram_snoc_re {p : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (u : Fin p → E) (x : E) :
    (Matrix.gram ℂ (Fin.snoc u x)).det.re =
      (Matrix.gram ℂ u).det.re * ‖(Submodule.span ℂ (Set.range u))ᗮ.starProjection x‖ ^ 2 := by
  rw [← exteriorPower.norm_ιMulti_sq_complex, exteriorPower.norm_ιMulti_snoc_complex,
    mul_pow, exteriorPower.norm_ιMulti_sq_complex]

private lemma norm_sq_complexToRealEuclidean {d : ℕ} (w : Fin d → ℂ) :
    ‖complexToRealEuclidean (Fin d) w‖ ^ 2 =
      ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_complexToRealEuclidean,
    EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma map_norm_sq_properComplexGaussianMeasure_one {d : ℕ} (hd : 0 < d) :
    (properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ)).map
        (fun w : Fin d → ℂ ↦ ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ ^ 2) =
      ProbabilityTheory.gammaMeasure (d : ℝ) 1 := by
  have hcov : complexGaussianRealCovariance (1 : Matrix (Fin d) (Fin d) ℂ) =
      (Real.sqrt 2⁻¹) ^ 2 • (1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
    rw [complexGaussianRealCovariance_def, Matrix.realify_one,
      Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  have hmult : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (complexGaussianRealCovariance (1 : Matrix (Fin d) (Fin d) ℂ)) =
      (stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d))).map
        (fun z ↦ (Real.sqrt 2⁻¹) • z) := by
    have h := map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d))
      (Matrix.PosSemidef.one (n := Fin d ⊕ Fin d)) 0 (Real.sqrt 2⁻¹)
    have hstd : multivariateGaussian (0 : EuclideanSpace ℝ (Fin d ⊕ Fin d)) 1 =
        stdGaussian (EuclideanSpace ℝ (Fin d ⊕ Fin d)) := by
      rw [multivariateGaussian_zero_eq_map_stdGaussian_sqrt, CFC.sqrt_one, map_one]
      exact Measure.map_id
    simpa [hcov, hstd] using h.symm
  rw [properComplexGaussianMeasure_def, map_zero, hmult,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : (((fun w : Fin d → ℂ ↦ ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ ^ 2) ∘
      ⇑(complexToRealEuclidean (Fin d)).symm) ∘ fun z ↦ Real.sqrt 2⁻¹ • z) =
      (fun y : ℝ ↦ 2⁻¹ * y) ∘ fun z : EuclideanSpace ℝ (Fin d ⊕ Fin d) ↦ ‖z‖ ^ 2 := by
    funext z
    simp only [Function.comp_apply, ← norm_sq_complexToRealEuclidean,
      ContinuousLinearEquiv.apply_symm_apply, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 2⁻¹)]
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
    stdGaussian_map_norm_sq (EuclideanSpace ℝ (Fin d ⊕ Fin d)),
    finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin]
  have hd2 : (0 : ℝ) < ((d + d : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left hd d
  rw [chiSquaredMeasure_eq_gammaMeasure hd2,
    gammaMeasure_map_const_mul (by positivity : (0 : ℝ) < 2⁻¹)]
  congr 1
  · push_cast; ring
  · norm_num

/-- Under $z \sim \mathcal{CN}(0, I_N)$, the squared norm $\|P_{W^\perp} z\|^2$ of the orthogonal
projection onto a subspace $W^\perp \le \mathbb{C}^N$ of positive dimension $d = \dim_{\mathbb{C}}
W^\perp > 0$ follows the $\mathrm{Gamma}(d, 1)$ distribution. -/
theorem map_norm_sq_starProjection_properComplexGaussianMeasure
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : 0 < finrank ℂ Wᗮ) :
    (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).map
        (fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2) =
      ProbabilityTheory.gammaMeasure (finrank ℂ Wᗮ : ℝ) 1 := by
  set d := finrank ℂ Wᗮ
  let b : OrthonormalBasis (Fin d) ℂ Wᗮ := stdOrthonormalBasis ℂ Wᗮ
  let L : Matrix (Fin d) (Fin N) ℂ :=
    Matrix.of fun k i ↦ star ((b k : EuclideanSpace ℂ (Fin N)).ofLp i)
  have hLL : L * Lᴴ = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hinner : (∑ i : Fin N, L k i * Lᴴ i l) =
        ⟪(b k : EuclideanSpace ℂ (Fin N)), (b l : EuclideanSpace ℂ (Fin N))⟫_ℂ := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [L, mul_comm]
    rw [hinner, ← Submodule.coe_inner, orthonormal_iff_ite.mp b.orthonormal k l]
  have hLz : ∀ z : Fin N → ℂ,
      ‖(WithLp.toLp 2 (L *ᵥ z) : EuclideanSpace ℂ (Fin d))‖ ^ 2 =
        ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2 := fun z ↦ by
    let x : EuclideanSpace ℂ (Fin N) := WithLp.toLp 2 z
    let y : Wᗮ := ⟨Wᗮ.starProjection x, Wᗮ.starProjection_apply_mem x⟩
    have hrepr_eq : (WithLp.toLp 2 (L *ᵥ z) : EuclideanSpace ℂ (Fin d)) = b.repr y := by
      apply WithLp.ofLp_injective 2
      funext k
      rw [WithLp.ofLp_toLp, b.repr_apply_apply]
      have hcoord : (L *ᵥ z) k = ⟪(b k : EuclideanSpace ℂ (Fin N)), x⟫_ℂ := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        simp [L, x, Matrix.mulVec, dotProduct, mul_comm]
      have horth := Wᗮ.starProjection_inner_eq_zero x (b k).1 (b k).2
      have hsub : ⟪(b k : EuclideanSpace ℂ (Fin N)), x - Wᗮ.starProjection x⟫_ℂ = 0 := by
        rw [← inner_conj_symm, horth, map_zero]
      rw [inner_sub_right, sub_eq_zero] at hsub
      rw [hcoord, hsub]; rfl
    rw [hrepr_eq, b.repr.norm_map]; rfl
  have hmapL : (properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)).map
      (fun z ↦ L *ᵥ z) =
      properComplexGaussianMeasure (0 : Fin d → ℂ) (1 : Matrix (Fin d) (Fin d) ℂ) := by
    have h := map_affine_properComplexGaussianMeasure (0 : Fin N → ℂ) Matrix.PosSemidef.one L 0
    simpa [Matrix.mul_one, hLL] using h
  have hcomp : (fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2) =
      (fun w : Fin d → ℂ ↦ ‖(WithLp.toLp 2 w : EuclideanSpace ℂ (Fin d))‖ ^ 2) ∘
        (fun z ↦ L *ᵥ z) :=
    funext fun z ↦ (hLz z).symm
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hmapL,
    map_norm_sq_properComplexGaussianMeasure_one hW]

private lemma lintegral_norm_sq_starProjection_rpow_properComplexGaussianMeasure
    (W : Submodule ℂ (EuclideanSpace ℂ (Fin N))) (hW : 0 < finrank ℂ Wᗮ)
    {s : ℝ} (hs : -(finrank ℂ Wᗮ : ℝ) < s) :
    ∫⁻ z : Fin N → ℂ,
        ENNReal.ofReal ((‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2) ^ s)
        ∂(properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) =
      ENNReal.ofReal (Real.Gamma ((finrank ℂ Wᗮ : ℝ) + s) / Real.Gamma (finrank ℂ Wᗮ : ℝ)) := by
  have ha : (0 : ℝ) < (finrank ℂ Wᗮ : ℝ) := Nat.cast_pos.mpr hW
  have hmap := map_norm_sq_starProjection_properComplexGaussianMeasure W hW
  have hmeas_proj : Measurable fun z : Fin N → ℂ ↦ ‖Wᗮ.starProjection (WithLp.toLp 2 z)‖ ^ 2 := by
    have htoLp : Continuous (WithLp.toLp 2 : (Fin N → ℂ) → EuclideanSpace ℂ (Fin N)) :=
      (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous
    exact ((Wᗮ.starProjection.continuous.comp htoLp).norm.pow 2).measurable
  rw [← lintegral_map (f := fun x : ℝ ↦ ENNReal.ofReal (x ^ s)) (by fun_prop) hmeas_proj, hmap]
  have hint : Integrable (fun x : ℝ ↦ x ^ s) (gammaMeasure (finrank ℂ Wᗮ : ℝ) 1) :=
    (integrable_rpow_gammaMeasure_iff ha zero_lt_one s).mpr hs
  have hnonneg : 0 ≤ᵐ[gammaMeasure (finrank ℂ Wᗮ : ℝ) 1] fun x : ℝ ↦ x ^ s := by
    filter_upwards [ae_pos_gammaMeasure (finrank ℂ Wᗮ : ℝ) 1] with x hx
    exact Real.rpow_nonneg hx.le s
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnonneg,
    integral_rpow_gammaMeasure ha zero_lt_one hs, Real.one_rpow, one_mul]

private lemma lintegral_det_gram_rpow_pi_properComplexGaussianMeasure :
    ∀ {M : ℕ}, M ≤ N → ∀ {s : ℝ}, (∀ j < M, -((N - j : ℕ) : ℝ) < s) →
      ∫⁻ c : Fin M → Fin N → ℂ,
          ENNReal.ofReal (((Matrix.gram ℂ (fun j : Fin M ↦
            (WithLp.toLp 2 (c j) : EuclideanSpace ℂ (Fin N)))).det.re) ^ s)
          ∂(Measure.pi fun _ : Fin M ↦
            properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)) =
        ∏ j ∈ Finset.range M,
          ENNReal.ofReal (Real.Gamma ((N - j : ℕ) + s) / Real.Gamma (N - j : ℕ))
  | 0, _, _, _ => by
    simp [Matrix.det_isEmpty]
  | M + 1, hM, s, hs => by
    let μ₀ := properComplexGaussianMeasure (0 : Fin N → ℂ) (1 : Matrix (Fin N) (Fin N) ℂ)
    let u : ∀ {m : ℕ}, (Fin m → Fin N → ℂ) → (Fin m → EuclideanSpace ℂ (Fin N)) :=
      fun c j ↦ WithLp.toLp 2 (c j)
    have htoLp : Continuous (WithLp.toLp 2 : (Fin N → ℂ) → EuclideanSpace ℂ (Fin N)) :=
      (EuclideanSpace.equiv (Fin N) ℂ).symm.continuous
    have hmeas_gram : ∀ (m : ℕ), Measurable fun c : Fin m → Fin N → ℂ ↦
        ENNReal.ofReal (((Matrix.gram ℂ (u c)).det.re) ^ s) := fun m ↦ by
      have hG : Continuous fun c : Fin m → Fin N → ℂ ↦ Matrix.gram ℂ (u c) :=
        continuous_matrix fun i j ↦
          Continuous.inner (htoLp.comp (continuous_apply i)) (htoLp.comp (continuous_apply j))
      exact (((Complex.continuous_re.comp hG.matrix_det).measurable.pow_const s)).ennreal_ofReal
    have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ₀) (Fin.last M)).symm
    rw [← hmp.map_eq, lintegral_map (hmeas_gram (M + 1)) hmp.measurable]
    have hfub := lintegral_prod_symm (μ := μ₀) (ν := Measure.pi fun _ : Fin M ↦ μ₀)
      (fun p : (Fin N → ℂ) × (Fin M → Fin N → ℂ) ↦
        ENNReal.ofReal (((Matrix.gram ℂ (u ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (M + 1) ↦ Fin N → ℂ) (Fin.last M)).symm p))).det.re) ^ s))
      ((hmeas_gram (M + 1)).comp hmp.measurable).aemeasurable
    rw [hfub]
    have hsnoc : ∀ p : (Fin N → ℂ) × (Fin M → Fin N → ℂ),
        u ((MeasurableEquiv.piFinSuccAbove
          (fun _ : Fin (M + 1) ↦ Fin N → ℂ) (Fin.last M)).symm p) =
          Fin.snoc (u p.2) (WithLp.toLp 2 p.1) := fun p ↦ by
      funext j
      change WithLp.toLp 2
        (Fin.insertNth (α := fun _ : Fin (M + 1) ↦ Fin N → ℂ) (Fin.last M) p.1 p.2 j) = _
      rw [Fin.insertNth_last]
      cases j using Fin.lastCases <;> simp [u]
    have hae_li : ∀ᵐ f : Fin M → Fin N → ℂ ∂(Measure.pi fun _ : Fin M ↦ μ₀),
        LinearIndependent ℂ (u f) := by
      have h1 := ae_linearIndependent_col_stdComplexGaussianMatrixMeasure (Nat.le_of_succ_le hM)
      unfold stdComplexGaussianMatrixMeasure at h1
      have hmeas_set : MeasurableSet {G : Matrix (Fin N) (Fin M) ℂ |
          LinearIndependent ℂ G.col} := by
        have heq : {G : Matrix (Fin N) (Fin M) ℂ | LinearIndependent ℂ G.col} =
            {G | (Gᴴ * G).det ≠ 0} :=
          Set.ext fun G ↦ linearIndependent_col_iff_det_conjTranspose_mul_self_ne_zero G
        rw [heq]
        exact (isClosed_singleton.preimage
          (((continuous_id.matrix_conjTranspose).matrix_mul
            continuous_id).matrix_det)).measurableSet.compl
      rw [ae_map_iff (colToMatrixEquiv N M).measurable.aemeasurable hmeas_set] at h1
      filter_upwards [h1] with f hf
      have heq : u f = (EuclideanSpace.equiv (Fin N) ℂ).symm.toLinearMap ∘ f := rfl
      rw [heq]
      exact hf.map' _ (LinearEquiv.ker _)
    have hinner : ∀ᵐ f : Fin M → Fin N → ℂ ∂(Measure.pi fun _ : Fin M ↦ μ₀),
        (∫⁻ x : Fin N → ℂ,
          ENNReal.ofReal (((Matrix.gram ℂ (u ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (M + 1) ↦ Fin N → ℂ) (Fin.last M)).symm (x, f)))).det.re) ^ s) ∂μ₀) =
          ENNReal.ofReal (((Matrix.gram ℂ (u f)).det.re) ^ s) *
            ENNReal.ofReal (Real.Gamma ((N - M : ℕ) + s) / Real.Gamma (N - M : ℕ)) := by
      filter_upwards [hae_li] with f hf
      let W : Submodule ℂ (EuclideanSpace ℂ (Fin N)) := Submodule.span ℂ (Set.range (u f))
      have hfinW : finrank ℂ W = M := by
        rw [finrank_span_eq_card hf, Fintype.card_fin]
      have hfinO : finrank ℂ Wᗮ = N - M := by
        have hsum := Submodule.finrank_add_finrank_orthogonal W
        rw [finrank_euclideanSpace_fin, hfinW] at hsum; omega
      have hO_pos : 0 < finrank ℂ Wᗮ := by omega
      have hsM : -(finrank ℂ Wᗮ : ℝ) < s := by
        rw [hfinO]
        exact hs M (Nat.lt_succ_self M)
      have hgram_nonneg : 0 ≤ (Matrix.gram ℂ (u f)).det.re := by
        rw [← exteriorPower.norm_ιMulti_sq_complex]; positivity
      have hpt : ∀ x : Fin N → ℂ,
          ENNReal.ofReal (((Matrix.gram ℂ (u ((MeasurableEquiv.piFinSuccAbove
            (fun _ : Fin (M + 1) ↦ Fin N → ℂ) (Fin.last M)).symm (x, f)))).det.re) ^ s) =
          ENNReal.ofReal (((Matrix.gram ℂ (u f)).det.re) ^ s) *
            ENNReal.ofReal ((‖Wᗮ.starProjection (WithLp.toLp 2 x)‖ ^ 2) ^ s) := fun x ↦ by
        rw [hsnoc (x, f), det_gram_snoc_re,
          Real.mul_rpow hgram_nonneg (sq_nonneg _),
          ENNReal.ofReal_mul (Real.rpow_nonneg hgram_nonneg s)]
      simp_rw [hpt]
      have hmeas_x : Measurable fun x : Fin N → ℂ ↦
          ENNReal.ofReal ((‖Wᗮ.starProjection (WithLp.toLp 2 x)‖ ^ 2) ^ s) :=
        (((Wᗮ.starProjection.continuous.comp htoLp).norm.pow 2).measurable.pow_const
          s).ennreal_ofReal
      rw [lintegral_const_mul _ hmeas_x,
        lintegral_norm_sq_starProjection_rpow_properComplexGaussianMeasure W hO_pos hsM, hfinO]
    rw [lintegral_congr_ae hinner, lintegral_mul_const _ (hmeas_gram M),
      Finset.prod_range_succ,
      lintegral_det_gram_rpow_pi_properComplexGaussianMeasure (Nat.le_of_succ_le hM)
        (fun j hj ↦ hs j (Nat.lt_succ_of_lt hj))]

/-- **Complex Gaussian Gram-determinant moment theorem**: for $M \le N$ and real
$s > -(N - M + 1)$, if $G \in \mathbb{C}^{N \times M}$ has i.i.d. $\mathcal{CN}(0, 1)$ entries
(`stdComplexGaussianMatrixMeasure N M`), then
$$\mathbb{E}\left[(\det(G^H G))^s\right] =
\prod_{j=0}^{M-1} \frac{\Gamma(N - j + s)}{\Gamma(N - j)}.$$ -/
theorem lintegral_det_gram_rpow_stdComplexGaussianMatrixMeasure {M N : ℕ} (hM : M ≤ N)
    {s : ℝ} (hs : -((N - M + 1 : ℕ) : ℝ) < s) :
    ∫⁻ G : Matrix (Fin N) (Fin M) ℂ,
        ENNReal.ofReal (((Gᴴ * G).det.re) ^ s) ∂(stdComplexGaussianMatrixMeasure N M) =
      ∏ j ∈ Finset.range M,
        ENNReal.ofReal (Real.Gamma ((N - j : ℕ) + s) / Real.Gamma (N - j : ℕ)) := by
  have hmeas : Measurable fun G : Matrix (Fin N) (Fin M) ℂ ↦
      ENNReal.ofReal (((Gᴴ * G).det.re) ^ s) :=
    (((Complex.continuous_re.comp
      (((continuous_id.matrix_conjTranspose).matrix_mul
        continuous_id).matrix_det)).measurable.pow_const s)).ennreal_ofReal
  unfold stdComplexGaussianMatrixMeasure
  rw [lintegral_map hmeas (colToMatrixEquiv N M).measurable]
  have hgram : ∀ c : Fin M → Fin N → ℂ,
      ((colToMatrixEquiv N M c)ᴴ * colToMatrixEquiv N M c) =
        Matrix.gram ℂ (fun j : Fin M ↦ (WithLp.toLp 2 (c j) : EuclideanSpace ℂ (Fin N))) :=
    fun c ↦ (gram_col_eq_conjTranspose_mul_self (colToMatrixEquiv N M c)).symm
  simp_rw [hgram]
  refine lintegral_det_gram_rpow_pi_properComplexGaussianMeasure hM fun j hj ↦ ?_
  have hjle : ((N - M + 1 : ℕ) : ℝ) ≤ (N - j : ℕ) :=
    Nat.cast_le.mpr (by omega)
  linarith

end

end Papers.arxiv_2210_02125

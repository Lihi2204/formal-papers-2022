module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chongjun Ouyang, Yuanwei Liu, Hongwen Yang,
   "Performance of Downlink and Uplink Integrated Sensing and Communications (ISAC) Systems",
   arXiv:2202.06207 (v2), https://arxiv.org/abs/2202.06207. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2202_06207.ComplexWishart

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Analysis.Complex.Euclidean.Matrix
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.Analysis.Matrix.Realify
import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.LinearAlgebra.Matrix.Realify
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Proper Complex Gaussian Vector and Matrix Sensing Mutual Information

This module establishes product tensorization of Kullback--Leibler divergence and random-variable
mutual information across independent coordinates, and evaluates the exact closed-form mutual
information of proper complex Gaussian linear vector and multi-antenna radar sensing channels,
proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2202_06207.klDiv_pi_eq_sum` — tensorization of relative entropy across finite
  product probability measures.
* `Papers.arxiv_2202_06207.mutualInfoRV_pi` — tensorization of `InformationTheory.mutualInfoRV`
  across finite families of mutually independent random-variable pairs.
* `Papers.arxiv_2202_06207.mutualInfoRV_linear_properComplexGaussian_ne_top` and
  `Papers.arxiv_2202_06207.toReal_mutualInfoRV_linear_properComplexGaussian` — finiteness and
  exact bit-rate formula
  $I(\mathbf{S}^{\mathsf{H}}\mathbf{g} + \mathbf{z}; \mathbf{g}) / \ln 2 =
  \log_2 \det(\mathbf{I}_L + \sigma^{-2}\mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$
  for a single proper complex Gaussian channel vector
  $\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{T}})$ and independent isotropic
  noise $\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_L)$.
* `Papers.arxiv_2202_06207.mutualInfoRV_sensingCols_ne_top`,
  `Papers.arxiv_2202_06207.toReal_mutualInfoRV_sensingCols`,
  `Papers.arxiv_2202_06207.mutualInfoRV_sensingEchoMatrix_ne_top`, and
  `Papers.arxiv_2202_06207.toReal_mutualInfoRV_sensingEchoMatrix` — finiteness and exact
  $N$-antenna radar sensing mutual information
  $I(\mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{Z}; \mathbf{G}) / \ln 2 =
  N \log_2 \det(\mathbf{I}_L + \sigma^{-2}\mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$
  in both column-tuple and echo-matrix forms.

## Source correspondence

* Section III-B and Appendix C of arXiv:2202.06207v2 (downlink radar sensing mutual information
  $\mathcal{I}_{\mathrm{d},L} = I(\mathbf{Y}_{\mathrm{d}}; \mathbf{G} \mid \mathbf{S}) =
  N \log_2 \det(\mathbf{I}_L + \sigma^{-2}
  \mathbf{S}^{\mathsf{H}}\mathbf{R}_{\mathrm{T}}\mathbf{S})$):
  `toReal_mutualInfoRV_sensingEchoMatrix` and `toReal_mutualInfoRV_sensingCols`.
* Section IV-B of arXiv:2202.06207v2 (uplink radar sensing mutual information after SIC):
  specialized from `toReal_mutualInfoRV_sensingEchoMatrix` at unit noise variance $\sigma^2 = 1$.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2202_06207

/-! ### 1. Product tensorization of relative entropy and mutual information -/

private lemma klDiv_map_measurableEquiv {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (e : X ≃ᵐ Y) :
    klDiv (μ.map e) (ν.map e) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rwa [MeasurableEquiv.map_symm_map, MeasurableEquiv.map_symm_map] at h

/-- Relative entropy tensorizes across finite products of probability measures. -/
theorem klDiv_pi_eq_sum {N : ℕ} {α : Type*} [MeasurableSpace α]
    (μ ν : Fin N → MeasureTheory.Measure α)
    [∀ n, MeasureTheory.IsProbabilityMeasure (μ n)]
    [∀ n, MeasureTheory.IsProbabilityMeasure (ν n)] :
    InformationTheory.klDiv (MeasureTheory.Measure.pi μ) (MeasureTheory.Measure.pi ν) =
      ∑ n : Fin N, InformationTheory.klDiv (μ n) (ν n) := by
  induction N with
  | zero =>
      have hpi : (Measure.pi μ : Measure (Fin 0 → α)) = Measure.pi ν := by
        ext s _
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        · rw [Subsingleton.eq_univ_of_nonempty hne, measure_univ, measure_univ]
      rw [hpi, klDiv_self, Finset.univ_eq_empty, Finset.sum_empty]
  | succ N ih =>
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) ↦ α) 0
      have hμ : (Measure.pi μ).map e =
          (μ 0).prod (Measure.pi fun j : Fin N ↦ μ (Fin.succAbove 0 j)) :=
        (measurePreserving_piFinSuccAbove μ 0).map_eq
      have hν : (Measure.pi ν).map e =
          (ν 0).prod (Measure.pi fun j : Fin N ↦ ν (Fin.succAbove 0 j)) :=
        (measurePreserving_piFinSuccAbove ν 0).map_eq
      rw [← klDiv_map_measurableEquiv (Measure.pi μ) (Measure.pi ν) e, hμ, hν,
        TauCeti.klDiv_prod_prod, ih, Fin.sum_univ_succ]
      simp only [Fin.succAbove_zero]

private lemma mutualInfoRV_pi_ae {N : ℕ} {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : Measure Ω} [IsProbabilityMeasure P]
    (X : Fin N → Ω → α) (Y : Fin N → Ω → β) (hX : ∀ n, AEMeasurable (X n) P)
    (hY : ∀ n, AEMeasurable (Y n) P) (hind : iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P) :
    mutualInfoRV (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P =
      ∑ n : Fin N, mutualInfoRV (X n) (Y n) P := by
  let Z : Fin N → Ω → α × β := fun n ω ↦ (X n ω, Y n ω)
  have hZ : ∀ n, AEMeasurable (Z n) P := fun n ↦ (hX n).prodMk (hY n)
  let ρ_n : Fin N → Measure (α × β) := fun n ↦ P.map (Z n)
  have hprob_n : ∀ n, IsProbabilityMeasure (ρ_n n) :=
    fun n ↦ (Measure.isProbabilityMeasure_map_iff (hZ n)).mpr inferInstance
  let e : (Fin N → α × β) ≃ᵐ (Fin N → α) × (Fin N → β) :=
    MeasurableEquiv.arrowProdEquivProdArrow α β (Fin N)
  let ρ : Measure ((Fin N → α) × (Fin N → β)) :=
    P.map (fun ω ↦ (fun n ↦ X n ω, fun n ↦ Y n ω))
  have hρ : ρ = (Measure.pi ρ_n).map e := by
    have hcomp : (fun ω ↦ (fun n ↦ X n ω, fun n ↦ Y n ω)) = e ∘ (fun ω n ↦ Z n ω) := rfl
    dsimp only [ρ]
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (aemeasurable_pi_iff.mpr hZ), hind.map_fun_eq_pi_map hZ]
  have hρ_fst : ρ.fst = Measure.pi fun n ↦ (ρ_n n).fst := by
    have hproj : Prod.fst ∘ e = fun f : Fin N → α × β ↦ fun n ↦ Prod.fst (f n) := rfl
    rw [Measure.fst, hρ, Measure.map_map measurable_fst e.measurable, hproj,
      Measure.pi_map_pi (fun _ ↦ measurable_fst.aemeasurable)]
    rfl
  have hρ_snd : ρ.snd = Measure.pi fun n ↦ (ρ_n n).snd := by
    have hproj : Prod.snd ∘ e = fun f : Fin N → α × β ↦ fun n ↦ Prod.snd (f n) := rfl
    rw [Measure.snd, hρ, Measure.map_map measurable_snd e.measurable, hproj,
      Measure.pi_map_pi (fun _ ↦ measurable_snd.aemeasurable)]
    rfl
  have hprod_marg : ρ.fst.prod ρ.snd = (Measure.pi fun n ↦ (ρ_n n).fst.prod (ρ_n n).snd).map e := by
    rw [hρ_fst, hρ_snd,
      (measurePreserving_arrowProdEquivProdArrow α β (Fin N)
        (fun n ↦ (ρ_n n).fst) (fun n ↦ (ρ_n n).snd)).map_eq]
  rw [mutualInfoRV_def, mutualInfo_def]
  change klDiv ρ (ρ.fst.prod ρ.snd) = _
  rw [hprod_marg, hρ, klDiv_map_measurableEquiv _ _ e, klDiv_pi_eq_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [mutualInfoRV_def, mutualInfo_def]

/-- Mutual information tensorizes across finite families of mutually independent random-variable
pairs. -/
theorem mutualInfoRV_pi {N : ℕ} {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P]
    (X : Fin N → Ω → α) (Y : Fin N → Ω → β) (hX : ∀ n, Measurable (X n))
    (hY : ∀ n, Measurable (Y n)) (hind : ProbabilityTheory.iIndepFun (fun n ω ↦ (X n ω, Y n ω)) P) :
    InformationTheory.mutualInfoRV (fun ω n ↦ X n ω) (fun ω n ↦ Y n ω) P =
      ∑ n : Fin N, InformationTheory.mutualInfoRV (X n) (Y n) P :=
  mutualInfoRV_pi_ae X Y (fun n ↦ (hX n).aemeasurable) (fun n ↦ (hY n).aemeasurable) hind

/-! ### 2. Single-vector proper complex Gaussian linear channel mutual information -/

private def pairToRealEuclidean (M L : ℕ) :
    (Fin M → ℂ) × (Fin L → ℂ) ≃ᵐ EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) :=
  (((TauCeti.complexToRealEuclidean (Fin M)).prodCongr
      (TauCeti.complexToRealEuclidean (Fin L))).trans
    EuclideanSpace.sumEquivProd.symm).toHomeomorph.toMeasurableEquiv

private lemma pairToRealEuclidean_apply {M L : ℕ} (u : Fin M → ℂ) (v : Fin L → ℂ) :
    pairToRealEuclidean M L (u, v) =
      EuclideanSpace.sumEquivProd.symm
        (TauCeti.complexToRealEuclidean (Fin M) u, TauCeti.complexToRealEuclidean (Fin L) v) :=
  rfl

private lemma posSemidef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosSemidef) (hD : D.PosSemidef) :
    (Matrix.fromBlocks A 0 0 D).PosSemidef := by
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_fromBlocks_iff.mpr ⟨hA.1, by simp, by simp, hD.1⟩) fun x ↦ ?_
  have hquad : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 D) *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Finset.mul_sum, mul_add]
  rw [hquad]
  exact add_nonneg (hA.dotProduct_mulVec_nonneg _) (hD.dotProduct_mulVec_nonneg _)

private lemma posDef_fromBlocks_zero {m n : Type*} [Finite m] [Finite n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D).PosDef := by
  classical
  let _ := Fintype.ofFinite m
  let _ := Fintype.ofFinite n
  rw [(posSemidef_fromBlocks_zero hA.posSemidef hD.posSemidef).posDef_iff_det_ne_zero,
    Matrix.det_fromBlocks_zero₁₂]
  exact mul_ne_zero hA.det_pos.ne' hD.det_pos.ne'

private lemma map_prod_properComplexGaussianMeasure {M L : ℕ}
    {C₁ : Matrix (Fin M) (Fin M) ℂ} (hC₁ : C₁.PosSemidef)
    {C₂ : Matrix (Fin L) (Fin L) ℂ} (hC₂ : C₂.PosSemidef) :
    ((TauCeti.Probability.properComplexGaussianMeasure 0 C₁).prod
      (TauCeti.Probability.properComplexGaussianMeasure 0 C₂)).map (pairToRealEuclidean M L) =
      multivariateGaussian 0 (Matrix.fromBlocks
        (TauCeti.Probability.complexGaussianRealCovariance C₁) 0 0
        (TauCeti.Probability.complexGaussianRealCovariance C₂)) := by
  let B₁ := TauCeti.Probability.complexGaussianRealCovariance C₁
  let B₂ := TauCeti.Probability.complexGaussianRealCovariance C₂
  let B := Matrix.fromBlocks B₁ 0 0 B₂
  have hB₁ : B₁.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₁).mpr hC₁
  have hB₂ : B₂.PosSemidef :=
    (TauCeti.Probability.posSemidef_complexGaussianRealCovariance_iff C₂).mpr hC₂
  have hB : B.PosSemidef := posSemidef_fromBlocks_zero hB₁ hB₂
  have hind_blocks : IndepFun (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
      (EuclideanSpace.sumEquivProd x).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd x).2) (multivariateGaussian 0 B) :=
    (TauCeti.Probability.indepFun_sumEquivProd_multivariateGaussian_iff 0 hB).mpr
      (by ext i j; rfl)
  have hfst : (multivariateGaussian 0 B).map
      (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).1) = multivariateGaussian 0 B₁ := by
    have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) hB Sum.inl
    have h0 : (WithLp.toLp 2 fun k : Fin M ⊕ Fin M ↦
        (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) (Sum.inl k)) = 0 := by
      ext k; rfl
    have hsub : B.submatrix Sum.inl Sum.inl = B₁ := by ext i j; rfl
    rw [h0, hsub] at hcomp
    have hfun_fst : (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).1) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inl k) := by
      ext x k; rfl
    rw [hfun_fst]
    exact hcomp
  have hsnd : (multivariateGaussian 0 B).map
      (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).2) = multivariateGaussian 0 B₂ := by
    have hcomp := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) hB Sum.inr
    have h0 : (WithLp.toLp 2 fun k : Fin L ⊕ Fin L ↦
        (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) (Sum.inr k)) = 0 := by
      ext k; rfl
    have hsub : B.submatrix Sum.inr Sum.inr = B₂ := by ext i j; rfl
    rw [h0, hsub] at hcomp
    have hfun_snd : (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).2) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k) := by
      ext x k; rfl
    rw [hfun_snd]
    exact hcomp
  have hprod_real : (multivariateGaussian 0 B).map EuclideanSpace.sumEquivProd =
      (multivariateGaussian 0 B₁).prod (multivariateGaussian 0 B₂) := by
    have h := hind_blocks.map_prod_eq_prod_map_map
      (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).1)).aemeasurable
      (by fun_prop : Measurable (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).2)).aemeasurable
    rwa [hfst, hsnd] at h
  have hsymm_real : ((multivariateGaussian 0 B₁).prod (multivariateGaussian 0 B₂)).map
      EuclideanSpace.sumEquivProd.symm = multivariateGaussian 0 B := by
    have hid : (EuclideanSpace.sumEquivProd.symm ∘ EuclideanSpace.sumEquivProd :
        EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) → _) = id := by
      funext x
      exact ContinuousLinearEquiv.symm_apply_apply _ x
    rw [← hprod_real, Measure.map_map (by fun_prop) (by fun_prop), hid, Measure.map_id]
  rw [TauCeti.Probability.properComplexGaussianMeasure_def,
    TauCeti.Probability.properComplexGaussianMeasure_def,
    Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
    Measure.map_map (pairToRealEuclidean M L).measurable (by fun_prop), ← hsymm_real]
  simp only [map_zero]
  congr 1
  ext ⟨u, v⟩ k
  cases k <;> simp [pairToRealEuclidean_apply]

private lemma shear_toEuclideanLin_pairToRealEuclidean {M L : ℕ}
    (S : Matrix (Fin M) (Fin L) ℂ) (u : Fin M → ℂ) (v : Fin L → ℂ) :
    (Matrix.fromBlocks (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) 0
      (Sᴴ).realify (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ)).toEuclideanLin
        (pairToRealEuclidean M L (u, v)) =
      pairToRealEuclidean M L (u, Sᴴ *ᵥ u + v) := by
  ext k
  have h1 : (pairToRealEuclidean M L (u, v)).ofLp ∘ Sum.inl =
      (TauCeti.complexToRealEuclidean (Fin M) u).ofLp := rfl
  have h2 : (pairToRealEuclidean M L (u, v)).ofLp ∘ Sum.inr =
      (TauCeti.complexToRealEuclidean (Fin L) v).ofLp := rfl
  simp only [Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec, h1, h2,
    Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]
  rcases k with p | q
  · rfl
  · have hmul := congrFun (congrArg WithLp.ofLp (TauCeti.complexToRealEuclidean_mulVec Sᴴ u)) q
    simp only [Matrix.toLpLin_apply] at hmul
    change ((Sᴴ).realify *ᵥ (TauCeti.complexToRealEuclidean (Fin M) u).ofLp) q +
      (TauCeti.complexToRealEuclidean (Fin L) v).ofLp q =
      (TauCeti.complexToRealEuclidean (Fin L) (Sᴴ *ᵥ u + v)).ofLp q
    rw [← hmul, map_add]
    rfl

private lemma trace_fromBlocks {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m m ℝ) (B : Matrix m n ℝ) (C : Matrix n m ℝ) (D : Matrix n n ℝ) :
    (Matrix.fromBlocks A B C D).trace = A.trace + D.trace := by
  simp [Matrix.trace, Fintype.sum_sum_type]

private lemma inv_fromBlocks_diag {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix m m ℝ} {D : Matrix n n ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (Matrix.fromBlocks A 0 0 D)⁻¹ = Matrix.fromBlocks A⁻¹ 0 0 D⁻¹ := by
  let _ := hA.isUnit.invertible
  let _ := hD.isUnit.invertible
  apply Matrix.inv_eq_right_inv
  rw [Matrix.fromBlocks_multiply]
  simp [← Matrix.fromBlocks_one]

private abbrev noiseCov (L : ℕ) (σ_sq : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  (σ_sq : ℂ) • 1

private abbrev outputCov {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (σ_sq : ℝ) : Matrix (Fin L) (Fin L) ℂ :=
  Sᴴ * R_T * S + noiseCov L σ_sq

private abbrev shearMatrix {M L : ℕ} (S : Matrix (Fin M) (Fin L) ℂ) :
    Matrix ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))
      ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ℝ :=
  Matrix.fromBlocks 1 0 (Sᴴ).realify 1

private abbrev jointLinearCov {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (σ_sq : ℝ) :
    Matrix ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))
      ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ℝ :=
  shearMatrix S * Matrix.fromBlocks
    (TauCeti.Probability.complexGaussianRealCovariance R_T) 0 0
    (TauCeti.Probability.complexGaussianRealCovariance (noiseCov L σ_sq)) * (shearMatrix S)ᵀ

private abbrev prodMargLinearCov {M L : ℕ} (R_T : Matrix (Fin M) (Fin M) ℂ)
    (S : Matrix (Fin M) (Fin L) ℂ) (σ_sq : ℝ) :
    Matrix ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))
      ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ℝ :=
  Matrix.fromBlocks
    (TauCeti.Probability.complexGaussianRealCovariance R_T) 0 0
    (TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq))

private lemma posDef_linear_covariances {M L : ℕ}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ) :
    (noiseCov L σ_sq).PosDef ∧ (outputCov R_T S σ_sq).PosDef ∧
      (jointLinearCov R_T S σ_sq).PosDef ∧ (prodMargLinearCov R_T S σ_sq).PosDef := by
  have hRz : (noiseCov L σ_sq).PosDef := Matrix.PosDef.one.smul (Complex.pos_iff.mpr ⟨hσ, rfl⟩)
  have hRy : (outputCov R_T S σ_sq).PosDef :=
    hRz.posSemidef_add (hRT.posSemidef.conjTranspose_mul_mul_same S)
  have hSg : (TauCeti.Probability.complexGaussianRealCovariance R_T).PosDef :=
    (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff R_T).mpr hRT
  have hSz : (TauCeti.Probability.complexGaussianRealCovariance (noiseCov L σ_sq)).PosDef :=
    (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff _).mpr hRz
  have hSy : (TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq)).PosDef :=
    (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff _).mpr hRy
  have hS₀ := posDef_fromBlocks_zero hSg hSz
  let _ : Invertible (1 : Matrix (Fin M ⊕ Fin M) (Fin M ⊕ Fin M) ℝ) := invertibleOne
  let _ : Invertible (1 : Matrix (Fin L ⊕ Fin L) (Fin L ⊕ Fin L) ℝ) := invertibleOne
  let _ : Invertible (shearMatrix S) := Matrix.fromBlocksZero₁₂Invertible 1 (Sᴴ).realify 1
  have hA_unit : IsUnit (shearMatrix S) := isUnit_of_invertible (shearMatrix S)
  have hS₁ : (jointLinearCov R_T S σ_sq).PosDef := by
    have hstar : star (shearMatrix S) = (shearMatrix S)ᵀ := by
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
    dsimp only [jointLinearCov]
    rw [← hstar]
    exact (Matrix.IsUnit.posDef_star_right_conjugate_iff hA_unit).mpr hS₀
  exact ⟨hRz, hRy, hS₁, posDef_fromBlocks_zero hSg hSy⟩

private lemma jointLinearCov_eq_fromBlocks {M L : ℕ}
    (R_T : Matrix (Fin M) (Fin M) ℂ) (S : Matrix (Fin M) (Fin L) ℂ) (σ_sq : ℝ) :
    jointLinearCov R_T S σ_sq = Matrix.fromBlocks
      (TauCeti.Probability.complexGaussianRealCovariance R_T)
      (TauCeti.Probability.complexGaussianRealCovariance R_T * S.realify)
      ((Sᴴ).realify * TauCeti.Probability.complexGaussianRealCovariance R_T)
      (TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq)) := by
  have hAT : (shearMatrix S)ᵀ = Matrix.fromBlocks 1 S.realify 0 1 := by
    dsimp only [shearMatrix]
    simp only [Matrix.fromBlocks_transpose, Matrix.transpose_one, Matrix.transpose_zero,
      ← Matrix.realify_conjTranspose, Matrix.conjTranspose_conjTranspose]
  have hSy_eq : (Sᴴ).realify * TauCeti.Probability.complexGaussianRealCovariance R_T * S.realify +
      TauCeti.Probability.complexGaussianRealCovariance (noiseCov L σ_sq) =
      TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq) := by
    simp only [outputCov, TauCeti.Probability.complexGaussianRealCovariance_def,
      Matrix.mul_smul, Matrix.smul_mul, ← Matrix.realify_mul, ← smul_add, Matrix.realify_add]
  dsimp only [jointLinearCov]
  rw [hAT]
  simp only [shearMatrix, Matrix.fromBlocks_multiply, Matrix.mul_zero, Matrix.zero_mul,
    Matrix.one_mul, Matrix.mul_one, add_zero, zero_add, hSy_eq]

private lemma linear_channel_law_eq {M L : ℕ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {g : Ω → Fin M → ℂ}
    (hg : HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P)
    {z : Ω → Fin L → ℂ}
    (hz : HasLaw z (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)) P)
    (hind : IndepFun g z P) :
    mutualInfoRV (fun ω ↦ Sᴴ *ᵥ g ω + z ω) g P =
      klDiv (multivariateGaussian 0 (jointLinearCov R_T S σ_sq))
        (multivariateGaussian 0 (prodMargLinearCov R_T S σ_sq)) := by
  have : IsProbabilityMeasure P := hg.isProbabilityMeasure
  obtain ⟨hRz, hRy, hS₁, _⟩ := posDef_linear_covariances hRT hσ S
  have hS₀ : (Matrix.fromBlocks
      (TauCeti.Probability.complexGaussianRealCovariance R_T) 0 0
      (TauCeti.Probability.complexGaussianRealCovariance (noiseCov L σ_sq))).PosDef :=
    posDef_fromBlocks_zero
      ((TauCeti.Probability.posDef_complexGaussianRealCovariance_iff R_T).mpr hRT)
      ((TauCeti.Probability.posDef_complexGaussianRealCovariance_iff _).mpr hRz)
  have hgz_prod : P.map (fun ω ↦ (g ω, z ω)) =
      (TauCeti.Probability.properComplexGaussianMeasure 0 R_T).prod
        (TauCeti.Probability.properComplexGaussianMeasure 0 (noiseCov L σ_sq)) := by
    rw [hind.map_prod_eq_prod_map_map hg.aemeasurable hz.aemeasurable, hg.map_eq, hz.map_eq]
  let e := pairToRealEuclidean M L
  have hgz_real : P.map (fun ω ↦ e (g ω, z ω)) =
      multivariateGaussian 0 (Matrix.fromBlocks
        (TauCeti.Probability.complexGaussianRealCovariance R_T) 0 0
        (TauCeti.Probability.complexGaussianRealCovariance (noiseCov L σ_sq))) := by
    have hcomp : (fun ω ↦ e (g ω, z ω)) = e ∘ (fun ω ↦ (g ω, z ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hg.aemeasurable.prodMk hz.aemeasurable), hgz_prod,
      map_prod_properComplexGaussianMeasure hRT.posSemidef hRz.posSemidef]
  let Y : Ω → Fin L → ℂ := fun ω ↦ Sᴴ *ᵥ g ω + z ω
  have hY_ae : AEMeasurable Y P := by
    have hlin : Measurable (fun u : Fin M → ℂ ↦ Sᴴ *ᵥ u) :=
      (Matrix.mulVecLin Sᴴ).continuous_of_finiteDimensional.measurable
    exact (hlin.comp_aemeasurable hg.aemeasurable).add hz.aemeasurable
  let ρ : Measure ((Fin M → ℂ) × (Fin L → ℂ)) := P.map (fun ω ↦ (g ω, Y ω))
  have hρ_map : ρ.map e = multivariateGaussian 0 (jointLinearCov R_T S σ_sq) := by
    have hcomp1 : (fun ω ↦ e (g ω, Y ω)) = e ∘ (fun ω ↦ (g ω, Y ω)) := rfl
    have hcomp2 : (fun ω ↦ e (g ω, Y ω)) =
        (shearMatrix S).toEuclideanLin ∘ (fun ω ↦ e (g ω, z ω)) := by
      ext ω k
      exact congrFun (congrArg WithLp.ofLp
        (shear_toEuclideanLin_pairToRealEuclidean S (g ω) (z ω)).symm) k
    dsimp only [ρ]
    have hA_meas : Measurable (shearMatrix S).toEuclideanLin :=
      (shearMatrix S).toEuclideanLin.continuous_of_finiteDimensional.measurable
    have he_gz : AEMeasurable (fun ω ↦ e (g ω, z ω)) P :=
      e.measurable.comp_aemeasurable (hg.aemeasurable.prodMk hz.aemeasurable)
    rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
      (hg.aemeasurable.prodMk hY_ae), ← hcomp1, hcomp2,
      ← AEMeasurable.map_map_of_aemeasurable hA_meas.aemeasurable he_gz, hgz_real]
    simpa [jointLinearCov] using
      TauCeti.Probability.map_affine_multivariateGaussian 0 hS₀.posSemidef (shearMatrix S) 0
  have hY_law : P.map Y =
      TauCeti.Probability.properComplexGaussianMeasure 0 (outputCov R_T S σ_sq) := by
    have hY_eq : Y = ((TauCeti.complexToRealEuclidean (Fin L)).symm ∘
        fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
          (EuclideanSpace.sumEquivProd x).2) ∘ (fun ω ↦ e (g ω, Y ω)) := by
      ext ω l
      change Y ω l = (TauCeti.complexToRealEuclidean (Fin L)).symm
        (EuclideanSpace.sumEquivProd (EuclideanSpace.sumEquivProd.symm
          (TauCeti.complexToRealEuclidean (Fin M) (g ω),
           TauCeti.complexToRealEuclidean (Fin L) (Y ω)))).2 l
      rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.symm_apply_apply]
    have hcomp_ρ : P.map (fun ω ↦ e (g ω, Y ω)) = ρ.map e := by
      dsimp only [ρ]
      rw [AEMeasurable.map_map_of_aemeasurable e.measurable.aemeasurable
        (hg.aemeasurable.prodMk hY_ae)]
      rfl
    have hsub : (jointLinearCov R_T S σ_sq).submatrix Sum.inr Sum.inr =
        TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq) := by
      rw [jointLinearCov_eq_fromBlocks]
      ext i j; rfl
    have hcomp_snd := TauCeti.Probability.map_comp_multivariateGaussian
      (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) hS₁.posSemidef Sum.inr
    have h0 : (WithLp.toLp 2 fun k : Fin L ⊕ Fin L ↦
        (0 : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L))) (Sum.inr k)) = 0 := by
      ext k; rfl
    rw [h0, hsub] at hcomp_snd
    have hfun_snd : (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
        (EuclideanSpace.sumEquivProd x).2) =
        fun x ↦ WithLp.toLp 2 fun k ↦ x.ofLp (Sum.inr k) := by
      ext x k; rfl
    have hsnd_eq : (multivariateGaussian 0 (jointLinearCov R_T S σ_sq)).map
        (fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
          (EuclideanSpace.sumEquivProd x).2) =
        multivariateGaussian 0
          (TauCeti.Probability.complexGaussianRealCovariance (outputCov R_T S σ_sq)) := by
      rw [hfun_snd]
      exact hcomp_snd
    have hmeas_proj : Measurable ((TauCeti.complexToRealEuclidean (Fin L)).symm ∘
        fun x : EuclideanSpace ℝ ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) ↦
          (EuclideanSpace.sumEquivProd x).2) := by fun_prop
    have hae_e : AEMeasurable (fun ω ↦ e (g ω, Y ω)) P :=
      e.measurable.comp_aemeasurable (hg.aemeasurable.prodMk hY_ae)
    rw [hY_eq, ← AEMeasurable.map_map_of_aemeasurable hmeas_proj.aemeasurable hae_e,
      hcomp_ρ, hρ_map,
      ← Measure.map_map (TauCeti.complexToRealEuclidean (Fin L)).symm.continuous.measurable
        (by fun_prop),
      hsnd_eq, TauCeti.Probability.properComplexGaussianMeasure_def]
    simp only [map_zero]
  have hρ_fst : ρ.fst = TauCeti.Probability.properComplexGaussianMeasure 0 R_T := by
    rw [Measure.fst_map_prodMk₀ hg.aemeasurable hY_ae, hg.map_eq]
  have hρ_snd : ρ.snd =
      TauCeti.Probability.properComplexGaussianMeasure 0 (outputCov R_T S σ_sq) := by
    rw [Measure.snd_map_prodMk₀ hg.aemeasurable hY_ae, hY_law]
  have hmarg_map : (ρ.fst.prod ρ.snd).map e =
      multivariateGaussian 0 (prodMargLinearCov R_T S σ_sq) := by
    rw [hρ_fst, hρ_snd]
    exact map_prod_properComplexGaussianMeasure hRT.posSemidef hRy.posSemidef
  rw [mutualInfoRV_comm hY_ae hg.aemeasurable, mutualInfoRV_def, mutualInfo_def]
  change klDiv ρ (ρ.fst.prod ρ.snd) = _
  rw [← klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) e, hρ_map, hmarg_map]

/-- The mutual information between a single proper complex Gaussian channel output
$\mathbf{y} = \mathbf{S}^{\mathsf{H}}\mathbf{g} + \mathbf{z}$ and the channel vector
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{T}})$ under independent noise
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_L)$ is finite whenever
$\mathbf{R}_{\mathrm{T}} \succ \mathbf{0}$ and $\sigma^2 > 0$. -/
theorem mutualInfoRV_linear_properComplexGaussian_ne_top {M L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {g : Ω → Fin M → ℂ}
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P)
    {z : Ω → Fin L → ℂ}
    (hz : ProbabilityTheory.HasLaw z
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun g z P) :
    InformationTheory.mutualInfoRV (fun ω ↦ Sᴴ *ᵥ g ω + z ω) g P ≠ ⊤ := by
  obtain ⟨_, _, hS₁, hS₂⟩ := posDef_linear_covariances hRT hσ S
  rw [linear_channel_law_eq hRT hσ S hg hz hind]
  exact klDiv_multivariateGaussian_ne_top hS₁ hS₂

/-- Closed-form mutual information (in bits) of a single-vector proper complex Gaussian linear
channel $\mathbf{y} = \mathbf{S}^{\mathsf{H}}\mathbf{g} + \mathbf{z}$ with
$\mathbf{g} \sim \mathcal{CN}(\mathbf{0}, \mathbf{R}_{\mathrm{T}})$ and independent
$\mathbf{z} \sim \mathcal{CN}(\mathbf{0}, \sigma^2 \mathbf{I}_L)$:
$I(\mathbf{y}; \mathbf{g}) / \ln 2 =
\log_2 \det(\mathbf{I}_L + \sigma^{-2}
\mathbf{S}^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{S})$. -/
theorem toReal_mutualInfoRV_linear_properComplexGaussian {M L : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {g : Ω → Fin M → ℂ}
    (hg : ProbabilityTheory.HasLaw g (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P)
    {z : Ω → Fin L → ℂ}
    (hz : ProbabilityTheory.HasLaw z
      (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun g z P) :
    (InformationTheory.mutualInfoRV (fun ω ↦ Sᴴ *ᵥ g ω + z ω) g P).toReal / Real.log 2 =
      Real.logb 2 (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := by
  let R_z := noiseCov L σ_sq
  let R_y := outputCov R_T S σ_sq
  let S_g := TauCeti.Probability.complexGaussianRealCovariance R_T
  let S_z := TauCeti.Probability.complexGaussianRealCovariance R_z
  let S_y := TauCeti.Probability.complexGaussianRealCovariance R_y
  let S₁ := jointLinearCov R_T S σ_sq
  let S₂ := prodMargLinearCov R_T S σ_sq
  obtain ⟨hRz, hRy, hS₁, hS₂⟩ := posDef_linear_covariances hRT hσ S
  have hmi := linear_channel_law_eq hRT hσ S hg hz hind
  have hSg : S_g.PosDef :=
    (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff R_T).mpr hRT
  have hSy : S_y.PosDef :=
    (TauCeti.Probability.posDef_complexGaussianRealCovariance_iff R_y).mpr hRy
  have htr : (S₂⁻¹ * S₁).trace =
      (Fintype.card ((Fin M ⊕ Fin M) ⊕ (Fin L ⊕ Fin L)) : ℝ) := by
    have hSg_inv : S_g⁻¹ * S_g = 1 :=
      Matrix.nonsing_inv_mul S_g (isUnit_iff_ne_zero.mpr hSg.det_pos.ne')
    have hSy_inv : S_y⁻¹ * S_y = 1 :=
      Matrix.nonsing_inv_mul S_y (isUnit_iff_ne_zero.mpr hSy.det_pos.ne')
    dsimp only [S₂, S₁, prodMargLinearCov]
    rw [inv_fromBlocks_diag hSg hSy, jointLinearCov_eq_fromBlocks, Matrix.fromBlocks_multiply,
      trace_fromBlocks]
    simp only [Matrix.zero_mul, add_zero, zero_add]
    change (S_g⁻¹ * S_g).trace + (S_y⁻¹ * S_y).trace = _
    rw [hSg_inv, hSy_inv]
    simp [Fintype.card_sum]
  have hdetA : (shearMatrix S).det = 1 := by
    dsimp only [shearMatrix]
    rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, Matrix.det_one, mul_one]
  have hdetS₁ : S₁.det = S_g.det * S_z.det := by
    dsimp only [S₁, jointLinearCov]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetA, one_mul, mul_one,
      Matrix.det_fromBlocks_zero₁₂]
  have hdetS₂ : S₂.det = S_g.det * S_y.det := Matrix.det_fromBlocks_zero₁₂ S_g 0 S_y
  have hdet_ratio : S₂.det / S₁.det = (R_y.det.re / R_z.det.re) ^ 2 := by
    rw [hdetS₂, hdetS₁, mul_div_mul_left _ _ hSg.det_pos.ne']
    have hSy_det : S_y.det =
        (2⁻¹ : ℝ) ^ Fintype.card (Fin L ⊕ Fin L) * Complex.normSq R_y.det := by
      dsimp only [S_y]
      rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.det_smul,
        Matrix.det_realify]
      rfl
    have hSz_det : S_z.det =
        (2⁻¹ : ℝ) ^ Fintype.card (Fin L ⊕ Fin L) * Complex.normSq R_z.det := by
      dsimp only [S_z]
      rw [TauCeti.Probability.complexGaussianRealCovariance_def, Matrix.det_smul,
        Matrix.det_realify]
      rfl
    have h2 : (2⁻¹ : ℝ) ^ Fintype.card (Fin L ⊕ Fin L) ≠ 0 := by positivity
    rw [hSy_det, hSz_det, mul_div_mul_left _ _ h2]
    have hRy_im : R_y.det.im = 0 := (Complex.pos_iff.mp hRy.det_pos).2.symm
    have hRz_im : R_z.det.im = 0 := (Complex.pos_iff.mp hRz.det_pos).2.symm
    simp only [Complex.normSq_apply, hRy_im, hRz_im]
    ring
  have hdet_quot : R_y.det.re / R_z.det.re =
      (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := by
    have hfactor : R_y = R_z * (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)) := by
      dsimp only [R_y, R_z]
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul,
        smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hσ.ne', Complex.ofReal_one, one_smul,
        add_comm]
    have hRz_det : R_z.det = ((σ_sq ^ L : ℝ) : ℂ) := by
      dsimp only [R_z]
      rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, Complex.ofReal_pow]
    have hRy_re : R_y.det.re =
        σ_sq ^ L * (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := by
      rw [hfactor, Matrix.det_mul, hRz_det, Complex.re_ofReal_mul]
    have hRz_re : R_z.det.re = σ_sq ^ L := by rw [hRz_det, Complex.ofReal_re]
    rw [hRy_re, hRz_re, mul_div_cancel_left₀ _ (pow_pos hσ L).ne']
  have hquot_pos : 0 < R_y.det.re / R_z.det.re :=
    div_pos (Complex.pos_iff.mp hRy.det_pos).1 (Complex.pos_iff.mp hRz.det_pos).1
  rw [hmi, toReal_klDiv_multivariateGaussian_same_mean 0 hS₁ hS₂, htr,
    sub_add_cancel, hdet_ratio, Real.log_pow, Nat.cast_ofNat,
    ← mul_assoc, inv_mul_cancel₀ two_ne_zero, one_mul, hdet_quot, Real.logb]

/-! ### 3. Full $N$-antenna radar sensing mutual information -/

private def echoMatrixEquiv (N L : ℕ) :
    (Fin N → Fin L → ℂ) ≃ᵐ Matrix (Fin N) (Fin L) ℂ where
  toFun Y := (colsToMatrix Y)ᴴ
  invFun M n l := star (M n l)
  left_inv Y := by
    ext n l
    simp [colsToMatrix_apply]
  right_inv M := by
    ext n l
    simp [colsToMatrix_apply]
  measurable_toFun := continuous_colsToMatrix.matrix_conjTranspose.measurable
  measurable_invFun :=
    measurable_pi_iff.mpr fun n ↦ measurable_pi_iff.mpr fun l ↦
      continuous_star.measurable.comp
        ((measurable_pi_apply l).comp (measurable_pi_apply n))

private lemma echoMatrixEquiv_sensingCols {M L N : ℕ} (S : Matrix (Fin M) (Fin L) ℂ)
    (G : Fin N → Fin M → ℂ) (Z : Fin N → Fin L → ℂ) :
    echoMatrixEquiv N L (fun n ↦ Sᴴ *ᵥ G n + Z n) =
      (colsToMatrix G)ᴴ * S + (colsToMatrix Z)ᴴ := by
  refine Matrix.ext fun n l ↦ ?_
  change star ((Sᴴ *ᵥ G n + Z n) l) = ((colsToMatrix G)ᴴ * S + (colsToMatrix Z)ᴴ) n l
  simp only [Pi.add_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    colsToMatrix_apply, Matrix.mulVec, dotProduct, Complex.star_def, map_add, map_sum, map_mul,
    starRingEnd_self_apply]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm]

private lemma sensingCols_iIndepFun_and_colLaw {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ}
    {σ_sq : ℝ} (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : HasLaw Z (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : IndepFun G Z P) :
    iIndepFun (fun n ω ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) P ∧
      ∀ n : Fin N,
        HasLaw (fun ω ↦ G ω n) (TauCeti.Probability.properComplexGaussianMeasure 0 R_T) P ∧
        HasLaw (fun ω ↦ Z ω n)
          (TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)) P ∧
        IndepFun (fun ω ↦ G ω n) (fun ω ↦ Z ω n) P := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let μG : Measure (Fin M → ℂ) := TauCeti.Probability.properComplexGaussianMeasure 0 R_T
  let μZ : Measure (Fin L → ℂ) :=
    TauCeti.Probability.properComplexGaussianMeasure 0 ((σ_sq : ℂ) • 1)
  have hGZ_prod : P.map (fun ω ↦ (G ω, Z ω)) =
      (Measure.pi fun _ : Fin N ↦ μG).prod (Measure.pi fun _ : Fin N ↦ μZ) := by
    rw [hind.map_prod_eq_prod_map_map hG.aemeasurable hZ.aemeasurable, hG.map_eq, hZ.map_eq,
      complexGaussianMatrixMeasure_def, complexGaussianMatrixMeasure_def]
  let e_arr := MeasurableEquiv.arrowProdEquivProdArrow (Fin M → ℂ) (Fin L → ℂ) (Fin N)
  have hGZ_pi : P.map (fun ω n ↦ (G ω n, Z ω n)) = Measure.pi fun _ : Fin N ↦ μG.prod μZ := by
    have hcomp : (fun ω n ↦ (G ω n, Z ω n)) = e_arr.symm ∘ (fun ω ↦ (G ω, Z ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable e_arr.symm.measurable.aemeasurable
      (hG.aemeasurable.prodMk hZ.aemeasurable), hGZ_prod,
      (measurePreserving_arrowProdEquivProdArrow (Fin M → ℂ) (Fin L → ℂ) (Fin N)
        (fun _ ↦ μG) (fun _ ↦ μZ)).symm.map_eq]
  let φ : (Fin M → ℂ) × (Fin L → ℂ) → (Fin L → ℂ) × (Fin M → ℂ) :=
    fun p ↦ (Sᴴ *ᵥ p.1 + p.2, p.1)
  have hφ : Measurable φ := by
    have hlin : Measurable (fun u : Fin M → ℂ ↦ Sᴴ *ᵥ u) :=
      (Matrix.mulVecLin Sᴴ).continuous_of_finiteDimensional.measurable
    exact ((hlin.comp measurable_fst).add measurable_snd).prodMk measurable_fst
  have hGn_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ G ω n) P :=
    fun n ↦ (measurable_pi_apply n).comp_aemeasurable hG.aemeasurable
  have hZn_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ Z ω n) P :=
    fun n ↦ (measurable_pi_apply n).comp_aemeasurable hZ.aemeasurable
  have hpair_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ (G ω n, Z ω n)) P :=
    fun n ↦ (hGn_ae n).prodMk (hZn_ae n)
  have hW_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) P :=
    fun n ↦ hφ.comp_aemeasurable (hpair_ae n)
  have hW_pi : P.map (fun ω n ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) =
      Measure.pi fun _ : Fin N ↦ (μG.prod μZ).map φ := by
    have hcomp : (fun ω n ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) =
        (fun q n ↦ φ (q n)) ∘ (fun ω n ↦ (G ω n, Z ω n)) := rfl
    have hmeas_pi : Measurable (fun q : Fin N → (Fin M → ℂ) × (Fin L → ℂ) ↦ fun n ↦ φ (q n)) :=
      measurable_pi_iff.mpr fun n ↦ hφ.comp (measurable_pi_apply n)
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable hmeas_pi.aemeasurable
      (aemeasurable_pi_iff.mpr hpair_ae), hGZ_pi,
      Measure.pi_map_pi (fun _ ↦ hφ.aemeasurable)]
  have hW_marg : ∀ n : Fin N,
      P.map (fun ω ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) = (μG.prod μZ).map φ := by
    intro n
    have hev : (fun ω ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) =
        Function.eval n ∘ (fun ω k ↦ (Sᴴ *ᵥ G ω k + Z ω k, G ω k)) := rfl
    rw [hev, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      (aemeasurable_pi_iff.mpr hW_ae), hW_pi, (measurePreserving_eval _ n).map_eq]
  have hind_W : iIndepFun (fun n ω ↦ (Sᴴ *ᵥ G ω n + Z ω n, G ω n)) P := by
    rw [iIndepFun_iff_map_fun_eq_pi_map hW_ae, hW_pi]
    exact congrArg Measure.pi (funext fun n ↦ (hW_marg n).symm)
  refine ⟨hind_W, fun n ↦ ?_⟩
  have hpair_n : P.map (fun ω ↦ (G ω n, Z ω n)) = μG.prod μZ := by
    have hev : (fun ω ↦ (G ω n, Z ω n)) = Function.eval n ∘ (fun ω k ↦ (G ω k, Z ω k)) := rfl
    rw [hev, ← AEMeasurable.map_map_of_aemeasurable (measurable_pi_apply n).aemeasurable
      (aemeasurable_pi_iff.mpr hpair_ae), hGZ_pi, (measurePreserving_eval _ n).map_eq]
  have hGn_law : HasLaw (fun ω ↦ G ω n) μG P := by
    refine ⟨hGn_ae n, ?_⟩
    have h1 : (fun ω ↦ G ω n) = Prod.fst ∘ (fun ω ↦ (G ω n, Z ω n)) := rfl
    rw [h1, ← AEMeasurable.map_map_of_aemeasurable measurable_fst.aemeasurable (hpair_ae n),
      hpair_n, Measure.map_fst_prod, measure_univ, one_smul]
  have hZn_law : HasLaw (fun ω ↦ Z ω n) μZ P := by
    refine ⟨hZn_ae n, ?_⟩
    have h2 : (fun ω ↦ Z ω n) = Prod.snd ∘ (fun ω ↦ (G ω n, Z ω n)) := rfl
    rw [h2, ← AEMeasurable.map_map_of_aemeasurable measurable_snd.aemeasurable (hpair_ae n),
      hpair_n, Measure.map_snd_prod, measure_univ, one_smul]
  have hind_n : IndepFun (fun ω ↦ G ω n) (fun ω ↦ Z ω n) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map (hGn_ae n) (hZn_ae n), hpair_n,
      hGn_law.map_eq, hZn_law.map_eq]
  exact ⟨hGn_law, hZn_law, hind_n⟩

/-- Finiteness of the column-form $N$-antenna radar sensing mutual information. -/
theorem mutualInfoRV_sensingCols_ne_top {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : ProbabilityTheory.HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : ProbabilityTheory.HasLaw Z
      (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun G Z P) :
    InformationTheory.mutualInfoRV (fun ω n ↦ Sᴴ *ᵥ G ω n + Z ω n) G P ≠ ⊤ := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  obtain ⟨hind_W, hcol⟩ := sensingCols_iIndepFun_and_colLaw S hG hZ hind
  have hX_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ Sᴴ *ᵥ G ω n + Z ω n) P := fun n ↦ by
    have hlin : Measurable (fun u : Fin M → ℂ ↦ Sᴴ *ᵥ u) :=
      (Matrix.mulVecLin Sᴴ).continuous_of_finiteDimensional.measurable
    exact (hlin.comp_aemeasurable (hcol n).1.aemeasurable).add (hcol n).2.1.aemeasurable
  rw [mutualInfoRV_pi_ae (fun n ω ↦ Sᴴ *ᵥ G ω n + Z ω n) (fun n ω ↦ G ω n)
    hX_ae (fun n ↦ (hcol n).1.aemeasurable) hind_W, ENNReal.sum_ne_top]
  intro n _
  exact mutualInfoRV_linear_properComplexGaussian_ne_top hRT hσ S
    (hcol n).1 (hcol n).2.1 (hcol n).2.2

/-- Closed-form column-form $N$-antenna radar sensing mutual information (in bits):
$I((\mathbf{S}^{\mathsf{H}}\mathbf{g}_n + \mathbf{z}_n)_{n}; \mathbf{G}) / \ln 2 =
N \log_2 \det(\mathbf{I}_L + \sigma^{-2}
\mathbf{S}^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{S})$. -/
theorem toReal_mutualInfoRV_sensingCols {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : ProbabilityTheory.HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : ProbabilityTheory.HasLaw Z
      (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun G Z P) :
    (InformationTheory.mutualInfoRV (fun ω n ↦ Sᴴ *ᵥ G ω n + Z ω n) G P).toReal / Real.log 2 =
      (N : ℝ) * Real.logb 2 (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  obtain ⟨hind_W, hcol⟩ := sensingCols_iIndepFun_and_colLaw S hG hZ hind
  have hX_ae : ∀ n : Fin N, AEMeasurable (fun ω ↦ Sᴴ *ᵥ G ω n + Z ω n) P := fun n ↦ by
    have hlin : Measurable (fun u : Fin M → ℂ ↦ Sᴴ *ᵥ u) :=
      (Matrix.mulVecLin Sᴴ).continuous_of_finiteDimensional.measurable
    exact (hlin.comp_aemeasurable (hcol n).1.aemeasurable).add (hcol n).2.1.aemeasurable
  have hne : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      mutualInfoRV (fun ω ↦ Sᴴ *ᵥ G ω n + Z ω n) (fun ω ↦ G ω n) P ≠ ⊤ := fun n _ ↦
    mutualInfoRV_linear_properComplexGaussian_ne_top hRT hσ S
      (hcol n).1 (hcol n).2.1 (hcol n).2.2
  rw [mutualInfoRV_pi_ae (fun n ω ↦ Sᴴ *ᵥ G ω n + Z ω n) (fun n ω ↦ G ω n)
    hX_ae (fun n ↦ (hcol n).1.aemeasurable) hind_W,
    ENNReal.toReal_sum hne, Finset.sum_div]
  simp_rw [toReal_mutualInfoRV_linear_properComplexGaussian hRT hσ S
    (hcol _).1 (hcol _).2.1 (hcol _).2.2]
  simp

private lemma mutualInfoRV_sensingEchoMatrix_eq_cols {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ} (hG : AEMeasurable G P)
    {Z : Ω → Fin N → Fin L → ℂ} (hZ : AEMeasurable Z P) :
    mutualInfoRV (fun ω ↦ (colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ) G P =
      mutualInfoRV (fun ω n ↦ Sᴴ *ᵥ G ω n + Z ω n) G P := by
  let e_echo := echoMatrixEquiv N L
  let e_prod : (Fin N → Fin L → ℂ) × (Fin N → Fin M → ℂ) ≃ᵐ
      Matrix (Fin N) (Fin L) ℂ × (Fin N → Fin M → ℂ) :=
    e_echo.prodCongr (MeasurableEquiv.refl (Fin N → Fin M → ℂ))
  let Y_cols : Ω → Fin N → Fin L → ℂ := fun ω n ↦ Sᴴ *ᵥ G ω n + Z ω n
  have hY_ae : AEMeasurable Y_cols P := by
    refine aemeasurable_pi_iff.mpr fun n ↦ ?_
    have hlin : Measurable (fun u : Fin M → ℂ ↦ Sᴴ *ᵥ u) :=
      (Matrix.mulVecLin Sᴴ).continuous_of_finiteDimensional.measurable
    exact (hlin.comp_aemeasurable ((measurable_pi_apply n).comp_aemeasurable hG)).add
      ((measurable_pi_apply n).comp_aemeasurable hZ)
  let ρ : Measure ((Fin N → Fin L → ℂ) × (Fin N → Fin M → ℂ)) :=
    P.map (fun ω ↦ (Y_cols ω, G ω))
  have : IsProbabilityMeasure ρ :=
    (Measure.isProbabilityMeasure_map_iff (hY_ae.prodMk hG)).mpr inferInstance
  have hpair_eq : (fun ω ↦ ((colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ, G ω)) =
      e_prod ∘ (fun ω ↦ (Y_cols ω, G ω)) := by
    funext ω
    exact Prod.ext (echoMatrixEquiv_sensingCols S (G ω) (Z ω)).symm rfl
  have hmap_joint : P.map (fun ω ↦ ((colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ, G ω)) =
      ρ.map e_prod := by
    dsimp only [ρ]
    rw [hpair_eq, ← AEMeasurable.map_map_of_aemeasurable e_prod.measurable.aemeasurable
      (hY_ae.prodMk hG)]
  have hmap_fst : (ρ.map e_prod).fst = ρ.fst.map e_echo := by
    have hcomp : Prod.fst ∘ e_prod = e_echo ∘ Prod.fst := rfl
    rw [Measure.fst, Measure.map_map measurable_fst e_prod.measurable, hcomp,
      ← Measure.map_map e_echo.measurable measurable_fst, ← Measure.fst]
  have hmap_snd : (ρ.map e_prod).snd = ρ.snd := by
    have hcomp : Prod.snd ∘ e_prod = Prod.snd := rfl
    rw [Measure.snd, Measure.map_map measurable_snd e_prod.measurable, hcomp, ← Measure.snd]
  have hmap_marg : (ρ.map e_prod).fst.prod (ρ.map e_prod).snd = (ρ.fst.prod ρ.snd).map e_prod := by
    have he_eq : (e_prod : (Fin N → Fin L → ℂ) × (Fin N → Fin M → ℂ) →
        Matrix (Fin N) (Fin L) ℂ × (Fin N → Fin M → ℂ)) = Prod.map e_echo id := rfl
    rw [hmap_fst, hmap_snd, he_eq]
    nth_rw 1 [← Measure.map_id (μ := ρ.snd)]
    exact Measure.map_prod_map ρ.fst ρ.snd e_echo.measurable measurable_id
  rw [mutualInfoRV_def, mutualInfo_def, mutualInfoRV_def, mutualInfo_def]
  change klDiv (P.map (fun ω ↦ ((colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ, G ω)))
    ((P.map (fun ω ↦ ((colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ, G ω))).fst.prod
      (P.map (fun ω ↦ ((colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ, G ω))).snd) =
    klDiv ρ (ρ.fst.prod ρ.snd)
  rw [hmap_joint, hmap_marg, klDiv_map_measurableEquiv ρ (ρ.fst.prod ρ.snd) e_prod]

/-- Finiteness of the matrix-form $N$-antenna radar sensing mutual information for
$\mathbf{Y} = \mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{Z}$. -/
theorem mutualInfoRV_sensingEchoMatrix_ne_top {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : ProbabilityTheory.HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : ProbabilityTheory.HasLaw Z
      (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun G Z P) :
    InformationTheory.mutualInfoRV
      (fun ω ↦ (colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ) G P ≠ ⊤ := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [mutualInfoRV_sensingEchoMatrix_eq_cols S hG.aemeasurable hZ.aemeasurable]
  exact mutualInfoRV_sensingCols_ne_top hRT hσ S hG hZ hind

/-- Closed-form $N$-antenna radar sensing mutual information (in bits) for the echo matrix
$\mathbf{Y} = \mathbf{G}^{\mathsf{H}}\mathbf{S} + \mathbf{Z}$:
$I(\mathbf{Y}; \mathbf{G}) / \ln 2 =
N \log_2 \det(\mathbf{I}_L + \sigma^{-2}
\mathbf{S}^{\mathsf{H}} \mathbf{R}_{\mathrm{T}} \mathbf{S})$. -/
theorem toReal_mutualInfoRV_sensingEchoMatrix {M L N : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P : MeasureTheory.Measure Ω}
    {R_T : Matrix (Fin M) (Fin M) ℂ} (hRT : R_T.PosDef)
    {σ_sq : ℝ} (hσ : 0 < σ_sq) (S : Matrix (Fin M) (Fin L) ℂ)
    {G : Ω → Fin N → Fin M → ℂ}
    (hG : ProbabilityTheory.HasLaw G (complexGaussianMatrixMeasure M N (fun _ ↦ R_T)) P)
    {Z : Ω → Fin N → Fin L → ℂ}
    (hZ : ProbabilityTheory.HasLaw Z
      (complexGaussianMatrixMeasure L N (fun _ ↦ (σ_sq : ℂ) • 1)) P)
    (hind : ProbabilityTheory.IndepFun G Z P) :
    (InformationTheory.mutualInfoRV
      (fun ω ↦ (colsToMatrix (G ω))ᴴ * S + (colsToMatrix (Z ω))ᴴ) G P).toReal / Real.log 2 =
      (N : ℝ) * Real.logb 2 (1 + ((σ_sq⁻¹ : ℝ) : ℂ) • (Sᴴ * R_T * S)).det.re := by
  have : IsProbabilityMeasure P := hG.isProbabilityMeasure
  rw [mutualInfoRV_sensingEchoMatrix_eq_cols S hG.aemeasurable hZ.aemeasurable]
  exact toReal_mutualInfoRV_sensingCols hRT hσ S hG hZ hind

end Papers.arxiv_2202_06207

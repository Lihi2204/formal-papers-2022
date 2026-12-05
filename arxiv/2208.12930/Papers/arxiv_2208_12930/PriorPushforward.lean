module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Cai, Stef van Buuren, Gerko Vink,
   "Joint distribution properties of Fully Conditional Specification under the normal linear
   model with normal inverse-gamma priors", arXiv:2208.12930 (v1),
   https://arxiv.org/abs/2208.12930, DOI: https://doi.org/10.1038/s41598-023-27786-y. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_12930.PriorFactorization

import PaperLib.LinearAlgebra.Matrix.BlockBorder
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Congruence

/-!
# Block Pushforward of the Normal--Inverse-Wishart Prior and Non-Informative Margins

Proves the measure-theoretic pushforward identity (Section 3, Eq. 5–7) for the block
regression reparameterization $\phi_j$ of the conjugate Normal--Inverse-Wishart prior
$\mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)$ under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2208.12930».coordSplitEquiv`,
  `Papers.«arxiv-2208.12930».measurePreserving_coordSplitEquiv`: measure-preserving coordinate
  split of $\mathbb{R}^{q+1}$ into $(\mu_j, \mu_{-j})$.
* `Papers.«arxiv-2208.12930».blockSymmSchurEquiv`,
  `Papers.«arxiv-2208.12930».measurePreserving_blockSymmSchurEquiv`: measure-preserving Schur
  disintegration of `TauCeti.symmetricLebesgue (q + 1)` into $(S_{-j}, \xi_j, \sigma_j)$.
* `Papers.«arxiv-2208.12930».map_blockReparamInv_prior_eq_niw`: pushforward identity
  $(\pi(\theta_j) \otimes \pi(\theta_{-j})).\mathrm{map}\;(\phi_j^{-1}) =
  \mathrm{NIW}_{q+1}(\mu_0, \tau, m, \Lambda)$.
* `Papers.«arxiv-2208.12930».map_blockReparam_normalInverseWishartMeasure`,
  `Papers.«arxiv-2208.12930».map_thetaJ_normalInverseWishartMeasure`,
  `Papers.«arxiv-2208.12930».map_thetaNegJ_normalInverseWishartMeasure`,
  `Papers.«arxiv-2208.12930».indepFun_thetaJ_thetaNegJ_normalInverseWishart`,
  `Papers.«arxiv-2208.12930».hasNonInformativeMargins_normalInverseWishart`: marginal priors,
  stochastic independence `IndepFun`, and `HasNonInformativeMargins` for every variable $j$.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_12930

open MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Matrix MatrixOrder RealInnerProductSpace

section Measurability

private lemma measurable_matrix_inv {n : ℕ} :
    Measurable fun M : Matrix (Fin n) (Fin n) ℝ ↦ M⁻¹ := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv']
  exact (continuous_id.matrix_det.measurable.inv).smul continuous_id.matrix_adjugate.measurable

private lemma measurable_toEuclideanLin_comp {X : Type*} [MeasurableSpace X] {n : ℕ}
    {M : X → Matrix (Fin n) (Fin n) ℝ} (hM : Measurable M)
    {v : X → EuclideanSpace ℝ (Fin n)} (hv : Measurable v) :
    Measurable fun x ↦ (M x).toEuclideanLin (v x) := by
  refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
  change Measurable fun x ↦ ∑ k : Fin n, M x i k * (v x).ofLp k
  refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
  exact ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hM)).mul
    ((measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hv))

private lemma measurable_blockOmega {q : ℕ} (j : Fin (q + 1)) :
    Measurable (blockOmega j) := by
  have heq : blockOmega j = fun S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ ↦ S j j := by
    funext S; rw [blockOmega_apply]
  rw [heq]
  exact (measurable_pi_apply j).comp (measurable_pi_apply j)

private lemma measurable_blockXi {q : ℕ} (j : Fin (q + 1)) :
    Measurable (blockXi j) := by
  rw [show blockXi j = fun S ↦ WithLp.toLp 2 (fun k ↦ S (j.succAbove k) j) from
    funext (blockXi_def j)]
  exact (WithLp.measurable_toLp 2 _).comp
    (measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply j).comp (measurable_pi_apply _))

private lemma measurable_blockSubmatrix {q : ℕ} (j : Fin (q + 1)) :
    Measurable (blockSubmatrix j) := by
  rw [show blockSubmatrix j = fun S ↦ S.submatrix j.succAbove j.succAbove from
    funext (blockSubmatrix_def j)]
  exact measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun l ↦
    (measurable_pi_apply (j.succAbove l)).comp (measurable_pi_apply (j.succAbove k))

private lemma insertCoordJ_apply_eq {q : ℕ} (j : Fin (q + 1)) (y_j : ℝ)
    (y_neg : EuclideanSpace ℝ (Fin q)) (i : Fin (q + 1)) :
    insertCoordJ j y_j y_neg i =
      Sum.elim (fun _ : Fin 1 ↦ y_j) (fun k : Fin q ↦ y_neg k) ((splitIndexEquiv j).symm i) := by
  cases h : (splitIndexEquiv j).symm i with
  | inl u =>
    have hi : i = j := by
      have := congr_arg (splitIndexEquiv j) h
      simpa using this
    rw [hi, ← coordJ_apply, coordJ_insertCoordJ]
    rfl
  | inr k =>
    have hi : i = j.succAbove k := by
      have := congr_arg (splitIndexEquiv j) h
      simpa using this
    rw [hi, ← coordsNegJ_apply, coordsNegJ_insertCoordJ]
    rfl

private lemma assembleSymmMatrix_apply_eq {q : ℕ} (j : Fin (q + 1)) (ω : ℝ)
    (ξ : EuclideanSpace ℝ (Fin q))
    (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) (r c : Fin (q + 1)) :
    ((assembleSymmMatrix j ω ξ S_neg :
        selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
      Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) r c =
      Matrix.fromBlocks
        (Matrix.of fun _ _ : Fin 1 ↦ ω)
        (Matrix.of fun (_ : Fin 1) (l : Fin q) ↦ ξ l)
        (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦ ξ k)
        (S_neg : Matrix (Fin q) (Fin q) ℝ)
        ((splitIndexEquiv j).symm r) ((splitIndexEquiv j).symm c) := by
  cases hr : (splitIndexEquiv j).symm r with
  | inl u =>
    have hr_eq : r = j := by
      have := congr_arg (splitIndexEquiv j) hr; simpa using this
    cases hc : (splitIndexEquiv j).symm c with
    | inl v =>
      have hc_eq : c = j := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this
      rw [hr_eq, hc_eq]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      have h := blockOmega_assembleSymmMatrix j ω ξ S_neg
      rwa [blockOmega_apply] at h
    | inr l =>
      have hc_eq : c = j.succAbove l := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this
      rw [hr_eq, hc_eq, selfAdjoint.coe_apply_comm (assembleSymmMatrix j ω ξ S_neg)]
      simp only [Matrix.fromBlocks_apply₁₂, Matrix.of_apply]
      have hxi := congr_arg (fun v : EuclideanSpace ℝ (Fin q) ↦ v l)
        (blockXi_assembleSymmMatrix j ω ξ S_neg)
      rwa [blockXi_apply] at hxi
  | inr k =>
    have hr_eq : r = j.succAbove k := by
      have := congr_arg (splitIndexEquiv j) hr; simpa using this
    cases hc : (splitIndexEquiv j).symm c with
    | inl v =>
      have hc_eq : c = j := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this
      rw [hr_eq, hc_eq]
      simp only [Matrix.fromBlocks_apply₂₁, Matrix.of_apply]
      have hxi := congr_arg (fun v : EuclideanSpace ℝ (Fin q) ↦ v k)
        (blockXi_assembleSymmMatrix j ω ξ S_neg)
      rwa [blockXi_apply] at hxi
    | inr l =>
      have hc_eq : c = j.succAbove l := by
        have := congr_arg (splitIndexEquiv j) hc; simpa using this
      rw [hr_eq, hc_eq]
      simp only [Matrix.fromBlocks_apply₂₂]
      have hsub := congr_fun (congr_fun (congr_arg Subtype.val
        (blockSymmSubmatrix_assembleSymmMatrix j ω ξ S_neg)) k) l
      rwa [coe_blockSymmSubmatrix, blockSubmatrix_apply] at hsub

@[fun_prop]
theorem measurable_thetaJ {q : ℕ} (j : Fin (q + 1)) :
    Measurable (thetaJ j) := by
  rw [show thetaJ j = fun θ ↦
      (regressionIntercept j θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        regressionSlope j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ),
        schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) from
    funext (thetaJ_def j)]
  have hS : Measurable fun θ : JointParam q ↦
      (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    measurable_subtype_coe.comp measurable_snd
  have hDinv : Measurable fun θ : JointParam q ↦
      (blockSubmatrix j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ))⁻¹ :=
    measurable_matrix_inv.comp ((measurable_blockSubmatrix j).comp hS)
  have hxi : Measurable fun θ : JointParam q ↦
      blockXi j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) :=
    (measurable_blockXi j).comp hS
  have hslope : Measurable fun θ : JointParam q ↦
      regressionSlope j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
    simp_rw [regressionSlope_def]
    exact measurable_toEuclideanLin_comp hDinv hxi
  have hint : Measurable fun θ : JointParam q ↦
      regressionIntercept j θ.1 (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
    simp_rw [regressionIntercept_def]
    exact ((measurable_coordJ j).comp measurable_fst).sub
      (continuous_inner.measurable.comp
        (hslope.prodMk ((measurable_coordsNegJ j).comp measurable_fst)))
  have hschur : Measurable fun θ : JointParam q ↦
      schurScalar j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
    simp_rw [schurScalar_def]
    exact ((measurable_blockOmega j).comp hS).sub
      (continuous_inner.measurable.comp (hxi.prodMk (measurable_toEuclideanLin_comp hDinv hxi)))
  exact hint.prodMk (hslope.prodMk hschur)

@[fun_prop]
theorem measurable_thetaNegJ {q : ℕ} (j : Fin (q + 1)) :
    Measurable (thetaNegJ j) := by
  rw [show thetaNegJ j = fun θ ↦ (coordsNegJ j θ.1, blockSymmSubmatrix j θ.2) from
    funext (thetaNegJ_def j)]
  refine ((measurable_coordsNegJ j).comp measurable_fst).prodMk ?_
  refine Measurable.subtype_mk ?_
  have hsub : (fun θ : JointParam q ↦
      ((blockSymmSubmatrix j θ.2 : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) :
        Matrix (Fin q) (Fin q) ℝ)) =
      fun θ ↦ blockSubmatrix j (θ.2 : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
    funext θ; rw [coe_blockSymmSubmatrix]
  rw [hsub]
  exact (measurable_blockSubmatrix j).comp (measurable_subtype_coe.comp measurable_snd)

@[fun_prop]
theorem measurable_blockReparam {q : ℕ} (j : Fin (q + 1)) :
    Measurable (blockReparam j) := by
  rw [show blockReparam j = fun θ ↦ (thetaJ j θ, thetaNegJ j θ) from
    funext (blockReparam_def j)]
  exact (measurable_thetaJ j).prodMk (measurable_thetaNegJ j)

@[fun_prop]
theorem measurable_blockReparamInv {q : ℕ} (j : Fin (q + 1)) :
    Measurable (blockReparamInv j) := by
  rw [show blockReparamInv j = fun p ↦
      (insertCoordJ j (p.1.1 + ⟪p.1.2.1, p.2.1⟫) p.2.1,
        assembleSymmMatrix j
          (p.1.2.2 + ⟪p.1.2.1, (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1⟫)
          ((p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1) p.2.2) from
    funext (blockReparamInv_def j)]
  have hα : Measurable fun p : RegressionParam q × MarginalParam q ↦ p.1.1 :=
    measurable_fst.comp measurable_fst
  have hβ : Measurable fun p : RegressionParam q × MarginalParam q ↦ p.1.2.1 :=
    measurable_fst.comp (measurable_snd.comp measurable_fst)
  have hσ : Measurable fun p : RegressionParam q × MarginalParam q ↦ p.1.2.2 :=
    measurable_snd.comp (measurable_snd.comp measurable_fst)
  have hμ_neg : Measurable fun p : RegressionParam q × MarginalParam q ↦ p.2.1 :=
    measurable_fst.comp measurable_snd
  have hS_neg : Measurable fun p : RegressionParam q × MarginalParam q ↦
      (p.2.2 : Matrix (Fin q) (Fin q) ℝ) :=
    measurable_subtype_coe.comp (measurable_snd.comp measurable_snd)
  have hξ : Measurable fun p : RegressionParam q × MarginalParam q ↦
      (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1 :=
    measurable_toEuclideanLin_comp hS_neg hβ
  have hω : Measurable fun p : RegressionParam q × MarginalParam q ↦
      p.1.2.2 + ⟪p.1.2.1, (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1⟫ :=
    hσ.add (continuous_inner.measurable.comp (hβ.prodMk hξ))
  have hμ_j : Measurable fun p : RegressionParam q × MarginalParam q ↦
      p.1.1 + ⟪p.1.2.1, p.2.1⟫ :=
    hα.add (continuous_inner.measurable.comp (hβ.prodMk hμ_neg))
  refine Measurable.prodMk ?_ (Measurable.subtype_mk ?_)
  · refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    have heval : (fun p : RegressionParam q × MarginalParam q ↦
        (insertCoordJ j (p.1.1 + ⟪p.1.2.1, p.2.1⟫) p.2.1).ofLp i) =
        fun p ↦ Sum.elim (fun _ : Fin 1 ↦ p.1.1 + ⟪p.1.2.1, p.2.1⟫)
          (fun k : Fin q ↦ p.2.1 k) ((splitIndexEquiv j).symm i) :=
      funext fun p ↦ insertCoordJ_apply_eq j _ p.2.1 i
    rw [heval]
    cases (splitIndexEquiv j).symm i with
    | inl _ => exact hμ_j
    | inr k => exact (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hμ_neg)
  · refine measurable_pi_iff.mpr fun r ↦ measurable_pi_iff.mpr fun c ↦ ?_
    have hentry : (fun p : RegressionParam q × MarginalParam q ↦
        ((assembleSymmMatrix j
            (p.1.2.2 + ⟪p.1.2.1, (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1⟫)
            ((p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1) p.2.2 :
          selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
          Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) r c) =
        fun p ↦ Matrix.fromBlocks
          (Matrix.of fun _ _ : Fin 1 ↦
            p.1.2.2 + ⟪p.1.2.1, (p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1⟫)
          (Matrix.of fun (_ : Fin 1) (l : Fin q) ↦
            ((p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1) l)
          (Matrix.of fun (k : Fin q) (_ : Fin 1) ↦
            ((p.2.2 : Matrix (Fin q) (Fin q) ℝ).toEuclideanLin p.1.2.1) k)
          (p.2.2 : Matrix (Fin q) (Fin q) ℝ)
          ((splitIndexEquiv j).symm r) ((splitIndexEquiv j).symm c) :=
      funext fun p ↦ assembleSymmMatrix_apply_eq j _ _ p.2.2 r c
    rw [hentry]
    cases (splitIndexEquiv j).symm r with
    | inl _ =>
      cases (splitIndexEquiv j).symm c with
      | inl _ => exact hω
      | inr l => exact (measurable_pi_apply l).comp ((WithLp.measurable_ofLp 2 _).comp hξ)
    | inr k =>
      cases (splitIndexEquiv j).symm c with
      | inl _ => exact (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp hξ)
      | inr l => exact (measurable_pi_apply l).comp ((measurable_pi_apply k).comp hS_neg)

end Measurability

section CoordinateEquivalences

/-- Measurable equivalence splitting $\mu \in \mathbb{R}^{q+1}$ into its $j$-th coordinate
$\mu_j$ and complementary subvector $\mu_{-j} \in \mathbb{R}^q$. -/
def coordSplitEquiv {q : ℕ} (j : Fin (q + 1)) :
    EuclideanSpace ℝ (Fin (q + 1)) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin q) where
  toFun μ := (coordJ j μ, coordsNegJ j μ)
  invFun p := insertCoordJ j p.1 p.2
  left_inv μ := insertCoordJ_coordJ_coordsNegJ j μ
  right_inv p := Prod.ext (coordJ_insertCoordJ j p.1 p.2) (coordsNegJ_insertCoordJ j p.1 p.2)
  measurable_toFun := (measurable_coordJ j).prodMk (measurable_coordsNegJ j)
  measurable_invFun := by
    refine (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval fun i ↦ ?_)
    have heval : (fun p : ℝ × EuclideanSpace ℝ (Fin q) ↦ (insertCoordJ j p.1 p.2).ofLp i) =
        fun p ↦ Sum.elim (fun _ : Fin 1 ↦ p.1) (fun k : Fin q ↦ p.2 k)
          ((splitIndexEquiv j).symm i) :=
      funext fun p ↦ insertCoordJ_apply_eq j p.1 p.2 i
    rw [heval]
    cases (splitIndexEquiv j).symm i with
    | inl _ => exact measurable_fst
    | inr k =>
      exact (measurable_pi_apply k).comp ((WithLp.measurable_ofLp 2 _).comp measurable_snd)

@[simp]
theorem coordSplitEquiv_apply {q : ℕ} (j : Fin (q + 1)) (μ : EuclideanSpace ℝ (Fin (q + 1))) :
    coordSplitEquiv j μ = (coordJ j μ, coordsNegJ j μ) := by
  unfold coordSplitEquiv
  rfl

@[simp]
theorem coordSplitEquiv_symm_apply {q : ℕ} (j : Fin (q + 1))
    (p : ℝ × EuclideanSpace ℝ (Fin q)) :
    (coordSplitEquiv j).symm p = insertCoordJ j p.1 p.2 := by
  unfold coordSplitEquiv
  rfl

/-- `coordSplitEquiv j` preserves Lebesgue measure on `EuclideanSpace ℝ (Fin (q + 1))`. -/
theorem measurePreserving_coordSplitEquiv {q : ℕ} (j : Fin (q + 1)) :
    MeasurePreserving (coordSplitEquiv j) volume (volume.prod volume) := by
  have h1 := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin (q + 1))
  have h2 := (volume_measurePreserving_piCongrLeft (fun _ : Fin (q + 1) ↦ ℝ)
    (splitIndexEquiv j)).symm
  have h3 := measurePreserving_sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin q ↦ (volume : Measure ℝ))
  have h4 := (volume_preserving_funUnique (Fin 1) ℝ).prod (PiLp.volume_preserving_toLp (Fin q))
  have hcomp :
      ⇑(coordSplitEquiv j) =
        (Prod.map (MeasurableEquiv.funUnique (Fin 1) ℝ) (MeasurableEquiv.toLp 2 (Fin q → ℝ))) ∘
          (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 1 ⊕ Fin q ↦ ℝ)) ∘
            (MeasurableEquiv.piCongrLeft (fun _ : Fin (q + 1) ↦ ℝ) (splitIndexEquiv j)).symm ∘
              (MeasurableEquiv.toLp 2 (Fin (q + 1) → ℝ)).symm := by
    funext μ
    refine Prod.ext ?_ ?_
    · simp [coordJ_apply, MeasurableEquiv.funUnique, MeasurableEquiv.sumPiEquivProdPi,
        MeasurableEquiv.piCongrLeft]
    · ext k
      simp [MeasurableEquiv.sumPiEquivProdPi, MeasurableEquiv.piCongrLeft]
  rw [hcomp]
  exact h4.comp (h3.comp (h2.comp h1))

private lemma columnLastPerm_succAbove_ne_last {q : ℕ} (j : Fin (q + 1)) (k : Fin q) :
    Matrix.columnLastPerm j (j.succAbove k) ≠ Fin.last q := by
  intro hlast
  have hne : j.succAbove k ≠ j := Fin.succAbove_ne j k
  exact hne ((Matrix.columnLastPerm j).injective
    (hlast.trans (Matrix.columnLastPerm_apply_self j).symm))

private lemma finSuccEquiv'_columnLastPerm_castSucc_isSome {q : ℕ} (j : Fin (q + 1))
    (i : Fin q) :
    (finSuccEquiv' j (Matrix.columnLastPerm j i.castSucc)).isSome = true := by
  rw [Option.isSome_iff_ne_none]
  intro hnone
  have heq := finSuccEquiv'_eq_none.mp hnone
  have hne : i.castSucc ≠ Fin.last q := (Fin.castSucc_lt_last i).ne
  exact hne ((Matrix.columnLastPerm j).injective
    (heq.symm.trans (Matrix.columnLastPerm_apply_last j).symm))

private def schurRowPerm {q : ℕ} (j : Fin (q + 1)) : Equiv.Perm (Fin q) where
  toFun k := Fin.castPred (Matrix.columnLastPerm j (j.succAbove k))
    (columnLastPerm_succAbove_ne_last j k)
  invFun i := (finSuccEquiv' j (Matrix.columnLastPerm j i.castSucc)).get
    (finSuccEquiv'_columnLastPerm_castSucc_isSome j i)
  left_inv k := by
    dsimp only
    have hcast :
        (Fin.castPred (Matrix.columnLastPerm j (j.succAbove k))
            (columnLastPerm_succAbove_ne_last j k)).castSucc =
          Matrix.columnLastPerm j (j.succAbove k) :=
      Fin.castSucc_castPred _ _
    have happly :
        Matrix.columnLastPerm j
            (Fin.castPred (Matrix.columnLastPerm j (j.succAbove k))
              (columnLastPerm_succAbove_ne_last j k)).castSucc =
          j.succAbove k := by
      rw [hcast, Matrix.columnLastPerm_apply_apply]
    simp only [happly, finSuccEquiv'_succAbove, Option.get_some]
  right_inv i := by
    dsimp only
    set k := (finSuccEquiv' j (Matrix.columnLastPerm j i.castSucc)).get
      (finSuccEquiv'_columnLastPerm_castSucc_isSome j i)
    have hsome : finSuccEquiv' j (Matrix.columnLastPerm j i.castSucc) = some k :=
      (Option.some_get _).symm
    have heq : Matrix.columnLastPerm j i.castSucc = j.succAbove k :=
      finSuccEquiv'_eq_some.mp hsome
    have hback : Matrix.columnLastPerm j (j.succAbove k) = i.castSucc := by
      rw [← heq, Matrix.columnLastPerm_apply_apply]
    simp only [hback, Fin.castPred_castSucc]

private lemma columnLastPerm_castSucc_schurRowPerm {q : ℕ} (j : Fin (q + 1)) (k : Fin q) :
    Matrix.columnLastPerm j (schurRowPerm j k).castSucc = j.succAbove k := by
  have h : schurRowPerm j k = Fin.castPred (Matrix.columnLastPerm j (j.succAbove k))
      (columnLastPerm_succAbove_ne_last j k) := rfl
  rw [h, Fin.castSucc_castPred, Matrix.columnLastPerm_apply_apply]

private lemma submatrix_inv_equiv_all {n : Type*} [Fintype n] [DecidableEq n]
    (e : n ≃ n) (M : Matrix n n ℝ) :
    (M⁻¹).submatrix e e = (M.submatrix e e)⁻¹ := by
  by_cases hM : IsUnit M.det
  · have hright : (M.submatrix e e) * ((M⁻¹).submatrix e e) = 1 := by
      ext a b
      simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
      rw [Equiv.sum_comp e fun i ↦ M (e a) i * M⁻¹ i (e b)]
      have hmul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hM
      have hab := congr_fun (congr_fun hmul (e a)) (e b)
      simpa [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hab
    have hdet_sub : IsUnit (M.submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self]; exact hM
    exact (Matrix.inv_eq_right_inv hright).symm
  · have hdet_sub : ¬ IsUnit (M.submatrix e e).det := by
      rw [Matrix.det_submatrix_equiv_self]; exact hM
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hM,
      Matrix.nonsing_inv_apply_not_isUnit _ hdet_sub]
    ext a b; rfl

/-- Measurable equivalence splitting a symmetric `(q + 1) × (q + 1)` matrix `S` into
`(blockSymmSubmatrix j S, (blockXi j S, schurScalar j S))`. -/
def blockSymmSchurEquiv {q : ℕ} (j : Fin (q + 1)) :
    selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) ×
        (EuclideanSpace ℝ (Fin q) × ℝ) :=
  (TauCeti.columnSchurDisintegrationEquiv j).trans <|
    (TauCeti.symmetricPermCongruence (schurRowPerm j)).toHomeomorph.toMeasurableEquiv.prodCongr
      (((MeasurableEquiv.piCongrLeft (fun _ : Fin q ↦ ℝ) (schurRowPerm j).symm).trans
        (MeasurableEquiv.toLp 2 (Fin q → ℝ))).prodCongr (MeasurableEquiv.refl ℝ))

@[simp]
theorem blockSymmSchurEquiv_apply_fst {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    (blockSymmSchurEquiv j S).1 = blockSymmSubmatrix j S := by
  ext k l
  simp only [blockSymmSchurEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, MeasurableEquiv.coe_toEquiv, Prod.map_fst,
    Homeomorph.toMeasurableEquiv_coe, ContinuousLinearEquiv.coe_toHomeomorph,
    TauCeti.coe_symmetricPermCongruence_apply, Matrix.submatrix_apply,
    TauCeti.columnSchurDisintegrationEquiv_apply_fst_coe, columnLastPerm_castSucc_schurRowPerm,
    coe_blockSymmSubmatrix, blockSubmatrix_apply]

@[simp]
theorem blockSymmSchurEquiv_apply_snd_fst {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    (blockSymmSchurEquiv j S).2.1 =
      blockXi j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
  ext k
  simp only [blockSymmSchurEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, MeasurableEquiv.coe_toEquiv, Prod.map_snd,
    Prod.map_fst, MeasurableEquiv.toLp_apply, PiLp.toLp_apply]
  have hpi := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin q ↦ ℝ)
    (schurRowPerm j).symm ((TauCeti.columnSchurDisintegrationEquiv j S).2.1)
    (schurRowPerm j k)
  simp only [Equiv.symm_apply_apply] at hpi
  rw [hpi, TauCeti.columnSchurDisintegrationEquiv_apply_snd_fst,
    columnLastPerm_castSucc_schurRowPerm, blockXi_def, PiLp.toLp_apply]

@[simp]
theorem blockSymmSchurEquiv_apply_snd_snd {q : ℕ} (j : Fin (q + 1))
    (S : selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
    (blockSymmSchurEquiv j S).2.2 =
      schurScalar j (S : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) := by
  let S_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ := S
  let σ := schurRowPerm j
  let A₁₁ : Matrix (Fin q) (Fin q) ℝ :=
    (TauCeti.columnSchurDisintegrationEquiv j S).1
  let u : Fin q → ℝ := (TauCeti.columnSchurDisintegrationEquiv j S).2.1
  have hA₁₁ : A₁₁ = (blockSubmatrix j S_mat).submatrix σ.symm σ.symm := by
    ext i l
    simp only [A₁₁, TauCeti.columnSchurDisintegrationEquiv_apply_fst_coe,
      Matrix.submatrix_apply, blockSubmatrix_apply]
    rw [← columnLastPerm_castSucc_schurRowPerm j (σ.symm i),
      ← columnLastPerm_castSucc_schurRowPerm j (σ.symm l),
      σ.apply_symm_apply, σ.apply_symm_apply]
  have hu : u = fun i ↦ blockXi j S_mat (σ.symm i) := by
    funext i
    simp only [u, TauCeti.columnSchurDisintegrationEquiv_apply_snd_fst, blockXi_apply]
    rw [← columnLastPerm_castSucc_schurRowPerm j (σ.symm i), σ.apply_symm_apply]
  have hquad : u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) =
      ⟪blockXi j S_mat, (blockSubmatrix j S_mat)⁻¹.toEuclideanLin (blockXi j S_mat)⟫ := by
    rw [hA₁₁, ← submatrix_inv_equiv_all σ.symm (blockSubmatrix j S_mat), hu]
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Matrix.toLpLin_apply, Matrix.mulVec,
      Matrix.submatrix_apply]
    rw [Equiv.sum_comp σ.symm (fun k ↦ (blockXi j S_mat).ofLp k *
      ∑ x, (blockSubmatrix j S_mat)⁻¹ k (σ.symm x) * (blockXi j S_mat).ofLp (σ.symm x))]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
    congr 1
    exact Equiv.sum_comp σ.symm (fun l ↦
      (blockSubmatrix j S_mat)⁻¹ k l * (blockXi j S_mat).ofLp l)
  simp only [blockSymmSchurEquiv, MeasurableEquiv.trans_apply, MeasurableEquiv.prodCongr,
    MeasurableEquiv.coe_mk, Equiv.prodCongr_apply, MeasurableEquiv.coe_toEquiv, Prod.map_snd,
    MeasurableEquiv.refl_apply]
  rw [TauCeti.columnSchurDisintegrationEquiv_apply_snd_snd, Matrix.schurComplementScalar_def,
    schurScalar_def, blockOmega_apply]
  change S_mat j j - u ⬝ᵥ (A₁₁⁻¹ *ᵥ u) = _
  rw [hquad]

/-- `blockSymmSchurEquiv j` preserves `TauCeti.symmetricLebesgue (q + 1)` onto
`(symmetricLebesgue q).prod (volume.prod volume)`. -/
theorem measurePreserving_blockSymmSchurEquiv {q : ℕ} (j : Fin (q + 1)) :
    MeasurePreserving (blockSymmSchurEquiv j) (symmetricLebesgue (q + 1))
      ((symmetricLebesgue q).prod (volume.prod volume)) := by
  have hdis := TauCeti.measurePreserving_columnSchurDisintegrationEquiv j
  have hperm : MeasurePreserving
      ((TauCeti.symmetricPermCongruence (schurRowPerm j)).toHomeomorph.toMeasurableEquiv)
      (symmetricLebesgue q) (symmetricLebesgue q) :=
    TauCeti.measurePreserving_symmetricPermCongruence (schurRowPerm j)
  have hvec : MeasurePreserving
      ((MeasurableEquiv.piCongrLeft (fun _ : Fin q ↦ ℝ) (schurRowPerm j).symm).trans
        (MeasurableEquiv.toLp 2 (Fin q → ℝ)))
      volume volume :=
    (PiLp.volume_preserving_toLp (Fin q)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin q ↦ ℝ) (schurRowPerm j).symm)
  have hpost : MeasurePreserving
      ((TauCeti.symmetricPermCongruence (schurRowPerm j)).toHomeomorph.toMeasurableEquiv.prodCongr
        (((MeasurableEquiv.piCongrLeft (fun _ : Fin q ↦ ℝ) (schurRowPerm j).symm).trans
          (MeasurableEquiv.toLp 2 (Fin q → ℝ))).prodCongr (MeasurableEquiv.refl ℝ)))
      ((symmetricLebesgue q).prod (volume.prod volume))
      ((symmetricLebesgue q).prod (volume.prod volume)) :=
    hperm.prod (hvec.prod (MeasurePreserving.id volume))
  exact hpost.comp hdis

end CoordinateEquivalences

section PushforwardJacobian

/-- The determinant of `M.toEuclideanLin` on `EuclideanSpace ℝ (Fin q)` equals `M.det`. -/
theorem det_toEuclideanLin {q : ℕ} (M : Matrix (Fin q) (Fin q) ℝ) :
    LinearMap.det M.toEuclideanLin = M.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal,
    LinearMap.det_toLin (EuclideanSpace.basisFun (Fin q) ℝ).toBasis M]

/-- Pushing forward Lebesgue measure on `EuclideanSpace ℝ (Fin q)` by `S_neg.toEuclideanLin`
for invertible `S_neg` scales `volume` by `ENNReal.ofReal |(S_neg.det)⁻¹|`. -/
theorem map_toEuclideanLin_volume {q : ℕ} {S_neg : Matrix (Fin q) (Fin q) ℝ}
    (hS : S_neg.PosDef) :
    (volume : Measure (EuclideanSpace ℝ (Fin q))).map S_neg.toEuclideanLin =
      ENNReal.ofReal |(S_neg.det)⁻¹| • volume := by
  have hdet : LinearMap.det S_neg.toEuclideanLin ≠ 0 := by
    rw [det_toEuclideanLin]
    exact hS.det_pos.ne'
  simpa [det_toEuclideanLin] using
    MeasureTheory.Measure.map_linearMap_addHaar_eq_smul_addHaar
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin q)))) hdet

private lemma lintegral_toEuclideanLin_volume {q : ℕ} {S_neg : Matrix (Fin q) (Fin q) ℝ}
    (hS : S_neg.PosDef) {f : EuclideanSpace ℝ (Fin q) → ℝ≥0∞} (hf : Measurable f) :
    ENNReal.ofReal |S_neg.det| * ∫⁻ β, f (S_neg.toEuclideanLin β) ∂volume =
      ∫⁻ ξ, f ξ ∂volume := by
  have hlin_meas : Measurable S_neg.toEuclideanLin :=
    (LinearMap.continuous_of_finiteDimensional S_neg.toEuclideanLin).measurable
  have hmap : ∫⁻ β, f (S_neg.toEuclideanLin β) ∂volume =
      ENNReal.ofReal |(S_neg.det)⁻¹| * ∫⁻ ξ, f ξ ∂volume := by
    rw [← lintegral_map hf hlin_meas, map_toEuclideanLin_volume hS, lintegral_smul_measure,
      smul_eq_mul]
  rw [hmap, ← mul_assoc, ← ENNReal.ofReal_mul (abs_nonneg _), ← abs_mul,
    mul_inv_cancel₀ hS.det_pos.ne', abs_one, ENNReal.ofReal_one, one_mul]

private lemma fullSchurEquiv_blockReparamInv {q : ℕ} (j : Fin (q + 1))
    (α σ : ℝ) (β μ_neg : EuclideanSpace ℝ (Fin q))
    {S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)}
    (hS : (S_neg : Matrix (Fin q) (Fin q) ℝ).PosDef) :
    let S_mat : Matrix (Fin q) (Fin q) ℝ := S_neg
    ((coordSplitEquiv j).prodCongr (blockSymmSchurEquiv j))
        (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))) =
      ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ))) := by
  intro S_mat
  have hD_inv : S_mat⁻¹ * S_mat = 1 := Matrix.nonsing_inv_mul S_mat hS.det_pos.ne'.isUnit
  have hlin_inv : S_mat⁻¹.toEuclideanLin (S_mat.toEuclideanLin β) = β := by
    ext i
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have h1 : ∑ x : Fin q, S_mat⁻¹ i x * ∑ x_1 : Fin q, S_mat x x_1 * β.ofLp x_1 =
        ∑ x_1 : Fin q, (∑ x : Fin q, S_mat⁻¹ i x * S_mat x x_1) * β.ofLp x_1 := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x_1 _ ↦ by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (mul_assoc _ _ _).symm
    rw [h1]
    have hrow : ∀ x_1 : Fin q,
        (∑ x : Fin q, S_mat⁻¹ i x * S_mat x x_1) = (1 : Matrix (Fin q) (Fin q) ℝ) i x_1 :=
      fun x_1 ↦ congr_fun (congr_fun hD_inv i) x_1
    simp_rw [hrow, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  rw [blockReparamInv_def]
  simp only [MeasurableEquiv.prodCongr, MeasurableEquiv.coe_mk, Equiv.prodCongr_apply,
    MeasurableEquiv.coe_toEquiv, Prod.map_apply]
  refine Prod.ext ?_ ?_
  · rw [coordSplitEquiv_apply, coordJ_insertCoordJ, coordsNegJ_insertCoordJ]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [blockSymmSchurEquiv_apply_fst, blockSymmSubmatrix_assembleSymmMatrix]
    · rw [blockSymmSchurEquiv_apply_snd_fst, blockXi_assembleSymmMatrix]
    · rw [blockSymmSchurEquiv_apply_snd_snd, schurScalar_def, blockOmega_assembleSymmMatrix,
        blockXi_assembleSymmMatrix, ← coe_blockSymmSubmatrix,
        blockSymmSubmatrix_assembleSymmMatrix]
      change σ + ⟪β, S_mat.toEuclideanLin β⟫ -
          ⟪S_mat.toEuclideanLin β, S_mat⁻¹.toEuclideanLin (S_mat.toEuclideanLin β)⟫ = σ
      rw [hlin_inv, real_inner_comm]
      ring

private lemma not_posDef_blockSymmSchurEquiv_symm {q : ℕ} (j : Fin (q + 1))
    {S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)}
    (hnot : ¬ (S_neg : Matrix (Fin q) (Fin q) ℝ).PosDef)
    (ξ : EuclideanSpace ℝ (Fin q)) (σ : ℝ) :
    ¬ (((blockSymmSchurEquiv j).symm (S_neg, (ξ, σ)) :
        selfAdjoint.submodule ℝ (Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ)) :
      Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef := by
  intro hpos
  have hsub := posDef_blockSubmatrix j hpos
  have hfst : blockSymmSubmatrix j ((blockSymmSchurEquiv j).symm (S_neg, (ξ, σ))) = S_neg := by
    rw [← blockSymmSchurEquiv_apply_fst j, MeasurableEquiv.apply_symm_apply]
  rw [← coe_blockSymmSubmatrix j, hfst] at hsub
  exact hnot hsub

/-- **Block pushforward of the decoupled NIW prior** (Section 3, Eq. 5–7):
pushing forward `(conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
(marginalNIWPriorMeasure j μ₀ τ m Λ)` along `blockReparamInv j` yields
`normalInverseWishartMeasure μ₀ τ m Λ`. -/
theorem map_blockReparamInv_prior_eq_niw {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ((conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
        (marginalNIWPriorMeasure j μ₀ τ m Λ)).map (blockReparamInv j) =
      normalInverseWishartMeasure μ₀ τ m Λ := by
  let Φ :
      JointParam q ≃ᵐ
        (ℝ × EuclideanSpace ℝ (Fin q)) ×
          (selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) ×
            (EuclideanSpace ℝ (Fin q) × ℝ)) :=
    (coordSplitEquiv j).prodCongr (blockSymmSchurEquiv j)
  have hΦ_mp : MeasurePreserving Φ
      ((volume : Measure (EuclideanSpace ℝ (Fin (q + 1)))).prod (symmetricLebesgue (q + 1)))
      ((volume.prod volume).prod ((symmetricLebesgue q).prod (volume.prod volume))) :=
    (measurePreserving_coordSplitEquiv j).prod (measurePreserving_blockSymmSchurEquiv j)
  have hm_q1 : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have hmap_eq :
      (((conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
          (marginalNIWPriorMeasure j μ₀ τ m Λ)).map (blockReparamInv j)).map Φ =
        (normalInverseWishartMeasure μ₀ τ m Λ).map Φ := by
    ext A hA
    have : IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) :=
      isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
    have : IsProbabilityMeasure (marginalNIWPriorMeasure j μ₀ τ m Λ) :=
      isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
    rw [Measure.map_apply Φ.measurable hA,
      Measure.map_apply (measurable_blockReparamInv j) (Φ.measurable hA),
      Measure.map_apply Φ.measurable hA,
      normalInverseWishartMeasure_eq_withDensity μ₀ hτ hm_q1 hΛ,
      withDensity_apply _ (Φ.measurable hA), ← lintegral_indicator (Φ.measurable hA)]
    have h_rhs :
        (∫⁻ θ, (Φ ⁻¹' A).indicator (normalInverseWishartPDF μ₀ τ m Λ) θ
          ∂(volume.prod (symmetricLebesgue (q + 1)))) =
          ∫⁻ y, normalInverseWishartPDF μ₀ τ m Λ (Φ.symm y) * A.indicator 1 y
            ∂((volume.prod volume).prod ((symmetricLebesgue q).prod (volume.prod volume))) := by
      have hind :
          (Φ ⁻¹' A).indicator (normalInverseWishartPDF μ₀ τ m Λ) =
            (fun y ↦ normalInverseWishartPDF μ₀ τ m Λ (Φ.symm y) * A.indicator 1 y) ∘ Φ := by
        funext θ
        by_cases hθ : Φ θ ∈ A
        · have hθ' : θ ∈ Φ ⁻¹' A := hθ
          simp [indicator_of_mem hθ, indicator_of_mem hθ']
        · have hθ' : θ ∉ Φ ⁻¹' A := hθ
          simp [indicator_of_notMem hθ, indicator_of_notMem hθ']
      rw [hind, ← hΦ_mp.lintegral_comp]
      · rfl
      · exact ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp Φ.symm.measurable).mul
          (measurable_const.indicator hA)
    rw [h_rhs,
      conditionalRegressionPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ,
      marginalNIWPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ]
    let μ_reg := (volume.prod (volume.prod volume)).withDensity
      (fun θ_j ↦ ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j))
    let μ_marg := (volume.prod (symmetricLebesgue q)).withDensity
      (fun θ_neg ↦ ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg))
    have : SigmaFinite μ_reg := by
      have : μ_reg = conditionalRegressionPriorMeasure j μ₀ τ m Λ :=
        (conditionalRegressionPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ).symm
      rw [this]; infer_instance
    have : SigmaFinite μ_marg := by
      have : μ_marg = marginalNIWPriorMeasure j μ₀ τ m Λ :=
        (marginalNIWPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ).symm
      rw [this]; infer_instance
    have h_ind_meas : Measurable fun p : RegressionParam q × MarginalParam q ↦
        (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator
          (1 : RegressionParam q × MarginalParam q → ℝ≥0∞) p :=
      measurable_const.indicator ((measurable_blockReparamInv j) (Φ.measurable hA))
    have h_lhs_measure :
        (μ_reg.prod μ_marg) (blockReparamInv j ⁻¹' (Φ ⁻¹' A)) =
          ∫⁻ p, (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 p ∂(μ_reg.prod μ_marg) := by
      symm
      rw [lintegral_indicator ((measurable_blockReparamInv j) (Φ.measurable hA))]
      simp only [Pi.one_apply, setLIntegral_const, one_mul]
    change (μ_reg.prod μ_marg) (blockReparamInv j ⁻¹' (Φ ⁻¹' A)) = _
    rw [h_lhs_measure, lintegral_prod_symm _ h_ind_meas.aemeasurable]
    have h_reg_int : ∀ θ_neg : MarginalParam q,
        (∫⁻ θ_j : RegressionParam q,
            (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (θ_j, θ_neg) ∂μ_reg) =
          ∫⁻ θ_j : RegressionParam q,
            ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
              (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (θ_j, θ_neg)
            ∂(volume.prod (volume.prod volume)) := fun θ_neg ↦ by
      dsimp only [μ_reg]
      have h_slice : Measurable fun θ_j : RegressionParam q ↦
          (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator
            (1 : RegressionParam q × MarginalParam q → ℝ≥0∞) (θ_j, θ_neg) :=
        h_ind_meas.comp measurable_prodMk_right
      exact lintegral_withDensity_eq_lintegral_mul₀
        (measurable_conditionalRegressionPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal.aemeasurable
        h_slice.aemeasurable
    simp_rw [h_reg_int]
    dsimp only [μ_marg]
    have h_marg_int_meas : Measurable fun θ_neg : MarginalParam q ↦
        ∫⁻ θ_j : RegressionParam q,
          ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
            (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (θ_j, θ_neg)
          ∂(volume.prod (volume.prod volume)) := by
      have h_unc : Measurable fun p : MarginalParam q × RegressionParam q ↦
          ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ p.2) *
            (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (p.2, p.1) :=
        ((measurable_conditionalRegressionPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal.comp
          measurable_snd).mul (h_ind_meas.comp measurable_swap)
      exact h_unc.lintegral_prod_right'
    rw [lintegral_withDensity_eq_lintegral_mul₀
      (measurable_marginalNIWPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal.aemeasurable
      h_marg_int_meas.aemeasurable]
    simp only [Pi.mul_apply]
    have h_lhs_rewrite :
        (∫⁻ θ_neg : MarginalParam q,
            ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg) *
              ∫⁻ θ_j : RegressionParam q,
                ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
                  (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (θ_j, θ_neg)
                ∂(volume.prod (volume.prod volume))
            ∂(volume.prod (symmetricLebesgue q))) =
          ∫⁻ θ_neg : MarginalParam q,
            ∫⁻ θ_j : RegressionParam q,
              normalInverseWishartPDF μ₀ τ m Λ (blockReparamInv j (θ_j, θ_neg)) *
                ENNReal.ofReal |(θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).det| *
                A.indicator 1 (Φ (blockReparamInv j (θ_j, θ_neg)))
            ∂(volume.prod (volume.prod volume))
            ∂(volume.prod (symmetricLebesgue q)) := by
      refine lintegral_congr fun θ_neg ↦ ?_
      have h_slice_meas : Measurable fun θ_j : RegressionParam q ↦
          ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
            (blockReparamInv j ⁻¹' (Φ ⁻¹' A)).indicator 1 (θ_j, θ_neg) :=
        (measurable_conditionalRegressionPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal.mul
          (h_ind_meas.comp measurable_prodMk_right)
      rw [← lintegral_const_mul _ h_slice_meas]
      refine lintegral_congr fun θ_j ↦ ?_
      rw [← mul_assoc,
        ← ENNReal.ofReal_mul (marginalNIWPriorPDFReal_nonneg j μ₀ τ m Λ θ_neg),
        mul_comm (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg),
        ← niw_pdf_block_factorization j μ₀ τ m Λ θ_j θ_neg,
        ENNReal.ofReal_mul (normalInverseWishartPDFReal_nonneg _ _ _ _ _),
        ← normalInverseWishartPDF_def]
      congr 1
    have h_rhs_rewrite :
        (∫⁻ y, normalInverseWishartPDF μ₀ τ m Λ (Φ.symm y) * A.indicator 1 y
            ∂((volume.prod volume).prod ((symmetricLebesgue q).prod (volume.prod volume)))) =
          ∫⁻ θ_neg : MarginalParam q,
            ∫⁻ p : ℝ × (EuclideanSpace ℝ (Fin q) × ℝ),
              normalInverseWishartPDF μ₀ τ m Λ
                  (Φ.symm ((p.1, θ_neg.1), (θ_neg.2, p.2))) *
                A.indicator 1 ((p.1, θ_neg.1), (θ_neg.2, p.2))
            ∂(volume.prod (volume.prod volume))
            ∂(volume.prod (symmetricLebesgue q)) := by
      let rearrange :
          ((ℝ × EuclideanSpace ℝ (Fin q)) ×
            (selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ) ×
              (EuclideanSpace ℝ (Fin q) × ℝ))) ≃ᵐ
            MarginalParam q × (ℝ × (EuclideanSpace ℝ (Fin q) × ℝ)) :=
        { toFun y := ((y.1.2, y.2.1), (y.1.1, y.2.2))
          invFun z := ((z.2.1, z.1.1), (z.1.2, z.2.2))
          left_inv _ := rfl
          right_inv _ := rfl
          measurable_toFun :=
            ((measurable_snd.comp measurable_fst).prodMk
              (measurable_fst.comp measurable_snd)).prodMk
            ((measurable_fst.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd))
          measurable_invFun :=
            ((measurable_fst.comp measurable_snd).prodMk
              (measurable_fst.comp measurable_fst)).prodMk
            ((measurable_snd.comp measurable_fst).prodMk (measurable_snd.comp measurable_snd)) }
      have hr_mp : MeasurePreserving rearrange
          ((volume.prod volume).prod ((symmetricLebesgue q).prod (volume.prod volume)))
          ((volume.prod (symmetricLebesgue q)).prod (volume.prod (volume.prod volume))) := by
        refine ⟨rearrange.measurable, ?_⟩
        ext B hB
        rw [Measure.map_apply rearrange.measurable hB]
        let Z := MarginalParam q × (ℝ × (EuclideanSpace ℝ (Fin q) × ℝ))
        let f_ind : Z → ℝ≥0∞ := B.indicator (fun _ ↦ (1 : ℝ≥0∞))
        have hf : Measurable f_ind := measurable_const.indicator hB
        have hf' : Measurable (f_ind ∘ rearrange) := hf.comp rearrange.measurable
        have h_ind_eq :
            (rearrange ⁻¹' B).indicator (fun _ ↦ (1 : ℝ≥0∞)) = f_ind ∘ rearrange :=
          funext fun y ↦ by by_cases hy : rearrange y ∈ B <;> simp [f_ind, hy]
        rw [← one_mul (((volume.prod (symmetricLebesgue q)).prod
            (volume.prod (volume.prod volume))) B),
          ← one_mul (((volume.prod volume).prod
            ((symmetricLebesgue q).prod (volume.prod volume))) (rearrange ⁻¹' B)),
          ← setLIntegral_const B 1, ← setLIntegral_const (rearrange ⁻¹' B) 1,
          ← lintegral_indicator hB, ← lintegral_indicator (rearrange.measurable hB),
          h_ind_eq, lintegral_prod _ hf'.aemeasurable, lintegral_prod _ hf.aemeasurable,
          lintegral_prod _ hf'.lintegral_prod_right'.aemeasurable,
          lintegral_prod _ hf.lintegral_prod_right'.aemeasurable,
          lintegral_lintegral_swap hf'.lintegral_prod_right'.aemeasurable]
        refine lintegral_congr fun μ_neg ↦ ?_
        have h_in_L : ∀ μ_j : ℝ,
            (∫⁻ q', (f_ind ∘ rearrange) ((μ_j, μ_neg), q')
              ∂((symmetricLebesgue q).prod (volume.prod volume))) =
              ∫⁻ S_neg, ∫⁻ r', f_ind ((μ_neg, S_neg), (μ_j, r'))
                ∂(volume.prod volume) ∂symmetricLebesgue q := fun μ_j ↦
          lintegral_prod _ (hf'.comp measurable_prodMk_left).aemeasurable
        have h_in_R : ∀ S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ),
            (∫⁻ r, f_ind ((μ_neg, S_neg), r) ∂(volume.prod (volume.prod volume))) =
              ∫⁻ μ_j, ∫⁻ r', f_ind ((μ_neg, S_neg), (μ_j, r'))
                ∂(volume.prod volume) ∂volume := fun S_neg ↦
          lintegral_prod _ (hf.comp measurable_prodMk_left).aemeasurable
        simp_rw [h_in_L, h_in_R]
        have hsw2 : AEMeasurable (Function.uncurry fun (μ_j : ℝ)
            (S_neg : selfAdjoint.submodule ℝ (Matrix (Fin q) (Fin q) ℝ)) ↦
              ∫⁻ r' : EuclideanSpace ℝ (Fin q) × ℝ, f_ind ((μ_neg, S_neg), (μ_j, r'))
                ∂(volume.prod volume)) (volume.prod (symmetricLebesgue q)) :=
          (hf.comp ((measurable_const.prodMk (measurable_snd.comp measurable_fst)).prodMk
            ((measurable_fst.comp measurable_fst).prodMk
              measurable_snd))).lintegral_prod_right'.aemeasurable
        exact lintegral_lintegral_swap hsw2
      have h_int_rearr :
          (∫⁻ y, normalInverseWishartPDF μ₀ τ m Λ (Φ.symm y) * A.indicator 1 y
              ∂((volume.prod volume).prod ((symmetricLebesgue q).prod (volume.prod volume)))) =
            ∫⁻ z, normalInverseWishartPDF μ₀ τ m Λ (Φ.symm (rearrange.symm z)) *
                A.indicator 1 (rearrange.symm z)
              ∂((volume.prod (symmetricLebesgue q)).prod (volume.prod (volume.prod volume))) := by
        rw [← hr_mp.lintegral_comp]
        · refine lintegral_congr fun y ↦ ?_
          simp only [MeasurableEquiv.symm_apply_apply]
        · exact ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
              (Φ.symm.measurable.comp rearrange.symm.measurable)).mul
            ((measurable_const.indicator hA).comp rearrange.symm.measurable)
      rw [h_int_rearr, lintegral_prod]
      · rfl
      · exact (((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
            (Φ.symm.measurable.comp rearrange.symm.measurable)).mul
          ((measurable_const.indicator hA).comp rearrange.symm.measurable)).aemeasurable
    rw [h_lhs_rewrite, h_rhs_rewrite]
    refine lintegral_congr fun ⟨μ_neg, S_neg⟩ ↦ ?_
    let S_mat : Matrix (Fin q) (Fin q) ℝ := S_neg
    by_cases hS : S_mat.PosDef
    · have hF_meas : Measurable fun p : ℝ × (EuclideanSpace ℝ (Fin q) × ℝ) ↦
          normalInverseWishartPDF μ₀ τ m Λ (blockReparamInv j (p, (μ_neg, S_neg))) *
            ENNReal.ofReal |S_mat.det| *
            A.indicator 1 (Φ (blockReparamInv j (p, (μ_neg, S_neg)))) :=
        (((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
            ((measurable_blockReparamInv j).comp measurable_prodMk_right)).mul
          measurable_const).mul
          ((measurable_const.indicator hA).comp
            (Φ.measurable.comp ((measurable_blockReparamInv j).comp measurable_prodMk_right)))
      have hG_meas : Measurable fun p : ℝ × (EuclideanSpace ℝ (Fin q) × ℝ) ↦
          normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((p.1, μ_neg), (S_neg, p.2))) *
            A.indicator 1 ((p.1, μ_neg), (S_neg, p.2)) :=
        have hm_y : Measurable fun p : ℝ × (EuclideanSpace ℝ (Fin q) × ℝ) ↦
            ((p.1, μ_neg), (S_neg, p.2)) :=
          (measurable_fst.prodMk measurable_const).prodMk (measurable_const.prodMk measurable_snd)
        ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp (Φ.symm.measurable.comp hm_y)).mul
          ((measurable_const.indicator hA).comp hm_y)
      rw [lintegral_prod _ hF_meas.aemeasurable, lintegral_prod _ hG_meas.aemeasurable]
      have h_swap_L :
          (∫⁻ α, ∫⁻ q' : EuclideanSpace ℝ (Fin q) × ℝ,
              normalInverseWishartPDF μ₀ τ m Λ (blockReparamInv j ((α, q'), (μ_neg, S_neg))) *
                ENNReal.ofReal |S_mat.det| *
                A.indicator 1 (Φ (blockReparamInv j ((α, q'), (μ_neg, S_neg))))
              ∂(volume.prod volume) ∂volume) =
            ∫⁻ σ, ∫⁻ β, ∫⁻ α,
              normalInverseWishartPDF μ₀ τ m Λ
                  (Φ.symm ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
                ENNReal.ofReal |S_mat.det| *
                A.indicator 1 ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
              ∂volume ∂volume ∂volume := by
        have h_in : ∀ α : ℝ,
            (∫⁻ q' : EuclideanSpace ℝ (Fin q) × ℝ,
                normalInverseWishartPDF μ₀ τ m Λ (blockReparamInv j ((α, q'), (μ_neg, S_neg))) *
                  ENNReal.ofReal |S_mat.det| *
                  A.indicator 1 (Φ (blockReparamInv j ((α, q'), (μ_neg, S_neg))))
                ∂(volume.prod volume)) =
              ∫⁻ σ, ∫⁻ β,
                normalInverseWishartPDF μ₀ τ m Λ
                    (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))) *
                  ENNReal.ofReal |S_mat.det| *
                  A.indicator 1 (Φ (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))))
                ∂volume ∂volume := fun α ↦
          lintegral_prod_symm _ (hF_meas.comp measurable_prodMk_left).aemeasurable
        simp_rw [h_in]
        have hm1 : AEMeasurable (Function.uncurry fun α σ : ℝ ↦
            ∫⁻ β : EuclideanSpace ℝ (Fin q),
              normalInverseWishartPDF μ₀ τ m Λ
                  (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))) *
                ENNReal.ofReal |S_mat.det| *
                A.indicator 1 (Φ (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))))
              ∂volume) (volume.prod volume) :=
          (Measurable.lintegral_prod_right' (hF_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).aemeasurable
        rw [lintegral_lintegral_swap hm1]
        refine lintegral_congr fun σ ↦ ?_
        have hm2 : AEMeasurable (Function.uncurry fun (α : ℝ) (β : EuclideanSpace ℝ (Fin q)) ↦
            normalInverseWishartPDF μ₀ τ m Λ
                (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))) *
              ENNReal.ofReal |S_mat.det| *
              A.indicator 1 (Φ (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg)))))
            (volume.prod volume) :=
          (hF_meas.comp
            (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
        rw [lintegral_lintegral_swap hm2]
        refine lintegral_congr fun β ↦ lintegral_congr fun α ↦ ?_
        have hΦeq : Φ (blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg))) =
            ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ))) :=
          fullSchurEquiv_blockReparamInv j α σ β μ_neg hS
        have hinv : blockReparamInv j ((α, (β, σ)), (μ_neg, S_neg)) =
            Φ.symm ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ))) :=
          (Φ.symm_apply_apply _).symm.trans (congr_arg Φ.symm hΦeq)
        rw [hΦeq, hinv]
      have h_swap_R :
          (∫⁻ μ_j, ∫⁻ q' : EuclideanSpace ℝ (Fin q) × ℝ,
              normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, q'))) *
                A.indicator 1 ((μ_j, μ_neg), (S_neg, q'))
              ∂(volume.prod volume) ∂volume) =
            ∫⁻ σ, ∫⁻ ξ, ∫⁻ μ_j,
              normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, (ξ, σ)))) *
                A.indicator 1 ((μ_j, μ_neg), (S_neg, (ξ, σ)))
              ∂volume ∂volume ∂volume := by
        have h_in : ∀ μ_j : ℝ,
            (∫⁻ q' : EuclideanSpace ℝ (Fin q) × ℝ,
                normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, q'))) *
                  A.indicator 1 ((μ_j, μ_neg), (S_neg, q'))
                ∂(volume.prod volume)) =
              ∫⁻ σ, ∫⁻ ξ,
                normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, (ξ, σ)))) *
                  A.indicator 1 ((μ_j, μ_neg), (S_neg, (ξ, σ)))
                ∂volume ∂volume := fun μ_j ↦
          lintegral_prod_symm _ (hG_meas.comp measurable_prodMk_left).aemeasurable
        simp_rw [h_in]
        have hm1 : AEMeasurable (Function.uncurry fun μ_j σ : ℝ ↦
            ∫⁻ ξ : EuclideanSpace ℝ (Fin q),
              normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, (ξ, σ)))) *
                A.indicator 1 ((μ_j, μ_neg), (S_neg, (ξ, σ)))
              ∂volume) (volume.prod volume) :=
          (Measurable.lintegral_prod_right' (hG_meas.comp
            ((measurable_fst.comp measurable_fst).prodMk
              (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).aemeasurable
        rw [lintegral_lintegral_swap hm1]
        refine lintegral_congr fun σ ↦ ?_
        have hm2 : AEMeasurable (Function.uncurry fun (μ_j : ℝ) (ξ : EuclideanSpace ℝ (Fin q)) ↦
            normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, (ξ, σ)))) *
              A.indicator 1 ((μ_j, μ_neg), (S_neg, (ξ, σ))))
            (volume.prod volume) :=
          (hG_meas.comp
            (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))).aemeasurable
        rw [lintegral_lintegral_swap hm2]
      rw [h_swap_L, h_swap_R]
      refine lintegral_congr fun σ ↦ ?_
      have h_inner_trans : ∀ β : EuclideanSpace ℝ (Fin q),
          (∫⁻ α,
              normalInverseWishartPDF μ₀ τ m Λ
                  (Φ.symm ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
                ENNReal.ofReal |S_mat.det| *
                A.indicator 1 ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
              ∂volume) =
            ENNReal.ofReal |S_mat.det| *
              ∫⁻ μ_j,
                normalInverseWishartPDF μ₀ τ m Λ
                    (Φ.symm ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
                  A.indicator 1 ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
                ∂volume := fun β ↦ by
        let k : ℝ → ℝ≥0∞ := fun μ_j ↦
          normalInverseWishartPDF μ₀ τ m Λ
              (Φ.symm ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
            A.indicator 1 ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
        have hk : Measurable k := by
          have hm_y : Measurable fun μ_j : ℝ ↦
              ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ))) :=
            (measurable_id.prodMk measurable_const).prodMk measurable_const
          exact ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
              (Φ.symm.measurable.comp hm_y)).mul ((measurable_const.indicator hA).comp hm_y)
        have htrans : ∫⁻ α : ℝ, k (α + ⟪β, μ_neg⟫) ∂volume = ∫⁻ μ_j : ℝ, k μ_j ∂volume := by
          have hmp := measurePreserving_add_right (volume : Measure ℝ) ⟪β, μ_neg⟫
          exact hmp.lintegral_comp_emb (MeasurableEquiv.addRight ⟪β, μ_neg⟫).measurableEmbedding k
        have hmeas_mul : Measurable fun x : ℝ ↦ k (x + ⟪β, μ_neg⟫) :=
          hk.comp (measurable_id.add_const _)
        have hrew : (fun α : ℝ ↦
            normalInverseWishartPDF μ₀ τ m Λ
                (Φ.symm ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
              ENNReal.ofReal |S_mat.det| *
              A.indicator 1
                ((α + ⟪β, μ_neg⟫, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) =
            fun α : ℝ ↦ ENNReal.ofReal |S_mat.det| * k (α + ⟪β, μ_neg⟫) := by
          funext α; dsimp only [k]; ring
        rw [hrew, lintegral_const_mul _ hmeas_mul, htrans]
      simp_rw [h_inner_trans]
      have h_pull_det :
          (∫⁻ β : EuclideanSpace ℝ (Fin q),
              ENNReal.ofReal |S_mat.det| *
                ∫⁻ μ_j,
                  normalInverseWishartPDF μ₀ τ m Λ
                      (Φ.symm ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
                    A.indicator 1 ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
                  ∂volume
              ∂volume) =
            ENNReal.ofReal |S_mat.det| *
              ∫⁻ β : EuclideanSpace ℝ (Fin q),
                ∫⁻ μ_j,
                  normalInverseWishartPDF μ₀ τ m Λ
                      (Φ.symm ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))) *
                    A.indicator 1 ((μ_j, μ_neg), (S_neg, (S_mat.toEuclideanLin β, σ)))
                  ∂volume
                ∂volume := by
        refine lintegral_const_mul _ ?_
        have h_unc : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦
            normalInverseWishartPDF μ₀ τ m Λ
                (Φ.symm ((p.2, μ_neg), (S_neg, (S_mat.toEuclideanLin p.1, σ)))) *
              A.indicator 1 ((p.2, μ_neg), (S_neg, (S_mat.toEuclideanLin p.1, σ))) := by
          have hm_y : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦
              ((p.2, μ_neg), (S_neg, (S_mat.toEuclideanLin p.1, σ))) := by
            have hlin : Measurable S_mat.toEuclideanLin :=
              (LinearMap.continuous_of_finiteDimensional S_mat.toEuclideanLin).measurable
            exact (measurable_snd.prodMk measurable_const).prodMk
              (measurable_const.prodMk ((hlin.comp measurable_fst).prodMk measurable_const))
          exact ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
              (Φ.symm.measurable.comp hm_y)).mul ((measurable_const.indicator hA).comp hm_y)
        exact h_unc.lintegral_prod_right'
      rw [h_pull_det]
      refine lintegral_toEuclideanLin_volume hS
        (f := fun ξ : EuclideanSpace ℝ (Fin q) ↦ ∫⁻ μ_j : ℝ,
          normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((μ_j, μ_neg), (S_neg, (ξ, σ)))) *
            A.indicator 1 ((μ_j, μ_neg), (S_neg, (ξ, σ))) ∂volume) ?_
      have h_unc : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦
          normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((p.2, μ_neg), (S_neg, (p.1, σ)))) *
            A.indicator 1 ((p.2, μ_neg), (S_neg, (p.1, σ))) := by
        have hm_y : Measurable fun p : EuclideanSpace ℝ (Fin q) × ℝ ↦
            ((p.2, μ_neg), (S_neg, (p.1, σ))) :=
          (measurable_snd.prodMk measurable_const).prodMk
            (measurable_const.prodMk (measurable_fst.prodMk measurable_const))
        exact ((measurable_normalInverseWishartPDF μ₀ τ m Λ).comp
            (Φ.symm.measurable.comp hm_y)).mul ((measurable_const.indicator hA).comp hm_y)
      exact h_unc.lintegral_prod_right'
    · have hL_zero : ∀ θ_j : RegressionParam q,
          normalInverseWishartPDF μ₀ τ m Λ (blockReparamInv j (θ_j, (μ_neg, S_neg))) = 0 := by
        intro θ_j
        have hnot_pos : ¬ ((blockReparamInv j (θ_j, (μ_neg, S_neg))).2 :
            Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef := by
          intro hpos
          have hsub := posDef_blockSubmatrix j hpos
          have hsub_eq :
              blockSubmatrix j ((blockReparamInv j (θ_j, (μ_neg, S_neg))).2 :
                Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) = S_mat := by
            rw [blockReparamInv_def, ← coe_blockSymmSubmatrix,
              blockSymmSubmatrix_assembleSymmMatrix]
          rw [hsub_eq] at hsub
          exact hS hsub
        rw [normalInverseWishartPDF_def,
          normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hnot_pos, ENNReal.ofReal_zero]
      have hR_zero : ∀ p : ℝ × (EuclideanSpace ℝ (Fin q) × ℝ),
          normalInverseWishartPDF μ₀ τ m Λ (Φ.symm ((p.1, μ_neg), (S_neg, p.2))) = 0 := by
        intro ⟨μ_j, ξ, σ⟩
        have hnot_pos := not_posDef_blockSymmSchurEquiv_symm j hS ξ σ
        rw [normalInverseWishartPDF_def,
          normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hnot_pos, ENNReal.ofReal_zero]
      simp_rw [hL_zero, hR_zero, zero_mul]
  calc ((conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
          (marginalNIWPriorMeasure j μ₀ τ m Λ)).map (blockReparamInv j)
      = ((((conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
            (marginalNIWPriorMeasure j μ₀ τ m Λ)).map (blockReparamInv j)).map Φ).map Φ.symm := by
          rw [Measure.map_map Φ.symm.measurable Φ.measurable]
          simp
    _ = ((normalInverseWishartMeasure μ₀ τ m Λ).map Φ).map Φ.symm := by rw [hmap_eq]
    _ = normalInverseWishartMeasure μ₀ τ m Λ := by
          rw [Measure.map_map Φ.symm.measurable Φ.measurable]
          simp

end PushforwardJacobian

section NonInformativeMarginsCorollaries

private lemma marginalNIWPriorPDFReal_of_not_posDef {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef)
    {θ_neg : MarginalParam q} (hS : ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef) :
    ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg) = 0 := by
  have : IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have h1 : (∫⁻ θ_j : RegressionParam q,
      ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j)
      ∂(volume.prod (volume.prod volume))) = 1 := by
    have hm1 : (conditionalRegressionPriorMeasure j μ₀ τ m Λ) Set.univ = 1 := measure_univ
    rw [conditionalRegressionPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hm1
    exact hm1
  have hzero_int : (∫⁻ θ_j : RegressionParam q,
      ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
        ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg)
      ∂(volume.prod (volume.prod volume))) = 0 := by
    have hpt : ∀ θ_j : RegressionParam q,
        ENNReal.ofReal (conditionalRegressionPriorPDFReal j μ₀ τ m Λ θ_j) *
          ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg) = 0 := fun θ_j ↦ by
      rw [← ENNReal.ofReal_mul (conditionalRegressionPriorPDFReal_nonneg j μ₀ τ m Λ θ_j),
        ← niw_pdf_block_factorization j μ₀ τ m Λ θ_j θ_neg]
      have hnot_pos : ¬ ((blockReparamInv j (θ_j, θ_neg)).2 :
          Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ).PosDef := by
        intro hpos
        have hsub := posDef_blockSubmatrix j hpos
        have hsub_eq :
            blockSubmatrix j ((blockReparamInv j (θ_j, θ_neg)).2 :
              Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ) =
              (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ) := by
          rw [blockReparamInv_def, ← coe_blockSymmSubmatrix,
            blockSymmSubmatrix_assembleSymmMatrix]
        rw [hsub_eq] at hsub
        exact hS hsub
      rw [normalInverseWishartPDFReal_of_not_posDef _ _ _ _ hnot_pos, zero_mul,
        ENNReal.ofReal_zero]
    simp_rw [hpt, lintegral_zero]
  rw [lintegral_mul_const _
      (measurable_conditionalRegressionPriorPDFReal j μ₀ τ m Λ).ennreal_ofReal,
    h1, one_mul] at hzero_int
  exact hzero_int

private lemma ae_posDef_marginalNIWPriorMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    ∀ᵐ θ_neg ∂marginalNIWPriorMeasure j μ₀ τ m Λ,
      (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef := by
  rw [ae_iff, marginalNIWPriorMeasure_eq_withDensity j μ₀ hτ hm hΛ]
  have hB : MeasurableSet {θ_neg : MarginalParam q |
      ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef} :=
    (measurableSet_posDefMatrix q).compl.preimage measurable_snd
  rw [withDensity_apply _ hB]
  have hzero : ∫⁻ θ_neg in {θ_neg : MarginalParam q |
      ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef},
      ENNReal.ofReal (marginalNIWPriorPDFReal j μ₀ τ m Λ θ_neg)
      ∂(volume.prod (symmetricLebesgue q)) =
      ∫⁻ _ in {θ_neg : MarginalParam q | ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef},
        (0 : ℝ≥0∞) ∂(volume.prod (symmetricLebesgue q)) := by
    refine setLIntegral_congr_fun hB fun θ_neg hθ ↦ ?_
    exact marginalNIWPriorPDFReal_of_not_posDef j μ₀ hτ hm hΛ hθ
  rw [hzero, lintegral_zero]

/-- **Forward pushforward factorization of the Normal--Inverse-Wishart prior**
(Section 3, Eq. 5–7): pushing forward `normalInverseWishartMeasure μ₀ τ m Λ` along
`blockReparam j` factors as the product `(conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
(marginalNIWPriorMeasure j μ₀ τ m Λ)`. -/
theorem map_blockReparam_normalInverseWishartMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map (blockReparam j) =
      (conditionalRegressionPriorMeasure j μ₀ τ m Λ).prod
        (marginalNIWPriorMeasure j μ₀ τ m Λ) := by
  let μ_reg := conditionalRegressionPriorMeasure j μ₀ τ m Λ
  let μ_marg := marginalNIWPriorMeasure j μ₀ τ m Λ
  have : IsProbabilityMeasure μ_reg :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have : IsProbabilityMeasure μ_marg :=
    isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
  have hae_S : ∀ᵐ θ_neg ∂μ_marg, (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef :=
    ae_posDef_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
  have hae_prod : ∀ᵐ p ∂(μ_reg.prod μ_marg),
      blockReparam j (blockReparamInv j p) = p := by
    rw [ae_iff]
    let B : Set (MarginalParam q) :=
      {θ_neg | ¬ (θ_neg.2 : Matrix (Fin q) (Fin q) ℝ).PosDef}
    have hB_meas : MeasurableSet B :=
      (measurableSet_posDefMatrix q).compl.preimage measurable_snd
    have hB_null : μ_marg B = 0 := ae_iff.mp hae_S
    have hsub : {p : RegressionParam q × MarginalParam q |
        ¬ blockReparam j (blockReparamInv j p) = p} ⊆
        (Set.univ : Set (RegressionParam q)) ×ˢ B := by
      intro p hp
      refine ⟨Set.mem_univ _, fun hS ↦ hp (blockReparam_blockReparamInv j p hS)⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, hB_null, mul_zero]
  rw [← map_blockReparamInv_prior_eq_niw j μ₀ hτ hm hΛ,
    Measure.map_map (measurable_blockReparam j) (measurable_blockReparamInv j)]
  exact (Measure.map_congr hae_prod).trans Measure.map_id

/-- **Conditional regression parameter marginal** of the Normal--Inverse-Wishart prior:
the pushforward of `normalInverseWishartMeasure μ₀ τ m Λ` under `thetaJ j` is
`conditionalRegressionPriorMeasure j μ₀ τ m Λ`. -/
theorem map_thetaJ_normalInverseWishartMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map (thetaJ j) =
      conditionalRegressionPriorMeasure j μ₀ τ m Λ := by
  have : IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (marginalNIWPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
  have hcomp : thetaJ j = Prod.fst ∘ blockReparam j := funext fun θ ↦ by
    rw [Function.comp_apply, blockReparam_def]
  rw [hcomp, ← Measure.map_map measurable_fst (measurable_blockReparam j),
    map_blockReparam_normalInverseWishartMeasure j μ₀ hτ hm hΛ,
    ← Measure.fst, Measure.fst_prod]

/-- **Marginal covariance-mean parameter law** of the Normal--Inverse-Wishart prior:
the pushforward of `normalInverseWishartMeasure μ₀ τ m Λ` under `thetaNegJ j` is
`marginalNIWPriorMeasure j μ₀ τ m Λ` (i.e., $\mathrm{NIW}_q(\mu_{0,-j}, \tau, m - 1,
\Lambda_{-j})$). -/
theorem map_thetaNegJ_normalInverseWishartMeasure {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    (normalInverseWishartMeasure μ₀ τ m Λ).map (thetaNegJ j) =
      marginalNIWPriorMeasure j μ₀ τ m Λ := by
  have : IsProbabilityMeasure (conditionalRegressionPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_conditionalRegressionPriorMeasure j μ₀ hτ hm hΛ
  have : IsProbabilityMeasure (marginalNIWPriorMeasure j μ₀ τ m Λ) :=
    isProbabilityMeasure_marginalNIWPriorMeasure j μ₀ hτ hm hΛ
  have hcomp : thetaNegJ j = Prod.snd ∘ blockReparam j := funext fun θ ↦ by
    rw [Function.comp_apply, blockReparam_def]
  rw [hcomp, ← Measure.map_map measurable_snd (measurable_blockReparam j),
    map_blockReparam_normalInverseWishartMeasure j μ₀ hτ hm hΛ,
    ← Measure.snd, Measure.snd_prod]

/-- **Prior independence of $\theta_j$ and $\theta_{-j}$** under the Normal--Inverse-Wishart
prior for every variable $j$. -/
theorem indepFun_thetaJ_thetaNegJ_normalInverseWishart {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    IndepFun (thetaJ j) (thetaNegJ j) (normalInverseWishartMeasure μ₀ τ m Λ) := by
  have hm_q1 : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have : IsProbabilityMeasure (normalInverseWishartMeasure μ₀ τ m Λ) :=
    isProbabilityMeasure_normalInverseWishartMeasure μ₀ hτ hm_q1 hΛ
  rw [indepFun_iff_map_prod_eq_prod_map_map
    (measurable_thetaJ j).aemeasurable (measurable_thetaNegJ j).aemeasurable]
  have hpair : (fun θ ↦ (thetaJ j θ, thetaNegJ j θ)) = blockReparam j :=
    funext fun θ ↦ (blockReparam_def j θ).symm
  rw [hpair, map_blockReparam_normalInverseWishartMeasure j μ₀ hτ hm hΛ,
    map_thetaJ_normalInverseWishartMeasure j μ₀ hτ hm hΛ,
    map_thetaNegJ_normalInverseWishartMeasure j μ₀ hτ hm hΛ]

/-- **Non-informative margins under the Normal--Inverse-Wishart prior** (Section 3, Eq. 5–7):
for every dimension $q$ and every variable $j \in \mathrm{Fin}\,(q + 1)$, the conjugate
Normal--Inverse-Wishart prior satisfies `HasNonInformativeMargins` for `(thetaJ j, thetaNegJ j)`.
-/
theorem hasNonInformativeMargins_normalInverseWishart {q : ℕ} (j : Fin (q + 1))
    (μ₀ : EuclideanSpace ℝ (Fin (q + 1))) {τ m : ℝ} (hτ : 0 < τ) (hm : (q : ℝ) < m)
    {Λ : Matrix (Fin (q + 1)) (Fin (q + 1)) ℝ} (hΛ : Λ.PosDef) :
    HasNonInformativeMargins (normalInverseWishartMeasure μ₀ τ m Λ) (thetaJ j) (thetaNegJ j) := by
  have hm_q1 : ((q + 1 : ℕ) : ℝ) - 1 < m := by push_cast; linarith
  have : IsProbabilityMeasure (normalInverseWishartMeasure μ₀ τ m Λ) :=
    isProbabilityMeasure_normalInverseWishartMeasure μ₀ hτ hm_q1 hΛ
  exact (hasNonInformativeMargins_iff_indepFun (normalInverseWishartMeasure μ₀ τ m Λ)
    (measurable_thetaJ j) (measurable_thetaNegJ j)).mpr
    (indepFun_thetaJ_thetaNegJ_normalInverseWishart j μ₀ hτ hm hΛ)

end NonInformativeMarginsCorollaries

end Papers.arxiv_2208_12930

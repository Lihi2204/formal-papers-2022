module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.SimplexSmoothIFT
public import TauCeti.Geometry.Lie.Exponential.Basic
public import TauCeti.Geometry.Lie.InvariantVectorField.Basic
public import TauCeti.Geometry.Lie.Tangent.LieEquiv

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Geometry.Lie.Exponential.Derivative.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic

/-!
# Lie Group Exponential, Logarithm, and Vector Space Structure on the Simplex

This module formalizes Section 2 (lines 231–295, 326–334) and Section 6 (Appendix, lines 619–642)
of Birtea and Gavra (`arXiv:2206.03774`) on `(SimplexQuotient ha, ⊕_{C_a}, ⊙_{C_a})`:

1. Appendix left translations & `lieExp` on `PositiveOrthant` (`closureHom_leftTranslation_eq`,
   `mfderiv_leftTranslation_comp_closure`, `closure_pushforward_mulInvariantVectorField`,
   `lieExp_positiveOrthant_eq_orthantExp`).
2. `simplexExp`, `simplexLog` (`closureHom_comp_orthantExp`, Theorem 1 `simplexLog_apply`,
   `simplexExp_eq_closure_of_deriv`, `simplexExpDiffeomorph`).
3. `simplexSmul` (Definition 1), `instModuleAdditiveSimplexQuotient`, `simplexLogLinearEquiv`
   (Proposition 1), `closureLinearMap`.
4. Three-level commutative diagram (`quotientSectionDiffeomorph`, `quotientSection_quotientExp`,
   `simplexLog_quotientSection`, `quotientSectionLinearEquiv`, `mfderiv_quotientSection_one`).

## Formalization Notes

None.
-/

public section

open Set Finset Filter Function Manifold
open scoped Topology Manifold ContDiff

namespace Papers.arxiv_2206_03774

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

/-! ### 1. Left Translations, Invariant Vector Fields, and `lieExp` on `PositiveOrthant` -/

section OrthantLieExp

variable {ι : Type*} [Fintype ι]

private lemma mulInvariantVectorField_positiveOrthant (x : PositiveOrthant ι)
    (v : GroupLieAlgebra 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)) :
    mulInvariantVectorField (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι) v x =
      fun i ↦ x.1 i * v i := by
  rw [GroupLieAlgebra.mulInvariantVectorField_apply]
  let L : (ι → ℝ) →L[ℝ] (ι → ℝ) := LinearMap.toContinuousLinearMap
    { toFun := fun u i ↦ x.1 i * u i, map_add' := fun u w ↦ by ext i; simp [mul_add]
      map_smul' := fun c u ↦ by ext i; simp [mul_left_comm] }
  have hchart :
      writtenInExtChartAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (1 : PositiveOrthant ι) (x * ·) =ᶠ[𝓝 (1 : ι → ℝ)]
        L := by
    filter_upwards [isOpen_positiveOrthant.mem_nhds
      (by simp : (1 : ι → ℝ) ∈ Optimization.positiveOrthant ι)] with u hu
    change (x * ((isOpenEmbedding_orthantVal.toOpenPartialHomeomorph
      Subtype.val).symm u : PositiveOrthant ι)).1 = L u
    rw [show ((isOpenEmbedding_orthantVal.toOpenPartialHomeomorph Subtype.val).symm u :
        PositiveOrthant ι) = ⟨u, hu⟩ from
      Subtype.ext (isOpenEmbedding_orthantVal.toOpenPartialHomeomorph_right_inv _ ⟨⟨u, hu⟩, rfl⟩)]
    ext i; rfl
  have hext :
      extChartAt 𝓘(ℝ, ι → ℝ) (1 : PositiveOrthant ι) (1 : PositiveOrthant ι) = (1 : ι → ℝ) := by
    simpa [extChartAt] using
      (funext PositiveOrthant.one_val : (1 : PositiveOrthant ι).1 = (1 : ι → ℝ))
  have htan := (mdifferentiableAt_mul_left (a := x)).tangentSpaceCastModel_mfderiv_apply v
  rwa [hext, (L.hasFDerivAt.congr_of_eventuallyEq hchart).fderiv] at htan

/-- The canonical integral curve of a left-invariant vector field on `PositiveOrthant ι` starting
at `1` is `t ↦ orthantExp (t • v)`. -/
theorem mulInvariantIntegralCurve_positiveOrthant
    (v : GroupLieAlgebra 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)) :
    mulInvariantIntegralCurve (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι) v 1 =
      fun t : ℝ ↦ orthantExp (t • v) := by
  symm
  refine eq_mulInvariantIntegralCurve v 1 (by simp only [zero_smul]; exact orthantExp_zero) ?_
  intro t
  let γ : ℝ → PositiveOrthant ι := fun s ↦ orthantExp (s • v)
  have hpi : HasFDerivAt (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) t γ)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (fun i ↦ (γ t).1 i * v i)) t := by
    rw [show writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ι → ℝ) t γ = fun s : ℝ ↦ (γ s).1 from by
      ext s i; simp [writtenInExtChartAt, extChartAt], hasFDerivAt_pi']
    intro i
    have hi : HasDerivAt (fun s : ℝ ↦ Real.exp (s * v i)) (Real.exp (t * v i) * v i) t := by
      simpa using ((hasDerivAt_id t).mul_const (v i)).exp
    exact hi.hasFDerivAt
  refine ⟨(Continuous.subtype_mk (continuous_pi fun i ↦
    Real.continuous_exp.comp (continuous_id.mul continuous_const)) _).continuousAt, ?_⟩
  rw [ModelWithCorners.range_eq_univ, show (extChartAt 𝓘(ℝ, ℝ) t) t = t from rfl]
  refine hpi.hasFDerivWithinAt.congr_fderiv ?_
  apply ContinuousLinearMap.ext; intro c; funext i
  change c * ((γ t).1 i * v i) = c * (mulInvariantVectorField v (γ t) : ι → ℝ) i
  rw [mulInvariantVectorField_positiveOrthant (γ t) v]

/-- Tau Ceti's `lieExp` on `PositiveOrthant ι` agrees with `orthantExp` via the canonical
model-space identification. -/
theorem lieExp_positiveOrthant_eq_orthantExp
    (X : LeftInvariantDerivation 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)) :
    lieExp X = orthantExp (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι) X) := by
  rw [lieExp_eq_mulInvariantExp, mulInvariantExp_eq_mulInvariantIntegralCurve,
    mulInvariantIntegralCurve_positiveOrthant]
  simp [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply]

/-- Evaluating `lieExp` on the derivation corresponding to `v : ι → ℝ` yields `orthantExp v`. -/
theorem lieExp_positiveOrthant_symm (v : ι → ℝ) :
    lieExp ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
      (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι)).symm v) = orthantExp v := by
  rw [lieExp_positiveOrthant_eq_orthantExp, LinearIsometryEquiv.apply_symm_apply]

end OrthantLieExp

section AppendixPushforward

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

private lemma closureHom_toPositiveOrthant_eq (π : SimplexQuotient ha) :
    closureHom ha π.toSimplex.toPositiveOrthant = π := by
  ext i
  exact congrArg (fun p : OpenSimplexCarrier ι ↦ p.1 i)
    (closureMap_of_mem_openSimplex ha π.toSimplex)

/-- Left translation equivariance of the closure morphism (`BG_QuotientMetrics.tex`, line 629):
$\mathcal{C}_a \circ L_{\boldsymbol{\lambda}}^{\mathbb{R}_{>0}^{N+1}} =
L_{\boldsymbol{\lambda}}^{\Delta_N^0} \circ \mathcal{C}_a$. -/
theorem closureHom_leftTranslation_eq (π : SimplexQuotient ha) :
    closureContMDiffMorphism ha ∘ (π.toSimplex.toPositiveOrthant * ·) =
      (π * ·) ∘ closureContMDiffMorphism ha := by
  funext x; change closureHom ha (π.toSimplex.toPositiveOrthant * x) = π * closureHom ha x
  rw [map_mul, closureHom_toPositiveOrthant_eq]

private lemma mdifferentiableAt_closure (x : PositiveOrthant ι) :
    MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) x :=
  (closureContMDiffMorphism ha).contMDiff_toFun.mdifferentiableAt (by simp)

/-- Manifold differential of `closureContMDiffMorphism ha` at `1` equals `closureDerivAtOne ha`. -/
theorem mfderiv_closureContMDiffMorphism_one :
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) 1 =
      closureDerivAtOne ha := by
  let π₀ := closureContMDiffMorphism ha 1
  have hdiff : MDifferentiableAt 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι)
      (SimplexQuotient.toSimplex (ha := ha)) π₀ :=
    (ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_simplexToZeroSum
      (contMDiff_isOpenEmbedding (n := ∞)
        (isOpenEmbedding_simplexQuotientToZeroSum ha))).mdifferentiableAt (by simp)
  have hm_to : HasMFDerivAt 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι)
      (SimplexQuotient.toSimplex (ha := ha)) π₀
      (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ZeroSumTangent ι) π₀)) := by
    refine hdiff.hasMFDerivAt.congr_mfderiv ?_
    rw [hdiff.mfderiv_eq_fderiv_extChartAt_conj rfl,
      show extChartAt 𝓘(ℝ, ZeroSumTangent ι) π₀ π₀ = simplexToZeroSum π₀.toSimplex by
        simp [extChartAt]]
    exact ((hasFDerivAt_id (𝕜 := ℝ) (simplexToZeroSum π₀.toSimplex)).congr_of_eventuallyEq (by
      filter_upwards [(isOpenEmbedding_simplexQuotientToZeroSum ha).isOpen_range.mem_nhds
        ⟨π₀, rfl⟩] with z hz
      exact (isOpenEmbedding_simplexQuotientToZeroSum ha).toOpenPartialHomeomorph_right_inv _
        hz)).fderiv
  have hchain := (hm_to.comp 1 (mdifferentiableAt_closure ha 1).hasMFDerivAt).mfderiv
  rw [show (SimplexQuotient.toSimplex (ha := ha)) ∘ closureContMDiffMorphism ha = closureMap ha
    from rfl, mfderiv_closureMap_one] at hchain
  ext v; exact (DFunLike.congr_fun hchain v).symm

private lemma mfderiv_mul_comp_closure (x : PositiveOrthant ι) (v : ι → ℝ) :
    mfderiv 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι)
          (closureContMDiffMorphism ha x * ·) 1
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) 1 v) =
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) x
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (x * ·) 1 v) := by
  let I₀ := 𝓘(ℝ, ι → ℝ); let I₁ := 𝓘(ℝ, ZeroSumTangent ι)
  have hcongr := mfderiv_congr (I := I₀) (I' := I₁) (x := (1 : PositiveOrthant ι))
    (funext fun y ↦ map_mul (closureContMDiffMorphism ha) x y)
  have hL := mfderiv_comp_apply_of_eq (I := I₀) (I' := I₀) (I'' := I₁) (1 : PositiveOrthant ι)
    (mdifferentiableAt_closure ha x) (mdifferentiableAt_mul_left (a := x)) (mul_one x) v
  have hR := mfderiv_comp_apply_of_eq (I := I₀) (I' := I₁) (I'' := I₁) (1 : PositiveOrthant ι)
    (mdifferentiableAt_mul_left (a := closureContMDiffMorphism ha x))
    (mdifferentiableAt_closure ha 1) (map_one _) v
  exact hR.symm.trans ((DFunLike.congr_fun hcongr.symm v).trans hL)

/-- Differential commutation for left translations (`BG_QuotientMetrics.tex`, line 632):
$DL_{\boldsymbol{\lambda}}^{\Delta_N^0}(\mathbf{e_a}) \circ D\mathcal{C}_a(\mathbf{1}) =
D\mathcal{C}_a(\boldsymbol{\lambda}) \circ
DL_{\boldsymbol{\lambda}}^{\mathbb{R}_{>0}^{N+1}}(\mathbf{1})$. -/
theorem mfderiv_leftTranslation_comp_closure (π : SimplexQuotient ha) (v : ι → ℝ) :
    mfderiv 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) (π * ·) 1
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) 1 v) =
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha)
          π.toSimplex.toPositiveOrthant
        (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ) (π.toSimplex.toPositiveOrthant * ·) 1 v) := by
  have h := mfderiv_mul_comp_closure ha π.toSimplex.toPositiveOrthant v
  rwa [show closureContMDiffMorphism ha π.toSimplex.toPositiveOrthant = π from
    closureHom_toPositiveOrthant_eq ha π] at h

/-- General pushforward of left-invariant vector fields under `closureContMDiffMorphism ha`. -/
theorem mfderiv_closure_mulInvariantVectorField (x : PositiveOrthant ι)
    (v : GroupLieAlgebra 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)) :
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) x
        (mulInvariantVectorField v x) =
      mulInvariantVectorField (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)
        (closureDerivAtOne ha v) (closureContMDiffMorphism ha x) := by
  have h := mfderiv_mul_comp_closure ha x v
  simp only [mfderiv_closureContMDiffMorphism_one ha] at h
  rw [GroupLieAlgebra.mulInvariantVectorField_apply]
  exact (congrArg (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha) x)
    (GroupLieAlgebra.mulInvariantVectorField_apply v x)).trans h.symm

/-- Left-invariant vector fields on `(Δ_ι^0, ⊕_{C_a})` are pushforwards of left-invariant vector
fields on `PositiveOrthant ι` (`BG_QuotientMetrics.tex`, lines 636–641). -/
theorem closure_pushforward_mulInvariantVectorField (π : SimplexQuotient ha)
    (ξ : GroupLieAlgebra 𝓘(ℝ, ZeroSumTangent ι) (SimplexQuotient ha))
    {v : GroupLieAlgebra 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)}
    (hv : closureDerivAtOne ha v = ξ) :
    mulInvariantVectorField (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha) ξ π =
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureContMDiffMorphism ha)
          π.toSimplex.toPositiveOrthant
        (mulInvariantVectorField (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι) v
          π.toSimplex.toPositiveOrthant) := by
  have hpush := mfderiv_closure_mulInvariantVectorField ha π.toSimplex.toPositiveOrthant v
  rw [show closureContMDiffMorphism ha π.toSimplex.toPositiveOrthant = π from
    closureHom_toPositiveOrthant_eq ha π, hv] at hpush
  exact hpush.symm

/-- The Lie map of `closureContMDiffMorphism ha` agrees with `closureDerivAtOne ha` in the
model spaces. -/
theorem lieMap_closureContMDiffMorphism_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, ι → ℝ) (PositiveOrthant ι)) :
    let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
    leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)
        (lieMap (closureContMDiffMorphism ha) X) =
      closureDerivAtOne ha
        (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
          (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι) X) := by
  let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
  have hT2 : (inferInstance : T2Space (PositiveOrthant ι)) =
      𝓘(ℝ, ι → ℝ).t2Space_of_lieGroup ∞ := Subsingleton.elim _ _
  dsimp only
  rw [leftInvariantDerivationLinearIsometryEquivModelVectorSpace_lieMap,
    mfderiv_closureContMDiffMorphism_one ha]; cases hT2; rfl

end AppendixPushforward

/-! ### 2. Lie Exponential and Logarithm on `SimplexQuotient ha` -/

section SimplexExpLog

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- The Lie group exponential $\mathrm{Exp}_{\mathcal{C}_a} : T_{e_a}\Delta_\iota^0 \to
(\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def simplexExp (ξ : ZeroSumTangent ι) : SimplexQuotient ha :=
  let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
  lieExp ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)).symm ξ)

/-- Definitional unfolding of `simplexExp`. -/
lemma simplexExp_def (ξ : ZeroSumTangent ι) :
    simplexExp ha ξ =
      let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
      lieExp ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)).symm ξ) := by
  rw [simplexExp]

/-- Commutative diagram `\eqref{diagrama fa}` (lines 234–238): $\mathcal{C}_a \circ \mathrm{Exp}
= \mathrm{Exp}_{\mathcal{C}_a} \circ D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1})$. -/
theorem closureHom_comp_orthantExp (v : ι → ℝ) :
    closureHom ha (orthantExp v) = simplexExp ha (closureDerivAtOne ha v) := by
  let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
  let e := leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)
  let X := (leftInvariantDerivationLinearIsometryEquivModelVectorSpace
    (I := 𝓘(ℝ, ι → ℝ)) (G := PositiveOrthant ι)).symm v
  have h1 : closureHom ha (orthantExp v) = (closureContMDiffMorphism ha) (lieExp X) := by
    rw [lieExp_positiveOrthant_symm v]; rfl
  have h3 : lieMap (closureContMDiffMorphism ha) X = e.symm (closureDerivAtOne ha v) := by
    apply e.injective
    rw [e.apply_symm_apply, lieMap_closureContMDiffMorphism_apply ha X]
    dsimp only [X]; rw [LinearIsometryEquiv.apply_symm_apply]
  rw [h1, map_lieExp (closureContMDiffMorphism ha) X, h3, simplexExp_def]

/-- Right-inverse formula for $\mathrm{Exp}_{\mathcal{C}_a}$ (`BG_QuotientMetrics.tex`, line 265):
if $D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1})\mathbf{v} = \boldsymbol{\xi}$, then
$\mathrm{Exp}_{\mathcal{C}_a}(\boldsymbol{\xi}) = \mathcal{C}_a(\mathrm{Exp}(\mathbf{v}))$. -/
theorem simplexExp_eq_closure_of_deriv {v : ι → ℝ} {ξ : ZeroSumTangent ι}
    (hv : closureDerivAtOne ha v = ξ) : simplexExp ha ξ = closureHom ha (orthantExp v) := by
  rw [← hv, closureHom_comp_orthantExp]

/-- Explicit representation of `simplexExp ha ξ` via the right inverse `tangentToOrthant ha`. -/
theorem simplexExp_eq_closure_orthantExp (ξ : ZeroSumTangent ι) :
    simplexExp ha ξ = closureHom ha (orthantExp (tangentToOrthant ha ξ)) :=
  simplexExp_eq_closure_of_deriv ha (closureDerivAtOne_tangentToOrthant ha ξ)

/-- The Lie group logarithm $\mathrm{Log}_{\mathcal{C}_a} :
(\Delta_\iota^0, \oplus_{\mathcal{C}_a}) \to T_{e_a}\Delta_\iota^0$. -/
noncomputable def simplexLog (π : SimplexQuotient ha) : ZeroSumTangent ι :=
  closureDerivAtOne ha (orthantLog π.toSimplex.toPositiveOrthant)

/-- Definitional unfolding of `simplexLog`. -/
lemma simplexLog_def (π : SimplexQuotient ha) :
    simplexLog ha π = closureDerivAtOne ha (orthantLog π.toSimplex.toPositiveOrthant) := by
  rw [simplexLog]

/-- Commutative diagram `\eqref{diagrama fa}` (lines 234–238):
$\mathrm{Log}_{\mathcal{C}_a} \circ \mathcal{C}_a =
D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1}) \circ \mathrm{Log}$. -/
theorem simplexLog_comp_closureHom (x : PositiveOrthant ι) :
    simplexLog ha (closureHom ha x) = closureDerivAtOne ha (orthantLog x) := by
  rw [simplexLog_def, show (closureHom ha x).toSimplex.toPositiveOrthant =
    x * orthantExp (implicitTime ha x • a) from closureMap_toPositiveOrthant ha x,
    orthantLog_mul, orthantLog_orthantExp, map_add,
    (closureDerivAtOne_eq_zero_iff ha _).mpr
      (Submodule.mem_span_singleton.mpr ⟨implicitTime ha x, rfl⟩), add_zero]

/-- **Theorem 1** (, lines 245–255): explicit coordinate formula for
$\mathrm{Log}_{\mathcal{C}_a}(\boldsymbol{\lambda})$. -/
theorem simplexLog_apply (π : SimplexQuotient ha) (i : ι) :
    (simplexLog ha π).1 i =
      (neutralElem ha).1 i * (Real.log (π.toSimplex.1 i) -
        (a i / weightSum ha) * ∑ j, (neutralElem ha).1 j * Real.log (π.toSimplex.1 j)) := by
  rw [simplexLog_def, closureDerivAtOne_apply]
  simp only [orthantLog_apply, OpenSimplexCarrier.toPositiveOrthant_val]; ring

@[simp]
theorem simplexLog_simplexExp (ξ : ZeroSumTangent ι) : simplexLog ha (simplexExp ha ξ) = ξ := by
  rw [simplexExp_eq_closure_orthantExp, simplexLog_comp_closureHom, orthantLog_orthantExp,
    closureDerivAtOne_tangentToOrthant]

@[simp]
theorem simplexExp_simplexLog (π : SimplexQuotient ha) : simplexExp ha (simplexLog ha π) = π := by
  rw [simplexLog_def, ← closureHom_comp_orthantExp, orthantExp_orthantLog]
  exact closureHom_toPositiveOrthant_eq ha π

theorem simplexExp_injective : Function.Injective (simplexExp ha) :=
  Function.LeftInverse.injective (simplexLog_simplexExp ha)

theorem simplexLog_injective : Function.Injective (simplexLog ha) :=
  Function.LeftInverse.injective (simplexExp_simplexLog ha)

theorem simplexLog_mul (π₁ π₂ : SimplexQuotient ha) :
    simplexLog ha (π₁ * π₂) = simplexLog ha π₁ + simplexLog ha π₂ := by
  rw [show π₁ * π₂ =
    closureHom ha (π₁.toSimplex.toPositiveOrthant * π₂.toSimplex.toPositiveOrthant) from rfl,
    simplexLog_comp_closureHom, orthantLog_mul, map_add]; rfl

@[simp]
theorem simplexLog_one : simplexLog ha (1 : SimplexQuotient ha) = 0 := by
  rw [show (1 : SimplexQuotient ha) = closureHom ha 1 from rfl,
    simplexLog_comp_closureHom, orthantLog_one, map_zero]

theorem simplexLog_inv (π : SimplexQuotient ha) :
    simplexLog ha (π⁻¹) = -simplexLog ha π := by
  rw [show π⁻¹ = closureHom ha (π.toSimplex.toPositiveOrthant⁻¹) from rfl,
    simplexLog_comp_closureHom, orthantLog_inv, map_neg]; rfl

theorem simplexExp_add (ξ η : ZeroSumTangent ι) :
    simplexExp ha (ξ + η) = simplexExp ha ξ * simplexExp ha η := by
  apply simplexLog_injective ha
  rw [simplexLog_mul, simplexLog_simplexExp, simplexLog_simplexExp, simplexLog_simplexExp]

@[simp]
theorem simplexExp_zero : simplexExp ha (0 : ZeroSumTangent ι) = 1 := by
  apply simplexLog_injective ha; rw [simplexLog_simplexExp, simplexLog_one]

@[simp]
theorem simplexExp_neg (ξ : ZeroSumTangent ι) :
    simplexExp ha (-ξ) = (simplexExp ha ξ)⁻¹ := by
  apply simplexLog_injective ha; rw [simplexLog_inv, simplexLog_simplexExp, simplexLog_simplexExp]

/-- Smoothness (`C^∞`) of `SimplexQuotient.toSimplex`. -/
theorem contMDiff_simplexQuotientToSimplex :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) ∞
      (SimplexQuotient.toSimplex (ha := ha)) :=
  ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_simplexToZeroSum
    (contMDiff_isOpenEmbedding (isOpenEmbedding_simplexQuotientToZeroSum ha))

/-- Smoothness (`C^∞`) of `simplexExp ha`. -/
theorem contMDiff_simplexExp :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) ∞ (simplexExp ha) := by
  rw [show simplexExp ha = fun ξ ↦ closureHom ha (orthantExp (tangentToOrthant ha ξ)) from
    funext (simplexExp_eq_closure_orthantExp ha)]
  exact (closureContMDiffMorphism ha).contMDiff_toFun.comp
    (orthantDiffeomorph.contMDiff.comp (tangentToOrthant ha).contDiff.contMDiff)

/-- Smoothness (`C^∞`) of `simplexLog ha`. -/
theorem contMDiff_simplexLog :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) ∞ (simplexLog ha) := by
  rw [show simplexLog ha =
    fun π : SimplexQuotient ha ↦ closureDerivAtOne ha (orthantLog π.toSimplex.toPositiveOrthant)
    from funext (simplexLog_def ha)]
  exact (closureDerivAtOne ha).contDiff.contMDiff.comp
    (orthantDiffeomorph.symm.contMDiff.comp
      (contMDiff_openSimplexToPositiveOrthant.comp (contMDiff_simplexQuotientToSimplex ha)))

/-- Global `C^∞` diffeomorphism (`BG_QuotientMetrics.tex`, line 240) identifying
$T_{e_a}\Delta_\iota^0$ and $(\Delta_\iota^0, \oplus_{\mathcal{C}_a})$ via
$\mathrm{Exp}_{\mathcal{C}_a}$ and $\mathrm{Log}_{\mathcal{C}_a}$. -/
noncomputable def simplexExpDiffeomorph :
    ZeroSumTangent ι ≃ₘ^∞⟮𝓘(ℝ, ZeroSumTangent ι), 𝓘(ℝ, ZeroSumTangent ι)⟯ SimplexQuotient ha where
  toFun := simplexExp ha
  invFun := simplexLog ha
  left_inv := simplexLog_simplexExp ha
  right_inv := simplexExp_simplexLog ha
  contMDiff_toFun := contMDiff_simplexExp ha
  contMDiff_invFun := contMDiff_simplexLog ha

@[simp] lemma simplexExpDiffeomorph_apply (ξ : ZeroSumTangent ι) :
    simplexExpDiffeomorph ha ξ = simplexExp ha ξ := by rw [simplexExpDiffeomorph]; rfl

@[simp] lemma simplexExpDiffeomorph_symm_apply (π : SimplexQuotient ha) :
    (simplexExpDiffeomorph ha).symm π = simplexLog ha π := by rw [simplexExpDiffeomorph]; rfl

end SimplexExpLog

/-! ### 3. Scalar Multiplication and Real Vector Space Structure on `SimplexQuotient ha` -/

section SimplexVectorSpace

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Scalar multiplication $c \odot_{\mathcal{C}_a} \boldsymbol{\lambda} :=
\mathrm{Exp}_{\mathcal{C}_a}(c\,\mathrm{Log}_{\mathcal{C}_a}\boldsymbol{\lambda})$
(`BG_QuotientMetrics.tex`, Definition 1, lines 272–274). -/
noncomputable def simplexSmul (c : ℝ) (π : SimplexQuotient ha) : SimplexQuotient ha :=
  simplexExp ha (c • simplexLog ha π)

/-- Definitional unfolding of `simplexSmul`. -/
lemma simplexSmul_def (c : ℝ) (π : SimplexQuotient ha) :
    simplexSmul ha c π = simplexExp ha (c • simplexLog ha π) := by rw [simplexSmul]

/-- First bullet (line 280):
$\mathrm{Log}_{\mathcal{C}_a}(c \odot_{\mathcal{C}_a} \boldsymbol{\lambda}) =
c\,\mathrm{Log}_{\mathcal{C}_a}(\boldsymbol{\lambda})$. -/
@[simp] theorem simplexLog_simplexSmul (c : ℝ) (π : SimplexQuotient ha) :
    simplexLog ha (simplexSmul ha c π) = c • simplexLog ha π := by
  rw [simplexSmul_def, simplexLog_simplexExp]

/-- Second bullet (line 281):
$c \odot_{\mathcal{C}_a} \mathrm{Exp}_{\mathcal{C}_a}(\boldsymbol{\xi}) =
\mathrm{Exp}_{\mathcal{C}_a}(c\boldsymbol{\xi})$. -/
@[simp] theorem simplexSmul_simplexExp (c : ℝ) (ξ : ZeroSumTangent ι) :
    simplexSmul ha c (simplexExp ha ξ) = simplexExp ha (c • ξ) := by
  rw [simplexSmul_def, simplexLog_simplexExp]

/-- Scalar multiplication formula via ambient `orthantSmul` (lines 287–289):
$c \odot_{\mathcal{C}_a} \boldsymbol{\lambda} = \mathcal{C}_a(c \odot \boldsymbol{\lambda})$. -/
theorem simplexSmul_eq_closure_orthantSmul (c : ℝ) (π : SimplexQuotient ha) :
    simplexSmul ha c π = closureHom ha (orthantSmul c π.toSimplex.toPositiveOrthant) := by
  rw [simplexSmul_def, simplexLog_def, ← map_smul, ← closureHom_comp_orthantExp, orthantSmul_def]

/-- Coordinate power formula for `simplexSmul` (line 288):
$c \odot_{\mathcal{C}_a} \boldsymbol{\lambda} =
\mathcal{C}_a((\lambda_1^c, \ldots, \lambda_{N+1}^c))$. -/
theorem simplexSmul_toSimplex_eq_closureMap_rpow (c : ℝ) (π : SimplexQuotient ha) :
    (simplexSmul ha c π).toSimplex =
      closureMap ha ⟨fun i ↦ (π.toSimplex.1 i) ^ c,
        fun i ↦ Real.rpow_pos_of_pos ((Convexity.mem_openSimplex_iff.mp π.toSimplex.2).1 i) c⟩ := by
  rw [simplexSmul_eq_closure_orthantSmul]
  exact congrArg (closureMap ha) (Subtype.ext (funext fun i ↦ by
    rw [orthantSmul_apply, OpenSimplexCarrier.toPositiveOrthant_val]))

theorem closureHom_orthantSmul (c : ℝ) (x : PositiveOrthant ι) :
    closureHom ha (orthantSmul c x) = simplexSmul ha c (closureHom ha x) := by
  rw [simplexSmul_def, simplexLog_comp_closureHom, ← map_smul, ← closureHom_comp_orthantExp,
    orthantSmul_def]

@[simp] theorem one_simplexSmul (π : SimplexQuotient ha) : simplexSmul ha 1 π = π := by
  rw [simplexSmul_def, one_smul, simplexExp_simplexLog]

@[simp] theorem zero_simplexSmul (π : SimplexQuotient ha) : simplexSmul ha 0 π = 1 := by
  rw [simplexSmul_def, zero_smul, simplexExp_zero]

@[simp] theorem simplexSmul_one (c : ℝ) : simplexSmul ha c (1 : SimplexQuotient ha) = 1 := by
  rw [simplexSmul_def, simplexLog_one, smul_zero, simplexExp_zero]

theorem mul_simplexSmul (a₁ b₁ : ℝ) (π : SimplexQuotient ha) :
    simplexSmul ha (a₁ * b₁) π = simplexSmul ha a₁ (simplexSmul ha b₁ π) := by
  rw [simplexSmul_def, simplexSmul_def, simplexLog_simplexSmul, mul_smul]

theorem simplexSmul_mul (c : ℝ) (π₁ π₂ : SimplexQuotient ha) :
    simplexSmul ha c (π₁ * π₂) = simplexSmul ha c π₁ * simplexSmul ha c π₂ := by
  rw [simplexSmul_def, simplexLog_mul, smul_add, simplexExp_add, simplexSmul_def, simplexSmul_def]

theorem add_simplexSmul (a₁ b₁ : ℝ) (π : SimplexQuotient ha) :
    simplexSmul ha (a₁ + b₁) π = simplexSmul ha a₁ π * simplexSmul ha b₁ π := by
  rw [simplexSmul_def, add_smul, simplexExp_add, simplexSmul_def, simplexSmul_def]

theorem neg_one_simplexSmul (π : SimplexQuotient ha) : simplexSmul ha (-1) π = π⁻¹ := by
  rw [simplexSmul_def, neg_one_smul, simplexExp_neg, simplexExp_simplexLog]

/-- `Additive (SimplexQuotient ha)` forms a real vector space under `⊕_{C_a}` and `⊙_{C_a}`
(`BG_QuotientMetrics.tex`, Proposition 1, lines 293–294). -/
noncomputable instance instModuleAdditiveSimplexQuotient :
    Module ℝ (Additive (SimplexQuotient ha)) where
  smul c π := Additive.ofMul (simplexSmul ha c (Additive.toMul π))
  one_smul π := one_simplexSmul ha (Additive.toMul π)
  mul_smul c₁ c₂ π := mul_simplexSmul ha c₁ c₂ (Additive.toMul π)
  smul_zero c := simplexSmul_one ha c
  smul_add c π₁ π₂ := simplexSmul_mul ha c (Additive.toMul π₁) (Additive.toMul π₂)
  add_smul c₁ c₂ π := add_simplexSmul ha c₁ c₂ (Additive.toMul π)
  zero_smul π := zero_simplexSmul ha (Additive.toMul π)

@[simp] lemma additive_simplexQuotient_smul (c : ℝ) (π : Additive (SimplexQuotient ha)) :
    c • π = Additive.ofMul (simplexSmul ha c (Additive.toMul π)) := by rfl

/-- **Proposition 1** (, lines 293–294):
$\mathrm{Log}_{\mathcal{C}_a}$ and $\mathrm{Exp}_{\mathcal{C}_a}$ are linear isomorphisms between
$(\Delta_\iota^0, \oplus_{\mathcal{C}_a}, \odot_{\mathcal{C}_a})$ and
$(T_{e_a}\Delta_\iota^0, +, \cdot)$. -/
noncomputable def simplexLogLinearEquiv :
    Additive (SimplexQuotient ha) ≃ₗ[ℝ] ZeroSumTangent ι where
  toFun π := simplexLog ha (Additive.toMul π)
  invFun ξ := Additive.ofMul (simplexExp ha ξ)
  left_inv π := simplexExp_simplexLog ha (Additive.toMul π)
  right_inv ξ := simplexLog_simplexExp ha ξ
  map_add' π₁ π₂ := simplexLog_mul ha (Additive.toMul π₁) (Additive.toMul π₂)
  map_smul' c π := by
    rw [additive_simplexQuotient_smul, RingHom.id_apply]
    exact simplexLog_simplexSmul ha c (Additive.toMul π)

@[simp] lemma simplexLogLinearEquiv_apply (π : Additive (SimplexQuotient ha)) :
    simplexLogLinearEquiv ha π = simplexLog ha (Additive.toMul π) := by
  rw [simplexLogLinearEquiv]; rfl

@[simp] lemma simplexLogLinearEquiv_symm_apply (ξ : ZeroSumTangent ι) :
    (simplexLogLinearEquiv ha).symm ξ = Additive.ofMul (simplexExp ha ξ) := by
  rw [simplexLogLinearEquiv]; rfl

/-- The closure morphism $\mathcal{C}_a$ as a real linear map from
`Additive (PositiveOrthant ι)` to `Additive (SimplexQuotient ha)`. -/
noncomputable def closureLinearMap :
    Additive (PositiveOrthant ι) →ₗ[ℝ] Additive (SimplexQuotient ha) where
  toFun x := Additive.ofMul (closureHom ha (Additive.toMul x))
  map_add' x y := map_mul (closureHom ha) (Additive.toMul x) (Additive.toMul y)
  map_smul' c x := by
    rw [additive_simplexQuotient_smul, RingHom.id_apply]
    exact congrArg Additive.ofMul (closureHom_orthantSmul ha c (Additive.toMul x))

@[simp] lemma closureLinearMap_apply (x : Additive (PositiveOrthant ι)) :
    closureLinearMap ha x = Additive.ofMul (closureHom ha (Additive.toMul x)) := by
  rw [closureLinearMap]; rfl

end SimplexVectorSpace

/-! ### 4. Three-Level Commutative Diagram (`BG_QuotientMetrics.tex`, lines 328–332) -/

section ThreeLevelDiagram

variable {ι : Type*} [Fintype ι]

/-- Smoothness (`C^∞`) of `quotientLog a` on `AmbientQuotient ι a`. -/
theorem contMDiff_quotientLog (a : ι → ℝ) :
    ContMDiff 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, TangentQuotient ι a) ∞ (quotientLog a) := by
  let φ := (quotientMulEquiv a).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, TangentQuotient ι a) ∞
  rw [show quotientLog a = fun q ↦ Multiplicative.toAdd (φ q) from
    funext fun q ↦ by rw [Homeomorph.coe_pullbackDiffeomorph]; rfl]
  exact (contMDiff_id : ContMDiff 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, TangentQuotient ι a) ∞
    (Multiplicative.toAdd : Multiplicative (TangentQuotient ι a) → TangentQuotient ι a)).comp
    φ.contMDiff

/-- Smoothness (`C^∞`) of `quotientExp a` on `TangentQuotient ι a`. -/
theorem contMDiff_quotientExp (a : ι → ℝ) :
    ContMDiff 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, TangentQuotient ι a) ∞ (quotientExp a) := by
  let φ := (quotientMulEquiv a).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, TangentQuotient ι a) ∞
  rw [show quotientExp a = fun v ↦ φ.symm (Multiplicative.ofAdd v) from
    funext fun v ↦ by rw [Homeomorph.coe_pullbackDiffeomorph_symm]; rfl]
  exact φ.symm.contMDiff.comp (contMDiff_id :
    ContMDiff 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, TangentQuotient ι a) ∞
      (Multiplicative.ofAdd : TangentQuotient ι a → Multiplicative (TangentQuotient ι a)))

variable [Nonempty ι]

/-- Bottom square of the 3-level diagram (lines 328–332):
$s_a \circ \mathrm{Exp}_a = \mathrm{Exp}_{\mathcal{C}_a} \circ \tilde{s}_a$. -/
theorem quotientSection_quotientExp {a : ι → ℝ} (ha : HasSameSign a) (qv : TangentQuotient ι a) :
    quotientSection ha (quotientExp a qv) = simplexExp ha (tangentQuotientEquiv ha qv) := by
  obtain ⟨v, rfl⟩ := tangentQuotientMkLM_surjective a qv
  change quotientSection ha (quotientExp a (quotientProjDeriv a v)) =
    simplexExp ha (tangentQuotientEquiv ha (quotientProjDeriv a v))
  rw [← quotientProj_comp_orthantExp, quotientSection_comp_proj,
    tangentQuotientEquiv_comp_quotientProjDeriv, closureHom_comp_orthantExp]

/-- Bottom square of the 3-level diagram (lines 328–332):
$\mathrm{Log}_{\mathcal{C}_a} \circ s_a = \tilde{s}_a \circ \mathrm{Log}_a$. -/
theorem simplexLog_quotientSection {a : ι → ℝ} (ha : HasSameSign a) (q : AmbientQuotient ι a) :
    simplexLog ha (quotientSection ha q) = tangentQuotientEquiv ha (quotientLog a q) := by
  induction q using QuotientGroup.induction_on with
  | H x =>
    change simplexLog ha (quotientSection ha (quotientProj a x)) =
      tangentQuotientEquiv ha (quotientLog a (quotientProj a x))
    rw [quotientSection_comp_proj, simplexLog_comp_closureHom, quotientLog_comp_quotientProj,
      tangentQuotientEquiv_comp_quotientProjDeriv]

/-- Global `C^∞` Lie group diffeomorphism
$s_a : \mathbb{R}^\iota_{>0}/H_a \xrightarrow{\sim} (\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def quotientSectionDiffeomorph {a : ι → ℝ} (ha : HasSameSign a) :
    AmbientQuotient ι a ≃ₘ^∞⟮𝓘(ℝ, TangentQuotient ι a), 𝓘(ℝ, ZeroSumTangent ι)⟯
      SimplexQuotient ha where
  toEquiv := (quotientSection ha).toEquiv
  contMDiff_toFun := by
    change ContMDiff 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, ZeroSumTangent ι) ∞ ⇑(quotientSection ha)
    rw [show (quotientSection ha : AmbientQuotient ι a → SimplexQuotient ha) =
        fun q ↦ simplexExp ha (tangentQuotientEquiv ha (quotientLog a q)) from
      funext fun q ↦ by rw [← quotientSection_quotientExp ha, quotientExp_quotientLog]]
    exact (contMDiff_simplexExp ha).comp
      ((tangentQuotientEquiv ha).toContinuousLinearMap.contDiff.contMDiff.comp
        (contMDiff_quotientLog a))
  contMDiff_invFun := by
    change ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, TangentQuotient ι a) ∞
      ⇑(quotientSection ha).symm
    rw [show ((quotientSection ha).symm : SimplexQuotient ha → AmbientQuotient ι a) =
        fun π ↦ quotientExp a ((tangentQuotientEquiv ha).symm (simplexLog ha π)) from
      funext fun π ↦ (quotientSection ha).injective (by
        rw [(quotientSection ha).apply_symm_apply, quotientSection_quotientExp ha,
          ContinuousLinearEquiv.apply_symm_apply, simplexExp_simplexLog])]
    exact (contMDiff_quotientExp a).comp
      ((tangentQuotientEquiv ha).symm.toContinuousLinearMap.contDiff.contMDiff.comp
        (contMDiff_simplexLog ha))

@[simp] lemma quotientSectionDiffeomorph_apply {a : ι → ℝ} (ha : HasSameSign a)
    (q : AmbientQuotient ι a) : quotientSectionDiffeomorph ha q = quotientSection ha q := by
  rw [quotientSectionDiffeomorph]; rfl

@[simp] lemma quotientSectionDiffeomorph_symm_apply {a : ι → ℝ} (ha : HasSameSign a)
    (π : SimplexQuotient ha) :
    (quotientSectionDiffeomorph ha).symm π = (quotientSection ha).symm π := by
  rw [quotientSectionDiffeomorph]; rfl

/-- Real linear isomorphism $s_a : \mathrm{Additive}(\mathbb{R}^\iota_{>0}/H_a) \xrightarrow{\sim}
\mathrm{Additive}(\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def quotientSectionLinearEquiv {a : ι → ℝ} (ha : HasSameSign a) :
    Additive (AmbientQuotient ι a) ≃ₗ[ℝ] Additive (SimplexQuotient ha) where
  toFun q := Additive.ofMul (quotientSection ha (Additive.toMul q))
  invFun π := Additive.ofMul ((quotientSection ha).symm (Additive.toMul π))
  left_inv q := (quotientSection ha).left_inv (Additive.toMul q)
  right_inv π := (quotientSection ha).right_inv (Additive.toMul π)
  map_add' q₁ q₂ := map_mul (quotientSection ha) (Additive.toMul q₁) (Additive.toMul q₂)
  map_smul' c q := by
    rw [additive_simplexQuotient_smul, RingHom.id_apply]
    change Additive.ofMul (quotientSection ha (quotientSmul a c (Additive.toMul q))) = _
    congr 1
    induction Additive.toMul q using QuotientGroup.induction_on with
    | H x =>
      change quotientSection ha (quotientSmul a c (quotientProj a x)) =
        simplexSmul ha c (quotientSection ha (quotientProj a x))
      rw [quotientSmul_proj, quotientSection_comp_proj, closureHom_orthantSmul,
        quotientSection_comp_proj]

@[simp] lemma quotientSectionLinearEquiv_apply {a : ι → ℝ} (ha : HasSameSign a)
    (q : Additive (AmbientQuotient ι a)) :
    quotientSectionLinearEquiv ha q = Additive.ofMul (quotientSection ha (Additive.toMul q)) := by
  rw [quotientSectionLinearEquiv]; rfl

@[simp] lemma quotientSectionLinearEquiv_symm_apply {a : ι → ℝ} (ha : HasSameSign a)
    (π : Additive (SimplexQuotient ha)) :
    (quotientSectionLinearEquiv ha).symm π =
      Additive.ofMul ((quotientSection ha).symm (Additive.toMul π)) := by
  rw [quotientSectionLinearEquiv]; rfl

/-- The differential of $s_a$ at the identity equals $\tilde{s}_a$
(`BG_QuotientMetrics.tex`, lines 328–332). -/
theorem mfderiv_quotientSection_one {a : ι → ℝ} (ha : HasSameSign a)
    (v : TangentSpace 𝓘(ℝ, TangentQuotient ι a) (1 : AmbientQuotient ι a)) :
    tangentSpaceCastModel 𝓘(ℝ, ZeroSumTangent ι) (quotientSection ha 1)
        (mfderiv 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, ZeroSumTangent ι) (quotientSection ha) 1 v) =
      tangentQuotientEquiv ha
        (tangentSpaceCastModel 𝓘(ℝ, TangentQuotient ι a) (1 : AmbientQuotient ι a) v) := by
  let _ : T2Space (SimplexQuotient ha) := 𝓘(ℝ, ZeroSumTangent ι).t2Space_of_lieGroup ∞
  let exp0 : ZeroSumTangent ι → ZeroSumTangent ι := fun w ↦
    extChartAt 𝓘(ℝ, ZeroSumTangent ι) (1 : SimplexQuotient ha)
      (mulInvariantExp (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)
        (w : GroupLieAlgebra 𝓘(ℝ, ZeroSumTangent ι) (SimplexQuotient ha)))
  have hdiff : MDifferentiableAt 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, ZeroSumTangent ι)
      (quotientSection ha) 1 :=
    ((quotientSectionDiffeomorph ha).contMDiff 1).mdifferentiableAt (by simp)
  have htan := hdiff.tangentSpaceCastModel_mfderiv_apply v
  have hwritten : writtenInExtChartAt 𝓘(ℝ, TangentQuotient ι a) 𝓘(ℝ, ZeroSumTangent ι)
      (1 : AmbientQuotient ι a) (quotientSection ha) =
      fun u ↦ exp0 (tangentQuotientEquiv ha u) := by
    funext u
    simp only [writtenInExtChartAt, Function.comp_apply, map_one, exp0]
    have hsymm : (extChartAt 𝓘(ℝ, TangentQuotient ι a) (1 : AmbientQuotient ι a)).symm u =
        quotientExp a u := by
      rw [Homeomorph.pullbackChartedSpace_extChartAt]; simp only [extChartAt]
      change (quotientMulEquiv a).symm (((@chartAt (TangentQuotient ι a) _
        (Multiplicative (TangentQuotient ι a)) _ Multiplicative.chartedSpace
        (quotientMulEquiv a 1))).symm u) = quotientExp a u
      rw [map_one]; rfl
    congr 1; rw [hsymm, quotientSection_quotientExp, simplexExp_def, lieExp_eq_mulInvariantExp]
    congr 1
    change (leftInvariantDerivationEquivGroupLieAlgebra
      (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha) BoundarylessManifold.isInteriorPoint
      ((leftInvariantDerivationLinearIsometryEquivModelVectorSpace
        (I := 𝓘(ℝ, ZeroSumTangent ι)) (G := SimplexQuotient ha)).symm
        (tangentQuotientEquiv ha u)) : ZeroSumTangent ι) = tangentQuotientEquiv ha u
    rw [← leftInvariantDerivationLinearIsometryEquivModelVectorSpace_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hf0 : HasFDerivAt exp0 (ContinuousLinearMap.id ℝ (ZeroSumTangent ι))
      (tangentQuotientEquiv ha 0) := by
    rw [map_zero]; exact hasFDerivAt_extChartAt_mulInvariantExp_zero
  have hf := hf0.comp 0 ((tangentQuotientEquiv ha).toContinuousLinearMap.hasFDerivAt (x := 0))
  have hext1 : extChartAt 𝓘(ℝ, TangentQuotient ι a) (1 : AmbientQuotient ι a) 1 = 0 := by
    rw [Homeomorph.pullbackChartedSpace_extChartAt]; simp only [extChartAt]
    change @chartAt (TangentQuotient ι a) _ (Multiplicative (TangentQuotient ι a)) _
      Multiplicative.chartedSpace (quotientMulEquiv a 1) (quotientMulEquiv a 1) =
      (0 : TangentQuotient ι a)
    rw [map_one]; rfl
  rw [htan, hwritten, hext1]
  exact DFunLike.congr_fun (hf.fderiv.trans (ContinuousLinearMap.id_comp _)) _

end ThreeLevelDiagram

end Papers.arxiv_2206_03774

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chao Ma, Lexing Ying, "Correcting Convexity
   Bias in Function and Functional Estimate", arXiv:2208.07996 (v2),
   https://arxiv.org/abs/2208.07996. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07996.ScalingMoments
public import Papers.arxiv_2208_07996.ScalingTaylor
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gaussian Intended-Domain Witness

This module constructs a non-degenerate two-dimensional isotropic Gaussian intended-domain witness
jointly satisfying all shifting and scaling debiasing hypotheses with strict positivity and strict
asymptotic variance inequalities under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2208_07996.witnessLaw`:
  two-dimensional standard isotropic Gaussian probability measure $\mathcal{N}(\mathbf{0}, I_2)$.
- `Papers.arxiv_2208_07996.isSymmetricAbout_witnessLaw`:
  proof that `witnessLaw` is point-symmetric about its mean $\mathbf{x}^* = \mathbf{0}$.
- `Papers.arxiv_2208_07996.exists_intended_domain_witness`:
  non-degenerate two-dimensional isotropic Gaussian witness jointly satisfying all standing
  shifting, scaling, symmetry, positivity, and moment assumptions together with $\sigma_1 > 0$,
  $\sigma_2 > 0$, and all strict asymptotic variance inequalities.

## Source correspondence

Source: `main.tex` (`arXiv:2208.07996v2`).

- `\label{thm:main_shifting}`, `\label{sec:exp}` (§3–§4):
  `witnessLaw`, `isSymmetricAbout_witnessLaw`, `exists_intended_domain_witness`.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Matrix InnerProductSpace

namespace Papers.arxiv_2208_07996

/-! ### Section 1: Separable Two-Dimensional Quadratic Functions and Fourth-Order Calculus -/

private def quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  c₀ + w₀ * (x 0 - a₀) ^ 2 + w₁ * (x 1 - a₁) ^ 2

private lemma sq_convex_comb {u v a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = a * (a + b) * u ^ 2 + b * (a + b) * v ^ 2 - (a * u + b * v) ^ 2 := by
          rw [hab]
          ring
      _ = a * b * (u - v) ^ 2 := by ring
  have hnn : 0 ≤ a * b * (u - v) ^ 2 := by positivity
  linarith

private lemma convexOn_quad2 {c₀ w₀ a₀ w₁ a₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    ConvexOn ℝ Set.univ (quad2 c₀ w₀ a₀ w₁ a₁) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hcoord : ∀ (i : Fin 2) (α : ℝ),
      (a • x + b • y) i - α = a * (x i - α) + b * (y i - α) := fun i α ↦ by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc a * x i + b * y i - α
        = a * x i + b * y i - (a + b) * α := by rw [hab, one_mul]
      _ = a * (x i - α) + b * (y i - α) := by ring
  have h0 := mul_le_mul_of_nonneg_left (sq_convex_comb (u := x 0 - a₀) (v := y 0 - a₀) ha hb hab)
    hw₀
  have h1 := mul_le_mul_of_nonneg_left (sq_convex_comb (u := x 1 - a₁) (v := y 1 - a₁) ha hb hab)
    hw₁
  dsimp only [quad2, smul_eq_mul]
  rw [hcoord 0 a₀, hcoord 1 a₁]
  calc c₀ + w₀ * (a * (x 0 - a₀) + b * (y 0 - a₀)) ^ 2 +
          w₁ * (a * (x 1 - a₁) + b * (y 1 - a₁)) ^ 2
      ≤ (a + b) * c₀ + w₀ * (a * (x 0 - a₀) ^ 2 + b * (y 0 - a₀) ^ 2) +
          w₁ * (a * (x 1 - a₁) ^ 2 + b * (y 1 - a₁) ^ 2) := by
        rw [hab, one_mul]
        linarith
    _ = a * (c₀ + w₀ * (x 0 - a₀) ^ 2 + w₁ * (x 1 - a₁) ^ 2) +
          b * (c₀ + w₀ * (y 0 - a₀) ^ 2 + w₁ * (y 1 - a₁) ^ 2) := by ring

private lemma contDiff_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ) :
    ContDiff ℝ 4 (quad2 c₀ w₀ a₀ w₁ a₁) := by
  have hfun : quad2 c₀ w₀ a₀ w₁ a₁ = fun x : EuclideanSpace ℝ (Fin 2) ↦
      c₀ + w₀ * (EuclideanSpace.proj (0 : Fin 2) x - a₀) ^ 2 +
        w₁ * (EuclideanSpace.proj (1 : Fin 2) x - a₁) ^ 2 := rfl
  rw [hfun]
  fun_prop

private lemma hasFDerivAt_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (quad2 c₀ w₀ a₀ w₁ a₁)
      (w₀ • ((2 • (x 0 - a₀) ^ 1) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) +
        w₁ • ((2 • (x 1 - a₁) ^ 1) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) x := by
  let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ c₀ + w₀ * (l₀ y - a₀) ^ 2)
      (w₀ • ((2 • (l₀ x - a₀) ^ 1) • l₀)) x :=
    (((l₀.hasFDerivAt.sub_const a₀).pow 2).const_mul w₀).const_add c₀
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ w₁ * (l₁ y - a₁) ^ 2)
      (w₁ • ((2 • (l₁ x - a₁) ^ 1) • l₁)) x :=
    ((l₁.hasFDerivAt.sub_const a₁).pow 2).const_mul w₁
  exact h0.add h1

private lemma fderiv_quad2_apply (c₀ w₀ a₀ w₁ a₁ : ℝ) (x v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (quad2 c₀ w₀ a₀ w₁ a₁) x v =
      2 * w₀ * (x 0 - a₀) * v 0 + 2 * w₁ * (x 1 - a₁) * v 1 := by
  rw [(hasFDerivAt_quad2 c₀ w₀ a₀ w₁ a₁ x).fderiv]
  simp only [add_apply, smul_apply, EuclideanSpace.coe_proj, pow_one, nsmul_eq_mul, smul_eq_mul]
  ring

private lemma iteratedFDeriv_two_quad2_apply (c₀ w₀ a₀ w₁ a₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (m : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 2 (quad2 c₀ w₀ a₀ w₁ a₁) x m =
      2 * w₀ * m 0 0 * m 1 0 + 2 * w₁ * m 0 1 * m 1 1 := by
  let F := quad2 c₀ w₀ a₀ w₁ a₁
  have hdiff1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 F) x :=
    (contDiff_quad2 c₀ w₀ a₀ w₁ a₁).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  change iteratedFDeriv ℝ 2 F x m = 2 * w₀ * m 0 0 * m 1 0 + 2 * w₁ * m 0 1 * m 1 1
  rw [hdiff1.iteratedFDeriv_succ_apply_left']
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 1 F y (Fin.tail m)) =
      fun y ↦ (2 * w₀ * m 1 0) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) y - a₀) +
        (2 * w₁ * m 1 1) * (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) y - a₁) := by
    ext y
    rw [iteratedFDeriv_one_apply]
    change fderiv ℝ (quad2 c₀ w₀ a₀ w₁ a₁) y (m 1) = _
    rw [fderiv_quad2_apply]
    change 2 * w₀ * (y 0 - a₀) * m 1 0 + 2 * w₁ * (y 1 - a₁) * m 1 1 =
      2 * w₀ * m 1 0 * (y 0 - a₀) + 2 * w₁ * m 1 1 * (y 1 - a₁)
    ring
  rw [hfun]
  let l₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let l₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hd : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        (2 * w₀ * m 1 0) * (l₀ y - a₀) + (2 * w₁ * m 1 1) * (l₁ y - a₁))
      ((2 * w₀ * m 1 0) • l₀ + (2 * w₁ * m 1 1) • l₁) x :=
    ((l₀.hasFDerivAt.sub_const a₀).const_mul (2 * w₀ * m 1 0)).add
      ((l₁.hasFDerivAt.sub_const a₁).const_mul (2 * w₁ * m 1 1))
  rw [hd.fderiv]
  simp only [add_apply, smul_apply, l₀, l₁, EuclideanSpace.coe_proj, smul_eq_mul]
  ring

private lemma iteratedFDeriv_three_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 3 (quad2 c₀ w₀ a₀ w₁ a₁) x = 0 := by
  let F := quad2 c₀ w₀ a₀ w₁ a₁
  have hdiff2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 F) x :=
    (contDiff_quad2 c₀ w₀ a₀ w₁ a₁).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 3 F x m = 0
  rw [hdiff2.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 2 F y (Fin.tail m)) =
      fun _ ↦ 2 * w₀ * Fin.tail m 0 0 * Fin.tail m 1 0 +
        2 * w₁ * Fin.tail m 0 1 * Fin.tail m 1 1 :=
    funext fun y ↦ iteratedFDeriv_two_quad2_apply c₀ w₀ a₀ w₁ a₁ y (Fin.tail m)
  rw [hconst, fderiv_const_apply, zero_apply]

private lemma iteratedFDeriv_four_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    iteratedFDeriv ℝ 4 (quad2 c₀ w₀ a₀ w₁ a₁) x = 0 := by
  let F := quad2 c₀ w₀ a₀ w₁ a₁
  have hdiff3 : DifferentiableAt ℝ (iteratedFDeriv ℝ 3 F) x :=
    (contDiff_quad2 c₀ w₀ a₀ w₁ a₁).contDiffAt.differentiableAt_iteratedFDeriv (by norm_num)
  ext m
  change iteratedFDeriv ℝ 4 F x m = 0
  rw [hdiff3.iteratedFDeriv_succ_apply_left']
  have hconst : (fun y : EuclideanSpace ℝ (Fin 2) ↦ iteratedFDeriv ℝ 3 F y (Fin.tail m)) =
      fun _ ↦ (0 : ℝ) := by
    ext y
    change iteratedFDeriv ℝ 3 (quad2 c₀ w₀ a₀ w₁ a₁) y (Fin.tail m) = 0
    rw [iteratedFDeriv_three_quad2]
    rfl
  rw [hconst, fderiv_const_apply, zero_apply]

private lemma isConvexWithBoundedFourthDeriv_quad2 {c₀ w₀ a₀ w₁ a₁ : ℝ}
    (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    IsConvexWithBoundedFourthDeriv (quad2 c₀ w₀ a₀ w₁ a₁) := by
  rw [isConvexWithBoundedFourthDeriv_iff]
  refine ⟨convexOn_quad2 hw₀ hw₁, contDiff_quad2 c₀ w₀ a₀ w₁ a₁, 0, le_rfl, fun x ↦ ?_⟩
  rw [iteratedFDeriv_four_quad2, norm_zero]

private lemma hasPositiveLowerBound_quad2 {c₀ w₀ a₀ w₁ a₁ : ℝ}
    (hc₀ : 0 < c₀) (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁) :
    HasPositiveLowerBound (quad2 c₀ w₀ a₀ w₁ a₁) := by
  rw [hasPositiveLowerBound_iff]
  refine ⟨c₀, hc₀, fun x ↦ ?_⟩
  dsimp only [quad2]
  have h0 : 0 ≤ w₀ * (x 0 - a₀) ^ 2 := by positivity
  have h1 : 0 ≤ w₁ * (x 1 - a₁) ^ 2 := by positivity
  linarith

private lemma gradVec_quad2_zero (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradVec (quad2 c₀ w₀ a₀ w₁ a₁) x 0 = 2 * w₀ * (x 0 - a₀) := by
  rw [gradVec_apply, fderiv_quad2_apply]
  simp [stdBasis_apply]

private lemma gradVec_quad2_one (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    gradVec (quad2 c₀ w₀ a₀ w₁ a₁) x 1 = 2 * w₁ * (x 1 - a₁) := by
  rw [gradVec_apply, fderiv_quad2_apply]
  simp [stdBasis_apply]

private lemma hessianMatrix_quad2_00 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (quad2 c₀ w₀ a₀ w₁ a₁) x 0 0 = 2 * w₀ := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_quad2_apply]
  simp [stdBasis_apply]

private lemma hessianMatrix_quad2_01 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (quad2 c₀ w₀ a₀ w₁ a₁) x 0 1 = 0 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_quad2_apply]
  simp [stdBasis_apply]

private lemma hessianMatrix_quad2_10 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (quad2 c₀ w₀ a₀ w₁ a₁) x 1 0 = 0 := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_quad2_apply]
  simp [stdBasis_apply]

private lemma hessianMatrix_quad2_11 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hessianMatrix (quad2 c₀ w₀ a₀ w₁ a₁) x 1 1 = 2 * w₁ := by
  rw [hessianMatrix_apply, iteratedFDeriv_two_quad2_apply]
  simp [stdBasis_apply]

private lemma thirdDerivTensor_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (a b c : Fin 2) :
    thirdDerivTensor (quad2 c₀ w₀ a₀ w₁ a₁) x a b c = 0 := by
  rw [thirdDerivTensor_apply, iteratedFDeriv_three_quad2]
  rfl

private lemma sigma4_quad2 (c₀ w₀ a₀ w₁ a₁ : ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) :
    sigma4 (quad2 c₀ w₀ a₀ w₁ a₁) μ = 0 := by
  simp only [sigma4_def, thirdDerivTensor_quad2, mul_zero, zero_mul, Finset.sum_const_zero]

/-! ### Section 2: Product Laws on Two-Dimensional Euclidean Space and Centered Moments -/

private noncomputable def prodEquiv2 : ℝ × ℝ ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.finTwoArrow (α := ℝ)).symm.trans (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

private lemma prodEquiv2_apply_zero (p : ℝ × ℝ) : prodEquiv2 p 0 = p.1 := by
  change (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 0 = p.1
  exact congrArg Prod.fst ((MeasurableEquiv.finTwoArrow (α := ℝ)).apply_symm_apply p)

private lemma prodEquiv2_apply_one (p : ℝ × ℝ) : prodEquiv2 p 1 = p.2 := by
  change (MeasurableEquiv.finTwoArrow (α := ℝ)).symm p 1 = p.2
  exact congrArg Prod.snd ((MeasurableEquiv.finTwoArrow (α := ℝ)).apply_symm_apply p)

private noncomputable def prodLaw2 (ν₀ ν₁ : Measure ℝ) : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi ![ν₀, ν₁]).map (WithLp.equiv 2 (Fin 2 → ℝ)).symm

private lemma isProbabilityMeasure_prodLaw2 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] :
    IsProbabilityMeasure (prodLaw2 ν₀ ν₁) := by
  have : ∀ i : Fin 2, IsProbabilityMeasure (![ν₀, ν₁] i) := fun i ↦ by
    fin_cases i
    · change IsProbabilityMeasure ν₀
      infer_instance
    · change IsProbabilityMeasure ν₁
      infer_instance
  have : IsProbabilityMeasure (Measure.pi ![ν₀, ν₁]) := Measure.pi.instIsProbabilityMeasure _
  refine ⟨?_⟩
  change (Measure.map (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)) (Measure.pi ![ν₀, ν₁])) Set.univ = 1
  rw [Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]

private lemma measurePreserving_prodEquiv2 (ν₀ ν₁ : Measure ℝ)
    [SigmaFinite ν₀] [SigmaFinite ν₁] :
    MeasurePreserving prodEquiv2 (ν₀.prod ν₁) (prodLaw2 ν₀ ν₁) := by
  have h1 : MeasurePreserving (MeasurableEquiv.finTwoArrow (α := ℝ)).symm
      (ν₀.prod ν₁) (Measure.pi ![ν₀, ν₁]) :=
    MeasurePreserving.symm (MeasurableEquiv.finTwoArrow (α := ℝ))
      (measurePreserving_finTwoArrow_vec ν₀ ν₁)
  have h2 : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))
      (Measure.pi ![ν₀, ν₁]) (prodLaw2 ν₀ ν₁) :=
    ⟨(MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).measurable, rfl⟩
  exact h2.comp h1

private lemma integral_prodLaw2_mul (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (f g : ℝ → ℝ) :
    ∫ z, f (z 0) * g (z 1) ∂prodLaw2 ν₀ ν₁ = (∫ t, f t ∂ν₀) * ∫ s, g s ∂ν₁ := by
  rw [← (measurePreserving_prodEquiv2 ν₀ ν₁).integral_comp' (fun z ↦ f (z 0) * g (z 1))]
  simp_rw [prodEquiv2_apply_zero, prodEquiv2_apply_one]
  exact integral_prod_mul f g

private lemma integral_prodLaw2_coord0 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (f : ℝ → ℝ) :
    ∫ z, f (z 0) ∂prodLaw2 ν₀ ν₁ = ∫ t, f t ∂ν₀ := by
  have h := integral_prodLaw2_mul ν₀ ν₁ f (fun _ ↦ 1)
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  exact h

private lemma integral_prodLaw2_coord1 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁] (g : ℝ → ℝ) :
    ∫ z, g (z 1) ∂prodLaw2 ν₀ ν₁ = ∫ s, g s ∂ν₁ := by
  have h := integral_prodLaw2_mul ν₀ ν₁ (fun _ ↦ 1) g
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h
  exact h

private lemma abs_pow_le_one_add_pow_two_mul (t : ℝ) (k : ℕ) :
    |t| ^ k ≤ 1 + t ^ (2 * k) := by
  have ht2k : |t| ^ (2 * k) = t ^ (2 * k) := by
    rw [pow_mul, pow_mul, sq_abs]
  have hnn : 0 ≤ t ^ (2 * k) := by
    rw [← ht2k]
    positivity
  rcases le_total |t| 1 with hle | hge
  · have h1 : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) hle
    linarith
  · have hk : k ≤ 2 * k := by omega
    have h2 : |t| ^ k ≤ |t| ^ (2 * k) := pow_le_pow_right₀ hge hk
    rw [ht2k] at h2
    linarith

private lemma norm_fin2_le_add_abs (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ≤ |z 0| + |z 1| := by
  have hsq : ‖z‖ ^ 2 ≤ (|z 0| + |z 1|) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs]
    have hcross : 0 ≤ 2 * |z 0| * |z 1| := by positivity
    linarith
  have habs_nn : 0 ≤ |z 0| + |z 1| := by positivity
  nlinarith [norm_nonneg z]

private lemma add_pow_le_two_pow_mul {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (k : ℕ) :
    (a + b) ^ k ≤ (2 : ℝ) ^ k * (a ^ k + b ^ k) := by
  have hab : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ k ≤ (2 * max a b) ^ k := pow_le_pow_left₀ (by linarith) hab k
  have h2 : (max a b) ^ k ≤ a ^ k + b ^ k := by
    rcases le_total a b with hle | hle
    · rw [max_eq_right hle]
      linarith [pow_nonneg ha k]
    · rw [max_eq_left hle]
      linarith [pow_nonneg hb k]
  rw [mul_pow] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))

private lemma hasFiniteMomentsAllOrders_prodLaw2 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hν₀ : ∀ m : ℕ, Integrable (fun t : ℝ ↦ t ^ (2 * m)) ν₀)
    (hν₁ : ∀ m : ℕ, Integrable (fun s : ℝ ↦ s ^ (2 * m)) ν₁) :
    HasFiniteMomentsAllOrders (prodLaw2 ν₀ ν₁) := by
  rw [hasFiniteMomentsAllOrders_iff]
  intro k
  have hmp := measurePreserving_prodEquiv2 ν₀ ν₁
  rw [← hmp.integrable_comp_emb prodEquiv2.measurableEmbedding]
  have hdom : Integrable
      (fun p : ℝ × ℝ ↦ (2 : ℝ) ^ k * ((1 + p.1 ^ (2 * k)) + (1 + p.2 ^ (2 * k))))
      (ν₀.prod ν₁) := by
    have h0 : Integrable (fun p : ℝ × ℝ ↦ 1 + p.1 ^ (2 * k)) (ν₀.prod ν₁) :=
      (integrable_const (1 : ℝ)).add ((hν₀ k).comp_fst ν₁)
    have h1 : Integrable (fun p : ℝ × ℝ ↦ 1 + p.2 ^ (2 * k)) (ν₀.prod ν₁) :=
      (integrable_const (1 : ℝ)).add ((hν₁ k).comp_snd ν₀)
    exact (h0.add h1).const_mul ((2 : ℝ) ^ k)
  have hasm : AEStronglyMeasurable
      ((fun x : EuclideanSpace ℝ (Fin 2) ↦ ‖x‖ ^ k) ∘ prodEquiv2) (ν₀.prod ν₁) :=
    ((continuous_norm.pow k).aestronglyMeasurable).comp_measurable prodEquiv2.measurable
  refine hdom.mono' hasm (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (by positivity)]
  have hn := norm_fin2_le_add_abs (prodEquiv2 p)
  rw [prodEquiv2_apply_zero, prodEquiv2_apply_one] at hn
  have hp1 : ‖prodEquiv2 p‖ ^ k ≤ (|p.1| + |p.2|) ^ k :=
    pow_le_pow_left₀ (norm_nonneg _) hn k
  have hp2 := add_pow_le_two_pow_mul (abs_nonneg p.1) (abs_nonneg p.2) k
  have hp3 : |p.1| ^ k + |p.2| ^ k ≤ (1 + p.1 ^ (2 * k)) + (1 + p.2 ^ (2 * k)) :=
    add_le_add (abs_pow_le_one_add_pow_two_mul p.1 k) (abs_pow_le_one_add_pow_two_mul p.2 k)
  exact hp1.trans (hp2.trans (mul_le_mul_of_nonneg_left hp3 (by positivity)))

private lemma integrable_id_of_hasFiniteMomentsAllOrders {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hμ : HasFiniteMomentsAllOrders μ) :
    Integrable (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) μ := by
  have h1 : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖) μ := by
    simpa using (hasFiniteMomentsAllOrders_iff μ).mp hμ 1
  exact (integrable_norm_iff measurable_id.aestronglyMeasurable).mp h1

private lemma xStar_prodLaw2_eq_zero (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hmom : HasFiniteMomentsAllOrders (prodLaw2 ν₀ ν₁))
    (hm₀ : ∫ t, t ∂ν₀ = 0) (hm₁ : ∫ s, s ∂ν₁ = 0) :
    xStar (prodLaw2 ν₀ ν₁) = 0 := by
  have hid := integrable_id_of_hasFiniteMomentsAllOrders hmom
  ext a
  rw [xStar_apply (prodLaw2 ν₀ ν₁) hid a, PiLp.zero_apply]
  fin_cases a
  · simpa using (integral_prodLaw2_coord0 ν₀ ν₁ id).trans hm₀
  · simpa using (integral_prodLaw2_coord1 ν₀ ν₁ id).trans hm₁

private lemma moment2Matrix_prodLaw2_00 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment2Matrix (prodLaw2 ν₀ ν₁) 0 0 = ∫ t, t ^ 2 ∂ν₀ := by
  rw [moment2Matrix_apply, hx]
  simp only [PiLp.zero_apply, sub_zero, ← sq]
  exact integral_prodLaw2_coord0 ν₀ ν₁ (fun t ↦ t ^ 2)

private lemma moment2Matrix_prodLaw2_01 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) (hm₀ : ∫ t, t ∂ν₀ = 0) :
    moment2Matrix (prodLaw2 ν₀ ν₁) 0 1 = 0 := by
  rw [moment2Matrix_apply, hx]
  simp only [PiLp.zero_apply, sub_zero]
  rw [integral_prodLaw2_mul ν₀ ν₁ (fun t ↦ t) (fun s ↦ s)]
  simp [hm₀]

private lemma moment2Matrix_prodLaw2_10 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) (hm₀ : ∫ t, t ∂ν₀ = 0) :
    moment2Matrix (prodLaw2 ν₀ ν₁) 1 0 = 0 := by
  rw [moment2Matrix_symm, moment2Matrix_prodLaw2_01 ν₀ ν₁ hx hm₀]

private lemma moment2Matrix_prodLaw2_11 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment2Matrix (prodLaw2 ν₀ ν₁) 1 1 = ∫ s, s ^ 2 ∂ν₁ := by
  rw [moment2Matrix_apply, hx]
  simp only [PiLp.zero_apply, sub_zero, ← sq]
  exact integral_prodLaw2_coord1 ν₀ ν₁ (fun s ↦ s ^ 2)

private lemma moment4Tensor_prodLaw2_0000 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment4Tensor (prodLaw2 ν₀ ν₁) 0 0 0 0 = ∫ t, t ^ 4 ∂ν₀ := by
  rw [moment4Tensor_apply, hx]
  simp only [PiLp.zero_apply, sub_zero]
  have hpow : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 0 * z 0) =
      fun z ↦ (z 0) ^ 4 := by
    ext z
    ring
  rw [hpow]
  exact integral_prodLaw2_coord0 ν₀ ν₁ (fun t ↦ t ^ 4)

private lemma moment4Tensor_prodLaw2_0011 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment4Tensor (prodLaw2 ν₀ ν₁) 0 0 1 1 =
      (∫ t, t ^ 2 ∂ν₀) * ∫ s, s ^ 2 ∂ν₁ := by
  rw [moment4Tensor_apply, hx]
  simp only [PiLp.zero_apply, sub_zero]
  have hpow : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 1 * z 1) =
      fun z ↦ (z 0) ^ 2 * (z 1) ^ 2 := by
    ext z
    ring
  rw [hpow]
  exact integral_prodLaw2_mul ν₀ ν₁ (fun t ↦ t ^ 2) (fun s ↦ s ^ 2)

private lemma moment4Tensor_prodLaw2_1100 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment4Tensor (prodLaw2 ν₀ ν₁) 1 1 0 0 =
      (∫ t, t ^ 2 ∂ν₀) * ∫ s, s ^ 2 ∂ν₁ := by
  rw [moment4Tensor_apply, hx]
  simp only [PiLp.zero_apply, sub_zero]
  have hpow : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 0 * z 0) =
      fun z ↦ (z 0) ^ 2 * (z 1) ^ 2 := by
    ext z
    ring
  rw [hpow]
  exact integral_prodLaw2_mul ν₀ ν₁ (fun t ↦ t ^ 2) (fun s ↦ s ^ 2)

private lemma moment4Tensor_prodLaw2_1111 (ν₀ ν₁ : Measure ℝ)
    [IsProbabilityMeasure ν₀] [IsProbabilityMeasure ν₁]
    (hx : xStar (prodLaw2 ν₀ ν₁) = 0) :
    moment4Tensor (prodLaw2 ν₀ ν₁) 1 1 1 1 = ∫ s, s ^ 4 ∂ν₁ := by
  rw [moment4Tensor_apply, hx]
  simp only [PiLp.zero_apply, sub_zero]
  have hpow : (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 1 * z 1) =
      fun z ↦ (z 1) ^ 4 := by
    ext z
    ring
  rw [hpow]
  exact integral_prodLaw2_coord1 ν₀ ν₁ (fun s ↦ s ^ 4)

/-! ### Section 3: Standard Univariate Gaussian Moment Identities -/

private lemma integral_gaussianReal_std_mean :
    ∫ t : ℝ, t ∂gaussianReal 0 1 = 0 :=
  integral_id_gaussianReal

private lemma integral_gaussianReal_std_sq :
    ∫ t : ℝ, t ^ 2 ∂gaussianReal 0 1 = 1 := by
  have hvar := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  have heq := variance_eq_integral (X := fun x : ℝ ↦ x) (μ := gaussianReal 0 1) aemeasurable_id
  rw [heq, integral_id_gaussianReal] at hvar
  simpa using hvar

private lemma integral_gaussianReal_std_pow_three :
    ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = 0 := by
  have hmap : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
    have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rwa [neg_zero] at h
  have hT_cont : Continuous (fun t : ℝ ↦ -t) := by fun_prop
  have hf_cont : Continuous (fun t : ℝ ↦ t ^ 3) := continuous_pow 3
  have hint_eq : ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 = -∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 := by
    calc ∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1
        = ∫ t : ℝ, t ^ 3 ∂((gaussianReal 0 1).map (fun t : ℝ ↦ -t)) := by rw [hmap]
      _ = ∫ t : ℝ, (-t) ^ 3 ∂gaussianReal 0 1 :=
          integral_map hT_cont.aemeasurable hf_cont.aestronglyMeasurable
      _ = ∫ t : ℝ, -(t ^ 3) ∂gaussianReal 0 1 := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          ring
      _ = -∫ t : ℝ, t ^ 3 ∂gaussianReal 0 1 := integral_neg (fun t : ℝ ↦ t ^ 3)
  linarith

/-! ### Section 4: Non-Degenerate Isotropic Gaussian Intended-Domain Witness -/

private noncomputable def witnessF (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  10 + (1 / 2 : ℝ) * ((x 0 - 1 / 100) ^ 2 + (x 1) ^ 2)

private lemma witnessF_eq_quad2 : witnessF = quad2 10 (1 / 2) (1 / 100) (1 / 2) 0 := by
  ext x
  simp only [witnessF, quad2]
  ring

/-- Two-dimensional standard isotropic Gaussian probability measure $\mathcal{N}(\mathbf{0}, I_2)$
on $\mathbb{R}^2$. -/
noncomputable def witnessLaw : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (WithLp.equiv 2 (Fin 2 → ℝ)).symm

private lemma witnessLaw_eq_prodLaw2 :
    witnessLaw = prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) := by
  have hpi : (fun _ : Fin 2 ↦ gaussianReal 0 1) = ![gaussianReal 0 1, gaussianReal 0 1] := by
    ext i
    fin_cases i <;> rfl
  simp only [witnessLaw, prodLaw2, hpi]

private lemma isProbabilityMeasure_witnessLaw : IsProbabilityMeasure witnessLaw := by
  rw [witnessLaw_eq_prodLaw2]
  exact isProbabilityMeasure_prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1)

private lemma hasFiniteMomentsAllOrders_witnessLaw : HasFiniteMomentsAllOrders witnessLaw := by
  rw [witnessLaw_eq_prodLaw2]
  exact hasFiniteMomentsAllOrders_prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1)
    (fun m ↦ TauCeti.integrable_pow_gaussianReal 0 1 (2 * m))
    (fun m ↦ TauCeti.integrable_pow_gaussianReal 0 1 (2 * m))

private lemma xStar_witnessLaw : xStar witnessLaw = 0 := by
  rw [witnessLaw_eq_prodLaw2]
  exact xStar_prodLaw2_eq_zero (gaussianReal 0 1) (gaussianReal 0 1)
    (by rw [← witnessLaw_eq_prodLaw2]; exact hasFiniteMomentsAllOrders_witnessLaw)
    integral_gaussianReal_std_mean integral_gaussianReal_std_mean

private lemma witnessF_zero : witnessF 0 = 200001 / 20000 := by
  simp only [witnessF, PiLp.zero_apply]
  norm_num

private lemma witnessF_xStar : witnessF (xStar witnessLaw) = 200001 / 20000 := by
  rw [xStar_witnessLaw, witnessF_zero]

private lemma gradVec_witnessF_0 : gradVec witnessF 0 0 = -1 / 100 := by
  rw [witnessF_eq_quad2, gradVec_quad2_zero]
  simp only [PiLp.zero_apply]
  norm_num

private lemma gradVec_witnessF_1 : gradVec witnessF 0 1 = 0 := by
  rw [witnessF_eq_quad2, gradVec_quad2_one]
  simp only [PiLp.zero_apply]
  norm_num

private lemma hessianMatrix_witnessF_00 : hessianMatrix witnessF 0 0 0 = 1 := by
  rw [witnessF_eq_quad2, hessianMatrix_quad2_00]
  norm_num

private lemma hessianMatrix_witnessF_01 : hessianMatrix witnessF 0 0 1 = 0 := by
  rw [witnessF_eq_quad2, hessianMatrix_quad2_01]

private lemma hessianMatrix_witnessF_10 : hessianMatrix witnessF 0 1 0 = 0 := by
  rw [witnessF_eq_quad2, hessianMatrix_quad2_10]

private lemma hessianMatrix_witnessF_11 : hessianMatrix witnessF 0 1 1 = 1 := by
  rw [witnessF_eq_quad2, hessianMatrix_quad2_11]
  norm_num

private lemma moment2Matrix_witness_00 : moment2Matrix witnessLaw 0 0 = 1 := by
  have hx : xStar (prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1)) = 0 := by
    rw [← witnessLaw_eq_prodLaw2]
    exact xStar_witnessLaw
  rw [witnessLaw_eq_prodLaw2, moment2Matrix_prodLaw2_00 _ _ hx, integral_gaussianReal_std_sq]

private lemma moment2Matrix_witness_01 : moment2Matrix witnessLaw 0 1 = 0 := by
  have hx : xStar (prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1)) = 0 := by
    rw [← witnessLaw_eq_prodLaw2]
    exact xStar_witnessLaw
  rw [witnessLaw_eq_prodLaw2,
    moment2Matrix_prodLaw2_01 _ _ hx integral_gaussianReal_std_mean]

private lemma moment2Matrix_witness_10 : moment2Matrix witnessLaw 1 0 = 0 := by
  rw [moment2Matrix_symm, moment2Matrix_witness_01]

private lemma moment2Matrix_witness_11 : moment2Matrix witnessLaw 1 1 = 1 := by
  have hx : xStar (prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1)) = 0 := by
    rw [← witnessLaw_eq_prodLaw2]
    exact xStar_witnessLaw
  rw [witnessLaw_eq_prodLaw2, moment2Matrix_prodLaw2_11 _ _ hx, integral_gaussianReal_std_sq]

private lemma sigma1_witness : sigma1 witnessF witnessLaw = 1 / 10000 := by
  rw [sigma1_def, xStar_witnessLaw]
  simp only [Fin.sum_univ_two, gradVec_witnessF_0, gradVec_witnessF_1,
    moment2Matrix_witness_00, moment2Matrix_witness_01,
    moment2Matrix_witness_10, moment2Matrix_witness_11]
  norm_num

private lemma sigma2_witness : sigma2 witnessF witnessLaw = 2 := by
  rw [sigma2_def, xStar_witnessLaw]
  simp only [Fin.sum_univ_two, hessianMatrix_witnessF_00, hessianMatrix_witnessF_01,
    hessianMatrix_witnessF_10, hessianMatrix_witnessF_11,
    moment2Matrix_witness_00, moment2Matrix_witness_01,
    moment2Matrix_witness_10, moment2Matrix_witness_11]
  norm_num

private lemma moment3Tensor_witnessLaw (a b c : Fin 2) :
    moment3Tensor witnessLaw a b c = 0 := by
  rw [moment3Tensor_apply, xStar_witnessLaw, witnessLaw_eq_prodLaw2]
  simp only [PiLp.zero_apply, sub_zero]
  fin_cases a <;> fin_cases b <;> fin_cases c
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 0 * z 0
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 0) =
        fun z ↦ (z 0) ^ 3 by ext z; ring]
    rw [integral_prodLaw2_coord0 (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t ^ 3),
      integral_gaussianReal_std_pow_three]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 0 * z 1
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 0 * z 1) =
        fun z ↦ (z 0) ^ 2 * z 1 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t ^ 2) (fun s ↦ s),
      integral_gaussianReal_std_mean, mul_zero]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 * z 0
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1 * z 0) =
        fun z ↦ (z 0) ^ 2 * z 1 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t ^ 2) (fun s ↦ s),
      integral_gaussianReal_std_mean, mul_zero]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 0 * z 1 * z 1
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0 * z 1 * z 1) =
        fun z ↦ z 0 * (z 1) ^ 2 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t) (fun s ↦ s ^ 2),
      integral_gaussianReal_std_mean, zero_mul]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 1 * z 0 * z 0
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 0 * z 0) =
        fun z ↦ (z 0) ^ 2 * z 1 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t ^ 2) (fun s ↦ s),
      integral_gaussianReal_std_mean, mul_zero]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 1 * z 0 * z 1
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 0 * z 1) =
        fun z ↦ z 0 * (z 1) ^ 2 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t) (fun s ↦ s ^ 2),
      integral_gaussianReal_std_mean, zero_mul]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 1 * z 1 * z 0
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 0) =
        fun z ↦ z 0 * (z 1) ^ 2 by ext z; ring]
    rw [integral_prodLaw2_mul (gaussianReal 0 1) (gaussianReal 0 1) (fun t ↦ t) (fun s ↦ s ^ 2),
      integral_gaussianReal_std_mean, zero_mul]
  · change ∫ z : EuclideanSpace ℝ (Fin 2), z 1 * z 1 * z 1
        ∂prodLaw2 (gaussianReal 0 1) (gaussianReal 0 1) = 0
    rw [show (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1 * z 1 * z 1) =
        fun z ↦ (z 1) ^ 3 by ext z; ring]
    rw [integral_prodLaw2_coord1 (gaussianReal 0 1) (gaussianReal 0 1) (fun s ↦ s ^ 3),
      integral_gaussianReal_std_pow_three]

private lemma sigma3_witness : sigma3 witnessF witnessLaw = 0 := by
  simp only [sigma3_def, moment3Tensor_witnessLaw, mul_zero, Finset.sum_const_zero]

private lemma sigma3Prime_witness : sigma3Prime witnessF witnessLaw = 0 := by
  simp only [sigma3Prime_def, moment3Tensor_witnessLaw, mul_zero, Finset.sum_const_zero]

private lemma sigma4_witness : sigma4 witnessF witnessLaw = 0 := by
  rw [witnessF_eq_quad2]
  exact sigma4_quad2 10 (1 / 2) (1 / 100) (1 / 2) 0 witnessLaw

private lemma sigma12_witness : sigma12 witnessF witnessLaw = 1 / 10000 := by
  rw [sigma12_def, xStar_witnessLaw]
  simp only [Fin.sum_univ_two, gradVec_witnessF_0, gradVec_witnessF_1,
    hessianMatrix_witnessF_00, hessianMatrix_witnessF_01,
    hessianMatrix_witnessF_10, hessianMatrix_witnessF_11,
    moment2Matrix_witness_00, moment2Matrix_witness_01,
    moment2Matrix_witness_10, moment2Matrix_witness_11]
  norm_num

/-- The two-dimensional standard isotropic Gaussian witness law $\mathcal{N}(\mathbf{0}, I_2)$
is point-symmetric about its mean $\mathbf{x}^* = \mathbf{0}$. -/
theorem isSymmetricAbout_witnessLaw :
    IsSymmetricAbout witnessLaw (xStar witnessLaw) := by
  rw [isSymmetricAbout_iff, xStar_witnessLaw]
  have hneg_fn :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦
          (2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) - x) =
        fun x : EuclideanSpace ℝ (Fin 2) ↦ -x := by
    funext x
    rw [smul_zero, zero_sub]
  rw [hneg_fn]
  have hmap1 : (gaussianReal 0 1).map (fun t : ℝ ↦ -t) = gaussianReal 0 1 := by
    have h := ProbabilityTheory.gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
    rwa [neg_zero] at h
  have hneg1_cont : Continuous (fun t : ℝ ↦ -t) := by fun_prop
  have hmp1 : MeasurePreserving (fun t : ℝ ↦ -t) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨hneg1_cont.measurable, hmap1⟩
  have hmp_prod :
      MeasurePreserving (Prod.map (fun t : ℝ ↦ -t) (fun t : ℝ ↦ -t))
        ((gaussianReal 0 1).prod (gaussianReal 0 1))
        ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
    hmp1.prod hmp1
  have hmp_equiv := measurePreserving_prodEquiv2 (gaussianReal 0 1) (gaussianReal 0 1)
  have hneg2_cont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) := continuous_neg
  have hcomp :
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ∘ prodEquiv2 =
        prodEquiv2 ∘ Prod.map (fun t : ℝ ↦ -t) (fun t : ℝ ↦ -t) := by
    funext p
    ext a
    fin_cases a
    · change -(prodEquiv2 p 0) = prodEquiv2 (-p.1, -p.2) 0
      rw [prodEquiv2_apply_zero, prodEquiv2_apply_zero]
    · change -(prodEquiv2 p 1) = prodEquiv2 (-p.1, -p.2) 1
      rw [prodEquiv2_apply_one, prodEquiv2_apply_one]
  calc
    Measure.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) witnessLaw
      = Measure.map (fun x : EuclideanSpace ℝ (Fin 2) ↦ -x)
          (Measure.map prodEquiv2 ((gaussianReal 0 1).prod (gaussianReal 0 1))) := by
        rw [witnessLaw_eq_prodLaw2, ← hmp_equiv.map_eq]
    _ = Measure.map ((fun x : EuclideanSpace ℝ (Fin 2) ↦ -x) ∘ prodEquiv2)
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) :=
        Measure.map_map hneg2_cont.measurable prodEquiv2.measurable
    _ = Measure.map (prodEquiv2 ∘ Prod.map (fun t : ℝ ↦ -t) (fun t : ℝ ↦ -t))
          ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [hcomp]
    _ = Measure.map prodEquiv2
          (Measure.map (Prod.map (fun t : ℝ ↦ -t) (fun t : ℝ ↦ -t))
            ((gaussianReal 0 1).prod (gaussianReal 0 1))) :=
        (Measure.map_map prodEquiv2.measurable hmp_prod.measurable).symm
    _ = Measure.map prodEquiv2 ((gaussianReal 0 1).prod (gaussianReal 0 1)) := by
        rw [hmp_prod.map_eq]
    _ = witnessLaw := by
        rw [hmp_equiv.map_eq, ← witnessLaw_eq_prodLaw2]

/-- Non-degenerate two-dimensional isotropic Gaussian intended-domain witness: for
$\mu = \mathcal{N}(\mathbf{0}, I_2)$ and the strongly convex positive quadratic function
$F(\mathbf{x}) = 10 + \frac{1}{2}((x^0 - \frac{1}{100})^2 + (x^1)^2)$ with $C_K = 1$, all
standing regularity, positivity, symmetry, and moment hypotheses hold jointly alongside
$\sigma_1 > 0$, $\sigma_2 > 0$, and all strict asymptotic variance inequalities for shifting and
scaling debiasing. -/
theorem exists_intended_domain_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : Measure (EuclideanSpace ℝ (Fin 2))) (C_K : ℝ),
      IsProbabilityMeasure μ ∧
      0 < C_K ∧
      HasBoundedFourthDeriv F ∧
      IsConvexWithBoundedFourthDeriv F ∧
      HasFiniteMomentsUpTo8 μ ∧
      HasFiniteMomentsAllOrders μ ∧
      IsSymmetricAbout μ (xStar μ) ∧
      HasPositiveLowerBound F ∧
      0 < sigma1 F μ ∧
      0 < sigma2 F μ ∧
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ - sigma1 F μ / C_K ∧
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
        2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma12 F μ / F (xStar μ) -
        3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K ∧
      0 < (sigma2 F μ) ^ 2 / 4 + sigma3 F μ + sigma4 F μ +
        2 * sigma3Prime F μ / F (xStar μ) + 4 * sigma1 F μ * sigma2 F μ / F (xStar μ) -
        3 * (sigma1 F μ) ^ 2 / (F (xStar μ)) ^ 2 - sigma1 F μ / C_K := by
  have hconv : IsConvexWithBoundedFourthDeriv witnessF := by
    rw [witnessF_eq_quad2]
    exact isConvexWithBoundedFourthDeriv_quad2 (by norm_num) (by norm_num)
  refine ⟨witnessF, witnessLaw, 1, isProbabilityMeasure_witnessLaw, zero_lt_one,
    hconv.hasBoundedFourthDeriv, hconv,
    hasFiniteMomentsAllOrders_witnessLaw.hasFiniteMomentsUpTo8,
    hasFiniteMomentsAllOrders_witnessLaw, isSymmetricAbout_witnessLaw,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [witnessF_eq_quad2]
    exact hasPositiveLowerBound_quad2 (by norm_num) (by norm_num) (by norm_num)
  · rw [sigma1_witness]
    norm_num
  · rw [sigma2_witness]
    norm_num
  · rw [sigma1_witness, sigma2_witness, sigma3_witness, sigma4_witness]
    norm_num
  · rw [sigma1_witness, sigma2_witness, sigma3_witness, sigma4_witness,
      sigma3Prime_witness, sigma12_witness, witnessF_xStar]
    norm_num
  · rw [sigma1_witness, sigma2_witness, sigma3_witness, sigma4_witness,
      sigma3Prime_witness, witnessF_xStar]
    norm_num

end Papers.arxiv_2208_07996

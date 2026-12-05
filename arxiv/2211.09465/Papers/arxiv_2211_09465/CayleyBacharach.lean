module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Audie Warren, "Incidences of Cubic Curves
   in Finite Fields", arXiv:2211.09465, https://arxiv.org/abs/2211.09465. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Papers.arxiv_2211_09465.PlaneCurve

import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Projective Dualization, Cayley–Bacharach Conditions, and Dual Line Multiplicity

This module formalizes Section 2.2 ("Bounding $C_{k,S}$") of Audie Warren's *Incidences of Cubic
Curves in Finite Fields* (`arxiv-2211.09465`) over an arbitrary field `F`: projective dualization to
$\mathbb{P}^9(F)$, point hyperplanes $\pi_q$ and multi-point subspaces $\pi_S$, characteristic-free
`7`- and `8`-point independent cubic conditions, the `2`-flat intersection dichotomy, and the dual
line multiplicity `≤ 2` and `(k - 7) / 2` richness transfer.

## Main declarations

- `AffinePlaneCurve.CubicCoeffSpace`, `AffinePlaneCurve.finrank_cubicCoeffSpace`,
  `AffinePlaneCurve.dualPoint`, `AffinePlaneCurve.dualPoint_injective`,
  `AffinePlaneCurve.dualPointEquiv`, `AffinePlaneCurve.evalAtLinear`,
  `AffinePlaneCurve.pointHyperplane`, `AffinePlaneCurve.finrank_pointHyperplane`,
  `AffinePlaneCurve.one_le_degree_of_mem_pointHyperplane`, `AffinePlaneCurve.jointEvalLinear`,
  `AffinePlaneCurve.vanishingSubmodule`, `AffinePlaneCurve.pointsSubspace`,
  `AffinePlaneCurve.pointsSubspace_eq_biInf_pointHyperplane`,
  `AffinePlaneCurve.coe_pointsSubspace_eq_image_dualPointEquiv`.
- `AffinePlaneCurve.ImposesIndependentCubicConditions`,
  `AffinePlaneCurve.imposesIndependentCubicConditions_iff_surjective`,
  `AffinePlaneCurve.imposesIndependentCubicConditions_of_card_seven`,
  `AffinePlaneCurve.finrank_pointsSubspace_of_card_seven`,
  `AffinePlaneCurve.imposesIndependentCubicConditions_of_card_eight`,
  `AffinePlaneCurve.finrank_pointsSubspace_of_card_eight`.
- `AffinePlaneCurve.finrank_pointsSubspace_eq_three_or_richCurvesThrough_eq_empty`,
  `AffinePlaneCurve.isCubic_of_mem_pointsSubspace_of_richCurvesThrough_nonempty`,
  `AffinePlaneCurve.incidentPointsOutside`, `AffinePlaneCurve.dualLine`,
  `AffinePlaneCurve.mem_dualLine_dualPoint_iff_of_mem_richCurvesThrough`,
  `AffinePlaneCurve.dualLineFamily`, `AffinePlaneCurve.card_dualLineFamily_le`,
  `AffinePlaneCurve.dualLine_le_and_finrank_eq_two`,
  `AffinePlaneCurve.dualLineFamily_le_and_finrank_eq_two`,
  `AffinePlaneCurve.ncard_dualLine_fiber_le_two`,
  `AffinePlaneCurve.div_two_sub_seven_le_ncard_dualLineFamily`,
  `AffinePlaneCurve.richness_dualPoint_in_dualLineFamily`.

## Source correspondence

`cubicpaper.tex`, Section 2.2: lines 99–108 (`dualPoint`,
`pointHyperplane`, `pointsSubspace`, `coe_pointsSubspace_eq_image_dualPointEquiv`),
 lines 109–125,  lines 113–120, and
lines 127–136 (`dualLine`, `mem_dualLine_dualPoint_iff_of_mem_richCurvesThrough`, `dualLineFamily`,
`ncard_dualLine_fiber_le_two`, `div_two_sub_seven_le_ncard_dualLineFamily`,
`richness_dualPoint_in_dualLineFamily`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2211_09465

namespace AffinePlaneCurve

/-! ### 1. Projective Dualization to $\mathbb{P}^9(F)$ -/

/-- The `10`-dimensional `F`-submodule of bivariate polynomials in `MvPolynomial (Fin 2) F` of
total degree at most `3`. -/
noncomputable abbrev CubicCoeffSpace (F : Type*) [Field F] : Submodule F (MvPolynomial (Fin 2) F) :=
  MvPolynomial.restrictTotalDegree (Fin 2) F 3

/-- `CubicCoeffSpace F` has dimension `10` over `F` (`Nat.choose (3 + 2) 2 = 10`). -/
theorem finrank_cubicCoeffSpace (F : Type*) [Field F] :
    Module.finrank F (CubicCoeffSpace F) = 10 := by
  rw [TauCeti.finrank_restrictTotalDegree (Fin 2) F 3, Fintype.card_fin]; decide

/-- Finite-dimensionality of `CubicCoeffSpace F` over any field `F`. -/
scoped instance instFiniteDimensionalCubicCoeffSpace (F : Type*) [Field F] :
    FiniteDimensional F (CubicCoeffSpace F) :=
  Module.finite_of_finrank_pos (by rw [finrank_cubicCoeffSpace]; omega)

/-- Sends an affine plane curve `γ` of degree at most `3` to its coefficient point $\phi(\gamma)$
in `Projectivization F (CubicCoeffSpace F)`. -/
noncomputable def dualPoint {F : Type*} [Field F] (γ : AffinePlaneCurve F) (hγ : γ.degree ≤ 3) :
    Projectivization F (CubicCoeffSpace F) :=
  Projectivization.mk F
    ⟨γ.projPoly.rep,
      (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 γ.projPoly.rep).mpr (γ.degree_def ▸ hγ)⟩
    (fun h0 ↦ γ.projPoly.rep_ne_zero (congrArg Subtype.val h0))

/-- Definitional expansion of `AffinePlaneCurve.dualPoint`. -/
theorem dualPoint_def {F : Type*} [Field F] (γ : AffinePlaneCurve F) (hγ : γ.degree ≤ 3) :
    dualPoint γ hγ = Projectivization.mk F
      ⟨γ.projPoly.rep,
        (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 γ.projPoly.rep).mpr (γ.degree_def ▸ hγ)⟩
      (fun h0 ↦ γ.projPoly.rep_ne_zero (congrArg Subtype.val h0)) := rfl

@[simp, grind =] theorem dualPoint_ofPoly {F : Type*} [Field F] (f : MvPolynomial (Fin 2) F)
    (hf : f ≠ 0) (hγ : (ofPoly f hf).degree ≤ 3) :
    dualPoint (ofPoly f hf) hγ = Projectivization.mk F
      ⟨f, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 f).mpr ((degree_ofPoly f hf).symm ▸ hγ)⟩
      (fun h0 ↦ hf (congrArg Subtype.val h0)) := by
  rw [dualPoint_def, Projectivization.mk_eq_mk_iff]
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep F f hf; exact ⟨u, Subtype.ext hu⟩

/-- The dualization map `dualPoint` is injective on curves of degree at most `3`. -/
theorem dualPoint_injective {F : Type*} [Field F] {γ₁ γ₂ : AffinePlaneCurve F}
    {hγ₁ : γ₁.degree ≤ 3} {hγ₂ : γ₂.degree ≤ 3} (h : dualPoint γ₁ hγ₁ = dualPoint γ₂ hγ₂) :
    γ₁ = γ₂ := by
  have hmap := congrArg
    (Projectivization.map (CubicCoeffSpace F).subtype (CubicCoeffSpace F).injective_subtype) h
  rw [dualPoint_def, dualPoint_def, Projectivization.map_mk, Projectivization.map_mk] at hmap
  change Projectivization.mk F γ₁.projPoly.rep γ₁.projPoly.rep_ne_zero =
    Projectivization.mk F γ₂.projPoly.rep γ₂.projPoly.rep_ne_zero at hmap
  rw [γ₁.projPoly.mk_rep, γ₂.projPoly.mk_rep] at hmap; exact AffinePlaneCurve.ext hmap

/-- Canonical equivalence between affine plane curves of degree at most `3` and points of
`Projectivization F (CubicCoeffSpace F)`. -/
noncomputable def dualPointEquiv (F : Type*) [Field F] :
    {γ : AffinePlaneCurve F // γ.degree ≤ 3} ≃ Projectivization F (CubicCoeffSpace F) where
  toFun γ := dualPoint γ.1 γ.2
  invFun x :=
    ⟨⟨Projectivization.map (CubicCoeffSpace F).subtype (CubicCoeffSpace F).injective_subtype x⟩, by
      induction x using Projectivization.ind with | h v hv =>
        rw [Projectivization.map_mk]
        change (ofPoly ((CubicCoeffSpace F).subtype v) _).degree ≤ 3
        rw [degree_ofPoly]; exact (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 v.1).mp v.2⟩
  left_inv γ := Subtype.ext <| AffinePlaneCurve.ext <| by
    dsimp only; rw [dualPoint_def, Projectivization.map_mk]; exact γ.1.projPoly.mk_rep
  right_inv x := Projectivization.map_injective (CubicCoeffSpace F).subtype
      (CubicCoeffSpace F).injective_subtype <| by
    dsimp only; rw [dualPoint_def, Projectivization.map_mk]
    exact (Projectivization.map _ (CubicCoeffSpace F).injective_subtype x).mk_rep

@[simp, grind =] theorem dualPointEquiv_apply {F : Type*} [Field F]
    (γ : {γ : AffinePlaneCurve F // γ.degree ≤ 3}) : dualPointEquiv F γ = dualPoint γ.1 γ.2 := rfl

/-- Every curve recovered via `(dualPointEquiv F).symm` has degree at most `3`. -/
theorem degree_dualPointEquiv_symm_le {F : Type*} [Field F]
    (x : Projectivization F (CubicCoeffSpace F)) :
    ((dualPointEquiv F).symm x : AffinePlaneCurve F).degree ≤ 3 := ((dualPointEquiv F).symm x).2

@[simp, grind =] theorem dualPoint_dualPointEquiv_symm {F : Type*} [Field F]
    (x : Projectivization F (CubicCoeffSpace F))
    (h : ((dualPointEquiv F).symm x : AffinePlaneCurve F).degree ≤ 3) :
    dualPoint ((dualPointEquiv F).symm x : AffinePlaneCurve F) h = x :=
  (dualPointEquiv F).apply_symm_apply x

/-! ### 2. Point Hyperplanes $\pi_q$ and Multi-Point Subspaces $\pi_S = \phi(\Gamma_S)$ -/

variable {F : Type*} [Field F]

/-- Linear functional on `CubicCoeffSpace F` evaluating a bivariate polynomial at `q ∈ F × F`. -/
noncomputable def evalAtLinear (q : F × F) : CubicCoeffSpace F →ₗ[F] F where
  toFun f := MvPolynomial.eval ![q.1, q.2] f.1
  map_add' f g := by simp
  map_smul' c f := by simp [Algebra.smul_def, MvPolynomial.algebraMap_eq]

/-- Definitional expansion of `AffinePlaneCurve.evalAtLinear`. -/
theorem evalAtLinear_def (q : F × F) (f : CubicCoeffSpace F) :
    evalAtLinear q f = MvPolynomial.eval ![q.1, q.2] f.1 := rfl

@[simp, grind =] theorem evalAtLinear_apply (q : F × F) (f : CubicCoeffSpace F) :
    evalAtLinear q f = MvPolynomial.eval ![q.1, q.2] f.1 := rfl

/-- Projective hyperplane $\pi_q \subseteq \mathbb{P}^9(F)$ of curves passing through `q`. -/
noncomputable def pointHyperplane (q : F × F) : Projectivization.Subspace F (CubicCoeffSpace F) :=
  (LinearMap.ker (evalAtLinear q)).projectivization

/-- Definitional expansion of `AffinePlaneCurve.pointHyperplane`. -/
theorem pointHyperplane_def (q : F × F) :
    pointHyperplane q = (LinearMap.ker (evalAtLinear q)).projectivization := rfl

/-- For every `q ∈ F × F`, `(pointHyperplane q).submodule` has dimension `9` over `F`. -/
theorem finrank_pointHyperplane (q : F × F) :
    Module.finrank F (pointHyperplane q).submodule = 9 := by
  rw [pointHyperplane_def, Projectivization.Subspace.submodule.apply_symm_apply]
  have hsurj : Function.Surjective (evalAtLinear q) := fun c ↦
    ⟨c • ⟨1, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 1).mpr (by simp)⟩, by simp⟩
  have := LinearMap.finrank_range_add_finrank_ker (evalAtLinear q)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    finrank_cubicCoeffSpace] at this; omega
/-- Every curve `γ` (`γ.degree ≤ 3`) in `pointHyperplane q` passes through `q`. -/
@[simp, grind =] theorem mem_pointHyperplane_dualPoint_iff {γ : AffinePlaneCurve F}
    {hγ : γ.degree ≤ 3} {q : F × F} : dualPoint γ hγ ∈ pointHyperplane q ↔ q ∈ γ := by
  rw [pointHyperplane_def, dualPoint_def, Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker,
    evalAtLinear_apply, eval_rep_eq_zero_iff]
/-- Any curve `γ` (`γ.degree ≤ 3`) whose dual point lies in `pointHyperplane q` has degree `≥ 1`. -/
theorem one_le_degree_of_mem_pointHyperplane {γ : AffinePlaneCurve F} {hγ : γ.degree ≤ 3}
    {q : F × F} (hq : dualPoint γ hγ ∈ pointHyperplane q) : 1 ≤ γ.degree := by
  by_contra hlt
  have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (by rw [← γ.degree_def]; omega)
  have hev := eval_rep_eq_zero_iff.mpr (mem_pointHyperplane_dualPoint_iff.mp hq)
  rw [hC, MvPolynomial.eval_C] at hev; exact γ.projPoly.rep_ne_zero (by rw [hC, hev, map_zero])
/-- Joint evaluation linear map sending `f ∈ CubicCoeffSpace F` to its restriction `(↥S → F)`. -/
noncomputable def jointEvalLinear (S : Finset (F × F)) : CubicCoeffSpace F →ₗ[F] (↥S → F) :=
  LinearMap.pi fun q : ↥S ↦ evalAtLinear q.1
/-- Definitional expansion of `AffinePlaneCurve.jointEvalLinear`. -/
theorem jointEvalLinear_def (S : Finset (F × F)) :
    jointEvalLinear S = LinearMap.pi fun q : ↥S ↦ evalAtLinear q.1 := rfl
/-- Evaluates `jointEvalLinear S f` at `q : ↥S`. -/
@[simp, grind =] theorem jointEvalLinear_apply (S : Finset (F × F)) (f : CubicCoeffSpace F)
    (q : ↥S) : jointEvalLinear S f q = MvPolynomial.eval ![q.1.1, q.1.2] f.1 := rfl
/-- Submodule of `CubicCoeffSpace F` consisting of polynomials vanishing at every point of `S`. -/
noncomputable def vanishingSubmodule (S : Finset (F × F)) : Submodule F (CubicCoeffSpace F) :=
  LinearMap.ker (jointEvalLinear S)
/-- Definitional expansion of `AffinePlaneCurve.vanishingSubmodule`. -/
theorem vanishingSubmodule_def (S : Finset (F × F)) :
    vanishingSubmodule S = LinearMap.ker (jointEvalLinear S) := rfl
/-- Membership in `vanishingSubmodule S` via vanishing at every `q ∈ S`. -/
@[simp, grind =] theorem mem_vanishingSubmodule_iff {S : Finset (F × F)} {f : CubicCoeffSpace F} :
    f ∈ vanishingSubmodule S ↔ ∀ q ∈ S, MvPolynomial.eval ![q.1, q.2] f.1 = 0 := by
  simp [vanishingSubmodule_def, LinearMap.mem_ker, funext_iff]
/-- Projective subspace $\pi_S = \phi(\Gamma_S) \subseteq \mathbb{P}^9(F)$ of curves through `S`. -/
noncomputable def pointsSubspace (S : Finset (F × F)) :
    Projectivization.Subspace F (CubicCoeffSpace F) := (vanishingSubmodule S).projectivization
/-- Definitional expansion of `AffinePlaneCurve.pointsSubspace`. -/
theorem pointsSubspace_def (S : Finset (F × F)) :
    pointsSubspace S = (vanishingSubmodule S).projectivization := rfl

/-- `pointsSubspace S` equals the intersection `⨅ q ∈ S, pointHyperplane q`. -/
theorem pointsSubspace_eq_biInf_pointHyperplane (S : Finset (F × F)) :
    pointsSubspace S = ⨅ q ∈ S, pointHyperplane q := by
  apply Projectivization.Subspace.submodule.injective
  rw [pointsSubspace_def, Projectivization.Subspace.submodule.apply_symm_apply, map_iInf]
  ext f; simp only [mem_vanishingSubmodule_iff, Submodule.mem_iInf, map_iInf, pointHyperplane_def,
    Projectivization.Subspace.submodule.apply_symm_apply, LinearMap.mem_ker, evalAtLinear_apply]

@[simp, grind =] theorem mem_pointsSubspace_dualPoint_iff {γ : AffinePlaneCurve F}
    {hγ : γ.degree ≤ 3} {S : Finset (F × F)} :
    dualPoint γ hγ ∈ pointsSubspace S ↔ ∀ q ∈ S, q ∈ γ := by
  rw [pointsSubspace_def, dualPoint_def, Submodule.mk_mem_projectivization_iff,
    mem_vanishingSubmodule_iff]; simp only [eval_rep_eq_zero_iff]

/-- The carrier of `pointsSubspace S` is the image under `dualPointEquiv F` of all curves of
degree at most `3` passing through every point of `S` ($\phi(\Gamma_S) = \pi_S$). -/
theorem coe_pointsSubspace_eq_image_dualPointEquiv (S : Finset (F × F)) :
    (pointsSubspace S : Set (Projectivization F (CubicCoeffSpace F))) =
      dualPointEquiv F '' {γ : {γ : AffinePlaneCurve F // γ.degree ≤ 3} | ∀ q ∈ S, q ∈ γ.1} := by
  ext x
  refine ⟨fun hx ↦ ⟨(dualPointEquiv F).symm x, ?_, (dualPointEquiv F).apply_symm_apply x⟩,
    fun ⟨γ, hγ, hx⟩ ↦ hx ▸ (mem_pointsSubspace_dualPoint_iff (hγ := γ.2)).mpr hγ⟩
  exact mem_pointsSubspace_dualPoint_iff.mp
    ((dualPoint_dualPointEquiv_symm x (degree_dualPointEquiv_symm_le x)).symm ▸ hx)

/-! ### 3. Independent Cubic Conditions for `7` and `8` Points -/

section IndependentConditions

open FiniteFieldIncidence

/-- `S ⊆ F × F` imposes independent conditions on cubics when
`Module.finrank F (vanishingSubmodule S) + S.card = 10`. -/
def ImposesIndependentCubicConditions (S : Finset (F × F)) : Prop :=
  Module.finrank F (vanishingSubmodule S) + S.card = 10

/-- Definitional expansion of `AffinePlaneCurve.ImposesIndependentCubicConditions`. -/
theorem imposesIndependentCubicConditions_def (S : Finset (F × F)) :
    ImposesIndependentCubicConditions S ↔
      Module.finrank F (vanishingSubmodule S) + S.card = 10 := Iff.rfl

@[simp, grind =] theorem imposesIndependentCubicConditions_iff_surjective {S : Finset (F × F)} :
    ImposesIndependentCubicConditions S ↔ Function.Surjective (jointEvalLinear S) := by
  rw [imposesIndependentCubicConditions_def, ← LinearMap.range_eq_top]
  have hrk := LinearMap.finrank_range_add_finrank_ker (jointEvalLinear S)
  rw [← vanishingSubmodule_def, finrank_cubicCoeffSpace] at hrk
  have hcod : Module.finrank F (↥S → F) = S.card := by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
  refine ⟨fun h ↦ Submodule.eq_top_of_finrank_eq (by omega), fun h ↦ ?_⟩
  rw [h, finrank_top, hcod] at hrk; omega

private lemma card_filter_affineLine_le_four {S : Finset (F × F)}
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ)
    (ℓ : AffineLine F) [DecidablePred ℓ.mem] : (S.filter ℓ.mem).card ≤ 4 := by
  by_contra! h5; obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq h5
  exact hnocol ⟨ofAffineLine ℓ, T, isLine_ofAffineLine ℓ, hTsub.trans (Finset.filter_subset _ _),
    hTcard, fun q hq ↦ mem_ofAffineLine_iff.mpr (Finset.mem_filter.mp (hTsub hq)).2⟩

private lemma exists_cubicCoeff_of_three_lines (ℓ₁ ℓ₂ ℓ₃ : AffineLine F) :
    ∃ f : CubicCoeffSpace F,
      ∀ x : F × F, evalAtLinear x f = 0 ↔ ℓ₁.mem x ∨ ℓ₂.mem x ∨ ℓ₃.mem x := by
  let p := linePoly ℓ₁ * linePoly ℓ₂ * linePoly ℓ₃
  have hp12 := mul_ne_zero (linePoly_ne_zero ℓ₁) (linePoly_ne_zero ℓ₂)
  have hdeg : p.totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hp12 (linePoly_ne_zero ℓ₃),
      MvPolynomial.totalDegree_mul_of_isDomain (linePoly_ne_zero ℓ₁) (linePoly_ne_zero ℓ₂),
      totalDegree_linePoly, totalDegree_linePoly, totalDegree_linePoly]
  refine ⟨⟨p, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 p).mpr hdeg.le⟩, fun x ↦ ?_⟩
  simp only [evalAtLinear_apply, p, map_mul, mul_eq_zero, eval_linePoly_eq_zero_iff, or_assoc]

private lemma exists_line_mem_not_mem {r q : F × F} (hne : r ≠ q) :
    ∃ ℓ : AffineLine F, ℓ.mem r ∧ ¬ ℓ.mem q := by
  by_cases h1 : r.1 = q.1
  · exact ⟨.nonVertical 0 r.2, by simp, by simp [Ne.symm fun h2 ↦ hne (Prod.ext h1 h2)]⟩
  · exact ⟨.vertical r.1, rfl, Ne.symm h1⟩

private lemma exists_line_cover_le_one_avoid (q : F × F) (R : Finset (F × F))
    (hcard : R.card ≤ 1) (hq : q ∉ R) :
    ∃ ℓ : AffineLine F, (∀ x ∈ R, ℓ.mem x) ∧ ¬ ℓ.mem q := by
  rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · exact ⟨.vertical (q.1 + 1), by simp,
      fun h ↦ one_ne_zero (add_left_cancel ((add_zero q.1).trans h)).symm⟩
  · obtain ⟨ℓ, hℓr, hℓq⟩ := exists_line_mem_not_mem (fun h : r = q ↦ hq (h ▸ hr))
    exact ⟨ℓ, fun x hx ↦ Finset.card_le_one.mp hcard x hx r hr ▸ hℓr, hℓq⟩

private lemma not_mem_lineThrough_of_not_mem_lineThrough [DecidableEq F] {q a b : F × F}
    (haq : a ≠ q) (hb : ¬ (lineThrough q a).mem b) : ¬ (lineThrough a b).mem q := fun hmem ↦
  hb <| (eq_of_mem_of_mem_of_ne haq (right_mem_lineThrough q a) (left_mem_lineThrough q a)
    (left_mem_lineThrough a b) hmem) ▸ right_mem_lineThrough a b

private lemma two_le_card_filter_lineThrough [DecidableEq F] {R : Finset (F × F)} {a b : F × F}
    (hab : a ≠ b) (ha : a ∈ R) (hb : b ∈ R) : 2 ≤ (R.filter (lineThrough a b).mem).card := by
  rw [← Finset.card_pair hab]; refine Finset.card_le_card fun x hx ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx; rcases hx with h | h <;> subst x <;>
    simp [Finset.mem_filter, ha, hb, left_mem_lineThrough, right_mem_lineThrough]

private lemma peel_line_avoid_of_two_lt_card [DecidableEq F] {q : F × F} {T : Finset (F × F)}
    (hgt : 2 < T.card) (hqT : q ∉ T)
    (hle2 : ∀ L : AffineLine F, L.mem q → (T.filter L.mem).card ≤ 2) :
    ∃ m : AffineLine F, ¬ m.mem q ∧ (T.filter fun x ↦ ¬ m.mem x).card ≤ T.card - 2 := by
  obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let L₀ := lineThrough q x₀
  have hL₀_le2 : (T.filter L₀.mem).card ≤ 2 := hle2 L₀ (left_mem_lineThrough q x₀)
  have hne_not : (T.filter fun x ↦ ¬ L₀.mem x).Nonempty := Finset.card_pos.mp <| by
    have := Finset.card_filter_add_card_filter_not L₀.mem (s := T); omega
  obtain ⟨y₀, hy₀_mem⟩ := hne_not; obtain ⟨hy₀, hy₀L₀⟩ := Finset.mem_filter.mp hy₀_mem
  have hxy₀ : x₀ ≠ y₀ := fun e ↦ hy₀L₀ (e ▸ right_mem_lineThrough q x₀)
  let m := lineThrough x₀ y₀
  have hm_ge2 : 2 ≤ (T.filter m.mem).card := two_le_card_filter_lineThrough hxy₀ hx₀ hy₀
  refine ⟨m, not_mem_lineThrough_of_not_mem_lineThrough (fun e ↦ hqT (e ▸ hx₀)) hy₀L₀, ?_⟩
  have : (T.filter m.mem).card + (T.filter fun x ↦ ¬ m.mem x).card = T.card :=
    Finset.card_filter_add_card_filter_not m.mem (s := T)
  omega

private lemma four_point_swap [DecidableEq F] {q a b c d : F × F} {R : Finset (F × F)}
    (hq : q ∉ R) (hR : R = {a, b, c, d}) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d)
    (hle2 : ∀ L : AffineLine F, L.mem q → (R.filter L.mem).card ≤ 2)
    (hmemq : (lineThrough a b).mem q) :
    ∃ m₁ m₂ : AffineLine F, (∀ x ∈ R, m₁.mem x ∨ m₂.mem x) ∧ ¬ m₁.mem q ∧ ¬ m₂.mem q := by
  let L := lineThrough a b
  have haR : a ∈ R := by simp [hR]
  have hbR : b ∈ R := by simp [hR]
  have hsub : ({a, b} : Finset (F × F)) ⊆ R.filter L.mem :=
    Finset.insert_subset_iff.mpr ⟨Finset.mem_filter.mpr ⟨haR, left_mem_lineThrough a b⟩,
      Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hbR, right_mem_lineThrough a b⟩)⟩
  have hfilt_eq : R.filter L.mem = {a, b} :=
    (Finset.eq_of_subset_of_card_le hsub ((hle2 L hmemq).trans_eq (Finset.card_pair hab).symm)).symm
  have hnotL : ∀ {z : F × F}, z ∈ R → z ≠ a → z ≠ b → ¬ L.mem z := fun {z} hzR hza hzb hzL ↦ by
    have : z ∈ ({a, b} : Finset (F × F)) := hfilt_eq ▸ Finset.mem_filter.mpr ⟨hzR, hzL⟩
    simp [hza, hzb] at this
  have haq : a ≠ q := fun e ↦ hq (e ▸ haR)
  have hbq : b ≠ q := fun e ↦ hq (e ▸ hbR)
  refine ⟨lineThrough a c, lineThrough b d, fun x hx ↦ ?_,
    not_mem_lineThrough_of_not_mem_lineThrough haq
      (eq_lineThrough_of_mem haq.symm hmemq (left_mem_lineThrough a b) ▸
        hnotL (by simp [hR]) hac.symm hbc.symm),
    not_mem_lineThrough_of_not_mem_lineThrough hbq
      (eq_lineThrough_of_mem hbq.symm hmemq (right_mem_lineThrough a b) ▸
        hnotL (by simp [hR]) had.symm hbd.symm)⟩
  rw [hR] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with h | h | h | h <;> subst x <;> simp [left_mem_lineThrough, right_mem_lineThrough]

private lemma exists_two_lines_cover_le_four_avoid [DecidableEq F] (q : F × F)
    (R : Finset (F × F)) (hcard : R.card ≤ 4) (hq : q ∉ R)
    (hle2 : ∀ L : AffineLine F, L.mem q → (R.filter L.mem).card ≤ 2) :
    ∃ m₁ m₂ : AffineLine F, (∀ x ∈ R, m₁.mem x ∨ m₂.mem x) ∧ ¬ m₁.mem q ∧ ¬ m₂.mem q := by
  by_cases hle : R.card ≤ 2
  · rcases R.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
    · obtain ⟨m, _, hmq⟩ := exists_line_cover_le_one_avoid q ∅ (by simp) (by simp)
      exact ⟨m, m, by simp, hmq, hmq⟩
    · obtain ⟨m₁, hm₁, hm₁q⟩ := exists_line_cover_le_one_avoid q {r} (by simp)
        (fun h ↦ hq (Finset.mem_singleton.mp h ▸ hr))
      obtain ⟨m₂, hm₂, hm₂q⟩ := exists_line_cover_le_one_avoid q (R.erase r)
        (by have := Finset.card_erase_of_mem hr; omega) (fun h ↦ hq (Finset.erase_subset r R h))
      exact ⟨m₁, m₂, fun x hx ↦ if hxr : x = r then Or.inl (hm₁ x (Finset.mem_singleton.mpr hxr))
        else Or.inr (hm₂ x (Finset.mem_erase.mpr ⟨hxr, hx⟩)), hm₁q, hm₂q⟩
  · rcases (by omega : R.card = 3 ∨ R.card = 4) with h3 | h4
    · obtain ⟨m₁, hm₁q, hrem⟩ := peel_line_avoid_of_two_lt_card (by omega) hq hle2
      obtain ⟨m₂, hm₂, hm₂q⟩ := exists_line_cover_le_one_avoid q (R.filter fun x ↦ ¬ m₁.mem x)
        (by omega) (fun h ↦ hq (Finset.mem_filter.mp h).1)
      exact ⟨m₁, m₂, fun x hx ↦ if hxm : m₁.mem x then Or.inl hxm
        else Or.inr (hm₂ x (Finset.mem_filter.mpr ⟨hx, hxm⟩)), hm₁q, hm₂q⟩
    · obtain ⟨a, b, c, d, hab, hac, had, hbc, hbd, hcd, hR⟩ := Finset.card_eq_four.mp h4
      by_cases h1 : (lineThrough a b).mem q
      · exact four_point_swap hq hR hab hac had hbc hbd hle2 h1
      by_cases h2 : (lineThrough c d).mem q
      · have hR' : R = {c, d, a, b} := by rw [hR]; ext x; simp; tauto
        exact four_point_swap hq hR' hcd hac.symm hbc.symm had.symm hbd.symm hle2 h2
      · refine ⟨lineThrough a b, lineThrough c d, fun x hx ↦ ?_, h1, h2⟩
        rw [hR] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with h | h | h | h <;> subst x <;>
          simp [left_mem_lineThrough, right_mem_lineThrough]

private lemma exists_three_lines_cover_six_avoid [DecidableEq F] {S : Finset (F × F)}
    (hcard : S.card = 7)
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ)
    {q : F × F} (hqS : q ∈ S) :
    ∃ m₁ m₂ m₃ : AffineLine F, (∀ x ∈ S.erase q, m₁.mem x ∨ m₂.mem x ∨ m₃.mem x) ∧
      ¬ m₁.mem q ∧ ¬ m₂.mem q ∧ ¬ m₃.mem q := by
  let T := S.erase q
  have hTcard : T.card = 6 := by rw [Finset.card_erase_of_mem hqS, hcard]
  have hqT : q ∉ T := Finset.notMem_erase q S
  by_cases hcase1 : ∃ L : AffineLine F, L.mem q ∧ 3 ≤ (T.filter L.mem).card
  · obtain ⟨L, hLq, hL3⟩ := hcase1
    have hL_le3 : (T.filter L.mem).card ≤ 3 := by
      have hsub : insert q (T.filter L.mem) ⊆ S.filter L.mem := fun x hx ↦ by
        rcases Finset.mem_insert.mp hx with hxq | hx'
        · exact hxq ▸ Finset.mem_filter.mpr ⟨hqS, hLq⟩
        · exact Finset.mem_filter.mpr ⟨Finset.erase_subset q S (Finset.mem_filter.mp hx').1,
            (Finset.mem_filter.mp hx').2⟩
      have hle4 := (Finset.card_le_card hsub).trans (card_filter_affineLine_le_four hnocol L)
      rw [Finset.card_insert_of_notMem (fun h ↦ hqT (Finset.mem_filter.mp h).1)] at hle4; omega
    have hBcard : (T.filter L.mem).card = 3 := le_antisymm hL_le3 hL3
    have hAcard : (T.filter fun x ↦ ¬ L.mem x).card = 3 := by
      have : (T.filter L.mem).card + (T.filter fun x ↦ ¬ L.mem x).card = T.card :=
        Finset.card_filter_add_card_filter_not L.mem (s := T)
      omega
    obtain ⟨b₁, b₂, b₃, _, _, _, hBeq⟩ := Finset.card_eq_three.mp hBcard
    obtain ⟨a₁, a₂, a₃, _, _, _, hAeq⟩ := Finset.card_eq_three.mp hAcard
    have hpair_avoid : ∀ {b a : F × F}, b ∈ T.filter L.mem → a ∈ T.filter (fun x ↦ ¬ L.mem x) →
        ¬ (lineThrough b a).mem q := fun {b a} hb ha ↦ by
      have hbq : b ≠ q := fun e ↦ hqT (e ▸ (Finset.mem_filter.mp hb).1)
      exact not_mem_lineThrough_of_not_mem_lineThrough hbq
        (eq_lineThrough_of_mem hbq.symm hLq (Finset.mem_filter.mp hb).2 ▸
          (Finset.mem_filter.mp ha).2)
    refine ⟨lineThrough b₁ a₁, lineThrough b₂ a₂, lineThrough b₃ a₃, fun x hxT ↦ ?_,
      hpair_avoid (by simp [hBeq]) (by simp [hAeq]),
      hpair_avoid (by simp [hBeq]) (by simp [hAeq]),
      hpair_avoid (by simp [hBeq]) (by simp [hAeq])⟩
    by_cases hxL : L.mem x
    · have hxB : x ∈ ({b₁, b₂, b₃} : Finset (F × F)) := hBeq ▸ Finset.mem_filter.mpr ⟨hxT, hxL⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxB
      rcases hxB with h | h | h <;> subst x <;> simp [left_mem_lineThrough]
    · have hxA : x ∈ ({a₁, a₂, a₃} : Finset (F × F)) := hAeq ▸ Finset.mem_filter.mpr ⟨hxT, hxL⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxA
      rcases hxA with h | h | h <;> subst x <;> simp [right_mem_lineThrough]
  · push Not at hcase1
    have hle2 : ∀ L : AffineLine F, L.mem q → (T.filter L.mem).card ≤ 2 :=
      fun L hLq ↦ Nat.lt_succ_iff.mp (hcase1 L hLq)
    obtain ⟨m₁, hm₁q, hRcard⟩ := peel_line_avoid_of_two_lt_card (by omega) hqT hle2
    obtain ⟨m₂, m₃, hm₂₃, hm₂q, hm₃q⟩ := exists_two_lines_cover_le_four_avoid q
      (T.filter fun x ↦ ¬ m₁.mem x) (by omega) (fun h ↦ hqT (Finset.mem_filter.mp h).1)
      (fun L hLq ↦ (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.filter_subset _ T))).trans (hle2 L hLq))
    exact ⟨m₁, m₂, m₃, fun x hxT ↦ if hxm : m₁.mem x then Or.inl hxm
      else Or.inr (hm₂₃ x (Finset.mem_filter.mpr ⟨hxT, hxm⟩)), hm₁q, hm₂q, hm₃q⟩

/-- **Characteristic-free `7`-point independent cubic conditions**: over *every* field `F`, any
`7`-element subset `S ⊆ F × F` containing no `5` collinear points imposes independent conditions
on bivariate cubic polynomials (`Module.finrank F (vanishingSubmodule S) + 7 = 10`). -/
theorem imposesIndependentCubicConditions_of_card_seven {S : Finset (F × F)} (hcard : S.card = 7)
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ) :
    ImposesIndependentCubicConditions S := by
  classical
  rw [imposesIndependentCubicConditions_iff_surjective]
  have hsep : ∀ q : ↥S, ∃ g : CubicCoeffSpace F,
      ∀ r : ↥S, jointEvalLinear S g r = if q = r then 1 else 0 := fun q ↦ by
    obtain ⟨m₁, m₂, m₃, hcov, hm₁q, hm₂q, hm₃q⟩ :=
      exists_three_lines_cover_six_avoid hcard hnocol q.2
    obtain ⟨f, hf⟩ := exists_cubicCoeff_of_three_lines m₁ m₂ m₃
    have hfq : evalAtLinear q.1 f ≠ 0 := fun h0 ↦ by
      rcases (hf q.1).mp h0 with h | h | h <;> contradiction
    refine ⟨(evalAtLinear q.1 f)⁻¹ • f, fun r ↦ ?_⟩
    simp only [jointEvalLinear_apply, SetLike.val_smul, Algebra.smul_def,
      MvPolynomial.algebraMap_eq, map_mul, MvPolynomial.eval_C]
    by_cases hqr : q = r
    · subst hqr; simp only [↓reduceIte]; exact inv_mul_cancel₀ hfq
    · have hfr0 : evalAtLinear r.1 f = 0 := (hf r.1).mpr
        (hcov r.1 (Finset.mem_erase.mpr ⟨fun e ↦ hqr (Subtype.ext e.symm), r.2⟩))
      simp only [hqr, ↓reduceIte]
      change (evalAtLinear q.1 f)⁻¹ * evalAtLinear r.1 f = 0; rw [hfr0, mul_zero]
  choose g hg using hsep
  refine fun v ↦ ⟨∑ q : ↥S, v q • g q, funext fun r ↦ ?_⟩
  simp_rw [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hg, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- For any `7`-point set `S ⊆ F × F` with no `5` collinear points, `pointsSubspace S` is a
projective `2`-flat (`Module.finrank F (pointsSubspace S).submodule = 3`). -/
theorem finrank_pointsSubspace_of_card_seven {S : Finset (F × F)} (hcard : S.card = 7)
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ) :
    Module.finrank F (pointsSubspace S).submodule = 3 := by
  rw [pointsSubspace_def, Projectivization.Subspace.submodule.apply_symm_apply]
  have := (imposesIndependentCubicConditions_def S).mp
    (imposesIndependentCubicConditions_of_card_seven hcard hnocol); omega

private lemma exists_five_subset_compl_noncollinear [DecidableEq F] {S : Finset (F × F)}
    (hcard : S.card = 8) (hle3 : ∀ ℓ : AffineLine F, (S.filter ℓ.mem).card ≤ 3) :
    ∃ U : Finset (F × F), U ⊆ S ∧ U.card = 5 ∧ ¬ ∃ ℓ : AffineLine F, ∀ x ∈ S \ U, ℓ.mem x := by
  obtain ⟨U₀, hU₀_sub, hU₀_card⟩ := Finset.exists_subset_card_eq (by omega : 5 ≤ S.card)
  by_cases hcol : ∃ ℓ : AffineLine F, ∀ x ∈ S \ U₀, ℓ.mem x
  · obtain ⟨L, hL⟩ := hcol
    have hcompl_card : (S \ U₀).card = 3 := by
      rw [Finset.card_sdiff_of_subset hU₀_sub, hcard, hU₀_card]
    have hfilt_eq : S.filter L.mem = S \ U₀ :=
      (Finset.eq_of_subset_of_card_le
        (fun x hx ↦ Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hx).1, hL x hx⟩)
        ((hle3 L).trans_eq hcompl_card.symm)).symm
    obtain ⟨x₁, x₂, x₃, hx₁₂, hx₁₃, hx₂₃, hcompl_eq⟩ := Finset.card_eq_three.mp hcompl_card
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U₀.card)
    have hu₀L : ¬ L.mem u₀ := fun hm ↦
      (Finset.mem_sdiff.mp (hfilt_eq ▸ Finset.mem_filter.mpr ⟨hU₀_sub hu₀, hm⟩)).2 hu₀
    have hx₁_sdiff : x₁ ∈ S \ U₀ := by simp [hcompl_eq]
    have hx₂_sdiff : x₂ ∈ S \ U₀ := by simp [hcompl_eq]
    have hx₃_sdiff : x₃ ∈ S \ U₀ := by simp [hcompl_eq]
    let U := insert x₁ (U₀.erase u₀)
    have hx₁_not : x₁ ∉ U₀.erase u₀ :=
      fun h ↦ (Finset.mem_sdiff.mp hx₁_sdiff).2 (Finset.erase_subset u₀ U₀ h)
    refine ⟨U, Finset.insert_subset (Finset.mem_sdiff.mp hx₁_sdiff).1
      ((Finset.erase_subset u₀ U₀).trans hU₀_sub), ?_, fun ⟨ℓ, hℓ⟩ ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hx₁_not, Finset.card_erase_of_mem hu₀, hU₀_card]
    · have hmemSU : ∀ {z : F × F}, z ∈ S \ U₀ → z ≠ x₁ → z ∈ S \ U := fun {z} hz hzx ↦
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz).1, fun h ↦ (Finset.mem_insert.mp h).elim hzx
          fun h' ↦ (Finset.mem_sdiff.mp hz).2 (Finset.erase_subset u₀ U₀ h')⟩
      have hu₀_mem : u₀ ∈ S \ U := Finset.mem_sdiff.mpr ⟨hU₀_sub hu₀, fun h ↦
        (Finset.mem_insert.mp h).elim (fun e ↦ (Finset.mem_sdiff.mp hx₁_sdiff).2 (e ▸ hu₀))
          (fun h' ↦ (Finset.mem_erase.mp h').1 rfl)⟩
      have hℓ_eq : ℓ = L := eq_of_mem_of_mem_of_ne hx₂₃ (hℓ x₂ (hmemSU hx₂_sdiff hx₁₂.symm))
        (hℓ x₃ (hmemSU hx₃_sdiff hx₁₃.symm)) (hL x₂ hx₂_sdiff) (hL x₃ hx₃_sdiff)
      exact hu₀L (hℓ_eq ▸ hℓ u₀ hu₀_mem)
  · exact ⟨U₀, hU₀_sub, hU₀_card, hcol⟩

private lemma exists_cubic_sep_branch_b [DecidableEq F] {S : Finset (F × F)} (hcard : S.card = 8)
    (hle3 : ∀ ℓ : AffineLine F, (S.filter ℓ.mem).card ≤ 3)
    (hnoconic : ¬ ∃ γ : AffinePlaneCurve F, γ.IsConic ∧ ∀ q ∈ S, q ∈ γ) :
    ∃ (q : F × F) (f : CubicCoeffSpace F),
      q ∈ S ∧ (∀ x ∈ S.erase q, evalAtLinear x f = 0) ∧ evalAtLinear q f ≠ 0 := by
  obtain ⟨U, hU_sub, hU_card, hnocol_compl⟩ := exists_five_subset_compl_noncollinear hcard hle3
  have hfin2 : Module.finrank F (MvPolynomial.restrictTotalDegree (Fin 2) F 2) = 6 := by
    rw [TauCeti.finrank_restrictTotalDegree (Fin 2) F 2, Fintype.card_fin]; decide
  have _ : FiniteDimensional F (MvPolynomial.restrictTotalDegree (Fin 2) F 2) :=
    Module.finite_of_finrank_pos (by rw [hfin2]; omega)
  let ev₂ : MvPolynomial.restrictTotalDegree (Fin 2) F 2 →ₗ[F] (↥U → F) :=
    { toFun := fun g u ↦ MvPolynomial.eval ![u.1.1, u.1.2] g.1
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp [Algebra.smul_def, MvPolynomial.algebraMap_eq] }
  have hne_bot : LinearMap.ker ev₂ ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt <| by
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, hU_card, hfin2]; omega
  obtain ⟨g₀, hg₀_ker, hg₀_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  let g : MvPolynomial (Fin 2) F := g₀.1
  have hg0 : g ≠ 0 := fun h0 ↦ hg₀_ne (Subtype.ext h0)
  have hg_le2 : g.totalDegree ≤ 2 := (MvPolynomial.mem_restrictTotalDegree (Fin 2) 2 g).mp g₀.2
  have hgU : ∀ u ∈ U, MvPolynomial.eval ![u.1, u.2] g = 0 := fun u hu ↦
    congrFun (LinearMap.mem_ker.mp hg₀_ker) ⟨u, hu⟩
  have hg_deg2 : g.totalDegree = 2 := by
    rcases (by omega : g.totalDegree = 0 ∨ g.totalDegree = 1 ∨ g.totalDegree = 2) with h0 | h1 | h2
    · obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
      have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp h0
      have hev := hgU u₀ hu₀; rw [hC, MvPolynomial.eval_C] at hev
      exact (hg0 (by rw [hC, hev, map_zero])).elim
    · obtain ⟨ℓ, hℓ⟩ := exists_ofAffineLine_of_isLine (γ := ofPoly g hg0)
        (by rw [isLine_iff, degree_ofPoly, h1])
      have hsub_ℓ : U ⊆ S.filter ℓ.mem := fun u hu ↦ Finset.mem_filter.mpr ⟨hU_sub hu, by
        rw [← mem_ofAffineLine_iff, hℓ, mem_ofPoly_iff]; exact hgU u hu⟩
      have := (Finset.card_le_card hsub_ℓ).trans (hle3 ℓ); omega
    · exact h2
  let Z := S.filter fun x ↦ MvPolynomial.eval ![x.1, x.2] g = 0
  have hW_sub : S \ Z ⊆ S \ U := Finset.sdiff_subset_sdiff (Finset.Subset.refl S)
    fun u hu ↦ Finset.mem_filter.mpr ⟨hU_sub hu, hgU u hu⟩
  have hSU_card : (S \ U).card = 3 := by rw [Finset.card_sdiff_of_subset hU_sub, hcard, hU_card]
  have hW_le3 : (S \ Z).card ≤ 3 := (Finset.card_le_card hW_sub).trans_eq hSU_card
  have hW_pos : 0 < (S \ Z).card := by
    by_contra! h0
    have hSZ : S ⊆ Z :=
      Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h0))
    exact hnoconic ⟨ofPoly g hg0, by rw [isConic_iff, degree_ofPoly, hg_deg2],
      fun x hx ↦ (mem_ofPoly_iff hg0).mpr (Finset.mem_filter.mp (hSZ hx)).2⟩
  have hex_line : ∃ (q : F × F) (ℓ : AffineLine F),
      q ∈ S \ Z ∧ (∀ x ∈ (S \ Z).erase q, ℓ.mem x) ∧ ¬ ℓ.mem q := by
    by_cases hle2 : (S \ Z).card ≤ 2
    · obtain ⟨q, hqW⟩ := Finset.card_pos.mp hW_pos
      obtain ⟨ℓ, hℓ, hℓq⟩ := exists_line_cover_le_one_avoid q ((S \ Z).erase q)
        (by have := Finset.card_erase_of_mem hqW; omega) (Finset.notMem_erase q _)
      exact ⟨q, ℓ, hqW, hℓ, hℓq⟩
    · have hw3 : (S \ Z).card = 3 := by omega
      have hW_eq_SU := Finset.eq_of_subset_of_card_le hW_sub (hSU_card.trans hw3.symm).le
      obtain ⟨x₁, x₂, q, _, _, _, hW_eq⟩ := Finset.card_eq_three.mp hw3
      have hmem_pair : ∀ {x : F × F}, x = x₁ ∨ x = x₂ → (lineThrough x₁ x₂).mem x := by
        rintro x (h | h) <;> subst x
        · exact left_mem_lineThrough x₁ x₂
        · exact right_mem_lineThrough x₁ x₂
      have hq_not_ℓ : ¬ (lineThrough x₁ x₂).mem q := fun hℓq ↦
        hnocol_compl ⟨lineThrough x₁ x₂, fun x hx ↦ by
          rw [← hW_eq_SU, hW_eq] at hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          exact hx.elim (fun h ↦ hmem_pair (Or.inl h)) fun h ↦
            h.elim (fun h2 ↦ hmem_pair (Or.inr h2)) fun hq ↦ hq ▸ hℓq⟩
      refine ⟨q, lineThrough x₁ x₂, by simp [hW_eq], fun x hx ↦ ?_, hq_not_ℓ⟩
      obtain ⟨hxq, hxW⟩ := Finset.mem_erase.mp hx
      rw [hW_eq] at hxW; simp only [Finset.mem_insert, Finset.mem_singleton] at hxW
      exact hmem_pair (hxW.elim Or.inl fun h ↦ h.elim Or.inr fun hq ↦ (hxq hq).elim)
  obtain ⟨q, ℓ, hqW, hℓ_cov, hℓq⟩ := hex_line; obtain ⟨hqS, hqZ⟩ := Finset.mem_sdiff.mp hqW
  have hdeg_mul : (g * linePoly ℓ).totalDegree ≤ 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain hg0 (linePoly_ne_zero ℓ), hg_deg2,
      totalDegree_linePoly]
  refine ⟨q, ⟨g * linePoly ℓ, (MvPolynomial.mem_restrictTotalDegree (Fin 2) 3 _).mpr hdeg_mul⟩,
    hqS, fun x hx ↦ ?_, ?_⟩
  · simp only [evalAtLinear_apply, map_mul, mul_eq_zero, eval_linePoly_eq_zero_iff]
    exact if hxZ : x ∈ Z then Or.inl (Finset.mem_filter.mp hxZ).2
      else Or.inr (hℓ_cov x (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1,
        Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp hx).2, hxZ⟩⟩))
  · simp only [evalAtLinear_apply, map_mul, ne_eq, mul_eq_zero, eval_linePoly_eq_zero_iff, not_or]
    exact ⟨fun h0 ↦ hqZ (Finset.mem_filter.mpr ⟨hqS, h0⟩), hℓq⟩

/-- **Characteristic-free `8`-point independent cubic conditions**: over *every* field `F`, any
`8`-element subset `S ⊆ F × F` containing no `5` collinear points and not contained in any common
conic imposes independent conditions on bivariate cubic polynomials
(`Module.finrank F (vanishingSubmodule S) + 8 = 10`). -/
theorem imposesIndependentCubicConditions_of_card_eight {S : Finset (F × F)} (hcard : S.card = 8)
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ)
    (hnoconic : ¬ ∃ γ : AffinePlaneCurve F, γ.IsConic ∧ ∀ q ∈ S, q ∈ γ) :
    ImposesIndependentCubicConditions S := by
  classical
  suffices hex : ∃ (q : F × F) (f : CubicCoeffSpace F),
      q ∈ S ∧ (∀ x ∈ S.erase q, evalAtLinear x f = 0) ∧ evalAtLinear q f ≠ 0 by
    obtain ⟨q, f, hqS, hf_erase, hfq⟩ := hex
    let T := S.erase q
    have hT_card : T.card = 7 := by rw [Finset.card_erase_of_mem hqS, hcard]
    have hT_fin : Module.finrank F (vanishingSubmodule T) = 3 := by
      have := (imposesIndependentCubicConditions_def T).mp
        (imposesIndependentCubicConditions_of_card_seven hT_card fun ⟨γ, U, hl, hUT, h5, ha⟩ ↦
          hnocol ⟨γ, U, hl, hUT.trans (Finset.erase_subset q S), h5, ha⟩); omega
    let K := LinearMap.ker (evalAtLinear q)
    have hK_fin : Module.finrank F K = 9 := by
      have h := finrank_pointHyperplane q
      rwa [pointHyperplane_def, Projectivization.Subspace.submodule.apply_symm_apply] at h
    have hsup_gt : K < vanishingSubmodule T ⊔ K := lt_of_le_of_ne le_sup_right fun heq ↦ hfq <|
      LinearMap.mem_ker.mp ((heq ▸ le_sup_left : vanishingSubmodule T ≤ K)
        (mem_vanishingSubmodule_iff.mpr hf_erase))
    have hsup_fin : Module.finrank F ↥(vanishingSubmodule T ⊔ K) = 10 := by
      have := Submodule.finrank_lt_finrank_of_lt hsup_gt
      have := Submodule.finrank_le (vanishingSubmodule T ⊔ K)
      have := finrank_cubicCoeffSpace F; omega
    have hinf_eq : vanishingSubmodule T ⊓ K = vanishingSubmodule S := by
      ext g; simp only [Submodule.mem_inf, mem_vanishingSubmodule_iff, K, LinearMap.mem_ker,
        evalAtLinear_apply]
      exact ⟨fun ⟨hT, hq0⟩ x hxS ↦ if hxq : x = q then hxq ▸ hq0
        else hT x (Finset.mem_erase.mpr ⟨hxq, hxS⟩),
        fun hS ↦ ⟨fun x hxT ↦ hS x (Finset.erase_subset q S hxT), hS q hqS⟩⟩
    have hmod := Submodule.finrank_sup_add_finrank_inf_eq (vanishingSubmodule T) K
    rw [hsup_fin, hinf_eq, hT_fin, hK_fin] at hmod
    rw [imposesIndependentCubicConditions_def]; omega
  by_cases hbranchA : ∃ ℓ : AffineLine F, 4 ≤ (S.filter ℓ.mem).card
  · obtain ⟨ℓ, hℓ4⟩ := hbranchA
    have hℓ_eq4 : (S.filter ℓ.mem).card = 4 :=
      le_antisymm (card_filter_affineLine_le_four hnocol ℓ) hℓ4
    let B := S.filter fun x ↦ ¬ ℓ.mem x
    have hB_card : B.card = 4 := by
      have : (S.filter ℓ.mem).card + B.card = S.card :=
        Finset.card_filter_add_card_filter_not ℓ.mem (s := S)
      omega
    obtain ⟨b₁, hb₁, b₂, hb₂, hb₁₂⟩ := Finset.one_lt_card.mp (by omega : 1 < B.card)
    let ℓ₂ := lineThrough b₁ b₂
    have hnot_all_ℓ₂ : ¬ ∀ x ∈ B, ℓ₂.mem x := fun hall ↦ by
      have hp_ne := mul_ne_zero (linePoly_ne_zero ℓ) (linePoly_ne_zero ℓ₂)
      refine hnoconic ⟨ofPoly (linePoly ℓ * linePoly ℓ₂) hp_ne, ?_, fun x hxS ↦ ?_⟩
      · rw [isConic_iff, degree_ofPoly,
          MvPolynomial.totalDegree_mul_of_isDomain (linePoly_ne_zero ℓ) (linePoly_ne_zero ℓ₂),
          totalDegree_linePoly, totalDegree_linePoly]
      · rw [mem_ofPoly_iff, map_mul, mul_eq_zero, eval_linePoly_eq_zero_iff,
          eval_linePoly_eq_zero_iff]
        exact if hxℓ : ℓ.mem x then Or.inl hxℓ
          else Or.inr (hall x (Finset.mem_filter.mpr ⟨hxS, hxℓ⟩))
    push Not at hnot_all_ℓ₂; obtain ⟨q, hqB, hq_not_ℓ₂⟩ := hnot_all_ℓ₂
    obtain ⟨hqS, hq_not_ℓ⟩ := Finset.mem_filter.mp hqB
    have hB_ℓ₂_ge2 : 2 ≤ (B.filter ℓ₂.mem).card := two_le_card_filter_lineThrough hb₁₂ hb₁ hb₂
    let B' := B.filter fun x ↦ ¬ ℓ₂.mem x; let R := B'.erase q
    have hR_le1 : R.card ≤ 1 := by
      have hq_filt : q ∈ B' := Finset.mem_filter.mpr ⟨hqB, hq_not_ℓ₂⟩
      have : (B.filter ℓ₂.mem).card + B'.card = B.card :=
        Finset.card_filter_add_card_filter_not ℓ₂.mem (s := B)
      have : R.card = B'.card - 1 := Finset.card_erase_of_mem hq_filt; omega
    obtain ⟨ℓ₃, hℓ₃R, hq_not_ℓ₃⟩ :=
      exists_line_cover_le_one_avoid q R hR_le1 (Finset.notMem_erase q _)
    obtain ⟨f, hf⟩ := exists_cubicCoeff_of_three_lines ℓ ℓ₂ ℓ₃
    refine ⟨q, f, hqS, fun x hx ↦ (hf x).mpr ?_, fun h0 ↦ ?_⟩
    · obtain ⟨hx_ne_q, hxS⟩ := Finset.mem_erase.mp hx
      exact if hxℓ : ℓ.mem x then Or.inl hxℓ else if hxℓ₂ : ℓ₂.mem x then Or.inr (Or.inl hxℓ₂)
        else Or.inr (Or.inr (hℓ₃R x (Finset.mem_erase.mpr
          ⟨hx_ne_q, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hxS, hxℓ⟩, hxℓ₂⟩⟩)))
    · rcases (hf q).mp h0 with h | h | h <;> contradiction
  · push Not at hbranchA
    exact exists_cubic_sep_branch_b hcard (fun ℓ ↦ Nat.lt_succ_iff.mp (hbranchA ℓ)) hnoconic

/-- For any `8`-point set `S ⊆ F × F` with no `5` collinear points and not contained in a common
conic, `pointsSubspace S` is a projective line
(`Module.finrank F (pointsSubspace S).submodule = 2`). -/
theorem finrank_pointsSubspace_of_card_eight {S : Finset (F × F)} (hcard : S.card = 8)
    (hnocol : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ S ∧ T.card = 5 ∧ ∀ q ∈ T, q ∈ γ)
    (hnoconic : ¬ ∃ γ : AffinePlaneCurve F, γ.IsConic ∧ ∀ q ∈ S, q ∈ γ) :
    Module.finrank F (pointsSubspace S).submodule = 2 := by
  rw [pointsSubspace_def, Projectivization.Subspace.submodule.apply_symm_apply]
  have := (imposesIndependentCubicConditions_def S).mp
    (imposesIndependentCubicConditions_of_card_eight hcard hnocol hnoconic); omega

end IndependentConditions

/-! ### 4. The `2`-Flat Intersection Dichotomy -/

private lemma card_subset_le_three_mul_degree_of_richCurve
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ} {S T : Finset (F × F)}
    {γ₀ : AffinePlaneCurve F} (hγ₀ : γ₀ ∈ richCurvesThrough P C k S)
    {γ : AffinePlaneCurve F} (hdeg : γ.degree < 3)
    (hTP : T ⊆ P) (hTS : T ⊆ S) (hTγ : ∀ q ∈ T, q ∈ γ) : T.card ≤ 3 * γ.degree := by
  classical
  obtain ⟨hγ₀_rich, hallS₀⟩ := mem_richCurvesThrough_iff.mp hγ₀
  obtain ⟨hirr₀, hcub₀⟩ := hC γ₀ (richCurves_subset P C k hγ₀_rich)
  have hdeg_lt : γ.degree < γ₀.degree := by rw [isCubic_iff.mp hcub₀]; exact hdeg
  have hsub : T ⊆ P.filter fun p ↦ p ∈ γ₀ ∧ p ∈ γ := fun q hq ↦
    Finset.mem_filter.mpr ⟨hTP hq, hallS₀ q (hTS hq), hTγ q hq⟩
  have hbez := (Finset.card_le_card hsub).trans
    (card_inter_le_mul_degree_of_degree_lt hirr₀ hdeg_lt P)
  rwa [isCubic_iff.mp hcub₀] at hbez

/-- **The `2`-flat intersection dichotomy**: for any finite point set `P ⊆ F × F`, finite family `C`
of irreducible cubic curves, richness parameter `k : ℕ`, and `7`-element subset `S ⊆ P`, either
`pointsSubspace S` is a projective `2`-flat (`Module.finrank F (pointsSubspace S).submodule = 3`)
or `richCurvesThrough P C k S = ∅`. -/
theorem finrank_pointsSubspace_eq_three_or_richCurvesThrough_eq_empty
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) (k : ℕ)
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7) :
    Module.finrank F (pointsSubspace S).submodule = 3 ∨ richCurvesThrough P C k S = ∅ := by
  rcases (richCurvesThrough P C k S).eq_empty_or_nonempty with hemp | ⟨γ₀, hγ₀⟩
  · exact Or.inr hemp
  · refine Or.inl (finrank_pointsSubspace_of_card_seven hScard fun ⟨γ, T, hl, hTS, h5, hallT⟩ ↦ ?_)
    have hbez := card_subset_le_three_mul_degree_of_richCurve hC hγ₀
      (by rw [isLine_iff.mp hl]; omega) (hTS.trans hSP) hTS hallT
    rw [h5, isLine_iff.mp hl] at hbez; omega

/-- When `richCurvesThrough P C k S` is nonempty for a `7`-element subset `S ⊆ P` and a family `C`
of irreducible cubics, every curve `γ` (`γ.degree ≤ 3`) whose dual point lies in `pointsSubspace S`
is necessarily a cubic curve (`γ.IsCubic`). -/
theorem isCubic_of_mem_pointsSubspace_of_richCurvesThrough_nonempty
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ}
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    (hne : (richCurvesThrough P C k S).Nonempty)
    {γ : AffinePlaneCurve F} {hγ : γ.degree ≤ 3}
    (hmem : dualPoint γ hγ ∈ pointsSubspace S) : γ.IsCubic := by
  obtain ⟨γ₀, hγ₀⟩ := hne; by_contra hnot_cub; rw [isCubic_iff] at hnot_cub
  have hbez := card_subset_le_three_mul_degree_of_richCurve hC hγ₀ (by omega)
    hSP (Finset.Subset.refl S) (mem_pointsSubspace_dualPoint_iff.mp hmem)
  rw [hScard] at hbez; omega

/-! ### 5. Dual Line Map $\psi$, Multiplicity $\le 2$, and Richness Transfer -/

/-- The set $(P \cap C_{k, S}) \setminus S$ of points in `P \ S` lying on at least one `k`-rich
curve from `richCurvesThrough P C k S`. -/
noncomputable def incidentPointsOutside (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : Finset (F × F) := by
  classical exact (P.filter fun q ↦ ∃ γ ∈ richCurvesThrough P C k S, q ∈ γ) \ S

/-- Definitional expansion of `AffinePlaneCurve.incidentPointsOutside`. -/
theorem incidentPointsOutside_def (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : incidentPointsOutside P C k S =
      (by classical exact (P.filter fun q ↦ ∃ γ ∈ richCurvesThrough P C k S, q ∈ γ) \ S) := rfl

@[simp, grind =] theorem mem_incidentPointsOutside_iff {P : Finset (F × F)}
    {C : Finset (AffinePlaneCurve F)} {k : ℕ} {S : Finset (F × F)} {q : F × F} :
    q ∈ incidentPointsOutside P C k S ↔
      q ∈ P ∧ (∃ γ ∈ richCurvesThrough P C k S, q ∈ γ) ∧ q ∉ S := by
  unfold incidentPointsOutside; classical simp [Finset.mem_sdiff, Finset.mem_filter, and_assoc]

/-- The dual projective subspace $\psi(q) = \pi_q \cap \pi_S$ in `pointsSubspace S`. -/
noncomputable def dualLine (S : Finset (F × F)) (q : F × F) :
    Projectivization.Subspace F (CubicCoeffSpace F) := pointHyperplane q ⊓ pointsSubspace S

/-- Definitional expansion of `AffinePlaneCurve.dualLine`. -/
theorem dualLine_def (S : Finset (F × F)) (q : F × F) :
    dualLine S q = pointHyperplane q ⊓ pointsSubspace S := rfl

@[simp, grind =] theorem mem_dualLine_iff {S : Finset (F × F)} {q : F × F}
    {x : Projectivization F (CubicCoeffSpace F)} :
    x ∈ dualLine S q ↔ x ∈ pointHyperplane q ∧ x ∈ pointsSubspace S := Iff.rfl

/-- Characterization of `dualPoint γ hγ ∈ dualLine S q` via point incidences. -/
@[grind =] theorem mem_dualLine_dualPoint_iff {γ : AffinePlaneCurve F} {hγ : γ.degree ≤ 3}
    {S : Finset (F × F)} {q : F × F} :
    dualPoint γ hγ ∈ dualLine S q ↔ q ∈ γ ∧ ∀ r ∈ S, r ∈ γ := by
  rw [mem_dualLine_iff, mem_pointHyperplane_dualPoint_iff, mem_pointsSubspace_dualPoint_iff]

/-- For any curve `γ ∈ richCurvesThrough P C k S` (`γ.degree ≤ 3`) and any point `q : F × F`,
`q ∈ γ` holds if and only if `dualPoint γ hγ ∈ dualLine S q`. -/
theorem mem_dualLine_dualPoint_iff_of_mem_richCurvesThrough
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)} {k : ℕ} {S : Finset (F × F)}
    {γ : AffinePlaneCurve F} (hγ_mem : γ ∈ richCurvesThrough P C k S) (hγ : γ.degree ≤ 3)
    (q : F × F) :
    q ∈ γ ↔ dualPoint γ hγ ∈ dualLine S q :=
  ⟨fun hq ↦ mem_dualLine_dualPoint_iff.mpr ⟨hq, (mem_richCurvesThrough_iff.mp hγ_mem).2⟩,
    fun h ↦ (mem_dualLine_dualPoint_iff.mp h).1⟩

/-- The finite family $L = \psi((P \cap C_{k, S}) \setminus S)$ of dual projective lines inside
`pointsSubspace S`. -/
noncomputable def dualLineFamily (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) :
    Finset (Projectivization.Subspace F (CubicCoeffSpace F)) := by
  classical exact (incidentPointsOutside P C k S).image (dualLine S)

/-- Definitional expansion of `AffinePlaneCurve.dualLineFamily`. -/
theorem dualLineFamily_def (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : dualLineFamily P C k S =
      (by classical exact (incidentPointsOutside P C k S).image (dualLine S)) := rfl

@[simp, grind =] theorem mem_dualLineFamily_iff {P : Finset (F × F)}
    {C : Finset (AffinePlaneCurve F)} {k : ℕ} {S : Finset (F × F)}
    {ℓ : Projectivization.Subspace F (CubicCoeffSpace F)} :
    ℓ ∈ dualLineFamily P C k S ↔
      ∃ q ∈ incidentPointsOutside P C k S, dualLine S q = ℓ := by
  unfold dualLineFamily; classical simp

/-- The family `dualLineFamily P C k S` contains at most `P.card` projective lines. -/
theorem card_dualLineFamily_le (P : Finset (F × F)) (C : Finset (AffinePlaneCurve F))
    (k : ℕ) (S : Finset (F × F)) : (dualLineFamily P C k S).card ≤ P.card := by
  unfold dualLineFamily incidentPointsOutside; classical
  exact Finset.card_image_le.trans
    ((Finset.card_le_card Finset.sdiff_subset).trans (Finset.card_filter_le _ _))

/-- When `richCurvesThrough P C k S` is nonempty for a `7`-point set `S ⊆ P` and a family `C` of
irreducible cubics, for every `q ∉ S` the intersection `dualLine S q` is a projective line
(`finrank = 2`) contained in the `2`-flat `pointsSubspace S`. -/
theorem dualLine_le_and_finrank_eq_two {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ}
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    (hne : (richCurvesThrough P C k S).Nonempty) {q : F × F} (hq : q ∉ S) :
    dualLine S q ≤ pointsSubspace S ∧ Module.finrank F (dualLine S q).submodule = 2 := by
  classical
  refine ⟨fun _ hx ↦ (mem_dualLine_iff.mp hx).2, ?_⟩
  have hsub_eq : (dualLine S q).submodule = vanishingSubmodule (insert q S) := by
    ext f; rcases eq_or_ne f 0 with rfl | hf
    · simp
    · rw [Projectivization.Subspace.mem_submodule_iff _ hf, mem_dualLine_iff, pointHyperplane_def,
        pointsSubspace_def, Submodule.mk_mem_projectivization_iff,
        Submodule.mk_mem_projectivization_iff, LinearMap.mem_ker, evalAtLinear_apply,
        mem_vanishingSubmodule_iff, mem_vanishingSubmodule_iff]
      simp only [Finset.mem_insert, forall_eq_or_imp]
  obtain ⟨γ₀, hγ₀⟩ := hne
  have hcard8 : (insert q S).card = 8 := by rw [Finset.card_insert_of_notMem hq, hScard]
  have hnocol8 : ¬ ∃ (γ : AffinePlaneCurve F) (T : Finset (F × F)),
      γ.IsLine ∧ T ⊆ insert q S ∧ T.card = 5 ∧ ∀ x ∈ T, x ∈ γ := by
    rintro ⟨γ, T, hline, hTsub, hTcard, hallT⟩; let T₀ := T.erase q
    have hT₀_sub : T₀ ⊆ S := fun x hx ↦
      (Finset.mem_insert.mp (hTsub (Finset.erase_subset q T hx))).resolve_left
        (Finset.mem_erase.mp hx).1
    have hT₀_ge4 : 4 ≤ T₀.card := by
      have hpred : T.card - 1 ≤ T₀.card := Finset.pred_card_le_card_erase; omega
    have hbez := card_subset_le_three_mul_degree_of_richCurve hC hγ₀
      (by rw [isLine_iff.mp hline]; omega) (hT₀_sub.trans hSP) hT₀_sub
      (fun x hx ↦ hallT x (Finset.erase_subset q T hx))
    rw [isLine_iff.mp hline] at hbez; omega
  have hnoconic8 : ¬ ∃ γ : AffinePlaneCurve F, γ.IsConic ∧ ∀ x ∈ insert q S, x ∈ γ := by
    rintro ⟨γ, hconic, hall⟩
    have hbez := card_subset_le_three_mul_degree_of_richCurve hC hγ₀
      (by rw [isConic_iff.mp hconic]; omega) hSP (Finset.Subset.refl S)
      (fun x hx ↦ hall x (Finset.mem_insert_of_mem hx))
    rw [hScard, isConic_iff.mp hconic] at hbez; omega
  have hfin8 := finrank_pointsSubspace_of_card_eight hcard8 hnocol8 hnoconic8
  rwa [pointsSubspace_def, Projectivization.Subspace.submodule.apply_symm_apply, ← hsub_eq] at hfin8

/-- Every member `ℓ ∈ dualLineFamily P C k S` is a projective line (`finrank = 2`) contained in
`pointsSubspace S`. -/
theorem dualLineFamily_le_and_finrank_eq_two {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) (k : ℕ)
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7) :
    ∀ ℓ ∈ dualLineFamily P C k S,
      ℓ ≤ pointsSubspace S ∧ Module.finrank F ℓ.submodule = 2 := fun ℓ hℓ ↦ by
  obtain ⟨q, hq_mem, rfl⟩ := mem_dualLineFamily_iff.mp hℓ
  obtain ⟨_, ⟨γ₀, hγ₀, _⟩, hqS⟩ := mem_incidentPointsOutside_iff.mp hq_mem
  exact dualLine_le_and_finrank_eq_two hC hSP hScard ⟨γ₀, hγ₀⟩ hqS

/-- Every curve `γ ∈ richCurvesThrough P C k S` (`γ.degree ≤ 3`) maps under `dualPoint` into
`pointsSubspace S`. -/
theorem dualPoint_mem_pointsSubspace_of_mem_richCurvesThrough
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)} {k : ℕ} {S : Finset (F × F)}
    {γ : AffinePlaneCurve F} (hγ_mem : γ ∈ richCurvesThrough P C k S) (hγ3 : γ.degree ≤ 3) :
    dualPoint γ hγ3 ∈ pointsSubspace S :=
  mem_pointsSubspace_dualPoint_iff.mpr (mem_richCurvesThrough_iff.mp hγ_mem).2

/-- **Dual line fiber multiplicity bound**: for any `7`-point set `S ⊆ P` and family `C` of
irreducible cubics, at most `2` points `q ∈ incidentPointsOutside P C k S` map under `dualLine S`
to any given projective subspace `ℓ`. -/
theorem ncard_dualLine_fiber_le_two {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) (k : ℕ)
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    (ℓ : Projectivization.Subspace F (CubicCoeffSpace F)) :
    {q : F × F | q ∈ incidentPointsOutside P C k S ∧ dualLine S q = ℓ}.ncard ≤ 2 := by
  classical
  let fib := (incidentPointsOutside P C k S).filter fun q ↦ dualLine S q = ℓ
  have hset : {q : F × F | q ∈ incidentPointsOutside P C k S ∧ dualLine S q = ℓ} = (fib : Set _) :=
    by ext q; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, fib]
  rw [hset, Set.ncard_coe_finset]; by_contra! hgt
  obtain ⟨Q, hQ_sub, hQ_card⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ fib.card)
  obtain ⟨q₁, hq₁Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨hq₁_out, hℓ_eq⟩ := Finset.mem_filter.mp (hQ_sub hq₁Q)
  obtain ⟨_, ⟨γ₁, hγ₁_mem, hq₁_γ₁⟩, hq₁S⟩ := mem_incidentPointsOutside_iff.mp hq₁_out
  obtain ⟨hγ₁_rich, hallS₁⟩ := mem_richCurvesThrough_iff.mp hγ₁_mem
  obtain ⟨hirr₁, hcub₁⟩ := hC γ₁ (richCurves_subset P C k hγ₁_rich)
  have hγ₁_deg : γ₁.degree ≤ 3 := (isCubic_iff.mp hcub₁).le
  have hx₁_mem : dualPoint γ₁ hγ₁_deg ∈ ℓ :=
    hℓ_eq ▸ mem_dualLine_dualPoint_iff.mpr ⟨hq₁_γ₁, hallS₁⟩
  have hℓ_info := dualLine_le_and_finrank_eq_two hC hSP hScard ⟨γ₁, hγ₁_mem⟩ hq₁S
  have hnot_le : ¬ (ℓ.submodule ≤ (dualPoint γ₁ hγ₁_deg).submodule) := fun hle ↦ by
    have hle_fin := Submodule.finrank_mono hle
    rw [← hℓ_eq, hℓ_info.2, Projectivization.finrank_submodule] at hle_fin; omega
  obtain ⟨v, hv_ℓ, hv_not⟩ := Set.not_subset.mp hnot_le
  have hv0 : v ≠ 0 := fun h0 ↦ hv_not (h0 ▸ Submodule.zero_mem _)
  let x₂ : Projectivization F (CubicCoeffSpace F) := Projectivization.mk F v hv0
  have hx₂_ℓ : x₂ ∈ ℓ := (Projectivization.Subspace.mem_submodule_iff ℓ hv0).mp hv_ℓ
  let γ₂ : AffinePlaneCurve F := ((dualPointEquiv F).symm x₂ : AffinePlaneCurve F)
  have hγ₂_deg : γ₂.degree ≤ 3 := degree_dualPointEquiv_symm_le x₂
  have hx₂_eq : dualPoint γ₂ hγ₂_deg = x₂ := dualPoint_dualPointEquiv_symm x₂ hγ₂_deg
  have hγ_ne : γ₁ ≠ γ₂ := fun heq ↦ hv_not <| by
    have hsub_eq : (⟨γ₂, hγ₂_deg⟩ : {γ : AffinePlaneCurve F // γ.degree ≤ 3}) = ⟨γ₁, hγ₁_deg⟩ :=
      Subtype.ext heq.symm
    have hpt : x₂ = dualPoint γ₁ hγ₁_deg := hx₂_eq.symm.trans (congrArg (dualPointEquiv F) hsub_eq)
    rw [← hpt, Projectivization.submodule_mk]; exact Submodule.mem_span_singleton_self v
  have hallS₂ : ∀ s ∈ S, s ∈ γ₂ :=
    mem_pointsSubspace_dualPoint_iff.mp (hℓ_info.1 (hx₂_eq ▸ hℓ_eq ▸ hx₂_ℓ))
  have hdisj : Disjoint S Q := Finset.disjoint_right.mpr fun q hqQ ↦
    (mem_incidentPointsOutside_iff.mp (Finset.mem_filter.mp (hQ_sub hqQ)).1).2.2
  have hSQ_sub : S ∪ Q ⊆ P.filter fun p ↦ p ∈ γ₁ ∧ p ∈ γ₂ := fun p hp ↦
    (Finset.mem_union.mp hp).elim
      (fun hpS ↦ Finset.mem_filter.mpr ⟨hSP hpS, hallS₁ p hpS, hallS₂ p hpS⟩) fun hpQ ↦ by
        obtain ⟨hp_out, hp_line⟩ := Finset.mem_filter.mp (hQ_sub hpQ)
        exact Finset.mem_filter.mpr ⟨(mem_incidentPointsOutside_iff.mp hp_out).1,
          (mem_dualLine_dualPoint_iff.mp (hp_line ▸ hx₁_mem)).1,
          (mem_dualLine_dualPoint_iff.mp (hp_line ▸ hx₂_eq ▸ hx₂_ℓ)).1⟩
  have hbez := (Finset.card_le_card hSQ_sub).trans
    (card_inter_le_nine_of_isCubic hγ_ne hirr₁ hcub₁ hγ₂_deg P)
  rw [Finset.card_union_of_disjoint hdisj, hScard, hQ_card] at hbez; omega

private lemma le_two_mul_ncard_dualLineFamily_add_seven
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ}
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    {γ : AffinePlaneCurve F} (hγ_mem : γ ∈ richCurvesThrough P C k S) (hγ3 : γ.degree ≤ 3) :
    k ≤ 2 * {ℓ | ℓ ∈ dualLineFamily P C k S ∧ dualPoint γ hγ3 ∈ ℓ}.ncard + 7 := by
  classical
  obtain ⟨hγ_rich, hallS⟩ := mem_richCurvesThrough_iff.mp hγ_mem
  have hk_le : k ≤ (P.filter (· ∈ γ)).card := (mem_richCurves_iff.mp hγ_rich).2.1
  let Pγ := (P.filter (· ∈ γ)) \ S
  have hle : (P.filter (· ∈ γ)).card ≤ Pγ.card + 7 :=
    hScard ▸ (Finset.card_le_card_sdiff_add_card : (P.filter (· ∈ γ)).card ≤ Pγ.card + S.card)
  let Lγ := (dualLineFamily P C k S).filter fun ℓ ↦ dualPoint γ hγ3 ∈ ℓ
  have hset_eq : {ℓ | ℓ ∈ dualLineFamily P C k S ∧ dualPoint γ hγ3 ∈ ℓ} = (Lγ : Set _) := by
    ext ℓ; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Lγ]
  rw [hset_eq, Set.ncard_coe_finset]
  have hout : ∀ {q : F × F}, q ∈ Pγ → q ∈ incidentPointsOutside P C k S := fun {q} hq ↦
    mem_incidentPointsOutside_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).1,
      ⟨γ, hγ_mem, (Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2⟩, (Finset.mem_sdiff.mp hq).2⟩
  have hfib_sum : Pγ.card = ∑ ℓ ∈ Lγ, (Pγ.filter fun q ↦ dualLine S q = ℓ).card :=
    Finset.card_eq_sum_card_fiberwise fun q hq ↦
      Finset.mem_filter.mpr ⟨mem_dualLineFamily_iff.mpr ⟨q, hout hq, rfl⟩,
        mem_dualLine_dualPoint_iff.mpr ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp hq).1).2, hallS⟩⟩
  have hfib_le : ∀ ℓ ∈ Lγ, (Pγ.filter fun q ↦ dualLine S q = ℓ).card ≤ 2 := fun ℓ _ ↦ by
    have hnc := ncard_dualLine_fiber_le_two hC k hSP hScard ℓ
    have hset2 : {q : F × F | q ∈ incidentPointsOutside P C k S ∧ dualLine S q = ℓ} =
        (((incidentPointsOutside P C k S).filter fun q ↦ dualLine S q = ℓ) : Set (F × F)) := by
      ext q; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    rw [hset2, Set.ncard_coe_finset] at hnc
    exact (Finset.card_le_card (Finset.filter_subset_filter _ fun _ hq ↦ hout hq)).trans hnc
  have hsum_le : Pγ.card ≤ 2 * Lγ.card := hfib_sum ▸
    (Finset.sum_le_card_nsmul Lγ _ 2 hfib_le).trans_eq (by rw [smul_eq_mul, mul_comm])
  omega

/-- **Exact real-valued dual richness transfer**: for any `7`-point set `S ⊆ P`, family `C` of
irreducible cubics, and `k`-rich curve `γ ∈ richCurvesThrough P C k S` (`γ.degree ≤ 3`),
`dualPoint γ hγ3` lies on at least `((k : ℝ) - 7) / 2` projective lines of
`dualLineFamily P C k S` (with exact real subtraction and division). -/
theorem div_two_sub_seven_le_ncard_dualLineFamily
    {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ}
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    {γ : AffinePlaneCurve F} (hγ_mem : γ ∈ richCurvesThrough P C k S) (hγ3 : γ.degree ≤ 3) :
    ((k : ℝ) - 7) / 2 ≤
      ({ℓ | ℓ ∈ dualLineFamily P C k S ∧ dualPoint γ hγ3 ∈ ℓ}.ncard : ℝ) := by
  have h : (k : ℝ) ≤
      2 * ({ℓ | ℓ ∈ dualLineFamily P C k S ∧ dualPoint γ hγ3 ∈ ℓ}.ncard : ℝ) + 7 := by
    exact_mod_cast le_two_mul_ncard_dualLineFamily_add_seven hC hSP hScard hγ_mem hγ3
  linarith

/-- **Natural-number dual richness transfer**: for any `7`-point set `S ⊆ P`, family `C` of
irreducible cubics, and `k`-rich curve `γ ∈ richCurvesThrough P C k S` (`γ.degree ≤ 3`),
`dualPoint γ hγ3` lies on at least `(k - 7) / 2` projective lines of `dualLineFamily P C k S`. -/
theorem richness_dualPoint_in_dualLineFamily {P : Finset (F × F)} {C : Finset (AffinePlaneCurve F)}
    (hC : ∀ γ ∈ C, γ.IsIrreducible ∧ γ.IsCubic) {k : ℕ}
    {S : Finset (F × F)} (hSP : S ⊆ P) (hScard : S.card = 7)
    {γ : AffinePlaneCurve F} (hγ_mem : γ ∈ richCurvesThrough P C k S) (hγ3 : γ.degree ≤ 3) :
    (k - 7) / 2 ≤ {ℓ | ℓ ∈ dualLineFamily P C k S ∧ dualPoint γ hγ3 ∈ ℓ}.ncard := by
  have h := le_two_mul_ncard_dualLineFamily_add_seven hC hSP hScard hγ_mem hγ3
  omega

end AffinePlaneCurve

end Papers.arxiv_2211_09465

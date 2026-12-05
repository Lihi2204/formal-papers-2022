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

public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Papers.arxiv_2206_03774.AmbientCone
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.Algebra.TypeTags

import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# One-Parameter Subgroups and Ambient Quotient Lie Group $\mathbb{R}^\iota_{>0}/H_a$

This module formalizes the first part of Section 2 of Birtea and Gavra (`arXiv:2206.03774`),
constructing the one-parameter subgroup $H_a$, the quotient Lie group
`AmbientQuotient ι a := PositiveOrthant ι ⧸ subgroupH a`, its Lie algebra `TangentQuotient ι a`,
the quotient exponential and logarithmic diffeomorphisms `quotientExp` and `quotientLog`, the
real vector space structure on `Additive (AmbientQuotient ι a)`, and the commutative diagram at
lines 146–148.

## Main declarations

- `subgroupH`, `subgroupH_eq_smul`, `lineSubmodule`, `TangentQuotient`, `quotientProjDeriv`.
- `AmbientQuotient`, `quotientProj`, `quotientMulEquiv`, `instLieGroupAmbientQuotient`.
- `quotientExp`, `quotientLog`, `quotientProj_comp_orthantExp`, `quotientLog_comp_quotientProj`.
- `quotientSmul`, `quotientSmul_proj`, `instModuleAdditiveAmbientQuotient`,
  `quotientLogLinearEquiv`.

## Source correspondence

Read against `BG_QuotientMetrics.tex` (Section 2, lines 131–156):
- Subgroup $H_a$: `subgroupH`, `subgroupH_eq_smul`.
- Quotient Lie group $\mathbb{R}^{N+1}_{>0}/H_a$, global diffeomorphisms
  $\mathrm{Exp}_a$/$\mathrm{Log}_a$, and commutative diagram at lines 146–148: `AmbientQuotient`,
  `quotientProj`, `quotientExp`, `quotientLog`, `quotientProj_comp_orthantExp`,
  `quotientLog_comp_quotientProj`.
- Quotient scalar multiplication and linearity (lines 150–151): `quotientSmul`,
  `instModuleAdditiveAmbientQuotient`, `quotientLogLinearEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Filter
open scoped Topology Manifold ContDiff

namespace Papers.arxiv_2206_03774

section SubgroupQuotient

variable {ι : Type*}

/-- One-parameter subgroup $H_a = \{\mathrm{Exp}(ta) \mid t \in \mathbb{R}\}$ of
`PositiveOrthant ι`. -/
noncomputable def subgroupH (a : ι → ℝ) : Subgroup (PositiveOrthant ι) where
  carrier := Set.range (fun t : ℝ ↦ orthantExp (t • a))
  mul_mem' := by
    rintro _ _ ⟨t, rfl⟩ ⟨s, rfl⟩
    refine ⟨t + s, ?_⟩
    change orthantExp ((t + s) • a) = orthantExp (t • a) * orthantExp (s • a)
    rw [add_smul, orthantExp_add]
  one_mem' := ⟨0, by simp⟩
  inv_mem' := by
    rintro _ ⟨t, rfl⟩
    refine ⟨-t, ?_⟩
    apply orthantLog_injective
    change orthantLog (orthantExp ((-t) • a)) = orthantLog (orthantExp (t • a))⁻¹
    rw [orthantLog_inv, orthantLog_orthantExp, orthantLog_orthantExp, neg_smul]

@[simp]
lemma mem_subgroupH_iff (a : ι → ℝ) (x : PositiveOrthant ι) :
    x ∈ subgroupH a ↔ ∃ t : ℝ, orthantExp (t • a) = x :=
  Iff.rfl

/-- Every scalar multiple `c • a` (`c ≠ 0`) generates the same subgroup as `a`. -/
theorem subgroupH_eq_smul (a : ι → ℝ) {c : ℝ} (hc : c ≠ 0) :
    subgroupH (c • a) = subgroupH a := by
  ext x
  simp only [mem_subgroupH_iff]
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨t * c, by rw [mul_smul]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨t / c, ?_⟩
    rw [smul_smul, div_mul_cancel₀ _ hc]

/-- Real line $\mathbb{R} a \subset \mathbb{R}^\iota$. -/
abbrev lineSubmodule (a : ι → ℝ) : Submodule ℝ (ι → ℝ) :=
  Submodule.span ℝ ({a} : Set (ι → ℝ))

lemma isClosed_lineSubmodule (a : ι → ℝ) :
    IsClosed (lineSubmodule a : Set (ι → ℝ)) :=
  Submodule.isClosed_of_finiteDimensional (lineSubmodule a)

/-- Characterization of `subgroupH a` as the 1-parameter linear span in
`Additive (PositiveOrthant ι)`. -/
theorem mem_subgroupH_iff_mem_span (a : ι → ℝ) (x : PositiveOrthant ι) :
    x ∈ subgroupH a ↔
      Additive.ofMul x ∈ Submodule.span ℝ ({Additive.ofMul (orthantExp a)} :
        Set (Additive (PositiveOrthant ι))) := by
  rw [Submodule.mem_span_singleton, mem_subgroupH_iff]
  refine exists_congr fun t ↦ ?_
  change (orthantExp (t • a) = x) ↔
    (Additive.ofMul (orthantSmul t (orthantExp a)) = Additive.ofMul x)
  rw [orthantExp_smul]
  rfl

/-- Every one-dimensional linear subspace of `(PositiveOrthant ι, ⊕, ⊙)` is of the form
`subgroupH a` for some nonzero `a : ι → ℝ`, and conversely (`BG_QuotientMetrics.tex`, line 138). -/
theorem finrank_eq_one_iff_exists_subgroupH (S : Submodule ℝ (Additive (PositiveOrthant ι))) :
    Module.finrank ℝ S = 1 ↔
      ∃ a : ι → ℝ, a ≠ 0 ∧
        (S : Set (Additive (PositiveOrthant ι))) =
          Additive.ofMul '' (subgroupH a : Set (PositiveOrthant ι)) := by
  classical
  rw [finrank_eq_one_iff']
  constructor
  · rintro ⟨⟨v, hvS⟩, hv0, hspan⟩
    let a : ι → ℝ := orthantLog (Additive.toMul v)
    have ha0 : a ≠ 0 := by
      intro hzero
      apply hv0
      ext1
      have hto : Additive.toMul v = 1 := by
        rw [← orthantExp_orthantLog (Additive.toMul v),
          show orthantLog (Additive.toMul v) = 0 from hzero, orthantExp_zero]
      exact congrArg Additive.ofMul hto
    refine ⟨a, ha0, ?_⟩
    ext w
    simp only [SetLike.mem_coe, Set.mem_image, SetLike.mem_coe]
    constructor
    · intro hwS
      obtain ⟨c, hc⟩ := hspan ⟨w, hwS⟩
      refine ⟨orthantExp (c • a), ⟨c, rfl⟩, ?_⟩
      have hcw := congrArg Subtype.val hc
      change c • v = w at hcw
      change Additive.ofMul (orthantExp (c • orthantLog (Additive.toMul v))) = w
      rw [orthantExp_smul, orthantExp_orthantLog]
      exact hcw
    · rintro ⟨x, ⟨t, rfl⟩, rfl⟩
      have hv_eq : Additive.ofMul (orthantExp a) = v := by
        change Additive.ofMul (orthantExp (orthantLog (Additive.toMul v))) = v
        rw [orthantExp_orthantLog]
        rfl
      change Additive.ofMul (orthantExp (t • a)) ∈ S
      rw [orthantExp_smul]
      change t • Additive.ofMul (orthantExp a) ∈ S
      rw [hv_eq]
      exact S.smul_mem t hvS
  · rintro ⟨a, ha0, hS⟩
    have hv_mem : Additive.ofMul (orthantExp a) ∈ S := by
      rw [← SetLike.mem_coe, hS]
      exact ⟨orthantExp a, ⟨1, by simp⟩, rfl⟩
    refine ⟨⟨Additive.ofMul (orthantExp a), hv_mem⟩, ?_, ?_⟩
    · intro hzero
      apply ha0
      have hv0 : orthantExp a = 1 := congrArg (fun z : S ↦ Additive.toMul z.1) hzero
      rw [← orthantLog_orthantExp a, hv0, orthantLog_one]
    · rintro ⟨w, hwS⟩
      have hw' : w ∈ Additive.ofMul '' (subgroupH a : Set (PositiveOrthant ι)) := by
        simpa only [← SetLike.mem_coe, hS] using hwS
      rcases hw' with ⟨x, ⟨t, rfl⟩, rfl⟩
      refine ⟨t, Subtype.ext ?_⟩
      change t • Additive.ofMul (orthantExp a) = Additive.ofMul (orthantExp (t • a))
      change Additive.ofMul (orthantSmul t (orthantExp a)) = Additive.ofMul (orthantExp (t • a))
      rw [orthantExp_smul]

/-- Quotient group $\mathbb{R}^\iota_{>0} / H_a$. -/
abbrev AmbientQuotient (ι : Type*) (a : ι → ℝ) : Type _ :=
  PositiveOrthant ι ⧸ subgroupH a

/-- Quotient projection $\pi_a : \mathbb{R}^\iota_{>0} \to \mathbb{R}^\iota_{>0} / H_a$. -/
noncomputable def quotientProj (a : ι → ℝ) :
    PositiveOrthant ι →* AmbientQuotient ι a :=
  QuotientGroup.mk' (subgroupH a)

lemma quotientProj_def (a : ι → ℝ) :
    quotientProj a = QuotientGroup.mk' (subgroupH a) :=
  rfl

@[simp]
lemma quotientProj_apply (a : ι → ℝ) (x : PositiveOrthant ι) :
    quotientProj a x = QuotientGroup.mk x :=
  rfl

/-- Quotient tangent space $\mathbb{R}^\iota / \mathbb{R} a$, packaged to carry a unique
normed topology. -/
@[ext]
structure TangentQuotient (ι : Type*) (a : ι → ℝ) : Type _ where
  /-- Underlying equivalence class in `(ι → ℝ) ⧸ lineSubmodule a`. -/
  toQuot : (ι → ℝ) ⧸ lineSubmodule a

instance instZeroTangentQuotient (a : ι → ℝ) : Zero (TangentQuotient ι a) := ⟨⟨0⟩⟩
instance instAddTangentQuotient (a : ι → ℝ) : Add (TangentQuotient ι a) :=
  ⟨fun x y ↦ ⟨x.toQuot + y.toQuot⟩⟩
instance instNegTangentQuotient (a : ι → ℝ) : Neg (TangentQuotient ι a) := ⟨fun x ↦ ⟨-x.toQuot⟩⟩
instance instSubTangentQuotient (a : ι → ℝ) : Sub (TangentQuotient ι a) :=
  ⟨fun x y ↦ ⟨x.toQuot - y.toQuot⟩⟩
instance instNSMulTangentQuotient (a : ι → ℝ) : SMul ℕ (TangentQuotient ι a) :=
  ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instZSMulTangentQuotient (a : ι → ℝ) : SMul ℤ (TangentQuotient ι a) :=
  ⟨fun n x ↦ ⟨n • x.toQuot⟩⟩
instance instRSMulTangentQuotient (a : ι → ℝ) : SMul ℝ (TangentQuotient ι a) :=
  ⟨fun c x ↦ ⟨c • x.toQuot⟩⟩

noncomputable instance instAddCommGroupTangentQuotient (a : ι → ℝ) :
    AddCommGroup (TangentQuotient ι a) :=
  Function.Injective.addCommGroup TangentQuotient.toQuot
    (fun _ _ h ↦ TangentQuotient.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Additive map unwrapping `TangentQuotient ι a` into `(ι → ℝ) ⧸ lineSubmodule a`. -/
def TangentQuotient.toQuotAddHom (a : ι → ℝ) :
    TangentQuotient ι a →+ (ι → ℝ) ⧸ lineSubmodule a where
  toFun := TangentQuotient.toQuot
  map_zero' := rfl
  map_add' _ _ := rfl

noncomputable instance instModuleRealTangentQuotient (a : ι → ℝ) :
    Module ℝ (TangentQuotient ι a) :=
  Function.Injective.module ℝ (TangentQuotient.toQuotAddHom a)
    (fun _ _ h ↦ TangentQuotient.ext h) (fun _ _ ↦ rfl)

/-- Real linear map unwrapping `TangentQuotient ι a` into `(ι → ℝ) ⧸ lineSubmodule a`. -/
noncomputable def TangentQuotient.toQuotLM (a : ι → ℝ) :
    TangentQuotient ι a →ₗ[ℝ] (ι → ℝ) ⧸ lineSubmodule a where
  toFun := TangentQuotient.toQuot
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Quotient linear projection `(ι → ℝ) →ₗ[ℝ] TangentQuotient ι a`. -/
noncomputable def tangentQuotientMkLM (a : ι → ℝ) : (ι → ℝ) →ₗ[ℝ] TangentQuotient ι a where
  toFun ξ := ⟨Submodule.Quotient.mk ξ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma tangentQuotientMkLM_surjective (a : ι → ℝ) :
    Function.Surjective (tangentQuotientMkLM a) := by
  rintro ⟨q⟩
  obtain ⟨ξ, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  exact ⟨ξ, rfl⟩

lemma tangentQuotientMkLM_eq_zero_iff (a : ι → ℝ) (ξ : ι → ℝ) :
    tangentQuotientMkLM a ξ = 0 ↔ ξ ∈ lineSubmodule a := by
  change (⟨Submodule.Quotient.mk ξ⟩ : TangentQuotient ι a) = ⟨0⟩ ↔ _
  rw [TangentQuotient.ext_iff]
  exact Submodule.Quotient.mk_eq_zero (lineSubmodule a)

private lemma orthantLog_mem_lineSubmodule_iff (a : ι → ℝ) (x : PositiveOrthant ι) :
    orthantLog x ∈ lineSubmodule a ↔ x ∈ subgroupH a := by
  rw [Submodule.mem_span_singleton, mem_subgroupH_iff]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨t, ?_⟩
    apply orthantLog_injective
    rw [orthantLog_orthantExp, ht]
  · rintro ⟨t, rfl⟩
    exact ⟨t, (orthantLog_orthantExp (t • a)).symm⟩

/-- Additive homomorphism descending `ξ ↦ quotientProj a (orthantExp ξ)` to
`(ι → ℝ) ⧸ lineSubmodule a`. -/
noncomputable def lineQuotientToAmbientQuotient (a : ι → ℝ) :
    ((ι → ℝ) ⧸ lineSubmodule a) →+ Additive (AmbientQuotient ι a) :=
  QuotientAddGroup.lift (lineSubmodule a).toAddSubgroup
    { toFun := fun ξ ↦ Additive.ofMul (quotientProj a (orthantExp ξ))
      map_zero' := by simp
      map_add' := fun ξ η ↦ by rw [orthantExp_add, map_mul]; rfl }
    fun ξ hξ ↦ by
      have h1 : quotientProj a (orthantExp ξ) = 1 := by
        rw [quotientProj, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff, mem_subgroupH_iff]
        obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hξ
        exact ⟨t, by rw [ht]⟩
      change Additive.ofMul (quotientProj a (orthantExp ξ)) = 0
      rw [h1]
      rfl

/-- Inverse map of `quotientMulEquiv`. -/
noncomputable def multTangentToQuotient (a : ι → ℝ) :
    Multiplicative (TangentQuotient ι a) →* AmbientQuotient ι a where
  toFun z := Additive.toMul (lineQuotientToAmbientQuotient a (Multiplicative.toAdd z).toQuot)
  map_one' := by
    change Additive.toMul (lineQuotientToAmbientQuotient a 0) = 1
    simp
  map_mul' z₁ z₂ := by
    change Additive.toMul
        (lineQuotientToAmbientQuotient a
          ((Multiplicative.toAdd z₁).toQuot + (Multiplicative.toAdd z₂).toQuot)) =
      Additive.toMul (lineQuotientToAmbientQuotient a (Multiplicative.toAdd z₁).toQuot) *
        Additive.toMul (lineQuotientToAmbientQuotient a (Multiplicative.toAdd z₂).toQuot)
    rw [map_add]
    rfl

private lemma multTangentToQuotient_eq_rightInverse (a : ι → ℝ)
    (sec : TangentQuotient ι a →ₗ[ℝ] (ι → ℝ))
    (hsec : ∀ v, tangentQuotientMkLM a (sec v) = v)
    (z : Multiplicative (TangentQuotient ι a)) :
    multTangentToQuotient a z =
      quotientProj a (orthantExp (sec (Multiplicative.toAdd z))) := by
  have hmk :
      (⟨Submodule.Quotient.mk (sec (Multiplicative.toAdd z))⟩ : TangentQuotient ι a) =
        Multiplicative.toAdd z :=
    hsec (Multiplicative.toAdd z)
  have hq :
      (Multiplicative.toAdd z).toQuot =
        Submodule.Quotient.mk (sec (Multiplicative.toAdd z)) := by
    simpa using congrArg TangentQuotient.toQuot hmk.symm
  change Additive.toMul (lineQuotientToAmbientQuotient a (Multiplicative.toAdd z).toQuot) = _
  rw [hq]
  rfl

instance instFiniteDimensionalTangentQuotient [Finite ι] (a : ι → ℝ) :
    FiniteDimensional ℝ (TangentQuotient ι a) :=
  Module.Finite.of_surjective
    (tangentQuotientMkLM a)
    (tangentQuotientMkLM_surjective a)

section FiniteQuotient

variable [Fintype ι]

noncomputable instance instNormedAddCommGroupTangentQuotient (a : ι → ℝ) :
    NormedAddCommGroup (TangentQuotient ι a) :=
  have : IsClosed (lineSubmodule a : Set (ι → ℝ)) := isClosed_lineSubmodule a
  NormedAddCommGroup.induced (TangentQuotient ι a) ((ι → ℝ) ⧸ lineSubmodule a)
    (TangentQuotient.toQuotAddHom a) (fun _ _ h ↦ TangentQuotient.ext h)

noncomputable instance instNormedSpaceTangentQuotient (a : ι → ℝ) :
    NormedSpace ℝ (TangentQuotient ι a) :=
  have : IsClosed (lineSubmodule a : Set (ι → ℝ)) := isClosed_lineSubmodule a
  NormedSpace.induced ℝ (TangentQuotient ι a) ((ι → ℝ) ⧸ lineSubmodule a)
    (TangentQuotient.toQuotLM a)

noncomputable instance instCompleteSpaceTangentQuotient (a : ι → ℝ) :
    CompleteSpace (TangentQuotient ι a) :=
  FiniteDimensional.completeSpace ℝ (TangentQuotient ι a)

/-- Differential $D\pi_a(1) : \mathbb{R}^\iota \to T_{[1]}(\mathbb{R}^\iota_{>0}/H_a)$. -/
noncomputable def quotientProjDeriv (a : ι → ℝ) : (ι → ℝ) →L[ℝ] TangentQuotient ι a :=
  LinearMap.toContinuousLinearMap (tangentQuotientMkLM a)

/-- Forward map of `quotientMulEquiv`. -/
noncomputable def quotientToMultTangent (a : ι → ℝ) :
    AmbientQuotient ι a →* Multiplicative (TangentQuotient ι a) :=
  QuotientGroup.lift (subgroupH a)
    { toFun := fun x ↦ Multiplicative.ofAdd (quotientProjDeriv a (orthantLog x))
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [orthantLog_mul, map_add]
        rfl }
    fun x hx ↦ by
      change Multiplicative.ofAdd (quotientProjDeriv a (orthantLog x)) = 1
      have hmem : orthantLog x ∈ lineSubmodule a :=
        (orthantLog_mem_lineSubmodule_iff a x).mpr hx
      have hq : quotientProjDeriv a (orthantLog x) = 0 := by
        rw [quotientProjDeriv, LinearMap.coe_toContinuousLinearMap']
        exact (tangentQuotientMkLM_eq_zero_iff a (orthantLog x)).mpr hmem
      rw [hq]
      rfl

/-- Topological group isomorphism identifying `AmbientQuotient ι a` with
`Multiplicative (TangentQuotient ι a)`. -/
noncomputable def quotientMulEquiv (a : ι → ℝ) :
    AmbientQuotient ι a ≃ₜ* Multiplicative (TangentQuotient ι a) where
  toFun := quotientToMultTangent a
  invFun := multTangentToQuotient a
  left_inv q := by
    induction q using QuotientGroup.induction_on with
    | H x =>
      change Additive.toMul (lineQuotientToAmbientQuotient a
        (Submodule.Quotient.mk (orthantLog x))) = QuotientGroup.mk x
      change quotientProj a (orthantExp (orthantLog x)) = QuotientGroup.mk x
      simp [quotientProj]
  right_inv z := by
    obtain ⟨v, rfl⟩ := Multiplicative.ofAdd.surjective z
    obtain ⟨ξ, rfl⟩ := tangentQuotientMkLM_surjective a v
    change Multiplicative.ofAdd (quotientProjDeriv a (orthantLog (orthantExp ξ))) =
      Multiplicative.ofAdd (tangentQuotientMkLM a ξ)
    simp only [orthantLog_orthantExp]
    rfl
  map_mul' q₁ q₂ := map_mul (quotientToMultTangent a) q₁ q₂
  continuous_toFun := by
    have hlog_cont : Continuous (orthantLog (ι := ι)) :=
      continuous_toAdd.comp orthantMulEquiv.symm.continuous
    rw [(QuotientGroup.isQuotientMap_mk (subgroupH a)).continuous_iff]
    exact continuous_ofAdd.comp ((quotientProjDeriv a).continuous.comp hlog_cont)
  continuous_invFun := by
    obtain ⟨sec, hsec⟩ := (tangentQuotientMkLM a).exists_rightInverse_of_surjective
      (LinearMap.range_eq_top.mpr (tangentQuotientMkLM_surjective a))
    have hsec_apply : ∀ v, tangentQuotientMkLM a (sec v) = v :=
      fun v ↦ DFunLike.congr_fun hsec v
    have heq :
        (multTangentToQuotient a :
            Multiplicative (TangentQuotient ι a) → AmbientQuotient ι a) =
          fun z ↦ quotientProj a (orthantExp (sec (Multiplicative.toAdd z))) :=
      funext (multTangentToQuotient_eq_rightInverse a sec hsec_apply)
    rw [heq]
    have hcont : Continuous sec := sec.continuous_of_finiteDimensional
    exact QuotientGroup.continuous_mk.comp
      ((orthantMulEquiv.continuous.comp continuous_ofAdd).comp (hcont.comp continuous_toAdd))

noncomputable instance instChartedSpaceAmbientQuotient (a : ι → ℝ) :
    ChartedSpace (TangentQuotient ι a) (AmbientQuotient ι a) :=
  (quotientMulEquiv a).toHomeomorph.pullbackChartedSpace

noncomputable instance instLieGroupAmbientQuotient (a : ι → ℝ) :
    LieGroup 𝓘(ℝ, TangentQuotient ι a) ∞ (AmbientQuotient ι a) :=
  (quotientMulEquiv a).lieGroup_pullbackChartedSpace

/-- Quotient exponential map `quotientExp a : TangentQuotient ι a → AmbientQuotient ι a`. -/
noncomputable def quotientExp (a : ι → ℝ) (v : TangentQuotient ι a) : AmbientQuotient ι a :=
  (quotientMulEquiv a).symm (Multiplicative.ofAdd v)

/-- Quotient logarithm map `quotientLog a : AmbientQuotient ι a → TangentQuotient ι a`. -/
noncomputable def quotientLog (a : ι → ℝ) (q : AmbientQuotient ι a) : TangentQuotient ι a :=
  Multiplicative.toAdd (quotientMulEquiv a q)

@[simp]
lemma quotientLog_quotientExp (a : ι → ℝ) (v : TangentQuotient ι a) :
    quotientLog a (quotientExp a v) = v := by
  simp [quotientLog, quotientExp]

@[simp]
lemma quotientExp_quotientLog (a : ι → ℝ) (q : AmbientQuotient ι a) :
    quotientExp a (quotientLog a q) = q := by
  simp [quotientLog, quotientExp]

/-- Commutative diagram (lines 146–148): `π_a ∘ Exp = Exp_a ∘ Dπ_a(1)`. -/
theorem quotientProj_comp_orthantExp (a : ι → ℝ) (ξ : ι → ℝ) :
    quotientProj a (orthantExp ξ) = quotientExp a (quotientProjDeriv a ξ) := by
  have hL :
      quotientLog a (quotientProj a (orthantExp ξ)) =
        quotientLog a (quotientExp a (quotientProjDeriv a ξ)) := by
    rw [quotientLog_quotientExp]
    change quotientProjDeriv a (orthantLog (orthantExp ξ)) = quotientProjDeriv a ξ
    simp
  exact (quotientMulEquiv a).injective (by
    simpa [quotientLog] using hL)

/-- Commutative diagram (lines 146–148): `Log_a ∘ π_a = Dπ_a(1) ∘ Log`. -/
theorem quotientLog_comp_quotientProj (a : ι → ℝ) (x : PositiveOrthant ι) :
    quotientLog a (quotientProj a x) = quotientProjDeriv a (orthantLog x) :=
  rfl

/-- Scalar multiplication on `AmbientQuotient ι a` induced by `quotientExp`/`quotientLog`. -/
noncomputable def quotientSmul (a : ι → ℝ) (c : ℝ) (q : AmbientQuotient ι a) :
    AmbientQuotient ι a :=
  quotientExp a (c • quotientLog a q)

/-- `quotientProj a` intertwines `orthantSmul` with `quotientSmul`. -/
theorem quotientSmul_proj (a : ι → ℝ) (c : ℝ) (x : PositiveOrthant ι) :
    quotientSmul a c (quotientProj a x) = quotientProj a (orthantSmul c x) := by
  rw [quotientSmul, quotientLog_comp_quotientProj, orthantSmul_def,
    quotientProj_comp_orthantExp, map_smul]

/-- `Additive (AmbientQuotient ι a)` forms a real vector space under the quotient group law
and `quotientSmul`. -/
noncomputable instance instModuleAdditiveAmbientQuotient (a : ι → ℝ) :
    Module ℝ (Additive (AmbientQuotient ι a)) where
  smul c q := Additive.ofMul (quotientSmul a c (Additive.toMul q))
  one_smul q := by
    change quotientExp a ((1 : ℝ) • quotientLog a (Additive.toMul q)) = Additive.toMul q
    rw [one_smul, quotientExp_quotientLog]
  mul_smul c₁ c₂ q := by
    change quotientExp a ((c₁ * c₂) • quotientLog a (Additive.toMul q)) =
      quotientExp a (c₁ • quotientLog a (quotientExp a (c₂ • quotientLog a (Additive.toMul q))))
    rw [quotientLog_quotientExp, mul_smul]
  smul_zero c := by
    change quotientExp a (c • quotientLog a 1) = 1
    have h1 : quotientLog a (1 : AmbientQuotient ι a) = 0 := by
      simp [quotientLog]
    rw [h1, smul_zero]
    exact (quotientMulEquiv a).symm.map_one
  smul_add c q₁ q₂ := by
    change quotientExp a (c • quotientLog a (Additive.toMul q₁ * Additive.toMul q₂)) =
      quotientExp a (c • quotientLog a (Additive.toMul q₁)) *
        quotientExp a (c • quotientLog a (Additive.toMul q₂))
    have hlog_mul : ∀ u v : AmbientQuotient ι a,
        quotientLog a (u * v) = quotientLog a u + quotientLog a v := fun u v ↦ by
      simp [quotientLog]
    have hexp_add : ∀ ξ η : TangentQuotient ι a,
        quotientExp a (ξ + η) = quotientExp a ξ * quotientExp a η := fun ξ η ↦ by
      change (quotientMulEquiv a).symm (Multiplicative.ofAdd ξ * Multiplicative.ofAdd η) = _
      rw [map_mul]
      rfl
    rw [hlog_mul, smul_add, hexp_add]
  add_smul c₁ c₂ q := by
    change quotientExp a ((c₁ + c₂) • quotientLog a (Additive.toMul q)) =
      quotientExp a (c₁ • quotientLog a (Additive.toMul q)) *
        quotientExp a (c₂ • quotientLog a (Additive.toMul q))
    have hexp_add : ∀ ξ η : TangentQuotient ι a,
        quotientExp a (ξ + η) = quotientExp a ξ * quotientExp a η := fun ξ η ↦ by
      change (quotientMulEquiv a).symm (Multiplicative.ofAdd ξ * Multiplicative.ofAdd η) = _
      rw [map_mul]
      rfl
    rw [add_smul, hexp_add]
  zero_smul q := by
    change quotientExp a ((0 : ℝ) • quotientLog a (Additive.toMul q)) = 1
    rw [zero_smul]
    exact (quotientMulEquiv a).symm.map_one

/-- `quotientLog a` and `quotientExp a` form a real linear isomorphism between
`Additive (AmbientQuotient ι a)` and `TangentQuotient ι a` (lines 150–151). -/
noncomputable def quotientLogLinearEquiv (a : ι → ℝ) :
    Additive (AmbientQuotient ι a) ≃ₗ[ℝ] TangentQuotient ι a where
  toFun q := quotientLog a (Additive.toMul q)
  invFun v := Additive.ofMul (quotientExp a v)
  left_inv q := quotientExp_quotientLog a (Additive.toMul q)
  right_inv v := quotientLog_quotientExp a v
  map_add' q₁ q₂ := by
    change quotientLog a (Additive.toMul q₁ * Additive.toMul q₂) =
      quotientLog a (Additive.toMul q₁) + quotientLog a (Additive.toMul q₂)
    simp [quotientLog]
  map_smul' c q := by
    change quotientLog a (quotientSmul a c (Additive.toMul q)) =
      c • quotientLog a (Additive.toMul q)
    rw [quotientSmul, quotientLog_quotientExp]

end FiniteQuotient

end SubgroupQuotient

end Papers.arxiv_2206_03774

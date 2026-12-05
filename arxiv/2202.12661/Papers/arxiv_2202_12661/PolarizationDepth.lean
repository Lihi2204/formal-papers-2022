module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. A. Seyed Fakhari, "Lower bounds for the
   depth of second power of edge ideals", arXiv:2202.12661v1, https://arxiv.org/abs/2202.12661.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.Polarization
public import Papers.arxiv_2202_12661.MonomialColon

import PaperLib.RingTheory.Depth.Exact
import PaperLib.RingTheory.Depth.Grade
import TauCeti.RingTheory.Depth.Basic

/-!
# Monomial Polarization Depth Shift and Polarized Quadratic Colon Graphs

This module formalizes the polarization depth-shift identities and the polarized quadratic colon
graph construction used in S. A. Seyed Fakhari, *Lower bounds for the depth of second power of edge
ideals* (`arXiv:2202.12661v1`), in Lean with standard axioms over arbitrary universes `K : Type u`,
`W : Type v`:

1. **One-step polarization peeling depth shift**: peeling a single variable copy increases the
   `idealOfVars`-depth of the quotient by `1` (`depth_quotient_peelIdeal`), via non-zerodivisor
   regularity of `X none - X (some x)` and the graded shear equivalence.
2. **General polarization depth shift**: polarizing a monomial ideal `I` with coordinate bound `b`
   increases both quotient and ideal `idealOfVars`-depth by `∑ v, (max 1 (b v) - 1)`
   (`depth_quotient_polarizeIdeal`, `depth_ideal_polarizeIdeal`).
3. **Polarized quadratic colon graph**: the bound `colonPolarBound G₀ u v`, the polarized graph
   `polarizedColonGraph G₀ u v` with whisker edges at every common neighbor of `u` and `v`, the
   exact ideal equality `polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal`, and the depth shift
   `depth_polarizedColonGraph_edgeIdeal`.

## Main declarations

* `Papers.arxiv_2202_12661.depth_quotient_peelIdeal`
* `Papers.arxiv_2202_12661.depth_quotient_polarizeIdeal`
* `Papers.arxiv_2202_12661.depth_ideal_polarizeIdeal`
* `Papers.arxiv_2202_12661.colonPolarBound`
* `Papers.arxiv_2202_12661.minimalMonomialExponents_colon_le_colonPolarBound`
* `Papers.arxiv_2202_12661.polarizedColonGraph`
* `Papers.arxiv_2202_12661.polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal`
* `Papers.arxiv_2202_12661.depth_polarizedColonGraph_edgeIdeal`

## Source correspondence

Cites `main.tex` (`arXiv:2202.12661v1`):
* Polarization preliminaries (Section 2, lines 124–136; , ):
  `depth_quotient_polarizeIdeal`, `depth_ideal_polarizeIdeal`.
*  quadratic colon polarization, graph `H`, and depth shift (,
  , , , , lines 277–334):
  `colonPolarBound`, `polarizedColonGraph`, `polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal`,
  `depth_polarizedColonGraph_edgeIdeal`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators DirectSum Pointwise

universe u v

namespace Papers.arxiv_2202_12661

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### 1. Polarization Depth Shift -/

section PolarizationDepthShift

private noncomputable def quotSMulTopEquivQuotSup {R : Type*} [CommRing R] (J : Ideal R) (a : R) :
    QuotSMulTop a (R ⧸ J) ≃ₗ[R] R ⧸ (J ⊔ Ideal.span {a}) := by
  let π : R ⧸ J →ₗ[R] R ⧸ (J ⊔ Ideal.span {a}) :=
    Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {a})
  have hsurj : Function.Surjective π := Submodule.factor_surjective _
  have hker : LinearMap.ker π = a • (⊤ : Submodule R (R ⧸ J)) := by
    ext x
    induction x using Submodule.Quotient.induction_on with | H r =>
    rw [LinearMap.mem_ker]
    change Submodule.mkQ (J ⊔ Ideal.span {a}) r = 0 ↔ _
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Submodule.mem_sup,
      Submodule.mem_smul_pointwise_iff_exists]
    refine ⟨fun ⟨h, hh, b, hb, hbr⟩ ↦ ?_, fun ⟨y, _, hy⟩ ↦ ?_⟩
    · obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      refine ⟨Submodule.Quotient.mk s, trivial, ?_⟩
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ J)
      rw [Submodule.Quotient.eq]
      exact (show a * s - r = -h by rw [← hbr]; ring) ▸ J.neg_mem hh
    · induction y using Submodule.Quotient.induction_on with | H s =>
      change Submodule.Quotient.mk (a * s) = (Submodule.Quotient.mk r : R ⧸ J) at hy
      rw [Submodule.Quotient.eq] at hy
      have hmem : r - a * s ∈ J := (show r - a * s = -(a * s - r) by ring) ▸ J.neg_mem hy
      exact ⟨r - a * s, hmem, a * s, Ideal.mem_span_singleton'.mpr ⟨s, mul_comm s a⟩, by ring⟩
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans (π.quotKerEquivOfSurjective hsurj)

private lemma map_peelShearEquiv_idealOfVars {R V : Type*} [CommRing R] (x : V) :
    (MvPolynomial.idealOfVars (Option V) R).map (MvPolynomial.peelShearEquiv R x).toRingHom =
      MvPolynomial.idealOfVars (Option V) R := by
  refine le_antisymm ?_ ?_
  · rw [MvPolynomial.idealOfVars, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨o, rfl⟩, rfl⟩
    rw [SetLike.mem_coe]
    change (MvPolynomial.peelShearEquiv R x) (MvPolynomial.X o) ∈
      MvPolynomial.idealOfVars (Option V) R
    cases o with
    | none =>
      rw [MvPolynomial.peelShearEquiv_X_none]
      exact Ideal.add_mem _ (Ideal.subset_span ⟨none, rfl⟩) (Ideal.subset_span ⟨some x, rfl⟩)
    | some v =>
      rw [MvPolynomial.peelShearEquiv_X_some]
      exact Ideal.subset_span ⟨some v, rfl⟩
  · rw [MvPolynomial.idealOfVars, Ideal.span_le]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe]
    cases o with
    | none =>
      have hsub : MvPolynomial.peelShearEquiv R x
          (MvPolynomial.X none - MvPolynomial.X (some x)) = MvPolynomial.X none :=
        MvPolynomial.peelShearEquiv_sub_X R x
      have hmem : MvPolynomial.X (none : Option V) - MvPolynomial.X (some x) ∈
          MvPolynomial.idealOfVars (Option V) R :=
        Ideal.sub_mem _ (Ideal.subset_span ⟨none, rfl⟩) (Ideal.subset_span ⟨some x, rfl⟩)
      exact hsub ▸ Ideal.mem_map_of_mem (MvPolynomial.peelShearEquiv R x).toRingHom hmem
    | some v =>
      have hfix : MvPolynomial.peelShearEquiv R x (MvPolynomial.X (some v)) =
          MvPolynomial.X (some v) := MvPolynomial.peelShearEquiv_X_some R x v
      exact hfix ▸ Ideal.mem_map_of_mem (MvPolynomial.peelShearEquiv R x).toRingHom
        (Ideal.subset_span ⟨some v, rfl⟩)

/-- **One-step peeling quotient depth shift.** Over `[Field K] [Finite V]`, for any monomial ideal
`I` of `MvPolynomial V K` and variable `x : V`, peeling one copy off `x` increases quotient depth
by `1`. -/
theorem depth_quotient_peelIdeal {K : Type u} {V : Type v} [Field K] [Finite V] (x : V)
    {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I) :
    (MvPolynomial.idealOfVars (Option V) K).depth
        (ModuleCat.of (MvPolynomial (Option V) K)
          (MvPolynomial (Option V) K ⧸ MvPolynomial.peelIdeal K x I)) =
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) + 1 := by
  let S' := MvPolynomial (Option V) K
  let 𝔪' := MvPolynomial.idealOfVars (Option V) K
  let P := MvPolynomial.peelIdeal K x I
  let a : S' := MvPolynomial.X none - MvPolynomial.X (some x)
  have ha_mem : a ∈ 𝔪' :=
    Ideal.sub_mem _ (Ideal.subset_span ⟨none, rfl⟩) (Ideal.subset_span ⟨some x, rfl⟩)
  have hcolon : P.colon {a} = P := MvPolynomial.colon_peelIdeal_sub_X_eq_self x I
  have ha_reg : IsSMulRegular (S' ⧸ P) a := fun q₁ q₂ hq ↦ by
    induction q₁ using Submodule.Quotient.induction_on with | H r₁ =>
    induction q₂ using Submodule.Quotient.induction_on with | H r₂ =>
    change Ideal.Quotient.mk P (a * r₁) = Ideal.Quotient.mk P (a * r₂) at hq
    rw [Ideal.Quotient.eq, ← mul_sub] at hq
    have hmem : r₁ - r₂ ∈ P.colon {a} := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm]; exact hq
    rw [hcolon] at hmem
    exact Ideal.Quotient.eq.mpr hmem
  have hred := 𝔪'.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S' (S' ⧸ P)) ha_mem ha_reg
  rw [Ideal.depth_eq_of_linearEquiv 𝔪' (quotSMulTopEquivQuotSup P a)] at hred
  rw [← hred]
  congr 1
  let eR : S' ≃+* S' := (MvPolynomial.peelShearEquiv K x).toRingEquiv
  have heR : eR.toRingHom = (MvPolynomial.peelShearEquiv K x).toRingHom := rfl
  let J₁ : Ideal S' := P ⊔ Ideal.span {a}
  let J₂ : Ideal S' := J₁.map eR.toRingHom
  let qEquiv := Ideal.quotientEquiv J₁ J₂ eR rfl
  have htr : 𝔪'.depth (ModuleCat.of S' (S' ⧸ J₁)) = 𝔪'.depth (ModuleCat.of S' (S' ⧸ J₂)) := by
    have hmap_m : 𝔪'.map eR.toRingHom = 𝔪' := map_peelShearEquiv_idealOfVars x
    conv_rhs => rw [← hmap_m]
    exact depth_map_ringEquiv eR 𝔪' qEquiv.toAddEquiv fun b m ↦ by
      change qEquiv (Ideal.Quotient.mk J₁ b * m) = eR b • qEquiv m
      exact map_mul qEquiv (Ideal.Quotient.mk J₁ b) m
  have hJ₂ : J₂ =
      I.map (MvPolynomial.rename Option.some).toRingHom ⊔
        Ideal.span ({MvPolynomial.X (none : Option V)} : Set S') := by
    dsimp [J₂, J₁]
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
    have ha_img : eR a = MvPolynomial.X none := MvPolynomial.peelShearEquiv_sub_X K x
    change Ideal.map eR.toRingHom P ⊔ Ideal.span {eR a} = _
    rw [ha_img, heR]
    exact MvPolynomial.map_peelShearEquiv_peelIdeal_sup_X_none K x hI
  rw [htr, hJ₂]
  let eOpt : V ≃ {o : Option V // o ≠ none} :=
    { toFun := fun v ↦ ⟨some v, Option.some_ne_none v⟩
      invFun := fun o ↦ o.1.get (Option.isSome_iff_ne_none.mpr o.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨o, ho⟩ ↦ by cases o with | none => exact (ho rfl).elim | some _ => rfl }
  let I' : Ideal (MvPolynomial {o : Option V // o ≠ none} K) :=
    I.map (MvPolynomial.rename eOpt).toRingHom
  have hI'hom : I'.IsHomogeneous (MvPolynomial.homogeneousSubmodule {o : Option V // o ≠ none} K) :=
    isHomogeneous_map_rename eOpt hI.isHomogeneous
  have hmap_some : I'.map (MvPolynomial.rename
      (Subtype.val : {o : Option V // o ≠ none} → Option V)).toRingHom =
      I.map (MvPolynomial.rename Option.some).toRingHom := by
    dsimp [I']
    rw [Ideal.map_map]
    congr 1
    exact MvPolynomial.ringHom_ext (fun c ↦ by simp) fun v ↦ by simp [eOpt]
  rw [← hmap_some,
    MvPolynomial.depth_idealOfVars_quotient_map_rename_subtype_val_sup_X (none : Option V) hI'hom,
    depth_quotient_map_rename_equiv eOpt I]

/-- **General polarization quotient depth shift.** Over `[Field K] [Fintype V]`, if `I` is a
monomial ideal of `MvPolynomial V K` whose minimal monomial generators satisfy `α v ≤ max 1 (b v)`
for every `v : V`, then polarizing `I` with bound `b` increases the `idealOfVars`-depth of the
quotient by `(∑ v : V, (max 1 (b v) - 1) : ℕ∞)`. -/
theorem depth_quotient_polarizeIdeal {K : Type u} {V : Type v} [Field K] [Fintype V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v : V, α v ≤ max 1 (b v)) :
    (MvPolynomial.idealOfVars (MvPolynomial.PolarVar b) K).depth
        (ModuleCat.of (MvPolynomial (MvPolynomial.PolarVar b) K)
          (MvPolynomial (MvPolynomial.PolarVar b) K ⧸ MvPolynomial.polarizeIdeal K b I)) =
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) +
        ((∑ v : V, (max 1 (b v) - 1) : ℕ) : ℕ∞) := by
  suffices key : ∀ (N : ℕ) (V : Type v) [Fintype V] (b : V → ℕ)
      (I : Ideal (MvPolynomial V K)),
      (∑ v : V, (max 1 (b v) - 1)) = N → MvPolynomial.IsMonomialIdeal I →
      (∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v : V, α v ≤ max 1 (b v)) →
      (MvPolynomial.idealOfVars (MvPolynomial.PolarVar b) K).depth
          (ModuleCat.of (MvPolynomial (MvPolynomial.PolarVar b) K)
            (MvPolynomial (MvPolynomial.PolarVar b) K ⧸ MvPolynomial.polarizeIdeal K b I)) =
        (MvPolynomial.idealOfVars V K).depth
          (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) + (N : ℕ∞) from
    key _ V b I rfl hI hb
  intro N
  induction N with
  | zero =>
    intro V _ b I hN hI hb
    have hb_le : ∀ v : V, b v ≤ 1 := fun v ↦ by
      have hv : max 1 (b v) - 1 = 0 :=
        Finset.sum_eq_zero_iff.mp hN v (Finset.mem_univ v)
      omega
    have hsqf : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v : V, α v ≤ 1 := fun α hα v ↦ by
      have h1 := hb α hα v
      have h2 := hb_le v
      omega
    rw [← MvPolynomial.map_rename_polarVarUnitEquiv_eq_polarizeIdeal K hb_le hI hsqf,
      Nat.cast_zero, add_zero]
    exact depth_quotient_map_rename_equiv (MvPolynomial.polarVarUnitEquiv b hb_le) I
  | succ m ih =>
    intro V _ b I hN hI hb
    classical
    have hex : ∃ x : V, 2 ≤ b x := by
      by_contra hall
      push Not at hall
      have h0 : (∑ v : V, (max 1 (b v) - 1)) = 0 :=
        Finset.sum_eq_zero fun v _ ↦ by have := hall v; omega
      omega
    obtain ⟨x, hx⟩ := hex
    let b' : Option V → ℕ := MvPolynomial.peelBound b x
    let P : Ideal (MvPolynomial (Option V) K) := MvPolynomial.peelIdeal K x I
    have hP_mon : MvPolynomial.IsMonomialIdeal P := MvPolynomial.isMonomialIdeal_peelIdeal K x I
    have hb'_sum : (∑ o : Option V, (max 1 (b' o) - 1)) = m := by
      rw [Fintype.sum_option]
      have hnone : max 1 (b' none) - 1 = 0 := by simp [b']
      have hsome : (∑ v : V, (max 1 (b' (some v)) - 1)) =
          (∑ v : V, (max 1 (b v) - 1)) - 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x),
          ← Finset.add_sum_erase _ (fun v ↦ max 1 (b v) - 1) (Finset.mem_univ x)]
        have hself : max 1 (b' (some x)) - 1 = (max 1 (b x) - 1) - 1 := by
          simp [b']; omega
        have herase : ∑ v ∈ Finset.univ.erase x, (max 1 (b' (some v)) - 1) =
            ∑ v ∈ Finset.univ.erase x, (max 1 (b v) - 1) :=
          Finset.sum_congr rfl fun v hv ↦ by
            have hvx : v ≠ x := Finset.ne_of_mem_erase hv
            simp [b', hvx]
        rw [hself, herase]; omega
      rw [hnone, zero_add, hsome, hN]; omega
    have hb'_min : ∀ γ ∈ MvPolynomial.minimalMonomialExponents P,
        ∀ o : Option V, γ o ≤ max 1 (b' o) := by
      have hP_span : P = Ideal.span ((fun γ : Option V →₀ ℕ ↦ MvPolynomial.monomial γ (1 : K)) ''
          (MvPolynomial.peelExponent x ''
            (MvPolynomial.minimalMonomialExponents I : Set (V →₀ ℕ)))) := by
        dsimp [P]
        conv_lhs => rw [hI.eq_span_minimalMonomialExponents]
        rw [MvPolynomial.peelIdeal_span_monomial, Set.image_image]
      intro γ hγ o
      have hsub := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
        (B := MvPolynomial.peelExponent x ''
          (MvPolynomial.minimalMonomialExponents I : Set (V →₀ ℕ))) hP_span hγ
      obtain ⟨α, hα, rfl⟩ := hsub
      cases o with
      | none =>
        change MvPolynomial.peelExponent x α none ≤ max 1 (MvPolynomial.peelBound b x none)
        rw [MvPolynomial.peelExponent_none, MvPolynomial.peelBound_none]
        split_ifs <;> omega
      | some v =>
        by_cases hvx : v = x
        · subst hvx
          change MvPolynomial.peelExponent v α (some v) ≤
            max 1 (MvPolynomial.peelBound b v (some v))
          rw [MvPolynomial.peelExponent_some_self, MvPolynomial.peelBound_some_self]
          have hαv := hb α hα v
          have hbv : 2 ≤ b v := hx
          split_ifs <;> omega
        · change MvPolynomial.peelExponent x α (some v) ≤
            max 1 (MvPolynomial.peelBound b x (some v))
          rw [MvPolynomial.peelExponent_some_ne x α hvx, MvPolynomial.peelBound_some_ne b x hvx]
          exact hb α hα v
    rw [← MvPolynomial.map_rename_polarVarPeelEquiv_polarizeIdeal_peelIdeal K b x hx I,
      depth_quotient_map_rename_equiv (MvPolynomial.polarVarPeelEquiv b x hx)
        (MvPolynomial.polarizeIdeal K b' P),
      ih (Option V) b' P hb'_sum hP_mon hb'_min,
      depth_quotient_peelIdeal x hI, Nat.cast_succ, add_assoc, add_comm 1 (m : ℕ∞)]

/-- **General polarization ideal depth shift.** Over `[Field K] [Fintype V]`, if `I` is a nonzero
proper (`I ≠ ⊥`, `I ≠ ⊤`) monomial ideal of `MvPolynomial V K` whose minimal monomial generators
satisfy `α v ≤ max 1 (b v)` for every `v : V`, then polarizing `I` with bound `b` increases the
`idealOfVars`-depth of the ideal itself by `(∑ v : V, (max 1 (b v) - 1) : ℕ∞)`. -/
theorem depth_ideal_polarizeIdeal {K : Type u} {V : Type v} [Field K] [Fintype V]
    (b : V → ℕ) {I : Ideal (MvPolynomial V K)} (hI : MvPolynomial.IsMonomialIdeal I)
    (hbot : I ≠ ⊥) (htop : I ≠ ⊤)
    (hb : ∀ α ∈ MvPolynomial.minimalMonomialExponents I, ∀ v : V, α v ≤ max 1 (b v)) :
    (MvPolynomial.idealOfVars (MvPolynomial.PolarVar b) K).depth
        (ModuleCat.of (MvPolynomial (MvPolynomial.PolarVar b) K)
          ↥(MvPolynomial.polarizeIdeal K b I)) =
      (MvPolynomial.idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) ↥I) +
        ((∑ v : V, (max 1 (b v) - 1) : ℕ) : ℕ∞) := by
  let P := MvPolynomial.polarizeIdeal K b I
  have hPbot : P ≠ ⊥ := fun hPb ↦ by
    have hne_bot : ∃ f ∈ I, f ≠ 0 := by
      by_contra h
      push Not at h
      exact hbot (Ideal.ext fun x ↦ ⟨fun hx ↦ Ideal.mem_bot.mpr (h x hx),
        fun hx ↦ (Ideal.mem_bot.mp hx) ▸ I.zero_mem⟩)
    obtain ⟨f, hfI, _⟩ := hne_bot
    have hsupp_ne : f.support.Nonempty := by
      rwa [Finset.nonempty_iff_ne_empty, ne_eq, MvPolynomial.support_eq_empty]
    obtain ⟨α, hαsupp⟩ := hsupp_ne
    have hαI : MvPolynomial.monomial α (1 : K) ∈ I := hI.mem_iff.mp hfI α hαsupp
    have hmemP : MvPolynomial.monomial (MvPolynomial.polarizeExponent b α) (1 : K) ∈ P :=
      Ideal.subset_span ⟨α, MvPolynomial.mem_monomialUpperSet_iff.mpr hαI, rfl⟩
    rw [hPb, Ideal.mem_bot] at hmemP
    have hc : (MvPolynomial.monomial (MvPolynomial.polarizeExponent b α) (1 : K)).coeff
        (MvPolynomial.polarizeExponent b α) = 1 := by
      classical rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    rw [hmemP, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    exact zero_ne_one hc
  have hPtop : P ≠ ⊤ := fun hPt ↦ by
    have h1P : (1 : MvPolynomial (MvPolynomial.PolarVar b) K) ∈ P := hPt.symm ▸ Submodule.mem_top
    dsimp [P] at h1P
    rw [MvPolynomial.polarizeIdeal_def] at h1P
    classical
    have h0supp : (0 : MvPolynomial.PolarVar b →₀ ℕ) ∈
        (1 : MvPolynomial (MvPolynomial.PolarVar b) K).support := by
      rw [MvPolynomial.one_def, MvPolynomial.support_monomial, ite_eq_right one_ne_zero]
      exact Finset.mem_singleton_self 0
    rw [← Set.image_image (g := fun γ : MvPolynomial.PolarVar b →₀ ℕ ↦
        MvPolynomial.monomial γ (1 : K)) (f := MvPolynomial.polarizeExponent b),
      MvPolynomial.mem_ideal_span_monomial_image] at h1P
    obtain ⟨_, ⟨α, hαI, rfl⟩, hle0⟩ := h1P 0 h0supp
    have hα0 : α = 0 := by
      ext v
      by_contra hv0
      have hpos : (0 : ℕ) < α v := Nat.pos_of_ne_zero hv0
      have h1_le : 1 ≤ MvPolynomial.polarizeExponent b α ⟨v, ⟨0, by omega⟩⟩ := by
        rw [MvPolynomial.polarizeExponent_apply]; simp [hpos]
      have h_zero := hle0 ⟨v, ⟨0, by omega⟩⟩
      simp at h_zero; omega
    subst hα0
    have h1I : (1 : MvPolynomial V K) ∈ I := MvPolynomial.mem_monomialUpperSet_iff.mp hαI
    exact htop (Ideal.eq_top_of_isUnit_mem I h1I isUnit_one)
  rw [MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one
      (MvPolynomial.isMonomialIdeal_polarizeIdeal K b I).isHomogeneous hPbot hPtop,
    MvPolynomial.depth_idealOfVars_ideal_eq_depth_quotient_add_one hI.isHomogeneous hbot htop,
    depth_quotient_polarizeIdeal b hI hb]
  ac_rfl

end PolarizationDepthShift

/-! ### 2. Polarized Quadratic Colon Graph and Exact Depth Identity -/

section PolarizedColonGraph

/-- Polarization coordinate bound `colonPolarBound G₀ u v` for Banerjee's quadratic colon ideal
`(G₀.edgeIdeal K ^ 2).colon {X u * X v}`: assigns `2` to each common neighbor
`w ∈ G₀.neighborSet u ∩ G₀.neighborSet v` and `1` to every other vertex. -/
noncomputable def colonPolarBound {W : Type*} (G₀ : SimpleGraph W) (u v : W) (w : W) : ℕ :=
  let _ := Classical.decPred fun z : W ↦ z ∈ G₀.neighborSet u ∩ G₀.neighborSet v
  if w ∈ G₀.neighborSet u ∩ G₀.neighborSet v then 2 else 1

/-- Definitional unfolding of `colonPolarBound`. -/
lemma colonPolarBound_def {W : Type*} (G₀ : SimpleGraph W) (u v : W) (w : W) :
    colonPolarBound G₀ u v w =
      let _ := Classical.decPred fun z : W ↦ z ∈ G₀.neighborSet u ∩ G₀.neighborSet v
      if w ∈ G₀.neighborSet u ∩ G₀.neighborSet v then 2 else 1 := rfl

/-- On `w ∈ G₀.neighborSet u ∩ G₀.neighborSet v`, `colonPolarBound G₀ u v w = 2`. -/
@[simp, grind =]
lemma colonPolarBound_of_mem {W : Type*} {G₀ : SimpleGraph W} {u v w : W}
    (hw : w ∈ G₀.neighborSet u ∩ G₀.neighborSet v) :
    colonPolarBound G₀ u v w = 2 := by
  classical simp [colonPolarBound, hw]

/-- Outside `G₀.neighborSet u ∩ G₀.neighborSet v`, `colonPolarBound G₀ u v w = 1`. -/
@[simp, grind =]
lemma colonPolarBound_of_notMem {W : Type*} {G₀ : SimpleGraph W} {u v w : W}
    (hw : w ∉ G₀.neighborSet u ∩ G₀.neighborSet v) :
    colonPolarBound G₀ u v w = 1 := by
  classical simp [colonPolarBound, hw]

/-- `max 1 (colonPolarBound G₀ u v w)` equals `colonPolarBound G₀ u v w`. -/
@[simp]
lemma max_one_colonPolarBound {W : Type*} (G₀ : SimpleGraph W) (u v w : W) :
    max 1 (colonPolarBound G₀ u v w) = colonPolarBound G₀ u v w := by
  classical
  by_cases hw : w ∈ G₀.neighborSet u ∩ G₀.neighborSet v <;> simp [hw]

private lemma colon_edgeIdeal_sq_mul_X_eq_span_monomial {R W : Type*} [CommSemiring R]
    {G₀ : SimpleGraph W} {u v : W} (hadj : G₀.Adj u v) :
    (G₀.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v} =
      Ideal.span ((fun β : W →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        ({β | ∃ a b₁ : W, G₀.Adj a b₁ ∧ β = Finsupp.single a 1 + Finsupp.single b₁ 1} ∪
          {β | ∃ w₁ ∈ G₀.neighborSet u, ∃ w₂ ∈ G₀.neighborSet v,
            β = Finsupp.single w₁ 1 + Finsupp.single w₂ 1})) := by
  rw [colon_edgeIdeal_sq_mul_X R hadj, SimpleGraph.edgeIdeal_def, ← Ideal.span_union,
    Set.image_union]
  congr 1; congr 1 <;> ext p <;> simp only [Set.mem_ofPred_eq, Set.mem_image]
  · refine ⟨fun ⟨a, b₁, hab, hp⟩ ↦ ⟨_, ⟨a, b₁, hab, rfl⟩, ?_⟩,
      fun ⟨_, ⟨a, b₁, hab, rfl⟩, hp⟩ ↦ ⟨a, b₁, hab, ?_⟩⟩
    · rw [hp, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    · rw [← hp, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
  · refine ⟨fun ⟨w₁, hw₁, w₂, hw₂, hp⟩ ↦ ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, ?_⟩,
      fun ⟨_, ⟨w₁, hw₁, w₂, hw₂, rfl⟩, hp⟩ ↦ ⟨w₁, hw₁, w₂, hw₂, ?_⟩⟩
    · rw [hp, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
    · rw [← hp, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]

/-- Every minimal monomial generator of `(G₀.edgeIdeal R ^ 2).colon {X u * X v}` (for `G₀.Adj u v`)
has coordinatewise degree bounded by `colonPolarBound G₀ u v`. -/
theorem minimalMonomialExponents_colon_le_colonPolarBound (R : Type*) [CommSemiring R]
    [Nontrivial R] {W : Type*} {G₀ : SimpleGraph W} {u v : W} (hadj : G₀.Adj u v)
    {α : W →₀ ℕ}
    (hα : α ∈ MvPolynomial.minimalMonomialExponents
      ((G₀.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v}))
    (w : W) :
    α w ≤ max 1 (colonPolarBound G₀ u v w) := by
  classical
  have hmemM := MvPolynomial.IsMonomialIdeal.minimalMonomialExponents_subset_of_eq_span
    (colon_edgeIdeal_sq_mul_X_eq_span_monomial hadj) hα
  rw [max_one_colonPolarBound]
  rcases hmemM with ⟨a, b, hab, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, rfl⟩
  · rw [Finsupp.add_apply]
    have hle1 : Finsupp.single a 1 w + Finsupp.single b 1 w ≤ 1 := by
      by_cases hwa : w = a
      · subst hwa; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hab.ne, add_zero]
      · rw [Finsupp.single_eq_of_ne hwa, zero_add]
        by_cases hwb : w = b
        · subst hwb; simp
        · simp [hwb]
    by_cases hw : w ∈ G₀.neighborSet u ∩ G₀.neighborSet v <;> simp [hw] <;> omega
  · rw [Finsupp.add_apply]
    by_cases hw : w ∈ G₀.neighborSet u ∩ G₀.neighborSet v
    · rw [colonPolarBound_of_mem hw]
      have h1 : Finsupp.single w₁ 1 w ≤ 1 := by simp [Finsupp.single_apply]; split_ifs <;> omega
      have h2 : Finsupp.single w₂ 1 w ≤ 1 := by simp [Finsupp.single_apply]; split_ifs <;> omega
      omega
    · rw [colonPolarBound_of_notMem hw]
      by_cases hw₁' : w = w₁
      · subst hw₁'
        have hw₂' : w ≠ w₂ := fun heq ↦ hw ⟨hw₁, heq ▸ hw₂⟩
        rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hw₂', add_zero]
      · rw [Finsupp.single_eq_of_ne hw₁', zero_add]
        by_cases hw₂' : w = w₂
        · subst hw₂'; simp
        · simp [hw₂']

/-- **Polarized colon graph `H`** on `PolarVar (colonPolarBound G₀ u v)` corresponding to the
polarization of `(G₀.edgeIdeal K ^ 2).colon {X u * X v}` (Lemma 3.5, display ):
- Base vertices `⟨a, 0⟩` and `⟨b, 0⟩` (`a ≠ b`) are adjacent whenever `G₀.Adj a b`, or
  `a ∈ G₀.neighborSet u ∧ b ∈ G₀.neighborSet v`, or `b ∈ G₀.neighborSet u ∧ a ∈ G₀.neighborSet v`;
- Each common neighbor `k ∈ G₀.neighborSet u ∩ G₀.neighborSet v` has a whisker edge between its
  base copy `⟨k, 0⟩` and its polarized copy `⟨k, 1⟩`, with no other edges incident to `⟨k, 1⟩`. -/
def polarizedColonGraph {W : Type*} (G₀ : SimpleGraph W) (u v : W) :
    SimpleGraph (MvPolynomial.PolarVar (colonPolarBound G₀ u v)) where
  Adj p q :=
    (p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 ≠ q.1 ∧
      (G₀.Adj p.1 q.1 ∨
        (p.1 ∈ G₀.neighborSet u ∧ q.1 ∈ G₀.neighborSet v) ∨
        (q.1 ∈ G₀.neighborSet u ∧ p.1 ∈ G₀.neighborSet v))) ∨
    (p.1 = q.1 ∧ ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨hp0, hq0, hne, hadj | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨heq, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
    · exact Or.inl ⟨hq0, hp0, hne.symm, Or.inl hadj.symm⟩
    · exact Or.inl ⟨hq0, hp0, hne.symm, Or.inr (Or.inr ⟨h1, h2⟩)⟩
    · exact Or.inl ⟨hq0, hp0, hne.symm, Or.inr (Or.inl ⟨h1, h2⟩)⟩
    · exact Or.inr ⟨heq.symm, Or.inr ⟨h1, h0⟩⟩
    · exact Or.inr ⟨heq.symm, Or.inl ⟨h0, h1⟩⟩⟩
  loopless := ⟨fun p h ↦ by
    rcases h with ⟨_, _, hne, _⟩ | ⟨_, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩
    · exact hne rfl
    · omega
    · omega⟩

/-- Definitional unfolding of `polarizedColonGraph`. -/
lemma polarizedColonGraph_def {W : Type*} (G₀ : SimpleGraph W) (u v : W) :
    polarizedColonGraph G₀ u v =
      { Adj := fun p q ↦
          (p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 ≠ q.1 ∧
            (G₀.Adj p.1 q.1 ∨
              (p.1 ∈ G₀.neighborSet u ∧ q.1 ∈ G₀.neighborSet v) ∨
              (q.1 ∈ G₀.neighborSet u ∧ p.1 ∈ G₀.neighborSet v))) ∨
          (p.1 = q.1 ∧ ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0)))
        symm := (polarizedColonGraph G₀ u v).symm
        loopless := (polarizedColonGraph G₀ u v).loopless } := rfl

/-- Adjacency characterization for `polarizedColonGraph G₀ u v`. -/
@[simp, grind =]
lemma polarizedColonGraph_adj {W : Type*} (G₀ : SimpleGraph W) (u v : W)
    (p q : MvPolynomial.PolarVar (colonPolarBound G₀ u v)) :
    (polarizedColonGraph G₀ u v).Adj p q ↔
      (p.2.val = 0 ∧ q.2.val = 0 ∧ p.1 ≠ q.1 ∧
        (G₀.Adj p.1 q.1 ∨
          (p.1 ∈ G₀.neighborSet u ∧ q.1 ∈ G₀.neighborSet v) ∨
          (q.1 ∈ G₀.neighborSet u ∧ p.1 ∈ G₀.neighborSet v))) ∨
      (p.1 = q.1 ∧ ((p.2.val = 0 ∧ q.2.val = 1) ∨ (p.2.val = 1 ∧ q.2.val = 0))) := Iff.rfl

/-- **Polarization of Banerjee's quadratic colon ideal equals the edge ideal of
`polarizedColonGraph G₀ u v`.** -/
theorem polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal (R : Type*) [CommSemiring R]
    {W : Type*} {G₀ : SimpleGraph W} {u v : W} (hadj : G₀.Adj u v) :
    MvPolynomial.polarizeIdeal R (colonPolarBound G₀ u v)
        ((G₀.edgeIdeal R ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v}) =
      (polarizedColonGraph G₀ u v).edgeIdeal R := by
  classical
  let b := colonPolarBound G₀ u v
  rw [colon_edgeIdeal_sq_mul_X_eq_span_monomial hadj, MvPolynomial.polarizeIdeal_span_monomial]
  have hpol_pair {x y : W} (hxy : x ≠ y) :
      MvPolynomial.polarizeExponent b (Finsupp.single x 1 + Finsupp.single y 1) =
        Finsupp.single (⟨x, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1 +
          Finsupp.single ⟨y, ⟨0, by omega⟩⟩ 1 := by
    ext ⟨z, j⟩
    rw [MvPolynomial.polarizeExponent_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hzx : z = x
    · subst hzx
      have hne_p : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨y, ⟨0, by omega⟩⟩ :=
        fun h ↦ hxy (congrArg Sigma.fst h)
      rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hxy, add_zero,
        Finsupp.single_eq_of_ne hne_p, add_zero]
      by_cases hj0 : j.val = 0
      · have hp : (⟨z, j⟩ : MvPolynomial.PolarVar b) = ⟨z, ⟨0, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext hj0))
        have h1 : (Finsupp.single (⟨z, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1) ⟨z, j⟩ = 1 := by
          rw [hp, Finsupp.single_eq_same]
        rw [h1, ite_eq_left (by omega)]
      · have hp : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨z, ⟨0, by omega⟩⟩ :=
          fun h ↦ hj0 (congrArg (fun q : MvPolynomial.PolarVar b ↦ q.2.val) h)
        rw [Finsupp.single_eq_of_ne hp]; split_ifs <;> omega
    · by_cases hzy : z = y
      · subst hzy
        have hne_p : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨x, ⟨0, by omega⟩⟩ :=
          fun h ↦ hxy.symm (congrArg Sigma.fst h)
        rw [Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_same, zero_add,
          Finsupp.single_eq_of_ne hne_p, zero_add]
        by_cases hj0 : j.val = 0
        · have hp : (⟨z, j⟩ : MvPolynomial.PolarVar b) = ⟨z, ⟨0, by omega⟩⟩ :=
            Sigma.ext rfl (heq_of_eq (Fin.ext hj0))
          have h1 : (Finsupp.single (⟨z, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1) ⟨z, j⟩ =
              1 := by rw [hp, Finsupp.single_eq_same]
          rw [h1, ite_eq_left (by omega)]
        · have hp : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨z, ⟨0, by omega⟩⟩ :=
            fun h ↦ hj0 (congrArg (fun q : MvPolynomial.PolarVar b ↦ q.2.val) h)
          rw [Finsupp.single_eq_of_ne hp]; split_ifs <;> omega
      · have hne1 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨x, ⟨0, by omega⟩⟩ :=
          fun h ↦ hzx (congrArg Sigma.fst h)
        have hne2 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨y, ⟨0, by omega⟩⟩ :=
          fun h ↦ hzy (congrArg Sigma.fst h)
        rw [Finsupp.single_eq_of_ne hzx, Finsupp.single_eq_of_ne hzy, add_zero,
          Finsupp.single_eq_of_ne hne1, Finsupp.single_eq_of_ne hne2, add_zero]
        simp
  have hpol_sq {k : W} (hk : k ∈ G₀.neighborSet u ∩ G₀.neighborSet v) :
      MvPolynomial.polarizeExponent b (Finsupp.single k 1 + Finsupp.single k 1) =
        Finsupp.single (⟨k, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1 +
          Finsupp.single ⟨k, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]; omega⟩⟩
            1 := by
    have hbk : max 1 (b k) = 2 := by
      dsimp [b]; rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]
    ext ⟨z, j⟩
    rw [MvPolynomial.polarizeExponent_apply, Finsupp.add_apply, Finsupp.add_apply]
    by_cases hzk : z = k
    · subst hzk
      rw [Finsupp.single_eq_same]
      have hj_lt : j.val < 2 := j.isLt.trans_eq hbk
      by_cases hj0 : j.val = 0
      · have hp0 : (⟨z, j⟩ : MvPolynomial.PolarVar b) = ⟨z, ⟨0, by omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext hj0))
        have hp1 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠
            ⟨z, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]; omega⟩⟩ :=
          fun h ↦ by
            have := congrArg (fun q : MvPolynomial.PolarVar b ↦ q.2.val) h
            dsimp at this; omega
        have h1 : (Finsupp.single (⟨z, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1) ⟨z, j⟩ = 1 := by
          rw [hp0, Finsupp.single_eq_same]
        rw [h1, Finsupp.single_eq_of_ne hp1, add_zero, ite_eq_left (by omega)]
      · have hj1 : j.val = 1 := by omega
        have hp1 : (⟨z, j⟩ : MvPolynomial.PolarVar b) =
            ⟨z, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]; omega⟩⟩ :=
          Sigma.ext rfl (heq_of_eq (Fin.ext hj1))
        have hp0 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨z, ⟨0, by omega⟩⟩ :=
          fun h ↦ hj0 (congrArg (fun q : MvPolynomial.PolarVar b ↦ q.2.val) h)
        have h1 : (Finsupp.single
            (⟨z, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]; omega⟩⟩ :
              MvPolynomial.PolarVar b) 1) ⟨z, j⟩ = 1 := by
          rw [hp1, Finsupp.single_eq_same]
        rw [Finsupp.single_eq_of_ne hp0, zero_add, h1, ite_eq_left (by omega)]
    · have hp0 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠ ⟨k, ⟨0, by omega⟩⟩ :=
        fun h ↦ hzk (congrArg Sigma.fst h)
      have hp1 : (⟨z, j⟩ : MvPolynomial.PolarVar b) ≠
          ⟨k, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hk]; omega⟩⟩ :=
        fun h ↦ hzk (congrArg Sigma.fst h)
      rw [Finsupp.single_eq_of_ne hzk, add_zero, Finsupp.single_eq_of_ne hp0,
        Finsupp.single_eq_of_ne hp1, add_zero]
      simp
  refine le_antisymm (Ideal.span_le.mpr ?_) ?_
  · rintro _ ⟨_, hβ, rfl⟩
    change MvPolynomial.monomial (MvPolynomial.polarizeExponent b _) (1 : R) ∈
      (polarizedColonGraph G₀ u v).edgeIdeal R
    rcases hβ with ⟨a, b₁, hab, rfl⟩ | ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    · rw [hpol_pair hab.ne]
      have hmul : (MvPolynomial.monomial (Finsupp.single
          (⟨a, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1 +
          Finsupp.single ⟨b₁, ⟨0, by omega⟩⟩ 1) (1 : R)) =
          MvPolynomial.X ⟨a, ⟨0, by omega⟩⟩ * MvPolynomial.X ⟨b₁, ⟨0, by omega⟩⟩ := by
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
      rw [hmul]
      exact (polarizedColonGraph G₀ u v).mul_X_mem_edgeIdeal_of_adj R
        (Or.inl ⟨rfl, rfl, hab.ne, Or.inl hab⟩)
    · by_cases hw_eq : w₁ = w₂
      · subst hw_eq
        have hw_inter : w₁ ∈ G₀.neighborSet u ∩ G₀.neighborSet v := ⟨hw₁, hw₂⟩
        rw [hpol_sq hw_inter]
        have hmul : (MvPolynomial.monomial (Finsupp.single
            (⟨w₁, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1 +
            Finsupp.single ⟨w₁, ⟨1, by
              rw [max_one_colonPolarBound, colonPolarBound_of_mem hw_inter]; omega⟩⟩ 1) (1 : R)) =
            MvPolynomial.X ⟨w₁, ⟨0, by omega⟩⟩ *
              MvPolynomial.X ⟨w₁, ⟨1, by
                rw [max_one_colonPolarBound, colonPolarBound_of_mem hw_inter]; omega⟩⟩ := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmul]
        exact (polarizedColonGraph G₀ u v).mul_X_mem_edgeIdeal_of_adj R
          (Or.inr ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩)
      · rw [hpol_pair hw_eq]
        have hmul : (MvPolynomial.monomial (Finsupp.single
            (⟨w₁, ⟨0, by omega⟩⟩ : MvPolynomial.PolarVar b) 1 +
            Finsupp.single ⟨w₂, ⟨0, by omega⟩⟩ 1) (1 : R)) =
            MvPolynomial.X ⟨w₁, ⟨0, by omega⟩⟩ * MvPolynomial.X ⟨w₂, ⟨0, by omega⟩⟩ := by
          rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmul]
        exact (polarizedColonGraph G₀ u v).mul_X_mem_edgeIdeal_of_adj R
          (Or.inl ⟨rfl, rfl, hw_eq, Or.inr (Or.inl ⟨hw₁, hw₂⟩)⟩)
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨⟨x, ix⟩, ⟨y, iy⟩, hadjH, rfl⟩
    rw [polarizedColonGraph_adj] at hadjH
    rcases hadjH with ⟨hix0, hiy0, hxy, hG | ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ |
        ⟨hxy_eq, ⟨hix0, hiy1⟩ | ⟨hix1, hiy0⟩⟩
    · have hp : (⟨x, ix⟩ : MvPolynomial.PolarVar b) = ⟨x, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hix0))
      have hq : (⟨y, iy⟩ : MvPolynomial.PolarVar b) = ⟨y, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hiy0))
      rw [hp, hq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← hpol_pair hxy]
      exact Ideal.subset_span ⟨_, Or.inl ⟨x, y, hG, rfl⟩, rfl⟩
    · have hp : (⟨x, ix⟩ : MvPolynomial.PolarVar b) = ⟨x, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hix0))
      have hq : (⟨y, iy⟩ : MvPolynomial.PolarVar b) = ⟨y, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hiy0))
      rw [hp, hq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← hpol_pair hxy]
      exact Ideal.subset_span ⟨_, Or.inr ⟨x, h1, y, h2, rfl⟩, rfl⟩
    · have hp : (⟨x, ix⟩ : MvPolynomial.PolarVar b) = ⟨x, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hix0))
      have hq : (⟨y, iy⟩ : MvPolynomial.PolarVar b) = ⟨y, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hiy0))
      rw [mul_comm, hp, hq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        mul_one, ← hpol_pair hxy.symm]
      exact Ideal.subset_span ⟨_, Or.inr ⟨y, h1, x, h2, rfl⟩, rfl⟩
    · dsimp at hxy_eq; subst hxy_eq
      have hx_inter : x ∈ G₀.neighborSet u ∩ G₀.neighborSet v := by
        by_contra hnot
        have hb1 : max 1 (b x) = 1 := by
          dsimp [b]; rw [max_one_colonPolarBound, colonPolarBound_of_notMem hnot]
        have hlt : iy.val < 1 := by
          have := iy.isLt; exact lt_of_lt_of_eq this hb1
        have : iy.val = 1 := hiy1
        omega
      have hp : (⟨x, ix⟩ : MvPolynomial.PolarVar b) = ⟨x, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hix0))
      have hq : (⟨x, iy⟩ : MvPolynomial.PolarVar b) =
          ⟨x, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hx_inter]; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hiy1))
      rw [hp, hq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, mul_one,
        ← hpol_sq hx_inter]
      exact Ideal.subset_span ⟨_, Or.inr ⟨x, hx_inter.1, x, hx_inter.2, rfl⟩, rfl⟩
    · dsimp at hxy_eq; subst hxy_eq
      have hx_inter : x ∈ G₀.neighborSet u ∩ G₀.neighborSet v := by
        by_contra hnot
        have hb1 : max 1 (b x) = 1 := by
          dsimp [b]; rw [max_one_colonPolarBound, colonPolarBound_of_notMem hnot]
        have hlt : ix.val < 1 := by
          have := ix.isLt; exact lt_of_lt_of_eq this hb1
        have : ix.val = 1 := hix1
        omega
      have hp : (⟨x, ix⟩ : MvPolynomial.PolarVar b) =
          ⟨x, ⟨1, by rw [max_one_colonPolarBound, colonPolarBound_of_mem hx_inter]; omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hix1))
      have hq : (⟨x, iy⟩ : MvPolynomial.PolarVar b) = ⟨x, ⟨0, by omega⟩⟩ :=
        Sigma.ext rfl (heq_of_eq (Fin.ext hiy0))
      rw [mul_comm, hp, hq, MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial,
        mul_one, ← hpol_sq hx_inter]
      exact Ideal.subset_span ⟨_, Or.inr ⟨x, hx_inter.1, x, hx_inter.2, rfl⟩, rfl⟩

/-- **Depth shift of `polarizedColonGraph`.** Over `[Field K] [Finite W]`, for any
edge `G₀.Adj u v`, the `idealOfVars`-depth of `(polarizedColonGraph G₀ u v).edgeIdeal K` equals
that of `(G₀.edgeIdeal K ^ 2).colon {X u * X v}` plus
`((G₀.neighborSet u ∩ G₀.neighborSet v).ncard : ℕ∞)`. -/
theorem depth_polarizedColonGraph_edgeIdeal {K : Type u} {W : Type v} [Field K] [Finite W]
    {G₀ : SimpleGraph W} {u v : W} (hadj : G₀.Adj u v) :
    (MvPolynomial.idealOfVars (MvPolynomial.PolarVar (colonPolarBound G₀ u v)) K).depth
        (ModuleCat.of (MvPolynomial (MvPolynomial.PolarVar (colonPolarBound G₀ u v)) K)
          ↥((polarizedColonGraph G₀ u v).edgeIdeal K)) =
      (MvPolynomial.idealOfVars W K).depth
        (ModuleCat.of (MvPolynomial W K)
          ↥((G₀.edgeIdeal K ^ 2).colon {MvPolynomial.X u * MvPolynomial.X v})) +
        ((G₀.neighborSet u ∩ G₀.neighborSet v).ncard : ℕ∞) := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  obtain ⟨hbot, htop⟩ := colon_edgeIdeal_sq_mul_X_ne_bot_and_ne_top K hadj
  rw [← polarizeIdeal_colon_edgeIdeal_sq_eq_edgeIdeal K hadj,
    depth_ideal_polarizeIdeal (colonPolarBound G₀ u v)
      (isMonomialIdeal_colon_edgeIdeal_sq_mul_X K G₀ u v) hbot htop
      (fun _ hα ↦ minimalMonomialExponents_colon_le_colonPolarBound K hadj hα)]
  congr 2
  have hsum : (∑ w : W, (max 1 (colonPolarBound G₀ u v w) - 1)) =
      (Finset.univ.filter fun w : W ↦ w ∈ G₀.neighborSet u ∩ G₀.neighborSet v).card := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [max_one_colonPolarBound]
    by_cases hw : w ∈ G₀.neighborSet u ∩ G₀.neighborSet v <;> simp [hw]
  rw [hsum, ← Set.ncard_coe_finset]
  congr 1
  ext w; simp

end PolarizedColonGraph

end Papers.arxiv_2202_12661

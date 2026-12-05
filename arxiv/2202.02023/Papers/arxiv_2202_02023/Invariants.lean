module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tarun Kumar Chauhan, Varun Jindal,
   "Cardinal Functions, Bornologies and Strong Whitney convergence", arXiv:2202.02023 (v1),
   https://arxiv.org/abs/2202.02023. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.Algebra.Group.Narrowness
public import PaperLib.Topology.Bornology.Compact
public import PaperLib.Topology.Bornology.Shield
public import Papers.arxiv_2202_02023.Topologies

import Mathlib.Basic.Real.Basic

/-!
# Topological and Bornological Cardinal Invariants for Strong Whitney Convergence

This module develops the $\aleph_0$-floored topological cardinal invariants, bornology base
predicates, and bornological cardinal invariants for `arXiv:2202.02023v1` under standard Lean
axioms:

- Equivalence between `PosContinuousMap X` and `C(X, Set.Ioi (0 : ℝ))` together with positive
  continuous extension from $C$-embedded subsets.
- $\aleph_0$-floored topological cardinal invariants `cardPointChar`, `cardChar`,
  `cardPointTightness`, `cardTightness`, `cardDensity`, `cardWeight`, `cardLindelof`,
  `cardCellularity`, `cardNetworkWeight`, and `cardIndexNarrowness`, with homogeneity reductions,
  attainment characterizations, topology-refinement monotonicity, and additive topological group
  inequalities and weight identities.
- Bornology base predicates `HasCompactBase`, `HasCountableCompactBase`, and closed-base
  equivalence with `Bornology.IsClosedBornology`.
- Bornology cardinal invariants: weight `bornologyWeight` ($w_X(\mathcal{B})$), family and
  bornology domination numbers `familyDominationNumber`, `familyStrongDominationNumber`,
  `dominationNumber` ($dn_{\mathcal{B}}(X)$), `strongDominationNumber` ($dn_{\mathcal{B}}^s(X)$),
  and `globalDominationNumber` ($dn(X)$), $\mathcal{B}$-Lindelöf degrees `bornologyLindelof`
  ($L(X, \mathcal{B})$) and `strongBornologyLindelof` ($L^s(X, \mathcal{B})$) including
  $L^s(X, \mathcal{B}) \le L(X, \mathcal{B}) \le w_X(\mathcal{B})$, and $\mathcal{B}$-network
  weight `bornologyNetworkWeight` ($nw(X, \mathcal{B})$).

## Main declarations

- `Papers.arxiv_2202_02023.PosContinuousMap.equivContinuousMapIoi`,
  `Papers.arxiv_2202_02023.exists_continuousMap_Ioi_restrict_eq_of_isCEmbedded`
- `Papers.arxiv_2202_02023.cardPointChar`, `Papers.arxiv_2202_02023.cardChar`,
  `Papers.arxiv_2202_02023.cardPointTightness`, `Papers.arxiv_2202_02023.cardTightness`,
  `Papers.arxiv_2202_02023.cardDensity`, `Papers.arxiv_2202_02023.cardWeight`,
  `Papers.arxiv_2202_02023.cardLindelof`, `Papers.arxiv_2202_02023.cardCellularity`,
  `Papers.arxiv_2202_02023.cardNetworkWeight`, `Papers.arxiv_2202_02023.cardIndexNarrowness`
- `Papers.arxiv_2202_02023.HasCompactBase`, `Papers.arxiv_2202_02023.HasCountableCompactBase`,
  `Papers.arxiv_2202_02023.hasClosedBase_iff_isClosedBornology`,
  `Papers.arxiv_2202_02023.bornologyWeight`
- `Papers.arxiv_2202_02023.IsFamilyDominating`,
  `Papers.arxiv_2202_02023.familyDominationNumber`,
  `Papers.arxiv_2202_02023.IsFamilyStronglyDominating`,
  `Papers.arxiv_2202_02023.familyStrongDominationNumber`,
  `Papers.arxiv_2202_02023.IsDominating`, `Papers.arxiv_2202_02023.dominationNumber`,
  `Papers.arxiv_2202_02023.globalDominationNumber`,
  `Papers.arxiv_2202_02023.IsStronglyDominating`,
  `Papers.arxiv_2202_02023.strongDominationNumber`
- `Papers.arxiv_2202_02023.IsOpenBCover`, `Papers.arxiv_2202_02023.bornologyLindelof`,
  `Papers.arxiv_2202_02023.IsStrongOpenBCover`,
  `Papers.arxiv_2202_02023.strongBornologyLindelof`,
  `Papers.arxiv_2202_02023.strongBornologyLindelof_le_bornologyLindelof`,
  `Papers.arxiv_2202_02023.bornologyLindelof_le_bornologyWeight`
- `Papers.arxiv_2202_02023.IsBornologyNetwork`,
  `Papers.arxiv_2202_02023.bornologyNetworkWeight`

## Source correspondence

- Source paper: `arXiv:2202.02023v1` (`Cardinal_Functions_bornologies_SWC.tex`).
- Preliminaries L200–230: `cardPointChar`, `cardChar`, `cardPointTightness`, `cardTightness`,
  `cardDensity`, `cardWeight`, `cardLindelof`, `cardCellularity`, `cardNetworkWeight`,
  `cardIndexNarrowness`.
- Definitions L244–251 and  (L254):
  `IsFamilyDominating`, `familyDominationNumber`, `IsFamilyStronglyDominating`,
  `familyStrongDominationNumber`, `IsDominating`, `dominationNumber`, `globalDominationNumber`,
  `IsStronglyDominating`, `strongDominationNumber`,
  `familyDominationNumber_le_familyStrongDominationNumber`,
  `familyStrongDominationNumber_le_globalDominationNumber`,
  `dominationNumber_le_strongDominationNumber`,
  `strongDominationNumber_le_globalDominationNumber`.
-  (L296): `dominationNumber_of_boundedSpace`,
  `strongDominationNumber_of_boundedSpace`.
- Definition L311–316: `bornologyWeight`, `bornologyWeight_top`, `bornologyWeight_eq_aleph0_iff`.
-  (L339): `PosContinuousMap.equivContinuousMapIoi`,
  `exists_continuousMap_Ioi_restrict_eq_of_isCEmbedded`.
- Definitions L405–411: `IsOpenBCover`, `bornologyLindelof`, `IsStrongOpenBCover`,
  `strongBornologyLindelof`, `strongBornologyLindelof_le_bornologyLindelof`,
  `bornologyLindelof_le_bornologyWeight`,
  `strongBornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0`,
  `bornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0`.
- Definition L482–484: `IsBornologyNetwork`, `bornologyNetworkWeight`.
-  (L552–558): `cardIndexNarrowness_le_cardCellularity`,
  `cardCellularity_le_cardDensity`, `cardDensity_le_cardNetworkWeight`,
  `cardNetworkWeight_le_cardWeight`, `cardIndexNarrowness_le_cardLindelof`,
  `cardLindelof_le_cardNetworkWeight`, `cardWeight_eq_cardChar_mul_cardIndexNarrowness`,
  `cardWeight_eq_cardChar_mul_cardDensity`, `cardWeight_eq_cardChar_mul_cardLindelof`,
  `cardWeight_eq_cardChar_mul_cardCellularity`, `cardWeight_eq_cardChar_mul_cardNetworkWeight`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology
open scoped Cardinal Pointwise

universe u

namespace Papers.arxiv_2202_02023

section PrivateHelpers

private lemma max_aleph0_eq_aleph0_add (κ : Cardinal.{u}) :
    max Cardinal.aleph0 κ = Cardinal.aleph0 + κ :=
  (Cardinal.add_eq_max le_rfl).symm

private lemma max_aleph0_sInf_card_le {α : Type u} {P : Set α → Prop} {S : Set α} (hS : P S) :
    max Cardinal.aleph0 (sInf {#T | (T : Set α) (_ : P T)}) ≤ max Cardinal.aleph0 #S := by
  have hmem : #S ∈ {#T | (T : Set α) (_ : P T)} := ⟨S, hS, rfl⟩
  exact max_le (le_max_left _ _) ((csInf_le (OrderBot.bddBelow _) hmem).trans (le_max_right _ _))

private lemma exists_card_le_max_aleph0_sInf {α : Type u} {P : Set α → Prop}
    (hne : ∃ S : Set α, P S) :
    ∃ S : Set α, P S ∧ #S ≤ max Cardinal.aleph0 (sInf {#T | (T : Set α) (_ : P T)}) := by
  obtain ⟨S₀, hS₀⟩ := hne
  obtain ⟨S, hS, hcard⟩ := csInf_mem (s := {#T | (T : Set α) (_ : P T)}) ⟨#S₀, S₀, hS₀, rfl⟩
  exact ⟨S, hS, hcard.le.trans (le_max_right _ _)⟩

private lemma max_aleph0_sInf_card_le_iff {α : Type u} {P : Set α → Prop}
    (hne : ∃ S : Set α, P S) {κ : Cardinal.{u}} :
    max Cardinal.aleph0 (sInf {#T | (T : Set α) (_ : P T)}) ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ S : Set α, P S ∧ #S ≤ κ := by
  refine ⟨fun h ↦ ?_, fun ⟨hℵ₀, S, hS, hcard⟩ ↦
    (max_aleph0_sInf_card_le hS).trans (max_le hℵ₀ hcard)⟩
  obtain ⟨S, hS, hcard⟩ := exists_card_le_max_aleph0_sInf hne
  exact ⟨(le_max_left _ _).trans h, S, hS, hcard.trans h⟩

private lemma exists_of_max_aleph0_sInf {Q : Cardinal.{u} → Prop} (hne : ∃ κ, Q κ)
    (hmono : ∀ ⦃κ₁ κ₂ : Cardinal.{u}⦄, Q κ₁ → κ₁ ≤ κ₂ → Q κ₂) :
    Q (max Cardinal.aleph0 (sInf {κ : Cardinal.{u} | Q κ})) :=
  hmono (csInf_mem hne) (le_max_right _ _)

private lemma max_aleph0_sInf_le_iff {Q : Cardinal.{u} → Prop} (hne : ∃ κ, Q κ)
    (hmono : ∀ ⦃κ₁ κ₂ : Cardinal.{u}⦄, Q κ₁ → κ₁ ≤ κ₂ → Q κ₂) {κ : Cardinal.{u}} :
    max Cardinal.aleph0 (sInf {κ' : Cardinal.{u} | Q κ'}) ≤ κ ↔ Cardinal.aleph0 ≤ κ ∧ Q κ :=
  ⟨fun h ↦ ⟨(le_max_left _ _).trans h, hmono (exists_of_max_aleph0_sInf hne hmono) h⟩,
    fun ⟨hℵ₀, hQ⟩ ↦ max_le hℵ₀ (csInf_le (OrderBot.bddBelow _) hQ)⟩

end PrivateHelpers

/-! ### Equivalence with `C(X, Set.Ioi (0 : ℝ))` and Extension from `$C$-Embedded` Subsets -/

section PosContinuousMapBridge

/-- Equivalence between `PosContinuousMap X` and continuous maps `C(X, Set.Ioi (0 : ℝ))`. -/
def PosContinuousMap.equivContinuousMapIoi (X : Type*) [TopologicalSpace X] :
    PosContinuousMap X ≃ C(X, Set.Ioi (0 : ℝ)) where
  toFun f := ⟨fun x ↦ ⟨f x, f.pos x⟩, (map_continuous f).subtype_mk f.pos⟩
  invFun g := ⟨⟨fun x ↦ (g x).1, continuous_subtype_val.comp g.continuous⟩, fun x ↦ (g x).2⟩
  left_inv f := by ext x; rfl
  right_inv g := by ext x; rfl

theorem PosContinuousMap.equivContinuousMapIoi_def (X : Type*) [TopologicalSpace X] :
    PosContinuousMap.equivContinuousMapIoi X =
      ⟨fun f ↦ ⟨fun x ↦ ⟨f x, f.pos x⟩, (map_continuous f).subtype_mk f.pos⟩,
        fun g ↦ ⟨⟨fun x ↦ (g x).1, continuous_subtype_val.comp g.continuous⟩, fun x ↦ (g x).2⟩,
        fun f ↦ by ext x; rfl, fun g ↦ by ext x; rfl⟩ := by rfl
@[simp] theorem PosContinuousMap.equivContinuousMapIoi_apply {X : Type*} [TopologicalSpace X]
    (f : PosContinuousMap X) (x : X) :
    PosContinuousMap.equivContinuousMapIoi X f x = ⟨f x, f.pos x⟩ := by rfl
@[simp] theorem PosContinuousMap.equivContinuousMapIoi_symm_apply {X : Type*} [TopologicalSpace X]
    (g : C(X, Set.Ioi (0 : ℝ))) (x : X) :
    (PosContinuousMap.equivContinuousMapIoi X).symm g x = (g x : ℝ) := by rfl

/-- Every continuous map from a `$C$-embedded` subset `A ⊆ X` into `(0, ∞)` extends to a
continuous map from `X` into `(0, ∞)`. -/
theorem exists_continuousMap_Ioi_restrict_eq_of_isCEmbedded {X : Type*} [TopologicalSpace X]
    {A : Set X} (hA : IsCEmbedded A) (f : C(A, Set.Ioi (0 : ℝ))) :
    ∃ F : C(X, Set.Ioi (0 : ℝ)), F.restrict A = f := by
  obtain ⟨F₀, hF₀⟩ := exists_posContinuousMap_eq_on_isCEmbedded hA
    ((PosContinuousMap.equivContinuousMapIoi A).symm f)
  refine ⟨PosContinuousMap.equivContinuousMapIoi X F₀, ?_⟩
  ext x; have hx := DFunLike.congr_fun hF₀ x; simpa using hx

end PosContinuousMapBridge

/-! ### `ℵ₀`-Floored Topological Cardinal Invariants -/

section TopologicalCardinals
open TopologicalSpace TopologicalAddGroup

/-- `ℵ₀`-floored point character `\chi(Y, y) = \max(\aleph_0, \chi_0(Y, y))`. -/
def cardPointChar {Y : Type u} (τ : TopologicalSpace Y) (y : Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@pointCharacter Y τ y)
/-- `ℵ₀`-floored character `\chi(Y) = \max(\aleph_0, \chi_0(Y))`. -/
def cardChar {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@spaceCharacter Y τ)
/-- `ℵ₀`-floored point tightness `t(y, Y) = \max(\aleph_0, t_0(y, Y))`. -/
def cardPointTightness {Y : Type u} (τ : TopologicalSpace Y) (y : Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@pointTightness Y τ y)
/-- `ℵ₀`-floored tightness `t(Y) = \max(\aleph_0, t_0(Y))`. -/
def cardTightness {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@topologicalTightness Y τ)
/-- `ℵ₀`-floored topological density `d(Y) = \max(\aleph_0, d_0(Y))`. -/
def cardDensity {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@topologicalDensity Y τ)
/-- `ℵ₀`-floored topological weight `w(Y) = \max(\aleph_0, w_0(Y))`. -/
def cardWeight {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@topologicalWeight Y τ)
/-- `ℵ₀`-floored Lindelöf degree `L(Y) = \max(\aleph_0, l_0(Y))`. -/
def cardLindelof {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@lindelofDegree Y τ)
/-- `ℵ₀`-floored cellularity `c(Y) = \max(\aleph_0, c_0(Y))`. -/
def cardCellularity {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@cellularity Y τ)
/-- `ℵ₀`-floored network weight `nw(Y) = \max(\aleph_0, nw_0(Y))`. -/
def cardNetworkWeight {Y : Type u} (τ : TopologicalSpace Y) : Cardinal.{u} :=
  max Cardinal.aleph0 (@networkWeight Y τ)
/-- Index of narrowness `ib(Y)` of an additive group endowed with topology `τ`. -/
def cardIndexNarrowness {Y : Type u} [AddGroup Y] (τ : TopologicalSpace Y) : Cardinal.{u} :=
  @indexOfNarrowness Y _ τ

theorem cardPointChar_def {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointChar τ y = max Cardinal.aleph0 (@pointCharacter Y τ y) := by rfl
theorem cardPointChar_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointChar τ y = Cardinal.aleph0 + @pointCharacter Y τ y := by
  exact max_aleph0_eq_aleph0_add _
theorem cardChar_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardChar τ = max Cardinal.aleph0 (@spaceCharacter Y τ) := by rfl
theorem cardChar_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardChar τ = Cardinal.aleph0 + @spaceCharacter Y τ := by exact max_aleph0_eq_aleph0_add _
theorem cardPointTightness_def {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointTightness τ y = max Cardinal.aleph0 (@pointTightness Y τ y) := by rfl
theorem cardPointTightness_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointTightness τ y = Cardinal.aleph0 + @pointTightness Y τ y := by
  exact max_aleph0_eq_aleph0_add _
theorem cardTightness_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardTightness τ = max Cardinal.aleph0 (@topologicalTightness Y τ) := by rfl
theorem cardTightness_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardTightness τ = Cardinal.aleph0 + @topologicalTightness Y τ := by
  exact max_aleph0_eq_aleph0_add _
theorem cardDensity_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardDensity τ = max Cardinal.aleph0 (@topologicalDensity Y τ) := by rfl
theorem cardDensity_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardDensity τ = Cardinal.aleph0 + @topologicalDensity Y τ := by
  exact max_aleph0_eq_aleph0_add _
theorem cardWeight_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardWeight τ = max Cardinal.aleph0 (@topologicalWeight Y τ) := by rfl
theorem cardWeight_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardWeight τ = Cardinal.aleph0 + @topologicalWeight Y τ := by
  exact max_aleph0_eq_aleph0_add _
theorem cardLindelof_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardLindelof τ = max Cardinal.aleph0 (@lindelofDegree Y τ) := by rfl
theorem cardLindelof_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardLindelof τ = Cardinal.aleph0 + @lindelofDegree Y τ := by
  exact max_aleph0_eq_aleph0_add _
theorem cardCellularity_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardCellularity τ = max Cardinal.aleph0 (@cellularity Y τ) := by rfl
theorem cardCellularity_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardCellularity τ = Cardinal.aleph0 + @cellularity Y τ := by exact max_aleph0_eq_aleph0_add _
theorem cardNetworkWeight_def {Y : Type u} (τ : TopologicalSpace Y) :
    cardNetworkWeight τ = max Cardinal.aleph0 (@networkWeight Y τ) := by rfl
theorem cardNetworkWeight_eq_aleph0_add {Y : Type u} (τ : TopologicalSpace Y) :
    cardNetworkWeight τ = Cardinal.aleph0 + @networkWeight Y τ := by
  exact max_aleph0_eq_aleph0_add _
theorem cardIndexNarrowness_def {Y : Type u} [AddGroup Y] (τ : TopologicalSpace Y) :
    cardIndexNarrowness τ = @indexOfNarrowness Y _ τ := by rfl
theorem cardIndexNarrowness_eq_aleph0_add {Y : Type u} [AddGroup Y] (τ : TopologicalSpace Y) :
    cardIndexNarrowness τ =
      Cardinal.aleph0 + sInf {κ : Cardinal.{u} | Cardinal.aleph0 ≤ κ ∧ @IsNarrow κ Y _ τ} := by
  rw [← max_aleph0_eq_aleph0_add, ← @indexOfNarrowness_def Y _ τ, cardIndexNarrowness_def,
    max_eq_right (@aleph0_le_indexOfNarrowness Y _ τ)]

@[simp] theorem aleph0_le_cardPointChar {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    Cardinal.aleph0 ≤ cardPointChar τ y := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardChar {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardChar τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardPointTightness {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    Cardinal.aleph0 ≤ cardPointTightness τ y := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardTightness {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardTightness τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardDensity {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardDensity τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardWeight {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardWeight τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardLindelof {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardLindelof τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardCellularity {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardCellularity τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardNetworkWeight {Y : Type u} (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardNetworkWeight τ := by exact le_max_left _ _
@[simp] theorem aleph0_le_cardIndexNarrowness {Y : Type u} [AddGroup Y] (τ : TopologicalSpace Y) :
    Cardinal.aleph0 ≤ cardIndexNarrowness τ := by exact @aleph0_le_indexOfNarrowness Y _ τ

/-- Point character is bounded above by space character. -/
theorem cardPointChar_le_cardChar {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointChar τ y ≤ cardChar τ := by
  exact max_le (le_max_left _ _)
    ((@pointCharacter_le_spaceCharacter Y τ y).trans (le_max_right _ _))

/-- Point tightness is bounded above by space tightness. -/
theorem cardPointTightness_le_cardTightness {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    cardPointTightness τ y ≤ cardTightness τ := by
  exact max_le (le_max_left _ _)
    ((@pointTightness_le_topologicalTightness Y τ y).trans (le_max_right _ _))

private lemma homeomorph_pointCharacter_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    pointCharacter (e x) ≤ pointCharacter x := by
  obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := exists_eq_pointCharacter x
  refine (@pointCharacter_le_of_isBase Y _ (e x) ((fun U ↦ e.symm ⁻¹' U) '' ℬ) ?_ ?_).trans
    (Cardinal.mk_image_le.trans hcard.le)
  · rintro _ ⟨U, hU, rfl⟩
    obtain ⟨hUo, hxU⟩ := mem_openNhds_iff.mp (hsub hU)
    exact mem_openNhds_iff.mpr ⟨hUo.preimage e.symm.continuous, by simpa using hxU⟩
  · intro W hW
    obtain ⟨hWo, hexW⟩ := mem_openNhds_iff.mp hW
    obtain ⟨U, hUℬ, hUW⟩ :=
      hbase (e ⁻¹' W) (mem_openNhds_iff.mpr ⟨hWo.preimage e.continuous, hexW⟩)
    refine ⟨e.symm ⁻¹' U, ⟨U, hUℬ, rfl⟩, fun z hz ↦ ?_⟩
    simpa using hUW hz

private lemma pointCharacter_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    pointCharacter (e x) = pointCharacter x :=
  le_antisymm (homeomorph_pointCharacter_le e x)
    (by simpa using homeomorph_pointCharacter_le e.symm (e x))

/-- In a topologically homogeneous space, `cardPointChar` is independent of the basepoint. -/
theorem cardPointChar_eq_of_isTopologicallyHomogeneous {Y : Type u} {τ : TopologicalSpace Y}
    (h : @IsTopologicallyHomogeneous Y τ) (x y : Y) :
    cardPointChar τ x = cardPointChar τ y := by
  let _ : TopologicalSpace Y := τ
  obtain ⟨e, rfl⟩ := (@isTopologicallyHomogeneous_iff Y τ).mp h x y
  rw [cardPointChar_def, cardPointChar_def, pointCharacter_eq_of_homeomorph e x]

/-- In a topologically homogeneous space, `cardChar` equals `cardPointChar` at any point. -/
theorem cardChar_eq_cardPointChar {Y : Type u} {τ : TopologicalSpace Y}
    (h : @IsTopologicallyHomogeneous Y τ) (y : Y) :
    cardChar τ = cardPointChar τ y := by
  let _ : TopologicalSpace Y := τ; have _ : Nonempty Y := ⟨y⟩
  have hpt : ∀ x : Y, pointCharacter x = pointCharacter y := by
    intro x; obtain ⟨e, rfl⟩ := (@isTopologicallyHomogeneous_iff Y τ).mp h y x
    exact pointCharacter_eq_of_homeomorph e y
  rw [cardChar_def, cardPointChar_def, @spaceCharacter_def Y τ]
  simp_rw [hpt, ciSup_const]

private lemma homeomorph_pointTightness_le {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    pointTightness (e x) ≤ pointTightness x := by
  rw [pointTightness_le_iff]; intro A hxA
  have hx_pre : x ∈ closure (e ⁻¹' A) := by rw [← e.preimage_closure]; exact hxA
  obtain ⟨B, hBA, hBcard, hxB⟩ := pointTightness_spec hx_pre
  refine ⟨e '' B, Set.image_subset_iff.mpr hBA, Cardinal.mk_image_le.trans hBcard, ?_⟩
  rw [← e.image_closure]; exact Set.mem_image_of_mem e hxB

private lemma pointTightness_eq_of_homeomorph {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (x : X) :
    pointTightness (e x) = pointTightness x :=
  le_antisymm (homeomorph_pointTightness_le e x)
    (by simpa using homeomorph_pointTightness_le e.symm (e x))

/-- In a topologically homogeneous space, `cardPointTightness` is independent of the basepoint. -/
theorem cardPointTightness_eq_of_isTopologicallyHomogeneous {Y : Type u} {τ : TopologicalSpace Y}
    (h : @IsTopologicallyHomogeneous Y τ) (x y : Y) :
    cardPointTightness τ x = cardPointTightness τ y := by
  let _ : TopologicalSpace Y := τ
  obtain ⟨e, rfl⟩ := (@isTopologicallyHomogeneous_iff Y τ).mp h x y
  rw [cardPointTightness_def, cardPointTightness_def, pointTightness_eq_of_homeomorph e x]

/-- In a topologically homogeneous space, `cardTightness` equals `cardPointTightness` at any
point. -/
theorem cardTightness_eq_cardPointTightness {Y : Type u} {τ : TopologicalSpace Y}
    (h : @IsTopologicallyHomogeneous Y τ) (y : Y) :
    cardTightness τ = cardPointTightness τ y := by
  let _ : TopologicalSpace Y := τ; have _ : Nonempty Y := ⟨y⟩
  have hpt : ∀ x : Y, pointTightness x = pointTightness y := by
    intro x; obtain ⟨e, rfl⟩ := (@isTopologicallyHomogeneous_iff Y τ).mp h y x
    exact pointTightness_eq_of_homeomorph e y
  rw [cardTightness_def, cardPointTightness_def, @topologicalTightness_eq_iSup_pointTightness Y τ]
  simp_rw [hpt, ciSup_const]

/-- Attainment of an open neighborhood base at `y` of cardinality at most `cardPointChar τ y`. -/
theorem exists_openNhds_base_card_le_cardPointChar {Y : Type u} (τ : TopologicalSpace Y) (y : Y) :
    ∃ ℬ : Set (Set Y), (∀ U ∈ ℬ, @IsOpen Y τ U ∧ y ∈ U) ∧ #ℬ ≤ cardPointChar τ y ∧
      ∀ U, @IsOpen Y τ U → y ∈ U → ∃ V ∈ ℬ, V ⊆ U := by
  obtain ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩ := @exists_eq_pointCharacter Y τ y
  exact ⟨ℬ, fun U hU ↦ (@mem_openNhds_iff Y τ y U).mp (hsub hU),
    hcard.le.trans (le_max_right _ _),
    fun U hUo hyU ↦ hbase U ((@mem_openNhds_iff Y τ y U).mpr ⟨hUo, hyU⟩)⟩

/-- Any open neighborhood base at `y` bounds `cardPointChar τ y` up to `ℵ₀`. -/
theorem cardPointChar_le_of_openNhds_base {Y : Type u} {τ : TopologicalSpace Y} {y : Y}
    {ℬ : Set (Set Y)} (hsub : ∀ U ∈ ℬ, @IsOpen Y τ U ∧ y ∈ U)
    (hbase : ∀ U, @IsOpen Y τ U → y ∈ U → ∃ V ∈ ℬ, V ⊆ U) :
    cardPointChar τ y ≤ max Cardinal.aleph0 #ℬ := by
  exact max_le (le_max_left _ _) ((@pointCharacter_le_of_isBase Y τ y ℬ
    (fun U hU ↦ (@mem_openNhds_iff Y τ y U).mpr (hsub U hU)) fun U hU ↦
      let ⟨hUo, hyU⟩ := (@mem_openNhds_iff Y τ y U).mp hU
      hbase U hUo hyU).trans (le_max_right _ _))

/-- Any neighborhood filter base at `y` bounds `cardPointChar τ y` up to `ℵ₀`. -/
theorem cardPointChar_le_of_nhds_base {Y : Type u} {τ : TopologicalSpace Y} {y : Y}
    {ℬ : Set (Set Y)} (hsub : ∀ V ∈ ℬ, V ∈ @nhds Y τ y)
    (hbase : ∀ U ∈ @nhds Y τ y, ∃ V ∈ ℬ, V ⊆ U) :
    cardPointChar τ y ≤ max Cardinal.aleph0 #ℬ := by
  let _ : TopologicalSpace Y := τ
  refine (cardPointChar_le_of_openNhds_base (ℬ := (fun V ↦ interior V) '' ℬ) ?_ ?_).trans
    (max_le (le_max_left _ _) (Cardinal.mk_image_le.trans (le_max_right _ _)))
  · rintro _ ⟨V, hV, rfl⟩; exact ⟨isOpen_interior, mem_interior_iff_mem_nhds.mpr (hsub V hV)⟩
  · intro U hUo hyU; obtain ⟨V, hV, hVU⟩ := hbase U (hUo.mem_nhds hyU)
    exact ⟨interior V, ⟨V, hV, rfl⟩, interior_subset.trans hVU⟩

/-- Threshold characterization of `cardPointChar`. -/
theorem cardPointChar_le_iff {Y : Type u} {τ : TopologicalSpace Y} {y : Y} {κ : Cardinal.{u}} :
    cardPointChar τ y ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ ℬ : Set (Set Y), (∀ U ∈ ℬ, @IsOpen Y τ U ∧ y ∈ U) ∧
        #ℬ ≤ κ ∧ ∀ U, @IsOpen Y τ U → y ∈ U → ∃ V ∈ ℬ, V ⊆ U := by
  refine ⟨fun h ↦ ?_, fun ⟨hℵ₀, ℬ, hsub, hcard, hbase⟩ ↦
    (cardPointChar_le_of_openNhds_base hsub hbase).trans (max_le hℵ₀ hcard)⟩
  obtain ⟨ℬ, hsub, hcard, hbase⟩ := exists_openNhds_base_card_le_cardPointChar τ y
  exact ⟨(aleph0_le_cardPointChar τ y).trans h, ℬ, hsub, hcard.trans h, hbase⟩

/-- Attainment of closure witnesses of cardinality at most `cardPointTightness τ y`. -/
theorem exists_subset_closure_card_le_cardPointTightness {Y : Type u} {τ : TopologicalSpace Y}
    {y : Y} {A : Set Y} (hy : y ∈ @closure Y τ A) :
    ∃ B : Set Y, B ⊆ A ∧ #B ≤ cardPointTightness τ y ∧ y ∈ @closure Y τ B := by
  obtain ⟨B, hBA, hcard, hyB⟩ := @pointTightness_spec Y τ y A hy
  exact ⟨B, hBA, hcard.trans (le_max_right _ _), hyB⟩

/-- Threshold characterization of `cardPointTightness`. -/
theorem cardPointTightness_le_iff {Y : Type u} {τ : TopologicalSpace Y} {y : Y}
    {κ : Cardinal.{u}} :
    cardPointTightness τ y ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧
        ∀ A : Set Y, y ∈ @closure Y τ A → ∃ B : Set Y, B ⊆ A ∧ #B ≤ κ ∧ y ∈ @closure Y τ B := by
  rw [cardPointTightness_def, max_le_iff, @pointTightness_le_iff Y τ y κ]

/-- Attainment of a dense subset of cardinality at most `cardDensity τ`. -/
theorem exists_dense_card_le_cardDensity {Y : Type u} (τ : TopologicalSpace Y) :
    ∃ D : Set Y, @Dense Y τ D ∧ #D ≤ cardDensity τ := by
  obtain ⟨D, hD, hcard⟩ := @exists_dense_card_eq_topologicalDensity Y τ
  exact ⟨D, hD, hcard.le.trans (le_max_right _ _)⟩

/-- Any dense subset bounds `cardDensity τ` up to `ℵ₀`. -/
theorem cardDensity_le_of_dense {Y : Type u} {τ : TopologicalSpace Y} {D : Set Y}
    (hD : @Dense Y τ D) : cardDensity τ ≤ max Cardinal.aleph0 #D := by
  exact max_le (le_max_left _ _)
    ((@topologicalDensity_le_card_of_dense Y τ D hD).trans (le_max_right _ _))

/-- Threshold characterization of `cardDensity`. -/
theorem cardDensity_le_iff {Y : Type u} {τ : TopologicalSpace Y} {κ : Cardinal.{u}} :
    cardDensity τ ≤ κ ↔ Cardinal.aleph0 ≤ κ ∧ ∃ D : Set Y, @Dense Y τ D ∧ #D ≤ κ := by
  refine ⟨fun h ↦ ?_, fun ⟨hℵ₀, D, hD, hcard⟩ ↦
    (cardDensity_le_of_dense hD).trans (max_le hℵ₀ hcard)⟩
  obtain ⟨D, hD, hcard⟩ := exists_dense_card_le_cardDensity τ
  exact ⟨(aleph0_le_cardDensity τ).trans h, D, hD, hcard.trans h⟩

/-- Attainment of a topological basis of cardinality at most `cardWeight τ`. -/
theorem exists_isTopologicalBasis_card_le_cardWeight {Y : Type u} (τ : TopologicalSpace Y) :
    ∃ ℬ : Set (Set Y), @IsTopologicalBasis Y τ ℬ ∧ #ℬ ≤ cardWeight τ := by
  obtain ⟨ℬ, hℬ, hcard⟩ := @exists_isTopologicalBasis_card_eq_topologicalWeight Y τ
  exact ⟨ℬ, hℬ, hcard.le.trans (le_max_right _ _)⟩

/-- Any topological basis bounds `cardWeight τ` up to `ℵ₀`. -/
theorem cardWeight_le_of_isTopologicalBasis {Y : Type u} {τ : TopologicalSpace Y}
    {ℬ : Set (Set Y)} (hℬ : @IsTopologicalBasis Y τ ℬ) :
    cardWeight τ ≤ max Cardinal.aleph0 #ℬ := by
  exact max_le (le_max_left _ _)
    ((@topologicalWeight_le_card_of_isTopologicalBasis Y τ ℬ hℬ).trans (le_max_right _ _))

/-- Attainment of a topological network of cardinality at most `cardNetworkWeight τ`. -/
theorem exists_isTopologicalNetwork_card_le_cardNetworkWeight {Y : Type u}
    (τ : TopologicalSpace Y) :
    ∃ 𝒩 : Set (Set Y), @IsTopologicalNetwork Y τ 𝒩 ∧ #𝒩 ≤ cardNetworkWeight τ := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := @exists_isTopologicalNetwork_card_le Y τ
  exact ⟨𝒩, h𝒩, hcard.trans (le_max_right _ _)⟩

/-- Attainment of a network of nonempty sets of cardinality at most `cardNetworkWeight τ`. -/
theorem exists_nonempty_isTopologicalNetwork_card_le_cardNetworkWeight {Y : Type u}
    (τ : TopologicalSpace Y) :
    ∃ 𝒩 : Set (Set Y), (∀ N ∈ 𝒩, N.Nonempty) ∧
      @IsTopologicalNetwork Y τ 𝒩 ∧ #𝒩 ≤ cardNetworkWeight τ := by
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le_cardNetworkWeight τ
  refine ⟨{N ∈ 𝒩 | N.Nonempty}, fun _ hN ↦ hN.2, ?_,
    (Cardinal.mk_subtype_mono fun _ hN ↦ hN.1).trans hcard⟩
  rw [@isTopologicalNetwork_iff Y τ] at h𝒩 ⊢
  intro U hUo x hxU; obtain ⟨N, hN𝒩, hxN, hNU⟩ := h𝒩 hUo x hxU
  exact ⟨N, ⟨hN𝒩, ⟨x, hxN⟩⟩, hxN, hNU⟩

/-- Any topological network bounds `cardNetworkWeight τ` up to `ℵ₀`. -/
theorem cardNetworkWeight_le_of_isTopologicalNetwork {Y : Type u} {τ : TopologicalSpace Y}
    {𝒩 : Set (Set Y)} (h𝒩 : @IsTopologicalNetwork Y τ 𝒩) :
    cardNetworkWeight τ ≤ max Cardinal.aleph0 #𝒩 := by
  exact max_le (le_max_left _ _)
    ((@networkWeight_le_of_isTopologicalNetwork Y τ 𝒩 h𝒩).trans (le_max_right _ _))

/-- Threshold characterization of `cardNetworkWeight`. -/
theorem cardNetworkWeight_le_iff {Y : Type u} {τ : TopologicalSpace Y} {κ : Cardinal.{u}} :
    cardNetworkWeight τ ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ 𝒩 : Set (Set Y), @IsTopologicalNetwork Y τ 𝒩 ∧ #𝒩 ≤ κ := by
  refine ⟨fun h ↦ ?_, fun ⟨hℵ₀, 𝒩, h𝒩, hcard⟩ ↦
    (cardNetworkWeight_le_of_isTopologicalNetwork h𝒩).trans (max_le hℵ₀ hcard)⟩
  obtain ⟨𝒩, h𝒩, hcard⟩ := exists_isTopologicalNetwork_card_le_cardNetworkWeight τ
  exact ⟨(aleph0_le_cardNetworkWeight τ).trans h, 𝒩, h𝒩, hcard.trans h⟩

/-- The network weight of `(Y, τ)` is bounded above by `max ℵ₀ #Y`. -/
theorem cardNetworkWeight_le_max_aleph0_mk {Y : Type u} (τ : TopologicalSpace Y) :
    cardNetworkWeight τ ≤ max Cardinal.aleph0 #Y := by
  exact (cardNetworkWeight_le_of_isTopologicalNetwork
    (@isTopologicalNetwork_range_singleton Y τ)).trans
    (max_le (le_max_left _ _) (Cardinal.mk_range_le.trans (le_max_right _ _)))

/-- Threshold characterization of `cardIndexNarrowness`. -/
theorem cardIndexNarrowness_le_iff {G : Type u} [AddGroup G] {τ : TopologicalSpace G}
    {κ : Cardinal.{u}} :
    cardIndexNarrowness τ ≤ κ ↔ Cardinal.aleph0 ≤ κ ∧ @IsNarrow κ G _ τ := by
  exact @indexOfNarrowness_le_iff G _ τ κ

/-- Every neighborhood `U` of `0` covers `G` by at most `cardIndexNarrowness τ` translates. -/
theorem exists_translate_cover_card_le_cardIndexNarrowness {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) :
    ∀ U ∈ @nhds G τ 0, ∃ S : Set G, #S ≤ cardIndexNarrowness τ ∧
      ∀ x : G, ∃ u ∈ U, ∃ s ∈ S, x = u + s := by
  rw [cardIndexNarrowness_def]
  exact (@isNarrow_iff _ G _ τ).mp (@indexOfNarrowness_spec G _ τ)

/-- Coarser topologies have smaller or equal `cardDensity` (`τ₁ ≤ τ₂` means `τ₁` is finer). -/
theorem cardDensity_antitone {Y : Type u} {τ₁ τ₂ : TopologicalSpace Y} (h : τ₁ ≤ τ₂) :
    cardDensity τ₂ ≤ cardDensity τ₁ := by
  obtain ⟨D, hD₁, hcard⟩ := exists_dense_card_le_cardDensity τ₁
  have hD₂ : @Dense Y τ₂ D := (@dense_iff_inter_open Y τ₂).mpr fun U hU₂ hUne ↦
    (@dense_iff_inter_open Y τ₁).mp hD₁ U (TopologicalSpace.le_def.mp h U hU₂) hUne
  exact (cardDensity_le_of_dense hD₂).trans (max_le (aleph0_le_cardDensity τ₁) hcard)

/-- Coarser topologies have smaller or equal `cardNetworkWeight` (`τ₁ ≤ τ₂` means `τ₁` is
finer). -/
theorem cardNetworkWeight_antitone {Y : Type u} {τ₁ τ₂ : TopologicalSpace Y} (h : τ₁ ≤ τ₂) :
    cardNetworkWeight τ₂ ≤ cardNetworkWeight τ₁ := by
  obtain ⟨𝒩, h𝒩₁, hcard⟩ := exists_isTopologicalNetwork_card_le_cardNetworkWeight τ₁
  have h𝒩₂ : @IsTopologicalNetwork Y τ₂ 𝒩 :=
    (@isTopologicalNetwork_iff Y τ₂).mpr fun U hU₂ x hxU ↦
      (@isTopologicalNetwork_iff Y τ₁).mp h𝒩₁ (TopologicalSpace.le_def.mp h U hU₂) x hxU
  exact (cardNetworkWeight_le_of_isTopologicalNetwork h𝒩₂).trans
    (max_le (aleph0_le_cardNetworkWeight τ₁) hcard)

/-- Coarser topologies have smaller or equal `cardIndexNarrowness` (`τ₁ ≤ τ₂` means `τ₁` is
finer). -/
theorem cardIndexNarrowness_antitone {G : Type u} [AddGroup G] {τ₁ τ₂ : TopologicalSpace G}
    (h : τ₁ ≤ τ₂) : cardIndexNarrowness τ₂ ≤ cardIndexNarrowness τ₁ := by
  rw [cardIndexNarrowness_le_iff]
  refine ⟨aleph0_le_cardIndexNarrowness τ₁, (@isNarrow_iff _ G _ τ₂).mpr ?_⟩
  exact fun U hU₂ ↦ exists_translate_cover_card_le_cardIndexNarrowness τ₁ U
    (@nhds_mono G τ₁ τ₂ 0 h U hU₂)

/-- Space character is bounded above by topological weight: `\chi(Y) \le w(Y)`. -/
theorem cardChar_le_cardWeight {Y : Type u} (τ : TopologicalSpace Y) :
    cardChar τ ≤ cardWeight τ := by
  exact max_le (le_max_left _ _)
    ((@spaceCharacter_le_topologicalWeight Y τ).trans (le_max_right _ _))

/-- For any additive topological group, `ib(G) ≤ c(G)`. -/
theorem cardIndexNarrowness_le_cardCellularity {G : Type u} [AddGroup G] (τ : TopologicalSpace G)
    (hG : @IsTopologicalAddGroup G τ _) :
    cardIndexNarrowness τ ≤ cardCellularity τ := by
  exact @indexOfNarrowness_le_max_aleph0_cellularity G _ τ hG

/-- For any topological space, `c(Y) ≤ d(Y)`. -/
theorem cardCellularity_le_cardDensity {Y : Type u} (τ : TopologicalSpace Y) :
    cardCellularity τ ≤ cardDensity τ := by
  exact max_le (le_max_left _ _)
    ((@cellularity_le_topologicalDensity Y τ).trans (le_max_right _ _))

/-- For any topological space, `d(Y) ≤ nw(Y)`. -/
theorem cardDensity_le_cardNetworkWeight {Y : Type u} (τ : TopologicalSpace Y) :
    cardDensity τ ≤ cardNetworkWeight τ := by
  exact max_le (le_max_left _ _)
    ((@topologicalDensity_le_networkWeight Y τ).trans (le_max_right _ _))

/-- For any topological space, `nw(Y) ≤ w(Y)`. -/
theorem cardNetworkWeight_le_cardWeight {Y : Type u} (τ : TopologicalSpace Y) :
    cardNetworkWeight τ ≤ cardWeight τ := by
  exact max_le (le_max_left _ _)
    ((@networkWeight_le_topologicalWeight Y τ).trans (le_max_right _ _))

/-- For any additive topological group, `ib(G) ≤ L(G)`. -/
theorem cardIndexNarrowness_le_cardLindelof {G : Type u} [AddGroup G] (τ : TopologicalSpace G)
    (hG : @IsTopologicalAddGroup G τ _) :
    cardIndexNarrowness τ ≤ cardLindelof τ := by
  exact @indexOfNarrowness_le_max_aleph0_lindelofDegree G _ τ hG

/-- For any topological space, `L(Y) ≤ nw(Y)`. -/
theorem cardLindelof_le_cardNetworkWeight {Y : Type u} (τ : TopologicalSpace Y) :
    cardLindelof τ ≤ cardNetworkWeight τ := by
  exact max_le (le_max_left _ _)
    ((@lindelofDegree_le_networkWeight Y τ).trans (le_max_right _ _))

/-- For any additive topological group, `w(G) = \chi(G) \cdot ib(G)`. -/
theorem cardWeight_eq_cardChar_mul_cardIndexNarrowness {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) :
    cardWeight τ = cardChar τ * cardIndexNarrowness τ := by
  exact @max_aleph0_topologicalWeight_eq_max_aleph0_spaceCharacter_mul_indexOfNarrowness G _ τ hG

private lemma cardWeight_eq_cardChar_mul_of_sandwich {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) {κ : Cardinal.{u}}
    (h_ib : cardIndexNarrowness τ ≤ κ) (h_w : κ ≤ cardWeight τ) :
    cardWeight τ = cardChar τ * κ := by
  refine le_antisymm ?_ ?_
  · rw [cardWeight_eq_cardChar_mul_cardIndexNarrowness τ hG]; exact mul_le_mul' le_rfl h_ib
  · rw [Cardinal.mul_eq_max (aleph0_le_cardChar τ) ((aleph0_le_cardIndexNarrowness τ).trans h_ib)]
    exact max_le (cardChar_le_cardWeight τ) h_w

/-- For any additive topological group, `w(G) = \chi(G) \cdot c(G)`. -/
theorem cardWeight_eq_cardChar_mul_cardCellularity {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) :
    cardWeight τ = cardChar τ * cardCellularity τ :=
  cardWeight_eq_cardChar_mul_of_sandwich τ hG (cardIndexNarrowness_le_cardCellularity τ hG)
    (((cardCellularity_le_cardDensity τ).trans (cardDensity_le_cardNetworkWeight τ)).trans
      (cardNetworkWeight_le_cardWeight τ))

/-- For any additive topological group, `w(G) = \chi(G) \cdot d(G)`. -/
theorem cardWeight_eq_cardChar_mul_cardDensity {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) :
    cardWeight τ = cardChar τ * cardDensity τ :=
  cardWeight_eq_cardChar_mul_of_sandwich τ hG
    ((cardIndexNarrowness_le_cardCellularity τ hG).trans (cardCellularity_le_cardDensity τ))
    ((cardDensity_le_cardNetworkWeight τ).trans (cardNetworkWeight_le_cardWeight τ))

/-- For any additive topological group, `w(G) = \chi(G) \cdot L(G)`. -/
theorem cardWeight_eq_cardChar_mul_cardLindelof {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) :
    cardWeight τ = cardChar τ * cardLindelof τ :=
  cardWeight_eq_cardChar_mul_of_sandwich τ hG (cardIndexNarrowness_le_cardLindelof τ hG)
    ((cardLindelof_le_cardNetworkWeight τ).trans (cardNetworkWeight_le_cardWeight τ))

/-- For any additive topological group, `w(G) = \chi(G) \cdot nw(G)`. -/
theorem cardWeight_eq_cardChar_mul_cardNetworkWeight {G : Type u} [AddGroup G]
    (τ : TopologicalSpace G) (hG : @IsTopologicalAddGroup G τ _) :
    cardWeight τ = cardChar τ * cardNetworkWeight τ := by
  have h1 :=
    (cardIndexNarrowness_le_cardCellularity τ hG).trans (cardCellularity_le_cardDensity τ)
  exact cardWeight_eq_cardChar_mul_of_sandwich τ hG
    (h1.trans (cardDensity_le_cardNetworkWeight τ)) (cardNetworkWeight_le_cardWeight τ)

end TopologicalCardinals

/-! ### Bornology Base Predicates and Bornology Weight -/

section BornologyBasesAndWeight
open Bornology

/-- A bornology `b` on `X` has a compact base if it admits a base consisting of compact sets. -/
def HasCompactBase (X : Type u) [TopologicalSpace X] (b : Bornology X) : Prop :=
  ∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K
theorem hasCompactBase_def (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    HasCompactBase X b = (∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K) := by rfl
@[simp] theorem hasCompactBase_iff {X : Type u} [TopologicalSpace X] {b : Bornology X} :
    HasCompactBase X b ↔ ∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K := by rfl

/-- A bornology `b` on `X` has a countable compact base if it admits a countable base consisting
of compact sets. -/
def HasCountableCompactBase (X : Type u) [TopologicalSpace X] (b : Bornology X) : Prop :=
  ∃ B₀ : Set (Set X), B₀.Countable ∧ @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K
theorem hasCountableCompactBase_def (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    HasCountableCompactBase X b =
      (∃ B₀ : Set (Set X), B₀.Countable ∧ @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K) := by rfl
@[simp] theorem hasCountableCompactBase_iff {X : Type u} [TopologicalSpace X] {b : Bornology X} :
    HasCountableCompactBase X b ↔
      ∃ B₀ : Set (Set X), B₀.Countable ∧ @IsBase X b B₀ ∧ ∀ K ∈ B₀, IsCompact K := by rfl

/-- Every bornology with a countable compact base has a compact base. -/
theorem HasCountableCompactBase.hasCompactBase {X : Type u} [TopologicalSpace X] {b : Bornology X}
    (h : HasCountableCompactBase X b) : HasCompactBase X b := by
  obtain ⟨B₀, _, hB₀, hK⟩ := h; exact ⟨B₀, hB₀, hK⟩

/-- A bornology `b` on `X` admits a base of closed sets if and only if it is a closed bornology
(`Bornology.IsClosedBornology`). -/
theorem hasClosedBase_iff_isClosedBornology (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    (∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ ∀ C ∈ B₀, IsClosed C) ↔ @IsClosedBornology X _ b := by
  refine ⟨fun ⟨B₀, hB₀, hclosed⟩ ↦ ?_, fun hb ↦
    ⟨{C : Set X | IsClosed C ∧ @IsBounded X b C},
      @isBase_closed_of_isClosedBornology X _ b hb, fun _ hC ↦ hC.1⟩⟩
  rw [@isClosedBornology_iff X _ b]; intro s hs
  obtain ⟨C, hCB₀, hsC⟩ := (@IsBase.exists_subset X b B₀ hB₀) hs
  exact @IsBounded.subset X b _ _ (@IsBase.isBounded X b B₀ hB₀ C hCB₀)
    (closure_minimal hsC (hclosed C hCB₀))

/-- Weight `w_X(\mathcal{B})` of a bornology `b` on `X`, floored at `ℵ₀`. -/
def bornologyWeight (X : Type u) (b : Bornology X) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#B₀ | (B₀ : Set (Set X)) (_ : @IsBase X b B₀)})
theorem bornologyWeight_def (X : Type u) (b : Bornology X) :
    bornologyWeight X b =
      max Cardinal.aleph0 (sInf {#B₀ | (B₀ : Set (Set X)) (_ : @IsBase X b B₀)}) := by rfl
theorem bornologyWeight_eq_aleph0_add (X : Type u) (b : Bornology X) :
    bornologyWeight X b =
      Cardinal.aleph0 + sInf {#B₀ | (B₀ : Set (Set X)) (_ : @IsBase X b B₀)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_bornologyWeight (X : Type u) (b : Bornology X) :
    Cardinal.aleph0 ≤ bornologyWeight X b := by exact le_max_left _ _

/-- Any base `B₀` of `b` bounds `bornologyWeight X b` up to `ℵ₀`. -/
theorem bornologyWeight_le_of_isBase {X : Type u} {b : Bornology X} {B₀ : Set (Set X)}
    (hB₀ : @IsBase X b B₀) :
    bornologyWeight X b ≤ max Cardinal.aleph0 #B₀ := by exact max_aleph0_sInf_card_le hB₀

/-- Attainment of a bornology base of cardinality at most `bornologyWeight X b`. -/
theorem exists_isBase_card_le_bornologyWeight (X : Type u) (b : Bornology X) :
    ∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ #B₀ ≤ bornologyWeight X b := by
  exact exists_card_le_max_aleph0_sInf
    ⟨{s : Set X | @IsBounded X b s}, @isBase_setOf_isBounded X b⟩

/-- Threshold characterization of `bornologyWeight`. -/
theorem bornologyWeight_le_iff {X : Type u} {b : Bornology X} {κ : Cardinal.{u}} :
    bornologyWeight X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ B₀ : Set (Set X), @IsBase X b B₀ ∧ #B₀ ≤ κ := by
  exact max_aleph0_sInf_card_le_iff
    ⟨{s : Set X | @IsBounded X b s}, @isBase_setOf_isBounded X b⟩

/-- On a nonempty carrier `X`, `bornologyWeight X b` coincides with the `ℵ₀`-floored infimum over
bases consisting solely of nonempty `b`-bounded sets. -/
theorem bornologyWeight_eq_nonempty_base (X : Type u) [Nonempty X] (b : Bornology X) :
    bornologyWeight X b =
      max Cardinal.aleph0
        (sInf {#B₀ | (B₀ : Set (Set X))
          (_ : (∀ B ∈ B₀, B.Nonempty ∧ @IsBounded X b B) ∧
            ∀ s : Set X, s.Nonempty → @IsBounded X b s → ∃ B ∈ B₀, s ⊆ B)}) := by
  let x₀ : X := Classical.arbitrary X
  let P₂ : Set (Set X) → Prop := fun B₀ ↦
    (∀ B ∈ B₀, B.Nonempty ∧ @IsBounded X b B) ∧
      ∀ s : Set X, s.Nonempty → @IsBounded X b s → ∃ B ∈ B₀, s ⊆ B
  have h₂_to_₁ : ∀ {B₀ : Set (Set X)}, P₂ B₀ → @IsBase X b B₀ := fun ⟨hbdd, hcov⟩ ↦ by
    refine (@isBase_iff X b).mpr ⟨fun B hB ↦ (hbdd B hB).2, fun s hs ↦ ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | hs_ne
    · obtain ⟨B, hBB₀, _⟩ := hcov {x₀} (Set.singleton_nonempty x₀) (@isBounded_singleton X b x₀)
      exact ⟨B, hBB₀, Set.empty_subset B⟩
    · exact hcov s hs_ne hs
  have hne₂ : ∃ B₀ : Set (Set X), P₂ B₀ :=
    ⟨{B : Set X | B.Nonempty ∧ @IsBounded X b B},
      ⟨fun _ hB ↦ hB, fun s hs_ne hs_bdd ↦ ⟨s, ⟨hs_ne, hs_bdd⟩, Subset.rfl⟩⟩⟩
  refine le_antisymm ?_ ?_
  · obtain ⟨B₀, hB₀, hcard⟩ := exists_card_le_max_aleph0_sInf hne₂
    exact (bornologyWeight_le_of_isBase (h₂_to_₁ hB₀)).trans (max_le (le_max_left _ _) hcard)
  · obtain ⟨B₀, hB₀, hcard⟩ := exists_isBase_card_le_bornologyWeight X b
    have hB₁ : P₂ {B ∈ B₀ | B.Nonempty} :=
      ⟨fun B hB ↦ ⟨hB.2, @IsBase.isBounded X b B₀ hB₀ B hB.1⟩, fun s hs_ne hs_bdd ↦ by
        obtain ⟨B, hBB₀, hsB⟩ := (@IsBase.exists_subset X b B₀ hB₀) hs_bdd
        exact ⟨B, ⟨hBB₀, hs_ne.mono hsB⟩, hsB⟩⟩
    exact (max_aleph0_sInf_card_le hB₁).trans
      (max_le (aleph0_le_bornologyWeight X b)
        ((Cardinal.mk_subtype_mono fun _ hB ↦ hB.1).trans hcard))

/-- If `X` itself is `b`-bounded (`BoundedSpace`), then `bornologyWeight X b = ℵ₀`. -/
theorem bornologyWeight_of_boundedSpace {X : Type u} {b : Bornology X} (hb : @BoundedSpace X b) :
    bornologyWeight X b = Cardinal.aleph0 :=
  le_antisymm
    ((bornologyWeight_le_of_isBase (@isBase_singleton_univ X b hb)).trans
      (max_le le_rfl (by simp)))
    (aleph0_le_bornologyWeight X b)

/-- The top bornology `⊤` on `X` has weight `ℵ₀`. -/
@[simp] theorem bornologyWeight_top (X : Type u) : bornologyWeight X ⊤ = Cardinal.aleph0 :=
  bornologyWeight_of_boundedSpace (@boundedSpace_top X)

/-- `bornologyWeight X b = ℵ₀` if and only if `b` admits a countable base. -/
theorem bornologyWeight_eq_aleph0_iff {X : Type u} {b : Bornology X} :
    bornologyWeight X b = Cardinal.aleph0 ↔
      ∃ B₀ : Set (Set X), B₀.Countable ∧ @IsBase X b B₀ := by
  rw [le_antisymm_iff, and_iff_left (aleph0_le_bornologyWeight X b), bornologyWeight_le_iff,
    and_iff_right le_rfl]
  exact exists_congr fun B₀ ↦ by rw [Cardinal.mk_le_aleph0_iff, Set.countable_coe_iff, and_comm]

end BornologyBasesAndWeight

/-! ### Domination and Strong Domination Numbers -/

section DominationNumbers
open Bornology

/-- A subset `F ⊆ C(X, ℝ)` dominates `C(X, ℝ)` on a family `ℬ` of subsets of `X` if `F` is
nonempty and every `f : C(X, ℝ)` is pointwise bounded on every `B ∈ ℬ` by some `g ∈ F`. -/
def IsFamilyDominating {X : Type u} [TopologicalSpace X] (ℬ : Set (Set X)) (F : Set C(X, ℝ)) :
    Prop :=
  F.Nonempty ∧ ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x

theorem isFamilyDominating_def {X : Type u} [TopologicalSpace X] (ℬ : Set (Set X))
    (F : Set C(X, ℝ)) :
    IsFamilyDominating ℬ F =
      (F.Nonempty ∧ ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x) := by rfl
@[simp] theorem isFamilyDominating_iff {X : Type u} [TopologicalSpace X] {ℬ : Set (Set X)}
    {F : Set C(X, ℝ)} :
    IsFamilyDominating ℬ F ↔
      F.Nonempty ∧ ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x := by rfl

/-- Domination number `dn_{\mathcal{B}}(X)` with respect to an arbitrary family `ℬ` of subsets. -/
def familyDominationNumber (X : Type u) [TopologicalSpace X] (ℬ : Set (Set X)) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyDominating ℬ F)})

theorem familyDominationNumber_def (X : Type u) [TopologicalSpace X] (ℬ : Set (Set X)) :
    familyDominationNumber X ℬ =
      max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyDominating ℬ F)}) := by rfl
theorem familyDominationNumber_eq_aleph0_add (X : Type u) [TopologicalSpace X]
    (ℬ : Set (Set X)) :
    familyDominationNumber X ℬ =
      Cardinal.aleph0 + sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyDominating ℬ F)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_familyDominationNumber (X : Type u) [TopologicalSpace X]
    (ℬ : Set (Set X)) : Cardinal.aleph0 ≤ familyDominationNumber X ℬ := by exact le_max_left _ _

private lemma isFamilyDominating_univ {X : Type u} [TopologicalSpace X] (ℬ : Set (Set X)) :
    IsFamilyDominating ℬ (Set.univ : Set C(X, ℝ)) :=
  ⟨⟨0, trivial⟩, fun f _ _ ↦ ⟨f, trivial, fun _ _ ↦ le_rfl⟩⟩

/-- Any `ℬ`-dominating family `F` bounds `familyDominationNumber X ℬ` up to `ℵ₀`. -/
theorem familyDominationNumber_le_of_isFamilyDominating {X : Type u} [TopologicalSpace X]
    {ℬ : Set (Set X)} {F : Set C(X, ℝ)} (hF : IsFamilyDominating ℬ F) :
    familyDominationNumber X ℬ ≤ max Cardinal.aleph0 #F := by exact max_aleph0_sInf_card_le hF

/-- Attainment of a `ℬ`-dominating family of cardinality at most `familyDominationNumber X ℬ`. -/
theorem exists_isFamilyDominating_card_le (X : Type u) [TopologicalSpace X] (ℬ : Set (Set X)) :
    ∃ F : Set C(X, ℝ), IsFamilyDominating ℬ F ∧ #F ≤ familyDominationNumber X ℬ := by
  exact exists_card_le_max_aleph0_sInf ⟨Set.univ, isFamilyDominating_univ ℬ⟩

/-- Threshold characterization of `familyDominationNumber`. -/
theorem familyDominationNumber_le_iff {X : Type u} [TopologicalSpace X] {ℬ : Set (Set X)}
    {κ : Cardinal.{u}} :
    familyDominationNumber X ℬ ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ F : Set C(X, ℝ), IsFamilyDominating ℬ F ∧ #F ≤ κ := by
  exact max_aleph0_sInf_card_le_iff ⟨Set.univ, isFamilyDominating_univ ℬ⟩

/-- A subset `F ⊆ C(X, ℝ)` strongly dominates `C(X, ℝ)` on a family `ℬ` of subsets of `X` if `F`
is nonempty and every `f : C(X, ℝ)` and `B ∈ ℬ` admit `δ > 0` and `g ∈ F` dominating `f` on
`Metric.thickening δ B`. -/
def IsFamilyStronglyDominating {X : Type u} [PseudoMetricSpace X] (ℬ : Set (Set X))
    (F : Set C(X, ℝ)) : Prop :=
  F.Nonempty ∧
    ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x

theorem isFamilyStronglyDominating_def {X : Type u} [PseudoMetricSpace X] (ℬ : Set (Set X))
    (F : Set C(X, ℝ)) :
    IsFamilyStronglyDominating ℬ F =
      (F.Nonempty ∧
        ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x) := by
  rfl
@[simp] theorem isFamilyStronglyDominating_iff {X : Type u} [PseudoMetricSpace X]
    {ℬ : Set (Set X)} {F : Set C(X, ℝ)} :
    IsFamilyStronglyDominating ℬ F ↔
      F.Nonempty ∧
        ∀ (f : C(X, ℝ)), ∀ B ∈ ℬ, ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x := by
  rfl

/-- Every strongly dominating family on `ℬ` is dominating on `ℬ`. -/
theorem IsFamilyStronglyDominating.isFamilyDominating {X : Type u} [PseudoMetricSpace X]
    {ℬ : Set (Set X)} {F : Set C(X, ℝ)} (hF : IsFamilyStronglyDominating ℬ F) :
    IsFamilyDominating ℬ F := by
  refine ⟨hF.1, fun f B hB ↦ ?_⟩
  obtain ⟨_, hδ, g, hgF, hfg⟩ := hF.2 f B hB
  exact ⟨g, hgF, fun x hx ↦ hfg x (Metric.self_subset_thickening hδ B hx)⟩

/-- Strong domination number `dn_{\mathcal{B}}^s(X)` with respect to a family `ℬ` of subsets. -/
def familyStrongDominationNumber (X : Type u) [PseudoMetricSpace X] (ℬ : Set (Set X)) :
    Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyStronglyDominating ℬ F)})

theorem familyStrongDominationNumber_def (X : Type u) [PseudoMetricSpace X] (ℬ : Set (Set X)) :
    familyStrongDominationNumber X ℬ =
      max Cardinal.aleph0
        (sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyStronglyDominating ℬ F)}) := by rfl
theorem familyStrongDominationNumber_eq_aleph0_add (X : Type u) [PseudoMetricSpace X]
    (ℬ : Set (Set X)) :
    familyStrongDominationNumber X ℬ =
      Cardinal.aleph0 + sInf {#F | (F : Set C(X, ℝ)) (_ : IsFamilyStronglyDominating ℬ F)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_familyStrongDominationNumber (X : Type u) [PseudoMetricSpace X]
    (ℬ : Set (Set X)) : Cardinal.aleph0 ≤ familyStrongDominationNumber X ℬ := by
  exact le_max_left _ _

private lemma isFamilyStronglyDominating_univ {X : Type u} [PseudoMetricSpace X]
    (ℬ : Set (Set X)) : IsFamilyStronglyDominating ℬ (Set.univ : Set C(X, ℝ)) :=
  ⟨⟨0, trivial⟩, fun f _ _ ↦ ⟨1, zero_lt_one, f, trivial, fun _ _ ↦ le_rfl⟩⟩

/-- Any strongly `ℬ`-dominating family `F` bounds `familyStrongDominationNumber X ℬ` up to
`ℵ₀`. -/
theorem familyStrongDominationNumber_le_of_isFamilyStronglyDominating {X : Type u}
    [PseudoMetricSpace X] {ℬ : Set (Set X)} {F : Set C(X, ℝ)}
    (hF : IsFamilyStronglyDominating ℬ F) :
    familyStrongDominationNumber X ℬ ≤ max Cardinal.aleph0 #F := by
  exact max_aleph0_sInf_card_le hF

/-- Attainment of a strongly `ℬ`-dominating family of cardinality at most
`familyStrongDominationNumber X ℬ`. -/
theorem exists_isFamilyStronglyDominating_card_le (X : Type u) [PseudoMetricSpace X]
    (ℬ : Set (Set X)) :
    ∃ F : Set C(X, ℝ),
      IsFamilyStronglyDominating ℬ F ∧ #F ≤ familyStrongDominationNumber X ℬ := by
  exact exists_card_le_max_aleph0_sInf ⟨Set.univ, isFamilyStronglyDominating_univ ℬ⟩

/-- Threshold characterization of `familyStrongDominationNumber`. -/
theorem familyStrongDominationNumber_le_iff {X : Type u} [PseudoMetricSpace X] {ℬ : Set (Set X)}
    {κ : Cardinal.{u}} :
    familyStrongDominationNumber X ℬ ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ F : Set C(X, ℝ), IsFamilyStronglyDominating ℬ F ∧ #F ≤ κ := by
  exact max_aleph0_sInf_card_le_iff ⟨Set.univ, isFamilyStronglyDominating_univ ℬ⟩

/-- A subset `F ⊆ C(X, ℝ)` is dominating with respect to a bornology `b` if every `f : C(X, ℝ)`
and every `b`-bounded subset `B ⊆ X` admit `g ∈ F` with `f x ≤ g x` for all `x ∈ B`. -/
def IsDominating {X : Type u} [TopologicalSpace X] (b : Bornology X) (F : Set C(X, ℝ)) : Prop :=
  ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B → ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x

theorem isDominating_def {X : Type u} [TopologicalSpace X] (b : Bornology X) (F : Set C(X, ℝ)) :
    IsDominating b F =
      (∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B → ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x) := by rfl
@[simp] theorem isDominating_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} :
    IsDominating b F ↔
      ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B → ∃ g ∈ F, ∀ x ∈ B, f x ≤ g x := by rfl

/-- Every `b`-dominating family `F ⊆ C(X, ℝ)` is nonempty. -/
theorem IsDominating.nonempty {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} (hF : IsDominating b F) : F.Nonempty := by
  obtain ⟨g, hgF, -⟩ := hF 0 ∅ (@isBounded_empty X b); exact ⟨g, hgF⟩

/-- Domination number `dn_{\mathcal{B}}(X)` of `X` with respect to a bornology `b`. -/
def dominationNumber (X : Type u) [TopologicalSpace X] (b : Bornology X) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsDominating b F)})

theorem dominationNumber_def (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    dominationNumber X b =
      max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsDominating b F)}) := by rfl
theorem dominationNumber_eq_aleph0_add (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    dominationNumber X b =
      Cardinal.aleph0 + sInf {#F | (F : Set C(X, ℝ)) (_ : IsDominating b F)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_dominationNumber (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    Cardinal.aleph0 ≤ dominationNumber X b := by exact le_max_left _ _

private lemma isDominating_univ {X : Type u} [TopologicalSpace X] (b : Bornology X) :
    IsDominating b (Set.univ : Set C(X, ℝ)) := fun f _ _ ↦ ⟨f, trivial, fun _ _ ↦ le_rfl⟩

/-- Any `b`-dominating subset `F ⊆ C(X, ℝ)` bounds `dominationNumber X b` up to `ℵ₀`. -/
theorem dominationNumber_le_of_isDominating {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} (hF : IsDominating b F) :
    dominationNumber X b ≤ max Cardinal.aleph0 #F := by exact max_aleph0_sInf_card_le hF

/-- Attainment of a `b`-dominating family of cardinality at most `dominationNumber X b`. -/
theorem exists_isDominating_card_le (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    ∃ F : Set C(X, ℝ), IsDominating b F ∧ #F ≤ dominationNumber X b := by
  exact exists_card_le_max_aleph0_sInf ⟨Set.univ, isDominating_univ b⟩

/-- Threshold characterization of `dominationNumber`. -/
theorem dominationNumber_le_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {κ : Cardinal.{u}} :
    dominationNumber X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ F : Set C(X, ℝ), IsDominating b F ∧ #F ≤ κ := by
  exact max_aleph0_sInf_card_le_iff ⟨Set.univ, isDominating_univ b⟩

/-- Global domination number `dn(X) = dn_{\mathcal{P}_0(X)}(X) = dominationNumber X ⊤`. -/
def globalDominationNumber (X : Type u) [TopologicalSpace X] : Cardinal.{u} :=
  dominationNumber X ⊤

theorem globalDominationNumber_def (X : Type u) [TopologicalSpace X] :
    globalDominationNumber X = dominationNumber X ⊤ := by rfl
@[simp] theorem aleph0_le_globalDominationNumber (X : Type u) [TopologicalSpace X] :
    Cardinal.aleph0 ≤ globalDominationNumber X := by exact aleph0_le_dominationNumber X ⊤

/-- A subset `F ⊆ C(X, ℝ)` is strongly dominating with respect to a bornology `b` if every
`f : C(X, ℝ)` and every `b`-bounded subset `B ⊆ X` admit `δ > 0` and `g ∈ F` with `f x ≤ g x`
for all `x ∈ Metric.thickening δ B`. -/
def IsStronglyDominating {X : Type u} [PseudoMetricSpace X] (b : Bornology X)
    (F : Set C(X, ℝ)) : Prop :=
  ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B →
    ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x

theorem isStronglyDominating_def {X : Type u} [PseudoMetricSpace X] (b : Bornology X)
    (F : Set C(X, ℝ)) :
    IsStronglyDominating b F =
      (∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B →
        ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x) := by rfl
@[simp] theorem isStronglyDominating_iff {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} :
    IsStronglyDominating b F ↔
      ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B →
        ∃ δ > 0, ∃ g ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ g x := by rfl

/-- Every strongly `b`-dominating family `F ⊆ C(X, ℝ)` is `b`-dominating. -/
theorem IsStronglyDominating.isDominating {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} (hF : IsStronglyDominating b F) : IsDominating b F := by
  intro f B hB; obtain ⟨_, hδ, g, hgF, hfg⟩ := hF f B hB
  exact ⟨g, hgF, fun x hx ↦ hfg x (Metric.self_subset_thickening hδ B hx)⟩

/-- Every strongly `b`-dominating family `F ⊆ C(X, ℝ)` is nonempty. -/
theorem IsStronglyDominating.nonempty {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {F : Set C(X, ℝ)} (hF : IsStronglyDominating b F) : F.Nonempty :=
  hF.isDominating.nonempty

/-- Strong domination number `dn_{\mathcal{B}}^s(X)` of `X` with respect to a bornology `b`. -/
def strongDominationNumber (X : Type u) [PseudoMetricSpace X] (b : Bornology X) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsStronglyDominating b F)})

theorem strongDominationNumber_def (X : Type u) [PseudoMetricSpace X] (b : Bornology X) :
    strongDominationNumber X b =
      max Cardinal.aleph0 (sInf {#F | (F : Set C(X, ℝ)) (_ : IsStronglyDominating b F)}) := by rfl
theorem strongDominationNumber_eq_aleph0_add (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    strongDominationNumber X b =
      Cardinal.aleph0 + sInf {#F | (F : Set C(X, ℝ)) (_ : IsStronglyDominating b F)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_strongDominationNumber (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) : Cardinal.aleph0 ≤ strongDominationNumber X b := by exact le_max_left _ _

private lemma isStronglyDominating_univ {X : Type u} [PseudoMetricSpace X] (b : Bornology X) :
    IsStronglyDominating b (Set.univ : Set C(X, ℝ)) :=
  fun f _ _ ↦ ⟨1, zero_lt_one, f, trivial, fun _ _ ↦ le_rfl⟩

/-- Any strongly `b`-dominating subset `F ⊆ C(X, ℝ)` bounds `strongDominationNumber X b` up to
`ℵ₀`. -/
theorem strongDominationNumber_le_of_isStronglyDominating {X : Type u} [PseudoMetricSpace X]
    {b : Bornology X} {F : Set C(X, ℝ)} (hF : IsStronglyDominating b F) :
    strongDominationNumber X b ≤ max Cardinal.aleph0 #F := by exact max_aleph0_sInf_card_le hF

/-- Attainment of a strongly `b`-dominating family of cardinality at most
`strongDominationNumber X b`. -/
theorem exists_isStronglyDominating_card_le (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    ∃ F : Set C(X, ℝ), IsStronglyDominating b F ∧ #F ≤ strongDominationNumber X b := by
  exact exists_card_le_max_aleph0_sInf ⟨Set.univ, isStronglyDominating_univ b⟩

/-- Threshold characterization of `strongDominationNumber`. -/
theorem strongDominationNumber_le_iff {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {κ : Cardinal.{u}} :
    strongDominationNumber X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ F : Set C(X, ℝ), IsStronglyDominating b F ∧ #F ≤ κ := by
  exact max_aleph0_sInf_card_le_iff ⟨Set.univ, isStronglyDominating_univ b⟩

/-- Attainment of a `b`-dominating family of strictly positive functions `PosContinuousMap X` of
cardinality at most `dominationNumber X b`. -/
theorem exists_pos_dominating_card_le (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    ∃ F : Set (PosContinuousMap X), #F ≤ dominationNumber X b ∧
      ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B → ∃ φ ∈ F, ∀ x ∈ B, f x ≤ φ x := by
  obtain ⟨F₀, hF₀, hcard⟩ := exists_isDominating_card_le X b
  refine ⟨PosContinuousMap.oneAddAbs '' F₀, Cardinal.mk_image_le.trans hcard, fun f B hB ↦ ?_⟩
  obtain ⟨g, hgF₀, hfg⟩ := hF₀ f B hB
  exact ⟨PosContinuousMap.oneAddAbs g, ⟨g, hgF₀, rfl⟩,
    fun x hx ↦ (hfg x hx).trans (PosContinuousMap.le_oneAddAbs g x)⟩

/-- Attainment of a strongly `b`-dominating family of strictly positive functions
`PosContinuousMap X` of cardinality at most `strongDominationNumber X b`. -/
theorem exists_pos_stronglyDominating_card_le (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    ∃ F : Set (PosContinuousMap X), #F ≤ strongDominationNumber X b ∧
      ∀ (f : C(X, ℝ)) (B : Set X), @IsBounded X b B →
        ∃ δ > 0, ∃ φ ∈ F, ∀ x ∈ Metric.thickening δ B, f x ≤ φ x := by
  obtain ⟨F₀, hF₀, hcard⟩ := exists_isStronglyDominating_card_le X b
  refine ⟨PosContinuousMap.oneAddAbs '' F₀, Cardinal.mk_image_le.trans hcard, fun f B hB ↦ ?_⟩
  obtain ⟨δ, hδ, g, hgF₀, hfg⟩ := hF₀ f B hB
  exact ⟨δ, hδ, PosContinuousMap.oneAddAbs g, ⟨g, hgF₀, rfl⟩,
    fun x hx ↦ (hfg x hx).trans (PosContinuousMap.le_oneAddAbs g x)⟩

/-- `IsDominating b F` coincides with `IsFamilyDominating` on the family of nonempty `b`-bounded
subsets of `X`. -/
theorem isDominating_iff_isFamilyDominating_nonempty {X : Type u} [TopologicalSpace X]
    {b : Bornology X} {F : Set C(X, ℝ)} :
    IsDominating b F ↔ IsFamilyDominating {B : Set X | B.Nonempty ∧ @IsBounded X b B} F := by
  refine ⟨fun hF ↦ ⟨hF.nonempty, fun f B hB ↦ hF f B hB.2⟩, fun ⟨hF_ne, hF⟩ f B hB ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · obtain ⟨g, hgF⟩ := hF_ne; exact ⟨g, hgF, fun _ hx ↦ False.elim hx⟩
  · exact hF f B ⟨hB_ne, hB⟩

/-- `dominationNumber X b` coincides with `familyDominationNumber` on the family of nonempty
`b`-bounded subsets of `X`. -/
theorem dominationNumber_eq_familyDominationNumber_nonempty (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    dominationNumber X b =
      familyDominationNumber X {B : Set X | B.Nonempty ∧ @IsBounded X b B} := by
  simp_rw [dominationNumber_def, familyDominationNumber_def,
    isDominating_iff_isFamilyDominating_nonempty]

/-- `globalDominationNumber X` coincides with `familyDominationNumber` on
`{B : Set X | B.Nonempty}`. -/
theorem globalDominationNumber_eq_familyDominationNumber_nonempty (X : Type u)
    [TopologicalSpace X] :
    globalDominationNumber X = familyDominationNumber X {B : Set X | B.Nonempty} := by
  rw [globalDominationNumber_def, dominationNumber_eq_familyDominationNumber_nonempty]
  simp [Bornology.isBounded_top]

/-- `IsStronglyDominating b F` coincides with `IsFamilyStronglyDominating` on the family of
nonempty `b`-bounded subsets of `X`. -/
theorem isStronglyDominating_iff_isFamilyStronglyDominating_nonempty {X : Type u}
    [PseudoMetricSpace X] {b : Bornology X} {F : Set C(X, ℝ)} :
    IsStronglyDominating b F ↔
      IsFamilyStronglyDominating {B : Set X | B.Nonempty ∧ @IsBounded X b B} F := by
  refine ⟨fun hF ↦ ⟨hF.nonempty, fun f B hB ↦ hF f B hB.2⟩, fun ⟨hF_ne, hF⟩ f B hB ↦ ?_⟩
  rcases B.eq_empty_or_nonempty with rfl | hB_ne
  · obtain ⟨g, hgF⟩ := hF_ne; exact ⟨1, zero_lt_one, g, hgF, fun x hx ↦ by simp at hx⟩
  · exact hF f B ⟨hB_ne, hB⟩

/-- `strongDominationNumber X b` coincides with `familyStrongDominationNumber` on the family of
nonempty `b`-bounded subsets of `X`. -/
theorem strongDominationNumber_eq_familyStrongDominationNumber_nonempty (X : Type u)
    [PseudoMetricSpace X] (b : Bornology X) :
    strongDominationNumber X b =
      familyStrongDominationNumber X {B : Set X | B.Nonempty ∧ @IsBounded X b B} := by
  simp_rw [strongDominationNumber_def, familyStrongDominationNumber_def,
    isStronglyDominating_iff_isFamilyStronglyDominating_nonempty]

/-- For any family `ℬ` of subsets of a pseudometric space,
`dn_{\mathcal{B}}(X) ≤ dn_{\mathcal{B}}^s(X)`. -/
theorem familyDominationNumber_le_familyStrongDominationNumber (X : Type u) [PseudoMetricSpace X]
    (ℬ : Set (Set X)) :
    familyDominationNumber X ℬ ≤ familyStrongDominationNumber X ℬ := by
  obtain ⟨F, hF, hcard⟩ := exists_isFamilyStronglyDominating_card_le X ℬ
  exact (familyDominationNumber_le_of_isFamilyDominating hF.isFamilyDominating).trans
    (max_le (aleph0_le_familyStrongDominationNumber X ℬ) hcard)

/-- For any family `ℬ` of subsets of a pseudometric space, `dn_{\mathcal{B}}^s(X) ≤ dn(X)`. -/
theorem familyStrongDominationNumber_le_globalDominationNumber (X : Type u) [PseudoMetricSpace X]
    (ℬ : Set (Set X)) :
    familyStrongDominationNumber X ℬ ≤ globalDominationNumber X := by
  obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X ⊤
  have hFs : IsFamilyStronglyDominating ℬ F := ⟨hF.nonempty, fun f _ _ ↦ by
    obtain ⟨g, hgF, hfg⟩ := hF f Set.univ (@isBounded_top X Set.univ)
    exact ⟨1, zero_lt_one, g, hgF, fun x _ ↦ hfg x trivial⟩⟩
  exact (familyStrongDominationNumber_le_of_isFamilyStronglyDominating hFs).trans
    (max_le (aleph0_le_globalDominationNumber X) hcard)

/-- Monotonicity of `dominationNumber` with respect to bornology inclusion (`b₁ ≤ b₂` means every
`b₁`-bounded set is `b₂`-bounded). -/
theorem dominationNumber_mono {X : Type u} [TopologicalSpace X] {b₁ b₂ : Bornology X}
    (h : b₁ ≤ b₂) : dominationNumber X b₁ ≤ dominationNumber X b₂ := by
  obtain ⟨F, hF, hcard⟩ := exists_isDominating_card_le X b₂
  exact (dominationNumber_le_of_isDominating fun f B hB ↦ hF f B (hB.mono h)).trans
    (max_le (aleph0_le_dominationNumber X b₂) hcard)

/-- Monotonicity of `strongDominationNumber` with respect to bornology inclusion (`b₁ ≤ b₂` means
every `b₁`-bounded set is `b₂`-bounded). -/
theorem strongDominationNumber_mono {X : Type u} [PseudoMetricSpace X] {b₁ b₂ : Bornology X}
    (h : b₁ ≤ b₂) : strongDominationNumber X b₁ ≤ strongDominationNumber X b₂ := by
  obtain ⟨F, hF, hcard⟩ := exists_isStronglyDominating_card_le X b₂
  exact (strongDominationNumber_le_of_isStronglyDominating fun f B hB ↦ hF f B (hB.mono h)).trans
    (max_le (aleph0_le_strongDominationNumber X b₂) hcard)

/-- For any bornology `b` on a pseudometric space,
`dn_{\mathcal{B}}(X) ≤ dn_{\mathcal{B}}^s(X)`. -/
theorem dominationNumber_le_strongDominationNumber (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    dominationNumber X b ≤ strongDominationNumber X b := by
  obtain ⟨F, hF, hcard⟩ := exists_isStronglyDominating_card_le X b
  exact (dominationNumber_le_of_isDominating hF.isDominating).trans
    (max_le (aleph0_le_strongDominationNumber X b) hcard)

/-- For any bornology `b` on a topological space, `dn_{\mathcal{B}}(X) ≤ dn(X)`. -/
theorem dominationNumber_le_globalDominationNumber (X : Type u) [TopologicalSpace X]
    (b : Bornology X) :
    dominationNumber X b ≤ globalDominationNumber X := by
  exact dominationNumber_mono (le_top : b ≤ ⊤)

/-- For any bornology `b` on a pseudometric space, `dn_{\mathcal{B}}^s(X) ≤ dn(X)`. -/
theorem strongDominationNumber_le_globalDominationNumber (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    strongDominationNumber X b ≤ globalDominationNumber X := by
  rw [strongDominationNumber_eq_familyStrongDominationNumber_nonempty]
  exact familyStrongDominationNumber_le_globalDominationNumber X _

/-- If `X` is `b`-bounded (`BoundedSpace`), then
`dominationNumber X b = globalDominationNumber X`. -/
theorem dominationNumber_of_boundedSpace {X : Type u} [TopologicalSpace X] {b : Bornology X}
    (hb : @BoundedSpace X b) : dominationNumber X b = globalDominationNumber X := by
  rw [(boundedSpace_iff_eq_top b).mp hb, globalDominationNumber_def]

/-- If `X` is `b`-bounded (`BoundedSpace`), then
`strongDominationNumber X b = globalDominationNumber X`. -/
theorem strongDominationNumber_of_boundedSpace {X : Type u} [PseudoMetricSpace X]
    {b : Bornology X} (hb : @BoundedSpace X b) :
    strongDominationNumber X b = globalDominationNumber X := by
  refine le_antisymm (strongDominationNumber_le_globalDominationNumber X b) ?_
  rw [← dominationNumber_of_boundedSpace hb]
  exact dominationNumber_le_strongDominationNumber X b

/-- For the top bornology `⊤`, `strongDominationNumber X ⊤ = globalDominationNumber X`. -/
@[simp] theorem strongDominationNumber_top (X : Type u) [PseudoMetricSpace X] :
    strongDominationNumber X ⊤ = globalDominationNumber X :=
  strongDominationNumber_of_boundedSpace (@boundedSpace_top X)

end DominationNumbers

/-! ### `\mathcal{B}`-Lindelöf and Strong `\mathcal{B}`-Lindelöf Degrees -/

section BornologyLindelof
open Bornology

/-- A family `G` of open subsets of `X` is an open `b`-cover if every `b`-bounded subset of `X` is
contained in some member of `G`. -/
def IsOpenBCover {X : Type u} [TopologicalSpace X] (b : Bornology X) (G : Set (Set X)) : Prop :=
  (∀ U ∈ G, IsOpen U) ∧ ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, B ⊆ U

theorem isOpenBCover_def {X : Type u} [TopologicalSpace X] (b : Bornology X) (G : Set (Set X)) :
    IsOpenBCover b G =
      ((∀ U ∈ G, IsOpen U) ∧ ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, B ⊆ U) := by rfl
@[simp] theorem isOpenBCover_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {G : Set (Set X)} :
    IsOpenBCover b G ↔
      (∀ U ∈ G, IsOpen U) ∧ ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, B ⊆ U := by rfl

/-- `\mathcal{B}`-Lindelöf degree `L(X, \mathcal{B})`, floored at `ℵ₀`. -/
def bornologyLindelof (X : Type u) [TopologicalSpace X] (b : Bornology X) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {κ : Cardinal.{u} |
    ∀ G : Set (Set X), IsOpenBCover b G →
      ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsOpenBCover b G₀})

theorem bornologyLindelof_def (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    bornologyLindelof X b =
      max Cardinal.aleph0 (sInf {κ : Cardinal.{u} |
        ∀ G : Set (Set X), IsOpenBCover b G →
          ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsOpenBCover b G₀}) := by rfl
theorem bornologyLindelof_eq_aleph0_add (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    bornologyLindelof X b =
      Cardinal.aleph0 + sInf {κ : Cardinal.{u} |
        ∀ G : Set (Set X), IsOpenBCover b G →
          ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsOpenBCover b G₀} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_bornologyLindelof (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    Cardinal.aleph0 ≤ bornologyLindelof X b := by exact le_max_left _ _

private lemma nonempty_bornologyLindelof_set (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    ∃ κ : Cardinal.{u}, ∀ G : Set (Set X), IsOpenBCover b G →
      ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsOpenBCover b G₀ :=
  ⟨#(Set X), fun G hG ↦ ⟨G, Subset.rfl, Cardinal.mk_set_le G, hG⟩⟩

/-- Every open `b`-cover admits an open `b`-subcover of cardinality at most
`bornologyLindelof X b`. -/
theorem exists_subcover_of_isOpenBCover {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {G : Set (Set X)} (hG : IsOpenBCover b G) :
    ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ bornologyLindelof X b ∧ IsOpenBCover b G₀ := by
  exact exists_of_max_aleph0_sInf (nonempty_bornologyLindelof_set X b)
    (fun _ _ h₁ hle G' hG' ↦
      let ⟨G₀, hsub, hcard, hcov⟩ := h₁ G' hG'; ⟨G₀, hsub, hcard.trans hle, hcov⟩) G hG

/-- Threshold characterization of `bornologyLindelof`. -/
theorem bornologyLindelof_le_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {κ : Cardinal.{u}} :
    bornologyLindelof X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∀ G : Set (Set X), IsOpenBCover b G →
        ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsOpenBCover b G₀ := by
  exact max_aleph0_sInf_le_iff (nonempty_bornologyLindelof_set X b) fun _ _ h₁ hle G' hG' ↦
    let ⟨G₀, hsub, hcard, hcov⟩ := h₁ G' hG'; ⟨G₀, hsub, hcard.trans hle, hcov⟩

/-- A family `G` of open subsets of a pseudometric space `X` is a strong open `b`-cover if every
`b`-bounded subset `B ⊆ X` has a positive enlargement `Metric.thickening δ B` contained in some
member of `G`. -/
def IsStrongOpenBCover {X : Type u} [PseudoMetricSpace X] (b : Bornology X) (G : Set (Set X)) :
    Prop :=
  (∀ U ∈ G, IsOpen U) ∧
    ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, ∃ δ > 0, Metric.thickening δ B ⊆ U

theorem isStrongOpenBCover_def {X : Type u} [PseudoMetricSpace X] (b : Bornology X)
    (G : Set (Set X)) :
    IsStrongOpenBCover b G =
      ((∀ U ∈ G, IsOpen U) ∧
        ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, ∃ δ > 0, Metric.thickening δ B ⊆ U) := by rfl
@[simp] theorem isStrongOpenBCover_iff {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {G : Set (Set X)} :
    IsStrongOpenBCover b G ↔
      (∀ U ∈ G, IsOpen U) ∧
        ∀ B : Set X, @IsBounded X b B → ∃ U ∈ G, ∃ δ > 0, Metric.thickening δ B ⊆ U := by rfl

/-- Every strong open `b`-cover is an open `b`-cover. -/
theorem IsStrongOpenBCover.isOpenBCover {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {G : Set (Set X)} (hG : IsStrongOpenBCover b G) : IsOpenBCover b G := by
  refine ⟨hG.1, fun B hB ↦ ?_⟩
  obtain ⟨U, hUG, _, hδ, hthick⟩ := hG.2 B hB
  exact ⟨U, hUG, (Metric.self_subset_thickening hδ B).trans hthick⟩

/-- Strong `\mathcal{B}`-Lindelöf degree `L^s(X, \mathcal{B})`, floored at `ℵ₀`. -/
def strongBornologyLindelof (X : Type u) [PseudoMetricSpace X] (b : Bornology X) :
    Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {κ : Cardinal.{u} |
    ∀ G : Set (Set X), IsStrongOpenBCover b G →
      ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsStrongOpenBCover b G₀})

theorem strongBornologyLindelof_def (X : Type u) [PseudoMetricSpace X] (b : Bornology X) :
    strongBornologyLindelof X b =
      max Cardinal.aleph0 (sInf {κ : Cardinal.{u} |
        ∀ G : Set (Set X), IsStrongOpenBCover b G →
          ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsStrongOpenBCover b G₀}) := by rfl
theorem strongBornologyLindelof_eq_aleph0_add (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    strongBornologyLindelof X b =
      Cardinal.aleph0 + sInf {κ : Cardinal.{u} |
        ∀ G : Set (Set X), IsStrongOpenBCover b G →
          ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsStrongOpenBCover b G₀} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_strongBornologyLindelof (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) : Cardinal.aleph0 ≤ strongBornologyLindelof X b := by exact le_max_left _ _

private lemma nonempty_strongBornologyLindelof_set (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    ∃ κ : Cardinal.{u}, ∀ G : Set (Set X), IsStrongOpenBCover b G →
      ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsStrongOpenBCover b G₀ :=
  ⟨#(Set X), fun G hG ↦ ⟨G, Subset.rfl, Cardinal.mk_set_le G, hG⟩⟩

/-- Every strong open `b`-cover admits a strong open `b`-subcover of cardinality at most
`strongBornologyLindelof X b`. -/
theorem exists_subcover_of_isStrongOpenBCover {X : Type u} [PseudoMetricSpace X]
    {b : Bornology X} {G : Set (Set X)} (hG : IsStrongOpenBCover b G) :
    ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ strongBornologyLindelof X b ∧ IsStrongOpenBCover b G₀ := by
  exact exists_of_max_aleph0_sInf (nonempty_strongBornologyLindelof_set X b)
    (fun _ _ h₁ hle G' hG' ↦
      let ⟨G₀, hsub, hcard, hcov⟩ := h₁ G' hG'; ⟨G₀, hsub, hcard.trans hle, hcov⟩) G hG

/-- Threshold characterization of `strongBornologyLindelof`. -/
theorem strongBornologyLindelof_le_iff {X : Type u} [PseudoMetricSpace X] {b : Bornology X}
    {κ : Cardinal.{u}} :
    strongBornologyLindelof X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∀ G : Set (Set X), IsStrongOpenBCover b G →
        ∃ G₀ : Set (Set X), G₀ ⊆ G ∧ #G₀ ≤ κ ∧ IsStrongOpenBCover b G₀ := by
  exact max_aleph0_sInf_le_iff (nonempty_strongBornologyLindelof_set X b) fun _ _ h₁ hle G' hG' ↦
    let ⟨G₀, hsub, hcard, hcov⟩ := h₁ G' hG'; ⟨G₀, hsub, hcard.trans hle, hcov⟩

/-- For any bornology `b` on a pseudometric space `X`,
`L^s(X, \mathcal{B}) ≤ L(X, \mathcal{B})`. -/
theorem strongBornologyLindelof_le_bornologyLindelof (X : Type u) [PseudoMetricSpace X]
    (b : Bornology X) :
    strongBornologyLindelof X b ≤ bornologyLindelof X b := by
  classical
  rw [strongBornologyLindelof_le_iff]
  refine ⟨aleph0_le_bornologyLindelof X b, fun G hG ↦ ?_⟩
  let W : Set X → ℕ → Set X := fun U k ↦
    if U = Set.univ then Set.univ else {x : X | 1 / ((k : ℝ) + 1) < Metric.infDist x Uᶜ}
  have hW_open : ∀ (U : Set X) (k : ℕ), IsOpen (W U k) := fun U k ↦ by
    dsimp only [W]; split_ifs
    · exact isOpen_univ
    · exact isOpen_Ioi.preimage (Metric.continuous_infDist_pt Uᶜ)
  have hW_sub : ∀ {B U : Set X} {δ : ℝ}, 0 < δ → Metric.thickening δ B ⊆ U →
      ∃ k : ℕ, B ⊆ W U k := by
    intro B U δ hδ hthick
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun x hxB ↦ ?_⟩
    dsimp only [W]; split_ifs with hU
    · trivial
    · refine hk.trans_le ((Metric.le_infDist (Set.nonempty_compl.mpr hU)).mpr fun y hyUc ↦ ?_)
      by_contra! hlt; rw [dist_comm] at hlt
      exact hyUc (hthick (Metric.mem_thickening_iff.mpr ⟨x, hxB, hlt⟩))
  have hW_thick : ∀ {B U : Set X} {k : ℕ}, B ⊆ W U k →
      Metric.thickening (1 / (2 * ((k : ℝ) + 1))) B ⊆ U := by
    intro B U k hBW
    dsimp only [W] at hBW; split_ifs at hBW with hU
    · rw [hU]; exact Set.subset_univ _
    · intro y hy
      obtain ⟨x, hxB, hxy⟩ := Metric.mem_thickening_iff.mp hy
      have hxW : 1 / ((k : ℝ) + 1) < Metric.infDist x Uᶜ := hBW hxB
      by_contra hyU
      have hle : Metric.infDist x Uᶜ ≤ dist x y := Metric.infDist_le_dist_of_mem hyU
      rw [dist_comm] at hxy
      have hhalf : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) :=
        one_div_lt_one_div_of_lt (by positivity) (by linarith)
      linarith
  let ℋ : Set (Set X) := Set.range fun p : ↥G × ℕ ↦ W p.1.1 p.2
  have hℋ : IsOpenBCover b ℋ := ⟨by rintro _ ⟨p, rfl⟩; exact hW_open p.1.1 p.2, fun B hB ↦ by
    obtain ⟨U, hUG, δ, hδ, hthick⟩ := hG.2 B hB
    obtain ⟨k, hk⟩ := hW_sub hδ hthick
    exact ⟨W U k, ⟨(⟨U, hUG⟩, k), rfl⟩, hk⟩⟩
  obtain ⟨ℋ₀, hℋ₀_sub, hℋ₀_card, hℋ₀_cov⟩ := exists_subcover_of_isOpenBCover hℋ
  choose pick hpick using fun V : ℋ₀ ↦ hℋ₀_sub V.2
  let G₀ : Set (Set X) := Set.range fun V : ℋ₀ ↦ (pick V).1.1
  have hG₀_sub : G₀ ⊆ G := by rintro _ ⟨V, rfl⟩; exact (pick V).1.2
  refine ⟨G₀, hG₀_sub, Cardinal.mk_range_le.trans hℋ₀_card, fun U hU ↦ hG.1 U (hG₀_sub hU),
    fun B hB ↦ ?_⟩
  obtain ⟨V, hVℋ₀, hBV⟩ := hℋ₀_cov.2 B hB
  let V' : ℋ₀ := ⟨V, hVℋ₀⟩
  have hBW : B ⊆ W (pick V').1.1 (pick V').2 := by
    have hp : W (pick V').1.1 (pick V').2 = V := hpick V'
    rwa [hp]
  exact ⟨(pick V').1.1, ⟨V', rfl⟩, 1 / (2 * (((pick V').2 : ℝ) + 1)), by positivity,
    hW_thick hBW⟩

/-- For any bornology `b` on a topological space `X`, `L(X, \mathcal{B}) ≤ w_X(\mathcal{B})`. -/
theorem bornologyLindelof_le_bornologyWeight (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    bornologyLindelof X b ≤ bornologyWeight X b := by
  obtain ⟨B₀, hB₀, hcard⟩ := exists_isBase_card_le_bornologyWeight X b
  rw [bornologyLindelof_le_iff]
  refine ⟨aleph0_le_bornologyWeight X b, fun G hG ↦ ?_⟩
  choose U hUG hBU using fun B : B₀ ↦ hG.2 B.1 (@IsBase.isBounded X b B₀ hB₀ B.1 B.2)
  let G₀ : Set (Set X) := Set.range U
  have hG₀_sub : G₀ ⊆ G := by rintro _ ⟨B, rfl⟩; exact hUG B
  refine ⟨G₀, hG₀_sub, Cardinal.mk_range_le.trans hcard, fun V hV ↦ hG.1 V (hG₀_sub hV),
    fun s hs ↦ ?_⟩
  obtain ⟨B, hBB₀, hsB⟩ := (@IsBase.exists_subset X b B₀ hB₀) hs
  exact ⟨U ⟨B, hBB₀⟩, ⟨⟨B, hBB₀⟩, rfl⟩, hsB.trans (hBU ⟨B, hBB₀⟩)⟩

/-- If `w_X(\mathcal{B}) = ℵ₀`, then `L(X, \mathcal{B}) = ℵ₀`. -/
theorem bornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0 {X : Type u}
    [TopologicalSpace X] {b : Bornology X} (h : bornologyWeight X b = Cardinal.aleph0) :
    bornologyLindelof X b = Cardinal.aleph0 :=
  le_antisymm ((bornologyLindelof_le_bornologyWeight X b).trans_eq h)
    (aleph0_le_bornologyLindelof X b)

/-- If `w_X(\mathcal{B}) = ℵ₀`, then `L^s(X, \mathcal{B}) = ℵ₀`. -/
theorem strongBornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0 {X : Type u}
    [PseudoMetricSpace X] {b : Bornology X} (h : bornologyWeight X b = Cardinal.aleph0) :
    strongBornologyLindelof X b = Cardinal.aleph0 :=
  le_antisymm
    ((strongBornologyLindelof_le_bornologyLindelof X b).trans_eq
      (bornologyLindelof_eq_aleph0_of_bornologyWeight_eq_aleph0 h))
    (aleph0_le_strongBornologyLindelof X b)

end BornologyLindelof

/-! ### `\mathcal{B}`-Networks and `\mathcal{B}`-Network Weight -/

section BornologyNetwork
open Bornology

/-- A family `Λ` of nonempty subsets of `X` is a `b`-network on `X` if for every nonempty
`b`-bounded subset `B ⊆ X` and every open `U ⊆ X` with `closure B ⊆ U`, there exists `C ∈ Λ`
with `closure B ⊆ C` and `C ⊆ U`. -/
def IsBornologyNetwork {X : Type u} [TopologicalSpace X] (b : Bornology X) (Λ : Set (Set X)) :
    Prop :=
  (∀ C ∈ Λ, C.Nonempty) ∧
    ∀ B : Set X, B.Nonempty → @IsBounded X b B →
      ∀ U : Set X, IsOpen U → closure B ⊆ U → ∃ C ∈ Λ, closure B ⊆ C ∧ C ⊆ U

theorem isBornologyNetwork_def {X : Type u} [TopologicalSpace X] (b : Bornology X)
    (Λ : Set (Set X)) :
    IsBornologyNetwork b Λ =
      ((∀ C ∈ Λ, C.Nonempty) ∧
        ∀ B : Set X, B.Nonempty → @IsBounded X b B →
          ∀ U : Set X, IsOpen U → closure B ⊆ U → ∃ C ∈ Λ, closure B ⊆ C ∧ C ⊆ U) := by rfl
@[simp] theorem isBornologyNetwork_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {Λ : Set (Set X)} :
    IsBornologyNetwork b Λ ↔
      (∀ C ∈ Λ, C.Nonempty) ∧
        ∀ B : Set X, B.Nonempty → @IsBounded X b B →
          ∀ U : Set X, IsOpen U → closure B ⊆ U → ∃ C ∈ Λ, closure B ⊆ C ∧ C ⊆ U := by rfl

/-- `\mathcal{B}`-network weight `nw(X, \mathcal{B})`, floored at `ℵ₀`. -/
def bornologyNetworkWeight (X : Type u) [TopologicalSpace X] (b : Bornology X) : Cardinal.{u} :=
  max Cardinal.aleph0 (sInf {#Λ | (Λ : Set (Set X)) (_ : IsBornologyNetwork b Λ)})

theorem bornologyNetworkWeight_def (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    bornologyNetworkWeight X b =
      max Cardinal.aleph0 (sInf {#Λ | (Λ : Set (Set X)) (_ : IsBornologyNetwork b Λ)}) := by rfl
theorem bornologyNetworkWeight_eq_aleph0_add (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    bornologyNetworkWeight X b =
      Cardinal.aleph0 + sInf {#Λ | (Λ : Set (Set X)) (_ : IsBornologyNetwork b Λ)} := by
  exact max_aleph0_eq_aleph0_add _
@[simp] theorem aleph0_le_bornologyNetworkWeight (X : Type u) [TopologicalSpace X]
    (b : Bornology X) : Cardinal.aleph0 ≤ bornologyNetworkWeight X b := by exact le_max_left _ _

private lemma isBornologyNetwork_setOf_nonempty {X : Type u} [TopologicalSpace X]
    (b : Bornology X) : IsBornologyNetwork b {C : Set X | C.Nonempty} :=
  ⟨fun _ hC ↦ hC, fun B hB_ne _ _ _ hBU ↦ ⟨closure B, hB_ne.mono subset_closure, Subset.rfl, hBU⟩⟩

/-- Any `b`-network `Λ` bounds `bornologyNetworkWeight X b` up to `ℵ₀`. -/
theorem bornologyNetworkWeight_le_of_isBornologyNetwork {X : Type u} [TopologicalSpace X]
    {b : Bornology X} {Λ : Set (Set X)} (hΛ : IsBornologyNetwork b Λ) :
    bornologyNetworkWeight X b ≤ max Cardinal.aleph0 #Λ := by exact max_aleph0_sInf_card_le hΛ

/-- Attainment of a `b`-network of cardinality at most `bornologyNetworkWeight X b`. -/
theorem exists_isBornologyNetwork_card_le (X : Type u) [TopologicalSpace X] (b : Bornology X) :
    ∃ Λ : Set (Set X), IsBornologyNetwork b Λ ∧ #Λ ≤ bornologyNetworkWeight X b := by
  exact exists_card_le_max_aleph0_sInf
    ⟨{C : Set X | C.Nonempty}, isBornologyNetwork_setOf_nonempty b⟩

/-- Threshold characterization of `bornologyNetworkWeight`. -/
theorem bornologyNetworkWeight_le_iff {X : Type u} [TopologicalSpace X] {b : Bornology X}
    {κ : Cardinal.{u}} :
    bornologyNetworkWeight X b ≤ κ ↔
      Cardinal.aleph0 ≤ κ ∧ ∃ Λ : Set (Set X), IsBornologyNetwork b Λ ∧ #Λ ≤ κ := by
  exact max_aleph0_sInf_card_le_iff
    ⟨{C : Set X | C.Nonempty}, isBornologyNetwork_setOf_nonempty b⟩

/-- Monotonicity of `bornologyNetworkWeight` with respect to bornology inclusion (`b₁ ≤ b₂`). -/
theorem bornologyNetworkWeight_mono {X : Type u} [TopologicalSpace X] {b₁ b₂ : Bornology X}
    (h : b₁ ≤ b₂) : bornologyNetworkWeight X b₁ ≤ bornologyNetworkWeight X b₂ := by
  obtain ⟨Λ, hΛ, hcard⟩ := exists_isBornologyNetwork_card_le X b₂
  exact (bornologyNetworkWeight_le_of_isBornologyNetwork
    ⟨hΛ.1, fun B hB_ne hB ↦ hΛ.2 B hB_ne (hB.mono h)⟩).trans
    (max_le (aleph0_le_bornologyNetworkWeight X b₂) hcard)

end BornologyNetwork

end Papers.arxiv_2202_02023

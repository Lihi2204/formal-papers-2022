module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anthony Oyem, Temitope Gbolahan Jaiyeola,
   "Parastrophes and Cosets of Soft Quasigroups", arXiv:2207.06582,
   https://arxiv.org/abs/2207.06582. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Loop.Parastrophe
public import PaperLib.Topology.SoftTopology.Basic

/-!
# Soft Quasigroups, Parastrophes, Cosets, and Normality: Core Definitions

Core definitions and foundational API for parameterized soft sets over a universe `Q` with
parameter domain `A ⊆ E`, soft set operations (inclusion, equality, restricted intersection,
extended intersection, extended union), soft groupoids, soft quasigroups, soft loops, soft groups,
soft subquasigroups, the five parastrophes of a soft quasigroup, distributive, idempotent, and
flexible soft quasigroups, left and right coset soft sets and families, soft quasigroup
isomorphism, and normal soft quasigroups.

## Main declarations

- `Papers.arxiv_2207_06582.ParamSoftSet`:
  parameterized soft set `(F, A)` over `Q` with parameter subset `A ⊆ E`.
- `Papers.arxiv_2207_06582.ParamSoftSet.IsNonNull`:
  non-nullity condition `∀ a ∈ A, (F a).Nonempty` (`F : A → 2^Q \ {∅}`).
- `Papers.arxiv_2207_06582.ParamSoftSet.IsSoftSubset`,
  `Papers.arxiv_2207_06582.ParamSoftSet.IsSoftEqual`,
  `Papers.arxiv_2207_06582.ParamSoftSet.restrictedInter`,
  `Papers.arxiv_2207_06582.ParamSoftSet.extendedInter`,
  `Papers.arxiv_2207_06582.ParamSoftSet.extendedUnion`:
  soft subset, soft equality, and soft set operations.
- `Papers.arxiv_2207_06582.IsSoftGroupoid`,
  `Papers.arxiv_2207_06582.IsSoftQuasigroup`,
  `Papers.arxiv_2207_06582.IsSoftLoop`,
  `Papers.arxiv_2207_06582.IsSoftGroup`,
  `Papers.arxiv_2207_06582.IsSoftSubquasigroup`:
  soft algebraic structures over groupoids, quasigroups, loops, and groups.
- `Papers.arxiv_2207_06582.parastropheLdiv`,
  `Papers.arxiv_2207_06582.parastropheRdiv`,
  `Papers.arxiv_2207_06582.parastropheOp`,
  `Papers.arxiv_2207_06582.parastropheOpRdiv`,
  `Papers.arxiv_2207_06582.parastropheOpLdiv`:
  the five parastrophes of a parameterized soft set over a quasigroup.
- `Papers.arxiv_2207_06582.IsDistributiveSoftQuasigroup`,
  `Papers.arxiv_2207_06582.IsIdempotentSoftQuasigroup`,
  `Papers.arxiv_2207_06582.IsFlexibleSoftQuasigroup`,
  `Papers.arxiv_2207_06582.leftCosetSoftSet`,
  `Papers.arxiv_2207_06582.rightCosetSoftSet`,
  `Papers.arxiv_2207_06582.leftCosetFamily`,
  `Papers.arxiv_2207_06582.rightCosetFamily`,
  `Papers.arxiv_2207_06582.IsSoftQuasigroupIso`,
  `Papers.arxiv_2207_06582.IsSoftQuasigroupFamilyIso`,
  `Papers.arxiv_2207_06582.IsLeftNuclearSoftQuasigroup`,
  `Papers.arxiv_2207_06582.IsRightNuclearSoftQuasigroup`,
  `Papers.arxiv_2207_06582.IsNormalSoftQuasigroup`:
  distributive, idempotent, flexible, coset, isomorphic, nuclear, and normal soft quasigroups.

## Source correspondence

`main.tex` (`arXiv:2207.06582`, submitted 2022-07-13):
- Section 2.2, Definitions (lines 371–413): `ParamSoftSet`, `ParamSoftSet.IsNonNull`,
  `ParamSoftSet.IsSoftSubset`, `ParamSoftSet.IsSoftEqual`, `ParamSoftSet.restrictedInter`,
  `ParamSoftSet.extendedInter`, `ParamSoftSet.extendedUnion`.
- Section 3.1, Definition `\label{softqg}` (lines 417–420): `IsSoftGroupoid`, `IsSoftQuasigroup`,
  `IsSoftLoop`, `IsSoftGroup`.
- Section 3.1, Definition (lines 480–491): `IsSoftSubquasigroup`.
- Section 3.2, Definition (lines 501–504): `parastropheLdiv`, `parastropheRdiv`, `parastropheOp`,
  `parastropheOpRdiv`, `parastropheOpLdiv`.
- Section 3.2, Definition (lines 717–720): `IsDistributiveSoftQuasigroup`.
- Section 3.2, Definition (lines 745–751): `leftCosetSoftSet`, `rightCosetSoftSet`,
  `leftCosetFamily`, `rightCosetFamily`.
- Section 3.2, Definitions (lines 760–765): `IsSoftQuasigroupIso`, `IsNormalSoftQuasigroup`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for compiled source discrepancies in
later sections.
-/

@[expose] public section

namespace Papers.arxiv_2207_06582

/-! ### Parameterized Soft Sets and Operations -/

/-- A parameterized soft set `(F, A)` over a universe `Q` with parameter set `E` consists of a
soft set `toSoftSet : SoftSet Q E` together with an active parameter subset `params : Set E`. -/
@[ext] structure ParamSoftSet (Q E : Type*) where
  /-- Underlying soft set over `Q` indexed by `E`. -/
  toSoftSet : SoftSet Q E
  /-- Active subset of parameters `A ⊆ E`. -/
  params : Set E

namespace ParamSoftSet

section Basic

variable {Q E : Type*}

/-- Evaluate a parameterized soft set `(F, A)` at a parameter `a : E`. -/
instance instCoeFun : CoeFun (ParamSoftSet Q E) (fun _ ↦ E → Set Q) :=
  ⟨fun F a ↦ F.toSoftSet a⟩

@[simp]
theorem coe_mk (toSoftSet : SoftSet Q E) (params : Set E) (a : E) :
    (⟨toSoftSet, params⟩ : ParamSoftSet Q E) a = toSoftSet a := rfl

/-- A parameterized soft set `(F, A)` is *non-null* (a soft set in the sense of Molodtsov) if
`F(a)` is nonempty for every active parameter `a ∈ A`. -/
def IsNonNull (F : ParamSoftSet Q E) : Prop :=
  ∀ a ∈ F.params, (F a).Nonempty

@[simp, grind =]
theorem isNonNull_iff {F : ParamSoftSet Q E} :
    IsNonNull F ↔ ∀ a ∈ F.params, (F a).Nonempty := Iff.rfl

/-- Soft subset relation `(H, B) ⊆ (F, A)`: `B ⊆ A` and `H(x) ⊆ F(x)` for all `x ∈ B`. -/
def IsSoftSubset (H F : ParamSoftSet Q E) : Prop :=
  H.params ⊆ F.params ∧ ∀ a ∈ H.params, H a ⊆ F a

@[simp, grind =]
theorem isSoftSubset_iff {H F : ParamSoftSet Q E} :
    IsSoftSubset H F ↔ H.params ⊆ F.params ∧ ∀ a ∈ H.params, H a ⊆ F a := Iff.rfl

/-- Soft equality `(F, A) = (H, B)`: mutual soft inclusion `(F, A) ⊆ (H, B)` and
`(H, B) ⊆ (F, A)`. -/
def IsSoftEqual (F H : ParamSoftSet Q E) : Prop :=
  IsSoftSubset F H ∧ IsSoftSubset H F

@[simp, grind =]
theorem isSoftEqual_iff {F H : ParamSoftSet Q E} :
    IsSoftEqual F H ↔ IsSoftSubset F H ∧ IsSoftSubset H F := Iff.rfl

/-- Two parameterized soft sets are soft equal if and only if they have the same parameter set and
agree on every active parameter. -/
theorem isSoftEqual_iff_params_and_eq {F H : ParamSoftSet Q E} :
    IsSoftEqual F H ↔ F.params = H.params ∧ ∀ a ∈ F.params, F a = H a := by
  constructor
  · rintro ⟨⟨hFH, hsub1⟩, ⟨hHF, hsub2⟩⟩
    have hpar : F.params = H.params := Set.Subset.antisymm hFH hHF
    refine ⟨hpar, fun a ha ↦ Set.Subset.antisymm (hsub1 a ha) (hsub2 a (hpar ▸ ha))⟩
  · rintro ⟨hpar, heq⟩
    refine ⟨⟨hpar.subset, fun a ha ↦ (heq a ha).subset⟩,
      ⟨hpar.symm.subset, fun a ha ↦ (heq a (hpar ▸ ha)).symm.subset⟩⟩

/-- Restricted intersection `(F, A) ∩_R (G, B)` on `A ∩ B`, defined parameterwise by
`F(c) ∩ G(c)`. -/
def restrictedInter (F G : ParamSoftSet Q E) : ParamSoftSet Q E where
  toSoftSet := F.toSoftSet ∩ G.toSoftSet
  params := F.params ∩ G.params

@[simp]
theorem restrictedInter_params (F G : ParamSoftSet Q E) :
    (restrictedInter F G).params = F.params ∩ G.params := rfl

@[simp]
theorem restrictedInter_apply (F G : ParamSoftSet Q E) (c : E) :
    restrictedInter F G c = F c ∩ G c := rfl

/-- Extended intersection of `(F, A)` and `(G, B)` on `A ∪ B`, taking `F(x)` on `A \ B`, `G(x)` on
`B \ A`, and `F(x) ∩ G(x)` on `A ∩ B`. -/
noncomputable def extendedInter (F G : ParamSoftSet Q E) : ParamSoftSet Q E where
  toSoftSet := ⟨fun x ↦
    @ite _ (x ∈ F.params \ G.params) (Classical.propDecidable _) (F x)
      (@ite _ (x ∈ G.params \ F.params) (Classical.propDecidable _) (G x) (F x ∩ G x))⟩
  params := F.params ∪ G.params

@[simp]
theorem extendedInter_params (F G : ParamSoftSet Q E) :
    (extendedInter F G).params = F.params ∪ G.params := rfl

theorem extendedInter_apply_of_mem_diff_left {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ F.params \ G.params) : extendedInter F G x = F x := by
  classical
  simp only [extendedInter, SoftSet.coe_mk]
  split_ifs
  rfl

theorem extendedInter_apply_of_mem_diff_right {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ G.params \ F.params) : extendedInter F G x = G x := by
  classical
  simp only [extendedInter, SoftSet.coe_mk]
  split_ifs with h1
  · exact absurd h1.1 hx.2
  · rfl

theorem extendedInter_apply_of_mem_inter {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ F.params ∩ G.params) : extendedInter F G x = F x ∩ G x := by
  classical
  simp only [extendedInter, SoftSet.coe_mk]
  split_ifs with h1 h2
  · exact absurd hx.2 h1.2
  · exact absurd hx.1 h2.2
  · rfl

/-- Extended union `(F, A) ∪ (G, B)` on `A ∪ B`, taking `F(x)` on `A \ B`, `G(x)` on `B \ A`, and
`F(x) ∪ G(x)` on `A ∩ B`. -/
noncomputable def extendedUnion (F G : ParamSoftSet Q E) : ParamSoftSet Q E where
  toSoftSet := ⟨fun x ↦
    @ite _ (x ∈ F.params \ G.params) (Classical.propDecidable _) (F x)
      (@ite _ (x ∈ G.params \ F.params) (Classical.propDecidable _) (G x) (F x ∪ G x))⟩
  params := F.params ∪ G.params

@[simp]
theorem extendedUnion_params (F G : ParamSoftSet Q E) :
    (extendedUnion F G).params = F.params ∪ G.params := rfl

theorem extendedUnion_apply_of_mem_diff_left {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ F.params \ G.params) : extendedUnion F G x = F x := by
  classical
  simp only [extendedUnion, SoftSet.coe_mk]
  split_ifs
  rfl

theorem extendedUnion_apply_of_mem_diff_right {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ G.params \ F.params) : extendedUnion F G x = G x := by
  classical
  simp only [extendedUnion, SoftSet.coe_mk]
  split_ifs with h1
  · exact absurd h1.1 hx.2
  · rfl

theorem extendedUnion_apply_of_mem_inter {F G : ParamSoftSet Q E} {x : E}
    (hx : x ∈ F.params ∩ G.params) : extendedUnion F G x = F x ∪ G x := by
  classical
  simp only [extendedUnion, SoftSet.coe_mk]
  split_ifs with h1 h2
  · exact absurd hx.2 h1.2
  · exact absurd hx.1 h2.2
  · rfl

/-- The extended union of two non-null parameterized soft sets is non-null. -/
theorem extendedUnion_isNonNull {F G : ParamSoftSet Q E}
    (hF : F.IsNonNull) (hG : G.IsNonNull) : (extendedUnion F G).IsNonNull := by
  intro x hx
  rw [extendedUnion_params] at hx
  by_cases hxF : x ∈ F.params
  · by_cases hxG : x ∈ G.params
    · rw [extendedUnion_apply_of_mem_inter ⟨hxF, hxG⟩]
      obtain ⟨y, hy⟩ := hF x hxF
      exact ⟨y, Or.inl hy⟩
    · rw [extendedUnion_apply_of_mem_diff_left ⟨hxF, hxG⟩]
      exact hF x hxF
  · have hxG : x ∈ G.params := hx.resolve_left hxF
    rw [extendedUnion_apply_of_mem_diff_right ⟨hxG, hxF⟩]
    exact hG x hxG

end Basic

end ParamSoftSet

/-! ### Soft Groupoids, Soft Quasigroups, Soft Loops, and Soft Groups -/

section SoftAlgebraicStructures

/-- A parameterized soft set `(F, A)` over a magma `(Q, *)` is a *soft groupoid* if `F(a)` is a
subgroupoid of `Q` for every `a ∈ A`. -/
def IsSoftGroupoid (Q : Type*) [Mul Q] {E : Type*} (F : ParamSoftSet Q E) : Prop :=
  ∀ a ∈ F.params, Quasigroup.IsSubgroupoid Q (F a)

/-- A parameterized soft set `(F, A)` over a quasigroup `Q` is a *soft quasigroup* if `F(a)` is a
subquasigroup of `Q` for every `a ∈ A`. -/
def IsSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*} (F : ParamSoftSet Q E) : Prop :=
  ∀ a ∈ F.params, Quasigroup.IsSubquasigroup Q (F a)

/-- A parameterized soft set `(F, A)` over a loop `L` is a *soft loop* if `F(a)` is a subloop of
`L` for every `a ∈ A`. -/
def IsSoftLoop (L : Type*) [Loop L] {E : Type*} (F : ParamSoftSet L E) : Prop :=
  ∀ a ∈ F.params, Loop.IsSubloop (F a)

/-- A parameterized soft set `(F, A)` over a group `G` is a *soft group* if `F(a)` is the
underlying set of a subgroup of `G` for every `a ∈ A`. -/
def IsSoftGroup (G : Type*) [Group G] {E : Type*} (F : ParamSoftSet G E) : Prop :=
  ∀ a ∈ F.params, ∃ K : Subgroup G, (K : Set G) = F a

@[simp, grind =]
theorem isSoftGroupoid_iff {Q : Type*} [Mul Q] {E : Type*} {F : ParamSoftSet Q E} :
    IsSoftGroupoid Q F ↔ ∀ a ∈ F.params, Quasigroup.IsSubgroupoid Q (F a) := Iff.rfl

@[simp, grind =]
theorem isSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*} {F : ParamSoftSet Q E} :
    IsSoftQuasigroup Q F ↔ ∀ a ∈ F.params, Quasigroup.IsSubquasigroup Q (F a) := Iff.rfl

@[simp, grind =]
theorem isSoftLoop_iff {L : Type*} [Loop L] {E : Type*} {F : ParamSoftSet L E} :
    IsSoftLoop L F ↔ ∀ a ∈ F.params, Loop.IsSubloop (F a) := Iff.rfl

@[simp, grind =]
theorem isSoftGroup_iff {G : Type*} [Group G] {E : Type*} {F : ParamSoftSet G E} :
    IsSoftGroup G F ↔ ∀ a ∈ F.params, ∃ K : Subgroup G, (K : Set G) = F a := Iff.rfl

/-- Every soft quasigroup is a soft groupoid. -/
theorem IsSoftQuasigroup.toSoftGroupoid {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsSoftQuasigroup Q F) : IsSoftGroupoid Q F :=
  fun a ha ↦ (hF a ha).toSubgroupoid

/-- Every soft quasigroup is non-null. -/
theorem IsSoftQuasigroup.isNonNull {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} (hF : IsSoftQuasigroup Q F) : F.IsNonNull :=
  fun a ha ↦ (hF a ha).1

/-- Every soft loop is a soft quasigroup. -/
theorem IsSoftLoop.toSoftQuasigroup {L : Type*} [Loop L] {E : Type*}
    {F : ParamSoftSet L E} (hF : IsSoftLoop L F) : IsSoftQuasigroup L F :=
  fun a ha ↦ (Quasigroup.loop_isSubloop_iff.mp (hF a ha)).1

/-- A soft quasigroup `(F, A)` is a *soft subquasigroup* of a soft quasigroup `(G, B)` if `A ⊆ B`
and `F(a) ≤ G(a)` (equivalently `F(a) ⊆ G(a)`) for all `a ∈ A`. -/
def IsSoftSubquasigroup {Q : Type*} [Quasigroup Q] {E : Type*}
    (F G : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ IsSoftQuasigroup Q G ∧ F.IsSoftSubset G

@[simp, grind =]
theorem isSoftSubquasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F G : ParamSoftSet Q E} :
    IsSoftSubquasigroup F G ↔ IsSoftQuasigroup Q F ∧ IsSoftQuasigroup Q G ∧ F.IsSoftSubset G :=
  Iff.rfl

/-- Antisymmetry of soft subquasigroup inclusion: `(F, A) ≤ (G, B)` and `(G, B) ≤ (F, A)` if and
only if `(F, A)` and `(G, B)` are soft quasigroups over `Q` with `(F, A) = (G, B)`. -/
theorem isSoftSubquasigroup_antisymm_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F G : ParamSoftSet Q E} :
    IsSoftSubquasigroup F G ∧ IsSoftSubquasigroup G F ↔
      IsSoftQuasigroup Q F ∧ IsSoftQuasigroup Q G ∧ F.IsSoftEqual G := by
  simp only [isSoftSubquasigroup_iff, ParamSoftSet.isSoftEqual_iff]
  tauto

/-- When `(F, A)` and `(G, B)` are soft quasigroups over `Q`, `F(a) ⊆ G(a)` implies `F(a)` is a
subquasigroup of `G(a)` in the induced quasigroup structure on `G(a)`. -/
theorem isSubquasigroup_subtype_of_subset {Q : Type*} [Quasigroup Q] {H K : Set Q}
    (hH : Quasigroup.IsSubquasigroup Q H) (hK : Quasigroup.IsSubquasigroup Q K) (hHK : H ⊆ K) :
    @Quasigroup.IsSubquasigroup K hK.quasigroup (Subtype.val ⁻¹' H) := by
  let _ := hK.quasigroup
  obtain ⟨x, hx⟩ := hH.1
  refine ⟨⟨⟨x, hHK hx⟩, hx⟩, ?_, ?_, ?_⟩
  · intro a b ha hb
    exact hH.2.1 ha hb
  · intro a b ha hb
    exact hH.2.2.1 ha hb
  · intro a b ha hb
    exact hH.2.2.2 ha hb

end SoftAlgebraicStructures

/-! ### Five Parastrophes of a Soft Quasigroup -/

section SoftParastrophes

variable {Q E : Type*}

/-- First parastrophe `(F, A)_{(Q, \)}` of a parameterized soft set `(F, A)` over `Q`. -/
def parastropheLdiv (F : ParamSoftSet Q E) : ParamSoftSet (Quasigroup.ParastropheLdiv Q) E where
  toSoftSet := ⟨fun a ↦ Quasigroup.ParastropheLdiv.mk '' F a⟩
  params := F.params

/-- Second parastrophe `(F, A)_{(Q, /)}` of a parameterized soft set `(F, A)` over `Q`. -/
def parastropheRdiv (F : ParamSoftSet Q E) : ParamSoftSet (Quasigroup.ParastropheRdiv Q) E where
  toSoftSet := ⟨fun a ↦ Quasigroup.ParastropheRdiv.mk '' F a⟩
  params := F.params

/-- Third parastrophe `(F, A)_{(Q, ⊛)}` of a parameterized soft set `(F, A)` over `Q`. -/
def parastropheOp (F : ParamSoftSet Q E) : ParamSoftSet (Quasigroup.ParastropheOp Q) E where
  toSoftSet := ⟨fun a ↦ Quasigroup.ParastropheOp.mk '' F a⟩
  params := F.params

/-- Fourth parastrophe `(F, A)_{(Q, //)}` of a parameterized soft set `(F, A)` over `Q`. -/
def parastropheOpRdiv (F : ParamSoftSet Q E) :
    ParamSoftSet (Quasigroup.ParastropheOpRdiv Q) E where
  toSoftSet := ⟨fun a ↦ Quasigroup.ParastropheOpRdiv.mk '' F a⟩
  params := F.params

/-- Fifth parastrophe `(F, A)_{(Q, \\)}` of a parameterized soft set `(F, A)` over `Q`. -/
def parastropheOpLdiv (F : ParamSoftSet Q E) :
    ParamSoftSet (Quasigroup.ParastropheOpLdiv Q) E where
  toSoftSet := ⟨fun a ↦ Quasigroup.ParastropheOpLdiv.mk '' F a⟩
  params := F.params

@[simp] theorem parastropheLdiv_params (F : ParamSoftSet Q E) :
    (parastropheLdiv F).params = F.params := rfl
@[simp] theorem parastropheRdiv_params (F : ParamSoftSet Q E) :
    (parastropheRdiv F).params = F.params := rfl
@[simp] theorem parastropheOp_params (F : ParamSoftSet Q E) :
    (parastropheOp F).params = F.params := rfl
@[simp] theorem parastropheOpRdiv_params (F : ParamSoftSet Q E) :
    (parastropheOpRdiv F).params = F.params := rfl
@[simp] theorem parastropheOpLdiv_params (F : ParamSoftSet Q E) :
    (parastropheOpLdiv F).params = F.params := rfl

@[simp] theorem parastropheLdiv_apply (F : ParamSoftSet Q E) (a : E) :
    parastropheLdiv F a = Quasigroup.ParastropheLdiv.mk '' F a := rfl
@[simp] theorem parastropheRdiv_apply (F : ParamSoftSet Q E) (a : E) :
    parastropheRdiv F a = Quasigroup.ParastropheRdiv.mk '' F a := rfl
@[simp] theorem parastropheOp_apply (F : ParamSoftSet Q E) (a : E) :
    parastropheOp F a = Quasigroup.ParastropheOp.mk '' F a := rfl
@[simp] theorem parastropheOpRdiv_apply (F : ParamSoftSet Q E) (a : E) :
    parastropheOpRdiv F a = Quasigroup.ParastropheOpRdiv.mk '' F a := rfl
@[simp] theorem parastropheOpLdiv_apply (F : ParamSoftSet Q E) (a : E) :
    parastropheOpLdiv F a = Quasigroup.ParastropheOpLdiv.mk '' F a := rfl

end SoftParastrophes

/-! ### Distributive, Idempotent, Flexible, Coset, Isomorphic, and Normal Soft Quasigroups -/

section DistributiveAndCosets

/-- A parameterized soft set `(F, A)_Q` is a *distributive soft quasigroup* if `Q` is a
distributive quasigroup and `(F, A)_Q` is a soft quasigroup over `Q`. -/
def IsDistributiveSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  Quasigroup.IsDistributive Q ∧ IsSoftQuasigroup Q F

/-- A parameterized soft set `(F, A)_Q` is an *idempotent soft quasigroup* if `(F, A)_Q` is a soft
quasigroup and `Q` (hence every subquasigroup `F(a)`) is idempotent (`x * x = x`). -/
def IsIdempotentSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ ∀ x : Q, x * x = x

/-- A parameterized soft set `(F, A)_Q` is a *flexible soft quasigroup* if `(F, A)_Q` is a soft
quasigroup and `Q` (hence every subquasigroup `F(a)`) is flexible (`x * (y * x) = (x * y) * x`). -/
def IsFlexibleSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ ∀ x y : Q, x * (y * x) = (x * y) * x

@[simp, grind =]
theorem isDistributiveSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsDistributiveSoftQuasigroup Q F ↔ Quasigroup.IsDistributive Q ∧ IsSoftQuasigroup Q F :=
  Iff.rfl

@[simp, grind =]
theorem isIdempotentSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsIdempotentSoftQuasigroup Q F ↔ IsSoftQuasigroup Q F ∧ ∀ x : Q, x * x = x :=
  Iff.rfl

@[simp, grind =]
theorem isFlexibleSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsFlexibleSoftQuasigroup Q F ↔ IsSoftQuasigroup Q F ∧ ∀ x y : Q, x * (y * x) = (x * y) * x :=
  Iff.rfl

/-- A soft quasigroup `(F, A)_Q` is a *left nuclear soft quasigroup* if some active component
`F(a)` equals the left nucleus `N_λ(Q)` of `Q`. -/
def IsLeftNuclearSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ ∃ a ∈ F.params, F a = Quasigroup.leftNucleus Q

@[simp, grind =]
theorem isLeftNuclearSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsLeftNuclearSoftQuasigroup Q F ↔
      IsSoftQuasigroup Q F ∧ ∃ a ∈ F.params, F a = Quasigroup.leftNucleus Q :=
  Iff.rfl

/-- A soft quasigroup `(F, A)_Q` is a *right nuclear soft quasigroup* if some active component
`F(a)` equals the right nucleus `N_ρ(Q)` of `Q`. -/
def IsRightNuclearSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ ∃ a ∈ F.params, F a = Quasigroup.rightNucleus Q

@[simp, grind =]
theorem isRightNuclearSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsRightNuclearSoftQuasigroup Q F ↔
      IsSoftQuasigroup Q F ∧ ∃ a ∈ F.params, F a = Quasigroup.rightNucleus Q :=
  Iff.rfl

/-- The `x`-left coset soft set `(_x F^λ, A)` of `(F, A)_Q`, sending `a ↦ x * F(a)`. -/
def leftCosetSoftSet {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) : ParamSoftSet Q E where
  toSoftSet := ⟨fun a ↦ Quasigroup.leftCoset x (F a)⟩
  params := F.params

/-- The `x`-right coset soft set `(F_x^ρ, A)` of `(F, A)_Q`, sending `a ↦ F(a) * x`. -/
def rightCosetSoftSet {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) : ParamSoftSet Q E where
  toSoftSet := ⟨fun a ↦ Quasigroup.rightCoset (F a) x⟩
  params := F.params

/-- The left coset family `(F_Q^λ, A) = {(_x F^λ, A)_Q}_{x ∈ Q}` of `(F, A)_Q`. -/
def leftCosetFamily {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) : Q → ParamSoftSet Q E :=
  fun x ↦ leftCosetSoftSet F x

/-- The right coset family `(F_Q^ρ, A) = {(F_x^ρ, A)_Q}_{x ∈ Q}` of `(F, A)_Q`. -/
def rightCosetFamily {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) : Q → ParamSoftSet Q E :=
  fun x ↦ rightCosetSoftSet F x

@[simp] theorem leftCosetSoftSet_params {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) :
    (leftCosetSoftSet F x).params = F.params := rfl
@[simp] theorem rightCosetSoftSet_params {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) :
    (rightCosetSoftSet F x).params = F.params := rfl
@[simp] theorem leftCosetSoftSet_apply {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q)
    (a : E) : leftCosetSoftSet F x a = Quasigroup.leftCoset x (F a) := rfl
@[simp] theorem rightCosetSoftSet_apply {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q)
    (a : E) : rightCosetSoftSet F x a = Quasigroup.rightCoset (F a) x := rfl
@[simp] theorem leftCosetFamily_apply {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) :
    leftCosetFamily F x = leftCosetSoftSet F x := rfl
@[simp] theorem rightCosetFamily_apply {Q E : Type*} [Mul Q] (F : ParamSoftSet Q E) (x : Q) :
    rightCosetFamily F x = rightCosetSoftSet F x := rfl

/-- Two subquasigroups `H` and `K` of `Q` are isomorphic as quasigroups. -/
def IsSubquasigroupIso (Q : Type*) [Quasigroup Q] (H K : Set Q) : Prop :=
  ∃ (hH : Quasigroup.IsSubquasigroup Q H) (hK : Quasigroup.IsSubquasigroup Q K),
    Nonempty (@MulEquiv H K (@Quasigroup.toMul H hH.quasigroup)
      (@Quasigroup.toMul K hK.quasigroup))

/-- Two parameterized soft quasigroups `(F, A)_Q` and `(G, B)_Q` are isomorphic
(`(F, A)_Q ≅ (G, B)_Q`) if `A = B` and `F(a) ≅ G(a)` as quasigroups for every `a ∈ A`. -/
def IsSoftQuasigroupIso (Q : Type*) [Quasigroup Q] {E : Type*}
    (F G : ParamSoftSet Q E) : Prop :=
  F.params = G.params ∧ ∀ a ∈ F.params, IsSubquasigroupIso Q (F a) (G a)

@[simp, grind =]
theorem isSoftQuasigroupIso_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F G : ParamSoftSet Q E} :
    IsSoftQuasigroupIso Q F G ↔
      F.params = G.params ∧ ∀ a ∈ F.params, IsSubquasigroupIso Q (F a) (G a) :=
  Iff.rfl

/-- Two indexed families `ℱ` and `𝒢` of parameterized soft quasigroups over `Q` are isomorphic
(`ℱ ≅ 𝒢`) if there is a bijection `e : ι₁ ≃ ι₂` matching each member `ℱ i` with an isomorphic
member `𝒢 (e i)`. -/
def IsSoftQuasigroupFamilyIso (Q : Type*) [Quasigroup Q] {E ι₁ ι₂ : Type*}
    (ℱ : ι₁ → ParamSoftSet Q E) (𝒢 : ι₂ → ParamSoftSet Q E) : Prop :=
  ∃ e : ι₁ ≃ ι₂, ∀ i : ι₁, IsSoftQuasigroupIso Q (ℱ i) (𝒢 (e i))

@[simp, grind =]
theorem isSoftQuasigroupFamilyIso_iff {Q : Type*} [Quasigroup Q] {E ι₁ ι₂ : Type*}
    {ℱ : ι₁ → ParamSoftSet Q E} {𝒢 : ι₂ → ParamSoftSet Q E} :
    IsSoftQuasigroupFamilyIso Q ℱ 𝒢 ↔
      ∃ e : ι₁ ≃ ι₂, ∀ i : ι₁, IsSoftQuasigroupIso Q (ℱ i) (𝒢 (e i)) :=
  Iff.rfl

/-- Symmetry of `IsSubquasigroupIso`. -/
theorem IsSubquasigroupIso.symm {Q : Type*} [Quasigroup Q] {H K : Set Q}
    (h : IsSubquasigroupIso Q H K) : IsSubquasigroupIso Q K H := by
  obtain ⟨hH, hK, ⟨e⟩⟩ := h
  exact ⟨hK, hH, ⟨@MulEquiv.symm H K (@Quasigroup.toMul H hH.quasigroup)
    (@Quasigroup.toMul K hK.quasigroup) e⟩⟩

/-- Transitivity of `IsSubquasigroupIso`. -/
theorem IsSubquasigroupIso.trans {Q : Type*} [Quasigroup Q] {H K L : Set Q}
    (h1 : IsSubquasigroupIso Q H K) (h2 : IsSubquasigroupIso Q K L) :
    IsSubquasigroupIso Q H L := by
  obtain ⟨hH, hK1, ⟨e1⟩⟩ := h1
  obtain ⟨hK2, hL, ⟨e2⟩⟩ := h2
  cases Subsingleton.elim hK1 hK2
  exact ⟨hH, hL, ⟨@MulEquiv.trans H K L (@Quasigroup.toMul H hH.quasigroup)
    (@Quasigroup.toMul K hK1.quasigroup) (@Quasigroup.toMul L hL.quasigroup) e1 e2⟩⟩

/-- Symmetry of `IsSoftQuasigroupIso`. -/
theorem IsSoftQuasigroupIso.symm {Q : Type*} [Quasigroup Q] {E : Type*}
    {F G : ParamSoftSet Q E} (h : IsSoftQuasigroupIso Q F G) : IsSoftQuasigroupIso Q G F :=
  ⟨h.1.symm, fun a ha ↦ (h.2 a (h.1 ▸ ha)).symm⟩

/-- Transitivity of `IsSoftQuasigroupIso`. -/
theorem IsSoftQuasigroupIso.trans {Q : Type*} [Quasigroup Q] {E : Type*}
    {F G H : ParamSoftSet Q E} (h1 : IsSoftQuasigroupIso Q F G)
    (h2 : IsSoftQuasigroupIso Q G H) : IsSoftQuasigroupIso Q F H :=
  ⟨h1.1.trans h2.1, fun a ha ↦ (h1.2 a ha).trans (h2.2 a (h1.1 ▸ ha))⟩

/-- A soft quasigroup `(F, A)_Q` is a *normal soft quasigroup* if `F(a) ◁ Q` is a normal
subquasigroup of `Q` for every `a ∈ A`. -/
def IsNormalSoftQuasigroup (Q : Type*) [Quasigroup Q] {E : Type*}
    (F : ParamSoftSet Q E) : Prop :=
  IsSoftQuasigroup Q F ∧ ∀ a ∈ F.params, Quasigroup.IsNormalSubquasigroup Q (F a)

@[simp, grind =]
theorem isNormalSoftQuasigroup_iff {Q : Type*} [Quasigroup Q] {E : Type*}
    {F : ParamSoftSet Q E} :
    IsNormalSoftQuasigroup Q F ↔
      IsSoftQuasigroup Q F ∧ ∀ a ∈ F.params, Quasigroup.IsNormalSubquasigroup Q (F a) :=
  Iff.rfl

end DistributiveAndCosets

end Papers.arxiv_2207_06582

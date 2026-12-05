module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ellerman, "Follow the Math!: The
   mathematics of quantum mechanics as the mathematics of set partitions linearized to (Hilbert)
   vector spaces", arXiv:2208.00384 (v1), https://arxiv.org/abs/2208.00384v1, DOI:
   https://doi.org/10.1007/s10701-022-00608-3. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Order.Partition.Coarsening
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Partition.Finpartition
public import TauCeti.Order.Partition.Finpartition

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# Set Partitions, Distinctions, and Its-and-Dits Duality

Formalization of the foundational theory of finite set partitions, distinction sets (`ditSet`),
indistinction sets (`inditSet`), inverse-image (kernel) partitions and statistical sufficiency,
refinement order duality, canonical surjections, partition joins and meets, its-and-dits lattice
duality, and concrete partition lattices on `Fin 3` and `Fin 4`.

Recall Mathlib's order convention for `Finpartition (Finset.univ : Finset U)`: `π ≤ σ` means `π`
refines `σ` (corresponding to `σ ≾ π` in the source paper), `⊥` is the discrete partition into
singletons (`1_U`), `⊤` is the indiscrete partition (`0_U` for nonempty `U`), `π ⊓ σ` is the
partition join (`π ∨ σ`), and `partitionMeet π σ` is the partition meet (`π ∧ σ`).

## Main declarations

- `Papers.arxiv_2208_00384.inditSet`, `Papers.arxiv_2208_00384.ditSet`:
  indistinction and distinction sets on `U × U`, block-membership characterizations,
  complementarity identities, and equivalence relation `partitionSetoid`.
- `Papers.arxiv_2208_00384.mem_ditSet_ker_iff`,
  `Papers.arxiv_2208_00384.parts_ker_eq_image`,
  `Papers.arxiv_2208_00384.ker_le_ker_iff_exists_comp`:
  distinction sets and fibers of `Finpartition.ker`, plus sufficiency
  `ker f ≤ ker g ↔ ∃ h, g = h ∘ f`.
- `Papers.arxiv_2208_00384.le_iff_ditSet_subset`, `Papers.arxiv_2208_00384.ditSet_inf`,
  `Papers.arxiv_2208_00384.ditSet_bot`, `Papers.arxiv_2208_00384.ditSet_top`,
  `Papers.arxiv_2208_00384.canonicalSurj`:
  its-and-dits duality identities and the canonical surjection `π.parts → σ.parts` for `π ≤ σ`.
- `Papers.arxiv_2208_00384.partitionMeet`, `Papers.arxiv_2208_00384.IsUnionOfBlocks`,
  `Papers.arxiv_2208_00384.mem_parts_partitionMeet_iff`:
  partition meet as supremum in `Finpartition univ` and its minimal common block-union
  characterization.
- `Papers.arxiv_2208_00384.card_finpartition_fin_three`,
  `Papers.arxiv_2208_00384.card_finpartition_fin_four`,
  `Papers.arxiv_2208_00384.part4_ac_bd_inf_a_bcd`,
  `Papers.arxiv_2208_00384.part4_ac_bd_inf_abc_d`:
  exact partition counts on `Fin 3` (`5`) and `Fin 4` (`15`), and explicit lattice join examples.

## Source correspondence

- `FollowTheMathPaper2.tex` (`arXiv:2208.00384v1`):
  - Section 2 (`\section{Partitions: The logical concept to describe indefiniteness and
    definiteness}`), Tables 1–2, Figure 1: `inditSet`, `ditSet`, `partitionSetoid`,
    `ker_le_ker_iff_exists_comp`, `le_iff_ditSet_subset`, `ditSet_inf`, `ditSet_bot`,
    `ditSet_top`, `canonicalSurj`, `partitionMeet`, `mem_parts_partitionMeet_iff`, and `Fin 3`
    examples.
  - Section 3 (`\section{Intuitive imagery for superposition}`), Figure 4, and Section 5,
    Figure 6: `Fin 4` partition count (`15`) and partition join identities
    `part4_ac_bd_inf_a_bcd` and `part4_ac_bd_inf_abc_d`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2208_00384

/-! ### 1. Distinction sets, indistinction sets, and induced equivalence relations -/

private theorem ofSetoid_decRel_eq {U : Type*} [Fintype U] [DecidableEq U]
    (s : Setoid U) (d₁ d₂ : DecidableRel s.r) :
    @Finpartition.ofSetoid U _ _ s d₁ = @Finpartition.ofSetoid U _ _ s d₂ := by
  cases Subsingleton.elim d₁ d₂
  rfl

section DitAndIndit

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- The indistinction set (`\mathrm{indit}(\pi)`) of a partition `π` of `Finset.univ : Finset U`,
consisting of all ordered pairs `(a, b) ∈ U × U` lying in the same block of `π`. -/
def inditSet (π : Finpartition (univ : Finset U)) : Finset (U × U) :=
  univ.filter fun p ↦ π.part p.1 = π.part p.2

/-- Definitional unfolding of `inditSet`. -/
theorem inditSet_def (π : Finpartition (univ : Finset U)) :
    inditSet π = univ.filter fun p ↦ π.part p.1 = π.part p.2 :=
  rfl

/-- An ordered pair `p : U × U` belongs to `inditSet π` iff `π.part p.1 = π.part p.2`. -/
@[simp, grind =]
theorem mem_inditSet_iff {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∈ inditSet π ↔ π.part p.1 = π.part p.2 := by
  simp only [inditSet_def, mem_filter, mem_univ, true_and]

/-- The distinction set (`\mathrm{dit}(\pi)`) of a partition `π` of `Finset.univ : Finset U`,
consisting of all ordered pairs `(a, b) ∈ U × U` lying in different blocks of `π`. -/
def ditSet (π : Finpartition (univ : Finset U)) : Finset (U × U) :=
  univ.filter fun p ↦ π.part p.1 ≠ π.part p.2

/-- Definitional unfolding of `ditSet`. -/
theorem ditSet_def (π : Finpartition (univ : Finset U)) :
    ditSet π = univ.filter fun p ↦ π.part p.1 ≠ π.part p.2 :=
  rfl

/-- An ordered pair `p : U × U` belongs to `ditSet π` iff `π.part p.1 ≠ π.part p.2`. -/
@[simp, grind =]
theorem mem_ditSet_iff {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∈ ditSet π ↔ π.part p.1 ≠ π.part p.2 := by
  simp only [ditSet_def, mem_filter, mem_univ, true_and]

/-- A pair `p : U × U` belongs to `inditSet π` iff some block `B ∈ π.parts` contains both `p.1`
and `p.2`. -/
theorem mem_inditSet_iff_exists {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∈ inditSet π ↔ ∃ B ∈ π.parts, p.1 ∈ B ∧ p.2 ∈ B := by
  rw [mem_inditSet_iff]
  refine ⟨fun h ↦ ⟨π.part p.1, π.part_mem.2 (mem_univ p.1), π.mem_part (mem_univ p.1), ?_⟩, ?_⟩
  · exact h ▸ π.mem_part (mem_univ p.2)
  · rintro ⟨B, hB, hp1, hp2⟩
    exact (π.part_eq_of_mem hB hp1).trans (π.part_eq_of_mem hB hp2).symm

/-- A pair `p : U × U` belongs to `ditSet π` iff no block `B ∈ π.parts` contains both `p.1` and
`p.2`. -/
theorem mem_ditSet_iff_forall {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∈ ditSet π ↔ ∀ B ∈ π.parts, ¬ (p.1 ∈ B ∧ p.2 ∈ B) := by
  rw [mem_ditSet_iff, ne_eq, ← mem_inditSet_iff, mem_inditSet_iff_exists]
  push Not
  rfl

/-- A pair `p` is outside `ditSet π` iff it belongs to `inditSet π`. -/
theorem notMem_ditSet_iff_mem_inditSet {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∉ ditSet π ↔ p ∈ inditSet π := by
  simp only [mem_ditSet_iff, mem_inditSet_iff, ne_eq, not_not]

/-- A pair `p` is outside `inditSet π` iff it belongs to `ditSet π`. -/
theorem notMem_inditSet_iff_mem_ditSet {π : Finpartition (univ : Finset U)} {p : U × U} :
    p ∉ inditSet π ↔ p ∈ ditSet π := by
  simp only [mem_inditSet_iff, mem_ditSet_iff, ne_eq]

/-- Every self-pair `(a, a)` is an indistinction of `π`. -/
theorem refl_mem_inditSet (π : Finpartition (univ : Finset U)) (a : U) :
    (a, a) ∈ inditSet π :=
  mem_inditSet_iff.2 rfl

/-- No self-pair `(a, a)` is a distinction of `π`. -/
theorem refl_notMem_ditSet (π : Finpartition (univ : Finset U)) (a : U) :
    (a, a) ∉ ditSet π :=
  notMem_ditSet_iff_mem_inditSet.2 (refl_mem_inditSet π a)

/-- `inditSet π` is symmetric in its coordinates. -/
theorem inditSet_symm {π : Finpartition (univ : Finset U)} {a b : U}
    (h : (a, b) ∈ inditSet π) : (b, a) ∈ inditSet π :=
  mem_inditSet_iff.2 (mem_inditSet_iff.1 h).symm

/-- `ditSet π` is symmetric in its coordinates. -/
theorem ditSet_symm {π : Finpartition (univ : Finset U)} {a b : U}
    (h : (a, b) ∈ ditSet π) : (b, a) ∈ ditSet π :=
  mem_ditSet_iff.2 (mem_ditSet_iff.1 h).symm

/-- `ditSet π` and `inditSet π` are disjoint. -/
theorem disjoint_ditSet_inditSet (π : Finpartition (univ : Finset U)) :
    Disjoint (ditSet π) (inditSet π) :=
  disjoint_left.2 fun _ hdit hindit ↦ mem_ditSet_iff.1 hdit (mem_inditSet_iff.1 hindit)

/-- The union of `ditSet π` and `inditSet π` is `Finset.univ : Finset (U × U)`. -/
theorem ditSet_union_inditSet (π : Finpartition (univ : Finset U)) :
    ditSet π ∪ inditSet π = univ := by
  ext p
  simp only [mem_union, mem_ditSet_iff, mem_inditSet_iff, mem_univ, iff_true]
  exact ne_or_eq (π.part p.1) (π.part p.2)

/-- The union of `inditSet π` and `ditSet π` is `Finset.univ : Finset (U × U)`. -/
theorem inditSet_union_ditSet (π : Finpartition (univ : Finset U)) :
    inditSet π ∪ ditSet π = univ := by
  rw [union_comm, ditSet_union_inditSet]

/-- The complement of `ditSet π` in `U × U` is `inditSet π`. -/
@[simp, grind =]
theorem compl_ditSet_eq_inditSet (π : Finpartition (univ : Finset U)) :
    (ditSet π)ᶜ = inditSet π := by
  ext p
  simp only [mem_compl, notMem_ditSet_iff_mem_inditSet]

/-- The complement of `inditSet π` in `U × U` is `ditSet π`. -/
@[simp, grind =]
theorem compl_inditSet_eq_ditSet (π : Finpartition (univ : Finset U)) :
    (inditSet π)ᶜ = ditSet π := by
  ext p
  simp only [mem_compl, notMem_inditSet_iff_mem_ditSet]

/-- Cardinalities of `ditSet π` and `inditSet π` sum to `Fintype.card (U × U)`. -/
theorem card_ditSet_add_card_inditSet (π : Finpartition (univ : Finset U)) :
    #(ditSet π) + #(inditSet π) = Fintype.card (U × U) := by
  rw [← card_union_of_disjoint (disjoint_ditSet_inditSet π), ditSet_union_inditSet, card_univ]

/-- The equivalence relation on `U` induced by a partition `π` of `Finset.univ`, whose graph is
`inditSet π`. -/
def partitionSetoid (π : Finpartition (univ : Finset U)) : Setoid U where
  r a b := π.part a = π.part b
  iseqv :=
    { refl := fun _ ↦ rfl
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- Definitional unfolding of `partitionSetoid`. -/
theorem partitionSetoid_def (π : Finpartition (univ : Finset U)) :
    partitionSetoid π = ⟨fun a b ↦ π.part a = π.part b, ⟨fun _ ↦ rfl, fun h ↦ h.symm,
      fun h₁ h₂ ↦ h₁.trans h₂⟩⟩ :=
  rfl

/-- Decidability of the equivalence relation `(partitionSetoid π).r`. -/
instance instDecidableRelPartitionSetoid (π : Finpartition (univ : Finset U)) :
    DecidableRel (partitionSetoid π).r :=
  fun a b ↦ inferInstanceAs (Decidable (π.part a = π.part b))

/-- Two elements `a, b : U` are related by `partitionSetoid π` iff `π.part a = π.part b`. -/
@[simp]
theorem partitionSetoid_r_iff {π : Finpartition (univ : Finset U)} {a b : U} :
    (partitionSetoid π).r a b ↔ π.part a = π.part b :=
  Iff.rfl

/-- `(a, b) ∈ inditSet π` iff `a` and `b` are related by `partitionSetoid π`. -/
theorem mem_inditSet_iff_partitionSetoid {π : Finpartition (univ : Finset U)} {a b : U} :
    (a, b) ∈ inditSet π ↔ (partitionSetoid π).r a b :=
  mem_inditSet_iff

/-- Rebuilding a finite partition from `partitionSetoid π` via `Finpartition.ofSetoid` recovers
`π`. -/
@[simp]
theorem ofSetoid_partitionSetoid (π : Finpartition (univ : Finset U)) :
    Finpartition.ofSetoid (partitionSetoid π) = π := by
  refine Finpartition.ext_of_part fun a ha ↦ Finset.ext fun b ↦ ?_
  rw [Finpartition.mem_part_ofSetoid_iff_rel, partitionSetoid_r_iff, eq_comm,
    π.mem_part_iff_part_eq_part (mem_univ b) ha]

/-- Taking `partitionSetoid` of `Finpartition.ofSetoid r` recovers `r`. -/
@[simp]
theorem partitionSetoid_ofSetoid (r : Setoid U) [DecidableRel r.r] :
    partitionSetoid (Finpartition.ofSetoid r) = r := by
  ext a b
  rw [partitionSetoid_r_iff, ← (Finpartition.ofSetoid r).mem_part_iff_part_eq_part (mem_univ a)
    (mem_univ b), Finpartition.mem_part_ofSetoid_iff_rel, Setoid.comm']

/-- `partitionSetoid` preserves and reflects the refinement order. -/
theorem partitionSetoid_le_iff {π σ : Finpartition (univ : Finset U)} :
    partitionSetoid π ≤ partitionSetoid σ ↔ π ≤ σ := by
  refine ⟨fun h ↦ Finpartition.le_iff_forall_part_subset.2 fun a b hb ↦ ?_, fun h a b hab ↦ ?_⟩
  · have hbmem : b ∈ univ := mem_univ b
    have hpeq : π.part a = π.part b :=
      ((π.mem_part_iff_part_eq_part hbmem (mem_univ a)).1 hb).symm
    exact (σ.mem_part_iff_part_eq_part hbmem (mem_univ a)).2 (h hpeq).symm
  · exact Finpartition.part_eq_part_of_le h hab

/-- Order isomorphism between `Finpartition (univ : Finset U)` and `Setoid U`. -/
noncomputable def finpartitionOrderIsoSetoid : Finpartition (univ : Finset U) ≃o Setoid U where
  toFun := partitionSetoid
  invFun s := @Finpartition.ofSetoid U _ _ s (Classical.decRel _)
  left_inv π := by
    classical
    dsimp only
    rw [ofSetoid_decRel_eq (partitionSetoid π) (Classical.decRel _) _]
    exact ofSetoid_partitionSetoid π
  right_inv s := by
    classical
    dsimp only
    rw [ofSetoid_decRel_eq s (Classical.decRel _) _]
    exact partitionSetoid_ofSetoid s
  map_rel_iff' := partitionSetoid_le_iff

end DitAndIndit

/-! ### 2. Inverse-image partitions and statistical sufficiency -/

section KernelAndSufficiency

variable {U Y Z : Type*} [Fintype U] [DecidableEq U] [DecidableEq Y] [DecidableEq Z]

/-- `(a, b) ∈ inditSet (Finpartition.ker f)` iff `f a = f b`. -/
@[grind =]
theorem mem_inditSet_ker_iff (f : U → Y) {a b : U} :
    (a, b) ∈ inditSet (Finpartition.ker f) ↔ f a = f b := by
  rw [mem_inditSet_iff]
  change (Finpartition.ker f).part a = (Finpartition.ker f).part b ↔ f a = f b
  rw [← (Finpartition.ker f).mem_part_iff_part_eq_part (mem_univ a) (mem_univ b),
    Finpartition.mem_part_ker_iff, eq_comm]

/-- `(a, b) ∈ ditSet (Finpartition.ker f)` iff `f a ≠ f b`. -/
@[grind =]
theorem mem_ditSet_ker_iff (f : U → Y) {a b : U} :
    (a, b) ∈ ditSet (Finpartition.ker f) ↔ f a ≠ f b := by
  rw [← notMem_inditSet_iff_mem_ditSet, mem_inditSet_ker_iff]

/-- The blocks of `Finpartition.ker f` are the nonempty fibers `{u ∈ univ | f u = y}` indexed by
`y ∈ univ.image f`. -/
theorem parts_ker_eq_image (f : U → Y) :
    (Finpartition.ker f).parts =
      (univ.image f).image fun y ↦ univ.filter fun u ↦ f u = y := by
  ext B
  rw [Finpartition.mem_parts_ker_iff, mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨a, rfl⟩
    refine ⟨f a, mem_image_of_mem f (mem_univ a), ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, eq_comm]
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨a, -, rfl⟩ := mem_image.1 hy
    refine ⟨a, ?_⟩
    ext u
    simp only [mem_filter, mem_univ, true_and, eq_comm]

/-- `Finpartition.ker f ≤ Finpartition.ker g` iff `f a = f b → g a = g b` for all `a, b : U`. -/
theorem ker_le_ker_iff_forall (f : U → Y) (g : U → Z) :
    Finpartition.ker f ≤ Finpartition.ker g ↔ ∀ a b : U, f a = f b → g a = g b := by
  refine ⟨fun h a b hab ↦ ?_, fun h ↦ Finpartition.le_ker_iff.2 fun B hB i hi j hj ↦ ?_⟩
  · have hb : b ∈ (Finpartition.ker f).part a := Finpartition.mem_part_ker_iff.2 hab
    exact Finpartition.mem_part_ker_iff.1 (Finpartition.part_mono h a hb)
  · exact h i j (Finpartition.eq_of_mem_parts_ker hB hi hj)

/-- `Finpartition.ker f ≤ Finpartition.ker g` iff `g` factors through the range of `f`. -/
theorem ker_le_ker_iff_exists_comp_range (f : U → Y) (g : U → Z) :
    Finpartition.ker f ≤ Finpartition.ker g ↔
      ∃ h : Set.range f → Z, g = fun u ↦ h ⟨f u, u, rfl⟩ := by
  classical
  rw [ker_le_ker_iff_forall]
  refine ⟨fun hfg ↦ ?_, fun ⟨h, hg⟩ a b hab ↦ ?_⟩
  · exact ⟨fun y ↦ g y.2.choose, funext fun u ↦ hfg u (⟨f u, u, rfl⟩ : Set.range f).2.choose
      (⟨f u, u, rfl⟩ : Set.range f).2.choose_spec.symm⟩
  · rw [hg]
    exact congrArg h (Subtype.ext hab)

/-- Sufficiency theorem for inverse-image partitions on a nonempty finite universe `U`:
`Finpartition.ker f ≤ Finpartition.ker g` (so `f` refines `g`) iff `g = h ∘ f` for some
`h : Y → Z`. -/
theorem ker_le_ker_iff_exists_comp [Nonempty U] (f : U → Y) (g : U → Z) :
    Finpartition.ker f ≤ Finpartition.ker g ↔ ∃ h : Y → Z, g = h ∘ f := by
  classical
  rw [ker_le_ker_iff_forall]
  refine ⟨fun hfg ↦ ?_, fun ⟨h, hg⟩ a b hab ↦ ?_⟩
  · let u₀ : U := Classical.arbitrary U
    refine ⟨fun y ↦ if hy : ∃ u : U, f u = y then g hy.choose else g u₀, funext fun u ↦ ?_⟩
    dsimp only [Function.comp_apply]
    split_ifs with h'
    · exact hfg u h'.choose h'.choose_spec.symm
    · exact (h' ⟨u, rfl⟩).elim
  · rw [hg]
    exact congrArg h hab

/-- Sufficiency theorem for inverse-image partitions with nonempty codomain `Z`:
`Finpartition.ker f ≤ Finpartition.ker g` iff `g = h ∘ f` for some `h : Y → Z`. -/
theorem ker_le_ker_iff_exists_comp_of_nonempty [Nonempty Z] (f : U → Y) (g : U → Z) :
    Finpartition.ker f ≤ Finpartition.ker g ↔ ∃ h : Y → Z, g = h ∘ f := by
  classical
  rw [ker_le_ker_iff_forall]
  refine ⟨fun hfg ↦ ?_, fun ⟨h, hg⟩ a b hab ↦ ?_⟩
  · let z₀ : Z := Classical.arbitrary Z
    refine ⟨fun y ↦ if hy : ∃ u : U, f u = y then g hy.choose else z₀, funext fun u ↦ ?_⟩
    dsimp only [Function.comp_apply]
    split_ifs with h'
    · exact hfg u h'.choose h'.choose_spec.symm
    · exact (h' ⟨u, rfl⟩).elim
  · rw [hg]
    exact congrArg h hab

end KernelAndSufficiency

/-! ### 3. Its-and-dits duality, canonical surjections, and partition meet -/

section DualityAndMeet

variable {U : Type*} [Fintype U] [DecidableEq U]

/-- Refinement `π ≤ σ` holds iff `inditSet π ⊆ inditSet σ`. -/
theorem le_iff_inditSet_subset {π σ : Finpartition (univ : Finset U)} :
    π ≤ σ ↔ inditSet π ⊆ inditSet σ := by
  rw [Finpartition.le_iff_forall_part_subset]
  refine ⟨fun h p hp ↦ ?_, fun h a b hb ↦ ?_⟩
  · rw [mem_inditSet_iff] at hp ⊢
    exact Finpartition.part_eq_part_of_le (Finpartition.le_iff_forall_part_subset.2 h) hp
  · have hmem : (a, b) ∈ inditSet π := mem_inditSet_iff.2
      ((π.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).1 hb).symm
    exact (σ.mem_part_iff_part_eq_part (mem_univ b) (mem_univ a)).2
      (mem_inditSet_iff.1 (h hmem)).symm

/-- Its-and-dits partial-order duality: `π ≤ σ` in `Finpartition (univ : Finset U)`
(`σ ≾ π` in refinement order) iff `ditSet σ ⊆ ditSet π`. -/
theorem le_iff_ditSet_subset {π σ : Finpartition (univ : Finset U)} :
    π ≤ σ ↔ ditSet σ ⊆ ditSet π := by
  rw [le_iff_inditSet_subset, ← compl_ditSet_eq_inditSet, ← compl_ditSet_eq_inditSet,
    compl_subset_compl]

/-- Two partitions of `Finset.univ` are equal iff they have the same distinction set. -/
theorem ditSet_inj {π σ : Finpartition (univ : Finset U)} :
    ditSet π = ditSet σ ↔ π = σ :=
  ⟨fun h ↦ le_antisymm (le_iff_ditSet_subset.2 h.ge) (le_iff_ditSet_subset.2 h.le),
    fun h ↦ h ▸ rfl⟩

/-- `ditSet` is injective on `Finpartition (univ : Finset U)`. -/
theorem ditSet_injective : Function.Injective (ditSet (U := U)) :=
  fun _ _ h ↦ ditSet_inj.1 h

/-- Two partitions of `Finset.univ` are equal iff they have the same indistinction set. -/
theorem inditSet_inj {π σ : Finpartition (univ : Finset U)} :
    inditSet π = inditSet σ ↔ π = σ :=
  ⟨fun h ↦ le_antisymm (le_iff_inditSet_subset.2 h.le) (le_iff_inditSet_subset.2 h.ge),
    fun h ↦ h ▸ rfl⟩

/-- `inditSet` is injective on `Finpartition (univ : Finset U)`. -/
theorem inditSet_injective : Function.Injective (inditSet (U := U)) :=
  fun _ _ h ↦ inditSet_inj.1 h

/-- Order embedding of `(Finpartition (univ : Finset U))ᵒᵈ` into `Finset (U × U)` via `ditSet`. -/
def ditSetOrderEmbedding :
    (Finpartition (univ : Finset U))ᵒᵈ ↪o Finset (U × U) where
  toFun π := ditSet (OrderDual.ofDual π)
  inj' _ _ h := OrderDual.ofDual.injective (ditSet_injective h)
  map_rel_iff' := le_iff_ditSet_subset.symm

/-- Order embedding of `Finpartition (univ : Finset U)` into `Finset (U × U)` via `inditSet`. -/
def inditSetOrderEmbedding :
    Finpartition (univ : Finset U) ↪o Finset (U × U) where
  toFun := inditSet
  inj' := inditSet_injective
  map_rel_iff' := le_iff_inditSet_subset.symm

/-- The indistinction set of the common refinement `π ⊓ σ` is `inditSet π ∩ inditSet σ`. -/
@[simp, grind =]
theorem inditSet_inf (π σ : Finpartition (univ : Finset U)) :
    inditSet (π ⊓ σ) = inditSet π ∩ inditSet σ := by
  ext p
  simp only [mem_inditSet_iff, mem_inter, Finpartition.part_inf]
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  have hp1 : p.1 ∈ π.part p.2 ∩ σ.part p.2 :=
    h ▸ mem_inter.2 ⟨π.mem_part (mem_univ p.1), σ.mem_part (mem_univ p.1)⟩
  exact ⟨(π.mem_part_iff_part_eq_part (mem_univ p.1) (mem_univ p.2)).1 (mem_inter.1 hp1).1,
    (σ.mem_part_iff_part_eq_part (mem_univ p.1) (mem_univ p.2)).1 (mem_inter.1 hp1).2⟩

/-- The distinction set of the common refinement (partition join) `π ⊓ σ` is
`ditSet π ∪ ditSet σ`. -/
@[simp, grind =]
theorem ditSet_inf (π σ : Finpartition (univ : Finset U)) :
    ditSet (π ⊓ σ) = ditSet π ∪ ditSet σ := by
  rw [← compl_inditSet_eq_ditSet, inditSet_inf, compl_inter, compl_inditSet_eq_ditSet,
    compl_inditSet_eq_ditSet]

/-- The blocks of `π ⊓ σ` are all nonempty pairwise intersections `B ∩ C` for `B ∈ π.parts` and
`C ∈ σ.parts`. -/
theorem mem_parts_inf_iff {π σ : Finpartition (univ : Finset U)} {M : Finset U} :
    M ∈ (π ⊓ σ).parts ↔ M.Nonempty ∧ ∃ B ∈ π.parts, ∃ C ∈ σ.parts, B ∩ C = M := by
  rw [Finpartition.parts_inf, mem_erase, mem_image, nonempty_iff_ne_empty]
  simp only [bot_eq_empty, mem_product, Prod.exists, and_congr_right_iff]
  intro _
  exact ⟨fun ⟨B, C, ⟨hB, hC⟩, hBC⟩ ↦ ⟨B, hB, C, hC, hBC⟩,
    fun ⟨B, hB, C, hC, hBC⟩ ↦ ⟨B, C, ⟨hB, hC⟩, hBC⟩⟩

/-- The indistinction set of the discrete partition `⊥` is the diagonal `{(a, b) | a = b}`. -/
@[simp, grind =]
theorem inditSet_bot :
    inditSet (⊥ : Finpartition (univ : Finset U)) = univ.filter fun p : U × U ↦ p.1 = p.2 := by
  ext p
  simp only [mem_inditSet_iff, mem_filter, mem_univ, true_and,
    Finpartition.part_bot (mem_univ _), singleton_inj]

/-- The distinction set of the discrete partition `⊥` is all off-diagonal pairs
`{(a, b) | a ≠ b}`. -/
@[simp, grind =]
theorem ditSet_bot :
    ditSet (⊥ : Finpartition (univ : Finset U)) = univ.filter fun p : U × U ↦ p.1 ≠ p.2 := by
  ext p
  simp only [mem_ditSet_iff, mem_filter, mem_univ, true_and,
    Finpartition.part_bot (mem_univ _), ne_eq, singleton_inj]

/-- The distinction set of `⊥` is `univ \ Δ`, the complement of the diagonal. -/
theorem ditSet_bot_eq_sdiff :
    ditSet (⊥ : Finpartition (univ : Finset U)) =
      univ \ univ.filter fun p : U × U ↦ p.1 = p.2 := by
  ext p
  simp only [ditSet_bot, mem_filter, mem_sdiff, mem_univ, true_and]

/-- The indistinction set of the indiscrete partition `⊤` is all of `U × U`. -/
@[simp, grind =]
theorem inditSet_top :
    inditSet (⊤ : Finpartition (univ : Finset U)) = univ := by
  ext p
  simp only [mem_inditSet_iff, mem_univ, Finpartition.part_top (mem_univ _)]

/-- The distinction set of the indiscrete partition `⊤` is empty. -/
@[simp, grind =]
theorem ditSet_top :
    ditSet (⊤ : Finpartition (univ : Finset U)) = ∅ := by
  rw [← compl_inditSet_eq_ditSet, inditSet_top, compl_univ]

/-- Canonical surjection `π.parts → σ.parts` induced by a refinement `h : π ≤ σ`, mapping each
block `B ∈ π.parts` to the unique block `C ∈ σ.parts` containing `B`. -/
noncomputable def canonicalSurj {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ) :
    π.parts → σ.parts :=
  Finpartition.refinementParent h

/-- Definitional unfolding of `canonicalSurj`. -/
theorem canonicalSurj_def {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ) :
    canonicalSurj h = Finpartition.refinementParent h :=
  rfl

/-- Every block `B : π.parts` is contained in `canonicalSurj h B`. -/
theorem subset_canonicalSurj {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ) (B : π.parts) :
    B.1 ⊆ (canonicalSurj h B).1 :=
  Finpartition.le_refinementParent h B

/-- `canonicalSurj h B = C` iff `B.1 ⊆ C.1`. -/
@[simp]
theorem canonicalSurj_eq_iff {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ)
    {B : π.parts} {C : σ.parts} :
    canonicalSurj h B = C ↔ B.1 ⊆ C.1 :=
  Finpartition.refinementParent_eq_iff h

/-- Whenever `π ≤ σ`, every block `B ∈ π.parts` is contained in a unique block `C ∈ σ.parts`. -/
theorem existsUnique_subset_of_le {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ)
    {B : Finset U} (hB : B ∈ π.parts) :
    ∃! C, C ∈ σ.parts ∧ B ⊆ C := by
  refine ⟨(canonicalSurj h ⟨B, hB⟩).1, ⟨(canonicalSurj h ⟨B, hB⟩).2,
    subset_canonicalSurj h ⟨B, hB⟩⟩, fun C ⟨hC, hBC⟩ ↦ ?_⟩
  exact congrArg Subtype.val ((canonicalSurj_eq_iff (B := ⟨B, hB⟩) (C := ⟨C, hC⟩) h).2 hBC).symm

/-- The canonical map `canonicalSurj h : π.parts → σ.parts` induced by `h : π ≤ σ` is surjective
(since `Finpartition` excludes empty blocks). -/
theorem canonicalSurj_surjective {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ) :
    Function.Surjective (canonicalSurj h) := by
  intro C
  obtain ⟨B, hB, hBC⟩ := Finpartition.exists_le_of_le h C.2
  exact ⟨⟨B, hB⟩, (canonicalSurj_eq_iff h).2 hBC⟩

/-- Each block `C : σ.parts` equals the union of the blocks of `π` mapped to `C` by
`canonicalSurj h`. -/
theorem biUnion_filter_canonicalSurj_eq {π σ : Finpartition (univ : Finset U)} (h : π ≤ σ)
    (C : σ.parts) :
    ({B | canonicalSurj h B = C} : Finset π.parts).biUnion Subtype.val = C.1 :=
  Finpartition.biUnion_filter_refinementParent_eq h C

/-- Partition meet `π ∧ σ` (greatest lower bound in Ellerman's refinement order, i.e., supremum
in `Finpartition univ`), defined as the partition induced by the equivalence closure
`partitionSetoid π ⊔ partitionSetoid σ`. -/
noncomputable def partitionMeet (π σ : Finpartition (univ : Finset U)) :
    Finpartition (univ : Finset U) :=
  @Finpartition.ofSetoid U _ _ (partitionSetoid π ⊔ partitionSetoid σ) (Classical.decRel _)

/-- Definitional unfolding of `partitionMeet`. -/
theorem partitionMeet_def (π σ : Finpartition (univ : Finset U)) :
    partitionMeet π σ =
      @Finpartition.ofSetoid U _ _ (partitionSetoid π ⊔ partitionSetoid σ) (Classical.decRel _) :=
  rfl

/-- `b` belongs to the block `(partitionMeet π σ).part a` iff `a` and `b` are equivalent under
`partitionSetoid π ⊔ partitionSetoid σ`. -/
@[simp]
theorem mem_part_partitionMeet_iff (π σ : Finpartition (univ : Finset U)) {a b : U} :
    b ∈ (partitionMeet π σ).part a ↔ (partitionSetoid π ⊔ partitionSetoid σ).r a b := by
  classical
  rw [partitionMeet_def, ofSetoid_decRel_eq (partitionSetoid π ⊔ partitionSetoid σ)
    (Classical.decRel _) _]
  exact Finpartition.mem_part_ofSetoid_iff_rel

/-- `partitionMeet π σ` equals `Finpartition.ofSetoid (partitionSetoid π ⊔ partitionSetoid σ)`
under any `DecidableRel` instance. -/
theorem partitionMeet_eq_ofSetoid (π σ : Finpartition (univ : Finset U))
    [DecidableRel (partitionSetoid π ⊔ partitionSetoid σ).r] :
    partitionMeet π σ = Finpartition.ofSetoid (partitionSetoid π ⊔ partitionSetoid σ) :=
  ofSetoid_decRel_eq _ (Classical.decRel _) _

/-- The equivalence relation associated with `partitionMeet π σ` is
`partitionSetoid π ⊔ partitionSetoid σ`. -/
@[simp]
theorem partitionSetoid_partitionMeet (π σ : Finpartition (univ : Finset U)) :
    partitionSetoid (partitionMeet π σ) = partitionSetoid π ⊔ partitionSetoid σ :=
  @partitionSetoid_ofSetoid U _ _ (partitionSetoid π ⊔ partitionSetoid σ) (Classical.decRel _)

/-- `π ≤ partitionMeet π σ` (`partitionMeet π σ` coarsens `π`). -/
theorem le_partitionMeet_left (π σ : Finpartition (univ : Finset U)) :
    π ≤ partitionMeet π σ := by
  rw [← partitionSetoid_le_iff, partitionSetoid_partitionMeet]
  exact le_sup_left

/-- `σ ≤ partitionMeet π σ` (`partitionMeet π σ` coarsens `σ`). -/
theorem le_partitionMeet_right (π σ : Finpartition (univ : Finset U)) :
    σ ≤ partitionMeet π σ := by
  rw [← partitionSetoid_le_iff, partitionSetoid_partitionMeet]
  exact le_sup_right

/-- `partitionMeet π σ` is the least coarsening above both `π` and `σ` in `Finpartition univ`
(i.e., the greatest lower bound in Ellerman's refinement ordering). -/
theorem partitionMeet_le {π σ τ : Finpartition (univ : Finset U)} (hπ : π ≤ τ) (hσ : σ ≤ τ) :
    partitionMeet π σ ≤ τ := by
  rw [← partitionSetoid_le_iff, partitionSetoid_partitionMeet]
  exact sup_le (partitionSetoid_le_iff.2 hπ) (partitionSetoid_le_iff.2 hσ)

/-- Universal property of `partitionMeet`: `partitionMeet π σ ≤ τ ↔ π ≤ τ ∧ σ ≤ τ`. -/
theorem partitionMeet_le_iff {π σ τ : Finpartition (univ : Finset U)} :
    partitionMeet π σ ≤ τ ↔ π ≤ τ ∧ σ ≤ τ :=
  ⟨fun h ↦ ⟨(le_partitionMeet_left π σ).trans h, (le_partitionMeet_right π σ).trans h⟩,
    fun ⟨hπ, hσ⟩ ↦ partitionMeet_le hπ hσ⟩

/-- `partitionMeet` is commutative. -/
theorem partitionMeet_comm (π σ : Finpartition (univ : Finset U)) :
    partitionMeet π σ = partitionMeet σ π :=
  le_antisymm (partitionMeet_le (le_partitionMeet_right σ π) (le_partitionMeet_left σ π))
    (partitionMeet_le (le_partitionMeet_right π σ) (le_partitionMeet_left π σ))

/-- `partitionMeet` is idempotent. -/
@[simp, grind =]
theorem partitionMeet_idem (π : Finpartition (univ : Finset U)) :
    partitionMeet π π = π :=
  le_antisymm (partitionMeet_le le_rfl le_rfl) (le_partitionMeet_left π π)

/-- A subset `M : Finset U` is a union of blocks of `π` if `M = S.biUnion id` for some
`S ⊆ π.parts`. -/
def IsUnionOfBlocks (π : Finpartition (univ : Finset U)) (M : Finset U) : Prop :=
  ∃ S ⊆ π.parts, S.biUnion id = M

/-- Definitional unfolding of `IsUnionOfBlocks`. -/
theorem isUnionOfBlocks_def (π : Finpartition (univ : Finset U)) (M : Finset U) :
    IsUnionOfBlocks π M = (∃ S ⊆ π.parts, S.biUnion id = M) :=
  rfl

/-- `IsUnionOfBlocks π M` holds iff `M` is the union of some subfamily `S ⊆ π.parts`. -/
@[simp, grind =]
theorem isUnionOfBlocks_iff {π : Finpartition (univ : Finset U)} {M : Finset U} :
    IsUnionOfBlocks π M ↔ ∃ S ⊆ π.parts, S.biUnion id = M :=
  Iff.rfl

/-- `M` is a union of blocks of `π` iff every element `x ∈ M` has its whole block `π.part x`
contained in `M`. -/
theorem isUnionOfBlocks_iff_forall_part_subset {π : Finpartition (univ : Finset U)}
    {M : Finset U} :
    IsUnionOfBlocks π M ↔ ∀ x ∈ M, π.part x ⊆ M := by
  refine ⟨?_, ?_⟩
  · rintro ⟨S, hS, rfl⟩ x hx
    obtain ⟨B, hBS, hxB⟩ := mem_biUnion.1 hx
    rw [π.part_eq_of_mem (hS hBS) hxB]
    exact subset_biUnion_of_mem id hBS
  · intro h
    refine ⟨π.parts.filter (· ⊆ M), filter_subset _ _, Subset.antisymm ?_ ?_⟩
    · exact biUnion_subset.2 fun B hB ↦ (mem_filter.1 hB).2
    · intro x hx
      exact mem_biUnion.2 ⟨π.part x, mem_filter.2 ⟨π.part_mem.2 (mem_univ x), h x hx⟩,
        π.mem_part (mem_univ x)⟩

/-- `M` is a union of blocks of `π` iff every block `B ∈ π.parts` is either contained in `M` or
disjoint from `M`. -/
theorem isUnionOfBlocks_iff_forall_mem_parts {π : Finpartition (univ : Finset U)}
    {M : Finset U} :
    IsUnionOfBlocks π M ↔ ∀ B ∈ π.parts, B ⊆ M ∨ Disjoint B M := by
  rw [isUnionOfBlocks_iff_forall_part_subset]
  refine ⟨fun h B hB ↦ ?_, fun h x hx y hy ↦ ?_⟩
  · by_cases hdisj : Disjoint B M
    · exact Or.inr hdisj
    · obtain ⟨x, hxB, hxM⟩ := not_disjoint_iff.1 hdisj
      exact Or.inl (π.part_eq_of_mem hB hxB ▸ h x hxM)
  · rcases h (π.part x) (π.part_mem.2 (mem_univ x)) with hsub | hdisj
    · exact hsub hy
    · exact (disjoint_left.1 hdisj (π.mem_part (mem_univ x)) hx).elim

/-- If `π ≤ τ`, then every block of `τ` is a union of blocks of `π`. -/
theorem isUnionOfBlocks_of_le {π τ : Finpartition (univ : Finset U)} (h : π ≤ τ) {M : Finset U}
    (hM : M ∈ τ.parts) : IsUnionOfBlocks π M :=
  ⟨π.parts.filter (· ⊆ M), filter_subset _ _, Finpartition.le_iff_eq_biUnion.1 h M hM⟩

private theorem mem_iff_mem_of_sup_setoid {π σ : Finpartition (univ : Finset U)} {N : Finset U}
    (hπ : IsUnionOfBlocks π N) (hσ : IsUnionOfBlocks σ N) {x y : U}
    (hxy : (partitionSetoid π ⊔ partitionSetoid σ).r x y) :
    x ∈ N ↔ y ∈ N := by
  rw [isUnionOfBlocks_iff_forall_part_subset] at hπ hσ
  change (partitionSetoid π ⊔ partitionSetoid σ).r x y at hxy
  rw [Setoid.sup_eq_eqvGen] at hxy
  change Relation.EqvGen (fun a b ↦ (partitionSetoid π).r a b ∨ (partitionSetoid σ).r a b) x y
    at hxy
  induction hxy with
  | rel a b hab =>
    rcases hab with h | h
    · exact ⟨fun ha ↦ hπ a ha (partitionSetoid_r_iff.1 h ▸ π.mem_part (mem_univ b)),
        fun hb ↦ hπ b hb ((partitionSetoid_r_iff.1 h).symm ▸ π.mem_part (mem_univ a))⟩
    · exact ⟨fun ha ↦ hσ a ha (partitionSetoid_r_iff.1 h ▸ σ.mem_part (mem_univ b)),
        fun hb ↦ hσ b hb ((partitionSetoid_r_iff.1 h).symm ▸ σ.mem_part (mem_univ a))⟩
  | refl _ => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2

/-- A nonempty subset `M : Finset U` is a block of `partitionMeet π σ` iff `M` is a minimal
nonempty subset of `U` that is simultaneously a union of blocks of `π` and a union of blocks of
`σ`. -/
theorem mem_parts_partitionMeet_iff {π σ : Finpartition (univ : Finset U)} {M : Finset U} :
    M ∈ (partitionMeet π σ).parts ↔
      M.Nonempty ∧ IsUnionOfBlocks π M ∧ IsUnionOfBlocks σ M ∧
        ∀ N : Finset U, N.Nonempty → IsUnionOfBlocks π N → IsUnionOfBlocks σ N →
          N ⊆ M → N = M := by
  refine ⟨fun hM ↦ ?_, ?_⟩
  · refine ⟨(partitionMeet π σ).nonempty_of_mem_parts hM,
      isUnionOfBlocks_of_le (le_partitionMeet_left π σ) hM,
      isUnionOfBlocks_of_le (le_partitionMeet_right π σ) hM,
      fun N hN hNπ hNσ hNM ↦ Subset.antisymm hNM fun y hyM ↦ ?_⟩
    obtain ⟨x, hxN⟩ := hN
    have hxM : x ∈ M := hNM hxN
    have hpart : (partitionMeet π σ).part x = M := (partitionMeet π σ).part_eq_of_mem hM hxM
    have hy : y ∈ (partitionMeet π σ).part x := hpart.symm ▸ hyM
    exact (mem_iff_mem_of_sup_setoid hNπ hNσ ((mem_part_partitionMeet_iff π σ).1 hy)).1 hxN
  · rintro ⟨⟨x, hxM⟩, hMπ, hMσ, hmin⟩
    let B : Finset U := (partitionMeet π σ).part x
    have hB : B ∈ (partitionMeet π σ).parts := (partitionMeet π σ).part_mem.2 (mem_univ x)
    have hBsub : B ⊆ M := fun y hyB ↦
      (mem_iff_mem_of_sup_setoid hMπ hMσ ((mem_part_partitionMeet_iff π σ).1 hyB)).1 hxM
    have hBeq : B = M :=
      hmin B ((partitionMeet π σ).nonempty_of_mem_parts hB)
        (isUnionOfBlocks_of_le (le_partitionMeet_left π σ) hB)
        (isUnionOfBlocks_of_le (le_partitionMeet_right π σ) hB) hBsub
    exact hBeq ▸ hB

end DualityAndMeet

/-! ### 4. Concrete partition lattices on `Fin 3` and `Fin 4` -/

section ConcreteExamples

private def triValid (a b c : Bool) : Bool :=
  (!a || !b || c) && (!a || !c || b) && (!b || !c || a)

private theorem triValid_of_bools (a b c : Bool)
    (h12 : a = true → b = true → c = true)
    (h13 : a = true → c = true → b = true)
    (h23 : b = true → c = true → a = true) :
    triValid a b c = true := by
  cases a <;> cases b <;> cases c <;>
    first
    | rfl
    | exact (Bool.false_ne_true (h12 rfl rfl)).elim
    | exact (Bool.false_ne_true (h13 rfl rfl)).elim
    | exact (Bool.false_ne_true (h23 rfl rfl)).elim

private theorem triValid_imp {a b c : Bool} (h : triValid a b c = true) :
    (a = true → b = true → c = true) ∧
      (a = true → c = true → b = true) ∧
      (b = true → c = true → a = true) := by
  revert a b c h
  decide

private theorem triValid_of_part {U : Type*} [Fintype U] [DecidableEq U]
    (P : Finpartition (univ : Finset U)) (i j k : U) :
    triValid (decide (j ∈ P.part i)) (decide (k ∈ P.part i)) (decide (k ∈ P.part j)) = true := by
  have hij : j ∈ P.part i ↔ P.part j = P.part i :=
    P.mem_part_iff_part_eq_part (mem_univ j) (mem_univ i)
  have hik : k ∈ P.part i ↔ P.part k = P.part i :=
    P.mem_part_iff_part_eq_part (mem_univ k) (mem_univ i)
  have hjk : k ∈ P.part j ↔ P.part k = P.part j :=
    P.mem_part_iff_part_eq_part (mem_univ k) (mem_univ j)
  refine triValid_of_bools _ _ _ ?_ ?_ ?_
  · intro h1 h2
    exact decide_eq_true (hjk.2 ((hik.1 (of_decide_eq_true h2)).trans
      (hij.1 (of_decide_eq_true h1)).symm))
  · intro h1 h3
    exact decide_eq_true (hik.2 ((hjk.1 (of_decide_eq_true h3)).trans
      (hij.1 (of_decide_eq_true h1))))
  · intro h2 h3
    exact decide_eq_true (hij.2 ((hik.1 (of_decide_eq_true h2)).symm.trans
      (hjk.1 (of_decide_eq_true h3))).symm)

private def relBool3 (t : Bool × Bool × Bool) (i j : Fin 3) : Bool :=
  match i.1, j.1 with
  | 0, 0 => true
  | 0, 1 => t.1
  | 0, 2 => t.2.1
  | 1, 0 => t.1
  | 1, 1 => true
  | 1, 2 => t.2.2
  | 2, 0 => t.2.1
  | 2, 1 => t.2.2
  | 2, 2 => true
  | _, _ => false

private theorem isEquiv_relBool3 (t : Bool × Bool × Bool)
    (ht : triValid t.1 t.2.1 t.2.2 = true) :
    Equivalence fun i j : Fin 3 ↦ relBool3 t i j = true := by
  have hc := triValid_imp ht
  refine ⟨fun i ↦ ?_, fun {i j} h ↦ ?_, fun {i j k} hij hjk ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> exact h
  · fin_cases i <;> fin_cases j <;> fin_cases k <;>
      dsimp only [relBool3] at hij hjk ⊢ <;> tauto

private def setoidBool3 (t : Bool × Bool × Bool) (ht : triValid t.1 t.2.1 t.2.2 = true) :
    Setoid (Fin 3) :=
  ⟨fun i j ↦ relBool3 t i j = true, isEquiv_relBool3 t ht⟩

private instance instDecidableRelSetoidBool3 (t : Bool × Bool × Bool)
    (ht : triValid t.1 t.2.1 t.2.2 = true) :
    DecidableRel (setoidBool3 t ht).r :=
  fun i j ↦ inferInstanceAs (Decidable (relBool3 t i j = true))

private theorem decide_mem_part_setoidBool3 (t : Bool × Bool × Bool)
    (ht : triValid t.1 t.2.1 t.2.2 = true) (i j : Fin 3) :
    decide (j ∈ (Finpartition.ofSetoid (setoidBool3 t ht)).part i) = relBool3 t i j := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

private def finpartitionFin3Equiv :
    Finpartition (univ : Finset (Fin 3)) ≃
      { t : Bool × Bool × Bool // triValid t.1 t.2.1 t.2.2 = true } where
  toFun P :=
    ⟨(decide ((1 : Fin 3) ∈ P.part 0), decide ((2 : Fin 3) ∈ P.part 0),
      decide ((2 : Fin 3) ∈ P.part 1)), triValid_of_part P 0 1 2⟩
  invFun t := Finpartition.ofSetoid (setoidBool3 t.1 t.2)
  left_inv P := by
    refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    change relBool3 _ x y = true ↔ y ∈ P.part x
    fin_cases x <;> fin_cases y
    · exact iff_of_true rfl (P.mem_part (mem_univ 0))
    · dsimp only [relBool3]; exact decide_eq_true_iff
    · dsimp only [relBool3]; exact decide_eq_true_iff
    · dsimp only [relBool3]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · exact iff_of_true rfl (P.mem_part (mem_univ 1))
    · dsimp only [relBool3]; exact decide_eq_true_iff
    · dsimp only [relBool3]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · dsimp only [relBool3]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · exact iff_of_true rfl (P.mem_part (mem_univ 2))
  right_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨b01, b02, b12⟩, ht⟩
    dsimp only
    rw [decide_mem_part_setoidBool3 _ ht 0 1, decide_mem_part_setoidBool3 _ ht 0 2,
      decide_mem_part_setoidBool3 _ ht 1 2]
    rfl

/-- There are exactly `5` set partitions of `U = {a, b, c}` (`Fin 3`), matching the Bell number
`B_3 = 5` (Figure 1 of the source paper). -/
theorem card_finpartition_fin_three :
    Fintype.card (Finpartition (univ : Finset (Fin 3))) = 5 := by
  rw [Fintype.card_congr finpartitionFin3Equiv]
  decide

/-- The indiscrete partition `{{a, b, c}}` (`0_U`) on `Fin 3`. -/
def part3_abc : Finpartition (univ : Finset (Fin 3)) :=
  ⊤

/-- The two-block partition `{{a, b}, {c}}` on `Fin 3` (`0 = a, 1 = b, 2 = c`). -/
def part3_ab_c : Finpartition (univ : Finset (Fin 3)) :=
  Finpartition.ker (![0, 0, 1] : Fin 3 → Fin 2)

/-- The two-block partition `{{a}, {b, c}}` on `Fin 3`. -/
def part3_a_bc : Finpartition (univ : Finset (Fin 3)) :=
  Finpartition.ker (![0, 1, 1] : Fin 3 → Fin 2)

/-- The two-block partition `{{a, c}, {b}}` on `Fin 3`. -/
def part3_ac_b : Finpartition (univ : Finset (Fin 3)) :=
  Finpartition.ker (![0, 1, 0] : Fin 3 → Fin 2)

/-- The discrete partition `{{a}, {b}, {c}}` (`1_U`) on `Fin 3`. -/
def part3_a_b_c : Finpartition (univ : Finset (Fin 3)) :=
  ⊥

/-- The blocks of `part3_ab_c` are `{0, 1}` and `{2}`. -/
theorem parts_part3_ab_c : part3_ab_c.parts = {{0, 1}, {2}} := by
  rw [part3_ab_c, parts_ker_eq_image]
  decide

/-- The blocks of `part3_a_bc` are `{0}` and `{1, 2}`. -/
theorem parts_part3_a_bc : part3_a_bc.parts = {{0}, {1, 2}} := by
  rw [part3_a_bc, parts_ker_eq_image]
  decide

/-- The blocks of `part3_ac_b` are `{0, 2}` and `{1}`. -/
theorem parts_part3_ac_b : part3_ac_b.parts = {{0, 2}, {1}} := by
  rw [part3_ac_b, parts_ker_eq_image]
  decide

/-- On `Fin 3`, `part3_ab_c` lies strictly between `⊥` and `⊤`. -/
theorem part3_bot_lt_ab_c_lt_top :
    (⊥ : Finpartition (univ : Finset (Fin 3))) < part3_ab_c ∧ part3_ab_c < ⊤ := by
  refine ⟨lt_of_le_of_ne bot_le fun h ↦ ?_, Finpartition.lt_top_of_two_le_card_parts _ ?_⟩
  · have hmem : ({0, 1} : Finset (Fin 3)) ∈ part3_ab_c.parts := by
      rw [parts_part3_ab_c]
      simp
    rw [← h] at hmem
    obtain ⟨x, -, hx⟩ := Finpartition.mem_bot_iff.1 hmem
    have hcard : #({0, 1} : Finset (Fin 3)) = 1 := by rw [← hx, card_singleton]
    revert hcard
    decide
  · rw [parts_part3_ab_c]
    decide

/-- On `Fin 3`, `part3_ab_c` and `part3_a_bc` are incomparable, their partition join (`⊓`) is
`⊥` (`1_U`), and their partition meet is `⊤` (`0_U`). -/
theorem part3_ab_c_a_bc_relations :
    ¬ (part3_ab_c ≤ part3_a_bc) ∧ ¬ (part3_a_bc ≤ part3_ab_c) ∧
      part3_ab_c ⊓ part3_a_bc = ⊥ ∧ partitionMeet part3_ab_c part3_a_bc = ⊤ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_⟩
  · have hmem : (1 : Fin 3) ∈ part3_a_bc.part 0 :=
      Finpartition.part_mono h 0 (by rw [part3_ab_c, Finpartition.mem_part_ker_iff]; decide)
    have hneq : (![0, 1, 1] : Fin 3 → Fin 2) 0 = (![0, 1, 1] : Fin 3 → Fin 2) 1 :=
      Finpartition.mem_part_ker_iff.1 hmem
    revert hneq
    decide
  · have hmem : (2 : Fin 3) ∈ part3_ab_c.part 1 :=
      Finpartition.part_mono h 1 (by rw [part3_a_bc, Finpartition.mem_part_ker_iff]; decide)
    have hneq : (![0, 0, 1] : Fin 3 → Fin 2) 1 = (![0, 0, 1] : Fin 3 → Fin 2) 2 :=
      Finpartition.mem_part_ker_iff.1 hmem
    revert hneq
    decide
  · apply le_antisymm _ bot_le
    refine Finpartition.le_iff_forall_part_subset.2 fun x y hy ↦ ?_
    rw [Finpartition.part_bot (mem_univ x), mem_singleton]
    rw [Finpartition.part_inf, mem_inter, part3_ab_c, part3_a_bc,
      Finpartition.mem_part_ker_iff, Finpartition.mem_part_ker_iff] at hy
    fin_cases x <;> fin_cases y <;> revert hy <;> decide
  · refine le_antisymm le_top (Finpartition.le_iff_forall_part_subset.2 fun x y _ ↦ ?_)
    rw [Finpartition.part_top (mem_univ x)] at *
    rw [mem_part_partitionMeet_iff]
    let r := partitionSetoid part3_ab_c ⊔ partitionSetoid part3_a_bc
    have h01 : r.r 0 1 := le_sup_left (a := partitionSetoid part3_ab_c)
      (b := partitionSetoid part3_a_bc) (by
        rw [partitionSetoid_r_iff, ← part3_ab_c.mem_part_iff_part_eq_part (mem_univ 0) (mem_univ 1),
          part3_ab_c, Finpartition.mem_part_ker_iff]
        decide)
    have h12 : r.r 1 2 := le_sup_right (a := partitionSetoid part3_ab_c)
      (b := partitionSetoid part3_a_bc) (by
        rw [partitionSetoid_r_iff, ← part3_a_bc.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 2),
          part3_a_bc, Finpartition.mem_part_ker_iff]
        decide)
    have h02 : r.r 0 2 := r.trans' h01 h12
    fin_cases x <;> fin_cases y
    · exact r.refl' 0
    · exact h01
    · exact h02
    · exact r.symm' h01
    · exact r.refl' 1
    · exact h12
    · exact r.symm' h02
    · exact r.symm' h12
    · exact r.refl' 2

private def validBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool) : Bool :=
  let (b01, b02, b03, b12, b13, b23) := t
  triValid b01 b02 b12 && triValid b01 b03 b13 && triValid b02 b03 b23 && triValid b12 b13 b23

private def relBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool) (i j : Fin 4) : Bool :=
  let (b01, b02, b03, b12, b13, b23) := t
  match i.1, j.1 with
  | 0, 0 => true
  | 0, 1 => b01
  | 0, 2 => b02
  | 0, 3 => b03
  | 1, 0 => b01
  | 1, 1 => true
  | 1, 2 => b12
  | 1, 3 => b13
  | 2, 0 => b02
  | 2, 1 => b12
  | 2, 2 => true
  | 2, 3 => b23
  | 3, 0 => b03
  | 3, 1 => b13
  | 3, 2 => b23
  | 3, 3 => true
  | _, _ => false

private theorem validBool6_trans_all :
    ∀ (t : Bool × Bool × Bool × Bool × Bool × Bool), validBool6 t = true →
      ∀ (i j k : Fin 4), relBool6 t i j = true → relBool6 t j k = true →
        relBool6 t i k = true := by
  decide

private theorem isEquiv_relBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool)
    (ht : validBool6 t = true) :
    Equivalence fun i j : Fin 4 ↦ relBool6 t i j = true := by
  refine ⟨fun i ↦ ?_, fun {i j} h ↦ ?_, fun {i j k} hij hjk ↦ ?_⟩
  · fin_cases i <;> rfl
  · fin_cases i <;> fin_cases j <;> exact h
  · exact validBool6_trans_all t ht i j k hij hjk

private def setoidBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool)
    (ht : validBool6 t = true) : Setoid (Fin 4) :=
  ⟨fun i j ↦ relBool6 t i j = true, isEquiv_relBool6 t ht⟩

private instance instDecidableRelSetoidBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool)
    (ht : validBool6 t = true) : DecidableRel (setoidBool6 t ht).r :=
  fun i j ↦ inferInstanceAs (Decidable (relBool6 t i j = true))

private theorem decide_mem_part_setoidBool6 (t : Bool × Bool × Bool × Bool × Bool × Bool)
    (ht : validBool6 t = true) (i j : Fin 4) :
    decide (j ∈ (Finpartition.ofSetoid (setoidBool6 t ht)).part i) = relBool6 t i j := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, Finpartition.mem_part_ofSetoid_iff_rel]
  rfl

private theorem validBool6_of_part (P : Finpartition (univ : Finset (Fin 4))) :
    validBool6
      (decide ((1 : Fin 4) ∈ P.part 0), decide ((2 : Fin 4) ∈ P.part 0),
       decide ((3 : Fin 4) ∈ P.part 0), decide ((2 : Fin 4) ∈ P.part 1),
       decide ((3 : Fin 4) ∈ P.part 1), decide ((3 : Fin 4) ∈ P.part 2)) = true := by
  simp only [validBool6, Bool.and_eq_true, triValid_of_part, and_self]

private def finpartitionFin4Equiv :
    Finpartition (univ : Finset (Fin 4)) ≃
      { t : Bool × Bool × Bool × Bool × Bool × Bool // validBool6 t = true } where
  toFun P :=
    ⟨(decide ((1 : Fin 4) ∈ P.part 0), decide ((2 : Fin 4) ∈ P.part 0),
      decide ((3 : Fin 4) ∈ P.part 0), decide ((2 : Fin 4) ∈ P.part 1),
      decide ((3 : Fin 4) ∈ P.part 1), decide ((3 : Fin 4) ∈ P.part 2)),
      validBool6_of_part P⟩
  invFun t := Finpartition.ofSetoid (setoidBool6 t.1 t.2)
  left_inv P := by
    refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
    rw [Finpartition.mem_part_ofSetoid_iff_rel]
    change relBool6 _ x y = true ↔ y ∈ P.part x
    fin_cases x <;> fin_cases y
    · exact iff_of_true rfl (P.mem_part (mem_univ 0))
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · exact iff_of_true rfl (P.mem_part (mem_univ 1))
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · exact iff_of_true rfl (P.mem_part (mem_univ 2))
    · dsimp only [relBool6]; exact decide_eq_true_iff
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · dsimp only [relBool6]; exact decide_eq_true_iff.trans Finpartition.mem_part_comm
    · exact iff_of_true rfl (P.mem_part (mem_univ 3))
  right_inv t := by
    apply Subtype.ext
    rcases t with ⟨⟨b01, b02, b03, b12, b13, b23⟩, ht⟩
    dsimp only
    rw [decide_mem_part_setoidBool6 _ ht 0 1, decide_mem_part_setoidBool6 _ ht 0 2,
      decide_mem_part_setoidBool6 _ ht 0 3, decide_mem_part_setoidBool6 _ ht 1 2,
      decide_mem_part_setoidBool6 _ ht 1 3, decide_mem_part_setoidBool6 _ ht 2 3]
    rfl

/-- There are exactly `15` set partitions of `U = {a, b, c, d}` (`Fin 4`), matching the Bell number
`B_4 = 15` (Figure 4 of the source paper). -/
theorem card_finpartition_fin_four :
    Fintype.card (Finpartition (univ : Finset (Fin 4))) = 15 := by
  rw [Fintype.card_congr finpartitionFin4Equiv]
  decide

/-- The partition `{ac, bd}` (`{{0, 2}, {1, 3}}`) on `Fin 4` (`0 = a, 1 = b, 2 = c, 3 = d`). -/
def part4_ac_bd : Finpartition (univ : Finset (Fin 4)) :=
  Finpartition.ker (![0, 1, 0, 1] : Fin 4 → Fin 2)

/-- The partition `{a, bcd}` (`{{0}, {1, 2, 3}}`) on `Fin 4`. -/
def part4_a_bcd : Finpartition (univ : Finset (Fin 4)) :=
  Finpartition.ker (![0, 1, 1, 1] : Fin 4 → Fin 2)

/-- The partition `{abc, d}` (`{{0, 1, 2}, {3}}`) on `Fin 4`. -/
def part4_abc_d : Finpartition (univ : Finset (Fin 4)) :=
  Finpartition.ker (![0, 0, 0, 1] : Fin 4 → Fin 2)

/-- Definitional unfolding of `part4_abc_d`. -/
theorem part4_abc_d_def :
    part4_abc_d = Finpartition.ker (![0, 0, 0, 1] : Fin 4 → Fin 2) :=
  rfl

/-- The partition `{a, bd, c}` (`{{0}, {1, 3}, {2}}`) on `Fin 4`. -/
def part4_a_bd_c : Finpartition (univ : Finset (Fin 4)) :=
  Finpartition.ker (![0, 1, 2, 1] : Fin 4 → Fin 3)

/-- The partition `{ac, b, d}` (`{{0, 2}, {1}, {3}}`) on `Fin 4`. -/
def part4_ac_b_d : Finpartition (univ : Finset (Fin 4)) :=
  Finpartition.ker (![0, 1, 0, 2] : Fin 4 → Fin 3)

/-- Definitional unfolding of `part4_ac_b_d`. -/
theorem part4_ac_b_d_def :
    part4_ac_b_d = Finpartition.ker (![0, 1, 0, 2] : Fin 4 → Fin 3) :=
  rfl

/-- The blocks of `part4_ac_bd` are `{0, 2}` and `{1, 3}`. -/
theorem parts_part4_ac_bd : part4_ac_bd.parts = {{0, 2}, {1, 3}} := by
  rw [part4_ac_bd, parts_ker_eq_image]
  decide

/-- The blocks of `part4_a_bcd` are `{0}` and `{1, 2, 3}`. -/
theorem parts_part4_a_bcd : part4_a_bcd.parts = {{0}, {1, 2, 3}} := by
  rw [part4_a_bcd, parts_ker_eq_image]
  decide

/-- The blocks of `part4_abc_d` are `{0, 1, 2}` and `{3}`. -/
theorem parts_part4_abc_d : part4_abc_d.parts = {{0, 1, 2}, {3}} := by
  rw [part4_abc_d, parts_ker_eq_image]
  decide

/-- The blocks of `part4_a_bd_c` are `{0}`, `{1, 3}`, and `{2}`. -/
theorem parts_part4_a_bd_c : part4_a_bd_c.parts = {{0}, {1, 3}, {2}} := by
  rw [part4_a_bd_c, parts_ker_eq_image]
  decide

/-- The blocks of `part4_ac_b_d` are `{0, 2}`, `{1}`, and `{3}`. -/
theorem parts_part4_ac_b_d : part4_ac_b_d.parts = {{0, 2}, {1}, {3}} := by
  rw [part4_ac_b_d, parts_ker_eq_image]
  decide

/-- On `Fin 4`, the partition join `{ac, bd} ⊓ {a, bcd}` equals `{a, bd, c}` (Section 3 of the
source paper). -/
theorem part4_ac_bd_inf_a_bcd : part4_ac_bd ⊓ part4_a_bcd = part4_a_bd_c := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [Finpartition.part_inf, mem_inter, part4_ac_bd, part4_a_bcd, part4_a_bd_c,
    Finpartition.mem_part_ker_iff, Finpartition.mem_part_ker_iff, Finpartition.mem_part_ker_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- On `Fin 4`, the partition join `{ac, bd} ⊓ {abc, d}` equals `{ac, b, d}` (Section 5 and
Figure 6 of the source paper). -/
theorem part4_ac_bd_inf_abc_d : part4_ac_bd ⊓ part4_abc_d = part4_ac_b_d := by
  refine Finpartition.ext_of_part fun x _ ↦ Finset.ext fun y ↦ ?_
  rw [Finpartition.part_inf, mem_inter, part4_ac_bd, part4_abc_d, part4_ac_b_d,
    Finpartition.mem_part_ker_iff, Finpartition.mem_part_ker_iff, Finpartition.mem_part_ker_iff]
  fin_cases x <;> fin_cases y <;> decide

/-- The three nontrivial two-block partitions of `Fin 3` in Figure 1 are pairwise distinct. -/
theorem part3_atoms_pairwise_ne :
    part3_ab_c ≠ part3_a_bc ∧ part3_ab_c ≠ part3_ac_b ∧ part3_a_bc ≠ part3_ac_b := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hp := congrArg Finpartition.parts h
    rw [parts_part3_ab_c, parts_part3_a_bc] at hp
    revert hp
    decide
  · have hp := congrArg Finpartition.parts h
    rw [parts_part3_ab_c, parts_part3_ac_b] at hp
    revert hp
    decide
  · have hp := congrArg Finpartition.parts h
    rw [parts_part3_a_bc, parts_part3_ac_b] at hp
    revert hp
    decide

/-- On `Fin 3`, `ditSet part3_ab_c` is a strict subset of `ditSet ⊥` (duality in Table 2). -/
theorem ditSet_part3_ab_c_ssubset_bot :
    ditSet part3_ab_c ⊂ ditSet (⊥ : Finpartition (univ : Finset (Fin 3))) := by
  refine Finset.ssubset_iff_subset_ne.2 ⟨le_iff_ditSet_subset.1 bot_le, fun heq ↦ ?_⟩
  have hmem : ((0 : Fin 3), (1 : Fin 3)) ∈ ditSet (⊥ : Finpartition (univ : Finset (Fin 3))) := by
    rw [ditSet_bot]
    decide
  rw [← heq, part3_ab_c, mem_ditSet_ker_iff] at hmem
  revert hmem
  decide

/-- On `Fin 4`, `{ac, bd}` and `{a, bcd}` are incomparable, their partition meet is `⊤` (`0_U`),
and the distinction sets of `{a, bd, c}` and `{ac, b, d}` equal the corresponding unions of
distinction sets. -/
theorem part4_ac_bd_a_bcd_relations :
    ¬ (part4_ac_bd ≤ part4_a_bcd) ∧ ¬ (part4_a_bcd ≤ part4_ac_bd) ∧
      partitionMeet part4_ac_bd part4_a_bcd = ⊤ ∧
      ditSet part4_a_bd_c = ditSet part4_ac_bd ∪ ditSet part4_a_bcd ∧
      ditSet part4_ac_b_d = ditSet part4_ac_bd ∪ ditSet part4_abc_d := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, ?_, ?_, ?_⟩
  · have hmem : ((0 : Fin 4), (2 : Fin 4)) ∈ inditSet part4_a_bcd :=
      le_iff_inditSet_subset.1 h (by rw [part4_ac_bd, mem_inditSet_ker_iff]; decide)
    rw [part4_a_bcd, mem_inditSet_ker_iff] at hmem
    revert hmem
    decide
  · have hmem : ((1 : Fin 4), (2 : Fin 4)) ∈ inditSet part4_ac_bd :=
      le_iff_inditSet_subset.1 h (by rw [part4_a_bcd, mem_inditSet_ker_iff]; decide)
    rw [part4_ac_bd, mem_inditSet_ker_iff] at hmem
    revert hmem
    decide
  · refine le_antisymm le_top (Finpartition.le_iff_forall_part_subset.2 fun x y _ ↦ ?_)
    rw [Finpartition.part_top (mem_univ x)] at *
    rw [mem_part_partitionMeet_iff]
    let r := partitionSetoid part4_ac_bd ⊔ partitionSetoid part4_a_bcd
    have h02 : r.r 0 2 := le_sup_left (a := partitionSetoid part4_ac_bd)
      (b := partitionSetoid part4_a_bcd) (by
        rw [partitionSetoid_r_iff,
          ← part4_ac_bd.mem_part_iff_part_eq_part (mem_univ 0) (mem_univ 2),
          part4_ac_bd, Finpartition.mem_part_ker_iff]
        decide)
    have h12 : r.r 1 2 := le_sup_right (a := partitionSetoid part4_ac_bd)
      (b := partitionSetoid part4_a_bcd) (by
        rw [partitionSetoid_r_iff,
          ← part4_a_bcd.mem_part_iff_part_eq_part (mem_univ 1) (mem_univ 2),
          part4_a_bcd, Finpartition.mem_part_ker_iff]
        decide)
    have h23 : r.r 2 3 := le_sup_right (a := partitionSetoid part4_ac_bd)
      (b := partitionSetoid part4_a_bcd) (by
        rw [partitionSetoid_r_iff,
          ← part4_a_bcd.mem_part_iff_part_eq_part (mem_univ 2) (mem_univ 3),
          part4_a_bcd, Finpartition.mem_part_ker_iff]
        decide)
    have h01 : r.r 0 1 := r.trans' h02 (r.symm' h12)
    have h03 : r.r 0 3 := r.trans' h02 h23
    have h13 : r.r 1 3 := r.trans' h12 h23
    fin_cases x <;> fin_cases y
    · exact r.refl' 0
    · exact h01
    · exact h02
    · exact h03
    · exact r.symm' h01
    · exact r.refl' 1
    · exact h12
    · exact h13
    · exact r.symm' h02
    · exact r.symm' h12
    · exact r.refl' 2
    · exact h23
    · exact r.symm' h03
    · exact r.symm' h13
    · exact r.symm' h23
    · exact r.refl' 3
  · rw [← part4_ac_bd_inf_a_bcd, ditSet_inf]
  · rw [← part4_ac_bd_inf_abc_d, ditSet_inf]

end ConcreteExamples

end Papers.arxiv_2208_00384

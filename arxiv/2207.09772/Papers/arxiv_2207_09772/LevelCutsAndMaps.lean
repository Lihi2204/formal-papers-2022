module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abbas Taherpour, Shaban Ghalandarzadeh,
   Parastoo Malakooti Rad, Parvin Safari, "On Radical of Intuitionistic Fuzzy Primary
   Submodule", arXiv:2207.09772 (v1), https://arxiv.org/abs/2207.09772, DOI:
   https://doi.org/10.1155/2022/1332239. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_09772.Defs

import Mathlib.Data.Set.Finite.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Linarith

/-!
# The `sup` Property, Level Cuts, Support Submodules, and Homomorphic Maps

This module develops the `sup` property, finite-valuedness, countable sup/inf attainment lemmas,
`(α, β)`-level cuts (non-strict and strict), support submodules, homomorphic images `f(A)`,
inverse images `f⁻¹(B)`, and constancy on `LinearMap.ker f` for intuitionistic fuzzy submodules.

## Main declarations

- `Papers.arxiv_2207_09772.HasSupProperty`, `Papers.arxiv_2207_09772.IsFiniteValued`,
  `Papers.arxiv_2207_09772.HasSupProperty.exists_iSup_sInf_eq`,
  `Papers.arxiv_2207_09772.HasSupProperty.exists_iInf_sSup_eq`,
  `Papers.arxiv_2207_09772.IsFiniteValued.exists_iSup_sInf_eq`,
  `Papers.arxiv_2207_09772.IsFiniteValued.exists_iInf_sSup_eq`.
- `Papers.arxiv_2207_09772.levelCutSet`, `Papers.arxiv_2207_09772.strictLevelCutSet`,
  `Papers.arxiv_2207_09772.levelCutSubmodule`,
  `Papers.arxiv_2207_09772.strictLevelCutSubmodule`,
  `Papers.arxiv_2207_09772.ifSupportSet`, `Papers.arxiv_2207_09772.ifSupportSubmodule`.
- `Papers.arxiv_2207_09772.ifImage`, `Papers.arxiv_2207_09772.ifPreimage`,
  `Papers.arxiv_2207_09772.isIFSubmodule_ifImage`,
  `Papers.arxiv_2207_09772.isIFSubmodule_ifPreimage`,
  `Papers.arxiv_2207_09772.IsConstOnKer`,
  `Papers.arxiv_2207_09772.isConstOnKer_iff_eq_one_zero`,
  `Papers.arxiv_2207_09772.IsConstOnKer.eq_of_map_eq`,
  `Papers.arxiv_2207_09772.IsConstOnKer.ifImage_apply`.

## Source correspondence

All anchors refer to `arXiv:2207.09772v1`
(`ON_RADICAL_OF_INTUITIONISTIC_FUZZY_PRIMARY_SUBMODULE.tex`):

- Definition (L317-319): `HasSupProperty`; finite-valuedness (L602-604): `IsFiniteValued`.
- Definition (L320-321, L343): `levelCutSet`, `strictLevelCutSet`, `levelCutSubmodule`,
  `strictLevelCutSubmodule`.
- Definition (L401-418) and first part of Theorem (, L425-443): `ifImage`,
  `ifPreimage`, `isIFSubmodule_ifImage`, `isIFSubmodule_ifPreimage`.
- Definition (L624-626): `ifSupportSet`, `ifSupportSubmodule`.
- Kernel constancy (L816-844): `IsConstOnKer`, `isConstOnKer_iff_eq_one_zero`,
  `IsConstOnKer.eq_of_map_eq`, `IsConstOnKer.ifImage_apply`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_09772

open IntuitionisticFuzzy

/-! ### The `sup` property, finite-valuedness, and attainment lemmas -/

section SupProperty

variable {X : Type*}

/-- An intuitionistic fuzzy subset `A` of `X` has the `sup` property if every nonempty subset
`Y ⊆ X` contains an element `y₀ ∈ Y` simultaneously attaining `sSup (A.mem '' Y)` and
`sInf (A.nonMem '' Y)`. -/
def HasSupProperty (A : AIFS X) : Prop :=
  ∀ Y : Set X, Y.Nonempty →
    ∃ y₀ ∈ Y, sSup (A.mem '' Y) = A.mem y₀ ∧ sInf (A.nonMem '' Y) = A.nonMem y₀

@[simp]
lemma hasSupProperty_iff {A : AIFS X} :
    HasSupProperty A ↔
      ∀ Y : Set X, Y.Nonempty →
        ∃ y₀ ∈ Y, sSup (A.mem '' Y) = A.mem y₀ ∧ sInf (A.nonMem '' Y) = A.nonMem y₀ :=
  Iff.rfl

/-- An intuitionistic fuzzy subset `A` of `X` is finite-valued if both `Set.range A.mem` and
`Set.range A.nonMem` are finite sets. -/
def IsFiniteValued (A : AIFS X) : Prop :=
  (Set.range A.mem).Finite ∧ (Set.range A.nonMem).Finite

@[simp]
lemma isFiniteValued_iff {A : AIFS X} :
    IsFiniteValued A ↔ (Set.range A.mem).Finite ∧ (Set.range A.nonMem).Finite :=
  Iff.rfl

private lemma finite_csSup_mem {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sSup s ∈ s := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have hmem := hne'.csSup_mem
  rw [Set.Finite.coe_toFinset] at hmem
  exact hfin.mem_toFinset.mp hmem

private lemma finite_csInf_mem {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) :
    sInf s ∈ s := by
  classical
  have hne' : hfin.toFinset.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨x, hfin.mem_toFinset.mpr hx⟩
  have hmem := hne'.csInf_mem
  rw [Set.Finite.coe_toFinset] at hmem
  exact hfin.mem_toFinset.mp hmem

/-- Under `HasSupProperty A`, any countable supremum of infima `⨆ n, sInf (A.mem '' S n)` over
nonempty subsets `S n ⊆ X` is attained at some `n₁ : ℕ`. -/
theorem HasSupProperty.exists_iSup_sInf_eq {A : AIFS X} (hA : HasSupProperty A)
    (S : ℕ → Set X) (hS : ∀ n, (S n).Nonempty) :
    ∃ n₁ : ℕ, (⨆ n : ℕ, sInf (A.mem '' S n)) = sInf (A.mem '' S n₁) := by
  let c : ℕ → ℝ := fun n ↦ sInf (A.mem '' S n)
  have hc_bdd : BddAbove (Set.range c) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := hS n
    have hbdd_n : BddBelow (A.mem '' S n) :=
      ⟨0, by rintro _ ⟨y, -, rfl⟩; exact A.mem_nonneg y⟩
    exact (csInf_le hbdd_n ⟨x, hx, rfl⟩).trans (A.mem_le_one x)
  by_contra h
  push Not at h
  have hlt : ∀ n : ℕ, c n < ⨆ k : ℕ, c k :=
    fun n ↦ lt_of_le_of_ne (le_ciSup hc_bdd n) (Ne.symm (h n))
  have hstep : ∀ n : ℕ, ∃ k : ℕ, c n < c k := fun n ↦ exists_lt_of_lt_ciSup (hlt n)
  let next : ℕ → ℕ := fun n ↦ Classical.choose (hstep n)
  have hnext : ∀ n : ℕ, c n < c (next n) := fun n ↦ Classical.choose_spec (hstep n)
  let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ acc ↦ next acc) k
  have hidx : ∀ k : ℕ, c (idx k) < c (idx (k + 1)) := fun k ↦ hnext (idx k)
  have hpick : ∀ k : ℕ, ∃ x ∈ S (idx k), A.mem x < c (idx (k + 1)) := by
    intro k
    obtain ⟨t, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_csInf_lt ((hS (idx k)).image A.mem) (hidx k)
    exact ⟨x, hx, ht⟩
  let seq : ℕ → X := fun k ↦ Classical.choose (hpick k)
  have hseq_mem : ∀ k : ℕ, seq k ∈ S (idx k) := fun k ↦ (Classical.choose_spec (hpick k)).1
  have hseq_lt : ∀ k : ℕ, A.mem (seq k) < c (idx (k + 1)) :=
    fun k ↦ (Classical.choose_spec (hpick k)).2
  have hseq_strict : ∀ k : ℕ, A.mem (seq k) < A.mem (seq (k + 1)) := by
    intro k
    have hbdd_k : BddBelow (A.mem '' S (idx (k + 1))) :=
      ⟨0, by rintro _ ⟨y, -, rfl⟩; exact A.mem_nonneg y⟩
    exact (hseq_lt k).trans_le (csInf_le hbdd_k ⟨seq (k + 1), hseq_mem (k + 1), rfl⟩)
  obtain ⟨y₀, ⟨k, rfl⟩, hy₀, -⟩ := hA (Set.range seq) ⟨seq 0, 0, rfl⟩
  have hbddY : BddAbove (A.mem '' Set.range seq) :=
    ⟨1, by rintro _ ⟨x, -, rfl⟩; exact A.mem_le_one x⟩
  have hle : A.mem (seq (k + 1)) ≤ A.mem (seq k) := by
    rw [← hy₀]
    exact le_csSup hbddY ⟨seq (k + 1), ⟨k + 1, rfl⟩, rfl⟩
  linarith [hseq_strict k]

/-- Under `HasSupProperty A`, any countable infimum of suprema `⨅ n, sSup (A.nonMem '' S n)` over
nonempty subsets `S n ⊆ X` is attained at some `n₂ : ℕ`. -/
theorem HasSupProperty.exists_iInf_sSup_eq {A : AIFS X} (hA : HasSupProperty A)
    (S : ℕ → Set X) (hS : ∀ n, (S n).Nonempty) :
    ∃ n₂ : ℕ, (⨅ n : ℕ, sSup (A.nonMem '' S n)) = sSup (A.nonMem '' S n₂) := by
  let d : ℕ → ℝ := fun n ↦ sSup (A.nonMem '' S n)
  have hd_bdd : BddBelow (Set.range d) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨n, rfl⟩
    obtain ⟨x, hx⟩ := hS n
    have hbdd_n : BddAbove (A.nonMem '' S n) :=
      ⟨1, by rintro _ ⟨y, -, rfl⟩; exact A.nonMem_le_one y⟩
    exact (A.nonMem_nonneg x).trans (le_csSup hbdd_n ⟨x, hx, rfl⟩)
  by_contra h
  push Not at h
  have hlt : ∀ n : ℕ, ⨅ k : ℕ, d k < d n :=
    fun n ↦ lt_of_le_of_ne (ciInf_le hd_bdd n) (h n)
  have hstep : ∀ n : ℕ, ∃ k : ℕ, d k < d n := fun n ↦ exists_lt_of_ciInf_lt (hlt n)
  let next : ℕ → ℕ := fun n ↦ Classical.choose (hstep n)
  have hnext : ∀ n : ℕ, d (next n) < d n := fun n ↦ Classical.choose_spec (hstep n)
  let idx : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun _ acc ↦ next acc) k
  have hidx : ∀ k : ℕ, d (idx (k + 1)) < d (idx k) := fun k ↦ hnext (idx k)
  have hpick : ∀ k : ℕ, ∃ x ∈ S (idx k), d (idx (k + 1)) < A.nonMem x := by
    intro k
    obtain ⟨t, ⟨x, hx, rfl⟩, ht⟩ := exists_lt_of_lt_csSup ((hS (idx k)).image A.nonMem) (hidx k)
    exact ⟨x, hx, ht⟩
  let seq : ℕ → X := fun k ↦ Classical.choose (hpick k)
  have hseq_mem : ∀ k : ℕ, seq k ∈ S (idx k) := fun k ↦ (Classical.choose_spec (hpick k)).1
  have hseq_gt : ∀ k : ℕ, d (idx (k + 1)) < A.nonMem (seq k) :=
    fun k ↦ (Classical.choose_spec (hpick k)).2
  have hseq_strict : ∀ k : ℕ, A.nonMem (seq (k + 1)) < A.nonMem (seq k) := by
    intro k
    have hbdd_k : BddAbove (A.nonMem '' S (idx (k + 1))) :=
      ⟨1, by rintro _ ⟨y, -, rfl⟩; exact A.nonMem_le_one y⟩
    exact (le_csSup hbdd_k ⟨seq (k + 1), hseq_mem (k + 1), rfl⟩).trans_lt (hseq_gt k)
  obtain ⟨y₀, ⟨k, rfl⟩, -, hy₀⟩ := hA (Set.range seq) ⟨seq 0, 0, rfl⟩
  have hbddY : BddBelow (A.nonMem '' Set.range seq) :=
    ⟨0, by rintro _ ⟨x, -, rfl⟩; exact A.nonMem_nonneg x⟩
  have hle : A.nonMem (seq k) ≤ A.nonMem (seq (k + 1)) := by
    rw [← hy₀]
    exact csInf_le hbddY ⟨seq (k + 1), ⟨k + 1, rfl⟩, rfl⟩
  linarith [hseq_strict k]

/-- For a finite-valued AIFS `A`, any countable supremum of infima `⨆ n, sInf (A.mem '' S n)` over
nonempty subsets `S n ⊆ X` is attained at some `n₁ : ℕ`. -/
theorem IsFiniteValued.exists_iSup_sInf_eq {A : AIFS X} (hA : IsFiniteValued A)
    (S : ℕ → Set X) (hS : ∀ n, (S n).Nonempty) :
    ∃ n₁ : ℕ, (⨆ n : ℕ, sInf (A.mem '' S n)) = sInf (A.mem '' S n₁) := by
  have hsub : Set.range (fun n : ℕ ↦ sInf (A.mem '' S n)) ⊆ Set.range A.mem := by
    rintro _ ⟨n, rfl⟩
    have hfin : (A.mem '' S n).Finite := hA.1.subset (Set.image_subset_range A.mem (S n))
    exact Set.image_subset_range A.mem (S n) (finite_csInf_mem hfin ((hS n).image A.mem))
  have hfin_range : (Set.range (fun n : ℕ ↦ sInf (A.mem '' S n))).Finite := hA.1.subset hsub
  obtain ⟨n₁, hn₁⟩ := finite_csSup_mem hfin_range (Set.range_nonempty _)
  exact ⟨n₁, hn₁.symm⟩

/-- For a finite-valued AIFS `A`, any countable infimum of suprema `⨅ n, sSup (A.nonMem '' S n)`
over nonempty subsets `S n ⊆ X` is attained at some `n₂ : ℕ`. -/
theorem IsFiniteValued.exists_iInf_sSup_eq {A : AIFS X} (hA : IsFiniteValued A)
    (S : ℕ → Set X) (hS : ∀ n, (S n).Nonempty) :
    ∃ n₂ : ℕ, (⨅ n : ℕ, sSup (A.nonMem '' S n)) = sSup (A.nonMem '' S n₂) := by
  have hsub : Set.range (fun n : ℕ ↦ sSup (A.nonMem '' S n)) ⊆ Set.range A.nonMem := by
    rintro _ ⟨n, rfl⟩
    have hfin : (A.nonMem '' S n).Finite := hA.2.subset (Set.image_subset_range A.nonMem (S n))
    exact Set.image_subset_range A.nonMem (S n) (finite_csSup_mem hfin ((hS n).image A.nonMem))
  have hfin_range : (Set.range (fun n : ℕ ↦ sSup (A.nonMem '' S n))).Finite := hA.2.subset hsub
  obtain ⟨n₂, hn₂⟩ := finite_csInf_mem hfin_range (Set.range_nonempty _)
  exact ⟨n₂, hn₂.symm⟩

end SupProperty

/-! ### Level cuts and support submodules -/

section LevelCuts

/-- The `(α, β)`-cut set `{ x : X | α ≤ A.mem x ∧ A.nonMem x ≤ β }` of an AIFS `A`. -/
def levelCutSet {X : Type*} (A : AIFS X) (α β : ℝ) : Set X :=
  { x : X | α ≤ A.mem x ∧ A.nonMem x ≤ β }

@[simp]
lemma mem_levelCutSet {X : Type*} {A : AIFS X} {α β : ℝ} {x : X} :
    x ∈ levelCutSet A α β ↔ α ≤ A.mem x ∧ A.nonMem x ≤ β :=
  Iff.rfl

/-- The strict `(α, β)`-cut set `{ x : X | α < A.mem x ∧ A.nonMem x < β }` of an AIFS `A`. -/
def strictLevelCutSet {X : Type*} (A : AIFS X) (α β : ℝ) : Set X :=
  { x : X | α < A.mem x ∧ A.nonMem x < β }

@[simp]
lemma mem_strictLevelCutSet {X : Type*} {A : AIFS X} {α β : ℝ} {x : X} :
    x ∈ strictLevelCutSet A α β ↔ α < A.mem x ∧ A.nonMem x < β :=
  Iff.rfl

/-- The `(α, β)`-level cut of an intuitionistic fuzzy submodule `A` as a `Submodule R M`
(for `α ≤ 1` and `0 ≤ β`). -/
def levelCutSubmodule (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) (hA : IsIFSubmodule R A) {α β : ℝ} (hα : α ≤ 1) (hβ : 0 ≤ β) :
    Submodule R M where
  carrier := levelCutSet A α β
  zero_mem' := ⟨by rw [hA.mem_zero]; exact hα, by rw [hA.nonMem_zero]; exact hβ⟩
  add_mem' hx hy := ⟨(le_inf hx.1 hy.1).trans (hA.mem_add _ _),
    (hA.nonMem_add _ _).trans (sup_le hx.2 hy.2)⟩
  smul_mem' r _ hx := ⟨hx.1.trans (hA.mem_smul r _),
    (hA.nonMem_smul r _).trans hx.2⟩

@[simp]
lemma mem_levelCutSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A : AIFS M} {hA : IsIFSubmodule R A} {α β : ℝ} {hα : α ≤ 1} {hβ : 0 ≤ β} {x : M} :
    x ∈ levelCutSubmodule R A hA hα hβ ↔ α ≤ A.mem x ∧ A.nonMem x ≤ β :=
  Iff.rfl

/-- The strict `(α, β)`-level cut of an intuitionistic fuzzy submodule `A` as a `Submodule R M`
(for `α < 1` and `0 < β`). -/
def strictLevelCutSubmodule (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) (hA : IsIFSubmodule R A) {α β : ℝ} (hα : α < 1) (hβ : 0 < β) :
    Submodule R M where
  carrier := strictLevelCutSet A α β
  zero_mem' := ⟨by rw [hA.mem_zero]; exact hα, by rw [hA.nonMem_zero]; exact hβ⟩
  add_mem' hx hy := ⟨(lt_inf_iff.mpr ⟨hx.1, hy.1⟩).trans_le (hA.mem_add _ _),
    (hA.nonMem_add _ _).trans_lt (sup_lt_iff.mpr ⟨hx.2, hy.2⟩)⟩
  smul_mem' r _ hx := ⟨hx.1.trans_le (hA.mem_smul r _),
    (hA.nonMem_smul r _).trans_lt hx.2⟩

@[simp]
lemma mem_strictLevelCutSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A : AIFS M} {hA : IsIFSubmodule R A} {α β : ℝ} {hα : α < 1} {hβ : 0 < β} {x : M} :
    x ∈ strictLevelCutSubmodule R A hA hα hβ ↔ α < A.mem x ∧ A.nonMem x < β :=
  Iff.rfl

/-- The support set `A* = { x : X | 0 < A.mem x ∧ A.nonMem x < 1 }` of an AIFS `A`. -/
def ifSupportSet {X : Type*} (A : AIFS X) : Set X :=
  strictLevelCutSet A 0 1

@[simp]
lemma mem_ifSupportSet {X : Type*} {A : AIFS X} {x : X} :
    x ∈ ifSupportSet A ↔ 0 < A.mem x ∧ A.nonMem x < 1 :=
  Iff.rfl

/-- The support `A*` of an intuitionistic fuzzy submodule `A` as a `Submodule R M`. -/
def ifSupportSubmodule (R : Type*) [Ring R] {M : Type*} [AddCommGroup M] [Module R M]
    (A : AIFS M) (hA : IsIFSubmodule R A) : Submodule R M :=
  strictLevelCutSubmodule R A hA zero_lt_one zero_lt_one

@[simp]
lemma mem_ifSupportSubmodule {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]
    {A : AIFS M} {hA : IsIFSubmodule R A} {x : M} :
    x ∈ ifSupportSubmodule R A hA ↔ 0 < A.mem x ∧ A.nonMem x < 1 :=
  Iff.rfl

end LevelCuts

/-! ### Images, preimages, and constancy on kernels -/

section Maps

variable {R M N : Type*}

/-- The image `f(A)` of an intuitionistic fuzzy subset `A` of `M` under `f : M → N`, taking value
`(⨆_{x ∈ f⁻¹(y)} μ_A(x), ⨅_{x ∈ f⁻¹(y)} ν_A(x))` on `Set.range f` and `(0, 1)` outside
`Set.range f`. -/
noncomputable def ifImage (f : M → N) (A : AIFS M) : AIFS N where
  mem y := by classical exact
    if (f ⁻¹' {y}).Nonempty then sSup (A.mem '' (f ⁻¹' {y})) else 0
  nonMem y := by classical exact
    if (f ⁻¹' {y}).Nonempty then sInf (A.nonMem '' (f ⁻¹' {y})) else 1
  mem_nonneg y := by
    classical
    split_ifs with hy
    · obtain ⟨x, hx⟩ := hy
      have hbdd : BddAbove (A.mem '' (f ⁻¹' {y})) :=
        ⟨1, by rintro _ ⟨u, -, rfl⟩; exact A.mem_le_one u⟩
      exact (A.mem_nonneg x).trans (le_csSup hbdd ⟨x, hx, rfl⟩)
    · exact le_refl 0
  nonMem_nonneg y := by
    classical
    split_ifs with hy
    · exact le_csInf (hy.image A.nonMem) (by rintro _ ⟨u, -, rfl⟩; exact A.nonMem_nonneg u)
    · exact zero_le_one
  mem_add_nonMem_le_one y := by
    classical
    split_ifs with hy
    · let S : Set (ℝ × ℝ) := (fun x ↦ (A.mem x, A.nonMem x)) '' (f ⁻¹' {y})
      have hS : S.Nonempty := hy.image _
      have hfst : Prod.fst '' S = A.mem '' (f ⁻¹' {y}) := by
        ext t; simp [S]
      have hsnd : Prod.snd '' S = A.nonMem '' (f ⁻¹' {y}) := by
        ext t; simp [S]
      rw [← hfst, ← hsnd]
      refine sSup_add_sInf_le_one_of_set hS ?_ ?_
      · rintro _ ⟨x, -, rfl⟩; exact A.nonMem_nonneg x
      · rintro _ ⟨x, -, rfl⟩; exact A.mem_add_nonMem_le_one x
    · norm_num

/-- Membership grade of `ifImage f A` at `y` when the fiber `f ⁻¹' {y}` is nonempty. -/
lemma ifImage_mem_of_nonempty {f : M → N} {A : AIFS M} {y : N} (hy : (f ⁻¹' {y}).Nonempty) :
    (ifImage f A).mem y = sSup (A.mem '' (f ⁻¹' {y})) := by
  classical
  change (if (f ⁻¹' {y}).Nonempty then sSup (A.mem '' (f ⁻¹' {y})) else 0) = _
  exact ite_eq_left hy

/-- Non-membership grade of `ifImage f A` at `y` when the fiber `f ⁻¹' {y}` is nonempty. -/
lemma ifImage_nonMem_of_nonempty {f : M → N} {A : AIFS M} {y : N} (hy : (f ⁻¹' {y}).Nonempty) :
    (ifImage f A).nonMem y = sInf (A.nonMem '' (f ⁻¹' {y})) := by
  classical
  change (if (f ⁻¹' {y}).Nonempty then sInf (A.nonMem '' (f ⁻¹' {y})) else 1) = _
  exact ite_eq_left hy

/-- Membership grade of `ifImage f A` at `y` when the fiber `f ⁻¹' {y}` is empty. -/
lemma ifImage_mem_of_empty {f : M → N} {A : AIFS M} {y : N} (hy : f ⁻¹' {y} = ∅) :
    (ifImage f A).mem y = 0 := by
  classical
  change (if (f ⁻¹' {y}).Nonempty then sSup (A.mem '' (f ⁻¹' {y})) else 0) = 0
  exact ite_eq_right (by rw [hy]; exact Set.not_nonempty_empty)

/-- Non-membership grade of `ifImage f A` at `y` when the fiber `f ⁻¹' {y}` is empty. -/
lemma ifImage_nonMem_of_empty {f : M → N} {A : AIFS M} {y : N} (hy : f ⁻¹' {y} = ∅) :
    (ifImage f A).nonMem y = 1 := by
  classical
  change (if (f ⁻¹' {y}).Nonempty then sInf (A.nonMem '' (f ⁻¹' {y})) else 1) = 1
  exact ite_eq_right (by rw [hy]; exact Set.not_nonempty_empty)

/-- At any image point `f x`, `A.mem x ≤ (ifImage f A).mem (f x)`. -/
lemma mem_le_ifImage_mem (f : M → N) (A : AIFS M) (x : M) :
    A.mem x ≤ (ifImage f A).mem (f x) := by
  rw [ifImage_mem_of_nonempty ⟨x, rfl⟩]
  have hbdd : BddAbove (A.mem '' (f ⁻¹' {f x})) :=
    ⟨1, by rintro _ ⟨u, -, rfl⟩; exact A.mem_le_one u⟩
  exact le_csSup hbdd ⟨x, rfl, rfl⟩

/-- At any image point `f x`, `(ifImage f A).nonMem (f x) ≤ A.nonMem x`. -/
lemma ifImage_nonMem_le_nonMem (f : M → N) (A : AIFS M) (x : M) :
    (ifImage f A).nonMem (f x) ≤ A.nonMem x := by
  rw [ifImage_nonMem_of_nonempty ⟨x, rfl⟩]
  have hbdd : BddBelow (A.nonMem '' (f ⁻¹' {f x})) :=
    ⟨0, by rintro _ ⟨u, -, rfl⟩; exact A.nonMem_nonneg u⟩
  exact csInf_le hbdd ⟨x, rfl, rfl⟩

/-- The inverse image `f⁻¹(B)` of an intuitionistic fuzzy subset `B` of `N` under `f : M → N`,
defined by `f⁻¹(B)(x) = (μ_B(f x), ν_B(f x))`. -/
def ifPreimage (f : M → N) (B : AIFS N) : AIFS M where
  mem x := B.mem (f x)
  nonMem x := B.nonMem (f x)
  mem_nonneg x := B.mem_nonneg (f x)
  nonMem_nonneg x := B.nonMem_nonneg (f x)
  mem_add_nonMem_le_one x := B.mem_add_nonMem_le_one (f x)

@[simp]
lemma ifPreimage_mem (f : M → N) (B : AIFS N) (x : M) :
    (ifPreimage f B).mem x = B.mem (f x) := by
  rfl

@[simp]
lemma ifPreimage_nonMem (f : M → N) (B : AIFS N) (x : M) :
    (ifPreimage f B).nonMem x = B.nonMem (f x) := by
  rfl

/-- The homomorphic image `ifImage f A` of an intuitionistic fuzzy submodule `A` under an
`R`-linear map `f : M →ₗ[R] N` is an intuitionistic fuzzy submodule of `N`. -/
theorem isIFSubmodule_ifImage [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsIFSubmodule R (ifImage f A) := by
  rw [isIFSubmodule_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply le_antisymm ((ifImage f A).mem_le_one 0)
    have h0 := mem_le_ifImage_mem f A 0
    rwa [map_zero, hA.mem_zero] at h0
  · apply le_antisymm _ ((ifImage f A).nonMem_nonneg 0)
    have h0 := ifImage_nonMem_le_nonMem f A 0
    rwa [map_zero, hA.nonMem_zero] at h0
  · intro y₁ y₂
    by_cases h1 : (f ⁻¹' {y₁}).Nonempty
    · by_cases h2 : (f ⁻¹' {y₂}).Nonempty
      · obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₂, hx₂⟩ := h2
        have hx₁' : f x₁ = y₁ := hx₁
        have hx₂' : f x₂ = y₂ := hx₂
        have h12 : (f ⁻¹' {y₁ + y₂}).Nonempty :=
          ⟨x₁ + x₂, by change f (x₁ + x₂) = y₁ + y₂; rw [map_add, hx₁', hx₂']⟩
        rw [ifImage_mem_of_nonempty ⟨x₁, hx₁⟩, ifImage_mem_of_nonempty ⟨x₂, hx₂⟩,
          ifImage_mem_of_nonempty h12]
        refine le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
        rw [lt_inf_iff] at ht
        have hne1 : (A.mem '' (f ⁻¹' {y₁})).Nonempty := ⟨A.mem x₁, x₁, hx₁, rfl⟩
        have hne2 : (A.mem '' (f ⁻¹' {y₂})).Nonempty := ⟨A.mem x₂, x₂, hx₂, rfl⟩
        obtain ⟨_, ⟨u₁, hu₁, rfl⟩, ht1⟩ := exists_lt_of_lt_csSup hne1 ht.1
        obtain ⟨_, ⟨u₂, hu₂, rfl⟩, ht2⟩ := exists_lt_of_lt_csSup hne2 ht.2
        have hu₁' : f u₁ = y₁ := hu₁
        have hu₂' : f u₂ = y₂ := hu₂
        have hbdd : BddAbove (A.mem '' (f ⁻¹' {y₁ + y₂})) :=
          ⟨1, by rintro _ ⟨u, -, rfl⟩; exact A.mem_le_one u⟩
        have hu12 : u₁ + u₂ ∈ f ⁻¹' {y₁ + y₂} := by
          change f (u₁ + u₂) = y₁ + y₂; rw [map_add, hu₁', hu₂']
        exact (le_inf ht1.le ht2.le).trans
          ((hA.mem_add u₁ u₂).trans (le_csSup hbdd ⟨u₁ + u₂, hu12, rfl⟩))
      · rw [ifImage_mem_of_empty (Set.not_nonempty_iff_eq_empty.mp h2)]
        exact inf_le_right.trans ((ifImage f A).mem_nonneg (y₁ + y₂))
    · rw [ifImage_mem_of_empty (Set.not_nonempty_iff_eq_empty.mp h1)]
      exact inf_le_left.trans ((ifImage f A).mem_nonneg (y₁ + y₂))
  · intro y₁ y₂
    by_cases h1 : (f ⁻¹' {y₁}).Nonempty
    · by_cases h2 : (f ⁻¹' {y₂}).Nonempty
      · obtain ⟨x₁, hx₁⟩ := h1
        obtain ⟨x₂, hx₂⟩ := h2
        have hx₁' : f x₁ = y₁ := hx₁
        have hx₂' : f x₂ = y₂ := hx₂
        have h12 : (f ⁻¹' {y₁ + y₂}).Nonempty :=
          ⟨x₁ + x₂, by change f (x₁ + x₂) = y₁ + y₂; rw [map_add, hx₁', hx₂']⟩
        rw [ifImage_nonMem_of_nonempty ⟨x₁, hx₁⟩, ifImage_nonMem_of_nonempty ⟨x₂, hx₂⟩,
          ifImage_nonMem_of_nonempty h12]
        refine le_of_forall_gt_imp_ge_of_dense fun t ht ↦ ?_
        rw [sup_lt_iff] at ht
        have hne1 : (A.nonMem '' (f ⁻¹' {y₁})).Nonempty := ⟨A.nonMem x₁, x₁, hx₁, rfl⟩
        have hne2 : (A.nonMem '' (f ⁻¹' {y₂})).Nonempty := ⟨A.nonMem x₂, x₂, hx₂, rfl⟩
        obtain ⟨_, ⟨u₁, hu₁, rfl⟩, ht1⟩ := exists_lt_of_csInf_lt hne1 ht.1
        obtain ⟨_, ⟨u₂, hu₂, rfl⟩, ht2⟩ := exists_lt_of_csInf_lt hne2 ht.2
        have hu₁' : f u₁ = y₁ := hu₁
        have hu₂' : f u₂ = y₂ := hu₂
        have hbdd : BddBelow (A.nonMem '' (f ⁻¹' {y₁ + y₂})) :=
          ⟨0, by rintro _ ⟨u, -, rfl⟩; exact A.nonMem_nonneg u⟩
        have hu12 : u₁ + u₂ ∈ f ⁻¹' {y₁ + y₂} := by
          change f (u₁ + u₂) = y₁ + y₂; rw [map_add, hu₁', hu₂']
        exact (csInf_le hbdd ⟨u₁ + u₂, hu12, rfl⟩).trans
          ((hA.nonMem_add u₁ u₂).trans (sup_le ht1.le ht2.le))
      · rw [ifImage_nonMem_of_empty (Set.not_nonempty_iff_eq_empty.mp h2)]
        exact ((ifImage f A).nonMem_le_one (y₁ + y₂)).trans le_sup_right
    · rw [ifImage_nonMem_of_empty (Set.not_nonempty_iff_eq_empty.mp h1)]
      exact ((ifImage f A).nonMem_le_one (y₁ + y₂)).trans le_sup_left
  · intro r y
    by_cases hy : (f ⁻¹' {y}).Nonempty
    · rw [ifImage_mem_of_nonempty hy]
      refine csSup_le (hy.image A.mem) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : f x = y := hx
      have hfx : f (r • x) = r • y := by rw [map_smul, hx']
      have hle : A.mem (r • x) ≤ (ifImage f A).mem (r • y) := by
        rw [← hfx]; exact mem_le_ifImage_mem f A (r • x)
      exact (hA.mem_smul r x).trans hle
    · rw [ifImage_mem_of_empty (Set.not_nonempty_iff_eq_empty.mp hy)]
      exact (ifImage f A).mem_nonneg (r • y)
  · intro r y
    by_cases hy : (f ⁻¹' {y}).Nonempty
    · rw [ifImage_nonMem_of_nonempty hy]
      refine le_csInf (hy.image A.nonMem) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hx' : f x = y := hx
      have hfx : f (r • x) = r • y := by rw [map_smul, hx']
      have hle : (ifImage f A).nonMem (r • y) ≤ A.nonMem (r • x) := by
        rw [← hfx]; exact ifImage_nonMem_le_nonMem f A (r • x)
      exact hle.trans (hA.nonMem_smul r x)
    · rw [ifImage_nonMem_of_empty (Set.not_nonempty_iff_eq_empty.mp hy)]
      exact (ifImage f A).nonMem_le_one (r • y)

/-- The inverse image `ifPreimage f B` of an intuitionistic fuzzy submodule `B` under an
`R`-linear map `f : M →ₗ[R] N` is an intuitionistic fuzzy submodule of `M`. -/
theorem isIFSubmodule_ifPreimage [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] (f : M →ₗ[R] N) {B : AIFS N} (hB : IsIFSubmodule R B) :
    IsIFSubmodule R (ifPreimage f B) := by
  rw [isIFSubmodule_iff]
  refine ⟨by simp [hB.mem_zero], by simp [hB.nonMem_zero], ?_, ?_, ?_, ?_⟩
  · intro x y; simpa [map_add] using hB.mem_add (f x) (f y)
  · intro x y; simpa [map_add] using hB.nonMem_add (f x) (f y)
  · intro r x; simpa [map_smul] using hB.mem_smul r (f x)
  · intro r x; simpa [map_smul] using hB.nonMem_smul r (f x)

/-- An intuitionistic fuzzy subset `A` of `M` is constant on `LinearMap.ker f` if every two
elements of `LinearMap.ker f` have identical membership and non-membership grades under `A`. -/
def IsConstOnKer [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    (f : M →ₗ[R] N) (A : AIFS M) : Prop :=
  ∀ x ∈ LinearMap.ker f, ∀ y ∈ LinearMap.ker f, A.mem x = A.mem y ∧ A.nonMem x = A.nonMem y

@[simp]
lemma isConstOnKer_iff [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    {f : M →ₗ[R] N} {A : AIFS M} :
    IsConstOnKer f A ↔
      ∀ x ∈ LinearMap.ker f, ∀ y ∈ LinearMap.ker f, A.mem x = A.mem y ∧ A.nonMem x = A.nonMem y :=
  Iff.rfl

/-- An intuitionistic fuzzy submodule `A` is constant on `LinearMap.ker f` if and only if
`A.mem x = 1` and `A.nonMem x = 0` for all `x ∈ LinearMap.ker f`. -/
theorem isConstOnKer_iff_eq_one_zero [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M →ₗ[R] N} {A : AIFS M} (hA : IsIFSubmodule R A) :
    IsConstOnKer f A ↔ ∀ x ∈ LinearMap.ker f, A.mem x = 1 ∧ A.nonMem x = 0 := by
  constructor
  · intro h x hx
    have h0 := h x hx 0 (LinearMap.ker f).zero_mem
    rwa [hA.mem_zero, hA.nonMem_zero] at h0
  · intro h x hx y hy
    exact ⟨(h x hx).1.trans (h y hy).1.symm, (h x hx).2.trans (h y hy).2.symm⟩

/-- If an intuitionistic fuzzy submodule `A` is constant on `LinearMap.ker f`, then `A` takes the
same membership and non-membership grades on every fiber of `f`. -/
theorem IsConstOnKer.eq_of_map_eq [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M →ₗ[R] N} {A : AIFS M}
    (hA : IsIFSubmodule R A) (hconst : IsConstOnKer f A) {x y : M} (hxy : f x = f y) :
    A.mem x = A.mem y ∧ A.nonMem x = A.nonMem y := by
  have hk1 : x - y ∈ LinearMap.ker f := by simp [LinearMap.mem_ker, hxy]
  have hk2 : y - x ∈ LinearMap.ker f := by simp [LinearMap.mem_ker, hxy]
  have h1 := (isConstOnKer_iff_eq_one_zero hA).mp hconst (x - y) hk1
  have h2 := (isConstOnKer_iff_eq_one_zero hA).mp hconst (y - x) hk2
  constructor
  · apply le_antisymm
    · have hle := hA.mem_add x (y - x)
      rw [add_sub_cancel, h2.1, inf_eq_left.mpr (A.mem_le_one x)] at hle
      exact hle
    · have hle := hA.mem_add y (x - y)
      rw [add_sub_cancel, h1.1, inf_eq_left.mpr (A.mem_le_one y)] at hle
      exact hle
  · apply le_antisymm
    · have hle := hA.nonMem_add y (x - y)
      rw [add_sub_cancel, h1.2, sup_eq_left.mpr (A.nonMem_nonneg y)] at hle
      exact hle
    · have hle := hA.nonMem_add x (y - x)
      rw [add_sub_cancel, h2.2, sup_eq_left.mpr (A.nonMem_nonneg x)] at hle
      exact hle

/-- If an intuitionistic fuzzy submodule `A` is constant on `LinearMap.ker f`, then
`(ifImage f A).mem (f x) = A.mem x` and `(ifImage f A).nonMem (f x) = A.nonMem x` for all `x`. -/
theorem IsConstOnKer.ifImage_apply [Ring R] [AddCommGroup M] [AddCommGroup N]
    [Module R M] [Module R N] {f : M →ₗ[R] N} {A : AIFS M}
    (hA : IsIFSubmodule R A) (hconst : IsConstOnKer f A) (x : M) :
    (ifImage f A).mem (f x) = A.mem x ∧ (ifImage f A).nonMem (f x) = A.nonMem x := by
  constructor
  · apply le_antisymm _ (mem_le_ifImage_mem f A x)
    rw [ifImage_mem_of_nonempty ⟨x, rfl⟩]
    refine csSup_le ⟨A.mem x, x, rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : f u = f x := hu
    exact ((hconst.eq_of_map_eq hA hu').1).le
  · apply le_antisymm (ifImage_nonMem_le_nonMem f A x) _
    rw [ifImage_nonMem_of_nonempty ⟨x, rfl⟩]
    refine le_csInf ⟨A.nonMem x, x, rfl, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have hu' : f u = f x := hu
    exact ((hconst.eq_of_map_eq hA hu').2).ge

end Maps

end Papers.arxiv_2207_09772

end

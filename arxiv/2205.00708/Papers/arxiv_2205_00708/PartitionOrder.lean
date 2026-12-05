module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pandelis Dodos, Konstantinos Tyros,
   "Anticoncentration and Berry–Esseen bounds for random tensors", arXiv:2205.00708,
   https://arxiv.org/abs/2205.00708, DOI: https://doi.org/10.1007/s00440-023-01211-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Order.Prod.Lex.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Logic.Equiv.Fintype

/-!
# Pair Partitions, Merge Order, and Hoeffding Coding Reduction

Defines pair partitions of `Bool × Fin s`, the minimum-singleton merge partial order `PartitionLe`,
path counts `partitionPathCount`, coding bijections `tuplePairCode`, and the iterated Hoeffding
summation reduction onto final partitions.

## Main declarations

- `Papers.«arxiv-2205.00708».PairPartition`, `Papers.«arxiv-2205.00708».tuplePairPartition`,
  `Papers.«arxiv-2205.00708».exists_perm_comp_eq_iff_tuplePairPartition_eq`: induced partition of
  `Bool × Fin s` and permutation-equivalence characterization.
- `Papers.«arxiv-2205.00708».finalPartitions`, `minSingletonCell`, `PartitionStep`, `PartitionLe`,
  `partitionPath_length_eq`, `partitionPathCount`, `succPartitions`, `succFinPartitions`: merge
  partial order on partitions, path lengths, and path counts.
- `Papers.«arxiv-2205.00708».tuplePairCode`, `decodeLeft`, `decodeRight`, `partitionStepMap`,
  `restrictedCodes`, `sum_restrictedCodes_eq_sum_succFinPartitions`,
  `sum_injLabelings_eq_sum_succFinPartitions`: coding bijection and iterated Hoeffding reduction.

## Source correspondence

- `Tensors-v3.tex`: `\label{subsec5.1}`–`\label{subsec5.6}`,
  `\label{o5.2}`, `\label{o5.3}`, `\label{c5.4}` (`\label{e5.2}`–`\label{e5.17}`).

## Formalization notes

- In `\label{e5.6}` (`Tensors-v3.tex`, line 925), the definition
  `𝒜 := ⋂_{P ∈ ℐ} Succ(P)` is a minor typo for `⋃_{P ∈ ℐ} Succ(P)`: distinct initial partitions
  have the same cardinality (`2s - r`) and are incomparable under `≼`, yet the proof applies
  `\label{c5.4}` to each `P ∈ ℐ` in `\label{e5.22}` and needs only that `(0, k)` and `(1, k)` share
  a cell for all `k ∈ dom(t)` (which holds throughout `⋃_{P ∈ ℐ} Succ(P)`).
-/

@[expose] public section

open Finset Function

namespace Papers.arxiv_2205_00708

/-- Abbreviation for a finite partition of `Bool × Fin s`. -/
abbrev PairPartition (s : ℕ) := Finpartition (univ : Finset (Bool × Fin s))

/-! ## Partitions and Pair Equivalence -/

section PairPartitions
variable {s n : ℕ}
/-- Value assigned by a pair `(i, j)` of `s`-tuples to `u : Bool × Fin s`. -/
def tuplePairVal (i j : Fin s → Fin n) (u : Bool × Fin s) : Fin n := if u.1 then j u.2 else i u.2
/-- Explicit formula for `tuplePairVal`. -/
theorem tuplePairVal_def (i j : Fin s → Fin n) :
    tuplePairVal i j = fun u ↦ if u.1 then j u.2 else i u.2 := rfl
@[simp, grind =] lemma tuplePairVal_false (i j : Fin s → Fin n) (a : Fin s) :
    tuplePairVal i j (false, a) = i a := rfl
@[simp, grind =] lemma tuplePairVal_true (i j : Fin s → Fin n) (a : Fin s) :
    tuplePairVal i j (true, a) = j a := rfl
/-- Partition `P(i, j)` of `Bool × Fin s` induced by the fibers of `tuplePairVal i j`. -/
def tuplePairPartition (i j : Fin s → Fin n) : PairPartition s :=
  @Finpartition.ofSetoid (Bool × Fin s) _ _ (Setoid.ker (tuplePairVal i j))
    (fun u v ↦ inferInstanceAs (Decidable (tuplePairVal i j u = tuplePairVal i j v)))
/-- Explicit formula for `tuplePairPartition`. -/
theorem tuplePairPartition_def (i j : Fin s → Fin n) : tuplePairPartition i j =
      @Finpartition.ofSetoid (Bool × Fin s) _ _ (Setoid.ker (tuplePairVal i j))
        (fun u v ↦ inferInstanceAs (Decidable (tuplePairVal i j u = tuplePairVal i j v))) := rfl
@[simp, grind =] lemma mem_part_tuplePairPartition_iff (i j : Fin s → Fin n) (u v : Bool × Fin s) :
    v ∈ (tuplePairPartition i j).part u ↔ tuplePairVal i j u = tuplePairVal i j v := by
  let _ : DecidableRel (Setoid.ker (tuplePairVal i j)).r :=
    fun u v ↦ inferInstanceAs (Decidable (tuplePairVal i j u = tuplePairVal i j v))
  simpa [tuplePairPartition_def] using
    (Finpartition.mem_part_ofSetoid_iff_rel (s := Setoid.ker (tuplePairVal i j)) (a := u) (b := v))
lemma tuplePairPartition_part_eq_iff (i j : Fin s → Fin n) (u v : Bool × Fin s) :
    (tuplePairPartition i j).part u = (tuplePairPartition i j).part v ↔
      tuplePairVal i j u = tuplePairVal i j v := by
  rw [← (tuplePairPartition i j).mem_part_iff_part_eq_part (mem_univ u) (mem_univ v),
    mem_part_tuplePairPartition_iff, eq_comm]
/-- Two tuple pairs induce the same partition iff they have the same kernel equivalence. -/
lemma tuplePairPartition_eq_iff (i j p q : Fin s → Fin n) :
    tuplePairPartition i j = tuplePairPartition p q ↔ ∀ u v : Bool × Fin s,
        tuplePairVal i j u = tuplePairVal i j v ↔ tuplePairVal p q u = tuplePairVal p q v := by
  refine ⟨fun h u v ↦ by rw [← tuplePairPartition_part_eq_iff, ← tuplePairPartition_part_eq_iff, h],
    fun h ↦ ?_⟩
  have hsub : ∀ {i₁ j₁ i₂ j₂ : Fin s → Fin n}, (∀ u v, tuplePairVal i₁ j₁ u = tuplePairVal i₁ j₁ v ↔
        tuplePairVal i₂ j₂ u = tuplePairVal i₂ j₂ v) →
      (tuplePairPartition i₁ j₁).parts ⊆ (tuplePairPartition i₂ j₂).parts := by
    intro i₁ j₁ i₂ j₂ h' X hX
    obtain ⟨u, hu⟩ := (tuplePairPartition i₁ j₁).nonempty_of_mem_parts hX
    have hEq : X = (tuplePairPartition i₂ j₂).part u := by
      ext v; rw [← (tuplePairPartition i₁ j₁).part_eq_of_mem hX hu,
        mem_part_tuplePairPartition_iff, mem_part_tuplePairPartition_iff, h' u v]
    exact hEq ▸ (tuplePairPartition i₂ j₂).part_mem.2 (mem_univ u)
  exact Finpartition.ext (Finset.Subset.antisymm (hsub h) (hsub fun u v ↦ (h u v).symm))
/-- Two pairs `(i, j)` and `(p, q)` in `(Fin s → Fin n)²` are equivalent under a permutation of
`Fin n` if and only if they induce the same partition of `Bool × Fin s`. -/
theorem exists_perm_comp_eq_iff_tuplePairPartition_eq (i j p q : Fin s → Fin n) :
    (∃ π : Equiv.Perm (Fin n), p = π ∘ i ∧ q = π ∘ j) ↔
      tuplePairPartition i j = tuplePairPartition p q := by
  rw [tuplePairPartition_eq_iff]
  refine ⟨fun ⟨π, hp, hq⟩ u v ↦ ?_, fun h ↦ ?_⟩
  · subst hp; subst hq
    have hval : ∀ w, tuplePairVal (π ∘ i) (π ∘ j) w = π (tuplePairVal i j w) := by
      rintro ⟨_ | _, a⟩ <;> rfl
    rw [hval u, hval v, π.injective.eq_iff]
  · let P := tuplePairPartition i j
    choose rep hrep using fun X : P.parts ↦ P.nonempty_of_mem_parts X.2
    let f : P.parts → Fin n := fun X ↦ tuplePairVal i j (rep X)
    let g : P.parts → Fin n := fun X ↦ tuplePairVal p q (rep X)
    have hf : Injective f := fun X Y hXY ↦ Subtype.ext <|
      (P.part_eq_of_mem X.2 (hrep X)).symm.trans <|
        ((tuplePairPartition_part_eq_iff i j (rep X) (rep Y)).2 hXY).trans
          (P.part_eq_of_mem Y.2 (hrep Y))
    obtain ⟨π, hπ⟩ := Equiv.Perm.exists_extending_pair f g hf
      (fun X Y hXY ↦ hf ((h (rep X) (rep Y)).2 hXY))
    have hpt : ∀ w, tuplePairVal p q w = π (tuplePairVal i j w) := fun w ↦ by
      let X : P.parts := ⟨P.part w, P.part_mem.2 (mem_univ _)⟩
      have hij : tuplePairVal i j w = f X :=
        (mem_part_tuplePairPartition_iff i j w (rep X)).1 (hrep X)
      rw [hij, hπ X, (h w (rep X)).1 hij]
    exact ⟨π, funext fun a ↦ hpt (false, a), funext fun a ↦ hpt (true, a)⟩
/-- Predicate asserting that `t : Fin s → Option (Fin n)` is injective on its domain. -/
def IsPartialInj (t : Fin s → Option (Fin n)) : Prop := ∀ a b v, t a = some v → t b = some v → a = b
/-- Explicit unfolding of `IsPartialInj`. -/
theorem isPartialInj_def (t : Fin s → Option (Fin n)) :
    IsPartialInj t = ∀ a b v, t a = some v → t b = some v → a = b := rfl
@[simp, grind =] lemma isPartialInj_iff {t : Fin s → Option (Fin n)} :
    IsPartialInj t ↔ ∀ a b v, t a = some v → t b = some v → a = b := Iff.rfl
/-- Predicate asserting that a total tuple `i : Fin s → Fin n` extends the partial map `t`. -/
def ExtendsPartial (t : Fin s → Option (Fin n)) (i : Fin s → Fin n) : Prop :=
  ∀ a v, t a = some v → i a = v
/-- Explicit unfolding of `ExtendsPartial`. -/
theorem extendsPartial_def (t : Fin s → Option (Fin n)) (i : Fin s → Fin n) :
    ExtendsPartial t i = ∀ a v, t a = some v → i a = v := rfl
@[simp, grind =] lemma extendsPartial_iff {t : Fin s → Option (Fin n)} {i : Fin s → Fin n} :
    ExtendsPartial t i ↔ ∀ a v, t a = some v → i a = v := Iff.rfl
instance (t : Fin s → Option (Fin n)) (i : Fin s → Fin n) : Decidable (ExtendsPartial t i) := by
  unfold ExtendsPartial; infer_instance
/-- Initial partitions `ℐ` associated with a partial map `t` and overlap size `r`. -/
noncomputable def initialPartitions (t : Fin s → Option (Fin n)) (r : ℕ) :
    Finset (PairPartition s) := by
  classical exact univ.filter fun P ↦ ∃ i j : Fin s → Fin n, Injective i ∧ Injective j ∧
    (univ.image i ∩ univ.image j).card = r ∧ ExtendsPartial t i ∧ ExtendsPartial t j ∧
    tuplePairPartition i j = P
@[simp, grind =] lemma mem_initialPartitions_iff {t : Fin s → Option (Fin n)} {r : ℕ}
    {P : PairPartition s} : P ∈ initialPartitions t r ↔ ∃ i j : Fin s → Fin n,
      Injective i ∧ Injective j ∧ (univ.image i ∩ univ.image j).card = r ∧
      ExtendsPartial t i ∧ ExtendsPartial t j ∧ tuplePairPartition i j = P := by
  classical simp [initialPartitions]
/-- Final partitions `ℱ` of `Bool × Fin s` (every cell has cardinality at least `2`). -/
def finalPartitions (s : ℕ) : Finset (PairPartition s) :=
  univ.filter fun P ↦ ∀ X ∈ P.parts, 2 ≤ X.card
/-- Explicit formula for `finalPartitions`. -/
theorem finalPartitions_def (s : ℕ) :
    finalPartitions s = univ.filter fun P ↦ ∀ X ∈ P.parts, 2 ≤ X.card := rfl
@[simp, grind =] lemma mem_finalPartitions_iff {P : PairPartition s} :
    P ∈ finalPartitions s ↔ ∀ X ∈ P.parts, 2 ≤ X.card := by simp [finalPartitions_def]

end PairPartitions

/-! ## Ordering Partitions, Paths, and Successors -/

section PartitionOrder
variable {s : ℕ}
/-- Lexicographically least singleton cell `X(P)` of a non-final partition `P` under
`Bool ×ₗ Fin s`, or `∅` when `P ∈ finalPartitions s`. -/
def minSingletonCell (P : PairPartition s) : Finset (Bool × Fin s) :=
  let S : Finset (Bool ×ₗ Fin s) := (univ.filter fun u : Bool × Fin s ↦ {u} ∈ P.parts).image toLex
  if h : S.Nonempty then {ofLex (S.min' h)} else ∅
/-- Explicit formula for `minSingletonCell`. -/
theorem minSingletonCell_def (P : PairPartition s) : minSingletonCell P =
    let S : Finset (Bool ×ₗ Fin s) := (univ.filter fun u : Bool × Fin s ↦ {u} ∈ P.parts).image toLex
    if h : S.Nonempty then {ofLex (S.min' h)} else ∅ := rfl
lemma exists_minSingletonCell {P : PairPartition s} (hP : P ∉ finalPartitions s) :
    ∃ u : Bool × Fin s, minSingletonCell P = {u} ∧ {u} ∈ P.parts ∧
      ∀ v : Bool × Fin s, {v} ∈ P.parts → toLex u ≤ toLex v := by
  let S : Finset (Bool ×ₗ Fin s) := (univ.filter fun u : Bool × Fin s ↦ {u} ∈ P.parts).image toLex
  have hS : S.Nonempty := by
    rw [mem_finalPartitions_iff] at hP; push Not at hP; obtain ⟨X, hX, hlt⟩ := hP
    have hpos := card_pos.2 (P.nonempty_of_mem_parts hX)
    obtain ⟨u, rfl⟩ := card_eq_one.1 (by omega : X.card = 1)
    exact ⟨toLex u, mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hX⟩)⟩
  let m := S.min' hS; obtain ⟨w, hw, hwm⟩ := mem_image.1 (S.min'_mem hS)
  have hwu : w = ofLex m := by simpa using congrArg ofLex hwm
  refine ⟨ofLex m, by simp [minSingletonCell_def, S, hS, m], hwu ▸ (mem_filter.1 hw).2,
    fun v hv ↦ by
      have hvS : toLex v ∈ S := mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hv⟩)
      simpa [m] using S.min'_le (toLex v) hvS⟩
/-- The minimum singleton cell of a non-final partition belongs to its parts. -/
lemma minSingletonCell_mem_parts {P : PairPartition s} (hP : P ∉ finalPartitions s) :
    minSingletonCell P ∈ P.parts := by obtain ⟨_, h, hu, _⟩ := exists_minSingletonCell hP; rwa [h]
/-- One-step merge relation `Q ≺₁ P`: `P` is non-final and `Q` merges `X(P)` into some other cell
`X₂ ∈ P.parts \ {X(P)}`. -/
def PartitionStep (Q P : PairPartition s) : Prop :=
  P ∉ finalPartitions s ∧ ∃ X₁ ∈ Q.parts, ∃ X₂ ∈ P.parts,
    X₂ ≠ minSingletonCell P ∧ X₁ = X₂ ∪ minSingletonCell P ∧ ∀ X ∈ Q.parts, X ≠ X₁ → X ∈ P.parts
/-- Explicit unfolding of `PartitionStep`. -/
theorem partitionStep_def (Q P : PairPartition s) :
    PartitionStep Q P = (P ∉ finalPartitions s ∧ ∃ X₁ ∈ Q.parts, ∃ X₂ ∈ P.parts,
      X₂ ≠ minSingletonCell P ∧ X₁ = X₂ ∪ minSingletonCell P ∧
      ∀ X ∈ Q.parts, X ≠ X₁ → X ∈ P.parts) := rfl
@[simp, grind =] lemma partitionStep_iff (Q P : PairPartition s) :
    PartitionStep Q P ↔ P ∉ finalPartitions s ∧ ∃ X₁ ∈ Q.parts, ∃ X₂ ∈ P.parts,
      X₂ ≠ minSingletonCell P ∧ X₁ = X₂ ∪ minSingletonCell P ∧
      ∀ X ∈ Q.parts, X ≠ X₁ → X ∈ P.parts := Iff.rfl
/-- Explicit partition obtained by merging `minSingletonCell P` into `X₂ ∈ P.parts`. -/
def mergeMinSingleton (P : PairPartition s) (X₂ : Finset (Bool × Fin s))
    (hP : P ∉ finalPartitions s) (hX₂ : X₂ ∈ P.parts) : PairPartition s where
  parts := insert (X₂ ∪ minSingletonCell P) ((P.parts.erase X₂).erase (minSingletonCell P))
  supIndep := by
    rw [supIndep_iff_pairwiseDisjoint]; intro A hA B hB hAB
    rcases mem_insert.1 hA with rfl | hA' <;> rcases mem_insert.1 hB with rfl | hB'
    · exact absurd rfl hAB
    · simp only [mem_erase] at hB'
      exact disjoint_union_left.2 ⟨P.disjoint hX₂ hB'.2.2 hB'.2.1.symm,
        P.disjoint (minSingletonCell_mem_parts hP) hB'.2.2 hB'.1.symm⟩
    · simp only [mem_erase] at hA'
      exact disjoint_union_right.2 ⟨P.disjoint hA'.2.2 hX₂ hA'.2.1,
        P.disjoint hA'.2.2 (minSingletonCell_mem_parts hP) hA'.1⟩
    · simp only [mem_erase] at hA' hB'; exact P.disjoint hA'.2.2 hB'.2.2 hAB
  sup_parts := by
    ext u; simp only [mem_sup, id_eq, mem_univ, iff_true]
    obtain ⟨X, hX, huX⟩ := P.exists_mem (mem_univ u)
    by_cases h1 : X = minSingletonCell P
    · exact ⟨_, mem_insert_self _ _, mem_union_right _ (h1 ▸ huX)⟩
    · by_cases h2 : X = X₂
      · exact ⟨_, mem_insert_self _ _, mem_union_left _ (h2 ▸ huX)⟩
      · exact ⟨X, mem_insert_of_mem (mem_erase.2 ⟨h1, mem_erase.2 ⟨h2, hX⟩⟩), huX⟩
  bot_notMem := by
    simp only [bot_eq_empty, mem_insert, mem_erase, not_or]
    exact ⟨fun h ↦ ((P.nonempty_of_mem_parts hX₂).mono subset_union_left).ne_empty h.symm,
      fun h ↦ P.empty_notMem_parts h.2.2⟩
/-- Characterization of a partition step via merging the minimum singleton cell. -/
lemma partitionStep_iff_exists_mergeMinSingleton (Q P : PairPartition s) :
    PartitionStep Q P ↔ ∃ (hP : P ∉ finalPartitions s) (X₂ : Finset (Bool × Fin s))
      (hX₂ : X₂ ∈ P.parts), X₂ ≠ minSingletonCell P ∧ Q = mergeMinSingleton P X₂ hP hX₂ := by
  refine ⟨fun ⟨hP, X₁, hX₁, X₂, hX₂, hne, hEq1, hrest⟩ ↦ ?_, fun ⟨hP, X₂, hX₂, hne, hQ⟩ ↦ ?_⟩
  · subst hEq1; refine ⟨hP, X₂, hX₂, hne, ?_⟩
    ext X; change X ∈ Q.parts ↔ X ∈ insert _ _
    rw [mem_insert, mem_erase, mem_erase]
    refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
    · by_cases hEq : X = X₂ ∪ minSingletonCell P
      · exact Or.inl hEq
      · right; have hdisj := Q.disjoint hX hX₁ hEq
        refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, hrest X hX hEq⟩
        · subst heq; obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts (minSingletonCell_mem_parts hP)
          exact disjoint_left.1 hdisj hw (mem_union_right _ hw)
        · subst heq; obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hX₂
          exact disjoint_left.1 hdisj hw (mem_union_left _ hw)
    · rcases hX with rfl | ⟨hne1, hne2, hXP⟩
      · exact hX₁
      · obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hXP
        obtain ⟨Y, hY, huY⟩ := Q.exists_mem (mem_univ u)
        by_cases hYeq : Y = X₂ ∪ minSingletonCell P
        · subst hYeq; rcases mem_union.1 huY with huX₂ | huM
          · exact absurd (P.eq_of_mem_parts hXP hX₂ hu huX₂) hne2
          · exact absurd (P.eq_of_mem_parts hXP (minSingletonCell_mem_parts hP) hu huM) hne1
        · rwa [P.eq_of_mem_parts hXP (hrest Y hY hYeq) hu huY]
  · subst hQ; exact ⟨hP, X₂ ∪ minSingletonCell P, mem_insert_self _ _, X₂, hX₂, hne, rfl,
      fun X hX hXne ↦ (mem_erase.1 (mem_erase.1 ((mem_insert.1 hX).resolve_left hXne)).2).2⟩
/-- Merging the minimum singleton cell with distinct cells yields distinct partitions. -/
lemma mergeMinSingleton_inj {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X₂ Y₂ : Finset (Bool × Fin s)} (hX₂ : X₂ ∈ P.parts) (hY₂ : Y₂ ∈ P.parts)
    (hneX : X₂ ≠ minSingletonCell P) (hneY : Y₂ ≠ minSingletonCell P)
    (heq : mergeMinSingleton P X₂ hP hX₂ = mergeMinSingleton P Y₂ hP hY₂) : X₂ = Y₂ := by
  have hmem : X₂ ∪ minSingletonCell P ∈ (mergeMinSingleton P Y₂ hP hY₂).parts :=
    heq ▸ mem_insert_self _ _
  rcases mem_insert.1 hmem with hEq | hRest
  · ext u; exact ⟨fun hu ↦ (mem_union.1 (hEq ▸ mem_union_left _ hu)).resolve_right
        (disjoint_left.1 (P.disjoint hX₂ (minSingletonCell_mem_parts hP) hneX) hu),
      fun hu ↦ (mem_union.1 (hEq.symm ▸ mem_union_left _ hu)).resolve_right
        (disjoint_left.1 (P.disjoint hY₂ (minSingletonCell_mem_parts hP) hneY) hu)⟩
  · have hPmem := (mem_erase.1 (mem_erase.1 hRest).2).2
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hX₂
    obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts (minSingletonCell_mem_parts hP)
    exact absurd (P.eq_of_mem_parts hX₂ (minSingletonCell_mem_parts hP)
      ((P.eq_of_mem_parts hPmem hX₂ (mem_union_left _ hu) hu) ▸ mem_union_right _ hw) hw) hneX
lemma partitionStep_card {Q P : PairPartition s} (h : PartitionStep Q P) :
    P.parts.card = Q.parts.card + 1 := by
  obtain ⟨hP, X₂, hX₂, hne, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton Q P).1 h
  change P.parts.card = (insert (X₂ ∪ minSingletonCell P)
    ((P.parts.erase X₂).erase (minSingletonCell P))).card + 1
  have hnotmem : X₂ ∪ minSingletonCell P ∉ (P.parts.erase X₂).erase (minSingletonCell P) := by
    intro hm; have hPmem := (mem_erase.1 (mem_erase.1 hm).2).2
    obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hX₂
    obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts (minSingletonCell_mem_parts hP)
    exact hne (P.eq_of_mem_parts hX₂ (minSingletonCell_mem_parts hP)
      ((P.eq_of_mem_parts hPmem hX₂ (mem_union_left _ hu) hu) ▸ mem_union_right _ hw) hw)
  rw [card_insert_of_notMem hnotmem,
    card_erase_of_mem (mem_erase.2 ⟨hne.symm, minSingletonCell_mem_parts hP⟩),
    card_erase_of_mem hX₂]
  have h2 : 2 ≤ P.parts.card := by
    have hcard := card_le_card (s := {X₂, minSingletonCell P}) (t := P.parts) fun A hA ↦ by
      rcases mem_insert.1 hA with rfl | hA'
      · exact hX₂
      · rw [mem_singleton.1 hA']; exact minSingletonCell_mem_parts hP
    rwa [card_pair hne] at hcard
  omega
lemma partitionStep_refines {Q P : PairPartition s} (h : PartitionStep Q P) : P ≤ Q := by
  obtain ⟨hP, X₂, hX₂, _, rfl⟩ := (partitionStep_iff_exists_mergeMinSingleton Q P).1 h
  intro X hX; by_cases h1 : X = minSingletonCell P
  · exact ⟨_, mem_insert_self _ _, h1 ▸ subset_union_right⟩
  · by_cases h2 : X = X₂
    · exact ⟨_, mem_insert_self _ _, h2 ▸ subset_union_left⟩
    · exact ⟨X, mem_insert_of_mem (mem_erase.2 ⟨h1, mem_erase.2 ⟨h2, hX⟩⟩), subset_rfl⟩
/-- Reflexive-transitive closure `Q ≼ P` of the one-step merge relation `PartitionStep`. -/
def PartitionLe (Q P : PairPartition s) : Prop :=
  Relation.ReflTransGen (fun A B ↦ PartitionStep B A) P Q
/-- Explicit unfolding of `PartitionLe`. -/
theorem partitionLe_def (Q P : PairPartition s) :
    PartitionLe Q P = Relation.ReflTransGen (fun A B ↦ PartitionStep B A) P Q := rfl
lemma partitionLe_refl (P : PairPartition s) : PartitionLe P P := Relation.ReflTransGen.refl
lemma partitionLe_trans {R Q P : PairPartition s} (hRQ : PartitionLe R Q) (hQP : PartitionLe Q P) :
    PartitionLe R P := Relation.ReflTransGen.trans hQP hRQ
lemma partitionLe_of_step {Q P : PairPartition s} (h : PartitionStep Q P) :
    PartitionLe Q P := Relation.ReflTransGen.single h
lemma partitionLe_refines {Q P : PairPartition s} (h : PartitionLe Q P) : P ≤ Q := by
  induction h with
  | refl => exact le_rfl | tail _ hstep ih => exact ih.trans (partitionStep_refines hstep)
lemma partitionLe_card_le {Q P : PairPartition s} (h : PartitionLe Q P) :
    Q.parts.card ≤ P.parts.card := Finpartition.card_mono (partitionLe_refines h)
/-- A valid path from `P` to `Q` in the partition merge DAG. -/
def IsPartitionPath (P Q : PairPartition s) (l : List (PairPartition s)) : Prop :=
  ∃ hne : l ≠ [], l.head hne = P ∧ l.getLast hne = Q ∧ l.IsChain (fun A B ↦ PartitionStep B A)
/-- Explicit unfolding of `IsPartitionPath`. -/
theorem isPartitionPath_def (P Q : PairPartition s) (l : List (PairPartition s)) :
    IsPartitionPath P Q l = (∃ hne : l ≠ [], l.head hne = P ∧ l.getLast hne = Q ∧
      l.IsChain (fun A B ↦ PartitionStep B A)) := rfl
/-- Every path from `P` to `Q` has length `P.parts.card - Q.parts.card`. -/
theorem partitionPath_length_eq {P Q : PairPartition s} {l : List (PairPartition s)}
    (hl : IsPartitionPath P Q l) : l.length - 1 = P.parts.card - Q.parts.card := by
  obtain ⟨hne, hhead, hlast, hchain⟩ := hl
  suffices ∀ (xs : List (PairPartition s)) (hxs : xs ≠ []),
      xs.IsChain (fun A B ↦ PartitionStep B A) →
      (xs.head hxs).parts.card = (xs.getLast hxs).parts.card + (xs.length - 1) by
    have heq := this l hne hchain; rw [hhead, hlast] at heq; omega
  intro xs; induction xs with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hc; cases t with
    | nil => simp
    | cons b t' =>
      have := partitionStep_card (List.isChain_cons_cons.1 hc).1
      have ih' := ih (List.cons_ne_nil b t') (List.isChain_cons_cons.1 hc).2
      simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b t'),
        List.length_cons] at ih' ⊢; omega
/-- One-step successors `Succ₁(P) = {Q : Q ≺₁ P}`. -/
noncomputable def succOnePartitions (P : PairPartition s) : Finset (PairPartition s) := by
  classical exact univ.filter fun Q ↦ PartitionStep Q P
@[simp, grind =] lemma mem_succOnePartitions_iff {P Q : PairPartition s} :
    Q ∈ succOnePartitions P ↔ PartitionStep Q P := by classical simp [succOnePartitions]
/-- All successors `Succ(P) = {Q : Q ≼ P}`. -/
noncomputable def succPartitions (P : PairPartition s) : Finset (PairPartition s) := by
  classical exact univ.filter fun Q ↦ PartitionLe Q P
@[simp, grind =] lemma mem_succPartitions_iff {P Q : PairPartition s} :
    Q ∈ succPartitions P ↔ PartitionLe Q P := by classical simp [succPartitions]
/-- Final successors `SuccFin(P) = Succ(P) ∩ ℱ`. -/
noncomputable def succFinPartitions (P : PairPartition s) : Finset (PairPartition s) :=
  succPartitions P ∩ finalPartitions s
/-- Explicit formula for `succFinPartitions`. -/
theorem succFinPartitions_def (P : PairPartition s) :
    succFinPartitions P = succPartitions P ∩ finalPartitions s := rfl
@[simp, grind =] lemma mem_succFinPartitions_iff {P Q : PairPartition s} :
    Q ∈ succFinPartitions P ↔ PartitionLe Q P ∧ Q ∈ finalPartitions s := by
  simp [succFinPartitions_def]
/-- The final successors of a final partition form a singleton. -/
lemma succFinPartitions_of_mem_final {P : PairPartition s} (hfin : P ∈ finalPartitions s) :
    succFinPartitions P = {P} := by
  ext Q; rw [mem_succFinPartitions_iff, mem_singleton]
  refine ⟨fun ⟨hle, _⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨partitionLe_refl Q, hfin⟩⟩
  cases hle using Relation.ReflTransGen.head_induction_on with
  | refl => rfl | head hstep _ => exact absurd hfin hstep.1
/-- Number of paths `α(P, Q)` from `P` to `Q`, defined recursively by `P.parts.card`. -/
noncomputable def partitionPathCount (P Q : PairPartition s) : ℕ :=
  if P = Q then 1 else (succOnePartitions P).attach.sum fun R ↦ partitionPathCount R.1 Q
termination_by P.parts.card
decreasing_by have := partitionStep_card (mem_succOnePartitions_iff.1 R.2); omega
/-- Explicit recursive characterization of `partitionPathCount`. -/
theorem partitionPathCount_eq (P Q : PairPartition s) : partitionPathCount P Q =
    if P = Q then 1 else ∑ R ∈ succOnePartitions P, partitionPathCount R Q := by
  rw [partitionPathCount]; split_ifs
  · rfl
  · exact Finset.sum_attach (succOnePartitions P) (fun R ↦ partitionPathCount R Q)
@[simp, grind =] lemma partitionPathCount_self (P : PairPartition s) :
    partitionPathCount P P = 1 := by rw [partitionPathCount_eq]; simp
lemma partitionPathCount_eq_sum_succOne {P Q : PairPartition s} (hne : P ≠ Q) :
    partitionPathCount P Q = ∑ R ∈ succOnePartitions P, partitionPathCount R Q := by
  rw [partitionPathCount_eq]; simp [hne]
lemma partitionPathCount_eq_zero_of_not_le {P Q : PairPartition s} (h : ¬ PartitionLe Q P) :
    partitionPathCount P Q = 0 := by
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    rw [partitionPathCount_eq_sum_succOne (fun heq ↦ h (by subst heq; exact partitionLe_refl P))]
    refine sum_eq_zero fun R hR ↦ ?_
    have hstep := mem_succOnePartitions_iff.1 hR; have := partitionStep_card hstep
    exact ih R.parts.card (by omega)
      (fun hQR ↦ h (partitionLe_trans hQR (partitionLe_of_step hstep))) rfl

end PartitionOrder

/-! ## Coding Bijection, Hoeffding Identities, and Final-Partition Reduction -/

section CodingAndHoeffding
variable {s n : ℕ}
/-- Set of injective labelings `f : P.parts → Fin n`, representing `[n]^P_Inj`. -/
def injLabelings (P : PairPartition s) (n : ℕ) : Finset (P.parts → Fin n) := univ.filter Injective
/-- Explicit formula for `injLabelings`. -/
theorem injLabelings_def (P : PairPartition s) (n : ℕ) :
    injLabelings P n = univ.filter Injective := rfl
@[simp, grind =] lemma mem_injLabelings_iff {P : PairPartition s} {f : P.parts → Fin n} :
    f ∈ injLabelings P n ↔ Injective f := by simp [injLabelings_def]
/-- Induced injective labeling `f_{i,j} : P(i,j).parts → Fin n` of a pair `(i, j)`. -/
noncomputable def tuplePairCode (i j : Fin s → Fin n) : (tuplePairPartition i j).parts → Fin n :=
  fun X ↦ tuplePairVal i j ((tuplePairPartition i j).nonempty_of_mem_parts X.2).choose
/-- Explicit formula for `tuplePairCode`. -/
theorem tuplePairCode_def (i j : Fin s → Fin n) : tuplePairCode i j =
      fun X ↦ tuplePairVal i j ((tuplePairPartition i j).nonempty_of_mem_parts X.2).choose := rfl
lemma tuplePairCode_apply_of_mem (i j : Fin s → Fin n) (X : (tuplePairPartition i j).parts)
    {u : Bool × Fin s} (hu : u ∈ X.1) : tuplePairCode i j X = tuplePairVal i j u := by
  rw [tuplePairCode_def]
  set w := ((tuplePairPartition i j).nonempty_of_mem_parts X.2).choose
  have hpart := (tuplePairPartition i j).part_eq_of_mem X.2
    ((tuplePairPartition i j).nonempty_of_mem_parts X.2).choose_spec
  exact (mem_part_tuplePairPartition_iff i j w u).1 (hpart.symm ▸ hu)
lemma tuplePairCode_injective (i j : Fin s → Fin n) :
    Injective (tuplePairCode i j) := fun X Y hXY ↦ by
  obtain ⟨u, hu⟩ := (tuplePairPartition i j).nonempty_of_mem_parts X.2
  obtain ⟨v, hv⟩ := (tuplePairPartition i j).nonempty_of_mem_parts Y.2
  rw [tuplePairCode_apply_of_mem i j X hu, tuplePairCode_apply_of_mem i j Y hv] at hXY
  exact Subtype.ext <| ((tuplePairPartition i j).part_eq_of_mem X.2 hu).symm.trans <|
    ((tuplePairPartition_part_eq_iff i j u v).2 hXY).trans
      ((tuplePairPartition i j).part_eq_of_mem Y.2 hv)
/-- Left decoded tuple `i_f : Fin s → Fin n` from a labeling `f : P.parts → Fin n`. -/
def decodeLeft {P : PairPartition s} (f : P.parts → Fin n) (a : Fin s) : Fin n :=
  f ⟨P.part (false, a), P.part_mem.2 (mem_univ _)⟩
/-- Explicit formula for `decodeLeft`. -/
theorem decodeLeft_def {P : PairPartition s} (f : P.parts → Fin n) :
    decodeLeft f = fun a ↦ f ⟨P.part (false, a), P.part_mem.2 (mem_univ _)⟩ := rfl
@[simp, grind =] lemma decodeLeft_apply {P : PairPartition s} (f : P.parts → Fin n) (a : Fin s) :
    decodeLeft f a = f ⟨P.part (false, a), P.part_mem.2 (mem_univ _)⟩ := rfl
/-- Right decoded tuple `j_f : Fin s → Fin n` from a labeling `f : P.parts → Fin n`. -/
def decodeRight {P : PairPartition s} (f : P.parts → Fin n) (a : Fin s) : Fin n :=
  f ⟨P.part (true, a), P.part_mem.2 (mem_univ _)⟩
/-- Explicit formula for `decodeRight`. -/
theorem decodeRight_def {P : PairPartition s} (f : P.parts → Fin n) :
    decodeRight f = fun a ↦ f ⟨P.part (true, a), P.part_mem.2 (mem_univ _)⟩ := rfl
@[simp, grind =] lemma decodeRight_apply {P : PairPartition s} (f : P.parts → Fin n) (a : Fin s) :
    decodeRight f a = f ⟨P.part (true, a), P.part_mem.2 (mem_univ _)⟩ := rfl
private lemma tuplePairVal_decode {P : PairPartition s} (f : P.parts → Fin n) (u : Bool × Fin s) :
    tuplePairVal (decodeLeft f) (decodeRight f) u =
      f ⟨P.part u, P.part_mem.2 (mem_univ _)⟩ := by rcases u with ⟨_ | _, a⟩ <;> rfl
lemma tuplePairPartition_decode {P : PairPartition s} {f : P.parts → Fin n}
    (hf : Injective f) : tuplePairPartition (decodeLeft f) (decodeRight f) = P := by
  ext X; refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · obtain ⟨u, hu⟩ := (tuplePairPartition (decodeLeft f) (decodeRight f)).nonempty_of_mem_parts hX
    have hEq : X = P.part u := by
      ext v; rw [← (tuplePairPartition (decodeLeft f) (decodeRight f)).part_eq_of_mem hX hu,
        mem_part_tuplePairPartition_iff, tuplePairVal_decode, tuplePairVal_decode, hf.eq_iff,
        Subtype.mk.injEq, P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u), eq_comm]
    exact hEq ▸ P.part_mem.2 (mem_univ u)
  · obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hX
    have hEq : X = (tuplePairPartition (decodeLeft f) (decodeRight f)).part u := by
      ext v; rw [mem_part_tuplePairPartition_iff, tuplePairVal_decode, tuplePairVal_decode,
        hf.eq_iff, Subtype.mk.injEq, ← P.part_eq_of_mem hX hu,
        P.mem_part_iff_part_eq_part (mem_univ v) (mem_univ u), eq_comm]
    exact hEq ▸ (tuplePairPartition (decodeLeft f) (decodeRight f)).part_mem.2 (mem_univ u)
lemma decode_injective {P : PairPartition s} :
    Injective (fun f : P.parts → Fin n ↦ (decodeLeft f, decodeRight f)) := fun f g hfg ↦ by
  funext X; obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts X.2
  have hval : tuplePairVal (decodeLeft f) (decodeRight f) u =
      tuplePairVal (decodeLeft g) (decodeRight g) u := by
    rw [show decodeLeft f = decodeLeft g from congrArg Prod.fst hfg,
      show decodeRight f = decodeRight g from congrArg Prod.snd hfg]
  rw [tuplePairVal_decode, tuplePairVal_decode] at hval
  rwa [show (⟨P.part u, P.part_mem.2 (mem_univ u)⟩ : P.parts) = X from
    Subtype.ext (P.part_eq_of_mem X.2 hu)] at hval
lemma exists_injLabeling_decode {P : PairPartition s} {p q : Fin s → Fin n}
    (hP : tuplePairPartition p q = P) :
    ∃ f ∈ injLabelings P n, decodeLeft f = p ∧ decodeRight f = q := by
  let e : P.parts ≃ (tuplePairPartition p q).parts := Equiv.subtypeEquivRight (fun _ ↦ by rw [hP])
  refine ⟨tuplePairCode p q ∘ e, mem_injLabelings_iff.2 ((tuplePairCode_injective p q).comp
    e.injective), funext fun a ↦ tuplePairCode_apply_of_mem p q
      (e ⟨P.part (false, a), P.part_mem.2 (mem_univ _)⟩) (P.mem_part (mem_univ _)),
    funext fun a ↦ tuplePairCode_apply_of_mem p q
      (e ⟨P.part (true, a), P.part_mem.2 (mem_univ _)⟩) (P.mem_part (mem_univ _))⟩
/-- Restricted injective labelings `ℳ(P) = {f ∈ [n]^P_Inj : t ⊑ i_f ∧ t ⊑ j_f}`. -/
def restrictedCodes (t : Fin s → Option (Fin n)) (P : PairPartition s) : Finset (P.parts → Fin n) :=
  (injLabelings P n).filter fun f ↦
    ExtendsPartial t (decodeLeft f) ∧ ExtendsPartial t (decodeRight f)
/-- Explicit formula for `restrictedCodes`. -/
theorem restrictedCodes_def (t : Fin s → Option (Fin n)) (P : PairPartition s) :
    restrictedCodes t P = (injLabelings P n).filter fun f ↦
      ExtendsPartial t (decodeLeft f) ∧ ExtendsPartial t (decodeRight f) := rfl
@[simp, grind =] lemma mem_restrictedCodes_iff {t : Fin s → Option (Fin n)} {P : PairPartition s}
    {f : P.parts → Fin n} : f ∈ restrictedCodes t P ↔ Injective f ∧
      ExtendsPartial t (decodeLeft f) ∧ ExtendsPartial t (decodeRight f) := by
  simp [restrictedCodes_def]
/-- Admissible successor family `𝒜 = ⋃_{P ∈ ℐ} Succ(P)`. -/
noncomputable def admissiblePartitions (t : Fin s → Option (Fin n)) (r : ℕ) :
    Finset (PairPartition s) := (initialPartitions t r).biUnion succPartitions
/-- Explicit formula for `admissiblePartitions`. -/
theorem admissiblePartitions_def (t : Fin s → Option (Fin n)) (r : ℕ) :
    admissiblePartitions t r = (initialPartitions t r).biUnion succPartitions := rfl
@[simp, grind =] lemma mem_admissiblePartitions_iff {t : Fin s → Option (Fin n)} {r : ℕ}
    {Q : PairPartition s} : Q ∈ admissiblePartitions t r ↔
      ∃ P ∈ initialPartitions t r, PartitionLe Q P := by simp [admissiblePartitions_def]
/-- Equivalence `(mergeMinSingleton P X₂ hP hX₂).parts ≃ P.parts.erase (minSingletonCell P)`. -/
def mergePartsEquiv {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X₂ : Finset (Bool × Fin s)} (hX₂ : X₂ ∈ P.parts) (hne : X₂ ≠ minSingletonCell P) :
    (mergeMinSingleton P X₂ hP hX₂).parts ≃ P.parts.erase (minSingletonCell P) where
  toFun Y := if hEq : Y.1 = X₂ ∪ minSingletonCell P then ⟨X₂, mem_erase.2 ⟨hne, hX₂⟩⟩ else
      have hY' := (mem_insert.1 (Y.2 : Y.1 ∈ insert _ _)).resolve_left hEq
      ⟨Y.1, mem_erase.2 ⟨(mem_erase.1 hY').1, (mem_erase.1 (mem_erase.1 hY').2).2⟩⟩
  invFun X := if hEq : X.1 = X₂ then ⟨X₂ ∪ minSingletonCell P, mem_insert_self _ _⟩
    else ⟨X.1, mem_insert_of_mem (mem_erase.2
      ⟨(mem_erase.1 X.2).1, mem_erase.2 ⟨hEq, (mem_erase.1 X.2).2⟩⟩)⟩
  left_inv Y := Subtype.ext <| by
    by_cases hEq : Y.1 = X₂ ∪ minSingletonCell P
    · simp [hEq]
    · have hY' := (mem_insert.1 (Y.2 : Y.1 ∈ insert _ _)).resolve_left hEq
      simp [hEq, (mem_erase.1 (mem_erase.1 hY').2).1]
  right_inv X := Subtype.ext <| by
    by_cases hEq : X.1 = X₂
    · simp [hEq]
    · have hneU : X.1 ≠ X₂ ∪ minSingletonCell P := fun heq ↦ by
        obtain ⟨u, hu⟩ := P.nonempty_of_mem_parts hX₂
        exact hEq (P.eq_of_mem_parts (mem_erase.1 X.2).2 hX₂ (heq ▸ mem_union_left _ hu) hu)
      simp [hEq, hneU]
/-- Transport map `T^{P → Q}(g)` defined via `mergePartsEquiv`. -/
def partitionStepMap {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X₂ : Finset (Bool × Fin s)} (hX₂ : X₂ ∈ P.parts) (hne : X₂ ≠ minSingletonCell P)
    (g : (P.parts.erase (minSingletonCell P)) → Fin n) :
    (mergeMinSingleton P X₂ hP hX₂).parts → Fin n := g ∘ mergePartsEquiv hP hX₂ hne
/-- Explicit formula for `partitionStepMap`. -/
theorem partitionStepMap_def {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X₂ : Finset (Bool × Fin s)} (hX₂ : X₂ ∈ P.parts) (hne : X₂ ≠ minSingletonCell P)
    (g : (P.parts.erase (minSingletonCell P)) → Fin n) :
    partitionStepMap hP hX₂ hne g = g ∘ mergePartsEquiv hP hX₂ hne := rfl
private lemma part_ne_minSingletonCell {P : PairPartition s} {u w : Bool × Fin s}
    (hcell : minSingletonCell P = {u}) (hwu : w ≠ u) : P.part w ≠ minSingletonCell P := fun hEq ↦
  hwu (mem_singleton.1 (hcell ▸ hEq ▸ P.mem_part (mem_univ w)))
private lemma decode_partitionStepMap {P : PairPartition s} (hP : P ∉ finalPartitions s)
    {X₂ : Finset (Bool × Fin s)} (hX₂ : X₂ ∈ P.parts) (hne : X₂ ≠ minSingletonCell P)
    (g : (P.parts.erase (minSingletonCell P)) → Fin n)
    {u : Bool × Fin s} (hcell : minSingletonCell P = {u}) (w : Bool × Fin s) :
    tuplePairVal (decodeLeft (partitionStepMap hP hX₂ hne g))
      (decodeRight (partitionStepMap hP hX₂ hne g)) w =
      if hwu : w = u then g ⟨X₂, mem_erase.2 ⟨hne, hX₂⟩⟩ else g ⟨P.part w, mem_erase.2
        ⟨part_ne_minSingletonCell hcell hwu, P.part_mem.2 (mem_univ w)⟩⟩ := by
  let Q := mergeMinSingleton P X₂ hP hX₂
  rw [tuplePairVal_decode, partitionStepMap_def, comp_apply]
  by_cases hwu : w = u
  · subst hwu; have hpartQ : Q.part w = X₂ ∪ minSingletonCell P := Q.part_eq_of_mem
      (mem_insert_self _ _) (mem_union_right _ (hcell ▸ mem_singleton_self w))
    simp [mergePartsEquiv, Q, hpartQ]
  · simp only [hwu, ↓reduceDIte]; by_cases hPw : P.part w = X₂
    · have hpartQ : (mergeMinSingleton P X₂ hP hX₂).part w = X₂ ∪ minSingletonCell P :=
        Q.part_eq_of_mem (mem_insert_self _ _) (mem_union_left _ (hPw ▸ P.mem_part (mem_univ w)))
      exact congrArg g (Subtype.ext (by simp [mergePartsEquiv, hpartQ, hPw]))
    · have hpartQ : (mergeMinSingleton P X₂ hP hX₂).part w = P.part w :=
        Q.part_eq_of_mem (mem_insert_of_mem (mem_erase.2 ⟨part_ne_minSingletonCell hcell hwu,
            mem_erase.2 ⟨hPw, P.part_mem.2 (mem_univ w)⟩⟩)) (P.mem_part (mem_univ w))
      have hneU : P.part w ≠ X₂ ∪ minSingletonCell P := fun hEq ↦ by
        obtain ⟨z, hz⟩ := P.nonempty_of_mem_parts hX₂
        exact hPw (P.eq_of_mem_parts (P.part_mem.2 (mem_univ w)) hX₂ (hEq ▸ mem_union_left _ hz) hz)
      exact congrArg g (Subtype.ext (by simp [mergePartsEquiv, hpartQ, hneU]))
private lemma sum_condLabelings_step {P : PairPartition s} (hP : P ∉ finalPartitions s)
    (Cond : ∀ Q : PairPartition s, (Q.parts → Fin n) → Prop) [∀ Q, DecidablePred (Cond Q)]
    (CondG : ((P.parts.erase (minSingletonCell P)) → Fin n) → Prop)
    (hExtP : ∀ f : P.parts → Fin n, Cond P f ↔ CondG (fun X ↦ f ⟨X.1, (mem_erase.1 X.2).2⟩))
    (hExtQ : ∀ (X₂ : P.parts.erase (minSingletonCell P))
      (g : (P.parts.erase (minSingletonCell P)) → Fin n),
      Cond (mergeMinSingleton P X₂.1 hP (mem_erase.1 X₂.2).2)
        (partitionStepMap hP (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g) ↔ CondG g)
    (Φ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ)
    (hΦ₁ : ∀ (r : Fin s) (i j : Fin s → Fin n), ∑ x : Fin n, Φ (update i r x) j = 0)
    (hΦ₂ : ∀ (r : Fin s) (i j : Fin s → Fin n), ∑ x : Fin n, Φ i (update j r x) = 0) :
    ∑ f ∈ (injLabelings P n).filter (Cond P), Φ (decodeLeft f) (decodeRight f) =
      -∑ Q ∈ succOnePartitions P,
        ∑ g ∈ (injLabelings Q n).filter (Cond Q), Φ (decodeLeft g) (decodeRight g) := by
  classical
  obtain ⟨u, hcell, _, _⟩ := exists_minSingletonCell hP
  let restrict : (P.parts → Fin n) → ((P.parts.erase (minSingletonCell P)) → Fin n) :=
    fun f X ↦ f ⟨X.1, (mem_erase.1 X.2).2⟩
  let extLab (g : (P.parts.erase (minSingletonCell P)) → Fin n) (x : Fin n) : P.parts → Fin n :=
    fun X ↦ if hEq : X.1 = minSingletonCell P then x else g ⟨X.1, mem_erase.2 ⟨hEq, X.2⟩⟩
  have hext_val : ∀ g x w, tuplePairVal (decodeLeft (extLab g x)) (decodeRight (extLab g x)) w =
      if hwu : w = u then x else g ⟨P.part w, mem_erase.2
        ⟨part_ne_minSingletonCell hcell hwu, P.part_mem.2 (mem_univ w)⟩⟩ := fun g x w ↦ by
    rw [tuplePairVal_decode]; dsimp only [extLab]; by_cases hwu : w = u
    · subst hwu; simp [P.part_eq_of_mem (minSingletonCell_mem_parts hP)
        (hcell ▸ mem_singleton_self w)]
    · simp [hwu, part_ne_minSingletonCell hcell hwu]
  let G := univ.filter (fun g : (P.parts.erase (minSingletonCell P)) → Fin n ↦
    Injective g ∧ CondG g)
  have hfiber : ∑ f ∈ (injLabelings P n).filter (Cond P), Φ (decodeLeft f) (decodeRight f) =
      ∑ g ∈ G, ∑ f ∈ (injLabelings P n).filter (fun f ↦ restrict f = g),
        Φ (decodeLeft f) (decodeRight f) := by
    rw [← sum_fiberwise_of_maps_to (g := restrict) (t := G) fun f hf ↦ by
      rw [mem_filter, mem_injLabelings_iff] at hf
      exact mem_filter.2 ⟨mem_univ _,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj (hf.1 h)), (hExtP f).1 hf.2⟩]
    refine sum_congr rfl fun g hg ↦ sum_congr (by
      ext f; simp only [mem_filter, mem_injLabelings_iff]
      refine ⟨fun ⟨⟨hi, _⟩, hr⟩ ↦ ⟨hi, hr⟩, fun ⟨hi, hr⟩ ↦ ?_⟩
      have hG : CondG (restrict f) := hr.symm ▸ (mem_filter.1 hg).2.2
      exact ⟨⟨hi, (hExtP f).2 hG⟩, hr⟩) (fun _ _ ↦ rfl)
  have hcancel : ∀ g ∈ G, ∑ f ∈ (injLabelings P n).filter (fun f ↦ restrict f = g),
        Φ (decodeLeft f) (decodeRight f) = -∑ X₂ : P.parts.erase (minSingletonCell P),
        Φ (decodeLeft (partitionStepMap hP (mem_erase.1 X₂.2).2
            (mem_erase.1 X₂.2).1 g)) (decodeRight (partitionStepMap hP
            (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g)) := fun g hg ↦ by
    have hg_inj : Injective g := (mem_filter.1 hg).2.1
    have hzero : ∑ x : Fin n, Φ (decodeLeft (extLab g x)) (decodeRight (extLab g x)) = 0 := by
      by_cases hn0 : n = 0
      · subst hn0; simp
      · let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn0⟩
        have hupd : ∀ x w, tuplePairVal (decodeLeft (extLab g x)) (decodeRight (extLab g x)) w =
            if w = u then x else
              tuplePairVal (decodeLeft (extLab g x₀)) (decodeRight (extLab g x₀)) w := fun x w ↦ by
          rw [hext_val g x w, hext_val g x₀ w]; by_cases hwu : w = u <;> simp [hwu]
        rcases u with ⟨_ | _, a⟩
        · refine (sum_congr rfl fun x _ ↦ ?_).trans
            (hΦ₁ a (decodeLeft (extLab g x₀)) (decodeRight (extLab g x₀)))
          congr 1 <;> funext b
          · have h := hupd x (false, b); simp only [tuplePairVal_false] at h
            by_cases hb : b = a
            · subst hb; rw [update_self, h]; simp
            · rw [update_of_ne hb, h]; simp [hb]
          · simpa only [tuplePairVal_true, Prod.mk.injEq, Bool.true_eq_false, false_and,
              ↓reduceIte] using hupd x (true, b)
        · refine (sum_congr rfl fun x _ ↦ ?_).trans
            (hΦ₂ a (decodeLeft (extLab g x₀)) (decodeRight (extLab g x₀)))
          congr 1 <;> funext b
          · simpa only [tuplePairVal_false, Prod.mk.injEq, Bool.false_eq_true, false_and,
              ↓reduceIte] using hupd x (false, b)
          · have h := hupd x (true, b); simp only [tuplePairVal_true] at h
            by_cases hb : b = a
            · subst hb; rw [update_self, h]; simp
            · rw [update_of_ne hb, h]; simp [hb]
    let S := univ.image g
    have hsplit := sum_filter_not_add_sum_filter (s := (univ : Finset (Fin n)))
      (p := fun x ↦ x ∈ S) (f := fun x ↦ Φ (decodeLeft (extLab g x)) (decodeRight (extLab g x)))
    rw [hzero] at hsplit
    have hlhs : ∑ f ∈ (injLabelings P n).filter (fun f ↦ restrict f = g),
          Φ (decodeLeft f) (decodeRight f) = ∑ x ∈ univ.filter (fun x ↦ x ∉ S),
          Φ (decodeLeft (extLab g x)) (decodeRight (extLab g x)) := by
      symm; refine sum_bij (fun x _ ↦ extLab g x) ?_ (fun _ _ _ _ h ↦ by
        simpa [extLab] using congrFun h ⟨minSingletonCell P, minSingletonCell_mem_parts hP⟩)
        ?_ (fun _ _ ↦ rfl)
      · intro x hx; have hxnot : x ∉ S := (mem_filter.1 hx).2
        rw [mem_filter, mem_injLabelings_iff]
        refine ⟨fun A B hAB ↦ ?_, funext fun X ↦ by simp [restrict, extLab, (mem_erase.1 X.2).1]⟩
        dsimp only [extLab] at hAB; split_ifs at hAB with hA hB
        · exact Subtype.ext (hA.trans hB.symm)
        · exact absurd (mem_image.2 ⟨⟨B.1, mem_erase.2 ⟨hB, B.2⟩⟩, mem_univ _, hAB.symm⟩) hxnot
        · exact absurd (mem_image.2 ⟨⟨A.1, mem_erase.2 ⟨hA, A.2⟩⟩, mem_univ _, hAB⟩) hxnot
        · exact Subtype.ext (Subtype.mk.inj (hg_inj hAB))
      · intro f hf; rw [mem_filter, mem_injLabelings_iff] at hf
        refine ⟨f ⟨minSingletonCell P, minSingletonCell_mem_parts hP⟩,
          mem_filter.2 ⟨mem_univ _, fun hxS ↦ by
            obtain ⟨X, _, hgx⟩ := mem_image.1 hxS
            exact (mem_erase.1 X.2).1 (Subtype.mk.inj (hf.1 ((congrFun hf.2 X).trans hgx)))⟩,
          funext fun Y ↦ ?_⟩
        dsimp only [extLab]; by_cases hY : Y.1 = minSingletonCell P
        · simp only [hY, ↓reduceDIte]; exact congrArg f (Subtype.ext hY.symm)
        · simp only [hY, ↓reduceDIte]; exact (congrFun hf.2 ⟨Y.1, mem_erase.2 ⟨hY, Y.2⟩⟩).symm
    have hrhs : ∑ x ∈ univ.filter (fun x ↦ x ∈ S),
          Φ (decodeLeft (extLab g x)) (decodeRight (extLab g x)) =
        ∑ X₂ : P.parts.erase (minSingletonCell P),
          Φ (decodeLeft (partitionStepMap hP (mem_erase.1 X₂.2).2
              (mem_erase.1 X₂.2).1 g)) (decodeRight (partitionStepMap hP
              (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g)) := by
      rw [show univ.filter (fun x ↦ x ∈ S) = S from by ext x; simp,
        sum_image (fun _ _ _ _ h ↦ hg_inj h)]
      refine sum_congr rfl fun X₂ _ ↦ ?_
      have hpt : ∀ w, tuplePairVal (decodeLeft (extLab g (g X₂)))
            (decodeRight (extLab g (g X₂))) w = tuplePairVal (decodeLeft (partitionStepMap hP
              (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g)) (decodeRight
              (partitionStepMap hP (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g)) w := fun w ↦ by
        rw [hext_val g (g X₂) w, decode_partitionStepMap hP (mem_erase.1 X₂.2).2
          (mem_erase.1 X₂.2).1 g hcell w]
      congr 1 <;> [exact funext fun a ↦ hpt (false, a); exact funext fun a ↦ hpt (true, a)]
    rw [hlhs, ← hrhs]; linarith
  rw [hfiber, sum_congr rfl hcancel, sum_neg_distrib, sum_comm]; congr 1
  refine sum_bij (fun X₂ _ ↦ mergeMinSingleton P X₂.1 hP (mem_erase.1 X₂.2).2)
    (fun X₂ _ ↦ mem_succOnePartitions_iff.2 <| (partitionStep_iff_exists_mergeMinSingleton _ _).2
      ⟨hP, X₂.1, (mem_erase.1 X₂.2).2, (mem_erase.1 X₂.2).1, rfl⟩)
    (fun A _ B _ h ↦ Subtype.ext (mergeMinSingleton_inj hP (mem_erase.1 A.2).2
      (mem_erase.1 B.2).2 (mem_erase.1 A.2).1 (mem_erase.1 B.2).1 h))
    (fun Q hQ ↦ by
      obtain ⟨_, X₂, hX₂, hne, rfl⟩ :=
        (partitionStep_iff_exists_mergeMinSingleton Q P).1 (mem_succOnePartitions_iff.1 hQ)
      exact ⟨⟨X₂, mem_erase.2 ⟨hne, hX₂⟩⟩, mem_univ _, rfl⟩)
    (fun X₂ _ ↦ by
      let e := mergePartsEquiv hP (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1
      have hbij := (e.symm.arrowCongr (Equiv.refl (Fin n))).bijective
      refine sum_bij (fun g _ ↦ g ∘ e) (fun g hg ↦ mem_filter.2 ⟨mem_injLabelings_iff.2
          ((mem_filter.1 hg).2.1.comp e.injective),
          (hExtQ X₂ g).2 (mem_filter.1 hg).2.2⟩) (fun _ _ _ _ h ↦ hbij.1 h)
        (fun h hh ↦ by
          obtain ⟨g, rfl⟩ := hbij.2 h; rw [mem_filter, mem_injLabelings_iff] at hh
          exact ⟨g, mem_filter.2 ⟨mem_univ _,
            (show g = (g ∘ e) ∘ e.symm from funext fun _ ↦ by simp) ▸ hh.1.comp e.symm.injective,
            (hExtQ X₂ g).1 hh.2⟩, rfl⟩) (fun _ _ ↦ rfl))
private lemma dag_signed_sum_eq_succFin {Adm : PairPartition s → Prop}
    (hAdm_step : ∀ {P Q}, Adm P → PartitionStep Q P → Adm Q) (W : PairPartition s → ℝ)
    (hW : ∀ P, Adm P → P ∉ finalPartitions s → W P = -∑ R ∈ succOnePartitions P, W R)
    {P : PairPartition s} (hP : Adm P) :
    W P = ∑ Q ∈ succFinPartitions P,
      (-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ) * W Q := by
  induction hn : P.parts.card using Nat.strong_induction_on generalizing P with
  | ind k ih =>
    by_cases hfin : P ∈ finalPartitions s
    · simp [succFinPartitions_of_mem_final hfin, ← hn]
    · rw [hW P hP hfin, sum_congr rfl fun R hR ↦ by
        have hstep := mem_succOnePartitions_iff.1 hR; have := partitionStep_card hstep
        exact ih R.parts.card (by omega) (hAdm_step hP hstep) rfl, ← sum_neg_distrib]
      have hext : ∀ R ∈ succOnePartitions P, -∑ Q ∈ succFinPartitions R,
              (-1 : ℝ) ^ (R.parts.card - Q.parts.card) * (partitionPathCount R Q : ℝ) * W Q =
            ∑ Q ∈ succFinPartitions P,
              (-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount R Q : ℝ) * W Q := by
        intro R hR; have hstep := mem_succOnePartitions_iff.1 hR; have := partitionStep_card hstep
        have hsub : succFinPartitions R ⊆ succFinPartitions P := fun Q hQ ↦ by
          rw [mem_succFinPartitions_iff] at hQ ⊢
          exact ⟨partitionLe_trans hQ.1 (partitionLe_of_step hstep), hQ.2⟩
        rw [← sum_neg_distrib]
        refine (sum_subset hsub fun Q hQP hQnot ↦ by
          simp [partitionPathCount_eq_zero_of_not_le fun hle ↦
            hQnot (mem_succFinPartitions_iff.2 ⟨hle, (mem_succFinPartitions_iff.1 hQP).2⟩)]).trans
          (sum_congr rfl fun Q _ ↦ ?_)
        by_cases hQR : PartitionLe Q R
        · have := partitionLe_card_le hQR
          rw [show P.parts.card - Q.parts.card = (R.parts.card - Q.parts.card) + 1 by omega,
            pow_succ]; ring
        · simp [partitionPathCount_eq_zero_of_not_le hQR]
      rw [sum_congr rfl hext, sum_comm]
      refine sum_congr rfl fun Q hQ ↦ ?_
      have hne : P ≠ Q := fun heq ↦ hfin (heq ▸ (mem_succFinPartitions_iff.1 hQ).2)
      rw [← hn, partitionPathCount_eq_sum_succOne hne, Nat.cast_sum, mul_sum, sum_mul]
/-- Expansion of the `ℳ(P)`-sum of a Hoeffding tensor `ξ` over final successors `SuccFin(P)`. -/
theorem sum_restrictedCodes_eq_sum_succFinPartitions {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ₁ : ∀ (r : Fin s) (i p₀ : Fin s → Fin n), ∑ x : Fin n, ξ (update i r x) p₀ = 0)
    {t : Fin s → Option (Fin n)} {r : ℕ}
    {P : PairPartition s} (hP : P ∈ admissiblePartitions t r) (p q : Fin s → Fin n) :
    ∑ f ∈ restrictedCodes t P, ξ (decodeLeft f) p * ξ (decodeRight f) q = ∑ Q ∈ succFinPartitions P,
        (-1 : ℝ) ^ (P.parts.card - Q.parts.card) * (partitionPathCount P Q : ℝ) *
          ∑ g ∈ restrictedCodes t Q, ξ (decodeLeft g) p * ξ (decodeRight g) q := by
  refine dag_signed_sum_eq_succFin (Adm := fun A ↦ A ∈ admissiblePartitions t r)
    (fun {A B} hA hstep ↦ by
      obtain ⟨P₀, hP₀, hle⟩ := mem_admissiblePartitions_iff.1 hA
      exact mem_admissiblePartitions_iff.2
        ⟨P₀, hP₀, partitionLe_trans (partitionLe_of_step hstep) hle⟩)
    (fun A ↦ ∑ f ∈ restrictedCodes t A, ξ (decodeLeft f) p * ξ (decodeRight f) q)
    (fun A hA hnf ↦ ?_) hP
  obtain ⟨u, hcell, huA, _⟩ := exists_minSingletonCell hnf
  have htu : t u.2 = none := by
    cases htu' : t u.2 with
    | none => rfl
    | some v =>
      exfalso; obtain ⟨P₀, hP₀, hle⟩ := mem_admissiblePartitions_iff.1 hA
      obtain ⟨i, j, _, _, _, hi, hj, rfl⟩ := mem_initialPartitions_iff.1 hP₀
      have hPeq : (tuplePairPartition i j).part (false, u.2) =
          (tuplePairPartition i j).part (true, u.2) := by
        rw [tuplePairPartition_part_eq_iff, tuplePairVal_false, tuplePairVal_true,
          hi _ _ htu', hj _ _ htu']
      obtain ⟨Y, hY, hsub⟩ :=
        partitionLe_refines hle ((tuplePairPartition i j).part_mem.2 (mem_univ (false, u.2)))
      have hsame : A.part (false, u.2) = A.part (true, u.2) :=
        (A.part_eq_of_mem hY (hsub ((tuplePairPartition i j).mem_part (mem_univ _)))).trans
          (A.part_eq_of_mem hY (hsub (hPeq ▸ (tuplePairPartition i j).mem_part (mem_univ _)))).symm
      have hpu : A.part u = {u} := A.part_eq_of_mem huA (mem_singleton_self u)
      rcases u with ⟨_ | _, a⟩
      · exact absurd (show (true, a) ∈ ({(false, a)} : Finset (Bool × Fin s)) from
          hpu ▸ hsame ▸ A.mem_part (mem_univ _)) (by simp)
      · exact absurd (show (false, a) ∈ ({(true, a)} : Finset (Bool × Fin s)) from
          hpu ▸ hsame.symm ▸ A.mem_part (mem_univ _)) (by simp)
  have hne_u : ∀ a v, t a = some v → (false, a) ≠ u ∧ (true, a) ≠ u := fun a v hav ↦ by
    have ha : a ≠ u.2 := fun heq ↦ by rw [heq, htu] at hav; cases hav
    exact ⟨fun h ↦ ha (congrArg Prod.snd h), fun h ↦ ha (congrArg Prod.snd h)⟩
  let CondG (g : (A.parts.erase (minSingletonCell A)) → Fin n) : Prop := ∀ a v (hav : t a = some v),
      g ⟨A.part (false, a), mem_erase.2 ⟨part_ne_minSingletonCell hcell (hne_u a v hav).1,
            A.part_mem.2 (mem_univ _)⟩⟩ = v ∧
      g ⟨A.part (true, a), mem_erase.2 ⟨part_ne_minSingletonCell hcell (hne_u a v hav).2,
            A.part_mem.2 (mem_univ _)⟩⟩ = v
  classical
  simpa only [restrictedCodes_def] using sum_condLabelings_step hnf
      (fun _ f ↦ ExtendsPartial t (decodeLeft f) ∧ ExtendsPartial t (decodeRight f)) CondG
      (fun f ↦ ⟨fun ⟨hL, hR⟩ a v hav ↦ ⟨hL a v hav, hR a v hav⟩,
        fun hG ↦ ⟨fun a v hav ↦ (hG a v hav).1, fun a v hav ↦ (hG a v hav).2⟩⟩)
      (fun X₂ g ↦ by
        have hdL : ∀ a v (hav : t a = some v), decodeLeft (partitionStepMap hnf (mem_erase.1 X₂.2).2
              (mem_erase.1 X₂.2).1 g) a = g ⟨A.part (false, a), mem_erase.2
              ⟨part_ne_minSingletonCell hcell (hne_u a v hav).1, A.part_mem.2 (mem_univ _)⟩⟩ :=
          fun a v hav ↦ by simpa only [tuplePairVal_false, (hne_u a v hav).1, ↓reduceDIte] using
            decode_partitionStepMap hnf (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g hcell (false, a)
        have hdR : ∀ a v (hav : t a = some v), decodeRight (partitionStepMap hnf
              (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g) a = g ⟨A.part (true, a), mem_erase.2
              ⟨part_ne_minSingletonCell hcell (hne_u a v hav).2, A.part_mem.2 (mem_univ _)⟩⟩ :=
          fun a v hav ↦ by simpa only [tuplePairVal_true, (hne_u a v hav).2, ↓reduceDIte] using
            decode_partitionStepMap hnf (mem_erase.1 X₂.2).2 (mem_erase.1 X₂.2).1 g hcell (true, a)
        exact ⟨fun ⟨hL, hR⟩ a v hav ↦ ⟨(hdL a v hav).symm.trans (hL a v hav),
            (hdR a v hav).symm.trans (hR a v hav)⟩,
          fun hG ↦ ⟨fun a v hav ↦ (hdL a v hav).trans (hG a v hav).1,
            fun a v hav ↦ (hdR a v hav).trans (hG a v hav).2⟩⟩)
      (fun i j ↦ ξ i p * ξ j q)
      (fun k i j ↦ by simp only [← sum_mul, hξ₁ k i p, zero_mul])
      (fun k i j ↦ by simp only [← mul_sum, hξ₁ k j q, mul_zero])
/-- Expansion of the `[n]^R_Inj`-sum of a Hoeffding tensor `ξ` over final successors
`SuccFin(R)`. -/
theorem sum_injLabelings_eq_sum_succFinPartitions {ξ : (Fin s → Fin n) → (Fin s → Fin n) → ℝ}
    (hξ₂ : ∀ (r : Fin s) (i₀ p : Fin s → Fin n), ∑ x : Fin n, ξ i₀ (update p r x) = 0)
    (R : PairPartition s) (p q : Fin s → Fin n) :
    ∑ f ∈ injLabelings R n, ξ p (decodeLeft f) * ξ q (decodeRight f) = ∑ S ∈ succFinPartitions R,
        (-1 : ℝ) ^ (R.parts.card - S.parts.card) * (partitionPathCount R S : ℝ) *
          ∑ g ∈ injLabelings S n, ξ p (decodeLeft g) * ξ q (decodeRight g) :=
  dag_signed_sum_eq_succFin (Adm := fun _ ↦ True) (fun _ _ ↦ trivial)
    (fun A ↦ ∑ f ∈ injLabelings A n, ξ p (decodeLeft f) * ξ q (decodeRight f))
    (fun A _ hnf ↦ by
      simpa using sum_condLabelings_step hnf (fun _ _ ↦ True) (fun _ ↦ True)
        (fun _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) (fun i j ↦ ξ p i * ξ q j)
        (fun k i j ↦ by simp only [← sum_mul, hξ₂ k p i, zero_mul])
        (fun k i j ↦ by simp only [← mul_sum, hξ₂ k q j, mul_zero])) trivial

end CodingAndHoeffding

end Papers.arxiv_2205_00708

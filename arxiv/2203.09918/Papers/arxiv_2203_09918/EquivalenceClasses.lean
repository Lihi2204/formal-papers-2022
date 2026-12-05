module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josep Fàbrega, Jaume Martí-Farré, Xavier
   Munoz, "Distance-layer structure of the De Bruijn and Kautz digraphs: analysis and
   application to deflection routing (with examples and remarks)", arXiv:2203.09918,
   https://arxiv.org/abs/2203.09918. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_09918.DeflectionLemmas
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.CardEmbedding

/-!
# Vertex Equivalence Classes and Stirling Class Counts

This module formalizes the alphabet-permutation equivalence relation on vertices of `B(d, D)` and
`K(d, D)` (Section 2.3), the falling-factorial orbit-size formulas `|V_{s,j}|`, independence of
the class counts `n_s` from `d` via canonical patterns, the Stirling-number formulas for `n_s`,
and closed-form evaluations for small `s`.

## Main declarations

- `vertexPermEquiv`, `vertexSetoid`, `distinctSymbolCount`, `vertexClass`, `vertexClassesFinset`:
  equivalence classes under alphabet permutations `σ : Equiv.Perm α` and partition of `V`.
- `card_vertexClass`, `card_vertexClass_descFactorial`: orbit cardinality
  `|V_{s,j}| = (Fintype.card α).descFactorial s`.
- `CanonicalPatternSet`, `classCount`, `totalClassCount`, `card_vertexClassesFinset_with_symbols`,
  `sum_classCount_mul_descFactorial`, `classCount_deBruijn_eq_stirlingSecond`,
  `classCount_kautz_eq_stirlingSecond`: `d`-independent class counts `n_s`, total class count `l`,
  Stirling formulas, and small-`s` evaluations for `B(d, D)` and `K(d, D)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2203.09918`), Section 2.3:
- Partition `(part)` and `(part-2)` (lines 353–377): `vertexPermEquiv`, `vertexClassesFinset`,
  `card_vertexClass`, `classCount`, `sum_classCount_mul_descFactorial`,
  `classCount_deBruijn_eq_stirlingSecond`, `classCount_kautz_eq_stirlingSecond`, and small-`s`
  evaluations.

## Formalization Notes

- In `main.tex` line 372, the De Bruijn count `n_2` is printed as `(2^D - 1)/2`; the exact
  value is `2^{D - 1} - 1 = (2^D - 2) / 2` (`classCount_deBruijn_two`), strictly differing from
  `(2^D - 1) / 2` in `ℝ` for every `1 ≤ D` (`classCount_deBruijn_two_ne_printed`).
- In `main.tex` line 372, the class count `l = ∑_s n_s` requires `D ≤ Fintype.card α`
  (`card_vertexClassesFinset_eq_totalClassCount`); in general the sum truncates at
  `min (Fintype.card α) D` (`card_vertexClassesFinset_eq_sum_min`), giving `4 < 5` classes for
  `K(2, 4)` on `Fin 3` and `B(2, 3)` on `Fin 2`
  (`card_vertexClassesFinset_lt_totalClassCount_examples`).
-/

@[expose] public section

namespace Papers.arxiv_2203_09918

open Finset

section PermEquivalence

/-- Two vertices `u, v` are equivalent under alphabet permutations if some `σ : Equiv.Perm α`
satisfies `NetworkVertex.mapEquiv σ kind D u = v`. -/
def vertexPermEquiv (kind : NetworkKind) {α : Type*} (D : ℕ)
    (u v : NetworkVertex kind α D) : Prop :=
  ∃ σ : Equiv.Perm α, NetworkVertex.mapEquiv σ kind D u = v

lemma vertexPermEquiv_iff {kind : NetworkKind} {α : Type*} {D : ℕ}
    {u v : NetworkVertex kind α D} :
    vertexPermEquiv kind D u v ↔ ∃ σ : Equiv.Perm α, NetworkVertex.mapEquiv σ kind D u = v :=
  Iff.rfl

private lemma mapEquiv_one {kind : NetworkKind} {α : Type*} {D : ℕ}
    (u : NetworkVertex kind α D) :
    NetworkVertex.mapEquiv (1 : Equiv.Perm α) kind D u = u := by
  apply NetworkVertex.ext
  simp

private lemma mapEquiv_mul {kind : NetworkKind} {α : Type*} {D : ℕ}
    (τ σ : Equiv.Perm α) (u : NetworkVertex kind α D) :
    NetworkVertex.mapEquiv (τ * σ) kind D u =
      NetworkVertex.mapEquiv τ kind D (NetworkVertex.mapEquiv σ kind D u) := by
  apply NetworkVertex.ext
  simp [List.map_map]

lemma equivalence_vertexPermEquiv (kind : NetworkKind) (α : Type*) (D : ℕ) :
    Equivalence (vertexPermEquiv kind (α := α) D) where
  refl u := ⟨1, mapEquiv_one u⟩
  symm := by
    rintro u v ⟨σ, rfl⟩
    refine ⟨σ.symm, ?_⟩
    apply NetworkVertex.ext
    simp
  trans := by
    rintro u v w ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨τ * σ, mapEquiv_mul τ σ u⟩

/-- Setoid on `NetworkVertex kind α D` induced by alphabet permutations. -/
def vertexSetoid (kind : NetworkKind) (α : Type*) (D : ℕ) : Setoid (NetworkVertex kind α D) where
  r := vertexPermEquiv kind D
  iseqv := equivalence_vertexPermEquiv kind α D

/-- Number of distinct alphabet symbols occurring in the sequence representation of `v`. -/
def distinctSymbolCount {kind : NetworkKind} {α : Type*} {D : ℕ} [DecidableEq α]
    (v : NetworkVertex kind α D) : ℕ :=
  v.seq.toFinset.card

lemma distinctSymbolCount_mapEquiv {kind : NetworkKind} {α : Type*} {D : ℕ} [DecidableEq α]
    (σ : Equiv.Perm α) (v : NetworkVertex kind α D) :
    distinctSymbolCount (NetworkVertex.mapEquiv σ kind D v) = distinctSymbolCount v := by
  have h : (v.seq.map σ).toFinset = v.seq.toFinset.image σ := by
    ext x
    simp
  rw [distinctSymbolCount, NetworkVertex.seq_mapEquiv, h,
    Finset.card_image_of_injective _ σ.injective]
  rfl

lemma distinctSymbolCount_eq_of_equiv {kind : NetworkKind} {α : Type*} {D : ℕ} [DecidableEq α]
    {u v : NetworkVertex kind α D} (h : vertexPermEquiv kind D u v) :
    distinctSymbolCount u = distinctSymbolCount v := by
  obtain ⟨σ, rfl⟩ := h
  exact (distinctSymbolCount_mapEquiv σ u).symm

lemma distinctSymbolCount_bounds {kind : NetworkKind} {α : Type*} {D : ℕ}
    [Fintype α] [DecidableEq α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) (hD : 1 ≤ D)
    (v : NetworkVertex kind α D) :
    (kind = .deBruijn → 1 ≤ distinctSymbolCount v) ∧
      (kind = .kautz → 2 ≤ D → 2 ≤ distinctSymbolCount v) ∧
      distinctSymbolCount v ≤ min (alphabetCard kind d) D := by
  refine ⟨fun _ ↦ ?_, fun hk hD2 ↦ ?_, ?_⟩
  · have hmem : v.seq[0]'(by rw [v.length_seq]; omega) ∈ v.seq.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    exact Finset.card_pos.mpr ⟨_, hmem⟩
  · have hne : v.seq[0]'(by rw [v.length_seq]; omega) ≠
        v.seq[1]'(by rw [v.length_seq]; omega) := by
      have hchain : v.seq.IsChain (· ≠ ·) := by
        subst hk
        exact v.isChain_seq_of_kautz
      exact List.isChain_iff_getElem.mp hchain 0 (by rw [v.length_seq]; omega)
    have hsub : ({v.seq[0]'(by rw [v.length_seq]; omega),
        v.seq[1]'(by rw [v.length_seq]; omega)} : Finset α) ⊆ v.seq.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> exact List.mem_toFinset.mpr (List.getElem_mem _)
    have h2 : ({v.seq[0]'(by rw [v.length_seq]; omega),
        v.seq[1]'(by rw [v.length_seq]; omega)} : Finset α).card = 2 := Finset.card_pair hne
    exact h2 ▸ Finset.card_le_card hsub
  · refine le_min ?_ ?_
    · rw [← hcard]
      exact Finset.card_le_univ _
    · exact (List.toFinset_card_le v.seq).trans v.length_seq.le

/-- Equivalence class `vertexClass kind D u` of all vertices permutation-equivalent to `u`. -/
noncomputable def vertexClass {α : Type*} [Fintype α] (kind : NetworkKind) (D : ℕ)
    (u : NetworkVertex kind α D) : Finset (NetworkVertex kind α D) := by
  classical
  exact Finset.univ.filter (vertexPermEquiv kind D u)

@[simp, grind =]
lemma mem_vertexClass {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {u v : NetworkVertex kind α D} :
    v ∈ vertexClass kind D u ↔ vertexPermEquiv kind D u v := by
  classical
  simp [vertexClass]

lemma self_mem_vertexClass {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    (u : NetworkVertex kind α D) : u ∈ vertexClass kind D u :=
  mem_vertexClass.mpr ((equivalence_vertexPermEquiv kind α D).refl u)

lemma vertexClass_nonempty {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    (u : NetworkVertex kind α D) : (vertexClass kind D u).Nonempty :=
  ⟨u, self_mem_vertexClass u⟩

lemma vertexClass_eq_iff {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {u v : NetworkVertex kind α D} :
    vertexClass kind D u = vertexClass kind D v ↔ vertexPermEquiv kind D u v := by
  have heq := equivalence_vertexPermEquiv kind α D
  constructor
  · intro h
    have hmem : u ∈ vertexClass kind D v := h ▸ self_mem_vertexClass u
    exact heq.symm (mem_vertexClass.mp hmem)
  · intro huv
    ext w
    simp only [mem_vertexClass]
    exact ⟨fun huw ↦ heq.trans (heq.symm huv) huw, fun hvw ↦ heq.trans huv hvw⟩

lemma vertexClass_disjoint_or_eq {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    (u v : NetworkVertex kind α D) :
    vertexClass kind D u = vertexClass kind D v ∨
      Disjoint (vertexClass kind D u) (vertexClass kind D v) := by
  by_cases h : vertexPermEquiv kind D u v
  · exact Or.inl (vertexClass_eq_iff.mpr h)
  · right
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rw [mem_vertexClass] at hwu hwv
    have heq := equivalence_vertexPermEquiv kind α D
    exact h (heq.trans hwu (heq.symm hwv))

/-- Finite set of all alphabet-permutation equivalence classes partitioning `V`. -/
noncomputable def vertexClassesFinset (kind : NetworkKind) (α : Type*) [Fintype α] (D : ℕ) :
    Finset (Finset (NetworkVertex kind α D)) := by
  classical
  exact Finset.univ.image (vertexClass kind D)

lemma mem_vertexClassesFinset {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {C : Finset (NetworkVertex kind α D)} :
    C ∈ vertexClassesFinset kind α D ↔ ∃ u, vertexClass kind D u = C := by
  classical
  simp [vertexClassesFinset]

lemma vertexClassesFinset_nonempty_of_mem {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {C : Finset (NetworkVertex kind α D)} (hC : C ∈ vertexClassesFinset kind α D) :
    C.Nonempty := by
  obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
  exact vertexClass_nonempty u

lemma pairwiseDisjoint_vertexClassesFinset (kind : NetworkKind) (α : Type*) [Fintype α] (D : ℕ) :
    (vertexClassesFinset kind α D : Set (Finset (NetworkVertex kind α D))).PairwiseDisjoint id := by
  intro C₁ hC₁ C₂ hC₂ hne
  obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp (Finset.mem_coe.mp hC₁)
  obtain ⟨v, rfl⟩ := mem_vertexClassesFinset.mp (Finset.mem_coe.mp hC₂)
  exact (vertexClass_disjoint_or_eq u v).resolve_left hne

lemma biUnion_vertexClassesFinset (kind : NetworkKind) (α : Type*) [Fintype α] [DecidableEq α]
    (D : ℕ) :
    (vertexClassesFinset kind α D).biUnion id = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, mem_vertexClassesFinset, id_eq, Finset.mem_univ, iff_true]
  exact ⟨vertexClass kind D v, ⟨v, rfl⟩, self_mem_vertexClass v⟩

theorem sum_vertexClassesFinset_eq_univ {kind : NetworkKind} {α : Type*} [Fintype α] {D : ℕ}
    {β : Type*} [AddCommMonoid β] (f : NetworkVertex kind α D → β) :
    ∑ C ∈ vertexClassesFinset kind α D, ∑ v ∈ C, f v = ∑ v : NetworkVertex kind α D, f v := by
  classical
  rw [← biUnion_vertexClassesFinset kind α D]
  exact (Finset.sum_biUnion (pairwiseDisjoint_vertexClassesFinset kind α D)).symm

end PermEquivalence

section OrbitCardinality

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private noncomputable def extendEmbeddingToPerm [Fintype α] [DecidableEq α]
    {S : Finset α} (f : S ↪ α) :
    { σ : Equiv.Perm α // ∀ a (ha : a ∈ S), σ a = f ⟨a, ha⟩ } := by
  classical
  let T : Finset α := Finset.univ.map f
  have hcard_ST : S.card = T.card := by
    rw [Finset.card_map, Finset.card_univ, Fintype.card_coe]
  have hcard_compl : Fintype.card { x : α // x ∉ S } = Fintype.card { y : α // y ∉ T } := by
    simp only [Fintype.card_subtype_compl, Fintype.card_coe, hcard_ST]
  let g : { x : α // x ∉ S } ≃ { y : α // y ∉ T } := Fintype.equivOfCardEq hcard_compl
  let φ : α → α := fun a ↦ if ha : a ∈ S then f ⟨a, ha⟩ else (g ⟨a, ha⟩).1
  have hinj : Function.Injective φ := by
    intro a₁ a₂ h
    by_cases ha₁ : a₁ ∈ S <;> by_cases ha₂ : a₂ ∈ S
    · simp only [φ, ha₁, ha₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (f.injective h)
    · simp only [φ, ha₁, ha₂, ↓reduceDIte] at h
      have hmem : f ⟨a₁, ha₁⟩ ∈ T := Finset.mem_map.mpr ⟨⟨a₁, ha₁⟩, Finset.mem_univ _, rfl⟩
      rw [h] at hmem
      exact absurd hmem (g ⟨a₂, ha₂⟩).2
    · simp only [φ, ha₁, ha₂, ↓reduceDIte] at h
      have hmem : f ⟨a₂, ha₂⟩ ∈ T := Finset.mem_map.mpr ⟨⟨a₂, ha₂⟩, Finset.mem_univ _, rfl⟩
      rw [← h] at hmem
      exact absurd hmem (g ⟨a₁, ha₁⟩).2
    · simp only [φ, ha₁, ha₂, ↓reduceDIte] at h
      exact congrArg Subtype.val (g.injective (Subtype.ext h))
  refine ⟨Equiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩), ?_⟩
  intro a ha
  change φ a = f ⟨a, ha⟩
  simp [φ, ha]

/-- **Orbit size formula**: every equivalence class containing `u` (`s = distinctSymbolCount u`)
has cardinality `(Fintype.card α).descFactorial s`. -/
theorem card_vertexClass [Fintype α] [DecidableEq α] (u : NetworkVertex kind α D) :
    (vertexClass kind D u).card = (Fintype.card α).descFactorial (distinctSymbolCount u) := by
  classical
  let S : Finset α := u.seq.toFinset
  have heq_card : (vertexClass kind D u).card = Fintype.card (S ↪ α) := by
    refine Finset.card_bij
      (fun v hv ↦ ⟨fun x ↦ v.seq[u.seq.idxOf x.1]'(by
          have hmem : x.1 ∈ u.seq := List.mem_toFinset.mp x.2
          rw [v.length_seq]
          exact Nat.lt_of_lt_of_eq (List.idxOf_lt_length_of_mem hmem) u.length_seq),
        by
          intro x₁ x₂ h
          obtain ⟨σ, rfl⟩ := mem_vertexClass.mp hv
          simp only [NetworkVertex.seq_mapEquiv, List.getElem_map] at h
          have hx₁ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x₁.2))
          have hx₂ := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_toFinset.mp x₂.2))
          rw [hx₁, hx₂] at h
          exact Subtype.ext (σ.injective h)⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ hv₁ v₂ hv₂ h ↦ by
        obtain ⟨σ₁, rfl⟩ := mem_vertexClass.mp hv₁
        obtain ⟨σ₂, rfl⟩ := mem_vertexClass.mp hv₂
        apply NetworkVertex.ext
        apply List.ext_getElem (by simp)
        intro k hk1 _
        simp only [NetworkVertex.seq_mapEquiv, List.length_map, u.length_seq] at hk1
        have hk_len : k < u.seq.length := by rw [u.length_seq]; exact hk1
        have hmem : u.seq[k]'hk_len ∈ u.seq := List.getElem_mem _
        have hf := congrArg (fun (e : S ↪ α) ↦ e ⟨u.seq[k]'hk_len, List.mem_toFinset.mpr hmem⟩) h
        have hidx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        simp only [Function.Embedding.coeFn_mk, NetworkVertex.seq_mapEquiv,
          List.getElem_map] at hf ⊢
        rw [hidx] at hf
        exact hf)
      (fun f _ ↦ by
        obtain ⟨σ, hσ⟩ := extendEmbeddingToPerm f
        refine ⟨NetworkVertex.mapEquiv σ kind D u, mem_vertexClass.mpr ⟨σ, rfl⟩, ?_⟩
        ext x
        have hmem := List.mem_toFinset.mp x.2
        have hidx := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
        simp only [Function.Embedding.coeFn_mk, NetworkVertex.seq_mapEquiv, List.getElem_map]
        rw [hidx]
        exact hσ x.1 x.2)
  rw [heq_card, Fintype.card_embedding_eq, Fintype.card_coe]
  rfl

/-- Explicit falling-factorial cardinality formula for `|V_{s,j}|` in `B(d, D)` and `K(d, D)`. -/
theorem card_vertexClass_descFactorial [Fintype α] [DecidableEq α] {d : ℕ}
    (hcard : Fintype.card α = alphabetCard kind d) (u : NetworkVertex kind α D) :
    (kind = .deBruijn →
      (vertexClass kind D u).card = d.descFactorial (distinctSymbolCount u)) ∧
    (kind = .kautz →
      (vertexClass kind D u).card = (d + 1).descFactorial (distinctSymbolCount u)) := by
  rw [card_vertexClass u, hcard]
  refine ⟨fun hk ↦ ?_, fun hk ↦ ?_⟩
  · have ha : alphabetCard kind d = d := by rw [hk, alphabetCard_deBruijn]
    rw [ha]
  · have ha : alphabetCard kind d = d + 1 := by rw [hk, alphabetCard_kautz]
    rw [ha]

end OrbitCardinality

section CanonicalPatternsAndStirling

variable {kind : NetworkKind} {α : Type*} {D : ℕ}

private lemma mapEquiv_dedup [DecidableEq α] (σ : Equiv.Perm α) (l : List α) :
    (l.map σ).dedup = l.dedup.map σ := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hmem : σ a ∈ t.map σ ↔ a ∈ t := by simp [σ.injective.eq_iff]
    by_cases ha : a ∈ t
    · have ha' : σ a ∈ t.map σ := hmem.mpr ha
      simp [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem ha', ih]
    · have ha' : σ a ∉ t.map σ := mt hmem.mp ha
      simp [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem ha', ih]

private lemma idxOf_map_of_injective {β γ : Type*} [DecidableEq β] [DecidableEq γ]
    (f : β → γ) (hf : Function.Injective f) (l : List β) (a : β) :
    (l.map f).idxOf (f a) = l.idxOf a := by
  induction l with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases hax : x = a
    · subst hax; simp
    · have hfx : f x ≠ f a := hf.ne hax
      simp [beq_false_of_ne hax, beq_false_of_ne hfx, ih]

private lemma dedup_map_of_injOn [DecidableEq α] {β : Type*} [DecidableEq β]
    (f : α → β) (l : List α) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) :
    (l.map f).dedup = l.dedup.map f := by
  induction l with
  | nil => simp
  | cons a t ih =>
    have hinj_t : ∀ x ∈ t, ∀ y ∈ t, f x = f y → x = y := fun x hx y hy ↦
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)
    have ih' := ih hinj_t
    have hmem : f a ∈ t.map f ↔ a ∈ t := by
      constructor
      · intro h
        obtain ⟨b, hb, hfb⟩ := List.mem_map.mp h
        have hab := hinj b (List.mem_cons_of_mem a hb) a List.mem_cons_self hfb
        rwa [← hab]
      · intro ha; exact List.mem_map_of_mem ha
    by_cases ha : a ∈ t
    · have ha' : f a ∈ t.map f := hmem.mpr ha
      simp [List.dedup_cons_of_mem ha, List.dedup_cons_of_mem ha', ih']
    · have ha' : f a ∉ t.map f := mt hmem.mp ha
      simp [List.dedup_cons_of_notMem ha, List.dedup_cons_of_notMem ha', ih']

private lemma idxOf_dedup_eq_self {l : List α} [DecidableEq α] (hnodup : l.Nodup)
    {k : ℕ} (hk : k < l.length) : l.idxOf (l[k]'hk) = k := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a t ih =>
    cases k with
    | zero => simp
    | succ k' =>
      rw [List.nodup_cons] at hnodup
      have hne : a ≠ t[k']'(by simpa using hk) := fun h ↦ hnodup.1 (h ▸ List.getElem_mem _)
      simp [List.idxOf_cons, beq_false_of_ne hne, ih hnodup.2 (by simpa using hk)]

private lemma map_idxOf_mem_dedup [DecidableEq α] (l : List α) :
    (l.dedup).map l.dedup.idxOf = List.range l.dedup.length := by
  apply List.ext_getElem
  · simp
  · intro k hk1 _
    simp only [List.length_map] at hk1
    rw [List.getElem_map, List.getElem_range]
    exact idxOf_dedup_eq_self (List.nodup_dedup l) hk1

/-- Canonical `ℕ`-valued pattern of a vertex `v`, invariant on permutation equivalence classes. -/
def canonicalPattern [DecidableEq α] (v : NetworkVertex kind α D) : List ℕ :=
  v.seq.map v.seq.dedup.idxOf

lemma length_canonicalPattern [DecidableEq α] (v : NetworkVertex kind α D) :
    (canonicalPattern v).length = D := by
  simp [canonicalPattern, v.length_seq]

lemma dedup_canonicalPattern [DecidableEq α] (v : NetworkVertex kind α D) :
    (canonicalPattern v).dedup = List.range (distinctSymbolCount v) := by
  have hinj : ∀ x ∈ v.seq, ∀ y ∈ v.seq,
      v.seq.dedup.idxOf x = v.seq.dedup.idxOf y → x = y := by
    intro x hx y hy h
    have hix := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr hx))
    have hiy := List.getElem_idxOf (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr hy))
    rw [← hix, ← hiy]
    congr 1
  have hdedup : (canonicalPattern v).dedup = v.seq.dedup.map v.seq.dedup.idxOf :=
    dedup_map_of_injOn v.seq.dedup.idxOf v.seq hinj
  have hlen : v.seq.dedup.length = distinctSymbolCount v := by
    simp only [distinctSymbolCount, ← List.toFinset_card_of_nodup (List.nodup_dedup v.seq)]
    congr 1; ext a; simp
  rw [hdedup, map_idxOf_mem_dedup, hlen]

lemma canonicalPattern_mapEquiv [DecidableEq α] (σ : Equiv.Perm α)
    (v : NetworkVertex kind α D) :
    canonicalPattern (NetworkVertex.mapEquiv σ kind D v) = canonicalPattern v := by
  simp only [canonicalPattern, NetworkVertex.seq_mapEquiv, mapEquiv_dedup, List.map_map]
  exact List.map_congr_left fun a _ ↦ idxOf_map_of_injective σ σ.injective v.seq.dedup a

lemma canonicalPattern_eq_iff [Finite α] [DecidableEq α] (u v : NetworkVertex kind α D) :
    canonicalPattern u = canonicalPattern v ↔ vertexPermEquiv kind D u v := by
  have := Fintype.ofFinite α
  constructor
  · intro heq
    have hdedup_eq := congrArg List.dedup heq
    rw [dedup_canonicalPattern, dedup_canonicalPattern] at hdedup_eq
    have hlen_range := congrArg List.length hdedup_eq
    simp only [List.length_range] at hlen_range
    have hulen : u.seq.dedup.length = distinctSymbolCount u := by
      simp only [distinctSymbolCount, ← List.toFinset_card_of_nodup (List.nodup_dedup u.seq)]
      congr 1; ext a; simp
    have hvlen : v.seq.dedup.length = distinctSymbolCount v := by
      simp only [distinctSymbolCount, ← List.toFinset_card_of_nodup (List.nodup_dedup v.seq)]
      congr 1; ext a; simp
    have hinj_v : ∀ i j : Fin u.seq.dedup.length,
        v.seq.dedup[i.1]'(by omega) = v.seq.dedup[j.1]'(by omega) → i = j := by
      intro i j hij
      have hnd := List.nodup_dedup v.seq
      rw [List.nodup_iff_injective_getElem] at hnd
      have hij' : (⟨i.1, by omega⟩ : Fin v.seq.dedup.length) = ⟨j.1, by omega⟩ := hnd hij
      exact Fin.ext (Fin.mk.inj hij')
    let f : u.seq.toFinset ↪ α :=
      { toFun := fun x ↦
          v.seq.dedup[u.seq.dedup.idxOf x.1]'(by
            have hmx : x.1 ∈ u.seq.dedup := List.mem_dedup.mpr (List.mem_toFinset.mp x.2)
            have hlt := List.idxOf_lt_length_of_mem hmx
            omega)
        inj' := by
          intro x₁ x₂ hx
          have hmx₁ : x₁.1 ∈ u.seq.dedup := List.mem_dedup.mpr (List.mem_toFinset.mp x₁.2)
          have hmx₂ : x₂.1 ∈ u.seq.dedup := List.mem_dedup.mpr (List.mem_toFinset.mp x₂.2)
          have hlt₁ := List.idxOf_lt_length_of_mem hmx₁
          have hlt₂ := List.idxOf_lt_length_of_mem hmx₂
          have hij := hinj_v ⟨_, hlt₁⟩ ⟨_, hlt₂⟩ hx
          have hidx_eq : u.seq.dedup.idxOf x₁.1 = u.seq.dedup.idxOf x₂.1 := congrArg Fin.val hij
          have h1 := List.getElem_idxOf hlt₁
          have h2 := List.getElem_idxOf hlt₂
          have he : u.seq.dedup[u.seq.dedup.idxOf x₁.1]'hlt₁ =
              u.seq.dedup[u.seq.dedup.idxOf x₂.1]'hlt₂ := by
            congr 1
          exact Subtype.ext (h1.symm.trans (he.trans h2)) }
    obtain ⟨σ, hσ⟩ := extendEmbeddingToPerm f
    refine ⟨σ, NetworkVertex.ext ?_⟩
    apply List.ext_getElem (by simp [u.length_seq, v.length_seq])
    intro k hk1 hk2
    simp only [NetworkVertex.seq_mapEquiv, List.length_map, u.length_seq] at hk1
    rw [v.length_seq] at hk2
    simp only [NetworkVertex.seq_mapEquiv, List.getElem_map]
    have hmem_k : u.seq[k]'(by rw [u.length_seq]; exact hk1) ∈ u.seq.toFinset :=
      List.mem_toFinset.mpr (List.getElem_mem _)
    rw [hσ _ hmem_k]
    dsimp only [f]
    have hpat_k := congrArg (fun l : List ℕ ↦ l[k]?) heq
    simp only [canonicalPattern, List.getElem?_map,
      List.getElem?_eq_getElem (by rw [u.length_seq]; exact hk1),
      List.getElem?_eq_getElem (by rw [v.length_seq]; exact hk2),
      Option.map_some, Option.some.injEq] at hpat_k
    have hlt_v : v.seq.dedup.idxOf (v.seq[k]'(by rw [v.length_seq]; exact hk2)) <
        v.seq.dedup.length :=
      List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.getElem_mem _))
    have helem :
        v.seq.dedup[u.seq.dedup.idxOf (u.seq[k]'(by rw [u.length_seq]; exact hk1))]'(by
          have := List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.mem_toFinset.mp hmem_k))
          omega) =
        v.seq.dedup[v.seq.dedup.idxOf (v.seq[k]'(by rw [v.length_seq]; exact hk2))]'hlt_v := by
      congr 1
    exact helem.trans (List.getElem_idxOf hlt_v)
  · rintro ⟨σ, rfl⟩
    exact (canonicalPattern_mapEquiv σ u).symm

/-- Canonical `Fin D → Fin D` pattern configurations with `s` distinct symbols, independent of
the alphabet `α` and degree `d`. -/
noncomputable def CanonicalPatternSet (kind : NetworkKind) (D s : ℕ) :
    Finset (Fin D → Fin D) := by
  classical
  exact Finset.univ.filter fun f ↦
    (List.ofFn (fun i ↦ (f i).1)).dedup = List.range s ∧
      (kind = .kautz → (List.ofFn (fun i ↦ (f i).1)).IsChain (· ≠ ·))

/-- Number `n_s` of vertex equivalence classes with `s` distinct symbols, independent of `d`. -/
noncomputable def classCount (kind : NetworkKind) (D s : ℕ) : ℕ :=
  (CanonicalPatternSet kind D s).card

/-- Total number `l = ∑_{s ≤ D} n_s` of canonical vertex equivalence patterns of length `D`. -/
noncomputable def totalClassCount (kind : NetworkKind) (D : ℕ) : ℕ :=
  ∑ s ∈ Finset.range (D + 1), classCount kind D s

lemma mem_canonicalPatternSet {kind : NetworkKind} {D s : ℕ} {f : Fin D → Fin D} :
    f ∈ CanonicalPatternSet kind D s ↔
      (List.ofFn (fun i ↦ (f i).1)).dedup = List.range s ∧
        (kind = .kautz → (List.ofFn (fun i ↦ (f i).1)).IsChain (· ≠ ·)) := by
  classical
  simp [CanonicalPatternSet]

lemma classCount_eq_zero_of_lt (kind : NetworkKind) {D s : ℕ} (h : D < s) :
    classCount kind D s = 0 := by
  rw [classCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro f hf
  rw [mem_canonicalPatternSet] at hf
  have hlen := congrArg List.length hf.1
  rw [List.length_range] at hlen
  have hle : (List.ofFn (fun i ↦ (f i).1)).dedup.length ≤ D := by
    simpa using List.Sublist.length_le (List.dedup_sublist (List.ofFn (fun i ↦ (f i).1)))
  omega

private lemma isChain_canonicalPattern_of_kautz [DecidableEq α] (v : NetworkVertex .kautz α D) :
    (canonicalPattern v).IsChain (· ≠ ·) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [canonicalPattern, List.length_map] at hi
  simp only [canonicalPattern, List.getElem_map]
  intro heq
  have hlt1 : i < v.seq.length := by omega
  have hlt2 : i + 1 < v.seq.length := hi
  have h1 := List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.getElem_mem hlt1)))
  have h2 := List.getElem_idxOf
    (List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.getElem_mem hlt2)))
  have he : v.seq.dedup[v.seq.dedup.idxOf (v.seq[i]'hlt1)]'(
      List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.getElem_mem hlt1))) =
      v.seq.dedup[v.seq.dedup.idxOf (v.seq[i + 1]'hlt2)]'(
        List.idxOf_lt_length_of_mem (List.mem_dedup.mpr (List.getElem_mem hlt2))) := by
    congr 1
  exact List.isChain_iff_getElem.mp v.isChain_seq_of_kautz i hi (h1.symm.trans (he.trans h2))

private lemma pairwiseDisjoint_symbolFilter [Fintype α] [DecidableEq α]
    (kind : NetworkKind) (D : ℕ) :
    (Finset.range (D + 1) : Set ℕ).PairwiseDisjoint (fun s ↦
      (vertexClassesFinset kind α D).filter (fun C ↦ ∀ v ∈ C, distinctSymbolCount v = s)) := by
  intro s₁ _ s₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro C hC₁ hC₂
  obtain ⟨v, hv⟩ := vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC₁).1
  exact hne (((Finset.mem_filter.mp hC₁).2 v hv).symm.trans ((Finset.mem_filter.mp hC₂).2 v hv))

private lemma biUnion_symbolFilter [Fintype α] [DecidableEq α]
    (kind : NetworkKind) (D : ℕ) :
    (Finset.range (D + 1)).biUnion (fun s ↦
      (vertexClassesFinset kind α D).filter (fun C ↦ ∀ v ∈ C, distinctSymbolCount v = s)) =
      vertexClassesFinset kind α D := by
  ext C
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
  constructor
  · rintro ⟨_, _, hC, _⟩; exact hC
  · intro hC
    obtain ⟨v, hv⟩ := vertexClassesFinset_nonempty_of_mem hC
    refine ⟨distinctSymbolCount v, Nat.lt_succ_of_le ?_, hC, fun w hw ↦ ?_⟩
    · calc distinctSymbolCount v ≤ v.seq.length := v.seq.toFinset_card_le
        _ = D := v.length_seq
    · obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp hC
      have heq := equivalence_vertexPermEquiv kind α D
      have huv : vertexPermEquiv kind D u v := mem_vertexClass.mp hv
      have huw : vertexPermEquiv kind D u w := mem_vertexClass.mp hw
      exact distinctSymbolCount_eq_of_equiv (heq.trans (heq.symm huw) huv)

private noncomputable def classRep [Fintype α] {kind : NetworkKind} {D : ℕ}
    (C : Finset (NetworkVertex kind α D)) (hC : C ∈ vertexClassesFinset kind α D) :
    NetworkVertex kind α D :=
  (vertexClassesFinset_nonempty_of_mem hC).choose

private lemma classRep_mem [Fintype α] {kind : NetworkKind} {D : ℕ}
    {C : Finset (NetworkVertex kind α D)} (hC : C ∈ vertexClassesFinset kind α D) :
    classRep C hC ∈ C :=
  (vertexClassesFinset_nonempty_of_mem hC).choose_spec

/-- **Independence of `n_s` from `α` and `d`**: the number of equivalence classes in
`vertexClassesFinset kind α D` whose vertices have `s` distinct symbols equals `classCount kind D s`
whenever `s ≤ Fintype.card α`, and `0` otherwise. -/
theorem card_vertexClassesFinset_with_symbols [Fintype α] [DecidableEq α]
    (kind : NetworkKind) (D s : ℕ) :
    ((vertexClassesFinset kind α D).filter
      (fun C ↦ ∀ v ∈ C, distinctSymbolCount v = s)).card =
      if s ≤ Fintype.card α then classCount kind D s else 0 := by
  classical
  split_ifs with hs
  · have h_lt : ∀ v : NetworkVertex kind α D,
        distinctSymbolCount v = s → ∀ x ∈ canonicalPattern v, x < D := by
      intro v hv x hx
      have hmx : x ∈ (canonicalPattern v).dedup := List.mem_dedup.mpr hx
      rw [dedup_canonicalPattern, hv, List.mem_range] at hmx
      have hle : s ≤ D := by
        calc s = distinctSymbolCount v := hv.symm
          _ ≤ v.seq.length := v.seq.toFinset_card_le
          _ = D := v.length_seq
      omega
    refine Finset.card_bij
      (fun C hC ↦ fun i : Fin D ↦
        ⟨(canonicalPattern (classRep C (Finset.mem_filter.mp hC).1))[i.1]'(by
            rw [length_canonicalPattern]; exact i.2), by
          have hv := classRep_mem (Finset.mem_filter.mp hC).1
          exact h_lt _ ((Finset.mem_filter.mp hC).2 _ hv) _ (List.getElem_mem _)⟩)
      (fun C hC ↦ by
        let v := classRep C (Finset.mem_filter.mp hC).1
        have hv := classRep_mem (Finset.mem_filter.mp hC).1
        have hds := (Finset.mem_filter.mp hC).2 v hv
        have hofn : List.ofFn (fun i : Fin D ↦
            (canonicalPattern (classRep C (Finset.mem_filter.mp hC).1))[i.1]'(by
              rw [length_canonicalPattern]; exact i.2)) = canonicalPattern v := by
          apply List.ext_getElem (by simp [length_canonicalPattern])
          intro k _ _; simp [v]
        rw [mem_canonicalPatternSet]
        refine ⟨?_, fun hk ↦ ?_⟩
        · simpa [hofn, hds] using dedup_canonicalPattern v
        · rw [hofn]; subst hk; exact isChain_canonicalPattern_of_kautz v)
      (fun C₁ hC₁ C₂ hC₂ heq ↦ by
        obtain ⟨u, huC⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC₁).1
        obtain ⟨v, hvC⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC₂).1
        let v₁ := classRep C₁ (Finset.mem_filter.mp hC₁).1
        let v₂ := classRep C₂ (Finset.mem_filter.mp hC₂).1
        have hv₁' : v₁ ∈ vertexClass kind D u := huC ▸ classRep_mem (Finset.mem_filter.mp hC₁).1
        have hv₂' : v₂ ∈ vertexClass kind D v := hvC ▸ classRep_mem (Finset.mem_filter.mp hC₂).1
        have hpat : canonicalPattern v₁ = canonicalPattern v₂ := by
          apply List.ext_getElem (by simp [length_canonicalPattern])
          intro k hk1 _
          rw [length_canonicalPattern] at hk1
          exact congrArg (fun f : Fin D → Fin D ↦ (f ⟨k, hk1⟩).1) heq
        rw [canonicalPattern_eq_iff] at hpat
        rw [← huC, ← hvC, vertexClass_eq_iff]
        rw [mem_vertexClass] at hv₁' hv₂'
        have heq_rel := equivalence_vertexPermEquiv kind α D
        exact heq_rel.trans hv₁' (heq_rel.trans hpat (heq_rel.symm hv₂')))
      (fun f hf ↦ by
        rw [mem_canonicalPatternSet] at hf
        have hcs : Fintype.card (Fin s) ≤ Fintype.card α := by simpa using hs
        obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcs
        let patList := List.ofFn (fun i : Fin D ↦ (f i).1)
        have hmem_s : ∀ i : Fin D, (f i).1 < s := by
          intro i
          have hm : (f i).1 ∈ patList := List.mem_ofFn.mpr ⟨i, rfl⟩
          rwa [← List.mem_dedup, hf.1, List.mem_range] at hm
        let v_seq : List α := List.ofFn fun i : Fin D ↦ e ⟨(f i).1, hmem_s i⟩
        have hv_len : v_seq.length = D := List.length_ofFn
        have hv_chain : kind = .kautz → v_seq.IsChain (· ≠ ·) := by
          intro hk
          rw [List.isChain_iff_getElem]
          intro i hi
          rw [List.length_ofFn] at hi
          simp only [v_seq, List.getElem_ofFn]
          intro heq
          have hfin := Fin.mk.inj (e.injective heq)
          have hch := List.isChain_iff_getElem.mp (hf.2 hk) i (by simpa using hi)
          simp only [List.getElem_ofFn] at hch
          exact hch hfin
        let v := NetworkVertex.mk kind v_seq hv_len hv_chain
        have hpat_v : canonicalPattern v = patList := by
          rcases Nat.eq_zero_or_pos s with rfl | hs_pos
          · have hD0 : D = 0 := by
              by_contra hDp
              have h0 := hmem_s ⟨0, Nat.pos_of_ne_zero hDp⟩
              omega
            subst hD0
            simp [canonicalPattern, v, v_seq, patList]
          · let g : ℕ → α := fun k ↦ if hk : k < s then e ⟨k, hk⟩ else e ⟨0, hs_pos⟩
            have hv_map : v.seq = patList.map g := by
              apply List.ext_getElem (by simp [v, v_seq, patList])
              intro k hk1 _
              have hkD : k < D := by simpa [v, v_seq] using hk1
              simp [v, v_seq, patList, g, hmem_s ⟨k, hkD⟩]
            have hinj_p : ∀ x ∈ patList, ∀ y ∈ patList, g x = g y → x = y := by
              intro x hx y hy hxy
              have hx' : x < s := by
                rw [← List.mem_dedup, hf.1, List.mem_range] at hx; exact hx
              have hy' : y < s := by
                rw [← List.mem_dedup, hf.1, List.mem_range] at hy; exact hy
              simp only [g, hx', hy', ↓reduceDIte] at hxy
              exact congrArg Fin.val (e.injective hxy)
            have hdedup_v : v.seq.dedup = (List.range s).map g := by
              rw [hv_map, dedup_map_of_injOn g patList hinj_p, hf.1]
            apply List.ext_getElem (by simp [length_canonicalPattern, patList])
            intro k hk1 _
            rw [length_canonicalPattern] at hk1
            have hk_lt := hmem_s ⟨k, hk1⟩
            have hvk : v.seq[k]'(by rw [v.length_seq]; exact hk1) =
                e ⟨(f ⟨k, hk1⟩).1, hk_lt⟩ := by
              simp [v, v_seq]
            simp only [canonicalPattern, List.getElem_map, hvk, patList, List.getElem_ofFn]
            have hnd : v.seq.dedup.Nodup := List.nodup_dedup v.seq
            have helem : (v.seq.dedup)[(f ⟨k, hk1⟩).1]'(by rw [hdedup_v]; simp [hk_lt]) =
                e ⟨(f ⟨k, hk1⟩).1, hk_lt⟩ := by
              simp [hdedup_v, g, hk_lt]
            rw [← helem]
            exact idxOf_dedup_eq_self hnd _
        have hds : distinctSymbolCount v = s := by
          have hlen := congrArg List.length (dedup_canonicalPattern v)
          rw [hpat_v, hf.1, List.length_range, List.length_range] at hlen
          exact hlen.symm
        refine ⟨vertexClass kind D v, Finset.mem_filter.mpr
          ⟨mem_vertexClassesFinset.mpr ⟨v, rfl⟩, fun w hw ↦ ?_⟩, ?_⟩
        · rw [← distinctSymbolCount_eq_of_equiv (mem_vertexClass.mp hw), hds]
        · funext i
          apply Fin.ext
          have hv' : classRep (vertexClass kind D v) (mem_vertexClassesFinset.mpr ⟨v, rfl⟩) ∈
              vertexClass kind D v :=
            classRep_mem _
          have hpat_eq : canonicalPattern
                (classRep (vertexClass kind D v) (mem_vertexClassesFinset.mpr ⟨v, rfl⟩)) =
              patList :=
            ((canonicalPattern_eq_iff _ _).mpr ((equivalence_vertexPermEquiv kind α D).symm
              (mem_vertexClass.mp hv'))).trans hpat_v
          have hlen_rep : (canonicalPattern
              (classRep (vertexClass kind D v) (mem_vertexClassesFinset.mpr ⟨v, rfl⟩))).length =
              D := length_canonicalPattern _
          have hget := congrArg (fun l : List ℕ ↦ l[i.1]?) hpat_eq
          rw [List.getElem?_eq_getElem (by rw [hlen_rep]; exact i.2),
            List.getElem?_eq_getElem (by simp [patList]), Option.some.injEq] at hget
          simpa [patList] using hget)
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro C hC
    obtain ⟨v, hvC⟩ := vertexClassesFinset_nonempty_of_mem (Finset.mem_filter.mp hC).1
    have hds := (Finset.mem_filter.mp hC).2 v hvC
    have hle : distinctSymbolCount v ≤ Fintype.card α := Finset.card_le_univ _
    omega

/-- Summing `n_s * |α|.descFactorial s` over `s ≤ D` yields `Fintype.card (NetworkVertex kind α D)`.
-/
theorem sum_classCount_mul_descFactorial [Fintype α] (kind : NetworkKind) (D : ℕ) :
    ∑ s ∈ Finset.range (D + 1), classCount kind D s * (Fintype.card α).descFactorial s =
      Fintype.card (NetworkVertex kind α D) := by
  classical
  have huniv : (Finset.univ : Finset (NetworkVertex kind α D)).card =
      Fintype.card (NetworkVertex kind α D) := Finset.card_univ
  rw [← huniv, ← biUnion_vertexClassesFinset kind α D,
    Finset.card_biUnion (pairwiseDisjoint_vertexClassesFinset kind α D)]
  rw [← biUnion_symbolFilter (α := α) kind D,
    Finset.sum_biUnion (pairwiseDisjoint_symbolFilter (α := α) kind D)]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hconst : ∀ C ∈ (vertexClassesFinset kind α D).filter
      (fun C ↦ ∀ v ∈ C, distinctSymbolCount v = s),
      (id C).card = (Fintype.card α).descFactorial s := by
    intro C hC
    obtain ⟨u, rfl⟩ := mem_vertexClassesFinset.mp (Finset.mem_filter.mp hC).1
    have hds := (Finset.mem_filter.mp hC).2 u (self_mem_vertexClass u)
    rw [id_eq, card_vertexClass u, hds]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    card_vertexClassesFinset_with_symbols kind D s]
  split_ifs with hs
  · rfl
  · rw [zero_mul, Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge hs), mul_zero]

private lemma eq_of_sum_descFactorial_eq {f g : ℕ → ℕ} {D : ℕ}
    (h : ∀ n ≤ D, ∑ s ∈ Finset.range (D + 1), f s * n.descFactorial s =
      ∑ s ∈ Finset.range (D + 1), g s * n.descFactorial s) :
    ∀ s ≤ D, f s = g s := by
  intro s hs
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    have hsplit : ∀ hfn : ℕ → ℕ,
        ∑ k ∈ Finset.range (D + 1), hfn k * s.descFactorial k =
          (∑ k ∈ Finset.range s, hfn k * s.descFactorial k) + hfn s * s.descFactorial s := by
      intro hfn
      have hsub : Finset.range (s + 1) ⊆ Finset.range (D + 1) := Finset.range_mono (by omega)
      rw [← Finset.sum_subset hsub (fun k hk hkns ↦ by
        rw [Finset.mem_range] at hk hkns
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), mul_zero])]
      exact Finset.sum_range_succ _ s
    have h_s := h s hs
    rw [hsplit f, hsplit g] at h_s
    have hpref : ∑ k ∈ Finset.range s, f k * s.descFactorial k =
        ∑ k ∈ Finset.range s, g k * s.descFactorial k := by
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_range] at hk
      rw [ih k hk (by omega)]
    rw [hpref] at h_s
    have hpos : 0 < s.descFactorial s := by rw [Nat.descFactorial_self]; exact Nat.factorial_pos s
    exact Nat.eq_of_mul_eq_mul_right hpos (Nat.add_left_cancel h_s)

/-- **De Bruijn class counts equal Stirling numbers of the second kind**:
`classCount .deBruijn D s = Nat.stirlingSecond D s` for all `D, s`. -/
theorem classCount_deBruijn_eq_stirlingSecond (D s : ℕ) :
    classCount .deBruijn D s = Nat.stirlingSecond D s := by
  by_cases hs : s ≤ D
  · refine eq_of_sum_descFactorial_eq (D := D) (fun n _ ↦ ?_) s hs
    have h1 := sum_classCount_mul_descFactorial (α := Fin n) .deBruijn D
    rw [Fintype.card_fin] at h1
    change ∑ k ∈ Finset.range (D + 1), classCount .deBruijn D k * n.descFactorial k =
      Fintype.card (DeBruijnVertex (Fin n) D) at h1
    rw [DeBruijnVertex.card, Fintype.card_fin] at h1
    rw [h1, Nat.pow_eq_sum_stirlingSecond_mul_descFactorial]
  · have hlt : D < s := by omega
    rw [classCount_eq_zero_of_lt .deBruijn hlt, Nat.stirlingSecond_eq_zero_of_lt hlt]

/-- **Kautz class counts equal shifted Stirling numbers of the second kind**:
for `1 ≤ D` and `1 ≤ s`, `classCount .kautz D s = Nat.stirlingSecond (D - 1) (s - 1)`. -/
theorem classCount_kautz_eq_stirlingSecond {D s : ℕ} (hD : 1 ≤ D) (hs : 1 ≤ s) :
    classCount .kautz D s = Nat.stirlingSecond (D - 1) (s - 1) := by
  have hzero : classCount .kautz D 0 = 0 := by
    rw [classCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    rw [mem_canonicalPatternSet] at hf
    have hlen := congrArg List.length hf.1
    simp only [List.length_range] at hlen
    have hne : List.ofFn (fun i : Fin D ↦ (f i).1) ≠ [] := by
      intro h0
      have hhl := congrArg List.length h0
      simp only [List.length_ofFn, List.length_nil] at hhl
      omega
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne
    rw [← List.mem_dedup, List.length_eq_zero_iff.mp hlen] at hx
    cases hx
  by_cases hsD : s ≤ D
  · have hs1 : s - 1 ≤ D - 1 := by omega
    have heq := eq_of_sum_descFactorial_eq (f := fun k ↦ classCount .kautz D (k + 1))
      (g := fun k ↦ Nat.stirlingSecond (D - 1) k) (D := D - 1) (fun d _ ↦ ?_) (s - 1) hs1
    · rwa [Nat.sub_add_cancel hs] at heq
    have hsum := sum_classCount_mul_descFactorial (α := Fin (d + 1)) .kautz D
    rw [Fintype.card_fin] at hsum
    change ∑ k ∈ Finset.range (D + 1), classCount .kautz D k * (d + 1).descFactorial k =
      Fintype.card (Digraph.KautzVertex (Fin (d + 1)) D) at hsum
    rw [Digraph.KautzVertex.card hD, Fintype.card_fin, Nat.add_sub_cancel] at hsum
    have hrange : D + 1 = (D - 1 + 1) + 1 := by omega
    rw [hrange, Finset.sum_range_succ', hzero, zero_mul, add_zero] at hsum
    have hdesc : ∀ k, (d + 1).descFactorial (k + 1) = (d + 1) * d.descFactorial k :=
      fun k ↦ Nat.succ_descFactorial_succ d k
    simp_rw [hdesc, ← mul_assoc, mul_comm (classCount .kautz D _) (d + 1), mul_assoc,
      ← Finset.mul_sum] at hsum
    have hmain := Nat.mul_left_cancel (Nat.succ_pos d) hsum
    rwa [Nat.pow_eq_sum_stirlingSecond_mul_descFactorial] at hmain
  · have hlt : D - 1 < s - 1 := by omega
    rw [classCount_eq_zero_of_lt .kautz (by omega), Nat.stirlingSecond_eq_zero_of_lt hlt]

theorem classCount_deBruijn_one {D : ℕ} (hD : 1 ≤ D) : classCount .deBruijn D 1 = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD
  rw [classCount_deBruijn_eq_stirlingSecond, Nat.stirlingSecond_one_right]

theorem classCount_deBruijn_two {D : ℕ} (hD : 1 ≤ D) :
    classCount .deBruijn D 2 = 2 ^ (D - 1) - 1 := by
  rw [classCount_deBruijn_eq_stirlingSecond]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD
  clear hD
  simp only [Nat.add_sub_cancel]
  induction m with
  | zero => exact Nat.stirlingSecond_eq_zero_of_lt (by omega)
  | succ m ih =>
    rw [Nat.stirlingSecond_succ_succ (m + 1) 1, Nat.stirlingSecond_one_right, ih, pow_succ']
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
    omega

/-- **Erratum witness (`main.tex` line 372)**: The source prints `n_2 = (2^D - 1)/2` for
`B(d, D)`, whereas `2^D - 1` is odd for `1 ≤ D`; the exact Stirling value `2^(D - 1) - 1`
strictly disagrees with `(2^D - 1) / 2` in `ℝ` for every `1 ≤ D`. -/
theorem classCount_deBruijn_two_ne_printed {D : ℕ} (hD : 1 ≤ D) :
    (classCount .deBruijn D 2 : ℝ) ≠ ((2 : ℝ) ^ D - 1) / 2 := by
  rw [classCount_deBruijn_two hD]
  have hpow : 1 ≤ 2 ^ (D - 1) := Nat.one_le_pow (D - 1) 2 (by omega)
  have hcast : ((2 ^ (D - 1) - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (D - 1) - 1 := by
    rw [Nat.cast_sub hpow]
    simp
  rw [hcast]
  have hpowD : (2 : ℝ) ^ D = 2 * (2 : ℝ) ^ (D - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hD, pow_succ']
  rw [hpowD]
  intro h
  linarith

theorem classCount_deBruijn_three {D : ℕ} (hD : 1 ≤ D) :
    classCount .deBruijn D 3 = (3 ^ (D - 1) - 2 ^ D + 1) / 2 := by
  rw [classCount_deBruijn_eq_stirlingSecond]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hD
  clear hD
  simp only [Nat.add_sub_cancel]
  have hmul : 2 * Nat.stirlingSecond (m + 1) 3 + 2 ^ (m + 1) = 3 ^ m + 1 := by
    induction m with
    | zero => simp [Nat.stirlingSecond_eq_zero_of_lt]
    | succ m ih =>
      have hs2 : Nat.stirlingSecond (m + 1) 2 = 2 ^ m - 1 := by
        simpa [classCount_deBruijn_eq_stirlingSecond] using classCount_deBruijn_two (D := m + 1)
          (by omega)
      have hstep : Nat.stirlingSecond (m + 1 + 1) 3 =
          Nat.stirlingSecond (m + 1) 2 + 3 * Nat.stirlingSecond (m + 1) 3 := by
        simpa [add_comm] using Nat.stirlingSecond_succ_succ (m + 1) 2
      rw [hstep, hs2]
      have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      have hpow2 : 2 ^ (m + 1 + 1) = 4 * 2 ^ m := by ring
      have hpow21 : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
      have hpow3 : 3 ^ (m + 1) = 3 * 3 ^ m := by ring
      omega
  rcases m with _ | _ | m
  · simp [Nat.stirlingSecond_eq_zero_of_lt]
  · simp [Nat.stirlingSecond_eq_zero_of_lt]
  · have hpow_le : 2 ^ (m + 3) ≤ 3 ^ (m + 2) := by
      clear hmul
      induction m with
      | zero => norm_num
      | succ m ih =>
        have h2 : 2 ^ (m + 1 + 3) = 2 * 2 ^ (m + 3) := by ring
        have h3 : 3 ^ (m + 1 + 2) = 3 * 3 ^ (m + 2) := by ring
        omega
    have hpow2_eq : 2 ^ (m + 2 + 1) = 2 ^ (m + 3) := by ring
    omega

theorem classCount_kautz_two {D : ℕ} (hD : 2 ≤ D) : classCount .kautz D 2 = 1 := by
  rw [classCount_kautz_eq_stirlingSecond (by omega) (by omega)]
  simpa [classCount_deBruijn_eq_stirlingSecond] using
    classCount_deBruijn_one (D := D - 1) (by omega)

theorem classCount_kautz_three {D : ℕ} (hD : 2 ≤ D) :
    classCount .kautz D 3 = 2 ^ (D - 2) - 1 := by
  rw [classCount_kautz_eq_stirlingSecond (by omega) (by omega)]
  simpa [classCount_deBruijn_eq_stirlingSecond, show D - 1 - 1 = D - 2 by omega] using
    classCount_deBruijn_two (D := D - 1) (by omega)

theorem classCount_kautz_four {D : ℕ} (hD : 2 ≤ D) :
    classCount .kautz D 4 = (3 ^ (D - 2) - 2 ^ (D - 1) + 1) / 2 := by
  rw [classCount_kautz_eq_stirlingSecond (by omega) (by omega)]
  simpa [classCount_deBruijn_eq_stirlingSecond, show D - 1 - 1 = D - 2 by omega] using
    classCount_deBruijn_three (D := D - 1) (by omega)

/-- Unconditional equivalence-class count in `vertexClassesFinset kind α D` for arbitrary finite
alphabets `α` and diameters `D`: only classes with `s ≤ min (Fintype.card α) D` distinct symbols
occur. -/
theorem card_vertexClassesFinset_eq_sum_min [Fintype α] (kind : NetworkKind) (D : ℕ) :
    (vertexClassesFinset kind α D).card =
      ∑ s ∈ Finset.range (min (Fintype.card α) D + 1), classCount kind D s := by
  classical
  rw [← biUnion_symbolFilter (α := α) kind D,
    Finset.card_biUnion (pairwiseDisjoint_symbolFilter (α := α) kind D)]
  have hsub : Finset.range (min (Fintype.card α) D + 1) ⊆ Finset.range (D + 1) :=
    Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))
  rw [← Finset.sum_subset hsub (fun s hs hns ↦ by
    rw [Finset.mem_range] at hs hns
    have hgt : Fintype.card α < s := by omega
    rw [card_vertexClassesFinset_with_symbols kind D s,
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)])]
  refine Finset.sum_congr rfl fun s hs ↦ ?_
  rw [Finset.mem_range] at hs
  rw [card_vertexClassesFinset_with_symbols kind D s,
    ite_eq_left_iff.mpr fun h ↦ absurd (by omega) h]

/-- When `D ≤ Fintype.card α`, the number of equivalence classes in `vertexClassesFinset kind α D`
equals the `d`-independent constant `totalClassCount kind D`. -/
theorem card_vertexClassesFinset_eq_totalClassCount [Fintype α]
    (kind : NetworkKind) {D : ℕ} (hD : D ≤ Fintype.card α) :
    (vertexClassesFinset kind α D).card = totalClassCount kind D := by
  rw [card_vertexClassesFinset_eq_sum_min, min_eq_right hD, totalClassCount]

/-- **Small-alphabet witness (`main.tex` lines 372, 406)**: When `Fintype.card α < D` — even for
`2 ≤ d` — classes requiring `s > Fintype.card α` symbols are empty, so `(vertexClassesFinset).card`
is strictly smaller than `totalClassCount kind D`. Concretely, in `K(2, 4)` (`Fin 3`, `4` classes
vs `5`) and `B(2, 3)` (`Fin 2`, `4` classes vs `5`). -/
theorem card_vertexClassesFinset_lt_totalClassCount_examples :
    ((vertexClassesFinset .kautz (Fin 3) 4).card = 4 ∧
      totalClassCount .kautz 4 = 5 ∧
      (vertexClassesFinset .kautz (Fin 3) 4).card ≠ totalClassCount .kautz 4) ∧
    ((vertexClassesFinset .deBruijn (Fin 2) 3).card = 4 ∧
      totalClassCount .deBruijn 3 = 5 ∧
      (vertexClassesFinset .deBruijn (Fin 2) 3).card ≠ totalClassCount .deBruijn 3) := by
  have hk_sum : (vertexClassesFinset .kautz (Fin 3) 4).card =
      ∑ s ∈ Finset.range 4, classCount .kautz 4 s := by
    rw [card_vertexClassesFinset_eq_sum_min]; simp
  have hk_tot : totalClassCount .kautz 4 = ∑ s ∈ Finset.range 5, classCount .kautz 4 s := rfl
  have hk0 : classCount .kautz 4 0 = 0 := by
    rw [classCount, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro f hf
    have hl := congrArg List.length (mem_canonicalPatternSet.mp hf).1
    simp at hl
  have hk1 : classCount .kautz 4 1 = 0 := by
    rw [classCount_kautz_eq_stirlingSecond (by omega) (by omega)]
    decide
  have hk2 : classCount .kautz 4 2 = 1 := classCount_kautz_two (by omega)
  have hk3 : classCount .kautz 4 3 = 3 := by simpa using classCount_kautz_three (D := 4) (by omega)
  have hk4 : classCount .kautz 4 4 = 1 := by simpa using classCount_kautz_four (D := 4) (by omega)
  have hk_val : (vertexClassesFinset .kautz (Fin 3) 4).card = 4 := by
    rw [hk_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, hk0, hk1, hk2, hk3]
  have hk_tot_val : totalClassCount .kautz 4 = 5 := by
    rw [hk_tot, Finset.sum_range_succ, ← hk_sum, hk_val, hk4]
  have hb_sum : (vertexClassesFinset .deBruijn (Fin 2) 3).card =
      ∑ s ∈ Finset.range 3, classCount .deBruijn 3 s := by
    rw [card_vertexClassesFinset_eq_sum_min]; simp
  have hb_tot : totalClassCount .deBruijn 3 = ∑ s ∈ Finset.range 4, classCount .deBruijn 3 s := rfl
  have hb0 : classCount .deBruijn 3 0 = 0 := by
    rw [classCount_deBruijn_eq_stirlingSecond]; decide
  have hb1 : classCount .deBruijn 3 1 = 1 := classCount_deBruijn_one (by omega)
  have hb2 : classCount .deBruijn 3 2 = 3 := by
    simpa using classCount_deBruijn_two (D := 3) (by omega)
  have hb3 : classCount .deBruijn 3 3 = 1 := by
    simpa using classCount_deBruijn_three (D := 3) (by omega)
  have hb_val : (vertexClassesFinset .deBruijn (Fin 2) 3).card = 4 := by
    rw [hb_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hb0, hb1, hb2]
  have hb_tot_val : totalClassCount .deBruijn 3 = 5 := by
    rw [hb_tot, Finset.sum_range_succ, ← hb_sum, hb_val, hb3]
  exact ⟨⟨hk_val, hk_tot_val, by omega⟩, ⟨hb_val, hb_tot_val, by omega⟩⟩

end CanonicalPatternsAndStirling

end Papers.arxiv_2203_09918

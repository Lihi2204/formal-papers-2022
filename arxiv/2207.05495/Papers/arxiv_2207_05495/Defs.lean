module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Szykuła, Adam Zyzik, "An Improved
   Algorithm for Finding the Shortest Synchronizing Words", arXiv:2207.05495,
   https://arxiv.org/abs/2207.05495. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Semantics.FLTS.Basic
public import Cslib.Foundations.Semantics.FLTS.SyncTrace
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.List
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.Linarith

/-! # Synchronizing Automata Foundations (`arXiv:2207.05495`)

Foundational definitions and theorems for deterministic finite complete semi-automata
(`Cslib.FLTS`), subset images and preimages, reset words, reset threshold, the bidirectional meet
criterion, unreduced BFS/IBFS level size bounds, the Orthogonal Vectors reduction of subset
checking, sink states, and state/alphabet reindexing.

Corresponds to Section 1 (`main.tex:125-137`), Section 2 (`main.tex:243-267`), and Section 3.1.1
(`main.tex:679-680`) of Marek Szykuła and Adam Zyzik, *An Improved Algorithm for Finding the
Shortest Synchronizing Words* (`arXiv:2207.05495`).
-/

public section

namespace Papers.arxiv_2207_05495

open Cslib

section ImagePreimage

variable {Q α : Type*} [DecidableEq Q]

/-- Single-letter image of a state subset `S` under letter `a` (`main.tex:256, 290`). -/
@[expose] def imageStep (A : FLTS Q α) (S : Finset Q) (a : α) : Finset Q :=
  S.image fun q ↦ A.tr q a

/-- Image `δ(S, w) = {δ(q, w) | q ∈ S}` of a state subset `S` under word `w` (`main.tex:256`). -/
@[expose] def image (A : FLTS Q α) (S : Finset Q) (w : List α) : Finset Q :=
  S.image fun q ↦ A.mtr q w

/-- Membership characterization for `imageStep`. -/
theorem mem_imageStep {A : FLTS Q α} {S : Finset Q} {a : α} {q' : Q} :
    q' ∈ imageStep A S a ↔ ∃ q ∈ S, A.tr q a = q' :=
  Finset.mem_image

/-- Membership characterization for `image`. -/
theorem mem_image {A : FLTS Q α} {S : Finset Q} {w : List α} {q' : Q} :
    q' ∈ image A S w ↔ ∃ q ∈ S, A.mtr q w = q' :=
  Finset.mem_image

/-- The image under the empty word is the subset itself. -/
@[simp] theorem image_nil (A : FLTS Q α) (S : Finset Q) : image A S [] = S := by
  ext q
  simp [image]

omit [DecidableEq Q] in
private theorem mtr_singleton_eq (A : FLTS Q α) (q : Q) (a : α) :
    A.mtr q [a] = A.tr q a := by
  have h := FLTS.mtr_concat_eq (flts := A) (s := q) (μs := []) (μ := a)
  simpa using h

/-- The image under a singleton word is `imageStep`. -/
@[simp] theorem image_singleton (A : FLTS Q α) (S : Finset Q) (a : α) :
    image A S [a] = imageStep A S a := by
  ext q
  simp [image, imageStep, mtr_singleton_eq]

/-- Appending words composes images from left to right. -/
theorem image_append (A : FLTS Q α) (S : Finset Q) (u v : List α) :
    image A S (u ++ v) = image A (image A S u) v := by
  ext q
  simp only [mem_image]
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨A.mtr p u, ⟨p, hp, rfl⟩, (FLTS.mtr_append_eq (flts := A)).symm⟩
  · rintro ⟨r, ⟨p, hp, rfl⟩, rfl⟩
    exact ⟨p, hp, FLTS.mtr_append_eq (flts := A)⟩

/-- Image under `a :: w` applies `imageStep` then `image`. -/
theorem image_cons (A : FLTS Q α) (S : Finset Q) (a : α) (w : List α) :
    image A S (a :: w) = image A (imageStep A S a) w := by
  simpa using image_append A S [a] w

/-- Image under `w ++ [a]` applies `image` then `imageStep`. -/
theorem image_concat (A : FLTS Q α) (S : Finset Q) (w : List α) (a : α) :
    image A S (w ++ [a]) = imageStep A (image A S w) a := by
  simpa using image_append A S w [a]

/-- Subset image is monotone in the state subset. -/
@[gcongr] theorem image_mono (A : FLTS Q α) {S T : Finset Q} (h : S ⊆ T) (w : List α) :
    image A S w ⊆ image A T w :=
  Finset.image_subset_image h

/-- Single-letter image is monotone in the state subset. -/
@[gcongr] theorem imageStep_mono (A : FLTS Q α) {S T : Finset Q} (h : S ⊆ T) (a : α) :
    imageStep A S a ⊆ imageStep A T a :=
  Finset.image_subset_image h

/-- Applying a word cannot increase the cardinality of a state subset. -/
theorem card_image_le (A : FLTS Q α) (S : Finset Q) (w : List α) :
    (image A S w).card ≤ S.card :=
  Finset.card_image_le

/-- Applying a single letter cannot increase the cardinality of a state subset. -/
theorem card_imageStep_le (A : FLTS Q α) (S : Finset Q) (a : α) :
    (imageStep A S a).card ≤ S.card :=
  Finset.card_image_le

/-- The image of a nonempty state subset is nonempty. -/
theorem image_nonempty (A : FLTS Q α) {S : Finset Q} (hS : S.Nonempty) (w : List α) :
    (image A S w).Nonempty :=
  hS.image _

variable [Fintype Q]

/-- Single-letter preimage of a state subset `S` under letter `a` (`main.tex:257, 291`). -/
@[expose] def preimageStep (A : FLTS Q α) (S : Finset Q) (a : α) : Finset Q :=
  Finset.univ.filter fun q ↦ A.tr q a ∈ S

/-- Preimage `δ⁻¹(S, w) = {q ∈ Q | δ(q, w) ∈ S}` of a state subset `S` under word `w`
(`main.tex:257`). -/
@[expose] def preimage (A : FLTS Q α) (S : Finset Q) (w : List α) : Finset Q :=
  Finset.univ.filter fun q ↦ A.mtr q w ∈ S

/-- Membership characterization for `preimageStep`. -/
@[simp] theorem mem_preimageStep {A : FLTS Q α} {S : Finset Q} {a : α} {q : Q} :
    q ∈ preimageStep A S a ↔ A.tr q a ∈ S := by
  simp [preimageStep]

/-- Membership characterization for `preimage`. -/
@[simp] theorem mem_preimage {A : FLTS Q α} {S : Finset Q} {w : List α} {q : Q} :
    q ∈ preimage A S w ↔ A.mtr q w ∈ S := by
  simp [preimage]

/-- The preimage under the empty word is the subset itself. -/
@[simp] theorem preimage_nil (A : FLTS Q α) (S : Finset Q) : preimage A S [] = S := by
  ext q
  simp

/-- The preimage under a singleton word is `preimageStep`. -/
@[simp] theorem preimage_singleton (A : FLTS Q α) (S : Finset Q) (a : α) :
    preimage A S [a] = preimageStep A S a := by
  ext q
  simp [mtr_singleton_eq]

/-- Preimage is contravariant with respect to word concatenation. -/
theorem preimage_append (A : FLTS Q α) (S : Finset Q) (u v : List α) :
    preimage A S (u ++ v) = preimage A (preimage A S v) u := by
  ext q
  simp [FLTS.mtr_append_eq]

/-- Preimage under `a :: w` applies `preimageStep` to the preimage under `w`. -/
theorem preimage_cons (A : FLTS Q α) (S : Finset Q) (a : α) (w : List α) :
    preimage A S (a :: w) = preimageStep A (preimage A S w) a := by
  simpa using preimage_append A S [a] w

/-- Subset preimage is monotone in the target subset. -/
@[gcongr] theorem preimage_mono (A : FLTS Q α) {S T : Finset Q} (h : S ⊆ T) (w : List α) :
    preimage A S w ⊆ preimage A T w := by
  intro q hq
  exact mem_preimage.mpr (h (mem_preimage.mp hq))

/-- Single-letter preimage is monotone in the target subset. -/
@[gcongr] theorem preimageStep_mono (A : FLTS Q α) {S T : Finset Q} (h : S ⊆ T) (a : α) :
    preimageStep A S a ⊆ preimageStep A T a := by
  intro q hq
  exact mem_preimageStep.mpr (h (mem_preimageStep.mp hq))

/-- Galois adjunction between subset image and preimage:
`δ(S, w) ⊆ T ↔ S ⊆ δ⁻¹(T, w)`. -/
theorem image_subset_iff_subset_preimage (A : FLTS Q α) (S T : Finset Q) (w : List α) :
    image A S w ⊆ T ↔ S ⊆ preimage A T w := by
  constructor
  · intro h q hq
    exact mem_preimage.mpr (h (mem_image.mpr ⟨q, hq, rfl⟩))
  · intro h q' hq'
    rcases mem_image.mp hq' with ⟨q, hq, rfl⟩
    exact mem_preimage.mp (h hq)

end ImagePreimage

section Synchronization

variable {Q α : Type*}

/-- Pairwise synchronization criterion (`main.tex:251`), directly recalling
`Cslib.FLTS.hasSyncTrace_iff_pairwiseHasSyncTrace`. -/
theorem isSynchronizing_iff_pairwise [Finite Q] (A : FLTS Q α) :
    A.HasSyncTrace ↔ A.PairwiseHasSyncTrace :=
  FLTS.hasSyncTrace_iff_pairwiseHasSyncTrace A

/-- A word is synchronizing (`Cslib.FLTS.IsSyncTrace`) iff `|δ(Q, w)| = 1` (`main.tex:130`). -/
theorem isSyncTrace_iff_card_image_eq_one [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ (image A Finset.univ w).card = 1 := by
  rw [Finset.card_eq_one]
  constructor
  · intro h
    obtain ⟨q₀⟩ := ‹Nonempty Q›
    refine ⟨A.mtr q₀ w, ?_⟩
    ext q
    simp only [mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨p, rfl⟩
      exact h p q₀
    · rintro rfl
      exact ⟨q₀, rfl⟩
  · rintro ⟨q₀, hq₀⟩ p₁ p₂
    have h₁ : A.mtr p₁ w ∈ image A Finset.univ w := mem_image.mpr ⟨p₁, Finset.mem_univ _, rfl⟩
    have h₂ : A.mtr p₂ w ∈ image A Finset.univ w := mem_image.mpr ⟨p₂, Finset.mem_univ _, rfl⟩
    rw [hq₀, Finset.mem_singleton] at h₁ h₂
    exact h₁.trans h₂.symm

/-- Equivalently, a word is synchronizing iff `δ(Q, w) ⊆ {q}` for some state `q`. -/
theorem isSyncTrace_iff_exists_image_subset_singleton [Fintype Q] [DecidableEq Q]
    (A : FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ (IsEmpty Q ∨ ∃ q : Q, image A Finset.univ w ⊆ {q}) := by
  by_cases hQ : Nonempty Q
  · constructor
    · intro h
      right
      obtain ⟨q₀⟩ := hQ
      refine ⟨A.mtr q₀ w, ?_⟩
      intro r hr
      rcases mem_image.mp hr with ⟨p, _, rfl⟩
      exact Finset.mem_singleton.mpr (h p q₀)
    · rintro (hE | ⟨q₀, hsub⟩)
      · exact False.elim (hE.false hQ.some)
      · intro p₁ p₂
        have h₁ := Finset.mem_singleton.mp
          (hsub (mem_image.mpr ⟨p₁, Finset.mem_univ _, rfl⟩))
        have h₂ := Finset.mem_singleton.mp
          (hsub (mem_image.mpr ⟨p₂, Finset.mem_univ _, rfl⟩))
        exact h₁.trans h₂.symm
  · have hE : IsEmpty Q := not_nonempty_iff.mp hQ
    exact ⟨fun _ ↦ Or.inl hE, fun _ p₁ _ ↦ hE.elim p₁⟩

/-- For a nonempty automaton, `w` is synchronizing iff `δ(Q, w) ⊆ {q}` for some `q`. -/
theorem isSyncTrace_iff_exists_subset_singleton [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ ∃ q : Q, image A Finset.univ w ⊆ {q} := by
  rw [isSyncTrace_iff_exists_image_subset_singleton]
  simp [not_isEmpty_of_nonempty]

/-- For a nonempty automaton, `w` is synchronizing iff `δ⁻¹({q}, w) = Q` for some `q`. -/
theorem isSyncTrace_iff_exists_preimage_eq_univ [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : FLTS Q α) (w : List α) :
    A.IsSyncTrace w ↔ ∃ q : Q, preimage A {q} w = Finset.univ := by
  rw [isSyncTrace_iff_exists_subset_singleton]
  refine exists_congr fun q ↦ ?_
  rw [image_subset_iff_subset_preimage, Finset.univ_subset_iff]

/-- The reset threshold `r` of a synchronizing automaton is the length of its shortest
synchronizing words (`main.tex:135-136`). -/
noncomputable def resetThreshold (A : FLTS Q α) (h : A.HasSyncTrace) : ℕ := by
  classical
  exact Nat.find (p := fun r ↦ ∃ w : List α, w.length = r ∧ A.IsSyncTrace w)
    (let ⟨w, hw⟩ := h; ⟨w.length, w, rfl, hw⟩)

/-- There exists a synchronizing word whose length equals `resetThreshold A h`. -/
theorem exists_syncTrace_length_eq_resetThreshold (A : FLTS Q α) (h : A.HasSyncTrace) :
    ∃ w : List α, w.length = resetThreshold A h ∧ A.IsSyncTrace w := by
  classical
  exact Nat.find_spec (p := fun r ↦ ∃ w : List α, w.length = r ∧ A.IsSyncTrace w)
    (let ⟨w, hw⟩ := h; ⟨w.length, w, rfl, hw⟩)

/-- Every synchronizing word has length at least `resetThreshold A h`. -/
theorem resetThreshold_le_length (A : FLTS Q α) (h : A.HasSyncTrace) {w : List α}
    (hw : A.IsSyncTrace w) : resetThreshold A h ≤ w.length := by
  classical
  exact Nat.find_min' (p := fun r ↦ ∃ w : List α, w.length = r ∧ A.IsSyncTrace w)
    (let ⟨w₀, hw₀⟩ := h; ⟨w₀.length, w₀, rfl, hw₀⟩) ⟨w, rfl, hw⟩

/-- Exact characterization of the reset threshold. -/
theorem resetThreshold_eq_iff (A : FLTS Q α) (h : A.HasSyncTrace) (r : ℕ) :
    resetThreshold A h = r ↔
      (∃ w : List α, w.length = r ∧ A.IsSyncTrace w) ∧
      (∀ w : List α, A.IsSyncTrace w → r ≤ w.length) := by
  constructor
  · rintro rfl
    exact ⟨exists_syncTrace_length_eq_resetThreshold A h,
      fun _ hw ↦ resetThreshold_le_length A h hw⟩
  · rintro ⟨⟨w, rfl, hw⟩, hmin⟩
    exact le_antisymm (resetThreshold_le_length A h hw)
      (let ⟨w', hlen, hw'⟩ := exists_syncTrace_length_eq_resetThreshold A h
       hlen ▸ hmin w' hw')

/-- A synchronizing automaton with at least two states has positive reset threshold. -/
theorem resetThreshold_pos_of_nontrivial [Nontrivial Q] (A : FLTS Q α) (h : A.HasSyncTrace) :
    1 ≤ resetThreshold A h := by
  obtain ⟨w, hlen, hw⟩ := exists_syncTrace_length_eq_resetThreshold A h
  cases w with
  | nil =>
    obtain ⟨p, q, hpq⟩ := exists_pair_ne Q
    exact False.elim (hpq (hw p q))
  | cons a w' =>
    simp [← hlen]

/-- A subsingleton automaton has reset threshold `0`. -/
theorem resetThreshold_eq_zero_of_subsingleton [Subsingleton Q] (A : FLTS Q α)
    (h : A.HasSyncTrace) : resetThreshold A h = 0 := by
  have hnil : A.IsSyncTrace [] := fun p q ↦ Subsingleton.elim p q
  exact Nat.eq_zero_of_le_zero (by simpa using resetThreshold_le_length A h hnil)

/-- Any synchronizing automaton with at least two states has at least one letter whose action is
not surjective (i.e., `|δ(Q, a)| < |Q|`). -/
theorem exists_letter_card_imageStep_lt [Fintype Q] [DecidableEq Q] (A : FLTS Q α)
    (h : A.HasSyncTrace) (hcard : 2 ≤ Fintype.card Q) :
    ∃ a : α, (imageStep A Finset.univ a).card < Fintype.card Q := by
  by_contra h_all
  push Not at h_all
  have hbij : ∀ a : α, Function.Bijective (fun q ↦ A.tr q a) := fun a ↦ by
    have hsurj : Function.Surjective (fun q ↦ A.tr q a) := by
      have hEq : imageStep A Finset.univ a = Finset.univ :=
        Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (h_all a))
      intro q'
      have hmem : q' ∈ imageStep A Finset.univ a := by
        rw [hEq]
        exact Finset.mem_univ q'
      rcases mem_imageStep.mp hmem with ⟨q, _, hq⟩
      exact ⟨q, hq⟩
    exact ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩
  have hmtr_inj : ∀ w : List α, Function.Injective (fun q ↦ A.mtr q w) := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact Function.injective_id
    | append_singleton w a ih =>
      intro p₁ p₂ hEq
      simp only [FLTS.mtr_concat_eq] at hEq
      exact ih ((hbij a).1 hEq)
  obtain ⟨w, hw⟩ := h
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨p, q, hpq⟩ := exists_pair_ne Q
  exact hpq (hmtr_inj w (hw p q))

/-- Every 2-state synchronizing automaton has reset threshold `1`. -/
theorem resetThreshold_eq_one_of_card_two [Fintype Q] (A : FLTS Q α)
    (h : A.HasSyncTrace) (hcard : Fintype.card Q = 2) : resetThreshold A h = 1 := by
  classical
  have : Nontrivial Q := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have : Nonempty Q := inferInstance
  obtain ⟨a, ha⟩ := exists_letter_card_imageStep_lt A h (by omega)
  have hpos : 0 < (imageStep A Finset.univ a).card :=
    Finset.card_pos.mpr (Finset.univ_nonempty.image _)
  have h1 : (image A Finset.univ [a]).card = 1 := by
    rw [image_singleton]; omega
  have hsync : A.IsSyncTrace [a] := (isSyncTrace_iff_card_image_eq_one A [a]).mpr h1
  exact le_antisymm (by simpa using resetThreshold_le_length A h hsync)
    (resetThreshold_pos_of_nontrivial A h)

/-- **Bidirectional meet soundness (`main.tex:261-263`)**: if `X = δ(Q, x)` and
`Y = δ⁻¹({q}, y)` satisfy `X ⊆ Y`, then `xy` is a synchronizing word mapping every state to `q`. -/
theorem isSyncTrace_append_of_image_subset_preimage [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : FLTS Q α) {x y : List α} {q : Q}
    (hsub : image A Finset.univ x ⊆ preimage A {q} y) :
    A.IsSyncTrace (x ++ y) := by
  rw [isSyncTrace_iff_exists_subset_singleton]
  refine ⟨q, ?_⟩
  rw [image_append, image_subset_iff_subset_preimage]
  exact hsub

/-- **Bidirectional meet characterization (`main.tex:261-263`)**: a synchronizing word of length
`b + i` exists iff there exist `x` of length `b`, `y` of length `i`, and `q ∈ Q` such that
`δ(Q, x) ⊆ δ⁻¹({q}, y)`. -/
theorem exists_syncTrace_length_add_iff_meet [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (A : FLTS Q α) (b i : ℕ) :
    (∃ w : List α, w.length = b + i ∧ A.IsSyncTrace w) ↔
      ∃ (x y : List α) (q : Q),
        x.length = b ∧ y.length = i ∧ image A Finset.univ x ⊆ preimage A {q} y := by
  constructor
  · rintro ⟨w, hlen, hw⟩
    refine ⟨w.take b, w.drop b, ?_⟩
    obtain ⟨q, hq⟩ := (isSyncTrace_iff_exists_subset_singleton A w).mp hw
    refine ⟨q, by simp [hlen], by simp [hlen], ?_⟩
    rw [← image_subset_iff_subset_preimage, ← image_append, List.take_append_drop]
    exact hq
  · rintro ⟨x, y, q, hx, hy, hsub⟩
    exact ⟨x ++ y, by simp [hx, hy], isSyncTrace_append_of_image_subset_preimage A hsub⟩

end Synchronization

section LevelSizeBounds

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α]

/-- The set of all subset images reachable from `Q` by words of length `b`. -/
def reachableImages (A : FLTS Q α) (b : ℕ) : Finset (Finset Q) :=
  (Finset.univ : Finset (List.Vector α b)).image fun v ↦ image A Finset.univ v.toList

/-- The set of all preimages of singletons reachable by words of length `i`. -/
def reachablePreimages (A : FLTS Q α) (i : ℕ) : Finset (Finset Q) :=
  (Finset.univ : Finset (Q × List.Vector α i)).image fun p ↦ preimage A {p.1} p.2.toList

/-- Every `δ(Q, x)` with `|x| = b` belongs to `reachableImages A b`. -/
theorem image_mem_reachableImages (A : FLTS Q α) {x : List α} {b : ℕ} (hx : x.length = b) :
    image A Finset.univ x ∈ reachableImages A b := by
  refine Finset.mem_image.mpr ⟨⟨x, hx⟩, Finset.mem_univ _, rfl⟩

/-- Every `δ⁻¹({q}, y)` with `|y| = i` belongs to `reachablePreimages A i`. -/
theorem preimage_mem_reachablePreimages (A : FLTS Q α) (q : Q) {y : List α} {i : ℕ}
    (hy : y.length = i) :
    preimage A {q} y ∈ reachablePreimages A i := by
  refine Finset.mem_image.mpr ⟨(q, ⟨y, hy⟩), Finset.mem_univ _, rfl⟩

/-- **BFS level cardinality bound (`main.tex:260`)**: the `b`-th BFS level contains at most
`k ^ b` distinct subsets. -/
theorem card_reachableImages_le (A : FLTS Q α) (b : ℕ) :
    (reachableImages A b).card ≤ (Fintype.card α) ^ b := by
  calc
    (reachableImages A b).card ≤ (Finset.univ : Finset (List.Vector α b)).card :=
      Finset.card_image_le
    _ = Fintype.card (List.Vector α b) := Finset.card_univ
    _ = (Fintype.card α) ^ b := card_vector b

/-- **IBFS level cardinality bound (`main.tex:260`)**: the `i`-th IBFS level contains at most
`n · k ^ i` distinct subsets. -/
theorem card_reachablePreimages_le (A : FLTS Q α) (i : ℕ) :
    (reachablePreimages A i).card ≤ Fintype.card Q * (Fintype.card α) ^ i := by
  calc
    (reachablePreimages A i).card ≤ (Finset.univ : Finset (Q × List.Vector α i)).card :=
      Finset.card_image_le
    _ = Fintype.card (Q × List.Vector α i) := Finset.card_univ
    _ = Fintype.card Q * (Fintype.card α) ^ i := by rw [Fintype.card_prod, card_vector]

/-- **Balanced bidirectional search size bound (`main.tex:260`)**: at half depth `m = r / 2`,
both levels combined have size at most `(n + 1) · k ^ m` (and each individual side has at most
`k ^ m` and `n · k ^ m` sets respectively). -/
theorem card_bidirectional_half_le (A : FLTS Q α) (m : ℕ) :
    (reachableImages A m).card + (reachablePreimages A m).card ≤
      (Fintype.card Q + 1) * (Fintype.card α) ^ m := by
  have h1 := card_reachableImages_le A m
  have h2 := card_reachablePreimages_le A m
  have hadd : (Fintype.card α) ^ m + Fintype.card Q * (Fintype.card α) ^ m =
      (Fintype.card Q + 1) * (Fintype.card α) ^ m := by
    rw [add_mul, one_mul, add_comm]
  omega

end LevelSizeBounds

section OrthogonalVectors

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Characteristic Boolean vector of a state subset `S ⊆ Q` (`main.tex:264` footnote). -/
@[expose] def charVec (S : Finset Q) : Q → ℕ :=
  fun q ↦ if q ∈ S then 1 else 0

/-- Dot product of two `{0, 1}` characteristic vectors over `Q` (`main.tex:264` footnote). -/
@[expose] def vecDot (u v : Q → ℕ) : ℕ :=
  ∑ q : Q, u q * v q

/-- **Subset-to-Orthogonal-Vectors equivalence (`main.tex:264` footnote)**:
`X ⊆ Y` iff the characteristic vector of `X` and the characteristic vector of `Yᶜ` are orthogonal,
i.e. `charVec X · charVec Yᶜ = 0`. -/
theorem subset_iff_vecDot_compl_eq_zero (X Y : Finset Q) :
    X ⊆ Y ↔ vecDot (charVec X) (charVec Yᶜ) = 0 := by
  simp only [vecDot, charVec, Finset.sum_eq_zero_iff, Finset.mem_univ, true_implies,
    Finset.mem_compl, Finset.subset_iff]
  constructor
  · intro h q
    by_cases hq : q ∈ X
    · simp [hq, h hq]
    · simp [hq]
  · intro h q hq
    have h0 := h q
    by_contra hny
    simp [hq, hny] at h0

/-- **List-level reduction from subset-superset meet checking to Orthogonal Vectors
(`main.tex:264` footnote)**: there exist `X ∈ A` and `Y ∈ B` with `X ⊆ Y` iff the corresponding
characteristic-vector lists `A` and `Bᶜ` contain an orthogonal pair. -/
theorem exists_subset_iff_orthogonalVectors (A B : List (Finset Q)) :
    (∃ X ∈ A, ∃ Y ∈ B, X ⊆ Y) ↔
      ∃ u ∈ A.map charVec, ∃ v ∈ (B.map compl).map charVec, vecDot u v = 0 := by
  constructor
  · rintro ⟨X, hX, Y, hY, hsub⟩
    exact ⟨charVec X, List.mem_map.mpr ⟨X, hX, rfl⟩,
      charVec Yᶜ, List.mem_map.mpr ⟨Yᶜ, List.mem_map.mpr ⟨Y, hY, rfl⟩, rfl⟩,
      (subset_iff_vecDot_compl_eq_zero X Y).mp hsub⟩
  · rintro ⟨u, hu, v, hv, hdot⟩
    rcases List.mem_map.mp hu with ⟨X, hX, rfl⟩
    rcases List.mem_map.mp hv with ⟨Yc, hYc, rfl⟩
    rcases List.mem_map.mp hYc with ⟨Y, hY, rfl⟩
    exact ⟨X, hX, Y, hY, (subset_iff_vecDot_compl_eq_zero X Y).mpr hdot⟩

end OrthogonalVectors

section SinkState

variable {Q α : Type*}

/-- A state `q` is a *sink state* if every input letter fixes `q` (`main.tex:679`). -/
def IsSinkState (A : FLTS Q α) (q : Q) : Prop :=
  ∀ a : α, A.tr q a = q

/-- Characterization of `IsSinkState`. -/
theorem isSinkState_iff {A : FLTS Q α} {q : Q} :
    IsSinkState A q ↔ ∀ a : α, A.tr q a = q :=
  Iff.rfl

/-- Every word fixes a sink state. -/
theorem mtr_eq_of_isSinkState {A : FLTS Q α} {q : Q} (hq : IsSinkState A q) (w : List α) :
    A.mtr q w = q := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton w a ih =>
    rw [FLTS.mtr_concat_eq, ih, hq a]

/-- **Uniqueness of sink state (`main.tex:680`)**: a synchronizing automaton has at most one sink
state. -/
theorem sinkState_unique_of_hasSyncTrace {A : FLTS Q α} (hSync : A.HasSyncTrace)
    {q₁ q₂ : Q} (h₁ : IsSinkState A q₁) (h₂ : IsSinkState A q₂) : q₁ = q₂ := by
  obtain ⟨w, hw⟩ := hSync
  calc
    q₁ = A.mtr q₁ w := (mtr_eq_of_isSinkState h₁ w).symm
    _ = A.mtr q₂ w := hw q₁ q₂
    _ = q₂ := mtr_eq_of_isSinkState h₂ w

/-- **Sink synchronization target (`main.tex:680`)**: every reset word of an automaton with a sink
state `q₀` maps every state to `q₀`. -/
theorem mtr_eq_sinkState_of_isSyncTrace {A : FLTS Q α} {q₀ : Q} (h₀ : IsSinkState A q₀)
    {w : List α} (hw : A.IsSyncTrace w) (q : Q) : A.mtr q w = q₀ := by
  calc
    A.mtr q w = A.mtr q₀ w := hw q q₀
    _ = q₀ := mtr_eq_of_isSinkState h₀ w

end SinkState

section Reindex

variable {Q Q' α α' : Type*}

/-- Transport an `FLTS` along state and alphabet equivalences `eQ : Q ≃ Q'` and `eα : α ≃ α'`. -/
@[expose] def reindexFLTS (eQ : Q ≃ Q') (eα : α ≃ α') (A : FLTS Q α) : FLTS Q' α' where
  tr q' a' := eQ (A.tr (eQ.symm q') (eα.symm a'))

/-- Extended transition function of a reindexed `FLTS`. -/
theorem reindexFLTS_mtr (eQ : Q ≃ Q') (eα : α ≃ α') (A : FLTS Q α) (q' : Q') (w' : List α') :
    (reindexFLTS eQ eα A).mtr q' w' = eQ (A.mtr (eQ.symm q') (w'.map eα.symm)) := by
  induction w' using List.reverseRecOn with
  | nil => simp [reindexFLTS]
  | append_singleton w' a' ih =>
    rw [FLTS.mtr_concat_eq, ih, List.map_append, List.map_singleton, FLTS.mtr_concat_eq]
    simp [reindexFLTS]

/-- Reindexing preserves synchronizing words. -/
theorem isSyncTrace_reindexFLTS_iff (eQ : Q ≃ Q') (eα : α ≃ α') (A : FLTS Q α) (w' : List α') :
    (reindexFLTS eQ eα A).IsSyncTrace w' ↔ A.IsSyncTrace (w'.map eα.symm) := by
  constructor
  · intro h p₁ p₂
    have h' := h (eQ p₁) (eQ p₂)
    simp only [reindexFLTS_mtr, Equiv.symm_apply_apply] at h'
    exact eQ.injective h'
  · intro h p₁' p₂'
    simp only [reindexFLTS_mtr]
    exact congrArg eQ (h (eQ.symm p₁') (eQ.symm p₂'))

/-- Reindexing preserves synchronizability. -/
theorem hasSyncTrace_reindexFLTS_iff (eQ : Q ≃ Q') (eα : α ≃ α') (A : FLTS Q α) :
    (reindexFLTS eQ eα A).HasSyncTrace ↔ A.HasSyncTrace := by
  constructor
  · rintro ⟨w', hw'⟩
    exact ⟨w'.map eα.symm, (isSyncTrace_reindexFLTS_iff eQ eα A w').mp hw'⟩
  · rintro ⟨w, hw⟩
    refine ⟨w.map eα, (isSyncTrace_reindexFLTS_iff eQ eα A (w.map eα)).mpr ?_⟩
    simpa [List.map_map] using hw

/-- Reindexing preserves the exact reset threshold. -/
theorem resetThreshold_reindexFLTS (eQ : Q ≃ Q') (eα : α ≃ α') (A : FLTS Q α)
    (h : A.HasSyncTrace) :
    resetThreshold (reindexFLTS eQ eα A) ((hasSyncTrace_reindexFLTS_iff eQ eα A).mpr h) =
      resetThreshold A h := by
  rw [resetThreshold_eq_iff]
  constructor
  · obtain ⟨w, hlen, hw⟩ := exists_syncTrace_length_eq_resetThreshold A h
    refine ⟨w.map eα, by simp [hlen], ?_⟩
    rw [isSyncTrace_reindexFLTS_iff]
    simpa [List.map_map] using hw
  · intro w' hw'
    have h' : A.IsSyncTrace (w'.map eα.symm) := (isSyncTrace_reindexFLTS_iff eQ eα A w').mp hw'
    have hle := resetThreshold_le_length A h h'
    simpa using hle

end Reindex

end Papers.arxiv_2207_05495

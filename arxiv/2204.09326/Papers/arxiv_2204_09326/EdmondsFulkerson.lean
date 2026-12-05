module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zsuzsanna Jankó, Attila Joó, "On
   generalisations of the Aharoni–Pouzet base exchange theorem", arXiv:2204.09326,
   https://arxiv.org/abs/2204.09326, DOI: https://doi.org/10.1112/blms.12808. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Matroid.Closure

import PaperLib.Combinatorics.Matroid.UnionRepresentation

/-!
# Edmonds–Fulkerson Augmenting Path Lemma for Arbitrary Families of Matroids

This module formalizes the augmenting path lemma of Edmonds and Fulkerson (in the general
infinite-matroid formulation used by Jankó and Joó, `arXiv:2204.09326`): for an arbitrary family
of matroids `M : ι → Matroid α` on a common ground set `E`, pairwise disjoint independent sets
`I : ι → Set α`, and uncovered set `U = E \ ⋃ i, I i`, either some element of `U` can be absorbed
into a new pairwise disjoint family of independent sets covering `insert e (⋃ i, I i)`, or there
is a barrier `U ⊆ S ⊆ E` spanned by `I i ∩ S` in `M i` for every `i`.

## Main declarations

* `Papers.arxiv_2204_09326.exists_augment_or_spanning_of_pairwiseDisjoint_indep`:
  Edmonds–Fulkerson augmenting path lemma for arbitrary families of arbitrary matroids.

## Source correspondence

Anchored to `Base_exchange.tex`:

* `\label{lem: augpath}`: `exists_augment_or_spanning_of_pairwiseDisjoint_indep`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2204_09326

open Function Matroid Set
open scoped Matroid

section EdmondsFulkerson

private def FamilyExchangeStep {α ι : Type*} (M : ι → Matroid α) (I : ι → Set α) (x y : α) :
    Prop :=
  ∃ i, x ∉ I i ∧ x ∈ (M i).closure (I i) ∧ y ∈ (M i).fundCircuit x (I i) \ {x}

private def IsFamilyChain {α : Type*} (r : α → α → Prop) (U T : Set α) (L : List α) : Prop :=
  (∃ hne : L ≠ [], L[0]'(List.length_pos_of_ne_nil hne) ∈ U ∧ L.getLast hne ∈ T) ∧
    ∀ k (hk : k + 1 < L.length), r L[k] L[k + 1]

private lemma exists_list_of_reflTransGen {α : Type*} {r : α → α → Prop} {u t : α}
    (h : Relation.ReflTransGen r u t) :
    ∃ L : List α, (∃ hne : L ≠ [], L[0]'(List.length_pos_of_ne_nil hne) = u ∧
      L.getLast hne = t) ∧ ∀ k (hk : k + 1 < L.length), r L[k] L[k + 1] := by
  induction h with
  | refl =>
    exact ⟨[u], ⟨List.cons_ne_nil _ _, rfl, rfl⟩, fun _ hk ↦ by simp at hk⟩
  | @tail y z _ hyz ih =>
    obtain ⟨L, ⟨hne, h0, hlast⟩, hstep⟩ := ih
    refine ⟨L ++ [z], ⟨List.append_ne_nil_of_right_ne_nil L (List.cons_ne_nil _ _), ?_, ?_⟩,
      fun k hk ↦ ?_⟩
    · rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact h0
    · simp
    · rw [List.length_append, List.length_singleton] at hk
      by_cases hlt : k + 1 < L.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
        exact hstep k hlt
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have hLy : L[k]'(by omega) = y := by
          rw [← hlast, List.getLast_eq_getElem]; congr 1; omega
        simpa [hLy, show k + 1 - L.length = 0 by omega] using hyz

private lemma isFamilyChain_splice {α : Type*} {r : α → α → Prop} {U T : Set α} {L : List α}
    (hL : IsFamilyChain r U T L) {p j : ℕ} (hpj : p < j) (hj : j < L.length)
    (hhead : (p = 0 → L[j]'hj ∈ U))
    (hbridge : ∀ (hp : 0 < p), r (L[p - 1]'(by omega)) (L[j]'hj)) :
    IsFamilyChain r U T (L.take p ++ L.drop j) ∧ (L.take p ++ L.drop j).length < L.length := by
  obtain ⟨⟨_, hL0, hLlast⟩, hLstep⟩ := hL
  have htake_len : (L.take p).length = p := by rw [List.length_take, Nat.min_eq_left (by omega)]
  have hdrop_ne : L.drop j ≠ [] := List.ne_nil_of_length_pos (by simp; omega)
  have hlen' : (L.take p ++ L.drop j).length = p + (L.length - j) := by
    rw [List.length_append, htake_len, List.length_drop]
  have hne' : L.take p ++ L.drop j ≠ [] := List.append_ne_nil_of_right_ne_nil _ hdrop_ne
  refine ⟨⟨⟨hne', ?_, by rwa [List.getLast_append_of_ne_nil _ hdrop_ne, List.getLast_drop]⟩,
    fun k hk ↦ ?_⟩, by omega⟩
  · by_cases hp0 : p = 0
    · subst hp0; simpa using hhead rfl
    · rw [List.getElem_append_left (by omega), List.getElem_take]; exact hL0
  · rw [hlen'] at hk
    by_cases hk1 : k + 1 < p
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
        List.getElem_take, List.getElem_take]
      exact hLstep k (by omega)
    · by_cases hk2 : k + 1 = p
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega),
          List.getElem_take, List.getElem_drop]
        convert hbridge (by omega) using 1 <;> congr 1 <;> omega
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
          List.getElem_drop, List.getElem_drop]
        convert hLstep (j + (k - (L.take p).length)) (by omega) using 1; congr 1; omega

private lemma nodup_of_lt_ne {α : Type*} {L : List α}
    (hlt : ∀ a b (ha : a < L.length) (hb : b < L.length), a < b → L[a] ≠ L[b]) : L.Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro ⟨a, ha⟩ ⟨b, hb⟩ heq
  rcases lt_trichotomy a b with h1 | rfl | h2
  · exact (hlt a b ha hb h1 heq).elim
  · rfl
  · exact (hlt b a hb ha h2 heq.symm).elim

private lemma exists_increasing_enum_fin {m : ℕ} (P : ℕ → Prop) :
    ∃ (k : ℕ) (f : Fin k → ℕ), StrictMono f ∧ (∀ r, f r < m) ∧
      ∀ t, t < m → (P t ↔ ∃ r, f r = t) := by
  classical
  let xs : List ℕ := (List.range m).filter (fun t ↦ decide (P t))
  have hsorted : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  refine ⟨xs.length, fun r ↦ xs[r.1], ?_, ?_, ?_⟩
  · intro r₁ r₂ hlt
    exact (List.pairwise_iff_getElem.mp hsorted) r₁.1 r₂.1 r₁.2 r₂.2 hlt
  · intro r
    have hmem : xs[r.1] ∈ xs := List.getElem_mem r.2
    exact List.mem_range.mp (List.mem_filter.mp hmem).1
  · intro t ht
    rw [show (∃ r : Fin xs.length, xs[r.1] = t) ↔ t ∈ xs by
      constructor
      · rintro ⟨r, hr⟩; rw [← hr]; exact List.getElem_mem r.2
      · intro hmem; obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem; exact ⟨⟨i, hi⟩, rfl⟩]
    simp [xs, List.mem_filter, List.mem_range, ht]

private lemma family_chain_indep_update {α ι : Type*}
    {M : ι → Matroid α} {I : ι → Set α} (hI : ∀ i, (M i).Indep (I i))
    {L : List α} (hinj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b)
    (hno_chord : ∀ a b (hab : a + 1 < b) (hb : b < L.length),
      ¬ FamilyExchangeStep M I L[a] L[b])
    (c : ∀ k, k + 1 < L.length → ι)
    (hc_spec : ∀ k (hk : k + 1 < L.length),
      L[k] ∉ I (c k hk) ∧ L[k] ∈ (M (c k hk)).closure (I (c k hk)) ∧
        L[k + 1] ∈ (M (c k hk)).fundCircuit L[k] (I (c k hk)) \ {L[k]} ∧
        L[k + 1] ∈ I (c k hk)) (i : ι) :
    let rem := {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k + 1] = x}
    let add := {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k] = x}
    (M i).Indep ((I i \ rem) ∪ add) ∧
      (∀ tLast, tLast ∉ I i → (M i).Indep (insert tLast (I i)) →
        (M i).Indep (insert tLast ((I i \ rem) ∪ add))) := by
  classical
  dsimp only
  let P : ℕ → Prop := fun k ↦ ∃ hk : k + 1 < L.length, c k hk = i
  obtain ⟨m, f, hf_mono, hf_lt, hf_iff⟩ := exists_increasing_enum_fin (m := L.length - 1) P
  have hf_lt' : ∀ r : Fin m, f r + 1 < L.length := fun r ↦ by have := hf_lt r; omega
  have hcf : ∀ r : Fin m, c (f r) (hf_lt' r) = i := fun r ↦ by
    obtain ⟨_, hci⟩ := (hf_iff (f r) (hf_lt r)).mpr ⟨r, rfl⟩
    exact hci
  let a : Fin m → α := fun r ↦ L[f r]'(by have := hf_lt' r; omega)
  let b : Fin m → α := fun r ↦ L[f r + 1]'(hf_lt' r)
  have ha_inj : Injective a := fun r₁ r₂ h ↦ hf_mono.injective (hinj _ _ _ _ h)
  have hb_inj : Injective b := fun r₁ r₂ h ↦
    hf_mono.injective (by have := hinj _ _ _ _ h; omega)
  have ha_notMem : ∀ r, a r ∉ I i := fun r ↦ by
    have := (hc_spec (f r) (hf_lt' r)).1; rwa [hcf r] at this
  have ha_cl : ∀ r, a r ∈ (M i).closure (I i) := fun r ↦ by
    have := (hc_spec (f r) (hf_lt' r)).2.1; rwa [hcf r] at this
  have hb_mem : ∀ r, b r ∈ (M i).fundCircuit (a r) (I i) \ {a r} := fun r ↦ by
    have := (hc_spec (f r) (hf_lt' r)).2.2.1; rwa [hcf r] at this
  have hno_chord_i : ∀ r r' : Fin m, r < r' → b r' ∉ (M i).fundCircuit (a r) (I i) := by
    intro r r' hlt hmem
    have hltf : f r < f r' := hf_mono hlt
    have hne : b r' ≠ a r := fun heq ↦ by
      have := hinj _ _ (hf_lt' r') (by have := hf_lt' r; omega) heq; omega
    exact hno_chord (f r) (f r' + 1) (by omega) (hf_lt' r')
      ⟨i, ha_notMem r, ha_cl r, hmem, hne⟩
  have hrem_eq : {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k + 1] = x} =
      Set.range b := by
    ext x; constructor
    · rintro ⟨k, hk, hci, rfl⟩
      obtain ⟨r, hr⟩ := (hf_iff k (by omega)).mp ⟨hk, hci⟩
      exact ⟨r, by simp only [b, hr]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨f r, hf_lt' r, hcf r, rfl⟩
  have hadd_eq : {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k] = x} =
      Set.range a := by
    ext x; constructor
    · rintro ⟨k, hk, hci, rfl⟩
      obtain ⟨r, hr⟩ := (hf_iff k (by omega)).mp ⟨hk, hci⟩
      exact ⟨r, by simp only [a, hr]⟩
    · rintro ⟨r, rfl⟩
      exact ⟨f r, hf_lt' r, hcf r, rfl⟩
  rw [hrem_eq, hadd_eq]
  exact ⟨(hI i).indep_sdiff_range_union_range_of_chordless ha_inj hb_inj ha_notMem ha_cl
      hb_mem hno_chord_i,
    fun tLast ht_notMem ht_ind ↦ (hI i).indep_insert_sdiff_range_union_range_of_chordless
      ha_inj hb_inj ha_notMem ha_cl hb_mem hno_chord_i ht_notMem ht_ind⟩

private lemma exists_augment_of_minimal_chain {α ι : Type*}
    {M : ι → Matroid α} {E : Set α} {I : ι → Set α}
    (hI : ∀ i, (M i).Indep (I i)) (hdisj : Pairwise (Disjoint on I))
    {L : List α}
    (hL : IsFamilyChain (FamilyExchangeStep M I) (E \ ⋃ i, I i)
      {x | ∃ i, x ∉ I i ∧ (M i).Indep (insert x (I i))} L)
    (hmin : ∀ L', IsFamilyChain (FamilyExchangeStep M I) (E \ ⋃ i, I i)
      {x | ∃ i, x ∉ I i ∧ (M i).Indep (insert x (I i))} L' → L.length ≤ L'.length) :
    ∃ (J : ι → Set α) (e : α), e ∈ E \ ⋃ i, I i ∧ (∀ i, (M i).Indep (J i)) ∧
      Pairwise (Disjoint on J) ∧ (⋃ i, J i) = insert e (⋃ i, I i) := by
  classical
  have ⟨⟨hLne, hL0U, hLlastT⟩, hLstep⟩ := hL
  have hLlen_pos : 0 < L.length := List.length_pos_of_ne_nil hLne
  have hnodup : L.Nodup := nodup_of_lt_ne fun a b ha hb hab hLab ↦ by
    obtain ⟨hch, hlt⟩ := isFamilyChain_splice hL hab hb
      (fun ha0 ↦ by subst ha0; rwa [← hLab])
      (fun _ ↦ by
        have hst := hLstep (a - 1) (by omega)
        rwa [show L[a - 1 + 1]'(by omega) = L[b] by convert hLab using 1; congr 1; omega] at hst)
    exact not_lt_of_ge (hmin _ hch) hlt
  have hinj : ∀ a b (ha : a < L.length) (hb : b < L.length), L[a] = L[b] → a = b :=
    fun a b ha hb h ↦
      congr_arg Fin.val (List.nodup_iff_injective_getElem.mp hnodup
        (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) h)
  have hno_chord : ∀ a b (hab : a + 1 < b) (hb : b < L.length),
      ¬ FamilyExchangeStep M I L[a] L[b] := fun a b hab hb hr ↦ by
    obtain ⟨hch, hlt⟩ := isFamilyChain_splice hL hab hb (fun h ↦ by omega) (fun _ ↦ hr)
    exact not_lt_of_ge (hmin _ hch) hlt
  have hstep_choice : ∀ k (hk : k + 1 < L.length),
      ∃ i, L[k] ∉ I i ∧ L[k] ∈ (M i).closure (I i) ∧
        L[k + 1] ∈ (M i).fundCircuit L[k] (I i) \ {L[k]} ∧ L[k + 1] ∈ I i := fun k hk ↦ by
    obtain ⟨i, hni, hcl, hfc⟩ := hLstep k hk
    exact ⟨i, hni, hcl, hfc, ((M i).fundCircuit_subset_insert _ _ hfc.1).resolve_left hfc.2⟩
  let c : ∀ k, k + 1 < L.length → ι := fun k hk ↦ (hstep_choice k hk).choose
  have hc_spec : ∀ k (hk : k + 1 < L.length),
      L[k] ∉ I (c k hk) ∧ L[k] ∈ (M (c k hk)).closure (I (c k hk)) ∧
        L[k + 1] ∈ (M (c k hk)).fundCircuit L[k] (I (c k hk)) \ {L[k]} ∧
        L[k + 1] ∈ I (c k hk) := fun k hk ↦ (hstep_choice k hk).choose_spec
  obtain ⟨i₀, hi₀_notMem, hi₀_ind⟩ := hLlastT
  let e : α := L[0]'hLlen_pos
  let tLast : α := L.getLast hLne
  have htLast_eq : tLast = L[L.length - 1]'(by omega) := List.getLast_eq_getElem hLne
  have hLsucc_mem : ∀ k (hk : k + 1 < L.length) (i : ι), L[k + 1] ∈ I i ↔ c k hk = i := by
    intro k hk i
    constructor
    · intro hi; by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) (hc_spec k hk).2.2.2 hi
    · rintro rfl; exact (hc_spec k hk).2.2.2
  have hL0_notMem : ∀ i, L[0]'hLlen_pos ∉ I i := fun i hi ↦ hL0U.2 (mem_iUnion.mpr ⟨i, hi⟩)
  let rem (i : ι) : Set α :=
    {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k + 1] = x}
  let add (i : ι) : Set α :=
    {x | ∃ (k : ℕ) (hk : k + 1 < L.length), c k hk = i ∧ L[k] = x}
  let J (i : ι) : Set α :=
    if i = i₀ then insert tLast ((I i \ rem i) ∪ add i) else (I i \ rem i) ∪ add i
  have hJ_ind : ∀ i, (M i).Indep (J i) := fun i ↦ by
    have h := family_chain_indep_update hI hinj hno_chord c hc_spec i
    dsimp only [J]
    split_ifs with hi
    · subst i; exact h.2 tLast hi₀_notMem hi₀_ind
    · exact h.1
  have hJ_mem_iff : ∀ i x, x ∈ J i ↔
      (i = i₀ ∧ x = tLast) ∨ (x ∈ I i ∧ x ∉ rem i) ∨ x ∈ add i := by
    intro i x; dsimp only [J]; split_ifs with hi
    · subst i; simp
    · simp [hi]
  have hJ_disj : Pairwise (Disjoint on J) := by
    intro i j hij
    refine disjoint_left.mpr fun x hxi hxj ↦ ?_
    rw [hJ_mem_iff] at hxi hxj
    have haux : ∀ i₁ i₂, i₁ ≠ i₂ →
        ¬ (x ∈ add i₁ ∧ x ∈ add i₂) ∧
        ¬ (x ∈ add i₁ ∧ x ∈ I i₂ ∧ x ∉ rem i₂) ∧
        ¬ (i₁ = i₀ ∧ x = tLast ∧ x ∈ add i₂) ∧
        ¬ (i₁ = i₀ ∧ x = tLast ∧ x ∈ I i₂ ∧ x ∉ rem i₂) := by
      intro i₁ i₂ hne
      refine ⟨?_, ?_, ?_, ?_⟩
      · rintro ⟨⟨k₁, hk₁, hci₁, rfl⟩, ⟨k₂, hk₂, hci₂, heq⟩⟩
        have hk : k₂ = k₁ := hinj k₂ k₁ (by omega) (by omega) heq
        subst hk; exact hne (hci₁.symm.trans hci₂)
      · rintro ⟨⟨k, hk, hci₁, rfl⟩, hxI₂, hnotrem₂⟩
        cases k with
        | zero => exact hL0_notMem i₂ hxI₂
        | succ k' =>
          have hck' : c k' (by omega) = i₂ := (hLsucc_mem k' (by omega) i₂).mp hxI₂
          exact hnotrem₂ ⟨k', by omega, hck', rfl⟩
      · rintro ⟨_, rfl, ⟨k, hk, _, heq⟩⟩
        rw [htLast_eq] at heq
        have := hinj k (L.length - 1) (by omega) (by omega) heq; omega
      · rintro ⟨rfl, rfl, hxI₂, hnotrem₂⟩
        by_cases hlen1 : L.length = 1
        · have hte : tLast = L[0]'hLlen_pos := by rw [htLast_eq]; congr 1; omega
          rw [hte] at hxI₂; exact hL0_notMem i₂ hxI₂
        · have hlast_eq : tLast = L[(L.length - 2) + 1]'(by omega) := by
            rw [htLast_eq]; congr 1; omega
          rw [hlast_eq] at hxI₂
          have hc_last : c (L.length - 2) (by omega) = i₂ :=
            (hLsucc_mem (L.length - 2) (by omega) i₂).mp hxI₂
          exact hnotrem₂ ⟨L.length - 2, by omega, hc_last, hlast_eq.symm⟩
    have h12 := haux i j hij
    have h21 := haux j i hij.symm
    rcases hxi with ⟨rfl, rfl⟩ | ⟨hxIi, hnoti⟩ | haddi
    · rcases hxj with ⟨rfl, _⟩ | ⟨hxIj, hnotj⟩ | haddj
      · exact hij rfl
      · exact h12.2.2.2 ⟨rfl, rfl, hxIj, hnotj⟩
      · exact h12.2.2.1 ⟨rfl, rfl, haddj⟩
    · rcases hxj with ⟨rfl, rfl⟩ | ⟨hxIj, _⟩ | haddj
      · exact h21.2.2.2 ⟨rfl, rfl, hxIi, hnoti⟩
      · exact Set.disjoint_left.mp (hdisj hij) hxIi hxIj
      · exact h21.2.1 ⟨haddj, hxIi, hnoti⟩
    · rcases hxj with ⟨rfl, rfl⟩ | ⟨hxIj, hnotj⟩ | haddj
      · exact h21.2.2.1 ⟨rfl, rfl, haddi⟩
      · exact h12.2.1 ⟨haddi, hxIj, hnotj⟩
      · exact h12.1 ⟨haddi, haddj⟩
  have hJ_union : (⋃ i, J i) = insert e (⋃ i, I i) := by
    ext x
    simp only [mem_iUnion, mem_insert_iff]
    constructor
    · rintro ⟨i, hxi⟩
      rw [hJ_mem_iff] at hxi
      rcases hxi with ⟨_, rfl⟩ | ⟨hxI, _⟩ | ⟨k, hk, _, rfl⟩
      · by_cases hlen1 : L.length = 1
        · left; dsimp only [e]; rw [htLast_eq]; congr 1; omega
        · right
          refine ⟨c (L.length - 2) (by omega), ?_⟩
          rw [show tLast = L[(L.length - 2) + 1]'(by omega) by rw [htLast_eq]; congr 1; omega]
          exact (hc_spec (L.length - 2) (by omega)).2.2.2
      · exact Or.inr ⟨i, hxI⟩
      · cases k with
        | zero => exact Or.inl rfl
        | succ k' => exact Or.inr ⟨c k' (by omega), (hc_spec k' (by omega)).2.2.2⟩
    · rintro (rfl | ⟨i, hxI⟩)
      · by_cases hlen1 : L.length = 1
        · refine ⟨i₀, (hJ_mem_iff i₀ e).mpr (Or.inl ⟨rfl, ?_⟩)⟩
          dsimp only [e]; rw [htLast_eq]; congr 1; omega
        · refine ⟨c 0 (by omega), (hJ_mem_iff _ _).mpr (Or.inr (Or.inr ⟨0, by omega, rfl, rfl⟩))⟩
      · by_cases hrem : x ∈ rem i
        · obtain ⟨k, hk, _, rfl⟩ := hrem
          by_cases hlast : k + 1 = L.length - 1
          · refine ⟨i₀, (hJ_mem_iff i₀ _).mpr (Or.inl ⟨rfl, ?_⟩)⟩
            rw [htLast_eq]; congr 1
          · refine ⟨c (k + 1) (by omega),
              (hJ_mem_iff _ _).mpr (Or.inr (Or.inr ⟨k + 1, by omega, rfl, rfl⟩))⟩
        · exact ⟨i, (hJ_mem_iff i x).mpr (Or.inr (Or.inl ⟨hxI, hrem⟩))⟩
  exact ⟨J, e, hL0U, hJ_ind, hJ_disj, hJ_union⟩

/-- **Edmonds–Fulkerson Augmenting Path Lemma**: let `M : ι → Matroid α` be an arbitrary family of
matroids on a common ground set `E`, let `I : ι → Set α` be pairwise disjoint sets with
`(M i).Indep (I i)` for all `i`, and let `U := E \ ⋃ i, I i`. Then either there exist an element
`e ∈ U` and a pairwise disjoint family `J : ι → Set α` of independent sets with
`(⋃ i, J i) = insert e (⋃ i, I i)`, or there exists `S` with `U ⊆ S ⊆ E` such that
`S ⊆ (M i).closure (I i ∩ S)` for every `i`. -/
theorem exists_augment_or_spanning_of_pairwiseDisjoint_indep {α ι : Type*}
    (M : ι → Matroid α) {E : Set α} (hE : ∀ i, (M i).E = E)
    (I : ι → Set α) (hI : ∀ i, (M i).Indep (I i)) (hdisj : Pairwise (Disjoint on I)) :
    (∃ (J : ι → Set α) (e : α), e ∈ E \ ⋃ i, I i ∧ (∀ i, (M i).Indep (J i)) ∧
      Pairwise (Disjoint on J) ∧ (⋃ i, J i) = insert e (⋃ i, I i)) ∨
    (∃ S : Set α, E \ ⋃ i, I i ⊆ S ∧ S ⊆ E ∧ ∀ i, S ⊆ (M i).closure (I i ∩ S)) := by
  classical
  let U : Set α := E \ ⋃ i, I i
  let r := FamilyExchangeStep M I
  let S : Set α := {x | ∃ u ∈ U, Relation.ReflTransGen r u x}
  let T : Set α := {x | ∃ i, x ∉ I i ∧ (M i).Indep (insert x (I i))}
  have hUS : U ⊆ S := fun u hu ↦ ⟨u, hu, Relation.ReflTransGen.refl⟩
  have hSE : S ⊆ E := by
    rintro x ⟨u, hu, hux⟩
    induction hux with
    | refl => exact hu.1
    | @tail y z _ hyz _ =>
      obtain ⟨i, _, _, hfc⟩ := hyz
      have hzI : z ∈ I i := ((M i).fundCircuit_subset_insert y (I i) hfc.1).resolve_left hfc.2
      exact hE i ▸ (hI i).subset_ground hzI
  by_cases hhit : ∃ t ∈ S, t ∈ T
  · left
    obtain ⟨t, ⟨u, huU, hut⟩, htT⟩ := hhit
    have hex : ∃ n, ∃ L, L.length = n ∧ IsFamilyChain r U T L := by
      obtain ⟨L, ⟨hne, h0, hlast⟩, hstep⟩ := exists_list_of_reflTransGen hut
      exact ⟨L.length, L, rfl, ⟨hne, h0 ▸ huU, hlast ▸ htT⟩, hstep⟩
    obtain ⟨L, hLlen, hL⟩ := Nat.find_spec hex
    have hmin : ∀ L', IsFamilyChain r U T L' → L.length ≤ L'.length := fun L' hL' ↦
      hLlen ▸ Nat.find_min' hex ⟨L', rfl, hL'⟩
    exact exists_augment_of_minimal_chain hI hdisj hL hmin
  · right
    refine ⟨S, hUS, hSE, fun i x hxS ↦ ?_⟩
    by_cases hxI : x ∈ I i
    · exact (M i).subset_closure _ (inter_subset_left.trans (hI i).subset_ground) ⟨hxI, hxS⟩
    · have hxcl : x ∈ (M i).closure (I i) := by
        by_contra hnotcl
        have hxE : x ∈ (M i).E := hE i ▸ hSE hxS
        have hind : (M i).Indep (insert x (I i)) :=
          ((hI i).insert_indep_iff_of_notMem hxI).mpr ⟨hxE, hnotcl⟩
        exact hhit ⟨x, hxS, i, hxI, hind⟩
      have hfc_sub : (M i).fundCircuit x (I i) \ {x} ⊆ I i ∩ S := by
        intro y hy
        obtain ⟨u, huU, hux⟩ := hxS
        exact ⟨((M i).fundCircuit_subset_insert x (I i) hy.1).resolve_left hy.2,
          ⟨u, huU, Relation.ReflTransGen.tail hux ⟨i, hxI, hxcl, hy⟩⟩⟩
      exact (M i).closure_subset_closure hfc_sub
        (((hI i).fundCircuit_isCircuit hxcl hxI).mem_closure_sdiff_singleton_of_mem
          ((M i).mem_fundCircuit x (I i)))

end EdmondsFulkerson

end Papers.arxiv_2204_09326

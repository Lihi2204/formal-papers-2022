module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Stewart Fabila-Carrasco, Fernando
   Lledó, Olaf Post, "Isospectral graphs via spectral bracketing", arXiv:2207.03924,
   https://arxiv.org/abs/2207.03924, DOI: https://doi.org/10.1016/j.laa.2024.04.027. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Combinatorial `s`-Partitions

Core definitions and API for `s`-partitions of a natural number `r` (`SPartition r s`),
used in the formalization of Fabila-Carrasco, Lledó, and Post (`arXiv:2207.03924v1`).
Formalized under standard Lean axioms.

## Source notes

None.
-/

public section

namespace Papers.arxiv_2207_03924

open Finset

/-- An `s`-partition of `r ∈ ℕ`: a partition `A : Nat.Partition r` with `s` positive parts. -/
abbrev SPartition (r s : ℕ) := { A : Nat.Partition r // A.parts.card = s }

/-- Underlying multiset of parts of an `s`-partition `A`. -/
@[expose] def SPartition.multiset {r s : ℕ} (A : SPartition r s) : Multiset ℕ := A.1.parts

lemma SPartition.card_eq {r s : ℕ} (A : SPartition r s) : A.multiset.card = s := A.2

lemma SPartition.pos_of_mem {r s : ℕ} (A : SPartition r s) {a : ℕ} (ha : a ∈ A.multiset) :
    0 < a := A.1.parts_pos ha

lemma SPartition.sum_eq {r s : ℕ} (A : SPartition r s) : A.multiset.sum = r := A.1.parts_sum

@[scoped ext] lemma SPartition.ext {r s : ℕ} {A B : SPartition r s}
    (h : A.multiset = B.multiset) : A = B := Subtype.ext (Nat.Partition.ext h)

lemma SPartition.one_le_of_pos {r s : ℕ} (hr : 0 < r) (A : SPartition r s) :
    1 ≤ s ∧ s ≤ r := by
  refine ⟨?_, ?_⟩
  · by_contra h
    have hs0 : s = 0 := by omega
    have hcard : A.multiset.card = 0 := A.card_eq.trans hs0
    have hsum := A.sum_eq
    rw [Multiset.card_eq_zero.mp hcard, Multiset.sum_zero] at hsum; omega
  · have hle : ∀ m : Multiset ℕ, (∀ a ∈ m, 0 < a) → m.card ≤ m.sum := fun m hm ↦ by
      induction m using Multiset.induction_on with
      | empty => simp
      | cons a m ih =>
        rw [Multiset.card_cons, Multiset.sum_cons]
        have ha := hm a (Multiset.mem_cons_self a m)
        have hih := ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb); omega
    have h := hle A.multiset fun a ha ↦ A.pos_of_mem ha
    rwa [A.card_eq, A.sum_eq] at h

/-- Canonical nondecreasing list of parts of an `s`-partition `A`. -/
@[expose] def SPartition.partsList {r s : ℕ} (A : SPartition r s) : List ℕ :=
  A.multiset.sort (· ≤ ·)

@[simp] lemma SPartition.partsList_length {r s : ℕ} (A : SPartition r s) :
    A.partsList.length = s := by simp [SPartition.partsList, A.card_eq]

@[simp] lemma SPartition.coe_partsList {r s : ℕ} (A : SPartition r s) :
    ((A.partsList : List ℕ) : Multiset ℕ) = A.multiset := Multiset.sort_eq _ _

lemma SPartition.partsList_sum {r s : ℕ} (A : SPartition r s) : A.partsList.sum = r := by
  rw [← Multiset.sum_coe, A.coe_partsList, A.sum_eq]

/-- Indexed parts `Fin s → ℕ` of an `s`-partition `A`. -/
@[expose] def SPartition.part {r s : ℕ} (A : SPartition r s) (i : Fin s) : ℕ :=
  A.partsList[i.1]'(by rw [A.partsList_length]; exact i.2)

lemma SPartition.part_pos {r s : ℕ} (A : SPartition r s) (i : Fin s) : 0 < A.part i := by
  apply A.pos_of_mem; rw [← A.coe_partsList, Multiset.mem_coe]; exact List.getElem_mem _

lemma SPartition.sum_part {r s : ℕ} (A : SPartition r s) : ∑ i : Fin s, A.part i = r := by
  have h1 : (∑ i : Fin s, A.part i) = A.partsList.sum := by
    rw [← List.sum_ofFn]; congr 1
    exact List.ext_getElem (by simp) fun n hn1 hn2 ↦ by simp [SPartition.part]
  exact h1.trans A.partsList_sum

lemma SPartition.map_part_eq_multiset {r s : ℕ} (A : SPartition r s) :
    Finset.univ.val.map A.part = A.multiset := by
  rw [← A.coe_partsList, Finset.val_univ_fin, Multiset.map_coe, ← List.ofFn_eq_map]
  congr 1; exact List.ext_getElem (by simp) fun n hn1 hn2 ↦ by simp [SPartition.part]

private def blockIndexAux : ∀ {s : ℕ} (parts : Fin s → ℕ) (_ : ∀ i, 0 < parts i)
    (x : ℕ) (_ : x < ∑ i : Fin s, parts i), Fin s
  | 0, _, _, x, hx => by simp at hx
  | s + 1, parts, hpos, x, hx =>
      if h : x < parts 0 then 0
      else (blockIndexAux (fun j : Fin s ↦ parts j.succ) (fun j ↦ hpos j.succ) (x - parts 0)
        (by rw [Fin.sum_univ_succ] at hx; omega)).succ

private lemma blockIndexAux_surjective : ∀ {s : ℕ} (parts : Fin s → ℕ) (hpos : ∀ i, 0 < parts i)
    (i : Fin s), ∃ (x : ℕ) (hx : x < ∑ j : Fin s, parts j), blockIndexAux parts hpos x hx = i
  | 0, _, _, i => i.elim0
  | s + 1, parts, hpos, i => by
      refine Fin.cases ?_ ?_ i
      · refine ⟨0, by rw [Fin.sum_univ_succ]; have := hpos 0; omega, ?_⟩
        dsimp [blockIndexAux]; simp only [hpos 0, ↓reduceDIte]
      · intro j
        obtain ⟨y, hy, hy_eq⟩ :=
          blockIndexAux_surjective (fun k : Fin s ↦ parts k.succ) (fun k ↦ hpos k.succ) j
        refine ⟨parts 0 + y, by rw [Fin.sum_univ_succ]; omega, ?_⟩
        dsimp [blockIndexAux]
        have hnot : ¬ (parts 0 + y < parts 0) := by omega
        simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hy_eq]

private lemma card_fiber_blockIndexAux : ∀ {s : ℕ} (parts : Fin s → ℕ) (hpos : ∀ i, 0 < parts i)
    (i : Fin s),
    #{x : Fin (∑ j : Fin s, parts j) | blockIndexAux parts hpos x.1 x.2 = i} = parts i
  | 0, _, _, i => i.elim0
  | s + 1, parts, hpos, i => by
      classical
      refine Fin.cases ?_ ?_ i
      · rw [← Fintype.card_fin (parts 0), ← Finset.card_univ]
        refine Finset.card_bij
          (fun x hx ↦ (⟨x.1, by
            have hm := (Finset.mem_filter.mp hx).2
            dsimp [blockIndexAux] at hm
            split_ifs at hm with h <;> first | exact h | cases hm⟩ : Fin (parts 0)))
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (parts 0) → ℕ) h))
          (fun (y : Fin (parts 0)) _ ↦ ⟨⟨y.1, by rw [Fin.sum_univ_succ]; have := y.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp [blockIndexAux]; simp only [y.2, ↓reduceDIte]⟩, rfl⟩)
      · intro j
        rw [← card_fiber_blockIndexAux (fun k : Fin s ↦ parts k.succ) (fun k ↦ hpos k.succ) j]
        refine Finset.card_bij
          (fun x hx ↦ (⟨x.1 - parts 0, by
            have hm := (Finset.mem_filter.mp hx).2
            dsimp [blockIndexAux] at hm
            split_ifs at hm with h0 <;> first
              | cases hm
              | (have hx2 := x.2; have hsum := Fin.sum_univ_succ parts; omega)⟩ :
            Fin (∑ k : Fin s, parts k.succ)))
          (fun x hx ↦ by
            have hm := (Finset.mem_filter.mp hx).2
            dsimp [blockIndexAux] at hm
            split_ifs at hm with h0 <;> first
              | cases hm
              | exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_inj.mp hm⟩)
          (fun x₁ hx₁ x₂ hx₂ heq ↦ by
            have h1 := (Finset.mem_filter.mp hx₁).2; have h2 := (Finset.mem_filter.mp hx₂).2
            dsimp [blockIndexAux] at h1 h2
            split_ifs at h1 with h01; · cases h1
            split_ifs at h2 with h02; · cases h2
            have hv : x₁.1 - parts 0 = x₂.1 - parts 0 :=
              congrArg (Fin.val : Fin (∑ k : Fin s, parts k.succ) → ℕ) heq
            exact Fin.ext (by omega))
          (fun (y : Fin (∑ k : Fin s, parts k.succ)) hy ↦ by
            have hy_eq := (Finset.mem_filter.mp hy).2
            refine ⟨⟨parts 0 + y.1, by rw [Fin.sum_univ_succ]; have := y.2; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
              Fin.ext (Nat.add_sub_cancel_left _ _)⟩
            dsimp [blockIndexAux]
            have hnot : ¬ (parts 0 + y.1 < parts 0) := by omega
            simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left, hy_eq])

/-- Canonical surjective block assignment `Fin r → Fin s` induced by an `s`-partition `A` of `r`,
mapping consecutive intervals of lengths `A.part 0, ..., A.part (s - 1)` to `0, ..., s - 1`. -/
def SPartition.blockMap {r s : ℕ} (A : SPartition r s) (x : Fin r) : Fin s :=
  blockIndexAux A.part A.part_pos x.1 (x.2.trans_eq A.sum_part.symm)

theorem SPartition.blockMap_surjective {r s : ℕ} (A : SPartition r s) :
    Function.Surjective A.blockMap := by
  intro i
  obtain ⟨x, hx, hxeq⟩ := blockIndexAux_surjective A.part A.part_pos i
  exact ⟨⟨x, hx.trans_eq A.sum_part⟩, hxeq⟩

theorem SPartition.card_fiber_blockMap {r s : ℕ} (A : SPartition r s) (i : Fin s) :
    #{x : Fin r | A.blockMap x = i} = A.part i := by
  classical
  rw [← card_fiber_blockIndexAux A.part A.part_pos i]
  refine Finset.card_bij
    (fun (x : Fin r) _ ↦ (⟨x.1, x.2.trans_eq A.sum_part.symm⟩ : Fin (∑ j : Fin s, A.part j)))
    (fun _ hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin (∑ j : Fin s, A.part j) → ℕ) h))
    (fun (y : Fin (∑ j : Fin s, A.part j)) hy ↦ ⟨⟨y.1, y.2.trans_eq A.sum_part⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)

lemma SPartition.two_le_parts_of_ne {r s : ℕ} {A B : SPartition r s} (hne : A ≠ B) :
    2 ≤ s ∧ s ≤ r := by
  have hs0 : s ≠ 0 := by
    rintro rfl; apply hne; ext1
    rw [Multiset.card_eq_zero.mp A.card_eq, Multiset.card_eq_zero.mp B.card_eq]
  have hs1 : s ≠ 1 := by
    rintro rfl; apply hne; ext1
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp A.card_eq
    obtain ⟨b, hb⟩ := Multiset.card_eq_one.mp B.card_eq
    have ha_sum := A.sum_eq; rw [ha, Multiset.sum_singleton] at ha_sum
    have hb_sum := B.sum_eq; rw [hb, Multiset.sum_singleton] at hb_sum
    rw [ha, hb, ha_sum, hb_sum]
  have hr_ge : s ≤ r := calc
    s = ∑ _i : Fin s, 1 := by simp
    _ ≤ ∑ i : Fin s, A.part i := Finset.sum_le_sum fun i _ ↦ A.part_pos i
    _ = r := A.sum_part
  exact ⟨by omega, hr_ge⟩

lemma SPartition.exists_ne_two_count_ne_of_ne {r s : ℕ} {A B : SPartition r s} (hne : A ≠ B) :
    ∃ d : ℕ, d ≠ 2 ∧ A.multiset.count d ≠ B.multiset.count d := by
  classical
  by_contra hall; push Not at hall
  have hsplit : ∀ M : Multiset ℕ, M.card = M.count 2 + (M.filter (· ≠ 2)).card := fun M ↦ by
    induction M using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      by_cases ha : a = 2
      · subst ha; simp [ih]; omega
      · rw [Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm ha),
          Multiset.filter_cons_of_pos m ha, Multiset.card_cons]
        omega
  have hcount : ∀ d : ℕ, A.multiset.count d = B.multiset.count d := fun d ↦ by
    by_cases hd : d = 2
    · subst hd
      have hcardA := A.card_eq; have hcardB := B.card_eq
      have hfilt : A.multiset.filter (· ≠ 2) = B.multiset.filter (· ≠ 2) := by
        ext x; rw [Multiset.count_filter, Multiset.count_filter]
        split_ifs with hx <;> first | exact hall x hx | rfl
      rw [hsplit A.multiset] at hcardA; rw [hsplit B.multiset, ← hfilt] at hcardB; omega
    · exact hall d hd
  exact hne (SPartition.ext (Multiset.ext.mpr hcount))

end Papers.arxiv_2207_03924

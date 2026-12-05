module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhicong Lin, Huan Xiong, Sherry H.F. Yan,
   "Combinatorics of integer partitions with prescribed perimeter", arXiv:2204.02879,
   https://arxiv.org/abs/2204.02879, DOI: https://doi.org/10.1016/j.jcta.2023.105747. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.PartitionStats
public import Mathlib.Data.Nat.ModEq
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Core Definitions and Partition Statistics for Prescribed-Perimeter Partitions

This module defines the fundamental partition-theoretic objects and statistics studied in
Lin--Xiong--Yan (`arXiv:2204.02879`) on top of `Nat.Partition`, `Nat.Partition.largestPart`,
and `Nat.Partition.numDistinctParts`:

- `SizedPartition`: sigma pair `Σ m : ℕ, Nat.Partition m` representing an integer partition of
  unspecified size.
- `partsList`: the decreasingly sorted list of parts `p.parts.sort (· ≥ ·)` of
  `p : Nat.Partition m`.
- `perimeter`: $\Gamma(\lambda) = \lambda_1 + \ell(\lambda) - 1$.
- `H n`: the finite set $\mathcal{H}_n$ of nonempty integer partitions with perimeter `n`.
- `rep`, `evenCount`, `oddCount`, `modCount`, `modComplCount`, `difCount`,
  `MinPartDiffGe`, `repVal`, `evenVal`: the position-based and value-based partition statistics
  and their $d$-extensions.

## Source correspondence

Corresponds to Section 1 (`main.tex:149-180`), Section 2.2 (`main.tex:374-376`), Section 2.3
(`main.tex:440`), Section 3 (`main.tex:538-545`), and Section 4 (`main.tex:838-840`) of
`arXiv:2204.02879`.

## Formalization Notes

None in the definitions (see `README.md#formalization-notes` for downstream statement
discrepancies).
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_02879

/-- An integer partition of an unspecified natural number `m`. -/
abbrev SizedPartition := Σ m : ℕ, Nat.Partition m

/-! ### Sorted parts and perimeter -/

/-- The decreasingly sorted list of parts `p.parts.sort (· ≥ ·)` of a partition `p`. -/
def partsList {m : ℕ} (p : Nat.Partition m) : List ℕ :=
  p.parts.sort (· ≥ ·)

/-- Definitional unfolding of `partsList`. -/
theorem partsList_def {m : ℕ} (p : Nat.Partition m) :
    partsList p = p.parts.sort (· ≥ ·) := by rfl

@[simp]
theorem partsList_zero (p : Nat.Partition 0) : partsList p = [] := by
  simp [partsList_def]

@[simp]
theorem length_partsList {m : ℕ} (p : Nat.Partition m) :
    (partsList p).length = p.parts.card := by
  rw [partsList_def, Multiset.length_sort]

@[simp]
theorem sum_partsList {m : ℕ} (p : Nat.Partition m) :
    (partsList p).sum = m := by
  rw [partsList_def, Nat.Partition.sum_sort_parts]

@[simp]
theorem coe_partsList {m : ℕ} (p : Nat.Partition m) :
    (partsList p : Multiset ℕ) = p.parts := by
  rw [partsList_def, Multiset.sort_eq]

@[simp]
theorem mem_partsList {m : ℕ} {p : Nat.Partition m} {a : ℕ} :
    a ∈ partsList p ↔ a ∈ p.parts := by
  rw [partsList_def, Multiset.mem_sort]

theorem pos_of_mem_partsList {m : ℕ} {p : Nat.Partition m} {a : ℕ}
    (ha : a ∈ partsList p) : 0 < a :=
  p.parts_pos (mem_partsList.mp ha)

theorem sortedGE_partsList {m : ℕ} (p : Nat.Partition m) :
    (partsList p).SortedGE :=
  (Multiset.pairwise_sort p.parts (· ≥ ·)).sortedGE

theorem antitone_partsList {m : ℕ} (p : Nat.Partition m) :
    ∀ {i j : ℕ} (hi : i < (partsList p).length) (hj : j < (partsList p).length),
      i ≤ j → (partsList p)[j] ≤ (partsList p)[i] := by
  intro i j hi hj hij
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (sortedGE_partsList p).pairwise.rel_get_of_lt (a := ⟨i, hi⟩) (b := ⟨j, hj⟩) hlt

theorem partsList_injective {m : ℕ} : Function.Injective (partsList (m := m)) :=
  Nat.Partition.sort_parts_injective

theorem partsList_eq_iff_eq {m₁ m₂ : ℕ} {p₁ : Nat.Partition m₁} {p₂ : Nat.Partition m₂} :
    partsList p₁ = partsList p₂ ↔ m₁ = m₂ ∧ HEq p₁ p₂ := by
  constructor
  · intro h
    have hm : m₁ = m₂ := by
      rw [← sum_partsList p₁, ← sum_partsList p₂, h]
    subst hm
    exact ⟨rfl, heq_of_eq (partsList_injective h)⟩
  · rintro ⟨rfl, h⟩
    rw [eq_of_heq h]

/-- Constructs a `SizedPartition` from a list of positive integers. -/
def ofPosSortedList (L : List ℕ) (hpos : ∀ a ∈ L, 0 < a) : SizedPartition :=
  ⟨L.sum, { parts := (L : Multiset ℕ), parts_pos := fun {i} hi ↦ hpos i hi, parts_sum := rfl }⟩

@[simp]
theorem ofPosSortedList_fst (L : List ℕ) (hpos : ∀ a ∈ L, 0 < a) :
    (ofPosSortedList L hpos).1 = L.sum := by rfl

@[simp]
theorem ofPosSortedList_parts (L : List ℕ) (hpos : ∀ a ∈ L, 0 < a) :
    (ofPosSortedList L hpos).2.parts = (L : Multiset ℕ) := by rfl

theorem partsList_ofPosSortedList (L : List ℕ) (hpos : ∀ a ∈ L, 0 < a)
    (hsort : L.SortedGE) :
    partsList (ofPosSortedList L hpos).2 = L := by
  rw [partsList_def, ofPosSortedList_parts]
  exact List.mergeSort_eq_self _ hsort.pairwise

/-- The head (largest part) of `partsList p`, equal to `p.largestPart`. -/
theorem headD_partsList {m : ℕ} (p : Nat.Partition m) :
    (partsList p).headD 0 = p.largestPart := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hne : partsList p ≠ [] := by
      intro h
      have := sum_partsList p
      rw [h, List.sum_nil] at this
      omega
    rcases hL : partsList p with _ | ⟨a, t⟩
    · exact absurd hL hne
    · simp only [List.headD_cons]
      have ha_mem : a ∈ p.parts := mem_partsList.mp (by rw [hL]; exact List.mem_cons_self)
      have ha_ge : ∀ b ∈ p.parts, b ≤ a := by
        intro b hb
        have hbL : b ∈ a :: t := hL ▸ mem_partsList.mpr hb
        rcases List.mem_cons.mp hbL with rfl | hbt
        · exact le_rfl
        · have hpair := (sortedGE_partsList p).pairwise
          rw [hL, List.pairwise_cons] at hpair
          exact hpair.1 b hbt
      exact (Nat.Partition.largestPart_eq_iff (p.parts_pos ha_mem)).mpr ⟨ha_mem, ha_ge⟩ |>.symm

theorem getElem_zero_partsList {m : ℕ} (p : Nat.Partition m)
    (h0 : 0 < (partsList p).length) :
    (partsList p)[0] = p.largestPart := by
  have hhd := headD_partsList p
  revert h0 hhd
  generalize partsList p = L
  intro h0 hhd
  cases L with
  | nil => simp at h0
  | cons a t => simpa using hhd

/-- The perimeter $\Gamma(\lambda) = \lambda_1 + \ell(\lambda) - 1$ of a partition `p`. -/
def perimeter {m : ℕ} (p : Nat.Partition m) : ℕ :=
  p.largestPart + p.parts.card - 1

/-- Definitional unfolding of `perimeter`. -/
theorem perimeter_def {m : ℕ} (p : Nat.Partition m) :
    perimeter p = p.largestPart + p.parts.card - 1 := by rfl

@[simp]
theorem perimeter_zero (p : Nat.Partition 0) : perimeter p = 0 := by
  simp [perimeter_def]

@[simp]
theorem perimeter_one (p : Nat.Partition 1) : perimeter p = 1 := by
  have h1 : p.largestPart = 1 := by
    have := Nat.Partition.largestPart_le p
    have := Nat.Partition.largestPart_pos Nat.one_pos p
    omega
  simp [perimeter_def, h1, Nat.Partition.partition_one_parts]

theorem parts_card_pos_iff {m : ℕ} (p : Nat.Partition m) : 0 < p.parts.card ↔ 0 < m := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := Multiset.card_pos_iff_exists_mem.mp h
    exact (p.parts_pos ha).trans_le (p.le_of_mem_parts ha)
  · intro hm
    by_contra h0
    have hcard0 : p.parts.card = 0 := by omega
    rw [Multiset.card_eq_zero] at hcard0
    have hs := p.parts_sum
    rw [hcard0, Multiset.sum_zero] at hs
    omega

theorem largestPart_add_card_of_pos {m : ℕ} (hm : 0 < m) (p : Nat.Partition m) :
    1 ≤ p.largestPart ∧ 1 ≤ p.parts.card :=
  ⟨Nat.Partition.largestPart_pos hm p, (parts_card_pos_iff p).mpr hm⟩

theorem perimeter_pos_of_pos {m : ℕ} (hm : 0 < m) (p : Nat.Partition m) :
    0 < perimeter p := by
  have ⟨h1, h2⟩ := largestPart_add_card_of_pos hm p
  rw [perimeter_def]
  omega

theorem sum_le_perimeter_sq {m : ℕ} {p : Nat.Partition m} (hm : 0 < m) :
    m ≤ (perimeter p) * (perimeter p) := by
  have ⟨h1, h2⟩ := largestPart_add_card_of_pos hm p
  have hper : p.largestPart + p.parts.card = perimeter p + 1 := by
    rw [perimeter_def]
    omega
  have hbound : m ≤ p.parts.card * p.largestPart := by
    calc m = p.parts.sum := p.parts_sum.symm
      _ ≤ p.parts.card • p.largestPart :=
          Multiset.sum_le_card_nsmul p.parts p.largestPart fun a ha ↦
            Nat.Partition.le_largestPart_of_mem ha
      _ = p.parts.card * p.largestPart := smul_eq_mul _ _
  have hle1 : p.largestPart ≤ perimeter p := by omega
  have hle2 : p.parts.card ≤ perimeter p := by omega
  exact hbound.trans (Nat.mul_le_mul hle2 hle1)

/-- The finite set $\mathcal{H}_n$ of nonempty integer partitions with perimeter `n`. -/
def H (n : ℕ) : Finset SizedPartition :=
  (Finset.Icc 1 (n * n)).sigma fun m ↦
    Finset.univ.filter fun p : Nat.Partition m ↦ perimeter p = n

/-- Definitional unfolding of `H`. -/
theorem H_def (n : ℕ) :
    H n = (Finset.Icc 1 (n * n)).sigma fun m ↦
      Finset.univ.filter fun p : Nat.Partition m ↦ perimeter p = n := by rfl

@[simp]
theorem H_zero : H 0 = ∅ := by
  simp [H_def]

theorem mem_H_iff_pos {n : ℕ} {lam : SizedPartition} :
    lam ∈ H n ↔ 0 < lam.1 ∧ perimeter lam.2 = n := by
  rw [H_def, Finset.mem_sigma]
  simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨hm1, _⟩, hper⟩
    exact ⟨hm1, hper⟩
  · rintro ⟨hmpos, hper⟩
    refine ⟨⟨hmpos, ?_⟩, hper⟩
    rw [← hper]
    exact sum_le_perimeter_sq hmpos

@[simp]
theorem mem_H_iff {n : ℕ} (hn : 1 ≤ n) {lam : SizedPartition} :
    lam ∈ H n ↔ perimeter lam.2 = n := by
  rw [mem_H_iff_pos]
  refine ⟨And.right, fun hper ↦ ⟨?_, hper⟩⟩
  by_contra h0
  have hm0 : lam.1 = 0 := by omega
  rcases lam with ⟨m, p⟩
  dsimp at hm0 hper
  subst hm0
  rw [perimeter_zero] at hper
  omega

theorem H_one : H 1 = {⟨1, Nat.Partition.indiscrete 1⟩} := by
  ext ⟨m, p⟩
  rw [mem_H_iff le_rfl, Finset.mem_singleton]
  constructor
  · intro hper
    have hmpos : 0 < m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0
      simp at hper
    have hle : m ≤ 1 := by
      have := sum_le_perimeter_sq (p := p) hmpos
      rw [hper] at this
      simpa using this
    have hm1 : m = 1 := by omega
    subst hm1
    exact Sigma.ext rfl (heq_of_eq (Unique.eq_default p))
  · intro h
    cases h
    simp

/-! ### Partition statistics -/

/-- Recursive count of adjacent equal entries in a list. -/
def listRep : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a = b then 1 else 0) + listRep (b :: t)

@[simp] theorem listRep_nil : listRep [] = 0 := by rfl
@[simp] theorem listRep_singleton (a : ℕ) : listRep [a] = 0 := by rfl
@[simp] theorem listRep_cons_cons (a b : ℕ) (t : List ℕ) :
    listRep (a :: b :: t) = (if a = b then 1 else 0) + listRep (b :: t) := by rfl

private def listAdjCount (P : ℕ → ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if P a b then 1 else 0) + listAdjCount P (b :: t)

private theorem listAdjCount_eq_card_fin_aux (P : ℕ → ℕ → Bool) :
    ∀ L : List ℕ, listAdjCount P L = #{i : Fin (L.length - 1) | P L[i.val] L[i.val + 1]}
  | [] => by simp [listAdjCount]
  | [_] => by simp [listAdjCount]
  | a :: b :: s => by
    have ih := listAdjCount_eq_card_fin_aux P (b :: s)
    rw [listAdjCount, ih]
    simp only [List.length_cons]
    have hsplit := Fin.card_filter_univ_succ'
      (p := fun i : Fin (s.length + 1) ↦
        P ((a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt))
          ((a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1)) = true)
    have htail :
        #{x : Fin s.length |
          P ((a :: b :: s)[x.succ.val]'(by simp))
            ((a :: b :: s)[x.succ.val + 1]'(by simp)) = true} =
          #{i : Fin s.length | P (b :: s)[i.val] (b :: s)[i.val + 1] = true} := by
      congr 1
    have hhead :
        #{i : Fin (s.length + 1 + 1 - 1) |
          P ((a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt))
            ((a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1)) = true} =
          #{i : Fin (s.length + 1) |
            P ((a :: b :: s)[i.val]'(Nat.lt_succ_of_lt i.isLt))
              ((a :: b :: s)[i.val + 1]'(Nat.add_lt_add_right i.isLt 1)) = true} := by
      congr 1
    rw [hhead, hsplit, htail]
    simp

theorem listRep_eq_card_fin (L : List ℕ) :
    listRep L = #{i : Fin (L.length - 1) | L[i.val] = L[i.val + 1]} := by
  have h1 : listRep L = listAdjCount (fun a b ↦ decide (a = b)) L := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b s =>
        rw [listRep_cons_cons, listAdjCount, ih]
        simp
  rw [h1, listAdjCount_eq_card_fin_aux]
  simp

/-- Number of repeated parts $\mathrm{rep}(\lambda) = |\{1 \le i \le \ell(\lambda) - 1 :
\lambda_i = \lambda_{i+1}\}|$. -/
def rep {m : ℕ} (p : Nat.Partition m) : ℕ :=
  listRep (partsList p)

theorem rep_def {m : ℕ} (p : Nat.Partition m) : rep p = listRep (partsList p) := by rfl

theorem rep_eq_card_fin {m : ℕ} (p : Nat.Partition m) :
    rep p = #{i : Fin ((partsList p).length - 1) |
      (partsList p)[i.val] = (partsList p)[i.val + 1]} := by
  rw [rep_def, listRep_eq_card_fin]

private theorem listRep_add_toFinset_card {L : List ℕ} (hL : L.SortedGE) :
    listRep L + L.toFinset.card = L.length := by
  induction L with
  | nil => simp
  | cons a t ih =>
    have ht : t.SortedGE := hL.pairwise.tail.sortedGE
    cases t with
    | nil => simp
    | cons b s =>
      have hih := ih ht
      have hrel := hL.pairwise
      rw [List.pairwise_cons] at hrel
      rw [listRep_cons_cons]
      by_cases hab : a = b
      · subst hab
        have htofin : (a :: a :: s).toFinset = (a :: s).toFinset := by
          ext x
          simp only [List.toFinset_cons, Finset.mem_insert]
          tauto
        rw [htofin]
        simp only [List.length_cons, ite_true] at hih ⊢
        omega
      · have hgt : b < a := by
          have := hrel.1 b List.mem_cons_self
          omega
        have htrel := ht.pairwise
        rw [List.pairwise_cons] at htrel
        have hnotmem : a ∉ b :: s := by
          intro hmem
          rcases List.mem_cons.mp hmem with rfl | hs
          · exact hab rfl
          · have := htrel.1 a hs
            omega
        have htofin : (a :: b :: s).toFinset = insert a (b :: s).toFinset := by simp
        rw [htofin, Finset.card_insert_of_notMem (by simpa using hnotmem)]
        simp only [List.length_cons, hab, ite_false] at hih ⊢
        omega

/-- Fundamental identity $\mathrm{rep}(\lambda) + \mathrm{dist}(\lambda) = \ell(\lambda)$. -/
theorem rep_add_numDistinctParts {m : ℕ} (p : Nat.Partition m) :
    rep p + p.numDistinctParts = p.parts.card := by
  have htofin : (partsList p).toFinset = p.parts.toFinset := by
    ext x
    simp
  rw [rep_def, Nat.Partition.numDistinctParts_def, ← htofin, ← length_partsList p]
  exact listRep_add_toFinset_card (sortedGE_partsList p)

theorem rep_eq_card_sub_numDistinctParts {m : ℕ} (p : Nat.Partition m) :
    rep p = p.parts.card - p.numDistinctParts := by
  have h := rep_add_numDistinctParts p
  omega

theorem numDistinctParts_eq_card_sub_rep {m : ℕ} (p : Nat.Partition m) :
    p.numDistinctParts = p.parts.card - rep p := by
  have h := rep_add_numDistinctParts p
  omega

theorem rep_eq_zero_iff_mem_distincts {m : ℕ} {p : Nat.Partition m} :
    rep p = 0 ↔ p ∈ Nat.Partition.distincts m := by
  simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and]
  have h := rep_add_numDistinctParts p
  rw [Nat.Partition.numDistinctParts_def, Multiset.card_toFinset] at h
  have hcard_le : p.parts.dedup.card ≤ p.parts.card := Multiset.card_le_card (Multiset.dedup_le _)
  have hnodup : p.parts.dedup.card = p.parts.card ↔ p.parts.Nodup := by
    rw [← Multiset.dedup_eq_self]
    exact ⟨fun hc ↦ Multiset.eq_of_le_of_card_le (Multiset.dedup_le _) hc.ge,
      fun heq ↦ congrArg Multiset.card heq⟩
  rw [← hnodup]
  omega

/-- Number of even parts $\mathrm{even}(\lambda) = |\{1 \le i \le \ell(\lambda) :
\lambda_i \text{ is even}\}|$. -/
def evenCount {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (p.parts.filter Even).card

theorem evenCount_def {m : ℕ} (p : Nat.Partition m) :
    evenCount p = (p.parts.filter Even).card := by rfl

/-- Number of odd parts of `p`. -/
def oddCount {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (p.parts.filter Odd).card

theorem oddCount_def {m : ℕ} (p : Nat.Partition m) :
    oddCount p = (p.parts.filter Odd).card := by rfl

theorem oddCount_add_evenCount {m : ℕ} (p : Nat.Partition m) :
    oddCount p + evenCount p = p.parts.card := by
  rw [oddCount_def, evenCount_def]
  have hsum := congrArg Multiset.card (Multiset.filter_add_not Even p.parts)
  rw [Multiset.card_add] at hsum
  have hfilt : p.parts.filter Odd = p.parts.filter (fun x ↦ ¬ Even x) :=
    Multiset.filter_congr fun x _ ↦ Nat.not_even_iff_odd.symm
  rw [hfilt, add_comm]
  exact hsum

theorem evenCount_eq_zero_iff_mem_odds {m : ℕ} {p : Nat.Partition m} :
    evenCount p = 0 ↔ p ∈ Nat.Partition.odds m := by
  simp only [evenCount_def, Multiset.card_eq_zero, Multiset.filter_eq_nil,
    Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter, Finset.mem_univ, true_and]

theorem length_filter_eq_card_fin {α : Type*} (P : α → Bool) (L : List α) :
    (L.filter P).length = #{i : Fin L.length | P L[i.val]} := by
  induction L with
  | nil => simp
  | cons a t ih =>
    rw [List.filter_cons]
    have hsplit := Fin.card_filter_univ_succ'
      (p := fun i : Fin (t.length + 1) ↦ P (a :: t)[i.val] = true)
    have htail :
        #{x : Fin t.length | P (a :: t)[x.succ.val] = true} =
          #{i : Fin t.length | P t[i.val]} := by
      congr 1
    have hsplit' :
        #{i : Fin (a :: t).length | P (a :: t)[i.val]} =
          (if P a then 1 else 0) + #{i : Fin t.length | P t[i.val]} := by
      calc #{i : Fin (a :: t).length | P (a :: t)[i.val]}
          = #{i : Fin (t.length + 1) | P (a :: t)[i.val] = true} := by congr 1
        _ = (if P (a :: t)[(0 : Fin (t.length + 1)).val] = true then 1 else 0) +
              #{x : Fin t.length | P (a :: t)[x.succ.val] = true} := hsplit
        _ = (if P a then 1 else 0) + #{i : Fin t.length | P t[i.val]} := by
            rw [htail]
            cases hPa : P a <;> simp [hPa]
    rw [hsplit', ← ih]
    cases P a <;> simp [add_comm]

theorem evenCount_eq_card_fin {m : ℕ} (p : Nat.Partition m) :
    evenCount p = #{i : Fin (partsList p).length | Even (partsList p)[i.val]} := by
  rw [evenCount_def, ← coe_partsList p, Multiset.filter_coe, Multiset.coe_card]
  simpa using length_filter_eq_card_fin (fun x ↦ decide (Even x)) (partsList p)

/-- Number of parts congruent to `1` modulo `d + 1`: $\mathrm{mod}_d(\lambda)$. -/
def modCount (d : ℕ) {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (p.parts.filter (· ≡ 1 [MOD d + 1])).card

theorem modCount_def (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modCount d p = (p.parts.filter (· ≡ 1 [MOD d + 1])).card := by rfl

/-- Number of parts not congruent to `1` modulo `d + 1`: $\mathrm{mod}'_d(\lambda) =
\ell(\lambda) - \mathrm{mod}_d(\lambda)$. -/
def modComplCount (d : ℕ) {m : ℕ} (p : Nat.Partition m) : ℕ :=
  p.parts.card - modCount d p

theorem modComplCount_def (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modComplCount d p = p.parts.card - modCount d p := by rfl

theorem modCount_add_modComplCount (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modCount d p + modComplCount d p = p.parts.card := by
  rw [modComplCount_def, modCount_def]
  have hle : (p.parts.filter (· ≡ 1 [MOD d + 1])).card ≤ p.parts.card :=
    Multiset.card_le_card (Multiset.filter_le _ _)
  omega

theorem modComplCount_eq_filter (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modComplCount d p = (p.parts.filter (¬ · ≡ 1 [MOD d + 1])).card := by
  have h := congrArg Multiset.card (Multiset.filter_add_not (· ≡ 1 [MOD d + 1]) p.parts)
  rw [Multiset.card_add] at h
  have hadd := modCount_add_modComplCount d p
  rw [modCount_def] at hadd
  omega

theorem modComplCount_eq_card_fin (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    modComplCount d p =
      #{i : Fin (partsList p).length | ¬ ((partsList p)[i.val] ≡ 1 [MOD d + 1])} := by
  rw [modComplCount_eq_filter, ← coe_partsList p, Multiset.filter_coe, Multiset.coe_card]
  simpa using length_filter_eq_card_fin
    (fun x ↦ !decide (x ≡ 1 [MOD d + 1])) (partsList p)

@[simp]
theorem modComplCount_one {m : ℕ} (p : Nat.Partition m) :
    modComplCount 1 p = evenCount p := by
  rw [modComplCount_eq_filter, evenCount_def]
  congr 1
  exact Multiset.filter_congr fun x _ ↦ by simp [Nat.ModEq, Nat.even_iff]

theorem modComplCount_eq_zero_iff {d m : ℕ} {p : Nat.Partition m} :
    modComplCount d p = 0 ↔ ∀ a ∈ p.parts, a ≡ 1 [MOD d + 1] := by
  rw [modComplCount_eq_filter, Multiset.card_eq_zero, Multiset.filter_eq_nil]
  simp

/-- Recursive count of adjacent pairs `a - b < d` in a list. -/
def listDifCount (d : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: t => (if a - b < d then 1 else 0) + listDifCount d (b :: t)

@[simp] theorem listDifCount_nil (d : ℕ) : listDifCount d [] = 0 := by rfl
@[simp] theorem listDifCount_singleton (d a : ℕ) : listDifCount d [a] = 0 := by rfl
@[simp] theorem listDifCount_cons_cons (d a b : ℕ) (t : List ℕ) :
    listDifCount d (a :: b :: t) = (if a - b < d then 1 else 0) + listDifCount d (b :: t) := by
  rfl

theorem listDifCount_eq_card_fin (d : ℕ) (L : List ℕ) :
    listDifCount d L = #{i : Fin (L.length - 1) | L[i.val] - L[i.val + 1] < d} := by
  have h1 : listDifCount d L = listAdjCount (fun a b ↦ decide (a - b < d)) L := by
    induction L with
    | nil => rfl
    | cons a t ih =>
      cases t with
      | nil => rfl
      | cons b s =>
        rw [listDifCount_cons_cons, listAdjCount, ih]
        simp
  rw [h1, listAdjCount_eq_card_fin_aux]
  simp

/-- Number of adjacent differences strictly less than `d`:
$\mathrm{dif}_d(\lambda) = |\{1 \le i < \ell(\lambda) : \lambda_i - \lambda_{i+1} < d\}|$. -/
def difCount (d : ℕ) {m : ℕ} (p : Nat.Partition m) : ℕ :=
  listDifCount d (partsList p)

theorem difCount_def (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    difCount d p = listDifCount d (partsList p) := by rfl

theorem difCount_eq_card_fin (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    difCount d p = #{i : Fin ((partsList p).length - 1) |
      (partsList p)[i.val] - (partsList p)[i.val + 1] < d} := by
  rw [difCount_def, listDifCount_eq_card_fin]

@[simp]
theorem difCount_one {m : ℕ} (p : Nat.Partition m) : difCount 1 p = rep p := by
  rw [difCount_eq_card_fin, rep_eq_card_fin]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hle := antitone_partsList p (by omega : i.val < (partsList p).length)
    (by omega : i.val + 1 < (partsList p).length) (Nat.le_succ _)
  omega

/-- Minimal part-difference at least `d`: every adjacent pair $\lambda_i, \lambda_{i+1}$
($1 \le i < \ell(\lambda)$) satisfies $\lambda_i - \lambda_{i+1} \ge d$ (vacuously true when
$\ell(\lambda) \le 1$). -/
def MinPartDiffGe (d : ℕ) {m : ℕ} (p : Nat.Partition m) : Prop :=
  ∀ i : Fin ((partsList p).length - 1),
    d ≤ (partsList p)[i.val] - (partsList p)[i.val + 1]

theorem minPartDiffGe_iff (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    MinPartDiffGe d p ↔
      ∀ i : Fin ((partsList p).length - 1), d ≤ (partsList p)[i.val] - (partsList p)[i.val + 1] :=
  by rfl

instance instDecidableMinPartDiffGe (d : ℕ) {m : ℕ} (p : Nat.Partition m) :
    Decidable (MinPartDiffGe d p) :=
  decidable_of_iff
    (∀ i : Fin ((partsList p).length - 1), d ≤ (partsList p)[i.val] - (partsList p)[i.val + 1])
    (minPartDiffGe_iff d p).symm

theorem minPartDiffGe_iff_difCount_eq_zero {d m : ℕ} {p : Nat.Partition m} :
    MinPartDiffGe d p ↔ difCount d p = 0 := by
  rw [minPartDiffGe_iff, difCount_eq_card_fin, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp

/-- Value-based statistic $\mathrm{rep}^*(\lambda)$: number of distinct part sizes occurring
at least twice in `p`. -/
def repVal {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).card

theorem repVal_def {m : ℕ} (p : Nat.Partition m) :
    repVal p = (p.parts.toFinset.filter fun a ↦ 2 ≤ p.parts.count a).card := by rfl

/-- Value-based statistic $\mathrm{even}^*(\lambda)$: number of distinct even part sizes
occurring in `p`. -/
def evenVal {m : ℕ} (p : Nat.Partition m) : ℕ :=
  (p.parts.toFinset.filter Even).card

theorem evenVal_def {m : ℕ} (p : Nat.Partition m) :
    evenVal p = (p.parts.toFinset.filter Even).card := by rfl

end Papers.arxiv_2204_02879

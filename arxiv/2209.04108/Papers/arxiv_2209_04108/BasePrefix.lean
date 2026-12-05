module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Michael De Vlieger, Thomas Scheuerle, Rémy Sigrist, N. J. A. Sloane, and Walter Trump,
"The Binary Two-Up Sequence", arXiv:2209.04108 (v1), https://arxiv.org/abs/2209.04108.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2209_04108.Defs
public import Papers.arxiv_2209_04108.MuSeq

/-!
# Computable Exponent-List Mirror, Atom Words, and Base Prefix `a(0)..a(96)`

This module establishes the computable binary-exponent mirror of `binaryTwoUp` (`A354169`), defines
the atom words $S$, $R(k)$, and $S R(1) \cdots R(k)$ from Section 4 of De Vlieger, Scheuerle,
Sigrist, Sloane, and Trump, *The Binary Two-Up Sequence* (`arXiv:2209.04108v1`), and verifies the
initial tables, the base prefix $S R(1) R(2)$ (`a(1)..a(96)`), the base ancestor properties in
$R(2)$, and the explicit atom blocks covering `a(21)..a(97)`.

## Main declarations

* `BinaryTwoUp.binaryTwoUpExps`, `BinaryTwoUp.pairwise_lt_binaryTwoUpExps`,
  `BinaryTwoUp.binaryTwoUp_eq_expListSum_exps`, `BinaryTwoUp.equivBitIndices_binaryTwoUp_eq_exps`,
  `BinaryTwoUp.popcount_binaryTwoUp_eq_length_exps`.
* `BinaryTwoUp.freeBitsAfterList`, `BinaryTwoUp.nextExpVal`, `BinaryTwoUp.stepLogEntriesVal`,
  `BinaryTwoUp.segmentLogCodeVal`, `BinaryTwoUp.isAtomEndBool`, `BinaryTwoUp.isAtomAtBool`,
  `BinaryTwoUp.matchesAtomWordAtBool`.
* `BinaryTwoUp.wordS`, `BinaryTwoUp.wordRHalf`, `BinaryTwoUp.wordR`, `BinaryTwoUp.wordPrefix`,
  `BinaryTwoUp.wordTermLength_wordS`, `BinaryTwoUp.wordTermLength_wordRHalf`,
  `BinaryTwoUp.wordTermLength_wordR`, `BinaryTwoUp.wordTermLength_wordR_eq_muSeq`,
  `BinaryTwoUp.length_wordR`, `BinaryTwoUp.wordTermLength_wordPrefix`,
  `BinaryTwoUp.wordTermLength_wordPrefix_eq_muSeq`, `BinaryTwoUp.wordPrefix_succ`.
* `BinaryTwoUp.binaryTwoUp_initial_19`, `BinaryTwoUp.matchesAtomWord_wordS`,
  `BinaryTwoUp.matchesAtomWord_wordPrefix_one`, `BinaryTwoUp.matchesAtomWord_wordPrefix_two`,
  `BinaryTwoUp.hasAncestorPropertyAt_67`, `BinaryTwoUp.hasAncestorPropertyAt_91`.

## Source correspondence

* Section 2 (`\label{Sec2}`, `\label{Tab18terms}`) — `BinaryTwoUp.binaryTwoUp_initial_19`
* Section 3 (`\label{SecConstruction}`, `\label{SecAtoms}`, `\label{TableT}`–`\label{TableX}`) —
  `BinaryTwoUp.binaryTwoUpExps`, `BinaryTwoUp.freeBitsAfterList`, `BinaryTwoUp.isAtomAt_T_1`,
  `BinaryTwoUp.isAtomAt_U_5`, `BinaryTwoUp.isAtomAt_V_9`, `BinaryTwoUp.isAtomAt_W_15`,
  `BinaryTwoUp.isAtomAt_U_21`, `BinaryTwoUp.isAtomAt_X_25`
* Section 4 (`\label{SecMainTh}`, `\label{MainTh}`, `\label{EqRk}`, `\label{TabTtoTU}`,
  `\label{SecBase}`) — `BinaryTwoUp.wordS`, `BinaryTwoUp.wordRHalf`, `BinaryTwoUp.wordR`,
  `BinaryTwoUp.wordPrefix`, `BinaryTwoUp.matchesAtomWord_TU`, `BinaryTwoUp.matchesAtomWord_wordS`,
  `BinaryTwoUp.matchesAtomWord_wordPrefix_one`, `BinaryTwoUp.matchesAtomWord_wordPrefix_two`,
  `BinaryTwoUp.hasAncestorPropertyAt_67`, `BinaryTwoUp.hasAncestorPropertyAt_91`
* Sections 5–6 (`\label{Sec5}`, `\label{TableNames}`, `\label{SecSpectra}`) —
  `BinaryTwoUp.wordTermLength_wordR_eq_muSeq`, `BinaryTwoUp.wordTermLength_wordPrefix_eq_muSeq`,
  `BinaryTwoUp.terms_atom_U_1`, `BinaryTwoUp.terms_atom_U_2`, `BinaryTwoUp.terms_atom_U_3`,
  `BinaryTwoUp.terms_atom_V_0_0`, `BinaryTwoUp.terms_atom_W_0_0`, `BinaryTwoUp.terms_atoms_XU_4`,
  `BinaryTwoUp.terms_atom_V_1_0`, `BinaryTwoUp.terms_atom_W_1_0`, `BinaryTwoUp.terms_atoms_XU_5`,
  `BinaryTwoUp.binaryTwoUp_29`, `BinaryTwoUp.binaryTwoUp_41`, `BinaryTwoUp.binaryTwoUp_97`
-/

public section

namespace Papers.arxiv_2209_04108.BinaryTwoUp

/-! ### Part 1: Fast computable exponent-list mirror of `binaryTwoUp` -/

private def natMem (x : ℕ) : List ℕ → Bool | [] => false | a :: l => (x == a) || natMem x l
private theorem natMem_eq_true_iff {x : ℕ} : ∀ {l : List ℕ}, natMem x l = true ↔ x ∈ l
  | [] => by simp [natMem]
  | _ :: _ => by simp [natMem, natMem_eq_true_iff]
private def natListEq : List ℕ → List ℕ → Bool
  | [], [] => true | a :: l₁, b :: l₂ => (a == b) && natListEq l₁ l₂ | _, _ => false
private theorem natListEq_eq_true_iff : ∀ {l₁ l₂ : List ℕ}, natListEq l₁ l₂ = true ↔ l₁ = l₂
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [natListEq]
  | _ :: _, _ :: _ => by simp [natListEq, natListEq_eq_true_iff]
private def natListListEq : List (List ℕ) → List (List ℕ) → Bool
  | [], [] => true
  | l₁ :: ls₁, l₂ :: ls₂ => natListEq l₁ l₂ && natListListEq ls₁ ls₂
  | _, _ => false
private theorem natListListEq_eq_true_iff :
    ∀ {ls₁ ls₂ : List (List ℕ)}, natListListEq ls₁ ls₂ = true ↔ ls₁ = ls₂
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [natListListEq]
  | _ :: _, _ :: _ => by simp [natListListEq, natListEq_eq_true_iff, natListListEq_eq_true_iff]
private def expListMem (c : List ℕ) : List (List ℕ) → Bool
  | [] => false | l :: ls => natListEq c l || expListMem c ls
private theorem expListMem_eq_true_iff {c : List ℕ} :
    ∀ {ls : List (List ℕ)}, expListMem c ls = true ↔ c ∈ ls
  | [] => by simp [expListMem]
  | _ :: _ => by simp [expListMem, natListEq_eq_true_iff, expListMem_eq_true_iff]
private def natListLex : List ℕ → List ℕ → Bool
  | [], _ :: _ => true | a :: l₁, b :: l₂ => Nat.blt a b || ((a == b) && natListLex l₁ l₂)
  | _, _ => false
private theorem natListLex_eq_lex : ∀ (l₁ l₂ : List ℕ), natListLex l₁ l₂ = List.lex l₁ l₂
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: l₁, b :: l₂ => by
    have hb : a.blt b = decide (a < b) := Bool.eq_iff_iff.mpr
      ⟨fun h ↦ decide_eq_true (Nat.blt_eq.mp h), fun h ↦ Nat.blt_eq.mpr (of_decide_eq_true h)⟩
    simp only [natListLex, List.lex, hb, natListLex_eq_lex l₁ l₂]

private def insertSorted (a : ℕ) : List ℕ → List ℕ
  | [] => [a]
  | b :: l =>
    if Nat.blt a b then a :: b :: l else if Nat.blt b a then b :: insertSorted a l else b :: l
private theorem mem_insertSorted {a x : ℕ} : ∀ {l : List ℕ}, x ∈ insertSorted a l ↔ x = a ∨ x ∈ l
  | [] => by simp [insertSorted]
  | b :: l => by
    simp only [insertSorted]; split_ifs with hab hba
    · simp only [List.mem_cons]
    · simp only [List.mem_cons, mem_insertSorted]; tauto
    · have hab' : ¬ a < b := by rwa [← Nat.blt_eq]
      have hba' : ¬ b < a := by rwa [← Nat.blt_eq]
      obtain rfl : a = b := by omega
      simp only [List.mem_cons]; tauto
private theorem pairwise_lt_insertSorted {a : ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (insertSorted a l).Pairwise (· < ·)
  | [], _ => List.pairwise_singleton _ _
  | b :: l, hl => by
    obtain ⟨hb, hl'⟩ := List.pairwise_cons.mp hl
    simp only [insertSorted]; split_ifs with hab hba
    · have hab' : a < b := Nat.blt_eq.mp hab
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, hl⟩
      exact (List.mem_cons.mp hx).elim (fun hEq ↦ hEq ▸ hab') fun hxl ↦ hab'.trans (hb x hxl)
    · have hba' : b < a := Nat.blt_eq.mp hba
      refine List.pairwise_cons.mpr ⟨fun x hx ↦ ?_, pairwise_lt_insertSorted hl'⟩
      exact (mem_insertSorted.mp hx).elim (fun hEq ↦ hEq ▸ hba') (hb x)
    · exact hl

private def mergeSorted : List ℕ → List ℕ → List ℕ
  | [], l₂ => l₂ | a :: l₁, l₂ => insertSorted a (mergeSorted l₁ l₂)
private theorem mem_mergeSorted {x : ℕ} :
    ∀ {l₁ l₂ : List ℕ}, x ∈ mergeSorted l₁ l₂ ↔ x ∈ l₁ ∨ x ∈ l₂
  | [], _ => by simp [mergeSorted]
  | _ :: _, _ => by
    simp only [mergeSorted, mem_insertSorted, mem_mergeSorted, List.mem_cons, or_assoc]
private theorem toFinset_mergeSorted (l₁ l₂ : List ℕ) :
    (mergeSorted l₁ l₂).toFinset = l₁.toFinset ∪ l₂.toFinset := by ext x; simp [mem_mergeSorted]
private theorem pairwise_lt_mergeSorted :
    ∀ {l₁ l₂ : List ℕ}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (mergeSorted l₁ l₂).Pairwise (· < ·)
  | [], _, _, h₂ => h₂
  | _ :: _, _, h₁, h₂ =>
    pairwise_lt_insertSorted (pairwise_lt_mergeSorted (List.pairwise_cons.mp h₁).2 h₂)

private def sublistsPure : List ℕ → List (List ℕ)
  | [] => [[]] | a :: l => sublistsPure l ++ (sublistsPure l).map (a :: ·)
private theorem mem_sublistsPure : ∀ {l c : List ℕ}, c ∈ sublistsPure l ↔ c.Sublist l
  | [], _ => by simp [sublistsPure]
  | a :: _, _ => by
    simp only [sublistsPure, List.mem_append, List.mem_map, mem_sublistsPure]
    refine ⟨fun h ↦ h.elim (.cons a) fun ⟨_, hs, hEq⟩ ↦ hEq ▸ .cons_cons a hs, fun h ↦ ?_⟩
    cases h with | cons _ hs => exact Or.inl hs | cons_cons _ hs => exact Or.inr ⟨_, hs, rfl⟩

private def minExpList : List ℕ → List (List ℕ) → List ℕ
  | acc, [] => acc
  | acc, x :: xs => minExpList (if natListLex x.reverse acc.reverse then x else acc) xs
private def minExpList? : List (List ℕ) → Option (List ℕ)
  | [] => none | x :: xs => some (minExpList x xs)
private theorem minExpList_mem :
    ∀ (acc : List ℕ) (xs : List (List ℕ)), minExpList acc xs ∈ acc :: xs
  | _, [] => List.mem_cons_self
  | acc, x :: xs => by
    have hm := minExpList_mem (if natListLex x.reverse acc.reverse then x else acc) xs
    rcases List.mem_cons.mp hm with hEq | htl
    · simp only [minExpList, hEq]; split_ifs <;> simp
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ htl)
private theorem expListSum_minExpList_le :
    ∀ {acc : List ℕ} {xs : List (List ℕ)},
      acc.Pairwise (· < ·) → (∀ y ∈ xs, y.Pairwise (· < ·)) →
      ∀ z ∈ acc :: xs, expListSum (minExpList acc xs) ≤ expListSum z
  | _, [], _, _, _, hz => by rcases List.mem_singleton.mp hz with rfl; exact le_rfl
  | acc, x :: xs, hacc, hxs, z, hz => by
    have hx := hxs x List.mem_cons_self
    let acc' := if natListLex x.reverse acc.reverse then x else acc
    have hacc' : acc'.Pairwise (· < ·) := by dsimp only [acc']; split_ifs <;> assumption
    have hle_acc : expListSum acc' ≤ expListSum acc := by
      dsimp only [acc']; rw [natListLex_eq_lex, ← expListLt_def]; split_ifs with hlt
      · exact le_of_lt ((expListLt_eq_true_iff hx hacc).mp hlt)
      · exact le_rfl
    have hle_x : expListSum acc' ≤ expListSum x := by
      dsimp only [acc']; rw [natListLex_eq_lex, ← expListLt_def]; split_ifs with hlt
      · exact le_rfl
      · exact (expListLt_eq_false_iff hx hacc).mp (Bool.eq_false_iff.mpr hlt)
    have ih := expListSum_minExpList_le hacc' (fun y hy ↦ hxs y (List.mem_cons_of_mem _ hy))
    simp only [minExpList]
    rcases List.mem_cons.mp hz with rfl | hzx
    · exact (ih acc' List.mem_cons_self).trans hle_acc
    · rcases List.mem_cons.mp hzx with rfl | hzxs
      · exact (ih acc' List.mem_cons_self).trans hle_x
      · exact ih z (List.mem_cons_of_mem _ hzxs)

private def newFreeSumCands (seenMulti : List (List ℕ)) (free : List ℕ) : List (List ℕ) :=
  match free with
  | [] | [_] => []
  | _ => (sublistsPure free).filter fun c ↦ Nat.ble 2 c.length && !expListMem c seenMulti
private theorem mem_newFreeSumCands_iff {seenMulti : List (List ℕ)} {free c : List ℕ} :
    c ∈ newFreeSumCands seenMulti free ↔ c.Sublist free ∧ 2 ≤ c.length ∧ c ∉ seenMulti := by
  cases free with
  | nil =>
    simp only [newFreeSumCands, List.not_mem_nil, List.sublist_nil, false_iff, not_and]
    rintro rfl hlen; simp at hlen
  | cons _ tl =>
    cases tl with
    | nil =>
      simp only [newFreeSumCands, List.not_mem_nil, false_iff, not_and]
      intro hsub hlen; have hle := hsub.length_le; simp at hle; omega
    | cons _ _ =>
      simp [newFreeSumCands, mem_sublistsPure, Nat.ble_eq, expListMem_eq_true_iff,
        ← Bool.not_eq_true]
private def evalListK {α : Type} : List ℕ → (List ℕ → α) → α
  | [], k => k []
  | x :: xs, k =>
    if x == 0 then evalListK xs (fun ys ↦ k (0 :: ys)) else evalListK xs (fun ys ↦ k (x :: ys))
@[simp] private theorem evalListK_eq {α : Type} (l : List ℕ) (k : List ℕ → α) :
    evalListK l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [evalListK]; split_ifs with h0
    · obtain rfl : x = 0 := beq_iff_eq.mp h0; exact ih _
    · exact ih _
private inductive ExpsState where
  | mk (cur : List ℕ) (revHist seenMulti : List (List ℕ)) (nextE : ℕ) (free : List ℕ)
  | unreachable
private def ExpsState.cur : ExpsState → List ℕ | .mk c _ _ _ _ => c | .unreachable => []
private def ExpsState.revHist : ExpsState → List (List ℕ) | .mk _ r _ _ _ => r | .unreachable => []
private def ExpsState.seenMulti : ExpsState → List (List ℕ)
  | .mk _ _ m _ _ => m | .unreachable => []
private def ExpsState.nextE : ExpsState → ℕ | .mk _ _ _ e _ => e | .unreachable => 0
private def ExpsState.free : ExpsState → List ℕ | .mk _ _ _ _ f => f | .unreachable => []
@[simp] private theorem ExpsState.cur_mk (c r m e f) : (mk c r m e f).cur = c := rfl
@[simp] private theorem ExpsState.revHist_mk (c r m e f) : (mk c r m e f).revHist = r := rfl
@[simp] private theorem ExpsState.seenMulti_mk (c r m e f) : (mk c r m e f).seenMulti = m := rfl
@[simp] private theorem ExpsState.nextE_mk (c r m e f) : (mk c r m e f).nextE = e := rfl
@[simp] private theorem ExpsState.free_mk (c r m e f) : (mk c r m e f).free = f := rfl
private def expsStep (n : ℕ) : ExpsState → ExpsState
  | .unreachable => .unreachable
  | .mk _ revHist seenMulti nextE free =>
    let m := n + 1
    let (exps, nextE', seenMulti') :=
      match minExpList? (newFreeSumCands seenMulti free) with
      | none => ([nextE], nextE + 1, seenMulti) | some c => (c, nextE, c :: seenMulti)
    evalListK exps fun expsV ↦
      let rem := free.filter fun x ↦ !natMem x expsV
      let free' := if m % 2 == 0 then mergeSorted rem (revHist.getD (n - m / 2) []) else rem
      evalListK free' fun freeV ↦ .mk expsV (expsV :: revHist) seenMulti' nextE' freeV
private def expsState : ℕ → ExpsState
  | 0 => .mk [] [[]] [] 0 [] | n + 1 => expsStep n (expsState n)

private theorem sum_toFinset_two_pow :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∑ b ∈ l.toFinset, 2 ^ b) = expListSum l
  | [], _ => by simp
  | a :: l, hl => by
    obtain ⟨ha, hl'⟩ := List.pairwise_cons.mp hl
    have hnot : a ∉ l.toFinset := fun hm ↦ (ha a (List.mem_toFinset.mp hm)).false
    rw [List.toFinset_cons, Finset.sum_insert hnot, sum_toFinset_two_pow hl', expListSum_cons]

private theorem freeBitsAfter_succ_odd {n : ℕ} (hodd : (n + 1) % 2 = 1) :
    freeBitsAfter (n + 1) =
      freeBitsAfter n \ Finset.equivBitIndices (binaryTwoUp (n + 1)) := by
  ext b
  rw [freeBitsAfter_def, Finset.mem_sdiff, freeBitsAfter_def, Finset.mem_sdiff,
    Finset.mem_sdiff, usedBitsUpTo_succ, Finset.mem_union]
  simp only [mem_blockedBitsBefore, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices, show (n + 1 + 1 + 1) / 2 = (n + 1 + 1) / 2 by omega]
  refine ⟨fun ⟨hbu, hnb⟩ ↦ ?_,
    fun ⟨⟨hbu, hnb⟩, hnb1⟩ ↦ ⟨Or.inl hbu, fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩⟩
  · exact hbu.elim (fun h ↦ ⟨⟨h, fun ⟨k, hklo, hkhi, hbk⟩ ↦ hnb ⟨k, hklo, by omega, hbk⟩⟩,
        fun hb1 ↦ hnb ⟨n + 1, by omega, by omega, hb1⟩⟩)
      fun hb1 ↦ False.elim (hnb ⟨n + 1, by omega, by omega, hb1⟩)
  · exact (eq_or_lt_of_le (Nat.le_of_lt_succ hkhi)).elim (fun hEq ↦ hnb1 (hEq ▸ hbk))
      fun hlt ↦ hnb ⟨k, hklo, hlt, hbk⟩

private theorem freeBitsAfter_succ_even {n : ℕ} (heven : (n + 1) % 2 = 0) :
    freeBitsAfter (n + 1) =
      (freeBitsAfter n \ Finset.equivBitIndices (binaryTwoUp (n + 1))) ∪
        Finset.equivBitIndices (binaryTwoUp ((n + 1) / 2)) := by
  set t := (n + 1) / 2
  ext b
  rw [freeBitsAfter_def, Finset.mem_sdiff, Finset.mem_union, Finset.mem_sdiff,
    freeBitsAfter_def, Finset.mem_sdiff, usedBitsUpTo_succ, Finset.mem_union]
  simp only [mem_blockedBitsBefore, Finset.equivBitIndices_apply, List.mem_toFinset,
    Nat.mem_bitIndices, show (n + 1 + 1 + 1) / 2 = t + 1 by omega,
    show (n + 1 + 1) / 2 = t by omega]
  cases hbt : (binaryTwoUp t).testBit b
  · simp only [Bool.false_eq_true, or_false]
    refine ⟨fun ⟨hbu, hnb⟩ ↦ ?_,
      fun ⟨⟨hbu, hnb⟩, hnb1⟩ ↦ ⟨Or.inl hbu, fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩⟩
    · rcases hbu with hbu | hb1
      · refine ⟨⟨hbu, fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩,
          fun hb1 ↦ hnb ⟨n + 1, by omega, by omega, hb1⟩⟩
        exact (eq_or_lt_of_le hklo).elim
          (fun hEq ↦ Bool.false_ne_true (hbt.symm.trans (hEq ▸ hbk)))
          fun hgt ↦ hnb ⟨k, by omega, by omega, hbk⟩
      · exact False.elim (hnb ⟨n + 1, by omega, by omega, hb1⟩)
    · exact (eq_or_lt_of_le (Nat.le_of_lt_succ hkhi)).elim (fun hEq ↦ hnb1 (hEq ▸ hbk))
        fun hlt ↦ hnb ⟨k, by omega, hlt, hbk⟩
  · simp only [or_true, iff_true]
    refine ⟨Or.inl (mem_usedBitsUpTo.mpr ⟨t, by omega, by omega, hbt⟩),
      fun ⟨k, hklo, hkhi, hbk⟩ ↦ ?_⟩
    have hperp : BinPerp (binaryTwoUp k) (binaryTwoUp t) := binaryTwoUp_perp (by omega) (by omega)
    exact ((binPerp_def _ _ ▸ hperp) b).elim (fun h1 ↦ Bool.false_ne_true (h1.symm.trans hbk))
      fun h2 ↦ Bool.false_ne_true (h2.symm.trans hbt)

private structure ExpsStateInv (n : ℕ) (s : ExpsState) : Prop where
  len_revHist : s.revHist.length = n + 1
  cur_eq : s.cur = s.revHist.getD 0 []
  hist_spec : ∀ k ≤ n, (s.revHist.getD (n - k) []).Pairwise (· < ·) ∧
    expListSum (s.revHist.getD (n - k) []) = binaryTwoUp k
  seenMulti_spec : ∀ c, c ∈ s.seenMulti ↔ 2 ≤ c.length ∧ c ∈ s.revHist
  nextE_eq : s.nextE = nextExp n
  free_pairwise : s.free.Pairwise (· < ·)
  free_toFinset : s.free.toFinset = freeBitsAfter n

private theorem mem_revHist_iff_exists {n : ℕ} {s : ExpsState} (hinv : ExpsStateInv n s)
    {c : List ℕ} : c ∈ s.revHist ↔ ∃ k ≤ n, s.revHist.getD (n - k) [] = c := by
  refine ⟨fun hmem ↦ ?_, fun ⟨k, hkn, hEq⟩ ↦ ?_⟩
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    have hi_le : i ≤ n := by have := hinv.len_revHist; omega
    refine ⟨n - i, by omega, ?_⟩
    rw [show n - (n - i) = i by omega, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some]
  · subst hEq
    have hlt : n - k < s.revHist.length := by rw [hinv.len_revHist]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
    exact List.getElem_mem hlt

private theorem cands_isNewFreeSum {n : ℕ} {s : ExpsState} (hinv : ExpsStateInv n s)
    {c : List ℕ} (hc : c ∈ newFreeSumCands s.seenMulti s.free) :
    c.Pairwise (· < ·) ∧ 2 ≤ c.length ∧ IsNewFreeSum n c.toFinset := by
  obtain ⟨hsub, hlen, hnot_seen⟩ := mem_newFreeSumCands_iff.mp hc
  have hpair : c.Pairwise (· < ·) := hinv.free_pairwise.sublist hsub
  refine ⟨hpair, hlen, isNewFreeSum_iff.mpr ⟨?_, ?_, ?_⟩⟩
  · rw [← Finset.card_pos, List.toFinset_card_of_nodup hpair.nodup]; omega
  · rw [← hinv.free_toFinset]
    exact fun x hx ↦ List.mem_toFinset.mpr (hsub.subset (List.mem_toFinset.mp hx))
  · rw [sum_toFinset_two_pow hpair, Finset.mem_image]
    rintro ⟨k, hk, heq⟩
    have hkn : k ≤ n := Finset.mem_Iic.mp hk
    obtain ⟨hk_pair, hk_sum⟩ := hinv.hist_spec k hkn
    have hc_eq := (expListSum_inj hk_pair hpair).mp (hk_sum.trans heq)
    exact hnot_seen ((hinv.seenMulti_spec c).mpr
      ⟨hlen, (mem_revHist_iff_exists hinv).mpr ⟨k, hkn, hc_eq⟩⟩)

private theorem exists_cand_of_isNewFreeSum {n : ℕ} {s : ExpsState} (hinv : ExpsStateInv n s)
    {S : Finset ℕ} (hS : IsNewFreeSum n S) :
    ∃ c ∈ newFreeSumCands s.seenMulti s.free, expListSum c = ∑ b ∈ S, 2 ^ b := by
  have hcard : 2 ≤ S.card := two_le_card_of_isNewFreeSum hS
  obtain ⟨_, hsub, hnot_img⟩ := isNewFreeSum_iff.mp hS
  rw [← hinv.free_toFinset] at hsub
  let c := s.free.filter (· ∈ S)
  have hc_sub : c.Sublist s.free := List.filter_sublist
  have hc_pair : c.Pairwise (· < ·) := hinv.free_pairwise.sublist hc_sub
  have hc_finset : c.toFinset = S := by
    ext x; simp only [c, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨List.mem_toFinset.mp (hsub hx), hx⟩⟩
  have hc_len : 2 ≤ c.length := by
    have hnodup := List.toFinset_card_of_nodup hc_pair.nodup; rw [hc_finset] at hnodup; omega
  have hc_sum : expListSum c = ∑ b ∈ S, 2 ^ b := by
    rw [← hc_finset, sum_toFinset_two_pow hc_pair]
  refine ⟨c, mem_newFreeSumCands_iff.mpr ⟨hc_sub, hc_len, fun hseen ↦ ?_⟩, hc_sum⟩
  obtain ⟨k, hkn, hk_eq⟩ := (mem_revHist_iff_exists hinv).mp ((hinv.seenMulti_spec c).mp hseen).2
  have hk_sum := (hinv.hist_spec k hkn).2
  rw [hk_eq, hc_sum] at hk_sum
  exact hnot_img (Finset.mem_image.mpr ⟨k, Finset.mem_Iic.mpr hkn, hk_sum.symm⟩)

private theorem expsStateInv_step {n : ℕ} {s : ExpsState} (hinv : ExpsStateInv n s) :
    ExpsStateInv (n + 1) (expsStep n s) := by
  rcases s with ⟨cur₀, revHist, seenMulti, nextE, free⟩ | _
  swap; · exact absurd hinv.len_revHist (by simp [ExpsState.revHist])
  have hlen_rev : revHist.length = n + 1 := hinv.len_revHist
  have hhist : ∀ k ≤ n, (revHist.getD (n - k) []).Pairwise (· < ·) ∧
      expListSum (revHist.getD (n - k) []) = binaryTwoUp k := hinv.hist_spec
  have hseen : ∀ c, c ∈ seenMulti ↔ 2 ≤ c.length ∧ c ∈ revHist := hinv.seenMulti_spec
  have hnextE : nextE = nextExp n := hinv.nextE_eq
  have hfree_pair : free.Pairwise (· < ·) := hinv.free_pairwise
  have hfree_fin : free.toFinset = freeBitsAfter n := hinv.free_toFinset
  let ch := match minExpList? (newFreeSumCands seenMulti free) with
    | none => ([nextE], nextE + 1, seenMulti) | some c => (c, nextE, c :: seenMulti)
  have hch : ch.1.Pairwise (· < ·) ∧ expListSum ch.1 = binaryTwoUp (n + 1) ∧
      ch.2.1 = nextExp (n + 1) ∧ (∀ c, c ∈ ch.2.2 ↔ 2 ≤ c.length ∧ c ∈ ch.1 :: revHist) := by
    dsimp only [ch]
    cases hmin : minExpList? (newFreeSumCands seenMulti free) with
    | none =>
      have hempty : newFreeSumCands seenMulti free = [] := by
        cases hcands : newFreeSumCands seenMulti free <;> simp_all [minExpList?]
      have hall_not : ∀ S, ¬ IsNewFreeSum n S := fun S hS ↦ by
        obtain ⟨c, hc, _⟩ := exists_cand_of_isNewFreeSum hinv hS
        exact List.not_mem_nil (hempty ▸ hc)
      have ha_succ := binaryTwoUp_succ_eq_two_pow_of_forall_not_isNewFreeSum hall_not
      have hpop : (binaryTwoUp (n + 1)).popcount = 1 := by rw [ha_succ, Nat.popcount_two_pow]
      refine ⟨List.pairwise_singleton _ _, ?_,
        by rw [hnextE, nextExp_succ_of_popcount_eq_one hpop], fun c ↦ ?_⟩
      · rw [expListSum_cons, expListSum_nil, add_zero, hnextE, ha_succ]
      · rw [hseen, List.mem_cons]
        refine ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, ?_⟩⟩
        rcases h2 with rfl | hmem
        · simp at h1
        · exact hmem
    | some exps =>
      obtain ⟨x, xs, hxs_eq, rfl⟩ :
          ∃ x xs, newFreeSumCands seenMulti free = x :: xs ∧ minExpList x xs = exps := by
        cases hcands : newFreeSumCands seenMulti free with
        | nil => simp [minExpList?, hcands] at hmin
        | cons x xs =>
          simp only [minExpList?, hcands, Option.some.injEq] at hmin; exact ⟨x, xs, rfl, hmin⟩
      obtain ⟨hpair, hlen, hnew⟩ := cands_isNewFreeSum hinv (hxs_eq ▸ minExpList_mem x xs)
      have hx_pair := (cands_isNewFreeSum hinv (hxs_eq ▸ List.mem_cons_self)).1
      have hxs_pair : ∀ y ∈ xs, y.Pairwise (· < ·) := fun y hy ↦
        (cands_isNewFreeSum hinv (hxs_eq ▸ List.mem_cons_of_mem _ hy)).1
      have ha_succ : binaryTwoUp (n + 1) = ∑ b ∈ (minExpList x xs).toFinset, 2 ^ b := by
        refine binaryTwoUp_succ_eq_of_isNewFreeSum hnew fun T hT ↦ ?_
        obtain ⟨c, hc_mem, hc_sum⟩ := exists_cand_of_isNewFreeSum hinv hT
        rw [sum_toFinset_two_pow hpair, ← hc_sum]
        exact expListSum_minExpList_le hx_pair hxs_pair c (hxs_eq ▸ hc_mem)
      have hsum_eq : expListSum (minExpList x xs) = binaryTwoUp (n + 1) := by
        rw [ha_succ, sum_toFinset_two_pow hpair]
      have hpop : 2 ≤ (binaryTwoUp (n + 1)).popcount := by
        rw [← hsum_eq, popcount_expListSum hpair]; exact hlen
      refine ⟨hpair, hsum_eq, hnextE.trans (nextExp_succ_of_two_le_popcount hpop).symm, fun c ↦ ?_⟩
      simp only [List.mem_cons, hseen]
      exact ⟨fun h ↦ h.elim (fun hEq ↦ ⟨hEq ▸ hlen, Or.inl hEq⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩),
        fun ⟨h1, h2⟩ ↦ h2.elim Or.inl fun hm ↦ Or.inr ⟨h1, hm⟩⟩
  obtain ⟨hexps_pair, hexps_sum, hnextE', hseen'⟩ := hch
  have hstep_eq : expsStep n (.mk cur₀ revHist seenMulti nextE free) =
      .mk ch.1 (ch.1 :: revHist) ch.2.2 ch.2.1
        (if (n + 1) % 2 == 0 then
          mergeSorted (free.filter fun x ↦ !natMem x ch.1) (revHist.getD (n - (n + 1) / 2) [])
        else free.filter fun x ↦ !natMem x ch.1) := by simp [expsStep, ch]
  rw [hstep_eq]
  have hexps_finset : ch.1.toFinset = Finset.equivBitIndices (binaryTwoUp (n + 1)) := by
    rw [← hexps_sum, equivBitIndices_expListSum hexps_pair]
  have hrem_pair : (free.filter fun x ↦ !natMem x ch.1).Pairwise (· < ·) := hfree_pair.filter _
  have hrem_finset :
      (free.filter fun x ↦ !natMem x ch.1).toFinset =
        freeBitsAfter n \ Finset.equivBitIndices (binaryTwoUp (n + 1)) := by
    rw [← hfree_fin, ← hexps_finset]; ext x; simp [natMem_eq_true_iff, ← Bool.not_eq_true]
  refine ⟨by simp [hlen_rev], rfl, fun k hk ↦ ?_, hseen', hnextE', ?_, ?_⟩
  · rcases eq_or_lt_of_le hk with rfl | hlt
    · simp [hexps_pair, hexps_sum]
    · simp only [ExpsState.revHist_mk, show n + 1 - k = (n - k) + 1 by omega, List.getD_cons_succ]
      exact hhist k (by omega)
  · simp only [ExpsState.free_mk]; split_ifs
    · exact pairwise_lt_mergeSorted hrem_pair (hhist _ (by omega)).1
    · exact hrem_pair
  · simp only [ExpsState.free_mk]; split_ifs with heven
    · have heven' : (n + 1) % 2 = 0 := beq_iff_eq.mp heven
      obtain ⟨hhalf_pair, hhalf_sum⟩ := hhist ((n + 1) / 2) (by omega)
      have hhalf_finset :
          (revHist.getD (n - (n + 1) / 2) []).toFinset =
            Finset.equivBitIndices (binaryTwoUp ((n + 1) / 2)) := by
        rw [← hhalf_sum, equivBitIndices_expListSum hhalf_pair]
      rw [toFinset_mergeSorted, hrem_finset, hhalf_finset, freeBitsAfter_succ_even heven']
    · have hne0 : (n + 1) % 2 ≠ 0 := beq_eq_false_iff_ne.mp (Bool.eq_false_iff.mpr heven)
      rw [hrem_finset, freeBitsAfter_succ_odd (by omega)]

private theorem expsState_inv (n : ℕ) : ExpsStateInv n (expsState n) := by
  induction n with
  | zero =>
    refine ⟨rfl, rfl, fun k hk ↦ ?_, fun c ↦ ?_, nextExp_zero.symm, List.Pairwise.nil,
      freeBitsAfter_zero.symm⟩
    · obtain rfl : k = 0 := by omega
      exact ⟨List.Pairwise.nil, expListSum_nil.trans binaryTwoUp_zero.symm⟩
    · simp only [expsState, ExpsState.seenMulti_mk, ExpsState.revHist_mk, List.not_mem_nil,
        List.mem_singleton, false_iff, not_and]
      rintro hlen rfl; simp at hlen
  | succ _ ih => exact expsStateInv_step ih

/-- Computable strictly increasing binary exponent list representing `binaryTwoUp n`. -/
def binaryTwoUpExps (n : ℕ) : List ℕ := (expsState n).cur
@[simp, grind =] theorem binaryTwoUpExps_zero : binaryTwoUpExps 0 = [] := by rfl

/-- For every `n : ℕ`, the exponent list `binaryTwoUpExps n` is strictly increasing. -/
theorem pairwise_lt_binaryTwoUpExps (n : ℕ) : (binaryTwoUpExps n).Pairwise (· < ·) := by
  have hinv := expsState_inv n
  rw [binaryTwoUpExps, hinv.cur_eq, ← Nat.sub_self n]; exact (hinv.hist_spec n le_rfl).1

/-- For every `n : ℕ`, `binaryTwoUp n` equals the sum of powers of `2` over `binaryTwoUpExps n`. -/
theorem binaryTwoUp_eq_expListSum_exps (n : ℕ) :
    binaryTwoUp n = expListSum (binaryTwoUpExps n) := by
  have hinv := expsState_inv n
  rw [binaryTwoUpExps, hinv.cur_eq, ← Nat.sub_self n]; exact (hinv.hist_spec n le_rfl).2.symm

/-- For every `n : ℕ`, `Finset.equivBitIndices (binaryTwoUp n) = (binaryTwoUpExps n).toFinset`. -/
theorem equivBitIndices_binaryTwoUp_eq_exps (n : ℕ) :
    Finset.equivBitIndices (binaryTwoUp n) = (binaryTwoUpExps n).toFinset := by
  rw [binaryTwoUp_eq_expListSum_exps, equivBitIndices_expListSum (pairwise_lt_binaryTwoUpExps n)]

/-- For every `n : ℕ`, `(binaryTwoUp n).popcount = (binaryTwoUpExps n).length`. -/
theorem popcount_binaryTwoUp_eq_length_exps (n : ℕ) :
    (binaryTwoUp n).popcount = (binaryTwoUpExps n).length := by
  rw [binaryTwoUp_eq_expListSum_exps, popcount_expListSum (pairwise_lt_binaryTwoUpExps n)]

/-- Computable strictly increasing list of free `1`-bit exponents available after step `n`. -/
def freeBitsAfterList (n : ℕ) : List ℕ := (expsState n).free
/-- For every `n : ℕ`, `freeBitsAfterList n` is strictly increasing. -/
theorem pairwise_lt_freeBitsAfterList (n : ℕ) : (freeBitsAfterList n).Pairwise (· < ·) :=
  (expsState_inv n).free_pairwise
@[simp, grind =] theorem toFinset_freeBitsAfterList (n : ℕ) :
    (freeBitsAfterList n).toFinset = freeBitsAfter n := (expsState_inv n).free_toFinset

/-- Computable count of distinct `1`-bit exponents used in `binaryTwoUp 1, ..., binaryTwoUp n`. -/
def nextExpVal (n : ℕ) : ℕ := (expsState n).nextE
@[simp, grind =] theorem nextExpVal_eq_nextExp (n : ℕ) : nextExpVal n = nextExp n :=
  (expsState_inv n).nextE_eq

/-- Computable construction-log entries recorded at step `n`. -/
def stepLogEntriesVal (n : ℕ) : List LogEntry :=
  let st := expsState n
  if n % 2 == 0 then [.added st.cur.length, .freed (st.revHist.getD (n - n / 2) []).length]
  else [.added st.cur.length]
@[simp, grind =] theorem stepLogEntriesVal_eq_stepLogEntries (n : ℕ) :
    stepLogEntriesVal n = stepLogEntries n := by
  have hinv := expsState_inv n
  obtain ⟨hhalf_pair, hhalf_sum⟩ := hinv.hist_spec (n / 2) (Nat.div_le_self n 2)
  have hhalf_pop : (binaryTwoUp (n / 2)).popcount =
      ((expsState n).revHist.getD (n - n / 2) []).length := by
    rw [← hhalf_sum, popcount_expListSum hhalf_pair]
  rw [stepLogEntriesVal, stepLogEntries_def, popcount_binaryTwoUp_eq_length_exps,
    binaryTwoUpExps, hhalf_pop]
  by_cases h : n % 2 = 0 <;> simp [h]

/-- Computable construction-log code concatenated over the closed index interval `[s, e]`. -/
def segmentLogCodeVal (s e : ℕ) : List LogEntry :=
  (if Nat.ble s e then List.Ico s (e + 1) else []).flatMap stepLogEntriesVal
@[simp, grind =] theorem segmentLogCodeVal_eq_segmentLogCode (s e : ℕ) :
    segmentLogCodeVal s e = segmentLogCode s e := by
  rw [segmentLogCodeVal, segmentLogCode_def, listIcc_def,
    funext stepLogEntriesVal_eq_stepLogEntries]
  by_cases h : s ≤ e <;> simp [Nat.ble_eq, h]

private theorem expListSum_mem_image_Iic_iff_mem_seenMulti {m : ℕ} {l : List ℕ}
    (hl : l.Pairwise (· < ·)) (hlen : 2 ≤ l.length) :
    expListSum l ∈ (Finset.Iic m).image binaryTwoUp ↔ l ∈ (expsState m).seenMulti := by
  have hinv := expsState_inv m
  rw [hinv.seenMulti_spec, and_iff_right hlen, mem_revHist_iff_exists hinv, Finset.mem_image]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun ⟨k, hkm, hEq⟩ ↦ ⟨k, Finset.mem_Iic.mpr hkm, ?_⟩⟩
  · have hkm : k ≤ m := Finset.mem_Iic.mp hk
    obtain ⟨hk_pair, hk_sum⟩ := hinv.hist_spec k hkm
    exact ⟨k, hkm, (expListSum_inj hk_pair hl).mp (hk_sum.trans heq)⟩
  · exact hEq ▸ (hinv.hist_spec k hkm).2.symm

/-- Computable Boolean decision function for `IsAtomEnd m`. -/
def isAtomEndBool (m : ℕ) : Bool :=
  let st := expsState m
  Nat.ble 1 m && (m % 2 == 0) && (st.free.length == 2) && !expListMem st.free st.seenMulti
@[simp, grind =] theorem isAtomEndBool_eq_true_iff {m : ℕ} :
    isAtomEndBool m = true ↔ IsAtomEnd m := by
  have hinv := expsState_inv m
  have hcard : (freeBitsAfter m).card = (expsState m).free.length := by
    rw [← hinv.free_toFinset, List.toFinset_card_of_nodup hinv.free_pairwise.nodup]
  have hsum : (∑ b ∈ freeBitsAfter m, 2 ^ b) = expListSum (expsState m).free := by
    rw [← hinv.free_toFinset, sum_toFinset_two_pow hinv.free_pairwise]
  rw [isAtomEndBool, isAtomEnd_iff, Nat.even_iff, hcard, hsum]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.ble_eq, beq_iff_eq,
    ← Bool.not_eq_true, expListMem_eq_true_iff, and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hlen ↦ ?_
  exact not_congr
    (expListSum_mem_image_Iic_iff_mem_seenMulti hinv.free_pairwise (by omega)).symm

private def logEntryEq : LogEntry → LogEntry → Bool
  | .added w₁, .added w₂ => w₁ == w₂ | .freed w₁, .freed w₂ => w₁ == w₂ | _, _ => false
private theorem logEntryEq_eq_true_iff {x y : LogEntry} : logEntryEq x y = true ↔ x = y := by
  cases x <;> cases y <;> simp [logEntryEq]
private def logListEq : List LogEntry → List LogEntry → Bool
  | [], [] => true | x :: xs, y :: ys => logEntryEq x y && logListEq xs ys | _, _ => false
private theorem logListEq_eq_true_iff :
    ∀ {l₁ l₂ : List LogEntry}, logListEq l₁ l₂ = true ↔ l₁ = l₂
  | [], [] | [], _ :: _ | _ :: _, [] => by simp [logListEq]
  | _ :: _, _ :: _ => by simp [logListEq, logEntryEq_eq_true_iff, logListEq_eq_true_iff]
private def atomTermLengthVal : AtomType → ℕ
  | .T => 4 | .U => 4 | .V => 6 | .W => 6 | .X => 8
private theorem atomTermLengthVal_eq (α : AtomType) : atomTermLengthVal α = α.termLength := by
  cases α <;> simp [atomTermLengthVal]
private def atomCodeVal : AtomType → List LogEntry
  | .T => [.added 1, .added 1, .freed 1, .added 1, .added 1, .freed 1]
  | .U => [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 1]
  | .V => [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1, .added 2, .added 1, .freed 1]
  | .W => [.added 2, .added 1, .freed 1, .added 1, .added 1, .freed 2, .added 2, .added 1, .freed 1]
  | .X => [.added 2, .added 1, .freed 2, .added 1, .added 1, .freed 1,
      .added 2, .added 1, .freed 2, .added 2, .added 1, .freed 1]
private theorem atomCodeVal_eq (α : AtomType) : atomCodeVal α = α.code := by
  cases α <;> simp [atomCodeVal]

/-- Computable Boolean decision function for `IsAtomAt α s`. -/
def isAtomAtBool (α : AtomType) (s : ℕ) : Bool :=
  let len := atomTermLengthVal α
  Nat.ble 1 s && (s % 2 == 1) &&
    logListEq (segmentLogCodeVal s (s + len - 1)) (atomCodeVal α) &&
    isAtomEndBool (s + len - 1) && (List.Ico s (s + len - 1)).all fun m ↦ !isAtomEndBool m
@[simp, grind =] theorem isAtomAtBool_eq_true_iff {α : AtomType} {s : ℕ} :
    isAtomAtBool α s = true ↔ IsAtomAt α s := by
  rw [isAtomAtBool, isAtomAt_iff, Nat.odd_iff]
  simp only [atomTermLengthVal_eq, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
    Nat.ble_eq, beq_iff_eq, logListEq_eq_true_iff, atomCodeVal_eq,
    segmentLogCodeVal_eq_segmentLogCode, isAtomEndBool_eq_true_iff, List.Ico.mem, Finset.mem_Ico,
    ← Bool.not_eq_true, and_assoc]

/-- Computable Boolean decision function for `MatchesAtomWordAt s W`. -/
def matchesAtomWordAtBool (s : ℕ) : List AtomType → Bool
  | [] => true | α :: W => isAtomAtBool α s && matchesAtomWordAtBool (s + atomTermLengthVal α) W
@[simp, grind =] theorem matchesAtomWordAtBool_eq_true_iff {s : ℕ} {W : List AtomType} :
    matchesAtomWordAtBool s W = true ↔ MatchesAtomWordAt s W := by
  induction W generalizing s with
  | nil => simp [matchesAtomWordAtBool]
  | cons α W ih => simp [matchesAtomWordAtBool, atomTermLengthVal_eq, ih]

/-! ### Part 2: Atom words `wordS`, `wordRHalf`, `wordR`, and `wordPrefix` -/

/-- The initial five-atom word `S = T U V W U` spanning `binaryTwoUp 1` through `binaryTwoUp 24`. -/
def wordS : List AtomType := [.T, .U, .V, .W, .U]
theorem wordS_def : wordS = [.T, .U, .V, .W, .U] := by rfl

/-- Half-block `(V W)^(2^(k - 1) - 1) X U` whose repetition forms `R(k)`. -/
def wordRHalf (k : ℕ) : List AtomType :=
  (List.replicate (2 ^ (k - 1) - 1) [.V, .W]).flatten ++ [.X, .U]
theorem wordRHalf_def (k : ℕ) :
    wordRHalf k = (List.replicate (2 ^ (k - 1) - 1) [.V, .W]).flatten ++ [.X, .U] := by rfl

/-- The `k`-th repeating block `R(k) = (V W)^(2^(k - 1) - 1) X U (V W)^(2^(k - 1) - 1) X U`. -/
def wordR (k : ℕ) : List AtomType := wordRHalf k ++ wordRHalf k
theorem wordR_def (k : ℕ) : wordR k = wordRHalf k ++ wordRHalf k := by rfl

/-- Prefix word `S R(1) R(2) ... R(k)` of the atom decomposition of `binaryTwoUp`. -/
def wordPrefix (k : ℕ) : List AtomType := wordS ++ (listIcc 1 k).flatMap wordR
theorem wordPrefix_def (k : ℕ) : wordPrefix k = wordS ++ (listIcc 1 k).flatMap wordR := by rfl
@[simp] theorem wordPrefix_zero : wordPrefix 0 = wordS := by
  rw [wordPrefix_def, listIcc_eq_nil_of_lt (by omega), List.flatMap_nil, List.append_nil]

/-- Step-append recurrence `wordPrefix (k + 1) = wordPrefix k ++ wordR (k + 1)`. -/
theorem wordPrefix_succ (k : ℕ) : wordPrefix (k + 1) = wordPrefix k ++ wordR (k + 1) := by
  rw [wordPrefix_def, wordPrefix_def, listIcc_append_singleton (by omega), List.flatMap_append,
    List.flatMap_singleton, List.append_assoc]

/-- The initial word `wordS` spans `24` terms of `binaryTwoUp`. -/
@[simp] theorem wordTermLength_wordS : wordTermLength wordS = 24 := by simp [wordS_def]

private theorem wordTermLength_replicate_flatten : ∀ (m : ℕ) (W : List AtomType),
    wordTermLength (List.replicate m W).flatten = m * wordTermLength W
  | 0, _ => by simp
  | m + 1, W => by
    rw [List.replicate_succ, List.flatten_cons, wordTermLength_append,
      wordTermLength_replicate_flatten m W, Nat.succ_mul, add_comm]
private theorem length_replicate_flatten :
    ∀ (m : ℕ) (W : List AtomType), (List.replicate m W).flatten.length = m * W.length
  | 0, _ => by simp
  | m + 1, W => by
    rw [List.replicate_succ, List.flatten_cons, List.length_append,
      length_replicate_flatten m W, Nat.succ_mul, add_comm]

/-- For `1 ≤ k`, `wordRHalf k` spans `12 * 2 ^ (k - 1)` sequence terms. -/
theorem wordTermLength_wordRHalf {k : ℕ} (hk : 1 ≤ k) :
    wordTermLength (wordRHalf k) = 12 * 2 ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [wordRHalf_def, Nat.add_sub_cancel, wordTermLength_append, wordTermLength_replicate_flatten]
  have hvw : wordTermLength [.V, .W] = 12 := by simp
  have hxu : wordTermLength [.X, .U] = 12 := by simp
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [hvw, hxu]; omega

/-- For `1 ≤ k`, `wordR k` spans `12 * 2 ^ k` sequence terms. -/
theorem wordTermLength_wordR {k : ℕ} (hk : 1 ≤ k) : wordTermLength (wordR k) = 12 * 2 ^ k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [wordR_def, wordTermLength_append, wordTermLength_wordRHalf (by omega), Nat.add_sub_cancel,
    pow_succ]; omega

/-- For `1 ≤ k`, `wordTermLength (wordR k) = 12 * muSeq (2 * k)`. -/
theorem wordTermLength_wordR_eq_muSeq {k : ℕ} (hk : 1 ≤ k) :
    wordTermLength (wordR k) = 12 * muSeq (2 * k) := by
  rw [wordTermLength_wordR hk, muSeq_two_mul hk]

/-- For `1 ≤ k`, the atom word `wordR k` consists of `2 ^ (k + 1)` atoms. -/
theorem length_wordR {k : ℕ} (hk : 1 ≤ k) : (wordR k).length = 2 ^ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  rw [wordR_def, List.length_append, wordRHalf_def, List.length_append, length_replicate_flatten,
    Nat.add_sub_cancel]
  simp only [List.length_cons, List.length_nil]
  rw [pow_succ (2 : ℕ) (m + 1), pow_succ (2 : ℕ) m]; omega

private theorem wordTermLength_wordPrefix_succ_aux :
    ∀ m : ℕ, wordTermLength (wordPrefix (m + 1)) = 12 * 2 ^ (m + 2)
  | 0 => by
    rw [wordPrefix_succ 0, wordPrefix_zero, wordTermLength_append, wordTermLength_wordS,
      wordTermLength_wordR (by omega)]; norm_num
  | m + 1 => by
    rw [wordPrefix_succ (m + 1), wordTermLength_append, wordTermLength_wordPrefix_succ_aux m,
      wordTermLength_wordR (by omega), pow_succ (2 : ℕ) (m + 2)]; ring

/-- For `1 ≤ k`, `wordPrefix k` spans `12 * 2 ^ (k + 1)` sequence terms. -/
theorem wordTermLength_wordPrefix {k : ℕ} (hk : 1 ≤ k) :
    wordTermLength (wordPrefix k) = 12 * 2 ^ (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk; exact wordTermLength_wordPrefix_succ_aux m

/-- For `1 ≤ k`, `wordTermLength (wordPrefix k) = 12 * muSeq (2 * k + 2)`. -/
theorem wordTermLength_wordPrefix_eq_muSeq {k : ℕ} (hk : 1 ≤ k) :
    wordTermLength (wordPrefix k) = 12 * muSeq (2 * k + 2) := by
  rw [wordTermLength_wordPrefix hk, show 2 * k + 2 = 2 * (k + 1) by omega, muSeq_two_mul (by omega)]

/-! ### Part 3: Concrete tables, base prefix `S R(1) R(2)`, and base ancestor properties -/

private def expsRev97 : List (List ℕ) :=
  [[32, 33], [65], [64], [63], [15, 31], [62], [6, 7], [61], [3, 30], [60], [59], [58],
    [14, 29], [57], [2, 28], [56], [55], [54], [13, 27], [53], [12, 26], [52], [51], [50],
    [24, 25], [49], [48], [47], [11, 23], [46], [4, 5], [45], [1, 22], [44], [43], [42],
    [10, 21], [41], [0, 20], [40], [39], [38], [9, 19], [37], [8, 18], [36], [35], [34],
    [16, 17], [33], [32], [31], [7, 15], [30], [3, 6], [29], [2, 14], [28], [27], [26],
    [12, 13], [25], [24], [23], [5, 11], [22], [1, 4], [21], [0, 10], [20], [19], [18], [8, 9],
    [17], [16], [15], [3, 7], [14], [2, 6], [13], [12], [11], [1, 5], [10], [0, 4], [9], [8],
    [7], [2, 3], [6], [5], [4], [0, 1], [3], [2], [1], [0], []]

private theorem expsRev97_eq : (expsState 97).revHist = expsRev97 :=
  natListListEq_eq_true_iff.mp (by decide)
private theorem binaryTwoUp_eq_rev97 {n : ℕ} (hn : n ≤ 97) :
    binaryTwoUp n = expListSum (expsRev97.getD (97 - n) []) := by
  rw [← ((expsState_inv 97).hist_spec n hn).2, expsRev97_eq]
private theorem term_pow {n e : ℕ} (hn : n ≤ 97 := by omega)
    (h : expsRev97.getD (97 - n) [] = [e] := by rfl) : binaryTwoUp n = 2 ^ e := by
  rw [binaryTwoUp_eq_rev97 hn, h, expListSum_cons, expListSum_nil, add_zero]
private theorem term_pair {n e f : ℕ} (hn : n ≤ 97 := by omega)
    (h : expsRev97.getD (97 - n) [] = [e, f] := by rfl) : binaryTwoUp n = twoPowPair e f := by
  rw [binaryTwoUp_eq_rev97 hn, h, expListSum_pair]
private theorem term_val {n v : ℕ} (l : List ℕ) (hn : n ≤ 97 := by omega)
    (hl : expsRev97.getD (97 - n) [] = l := by rfl) (hv : expListSum l = v := by simp) :
    binaryTwoUp n = v := by rw [binaryTwoUp_eq_rev97 hn, hl, hv]
private theorem free_pair {n a b : ℕ} (h : natListEq (freeBitsAfterList n) [a, b] = true) :
    freeBitsAfter n = {a, b} := by
  rw [← toFinset_freeBitsAfterList, natListEq_eq_true_iff.mp h]; simp
private theorem atomEnd_of_atomAt {α : AtomType} {s m : ℕ} (h : IsAtomAt α s)
    (hm : s + α.termLength - 1 = m := by simp) : IsAtomEnd m := hm ▸ (isAtomAt_iff.mp h).2.2.2.1
private theorem pair_notMem_image_Iic {m e f : ℕ} (hef : e < f)
    (h : expListMem [e, f] (expsState m).seenMulti = false) :
    2 ^ e + 2 ^ f ∉ (Finset.Iic m).image binaryTwoUp := by
  rw [← twoPowPair_def, ← expListSum_pair,
    expListSum_mem_image_Iic_iff_mem_seenMulti (by simp [hef]) (by simp), ← expListMem_eq_true_iff]
  exact h ▸ Bool.false_ne_true

/-- Initial `19` values `binaryTwoUp 0` through `binaryTwoUp 18`:
`0, 1, 2, 4, 8, 3, 16, 32, 64, 12, 128, 256, 512, 17, 1024, 34, 2048, 4096, 8192`. -/
theorem binaryTwoUp_initial_19 :
    binaryTwoUp 0 = 0 ∧ binaryTwoUp 1 = 1 ∧ binaryTwoUp 2 = 2 ∧ binaryTwoUp 3 = 4 ∧
      binaryTwoUp 4 = 8 ∧ binaryTwoUp 5 = 3 ∧ binaryTwoUp 6 = 16 ∧ binaryTwoUp 7 = 32 ∧
      binaryTwoUp 8 = 64 ∧ binaryTwoUp 9 = 12 ∧ binaryTwoUp 10 = 128 ∧ binaryTwoUp 11 = 256 ∧
      binaryTwoUp 12 = 512 ∧ binaryTwoUp 13 = 17 ∧ binaryTwoUp 14 = 1024 ∧ binaryTwoUp 15 = 34 ∧
      binaryTwoUp 16 = 2048 ∧ binaryTwoUp 17 = 4096 ∧ binaryTwoUp 18 = 8192 :=
  ⟨binaryTwoUp_zero, binaryTwoUp_one, binaryTwoUp_two,
    term_val [2], term_val [3], term_val [0, 1], term_val [4], term_val [5], term_val [6],
    term_val [2, 3], term_val [7], term_val [8], term_val [9], term_val [0, 4], term_val [10],
    term_val [1, 5], term_val [11], term_val [12], term_val [13]⟩

private theorem matchesAtomWordAt_prefix_two_raw :
    MatchesAtomWordAt 1 [.T, .U, .V, .W, .U, .X, .U, .X, .U, .V, .W, .X, .U, .V, .W, .X, .U] :=
  matchesAtomWordAtBool_eq_true_iff.mp (by decide)

/-- The sequence begins with `wordPrefix 2` (`S R(1) R(2)`, `a(1)..a(96)`). -/
theorem matchesAtomWord_wordPrefix_two : MatchesAtomWord (wordPrefix 2) := by
  have hw : wordPrefix 2 =
      [.T, .U, .V, .W, .U, .X, .U, .X, .U, .V, .W, .X, .U, .V, .W, .X, .U] := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, wordPrefix_succ, show (1 : ℕ) = 0 + 1 from rfl,
      wordPrefix_succ, wordPrefix_zero]; rfl
  rw [matchesAtomWord_def, hw]; exact matchesAtomWordAt_prefix_two_raw

/-- The sequence begins with `wordPrefix 1` (`S R(1) = T U V W U X U X U`, `a(1)..a(48)`). -/
theorem matchesAtomWord_wordPrefix_one : MatchesAtomWord (wordPrefix 1) := by
  have h := matchesAtomWord_wordPrefix_two
  rw [matchesAtomWord_def, show (2 : ℕ) = 1 + 1 from rfl, wordPrefix_succ,
    matchesAtomWordAt_append] at h; exact matchesAtomWord_def _ ▸ h.1

/-- The sequence begins with the five-atom word `S = T U V W U` (`a(1)..a(24)`). -/
theorem matchesAtomWord_wordS : MatchesAtomWord wordS := by
  have h := matchesAtomWord_wordPrefix_one
  rw [matchesAtomWord_def, show (1 : ℕ) = 0 + 1 from rfl, wordPrefix_succ, wordPrefix_zero,
    matchesAtomWordAt_append] at h; exact matchesAtomWord_def _ ▸ h.1

/-- The sequence begins with the two-atom prefix `T U` (`binaryTwoUp 1` through `binaryTwoUp 8`). -/
theorem matchesAtomWord_TU : MatchesAtomWord [.T, .U] := by
  have h := matchesAtomWord_wordS
  rw [matchesAtomWord_def, show wordS = [.T, .U] ++ [.V, .W, .U] from rfl,
    matchesAtomWordAt_append] at h; exact matchesAtomWord_def _ ▸ h.1

private theorem pfx2 :
    IsAtomAt .T 1 ∧ IsAtomAt .U 5 ∧ IsAtomAt .V 9 ∧ IsAtomAt .W 15 ∧ IsAtomAt .U 21 ∧
      IsAtomAt .X 25 ∧ IsAtomAt .U 33 ∧ IsAtomAt .X 37 ∧ IsAtomAt .U 45 ∧
      IsAtomAt .V 49 ∧ IsAtomAt .W 55 ∧ IsAtomAt .X 61 ∧ IsAtomAt .U 69 ∧
      IsAtomAt .V 73 ∧ IsAtomAt .W 79 ∧ IsAtomAt .X 85 ∧ IsAtomAt .U 93 := by
  simpa only [matchesAtomWordAt_cons, matchesAtomWordAt_nil, AtomType.termLength_T,
    AtomType.termLength_U, AtomType.termLength_V, AtomType.termLength_W, AtomType.termLength_X,
    and_true] using matchesAtomWordAt_prefix_two_raw

/-- The unique `T` atom spans `binaryTwoUp 1` through `binaryTwoUp 4`. -/
theorem isAtomAt_T_1 : IsAtomAt .T 1 := pfx2.1
/-- The initial `U` atom `U(0)` spans `binaryTwoUp 5` through `binaryTwoUp 8`. -/
theorem isAtomAt_U_5 : IsAtomAt .U 5 := pfx2.2.1
/-- The initial `V` atom `V(-1)` spans `binaryTwoUp 9` through `binaryTwoUp 14`. -/
theorem isAtomAt_V_9 : IsAtomAt .V 9 := pfx2.2.2.1
/-- The initial `W` atom `W(-1)` spans `binaryTwoUp 15` through `binaryTwoUp 20`. -/
theorem isAtomAt_W_15 : IsAtomAt .W 15 := pfx2.2.2.2.1
/-- The atom `U(1)` spans `binaryTwoUp 21` through `binaryTwoUp 24`. -/
theorem isAtomAt_U_21 : IsAtomAt .U 21 := pfx2.2.2.2.2.1
/-- The atom `X(2)` spans `binaryTwoUp 25` through `binaryTwoUp 32`. -/
theorem isAtomAt_X_25 : IsAtomAt .X 25 := pfx2.2.2.2.2.2.1

/-- Free-bit set `{8, 9}` at the end of `S` (`n = 24`). -/
theorem freeBitsAfter_24 : freeBitsAfter 24 = {8, 9} := free_pair (by decide)
/-- Atom-end property at the end of `S` (`n = 24`). -/
theorem isAtomEnd_24 : IsAtomEnd 24 := atomEnd_of_atomAt isAtomAt_U_21 (by simp)
/-- Next unused bit exponent `18` after `S` (`n = 24`). -/
theorem nextExp_24 : nextExp 24 = 18 := (nextExpVal_eq_nextExp 24).symm.trans (by decide)
/-- Free-bit set `{16, 17}` at the end of `S R(1)` (`n = 48`). -/
theorem freeBitsAfter_48 : freeBitsAfter 48 = {16, 17} := free_pair (by decide)
/-- Atom-end property at the end of `S R(1)` (`n = 48`). -/
theorem isAtomEnd_48 : IsAtomEnd 48 := atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.1 (by simp)
/-- Next unused bit exponent `34` after `S R(1)` (`n = 48`). -/
theorem nextExp_48 : nextExp 48 = 34 := (nextExpVal_eq_nextExp 48).symm.trans (by decide)
/-- Free-bit set `{24, 25}` at the end of `X(4) U(4)` (`n = 72`). -/
theorem freeBitsAfter_72 : freeBitsAfter 72 = {24, 25} := free_pair (by decide)
/-- Atom-end property at the end of `X(4) U(4)` (`n = 72`). -/
theorem isAtomEnd_72 : IsAtomEnd 72 := atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.2.1
/-- Next unused bit exponent `50` after `X(4) U(4)` (`n = 72`). -/
theorem nextExp_72 : nextExp 72 = 50 := (nextExpVal_eq_nextExp 72).symm.trans (by decide)
/-- Free-bit set `{32, 33}` at the end of `S R(1) R(2)` (`n = 96`). -/
theorem freeBitsAfter_96 : freeBitsAfter 96 = {32, 33} := free_pair (by decide)
/-- Atom-end property at the end of `S R(1) R(2)` (`n = 96`). -/
theorem isAtomEnd_96 : IsAtomEnd 96 := atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
/-- Next unused bit exponent `66` after `S R(1) R(2)` (`n = 96`). -/
theorem nextExp_96 : nextExp 96 = 66 := (nextExpVal_eq_nextExp 96).symm.trans (by decide)

/-! ### Explicit atom blocks across `a(21)..a(97)` and base ancestor properties -/

/-- Explicit terms and boundary invariants of `U(1)` (`n = 21..24`). -/
theorem terms_atom_U_1 :
    IsAtomAt .U 21 ∧ binaryTwoUp 21 = twoPowPair 3 7 ∧ binaryTwoUp 22 = 2 ^ 15 ∧
      binaryTwoUp 23 = 2 ^ 16 ∧ binaryTwoUp 24 = 2 ^ 17 ∧ freeBitsAfter 24 = {8, 9} ∧
      IsAtomEnd 24 ∧ nextExp 24 = 18 :=
  ⟨isAtomAt_U_21, term_pair, term_pow, term_pow, term_pow, freeBitsAfter_24, isAtomEnd_24,
    nextExp_24⟩
/-- Fifth term `binaryTwoUp 29 = twoPowPair 0 10` of `X(2)` referenced by `W(0, 0)`. -/
theorem binaryTwoUp_29 : binaryTwoUp 29 = twoPowPair 0 10 := term_pair
/-- Explicit terms and boundary invariants of `U(2)` (`n = 33..36`). -/
theorem terms_atom_U_2 :
    IsAtomAt .U 33 ∧ binaryTwoUp 33 = twoPowPair 5 11 ∧ binaryTwoUp 34 = 2 ^ 23 ∧
      binaryTwoUp 35 = 2 ^ 24 ∧ binaryTwoUp 36 = 2 ^ 25 ∧ freeBitsAfter 36 = {12, 13} ∧
      IsAtomEnd 36 ∧ nextExp 36 = 26 :=
  ⟨pfx2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, free_pair (by decide),
    atomEnd_of_atomAt pfx2.2.2.2.2.2.2.1, (nextExpVal_eq_nextExp 36).symm.trans (by decide)⟩
/-- Fifth term `binaryTwoUp 41 = twoPowPair 2 14` of `X(3)` referenced by `W(1, 0)`. -/
theorem binaryTwoUp_41 : binaryTwoUp 41 = twoPowPair 2 14 := term_pair
/-- Explicit terms and boundary invariants of `U(3)` (`n = 45..48`). -/
theorem terms_atom_U_3 :
    IsAtomAt .U 45 ∧ binaryTwoUp 45 = twoPowPair 7 15 ∧ binaryTwoUp 46 = 2 ^ 31 ∧
      binaryTwoUp 47 = 2 ^ 32 ∧ binaryTwoUp 48 = 2 ^ 33 ∧ freeBitsAfter 48 = {16, 17} ∧
      IsAtomEnd 48 ∧ nextExp 48 = 34 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, freeBitsAfter_48, isAtomEnd_48,
    nextExp_48⟩
/-- Explicit terms and boundary invariants of `V(0, 0)` (`n = 49..54`). -/
theorem terms_atom_V_0_0 :
    IsAtomAt .V 49 ∧ binaryTwoUp 49 = twoPowPair 16 17 ∧ binaryTwoUp 50 = 2 ^ 34 ∧
      binaryTwoUp 51 = 2 ^ 35 ∧ binaryTwoUp 52 = 2 ^ 36 ∧ binaryTwoUp 53 = twoPowPair 8 18 ∧
      binaryTwoUp 54 = 2 ^ 37 ∧ freeBitsAfter 54 = {9, 19} ∧ IsAtomEnd 54 ∧ nextExp 54 = 38 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, term_pair, term_pow,
    free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 54).symm.trans (by decide)⟩
/-- Explicit terms and boundary invariants of `W(0, 0)` (`n = 55..60`). -/
theorem terms_atom_W_0_0 :
    IsAtomAt .W 55 ∧ binaryTwoUp 55 = twoPowPair 9 19 ∧ binaryTwoUp 56 = 2 ^ 38 ∧
      binaryTwoUp 57 = 2 ^ 39 ∧ binaryTwoUp 58 = 2 ^ 40 ∧ binaryTwoUp 59 = twoPowPair 0 20 ∧
      binaryTwoUp 60 = 2 ^ 41 ∧ freeBitsAfter 60 = {10, 21} ∧ IsAtomEnd 60 ∧ nextExp 60 = 42 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, term_pair, term_pow,
    free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 60).symm.trans (by decide)⟩
/-- Explicit terms and boundary invariants of `X(4) U(4)` in `R(2)` (`n = 61..72`). -/
theorem terms_atoms_XU_4 :
    IsAtomAt .X 61 ∧ IsAtomAt .U 69 ∧ binaryTwoUp 61 = twoPowPair 10 21 ∧ binaryTwoUp 62 = 2 ^ 42 ∧
      binaryTwoUp 63 = 2 ^ 43 ∧ binaryTwoUp 64 = 2 ^ 44 ∧ binaryTwoUp 65 = twoPowPair 1 22 ∧
      binaryTwoUp 66 = 2 ^ 45 ∧ binaryTwoUp 67 = twoPowPair 4 5 ∧ binaryTwoUp 68 = 2 ^ 46 ∧
      freeBitsAfter 68 = {11, 23} ∧ IsAtomEnd 68 ∧ nextExp 68 = 47 ∧
      binaryTwoUp 69 = twoPowPair 11 23 ∧ binaryTwoUp 70 = 2 ^ 47 ∧ binaryTwoUp 71 = 2 ^ 48 ∧
      binaryTwoUp 72 = 2 ^ 49 ∧ freeBitsAfter 72 = {24, 25} ∧ IsAtomEnd 72 ∧ nextExp 72 = 50 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.2.2.1, pfx2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    term_pair, term_pow, term_pow, term_pow, term_pair, term_pow, term_pair, term_pow,
    free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 68).symm.trans (by decide),
    term_pair, term_pow, term_pow, term_pow, freeBitsAfter_72, isAtomEnd_72, nextExp_72⟩
/-- Explicit terms and boundary invariants of `V(1, 0)` (`n = 73..78`). -/
theorem terms_atom_V_1_0 :
    IsAtomAt .V 73 ∧ binaryTwoUp 73 = twoPowPair 24 25 ∧ binaryTwoUp 74 = 2 ^ 50 ∧
      binaryTwoUp 75 = 2 ^ 51 ∧ binaryTwoUp 76 = 2 ^ 52 ∧ binaryTwoUp 77 = twoPowPair 12 26 ∧
      binaryTwoUp 78 = 2 ^ 53 ∧ freeBitsAfter 78 = {13, 27} ∧ IsAtomEnd 78 ∧ nextExp 78 = 54 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, term_pair, term_pow,
    free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 78).symm.trans (by decide)⟩
/-- Explicit terms and boundary invariants of `W(1, 0)` (`n = 79..84`). -/
theorem terms_atom_W_1_0 :
    IsAtomAt .W 79 ∧ binaryTwoUp 79 = twoPowPair 13 27 ∧ binaryTwoUp 80 = 2 ^ 54 ∧
      binaryTwoUp 81 = 2 ^ 55 ∧ binaryTwoUp 82 = 2 ^ 56 ∧ binaryTwoUp 83 = twoPowPair 2 28 ∧
      binaryTwoUp 84 = 2 ^ 57 ∧ freeBitsAfter 84 = {14, 29} ∧ IsAtomEnd 84 ∧ nextExp 84 = 58 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, term_pair, term_pow, term_pow, term_pow, term_pair,
    term_pow, free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 84).symm.trans (by decide)⟩
/-- Explicit terms and boundary invariants of `X(5) U(5)` in `R(2)` (`n = 85..96`). -/
theorem terms_atoms_XU_5 :
    IsAtomAt .X 85 ∧ IsAtomAt .U 93 ∧ binaryTwoUp 85 = twoPowPair 14 29 ∧ binaryTwoUp 86 = 2 ^ 58 ∧
      binaryTwoUp 87 = 2 ^ 59 ∧ binaryTwoUp 88 = 2 ^ 60 ∧ binaryTwoUp 89 = twoPowPair 3 30 ∧
      binaryTwoUp 90 = 2 ^ 61 ∧ binaryTwoUp 91 = twoPowPair 6 7 ∧ binaryTwoUp 92 = 2 ^ 62 ∧
      freeBitsAfter 92 = {15, 31} ∧ IsAtomEnd 92 ∧ nextExp 92 = 63 ∧
      binaryTwoUp 93 = twoPowPair 15 31 ∧ binaryTwoUp 94 = 2 ^ 63 ∧ binaryTwoUp 95 = 2 ^ 64 ∧
      binaryTwoUp 96 = 2 ^ 65 ∧ freeBitsAfter 96 = {32, 33} ∧ IsAtomEnd 96 ∧ nextExp 96 = 66 :=
  ⟨pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    term_pair, term_pow, term_pow, term_pow, term_pair, term_pow, term_pair, term_pow,
    free_pair (by decide), atomEnd_of_atomAt pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by simp),
    (nextExpVal_eq_nextExp 92).symm.trans (by decide),
    term_pair, term_pow, term_pow, term_pow, freeBitsAfter_96, isAtomEnd_96, nextExp_96⟩
/-- Opening term `binaryTwoUp 97 = twoPowPair 32 33` of `R(3)` immediately after `U(5)`. -/
theorem binaryTwoUp_97 : binaryTwoUp 97 = twoPowPair 32 33 := term_pair

private theorem hasAncestorPropertyAt_of_witness (p t u v w y m : ℕ)
    (hx : IsAtomAt .X (p - 6)) (hu : IsAtomAt .U (p + 2)) (hp : 7 ≤ p)
    (htu : t < u) (hvw : v < w) (huw : u < w) (hmp : m < p)
    (h0 : binaryTwoUp p = twoPowPair t u) (h1 : binaryTwoUp (p + 1) = 2 ^ y)
    (h2 : binaryTwoUp (p + 2) = twoPowPair v w) (h3 : binaryTwoUp (p + 3) = 2 ^ (y + 1))
    (h4 : binaryTwoUp (p + 4) = 2 ^ (y + 2)) (h5 : binaryTwoUp (p + 5) = 2 ^ (y + 3))
    (hm : binaryTwoUp m = twoPowPair u v)
    (hnot : expListMem [u, w] (expsState (p + 5)).seenMulti = false) : HasAncestorPropertyAt p :=
  hasAncestorPropertyAt_iff.mpr ⟨hx, hu, hp, t, u, v, w, y, m, htu, hvw, huw, hmp,
    twoPowPair_def t u ▸ h0, h1, twoPowPair_def v w ▸ h2, h3, h4, h5, twoPowPair_def u v ▸ hm,
    pair_notMem_image_Iic huw hnot⟩

/-- The ancestor property holds at `p = 67` in `X(4) U(4)` (`binaryTwoUp 33 = 2 ^ 5 + 2 ^ 11`). -/
theorem hasAncestorPropertyAt_67 : HasAncestorPropertyAt 67 :=
  hasAncestorPropertyAt_of_witness 67 4 5 11 23 46 33 pfx2.2.2.2.2.2.2.2.2.2.2.2.1
    pfx2.2.2.2.2.2.2.2.2.2.2.2.2.1 (by omega) (by omega) (by omega) (by omega) (by omega)
    term_pair term_pow term_pair term_pow term_pow term_pow term_pair (by decide)

/-- The ancestor property holds at `p = 91` in `X(5) U(5)` (`binaryTwoUp 45 = 2 ^ 7 + 2 ^ 15`). -/
theorem hasAncestorPropertyAt_91 : HasAncestorPropertyAt 91 :=
  hasAncestorPropertyAt_of_witness 91 6 7 15 31 62 45 pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    pfx2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 (by omega) (by omega) (by omega) (by omega) (by omega)
    term_pair term_pow term_pair term_pow term_pow term_pow term_pair (by decide)

end Papers.arxiv_2209_04108.BinaryTwoUp

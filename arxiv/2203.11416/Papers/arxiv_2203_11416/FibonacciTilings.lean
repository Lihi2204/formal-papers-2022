module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Brody Lynch, Yihan Qin, "Statistics on
   Almost-Fibonacci Pattern-Avoiding Permutations", arXiv:2203.11416 (v1),
   https://arxiv.org/abs/2203.11416. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_11416.FibonacciPerms
public import PaperLib.Combinatorics.BoardTiling.Counting

/-!
# Goyt--Mathisen Tiling Bijection and Fibonacci Inversion Distribution (`arXiv:2203.11416`)

Recursive Goyt--Mathisen bijection `Φ` (`fibToBoardWordEquiv`, `fibToBoardTilingEquiv`) between
Fibonacci permutations `avFib n` and `{1, 2}`-board words / `Finpartition.boardTilings` of `[n]`,
its interaction with direct sums and the all-monomino word, concrete examples
`Φ(1324576) = [1, 2, 1, 1, 2]` and `Φ⁻¹([2, 1, 2, 1, 1]) = 2135467`, and the inversion-number
distribution `#{ω ∈ avFib n | invCount ω = k} = (n - k).choose k`, proved under standard Lean
axioms.

## Main declarations

- **Goyt--Mathisen word & tiling bijections**: `fibToBoardWordEquiv`, `fibToBoardTilingEquiv`,
  `fibToBoardWordEquiv_zero`, `fibToBoardWordEquiv_one`, `fibToBoardWordEquiv_add_two`,
  `fibToBoardWordEquiv_symm_cons_one`, `fibToBoardWordEquiv_symm_cons_two`,
  `fibToBoardWordEquiv_permDirectSum_one_left`, `fibToBoardWordEquiv_permDirectSum_revPerm_left`,
  `fibToBoardWordEquiv_one_perm`, `count_two_fibToBoardWordEquiv`, `eq_replicate_one_iff_count_two`.
- **Concrete examples**: `fibToBoardWordEquiv_example_1324576`,
  `fibToBoardWordEquiv_symm_example_2135467`.
- **Fibonacci inversion distribution**: `card_avFib_invCount`.

## Source correspondence

Corresponds to Sections 2 and 3 of `main.tex`:
- Section 2 (Enumeration, Goyt--Mathisen bijection `Φ` and examples): `fibToBoardWordEquiv`,
  `fibToBoardTilingEquiv`, `fibToBoardWordEquiv_example_1324576`,
  `fibToBoardWordEquiv_symm_example_2135467`.
- Section 3 (Enumeration By Statistics, `\label{FibInv}`): `count_two_fibToBoardWordEquiv`,
  `card_avFib_invCount`.
-/

public section

namespace Papers.arxiv_2203_11416

open Equiv (Perm)
open Equiv.Perm PatternPerm Finpartition Finset

/-! ### 1. Goyt--Mathisen word and tiling bijections -/

section GoytMathisenBijection

private lemma boardWords_one_two_one : boardWords ({1, 2} : Set ℕ) 1 = {[1]} := by
  ext w; simp only [mem_boardWords, Finset.mem_singleton]
  refine ⟨fun ⟨hsum, hmem⟩ ↦ ?_, fun h ↦ by simp [h]⟩
  cases w with
  | nil => simp at hsum
  | cons l t =>
    have hl1 : 1 ≤ l := (hmem l (by simp)).1
    simp only [List.sum_cons] at hsum
    have ht0 : t.sum = 0 := by omega
    cases t with
    | nil => simp at hsum; simp [hsum]
    | cons a s => have ha1 : 1 ≤ a := (hmem a (by simp)).1; simp at ht0; omega

private noncomputable def boardWordsOneTwoEquiv (n : ℕ) :
    boardWords ({1, 2} : Set ℕ) (n + 2) ≃
      boardWords ({1, 2} : Set ℕ) (n + 1) ⊕ boardWords ({1, 2} : Set ℕ) n where
  toFun w :=
    match hw : w.1 with
    | [] => False.elim (by have h := (mem_boardWords.mp w.2).1; rw [hw] at h; simp at h)
    | l :: t =>
      if hl1 : l = 1 then
        Sum.inl ⟨t, by
          have ht := (cons_mem_boardWords_iff.mp (hw ▸ w.2)).2.2.2
          rwa [hl1, show n + 2 - 1 = n + 1 by omega] at ht⟩
      else
        Sum.inr ⟨t, by
          have hc := cons_mem_boardWords_iff.mp (hw ▸ w.2)
          have hl2 : l = 2 := by
            rcases hc.2.2.1 with h | h
            · exact absurd h hl1
            · exact h
          have ht := hc.2.2.2; rwa [hl2, show n + 2 - 2 = n by omega] at ht⟩
  invFun := Sum.elim
    (fun w ↦ ⟨1 :: w.1, cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, w.2⟩⟩)
    (fun w ↦ ⟨2 :: w.1, cons_mem_boardWords_iff.mpr ⟨by omega, by omega, by simp, w.2⟩⟩)
  left_inv w := by
    rcases w with ⟨w, hw⟩; cases w with
    | nil => have h := (mem_boardWords.mp hw).1; simp at h
    | cons l t =>
      dsimp only; split_ifs with hl1
      · subst hl1; rfl
      · have hl2 : l = 2 := by
          rcases (cons_mem_boardWords_iff.mp hw).2.2.1 with h | h
          · exact absurd h hl1
          · exact h
        subst hl2; rfl
  right_inv x := by rcases x with w | w <;> simp

/-- Recursive Goyt--Mathisen bijection between `avFib n` and `{1, 2}`-board words summing to
`n`. -/
noncomputable def fibToBoardWordEquiv :
    ∀ n : ℕ, avFib n ≃ Finpartition.boardWords ({1, 2} : Set ℕ) n
  | 0 =>
    { toFun := fun _ ↦ ⟨[], by rw [boardWords_zero]; exact Finset.mem_singleton_self _⟩
      invFun := fun _ ↦ ⟨1, by rw [avFib_zero]; exact Finset.mem_singleton_self _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun w ↦ by
        rcases w with ⟨w, hw⟩; rw [boardWords_zero, Finset.mem_singleton] at hw
        exact Subtype.ext hw.symm }
  | 1 =>
    { toFun := fun _ ↦ ⟨[1], mem_boardWords.mpr ⟨rfl, by simp⟩⟩
      invFun := fun _ ↦ ⟨1, one_mem_avFib 1⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun w ↦ by
        rcases w with ⟨w, hw⟩; rw [boardWords_one_two_one, Finset.mem_singleton] at hw
        exact Subtype.ext hw.symm }
  | n + 2 =>
    (avFibFirstBlockEquiv n).trans
      ((Equiv.sumCongr (fibToBoardWordEquiv (n + 1)) (fibToBoardWordEquiv n)).trans
        (boardWordsOneTwoEquiv n).symm)

@[simp] theorem fibToBoardWordEquiv_zero (ω : avFib 0) :
    (fibToBoardWordEquiv 0 ω).1 = [] := by rfl

@[simp] theorem fibToBoardWordEquiv_one (ω : avFib 1) :
    (fibToBoardWordEquiv 1 ω).1 = [1] := by rfl

@[simp] theorem fibToBoardWordEquiv_add_two (n : ℕ) (ω : avFib (n + 2)) :
    (fibToBoardWordEquiv (n + 2) ω).1 =
      (avFibFirstBlockEquiv n ω).elim
        (fun τ ↦ 1 :: (fibToBoardWordEquiv (n + 1) τ).1)
        (fun τ ↦ 2 :: (fibToBoardWordEquiv n τ).1) := by
  change ((boardWordsOneTwoEquiv n).symm
    (Equiv.sumCongr (fibToBoardWordEquiv (n + 1)) (fibToBoardWordEquiv n)
      (avFibFirstBlockEquiv n ω))).1 = _
  rcases avFibFirstBlockEquiv n ω with τ | τ <;> rfl

@[simp] theorem fibToBoardWordEquiv_symm_zero (w : boardWords ({1, 2} : Set ℕ) 0) :
    ((fibToBoardWordEquiv 0).symm w).1 = 1 := by rfl

@[simp] theorem fibToBoardWordEquiv_symm_one (w : boardWords ({1, 2} : Set ℕ) 1) :
    ((fibToBoardWordEquiv 1).symm w).1 = 1 := by rfl

@[simp] theorem fibToBoardWordEquiv_symm_cons_one {n : ℕ} {w : List ℕ}
    (hw : 1 :: w ∈ boardWords ({1, 2} : Set ℕ) (n + 2)) :
    ((fibToBoardWordEquiv (n + 2)).symm ⟨1 :: w, hw⟩).1 =
      castPerm (Nat.add_comm 1 (n + 1)) (permDirectSum (1 : Perm (Fin 1))
        ((fibToBoardWordEquiv (n + 1)).symm ⟨w, (cons_mem_boardWords_iff.mp hw).2.2.2⟩).1) := by
  change ((avFibFirstBlockEquiv n).symm
    ((Equiv.sumCongr (fibToBoardWordEquiv (n + 1)) (fibToBoardWordEquiv n)).symm
      (boardWordsOneTwoEquiv n ⟨1 :: w, hw⟩))).1 = _
  have hb : boardWordsOneTwoEquiv n ⟨1 :: w, hw⟩ =
      Sum.inl ⟨w, (cons_mem_boardWords_iff.mp hw).2.2.2⟩ := by
    apply (boardWordsOneTwoEquiv n).symm.injective; rw [Equiv.symm_apply_apply]; rfl
  rw [hb, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inl,
    avFibFirstBlockEquiv_symm_apply_inl]

@[simp] theorem fibToBoardWordEquiv_symm_cons_two {n : ℕ} {w : List ℕ}
    (hw : 2 :: w ∈ boardWords ({1, 2} : Set ℕ) (n + 2)) :
    ((fibToBoardWordEquiv (n + 2)).symm ⟨2 :: w, hw⟩).1 =
      castPerm (Nat.add_comm 2 n) (permDirectSum (Fin.revPerm : Perm (Fin 2))
        ((fibToBoardWordEquiv n).symm ⟨w, (cons_mem_boardWords_iff.mp hw).2.2.2⟩).1) := by
  change ((avFibFirstBlockEquiv n).symm
    ((Equiv.sumCongr (fibToBoardWordEquiv (n + 1)) (fibToBoardWordEquiv n)).symm
      (boardWordsOneTwoEquiv n ⟨2 :: w, hw⟩))).1 = _
  have hb : boardWordsOneTwoEquiv n ⟨2 :: w, hw⟩ =
      Sum.inr ⟨w, (cons_mem_boardWords_iff.mp hw).2.2.2⟩ := by
    apply (boardWordsOneTwoEquiv n).symm.injective; rw [Equiv.symm_apply_apply]; rfl
  rw [hb, Equiv.sumCongr_symm, Equiv.sumCongr_apply, Sum.map_inr,
    avFibFirstBlockEquiv_symm_apply_inr]

private lemma fibToBoardWordEquiv_castPerm {a b : ℕ} (h : a = b) (ω : avFib a) :
    (fibToBoardWordEquiv b ⟨castPerm h ω.1, (castPerm_mem_avFib_iff h ω.1).mpr ω.2⟩).1 =
      (fibToBoardWordEquiv a ω).1 := by
  subst h; simp

/-- Prepending `1 : Perm (Fin 1)` on the left prepends a monomino `1` to `fibToBoardWordEquiv`. -/
theorem fibToBoardWordEquiv_permDirectSum_one_left (n : ℕ) (τ : avFib n) :
    (fibToBoardWordEquiv (1 + n)
      ⟨permDirectSum (1 : Perm (Fin 1)) τ.1,
        (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib 1, τ.2⟩⟩).1 =
      1 :: (fibToBoardWordEquiv n τ).1 := by
  cases n with
  | zero => simp
  | succ m =>
    have hw : 1 :: (fibToBoardWordEquiv (m + 1) τ).1 ∈ boardWords ({1, 2} : Set ℕ) (m + 2) :=
      cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, (fibToBoardWordEquiv (m + 1) τ).2⟩
    rw [← fibToBoardWordEquiv_castPerm (Nat.add_comm 1 (m + 1))]
    have hsymm : (fibToBoardWordEquiv (m + 2)).symm ⟨1 :: (fibToBoardWordEquiv (m + 1) τ).1, hw⟩ =
        ⟨castPerm (Nat.add_comm 1 (m + 1)) (permDirectSum (1 : Perm (Fin 1)) τ.1),
          (castPerm_mem_avFib_iff _ _).mpr
            ((permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib 1, τ.2⟩)⟩ := by
      refine Subtype.ext ?_
      rw [fibToBoardWordEquiv_symm_cons_one hw]
      simp
    rw [← hsymm, Equiv.apply_symm_apply]

/-- Prepending `Fin.revPerm : Perm (Fin 2)` on the left prepends a domino `2` to
`fibToBoardWordEquiv`. -/
theorem fibToBoardWordEquiv_permDirectSum_revPerm_left (n : ℕ) (τ : avFib n) :
    (fibToBoardWordEquiv (2 + n)
      ⟨permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1,
        (permDirectSum_mem_avFib_iff _ _).mpr ⟨revPerm_fin_two_mem_avFib, τ.2⟩⟩).1 =
      2 :: (fibToBoardWordEquiv n τ).1 := by
  have hw : 2 :: (fibToBoardWordEquiv n τ).1 ∈ boardWords ({1, 2} : Set ℕ) (n + 2) :=
    cons_mem_boardWords_iff.mpr ⟨by omega, by omega, by simp, (fibToBoardWordEquiv n τ).2⟩
  rw [← fibToBoardWordEquiv_castPerm (Nat.add_comm 2 n)]
  have hsymm : (fibToBoardWordEquiv (n + 2)).symm ⟨2 :: (fibToBoardWordEquiv n τ).1, hw⟩ =
      ⟨castPerm (Nat.add_comm 2 n) (permDirectSum (Fin.revPerm : Perm (Fin 2)) τ.1),
        (castPerm_mem_avFib_iff _ _).mpr
          ((permDirectSum_mem_avFib_iff _ _).mpr ⟨revPerm_fin_two_mem_avFib, τ.2⟩)⟩ := by
    refine Subtype.ext ?_
    rw [fibToBoardWordEquiv_symm_cons_two hw]
    simp
  rw [← hsymm, Equiv.apply_symm_apply]

/-- Prepending the identity `1 : Perm (Fin m)` on the left prepends `m` monominoes `1`. -/
theorem fibToBoardWordEquiv_permDirectSum_one_replicate (m n : ℕ) (τ : avFib n) :
    (fibToBoardWordEquiv (m + n)
      ⟨permDirectSum (1 : Perm (Fin m)) τ.1,
        (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib m, τ.2⟩⟩).1 =
      List.replicate m 1 ++ (fibToBoardWordEquiv n τ).1 := by
  induction m with
  | zero =>
    rw [← fibToBoardWordEquiv_castPerm (Nat.zero_add n)]
    simp only [List.replicate_zero, List.nil_append]
    congr 2; refine Subtype.ext ?_
    ext j; rw [val_castPerm, val_permDirectSum_ge _ _ (Nat.zero_le _)]
    simp
  | succ k ih =>
    let τ' : avFib (k + n) := ⟨permDirectSum (1 : Perm (Fin k)) τ.1,
      (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib k, τ.2⟩⟩
    let ω₁ : avFib (1 + (k + n)) := ⟨permDirectSum (1 : Perm (Fin 1)) τ'.1,
      (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib 1, τ'.2⟩⟩
    have heq : (⟨permDirectSum (1 : Perm (Fin (k + 1))) τ.1,
        (permDirectSum_mem_avFib_iff _ _).mpr ⟨one_mem_avFib (k + 1), τ.2⟩⟩ : avFib (k + 1 + n)) =
        ⟨castPerm (by omega : 1 + (k + n) = k + 1 + n) ω₁.1,
          (castPerm_mem_avFib_iff _ _).mpr ω₁.2⟩ := by
      refine Subtype.ext ?_; ext x; rw [val_castPerm]
      dsimp only [ω₁, τ']
      by_cases hx0 : x.val = 0
      · rw [val_permDirectSum_lt _ _ (by omega : x.val < k + 1),
          val_permDirectSum_lt _ _ (by simp [hx0])]
        simp [hx0]
      · by_cases hxk : x.val < k + 1
        · rw [val_permDirectSum_lt _ _ hxk,
            val_permDirectSum_ge _ _ (by simp; omega),
            val_permDirectSum_lt _ _ (by simp; omega)]
          simp; omega
        · have hxge : k + 1 ≤ x.val := Nat.not_lt.mp hxk
          rw [val_permDirectSum_ge _ _ hxge,
            val_permDirectSum_ge _ _ (by simp; omega),
            val_permDirectSum_ge _ _ (by simp; omega)]
          have hsub : (τ.1 ⟨x.val - (k + 1), by have := x.isLt; omega⟩).val =
              (τ.1 ⟨(⟨(Fin.cast (by omega : k + 1 + n = 1 + (k + n)) x).val - 1,
                by have := x.isLt; simp; omega⟩ : Fin (k + n)).val - k,
                by have := x.isLt; simp; omega⟩).val :=
            congrArg (fun z ↦ (τ.1 z).val) (Fin.ext (by simp; omega))
          rw [hsub]; omega
    rw [heq, fibToBoardWordEquiv_castPerm, fibToBoardWordEquiv_permDirectSum_one_left, ih,
      List.replicate_succ, List.cons_append]

/-- Under the Goyt--Mathisen bijection, the identity permutation maps to `replicate n 1`. -/
@[simp] theorem fibToBoardWordEquiv_one_perm (n : ℕ) :
    (fibToBoardWordEquiv n ⟨1, one_mem_avFib n⟩).1 = List.replicate n 1 := by
  have h := fibToBoardWordEquiv_permDirectSum_one_replicate n 0 ⟨1, one_mem_avFib 0⟩
  simpa using h

/-- Under the Goyt--Mathisen bijection, the number of dominoes (`2`s) equals the inversion count.
-/
theorem count_two_fibToBoardWordEquiv (n : ℕ) (ω : avFib n) :
    (fibToBoardWordEquiv n ω).1.count 2 = invCount ω.1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [invCount_zero]
  | one => simp [invCount_fin_one]
  | more k ih₀ ih₁ =>
    rw [fibToBoardWordEquiv_add_two]
    rcases h : avFibFirstBlockEquiv k ω with τ | τ
    · rw [Sum.elim_inl, List.count_cons_of_ne (by decide), ih₁ τ,
        invCount_avFibFirstBlockEquiv_inl h]
    · rw [Sum.elim_inr, List.count_cons_self, ih₀ τ, invCount_avFibFirstBlockEquiv_inr h]

/-- A `{1, 2}`-board word of sum `n` equals `replicate n 1` iff it contains zero `2`s. -/
theorem eq_replicate_one_iff_count_two {n : ℕ} {w : List ℕ}
    (hw : w ∈ boardWords ({1, 2} : Set ℕ) n) :
    w = List.replicate n 1 ↔ w.count 2 = 0 := by
  constructor
  · rintro rfl; simp [List.count_replicate]
  · intro hc
    have hω := count_two_fibToBoardWordEquiv n ((fibToBoardWordEquiv n).symm ⟨w, hw⟩)
    rw [Equiv.apply_symm_apply, hc, eq_comm, invCount_eq_zero_iff] at hω
    have heq : (fibToBoardWordEquiv n).symm ⟨w, hw⟩ = ⟨1, one_mem_avFib n⟩ := Subtype.ext hω
    have happ := congrArg (fun x ↦ (fibToBoardWordEquiv n x).1) heq
    simpa using happ

/-- Goyt--Mathisen tiling bijection `Φ` between `avFib n` and `{1, 2}`-board tilings of `[n]`. -/
noncomputable def fibToBoardTilingEquiv (n : ℕ) :
    avFib n ≃ Finpartition.boardTilings ({1, 2} : Set ℕ) n :=
  (fibToBoardWordEquiv n).trans
    ((Finpartition.boardTilingsEquivWords ({1, 2} : Set ℕ) n).symm.trans
      (Equiv.subtypeEquivRight fun _ ↦ Finpartition.mem_boardTilings.symm))

@[simp] theorem coe_fibToBoardTilingEquiv_apply (n : ℕ) (ω : avFib n) :
    (fibToBoardTilingEquiv n ω : Finpartition (Finset.Icc 1 n)) =
      Finpartition.boardTilingOfWord n (fibToBoardWordEquiv n ω).1 := by
  rw [fibToBoardTilingEquiv, Equiv.trans_apply, Equiv.trans_apply]
  exact Finpartition.coe_boardTilingsEquivWords_symm_apply (fibToBoardWordEquiv n ω)

theorem wordOfBoardTiling_fibToBoardTilingEquiv (n : ℕ) (ω : avFib n) :
    Finpartition.wordOfBoardTiling (fibToBoardTilingEquiv n ω).1 =
      (fibToBoardWordEquiv n ω).1 := by
  rw [coe_fibToBoardTilingEquiv_apply,
    Finpartition.wordOfBoardTiling_boardTilingOfWord (fibToBoardWordEquiv n ω).2]

@[simp] theorem fibToBoardTilingEquiv_symm_apply (n : ℕ)
    (T : Finpartition.boardTilings ({1, 2} : Set ℕ) n) :
    ((fibToBoardTilingEquiv n).symm T : Perm (Fin n)) =
      ((fibToBoardWordEquiv n).symm
        ⟨Finpartition.wordOfBoardTiling T.1,
          Finpartition.wordOfBoardTiling_mem_boardWords
            (Finpartition.mem_boardTilings.mp T.2)⟩).1 := by
  dsimp only [fibToBoardTilingEquiv]
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_symm]
  have hsub : Finpartition.boardTilingsEquivWords ({1, 2} : Set ℕ) n
      ((Equiv.subtypeEquivRight fun _ ↦ Finpartition.mem_boardTilings.symm).symm T) =
      ⟨Finpartition.wordOfBoardTiling T.1,
        Finpartition.wordOfBoardTiling_mem_boardWords (Finpartition.mem_boardTilings.mp T.2)⟩ :=
    Subtype.ext (Finpartition.coe_boardTilingsEquivWords_apply _)
  rw [hsub]

/-- Concrete inverse tiling example: `Φ⁻¹([2, 1, 2, 1, 1]) = 2135467` (`dmdmm`). -/
theorem fibToBoardWordEquiv_symm_example_2135467 :
    ((fibToBoardWordEquiv 7).symm
      ⟨[2, 1, 2, 1, 1], mem_boardWords.mpr ⟨rfl, by simp⟩⟩).1 =
      permOfList [2, 1, 3, 5, 4, 6, 7] (by decide) (by decide) (by decide) := by
  simp only [fibToBoardWordEquiv_symm_cons_two, fibToBoardWordEquiv_symm_cons_one]
  ext i; rw [val_permOfList]
  fin_cases i <;> simp only [val_castPerm, Fin.cast_mk, val_permDirectSum] <;> decide

/-- Concrete tiling example: `Φ(1324576) = [1, 2, 1, 1, 2]` (`mdmmd`). -/
theorem fibToBoardWordEquiv_example_1324576 :
    ∃ hmem : permOfList [1, 3, 2, 4, 5, 7, 6] (by decide) (by decide) (by decide) ∈ avFib 7,
      (fibToBoardWordEquiv 7
        ⟨permOfList [1, 3, 2, 4, 5, 7, 6] (by decide) (by decide) (by decide), hmem⟩).1 =
        [1, 2, 1, 1, 2] := by
  have hw : ([1, 2, 1, 1, 2] : List ℕ) ∈ boardWords ({1, 2} : Set ℕ) 7 :=
    mem_boardWords.mpr ⟨rfl, by simp⟩
  have hsymm : ((fibToBoardWordEquiv 7).symm ⟨[1, 2, 1, 1, 2], hw⟩).1 =
      permOfList [1, 3, 2, 4, 5, 7, 6] (by decide) (by decide) (by decide) := by
    simp only [fibToBoardWordEquiv_symm_cons_one, fibToBoardWordEquiv_symm_cons_two,
      fibToBoardWordEquiv_symm_zero]
    ext i; rw [val_permOfList]
    fin_cases i <;> simp only [val_castPerm, Fin.cast_mk, val_permDirectSum] <;> decide
  have hmem : permOfList [1, 3, 2, 4, 5, 7, 6] (by decide) (by decide) (by decide) ∈ avFib 7 :=
    hsymm ▸ ((fibToBoardWordEquiv 7).symm ⟨[1, 2, 1, 1, 2], hw⟩).2
  refine ⟨hmem, ?_⟩
  have hsub : (⟨permOfList [1, 3, 2, 4, 5, 7, 6] (by decide) (by decide) (by decide), hmem⟩ :
      avFib 7) = (fibToBoardWordEquiv 7).symm ⟨[1, 2, 1, 1, 2], hw⟩ :=
    Subtype.ext hsymm.symm
  rw [hsub, Equiv.apply_symm_apply]

end GoytMathisenBijection

/-! ### 2. Inversion-number distribution on Fibonacci permutations -/

section InversionDistribution

private lemma card_boardWords_one_two_count_two (n k : ℕ) :
    #{w ∈ Finpartition.boardWords ({1, 2} : Set ℕ) n | w.count 2 = k} = (n - k).choose k := by
  induction n using Nat.twoStepInduction generalizing k with
  | zero =>
    rw [boardWords_zero]; cases k with
    | zero => decide
    | succ k' => simp [Nat.choose_zero_succ]
  | one =>
    rw [boardWords_one_two_one]; cases k with
    | zero => decide
    | succ k' =>
      rw [show 1 - (k' + 1) = 0 by omega, Nat.choose_zero_succ]
      simp [Finset.filter_singleton]
  | more m ih₀ ih₁ =>
    cases k with
    | zero =>
      have heq :
          (Finpartition.boardWords ({1, 2} : Set ℕ) (m + 2)).filter (fun w ↦ w.count 2 = 0) =
            ((Finpartition.boardWords ({1, 2} : Set ℕ) (m + 1)).filter
              (fun w ↦ w.count 2 = 0)).image (1 :: ·) := by
        ext w; simp only [Finset.mem_filter, Finset.mem_image]; constructor
        · rintro ⟨hw, hc⟩; cases w with
          | nil => have hsum := (mem_boardWords.mp hw).1; simp at hsum
          | cons l t =>
            rcases cons_mem_boardWords_iff.mp hw with ⟨_, _, hlΛ, ht⟩
            have hl1 : l = 1 := by
              rcases hlΛ with rfl | rfl
              · rfl
              · simp at hc
            subst hl1; rw [show m + 2 - 1 = m + 1 by omega] at ht
            rw [List.count_cons_of_ne (by decide)] at hc; exact ⟨t, ⟨ht, hc⟩, rfl⟩
        · rintro ⟨t, ⟨ht, hc⟩, rfl⟩
          exact ⟨cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, ht⟩,
            by rw [List.count_cons_of_ne (by decide)]; exact hc⟩
      rw [heq, Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih₁ 0]; simp
    | succ k' =>
      let S₁ := ((Finpartition.boardWords ({1, 2} : Set ℕ) (m + 1)).filter
        (fun w ↦ w.count 2 = k' + 1)).image (1 :: ·)
      let S₂ := ((Finpartition.boardWords ({1, 2} : Set ℕ) m).filter
        (fun w ↦ w.count 2 = k')).image (2 :: ·)
      have heq :
          (Finpartition.boardWords ({1, 2} : Set ℕ) (m + 2)).filter
              (fun w ↦ w.count 2 = k' + 1) = S₁ ∪ S₂ := by
        ext w; simp only [S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨hw, hc⟩; cases w with
          | nil => have hsum := (mem_boardWords.mp hw).1; simp at hsum
          | cons l t =>
            rcases cons_mem_boardWords_iff.mp hw with ⟨_, _, hlΛ, ht⟩
            rcases hlΛ with rfl | rfl
            · left; rw [show m + 2 - 1 = m + 1 by omega] at ht
              rw [List.count_cons_of_ne (by decide)] at hc; exact ⟨t, ⟨ht, hc⟩, rfl⟩
            · right; rw [show m + 2 - 2 = m by omega] at ht
              rw [List.count_cons_self] at hc; exact ⟨t, ⟨ht, by omega⟩, rfl⟩
        · rintro (⟨t, ⟨ht, hc⟩, rfl⟩ | ⟨t, ⟨ht, hc⟩, rfl⟩)
          · exact ⟨cons_mem_boardWords_iff.mpr ⟨le_rfl, by omega, by simp, ht⟩,
              by rw [List.count_cons_of_ne (by decide)]; exact hc⟩
          · exact ⟨cons_mem_boardWords_iff.mpr ⟨by omega, by omega, by simp, ht⟩,
              by rw [List.count_cons_self, hc]⟩
      have hdisj : Disjoint S₁ S₂ := by
        rw [Finset.disjoint_left]; intro _ h1 h2
        rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, h⟩
        exact absurd (List.cons.inj h).1 (by decide)
      rw [heq, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2),
        ih₁ (k' + 1), ih₀ k']
      by_cases hkm : k' ≤ m
      · rw [show m + 1 - (k' + 1) = m - k' by omega,
          show m + 2 - (k' + 1) = m - k' + 1 by omega, Nat.choose_succ_succ, add_comm]
      · have hgt : m < k' := Nat.not_le.mp hkm
        obtain ⟨k'', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k' ≠ 0)
        rw [show m + 1 - (k'' + 1 + 1) = 0 by omega, show m - (k'' + 1) = 0 by omega,
          show m + 2 - (k'' + 1 + 1) = 0 by omega]
        simp [Nat.choose_zero_succ]

/-- Enumeration of Fibonacci permutations of length `n` with `k` inversions, valid for all
`n, k : ℕ`. -/
theorem card_avFib_invCount (n k : ℕ) :
    #{ω ∈ avFib n | invCount ω = k} = (n - k).choose k := by
  rw [← card_boardWords_one_two_count_two n k]
  refine Finset.card_bij'
    (fun ω hω ↦ (fibToBoardWordEquiv n ⟨ω, (Finset.mem_filter.mp hω).1⟩).1)
    (fun w hw ↦ ((fibToBoardWordEquiv n).symm ⟨w, (Finset.mem_filter.mp hw).1⟩).1)
    (fun ω hω ↦ Finset.mem_filter.mpr ⟨(fibToBoardWordEquiv n _).2,
      (count_two_fibToBoardWordEquiv n _).trans (Finset.mem_filter.mp hω).2⟩)
    (fun w hw ↦ by
      have hw' := Finset.mem_filter.mp hw
      refine Finset.mem_filter.mpr ⟨((fibToBoardWordEquiv n).symm ⟨w, hw'.1⟩).2, ?_⟩
      have hc := count_two_fibToBoardWordEquiv n ((fibToBoardWordEquiv n).symm ⟨w, hw'.1⟩)
      rw [Equiv.apply_symm_apply] at hc; exact hc.symm.trans hw'.2)
    (fun ω hω ↦ congrArg Subtype.val
      ((fibToBoardWordEquiv n).symm_apply_apply ⟨ω, (Finset.mem_filter.mp hω).1⟩))
    (fun w hw ↦ congrArg Subtype.val
      ((fibToBoardWordEquiv n).apply_symm_apply ⟨w, (Finset.mem_filter.mp hw).1⟩))

end InversionDistribution

end Papers.arxiv_2203_11416

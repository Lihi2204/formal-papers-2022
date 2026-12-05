module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael A. Allen, "On a Two-Parameter
   Family of Generalizations of Pascal's Triangle", arXiv:2209.01377,
   https://arxiv.org/abs/2209.01377. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2209_01377.Basic

import PaperLib.Combinatorics.BoardTiling.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Ring

/-!
# Elementary Identities for Two-Parameter Comb Triangles

Combinatorial proofs of the foundational boundary, specialization, and single-comb identities for
the two-parameter comb triangles $\langle n \mid k \rangle_{m,t}$, following Sections 2 and 6 of
Michael A. Allen, *On a Two-Parameter Family of Generalizations of Pascal's Triangle*
(`arXiv:2209.01377`).

## Main declarations

- `Papers.arxiv_2209_01377.chb_one_left`, `Papers.arxiv_2209_01377.chb_one_left_int`:
  specialization $m = 1$ reducing $\langle n \mid k \rangle_{1,t}$ for $t \ge 2$ to the binomial
  coefficient $\binom{n}{k}$.
- `Papers.arxiv_2209_01377.chb_zero_right`:
  left-column identity $\langle n \mid 0 \rangle_{m,t} = 1$ for $m \ge 1$ and $t \ge 2$.
- `Papers.arxiv_2209_01377.chb_self`:
  leading-diagonal identity $\langle n \mid n \rangle_{m,t} = \delta_{n \bmod m, 0}$ for
  $m \ge 1$ and $t \ge 2$.
- `Papers.arxiv_2209_01377.chb_one_right`:
  second-column identity $\langle n \mid 1 \rangle_{m,t} = \max(0, n - (m - 1)(t - 1))$ for
  $n, m \ge 1$ and $t \ge 2$.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 2 (`\label{s:fam}`, line 245): `chb_one_left`, `chb_one_left_int`.
  - Section 6 (`\label{s:idn}`, Identity `\label{I:chb=1}` at line 611): `chb_zero_right`.
  - Section 6 (`\label{s:idn}`, line 619): `chb_self`.
  - Section 6 (`\label{s:idn}`, line 628): `chb_one_right`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

private lemma eq_of_parts_subset {α : Type*} [DecidableEq α] {s : Finset α}
    {P Q : Finpartition s} (hPQ : P.parts ⊆ Q.parts) : P = Q := by
  ext I
  refine ⟨fun hI ↦ hPQ hI, fun hI ↦ ?_⟩
  rcases Q.nonempty_of_mem_parts hI with ⟨x, hx⟩
  rcases P.exists_mem (Q.subset hI hx) with ⟨J, hJ, hxJ⟩
  exact Q.eq_of_mem_parts (hPQ hJ) hI hxJ hx ▸ hJ

/-! ### Specialization `m = 1` (Pascal's Triangle) -/

private lemma isCombTiling_one_iff_isBoardTiling {t N : ℕ} (ht : 1 ≤ t)
    (P : Finpartition (Finset.Icc 1 N)) :
    IsCombTiling 1 t N P ↔ P.IsBoardTiling ({1, t} : Set ℕ) := by
  rw [isCombTiling_iff, Finpartition.isBoardTiling_iff]
  refine ⟨fun hP I hI ↦ ?_, fun hP I hI ↦ ?_⟩
  · rcases hP I hI with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · have ha : 1 ≤ a := (Finset.mem_Icc.mp (P.le hI (Finset.mem_singleton_self a))).1
      exact ⟨Finpartition.isContiguousInterval_singleton ha, by simp⟩
    · have ha : 1 ≤ a :=
        (Finset.mem_Icc.mp (P.le hI (mem_unitComb_iff.mpr ⟨0, ht, by simp⟩))).1
      rw [unitComb_one_eq_Icc ht]
      refine ⟨Finpartition.isContiguousInterval_Icc ha (by omega), ?_⟩
      rw [← unitComb_one_eq_Icc ht, card_unitComb le_rfl t a]
      simp
  · obtain ⟨hInt, hCard⟩ := hP I hI
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hCard
    rcases hCard with h1 | ht_card
    · rcases Finset.card_eq_one.mp h1 with ⟨a, rfl⟩
      exact isCombTile_singleton 1 t a
    · have hne := hInt.nonempty
      set a := I.min' hne
      set b := I.max' hne
      have hab : a ≤ b := Finset.min'_le I b (Finset.max'_mem I hne)
      have hIeq : I = Finset.Icc a b := hInt.eq_Icc_min'_max'
      have hcardIcc : b + 1 - a = t := by
        simpa [hIeq, Nat.card_Icc] using ht_card
      have hb : b = a + t - 1 := by omega
      rw [hIeq, hb, ← unitComb_one_eq_Icc ht]
      exact isCombTile_unitComb 1 t a

private lemma card_filter_getElem_eq_count (w : List ℕ) (t : ℕ) :
    #(Finset.univ.filter fun i : Fin w.length ↦ w[i.1] = t) = w.count t := by
  rw [Finset.card_filter]
  induction w with
  | nil => simp
  | cons a ws ih =>
    change (∑ i : Fin (ws.length + 1), if (a :: ws)[i.1] = t then 1 else 0) =
      List.count t (a :: ws)
    rw [Fin.sum_univ_succ, List.count_cons]
    by_cases hat : a = t <;> simp [hat, ih, add_comm]

private lemma combCount_boardTilingOfWord {N : ℕ} {w : List ℕ}
    (hw : w ∈ Finpartition.boardWords Set.univ N) (t : ℕ) :
    combCount t (Finpartition.boardTilingOfWord N w) = w.count t := by
  let c : Composition N :=
    ⟨w, fun hl ↦ Nat.pos_of_ne_zero
      (by have := ((Finpartition.mem_boardWords.mp hw).2 _ hl).1; omega),
      (Finpartition.mem_boardWords.mp hw).1⟩
  rw [Finpartition.boardTilingOfWord_blocks c, combCount_def]
  let f : Fin c.length → Finset ℕ :=
    fun i ↦ Finset.Icc (c.sizeUpTo i + 1) (c.sizeUpTo (i + 1))
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have h1 : c.sizeUpTo (i + 1) ≤ c.sizeUpTo j := c.monotone_sizeUpTo (by omega)
      have h2 : c.sizeUpTo i + 1 ≤ c.sizeUpTo (i + 1) := c.sizeUpTo_strict_mono i.2
      have hmem : c.sizeUpTo (i + 1) ∈ f j := hij ▸ Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
      have h3 := (Finset.mem_Icc.mp hmem).1
      omega
    · have h1 : c.sizeUpTo (j + 1) ≤ c.sizeUpTo i := c.monotone_sizeUpTo (by omega)
      have h2 : c.sizeUpTo j + 1 ≤ c.sizeUpTo (j + 1) := c.sizeUpTo_strict_mono j.2
      have hmem : c.sizeUpTo (j + 1) ∈ f i := hij.symm ▸ Finset.mem_Icc.mpr ⟨h2, le_rfl⟩
      have h3 := (Finset.mem_Icc.mp hmem).1
      omega
  have hf_card : ∀ i : Fin c.length, #(f i) = c.blocksFun i := by
    intro i
    have h2 : c.sizeUpTo i + 1 ≤ c.sizeUpTo (i + 1) := c.sizeUpTo_strict_mono i.2
    rw [Nat.card_Icc, c.sizeUpTo_succ' i]
    omega
  have hparts : (Finpartition.boardTilingOfComposition c).parts = Finset.univ.image f := by
    ext I
    simp [f, Finpartition.mem_parts_boardTilingOfComposition, eq_comm]
  rw [hparts, Finset.filter_image, Finset.card_image_of_injective _ hf_inj]
  have hlen : c.length = w.length := rfl
  rw [← card_filter_getElem_eq_count w t]
  refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen⟩) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    rw [hf_card i] at hi
    exact hi
  · intro i₁ _ i₂ _ h
    exact Fin.ext (Fin.mk.inj h)
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    refine ⟨⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [hf_card ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩]
    exact hi

private lemma length_add_mul_count_eq_sum {w : List ℕ} {t : ℕ} (ht : 2 ≤ t)
    (hw : ∀ l ∈ w, l ∈ ({1, t} : Set ℕ)) :
    w.length + (t - 1) * w.count t = w.sum := by
  induction w with
  | nil => simp
  | cons a ws ih =>
    have ha := hw a List.mem_cons_self
    have hws := ih fun l hl ↦ hw l (List.mem_cons_of_mem a hl)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha
    rcases ha with ha1 | hat
    · have hne : (1 : ℕ) ≠ t := by omega
      rw [ha1, List.length_cons, List.count_cons_of_ne hne, List.sum_cons]
      omega
    · rw [hat, List.length_cons, List.count_cons_self, List.sum_cons]
      have hmul : (t - 1) * (ws.count t + 1) = (t - 1) * ws.count t + (t - 1) := by ring
      omega

private lemma mem_boardWords_wordOfSubset {n t : ℕ} (ht : 2 ≤ t) (s : Finset (Fin n)) :
    (List.ofFn fun i : Fin n ↦ if i ∈ s then t else 1) ∈
        Finpartition.boardWords ({1, t} : Set ℕ) (n + (t - 1) * #s) ∧
      (List.ofFn fun i : Fin n ↦ if i ∈ s then t else 1).count t = #s := by
  set w := List.ofFn fun i : Fin n ↦ if i ∈ s then t else 1
  have hw_len : w.length = n := List.length_ofFn
  have hw_mem : ∀ l ∈ w, 1 ≤ l ∧ l ∈ ({1, t} : Set ℕ) := by
    simp only [w, List.mem_ofFn]
    rintro l ⟨i, rfl⟩
    split_ifs <;> refine ⟨by omega, by simp⟩
  have hcnt : w.count t = #s := by
    rw [← card_filter_getElem_eq_count w t]
    refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_of_lt_of_eq i.2 hw_len⟩) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hget : w[i.1] = if (⟨i.1, Nat.lt_of_lt_of_eq i.2 hw_len⟩ : Fin n) ∈ s then t else 1 :=
        List.getElem_ofFn _
      rw [hget] at hi
      split_ifs at hi with his
      · exact his
      · omega
    · intro i₁ _ i₂ _ h
      exact Fin.ext (Fin.mk.inj h)
    · intro i his
      refine ⟨⟨i.1, Nat.lt_of_lt_of_eq i.2 hw_len.symm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      have hget : w[(⟨i.1, Nat.lt_of_lt_of_eq i.2 hw_len.symm⟩ : Fin w.length).1] =
          if i ∈ s then t else 1 := List.getElem_ofFn _
      rw [hget]
      split_ifs
      rfl
  have hsum : w.sum = n + (t - 1) * #s := by
    have h := length_add_mul_count_eq_sum ht fun l hl ↦ (hw_mem l hl).2
    rw [hw_len, hcnt] at h
    exact h.symm
  exact ⟨Finpartition.mem_boardWords.mpr ⟨hsum, hw_mem⟩, hcnt⟩

/-- When `m = 1` and `2 ≤ t`, the compact triangle entry `chb 1 t n k` equals `Nat.choose n k`
for all natural numbers `n` and `k`. -/
theorem chb_one_left {t : ℕ} (ht : 2 ≤ t) (n k : ℕ) :
    chb 1 t n k = Nat.choose n k := by
  rw [chb_ofNat]
  split_ifs with hkn
  · set N := n + (t - 1) * k
    rw [← Fintype.card_fin n, ← Finset.card_univ,
      ← Finset.card_powersetCard k (Finset.univ : Finset (Fin n))]
    refine Finset.card_bij
      (fun P _ ↦ Finset.univ.filter fun i : Fin n ↦
        (Finpartition.wordOfBoardTiling P)[i.1]? = some t)
      ?_ ?_ ?_
    · intro P hP
      obtain ⟨hPt, hPc⟩ := mem_boardCombTilings_iff.mp hP
      have hBT := (isCombTiling_one_iff_isBoardTiling (by omega) P).mp hPt
      have hw := Finpartition.wordOfBoardTiling_mem_boardWords hBT
      have hw_univ := Finpartition.boardWords_mono (Set.subset_univ _) N hw
      have hcnt : (Finpartition.wordOfBoardTiling P).count t = k := by
        rw [← combCount_boardTilingOfWord hw_univ t,
          Finpartition.boardTilingOfWord_wordOfBoardTiling hBT, hPc]
      have hlen : (Finpartition.wordOfBoardTiling P).length = n := by
        have h := length_add_mul_count_eq_sum ht
          fun l hl ↦ ((Finpartition.mem_boardWords.mp hw).2 l hl).2
        rw [(Finpartition.mem_boardWords.mp hw).1, hcnt] at h
        omega
      refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
      rw [← hcnt, ← card_filter_getElem_eq_count (Finpartition.wordOfBoardTiling P) t]
      refine Finset.card_bij (fun i _ ↦ ⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen.symm⟩) ?_ ?_ ?_
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.2 hlen.symm), Option.some.injEq] at hi
        exact hi
      · intro i₁ _ i₂ _ h
        exact Fin.ext (Fin.mk.inj h)
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        refine ⟨(⟨i.1, Nat.lt_of_lt_of_eq i.2 hlen⟩ : Fin n),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        rw [List.getElem?_eq_getElem i.2, Option.some.injEq]
        exact hi
    · intro P₁ hP₁ P₂ hP₂ heq
      obtain ⟨hPt₁, hPc₁⟩ := mem_boardCombTilings_iff.mp hP₁
      obtain ⟨hPt₂, hPc₂⟩ := mem_boardCombTilings_iff.mp hP₂
      have hBT₁ := (isCombTiling_one_iff_isBoardTiling (by omega) P₁).mp hPt₁
      have hBT₂ := (isCombTiling_one_iff_isBoardTiling (by omega) P₂).mp hPt₂
      have hw₁ := Finpartition.wordOfBoardTiling_mem_boardWords hBT₁
      have hw₂ := Finpartition.wordOfBoardTiling_mem_boardWords hBT₂
      have hcnt₁ : (Finpartition.wordOfBoardTiling P₁).count t = k := by
        have hw₁_univ := Finpartition.boardWords_mono (Set.subset_univ _) N hw₁
        rw [← combCount_boardTilingOfWord hw₁_univ t,
          Finpartition.boardTilingOfWord_wordOfBoardTiling hBT₁, hPc₁]
      have hcnt₂ : (Finpartition.wordOfBoardTiling P₂).count t = k := by
        have hw₂_univ := Finpartition.boardWords_mono (Set.subset_univ _) N hw₂
        rw [← combCount_boardTilingOfWord hw₂_univ t,
          Finpartition.boardTilingOfWord_wordOfBoardTiling hBT₂, hPc₂]
      have hlen₁ : (Finpartition.wordOfBoardTiling P₁).length = n := by
        have h := length_add_mul_count_eq_sum ht
          fun l hl ↦ ((Finpartition.mem_boardWords.mp hw₁).2 l hl).2
        rw [(Finpartition.mem_boardWords.mp hw₁).1, hcnt₁] at h
        omega
      have hlen₂ : (Finpartition.wordOfBoardTiling P₂).length = n := by
        have h := length_add_mul_count_eq_sum ht
          fun l hl ↦ ((Finpartition.mem_boardWords.mp hw₂).2 l hl).2
        rw [(Finpartition.mem_boardWords.mp hw₂).1, hcnt₂] at h
        omega
      have hw_eq : Finpartition.wordOfBoardTiling P₁ = Finpartition.wordOfBoardTiling P₂ := by
        refine List.ext_getElem (hlen₁.trans hlen₂.symm) fun i hi₁ hi₂ ↦ ?_
        have hin : i < n := hlen₁ ▸ hi₁
        have hiff : (⟨i, hin⟩ : Fin n) ∈
            Finset.univ.filter (fun j : Fin n ↦
              (Finpartition.wordOfBoardTiling P₁)[j.1]? = some t) ↔
            (⟨i, hin⟩ : Fin n) ∈
            Finset.univ.filter (fun j : Fin n ↦
              (Finpartition.wordOfBoardTiling P₂)[j.1]? = some t) := by
          rw [heq]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂, Option.some.injEq] at hiff
        have hm₁ := ((Finpartition.mem_boardWords.mp hw₁).2 _ (List.getElem_mem hi₁)).2
        have hm₂ := ((Finpartition.mem_boardWords.mp hw₂).2 _ (List.getElem_mem hi₂)).2
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hm₁ hm₂
        rcases hm₁ with h1 | ht1 <;> rcases hm₂ with h2 | ht2
        · rw [h1, h2]
        · rw [h1] at hiff
          exact (by omega : (1 : ℕ) ≠ t) (hiff.mpr ht2) |>.elim
        · rw [h2] at hiff
          exact (by omega : (1 : ℕ) ≠ t) (hiff.mp ht1) |>.elim
        · rw [ht1, ht2]
      rw [← Finpartition.boardTilingOfWord_wordOfBoardTiling hBT₁,
        ← Finpartition.boardTilingOfWord_wordOfBoardTiling hBT₂, hw_eq]
    · intro s hs
      obtain ⟨_, hcard_s⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨hw, hcnt⟩ := mem_boardWords_wordOfSubset ht s
      rw [hcard_s] at hw hcnt
      set w := List.ofFn fun i : Fin n ↦ if i ∈ s then t else 1
      set P := Finpartition.boardTilingOfWord N w
      have hBT : P.IsBoardTiling ({1, t} : Set ℕ) :=
        Finpartition.isBoardTiling_boardTilingOfWord hw
      have hw_univ := Finpartition.boardWords_mono (Set.subset_univ _) N hw
      refine ⟨P, mem_boardCombTilings_iff.mpr
        ⟨(isCombTiling_one_iff_isBoardTiling (by omega) P).mpr hBT, ?_⟩, ?_⟩
      · rw [combCount_boardTilingOfWord hw_univ t, hcnt]
      · ext i
        rw [Finpartition.wordOfBoardTiling_boardTilingOfWord hw]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hlen : w.length = n := List.length_ofFn
        rw [List.getElem?_eq_getElem (Nat.lt_of_lt_of_eq i.2 hlen.symm), Option.some.injEq]
        have hget : w[i.1] = if i ∈ s then t else 1 := List.getElem_ofFn _
        rw [hget]
        split_ifs with his
        · exact ⟨fun _ ↦ his, fun _ ↦ rfl⟩
        · exact ⟨fun h ↦ (by omega : False).elim, fun h ↦ (his h).elim⟩
  · exact (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hkn)).symm

/-- Integer-argument form of `chb_one_left`: for `2 ≤ t` and nonnegative integers `n, k`,
`chb 1 t n k = Nat.choose n.toNat k.toNat`. -/
theorem chb_one_left_int {t : ℕ} (ht : 2 ≤ t) {n k : ℤ} (hn : 0 ≤ n) (hk : 0 ≤ k) :
    chb 1 t n k = Nat.choose n.toNat k.toNat := by
  lift n to ℕ using hn
  lift k to ℕ using hk
  simpa using chb_one_left ht n k

/-! ### Left-Column, Leading-Diagonal, and Second-Column Identities -/

/-- For `1 ≤ m`, `2 ≤ t`, and `n : ℕ`, `chb m t n 0 = 1`. -/
theorem chb_zero_right {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n : ℕ) :
    chb m t n 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, chb_ofNat]
  simp only [Nat.zero_le, ↓reduceIte]
  rw [mul_zero, add_zero]
  have huniv : boardCombTilings m t n 0 = {⊥} := by
    ext P
    rw [mem_boardCombTilings_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hP, hc⟩ ↦ ?_, fun h ↦ h ▸ ⟨fun I hI ↦ ?_, ?_⟩⟩
    · have hno : ∀ I ∈ P.parts, #I ≠ t := by
        intro I hI hcard
        have hmem : I ∈ P.parts.filter fun J ↦ #J = t := Finset.mem_filter.mpr ⟨hI, hcard⟩
        rw [combCount_def, Finset.card_eq_zero] at hc
        rw [hc] at hmem
        exact (Finset.notMem_empty I hmem).elim
      apply eq_of_parts_subset
      intro I hI
      rcases hP I hI with ⟨a, rfl⟩ | ⟨a, rfl⟩
      · exact Finpartition.mem_bot_iff.mpr ⟨a, P.le hI (Finset.mem_singleton_self a), rfl⟩
      · exact (hno _ hI (card_unitComb hm t a)).elim
    · rcases Finpartition.mem_bot_iff.mp hI with ⟨a, _, rfl⟩
      exact isCombTile_singleton m t a
    · rw [combCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro I hI hcard
      rcases Finpartition.mem_bot_iff.mp hI with ⟨a, _, rfl⟩
      rw [Finset.card_singleton] at hcard
      omega
  rw [huniv, Finset.card_singleton]

/-- For `1 ≤ m`, `2 ≤ t`, and `n : ℕ`, `chb m t n n = if n % m = 0 then 1 else 0`. -/
theorem chb_self {m t : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (n : ℕ) :
    chb m t n n = if n % m = 0 then 1 else 0 := by
  have hch : chb m t n n = ch m t ((n * t : ℕ) : ℤ) n := by
    rw [ch_eq_chb_int hm ht ((n * t : ℕ) : ℤ) n]
    congr 1
    push_cast
    ring
  set j := (n * t) / m
  set r := (n * t) % m
  have hdiv : m * j + r = n * t := Nat.div_add_mod (n * t) m
  have hr_lt : r < m := Nat.mod_lt (n * t) hm
  have hr_le : r ≤ m := Nat.le_of_lt hr_lt
  rw [hch, ← hdiv, Nat.cast_add, Nat.cast_mul, ch_eq_sum_prod_omino hm ht hr_le n]
  let L : Fin m → ℕ := fun i ↦ if i.val < r then j + 1 else j
  have hL_cast : ∀ i : Fin m, (if i.val < r then (j : ℤ) + 1 else (j : ℤ)) = (L i : ℤ) :=
    fun i ↦ by
      dsimp only [L]
      split_ifs <;> simp
  simp_rw [hL_cast]
  have hsumL : (∑ i : Fin m, L i) = n * t := by
    have hsplit : ∀ i : Fin m, L i = j + if i.val < r then 1 else 0 := fun i ↦ by
      dsimp only [L]
      split_ifs <;> omega
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    have hcard_lt : #(Finset.univ.filter fun i : Fin m ↦ i.val < r) = r := by
      trans #(Finset.range r)
      · refine Finset.card_bij (fun (i : Fin m) _ ↦ i.val) ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
        · intro i₁ _ i₂ _ h
          exact Fin.ext h
        · intro a ha
          have har : a < r := Finset.mem_range.mp ha
          exact ⟨⟨a, lt_trans har hr_lt⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, har⟩, rfl⟩
      · exact Finset.card_range r
    rw [hcard_lt, hdiv]
  have hprod_eq : ∀ f : Fin m → Fin (n + 1), (∑ i, (f i).val) = n →
      (∏ i : Fin m, ch 1 t (L i) (f i).val) ≠ 0 →
      ∀ i : Fin m, (f i).val * t = L i := by
    intro f hf hprod
    have hle : ∀ i ∈ (Finset.univ : Finset (Fin m)), (f i).val * t ≤ L i := by
      intro i _
      by_contra hlt
      have hzero := ch_eq_zero_of_lt_mul le_rfl ht (Nat.lt_of_not_ge hlt)
      exact hprod (Finset.prod_eq_zero (Finset.mem_univ i) hzero)
    have hsum_eq : (∑ i ∈ (Finset.univ : Finset (Fin m)), (f i).val * t) =
        ∑ i ∈ (Finset.univ : Finset (Fin m)), L i := by
      rw [← Finset.sum_mul, hf, hsumL]
    exact fun i ↦ (Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq i (Finset.mem_univ i)
  split_ifs with hmod
  · have hdvd : m ∣ n := Nat.dvd_of_mod_eq_zero hmod
    set c := n / m
    have hmc : m * c = n := Nat.mul_div_cancel' hdvd
    have hj_eq : j = c * t := by
      rw [show j = (n * t) / m from rfl, ← hmc, mul_assoc, Nat.mul_div_right _ hm]
    have hr_eq : r = 0 := by
      rw [show r = (n * t) % m from rfl, ← hmc, mul_assoc, Nat.mul_mod_right]
    have hL_eq : ∀ i : Fin m, L i = c * t := fun i ↦ by
      simp [L, hr_eq, hj_eq]
    let f₀ : Fin m → Fin (n + 1) := fun _ ↦ ⟨c, Nat.lt_succ_of_le (Nat.div_le_self n m)⟩
    have hf₀_mem : f₀ ∈ (Finset.univ : Finset (Fin m → Fin (n + 1))).filter
        (fun f ↦ ∑ i, (f i).val = n) := by
      simp [f₀, hmc]
    rw [Finset.sum_eq_single f₀]
    · refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [hL_eq i, ch_eq_chb le_rfl ht]
      have hsub : ((c * t : ℕ) : ℤ) - ((t : ℤ) - 1) * (c : ℤ) = (c : ℤ) := by
        push_cast
        ring
      rw [hsub, chb_one_left ht c c, Nat.choose_self]
    · intro f hf hfne
      by_contra hprod
      have heq := hprod_eq f (Finset.mem_filter.mp hf).2 hprod
      apply hfne
      ext i
      have hi := heq i
      rw [hL_eq i] at hi
      exact Nat.eq_of_mul_eq_mul_right (by omega) hi
    · intro hnot
      exact (hnot hf₀_mem).elim
  · refine Finset.sum_eq_zero fun f hf ↦ ?_
    by_contra hprod
    have heq := hprod_eq f (Finset.mem_filter.mp hf).2 hprod
    rcases Nat.eq_zero_or_pos r with hr0 | hrpos
    · have hi0 := heq ⟨0, hm⟩
      have hL0 : L ⟨0, hm⟩ = j := by simp [L, hr0]
      rw [hL0] at hi0
      have hnt : (m * (f ⟨0, hm⟩).val) * t = n * t := by
        calc (m * (f ⟨0, hm⟩).val) * t = m * ((f ⟨0, hm⟩).val * t) := by ring
          _ = m * j := by rw [hi0]
          _ = m * j + r := by rw [hr0, add_zero]
          _ = n * t := hdiv
      have hmn : m * (f ⟨0, hm⟩).val = n := Nat.eq_of_mul_eq_mul_right (by omega) hnt
      exact hmod (by rw [← hmn, Nat.mul_mod_right])
    · have hi0 := heq ⟨0, hm⟩
      have hi1 := heq ⟨r, hr_lt⟩
      have hL0 : L ⟨0, hm⟩ = j + 1 := by
        dsimp only [L]
        split_ifs
        · rfl
        · omega
      have hL1 : L ⟨r, hr_lt⟩ = j := by
        dsimp only [L]
        split_ifs
        · omega
        · rfl
      rw [hL0] at hi0
      rw [hL1] at hi1
      have hdvd0 : t ∣ j + 1 := ⟨(f ⟨0, hm⟩).val, by rw [← hi0, mul_comm]⟩
      have hdvd1 : t ∣ j := ⟨(f ⟨r, hr_lt⟩).val, by rw [← hi1, mul_comm]⟩
      have hdvd_one : t ∣ 1 := by
        simpa using Nat.dvd_sub hdvd0 hdvd1
      have htle : t ≤ 1 := Nat.le_of_dvd Nat.one_pos hdvd_one
      omega

private def singleCombTiling (m t N a : ℕ) (ht : 2 ≤ t) (ha1 : 1 ≤ a)
    (haN : a + (t - 1) * m ≤ N) : Finpartition (Finset.Icc 1 N) where
  parts := insert (unitComb m t a) ((Finset.Icc 1 N \ unitComb m t a).image singleton)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro A hA B hB hAB
    change Disjoint A B
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff] at hA hB
    rcases hA with rfl | ⟨x, ⟨_, hx_not⟩, rfl⟩
    · rcases hB with rfl | ⟨y, ⟨_, hy_not⟩, rfl⟩
      · exact (hAB rfl).elim
      · exact Finset.disjoint_singleton_right.mpr hy_not
    · rcases hB with rfl | ⟨y, ⟨_, hy_not⟩, rfl⟩
      · exact Finset.disjoint_singleton_left.mpr hx_not
      · exact Finset.disjoint_singleton.mpr fun h ↦ hAB (congrArg singleton h)
  sup_parts := by
    rw [Finset.sup_eq_biUnion]
    ext x
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_image, Finset.mem_sdiff,
      Finset.mem_Icc, id_eq]
    constructor
    · rintro ⟨I, rfl | ⟨y, hy, rfl⟩, hx⟩
      · exact ⟨le_trans ha1 (le_of_mem_unitComb hx),
          le_trans (le_max_of_mem_unitComb hx) haN⟩
      · rw [Finset.mem_singleton.mp hx]
        exact hy.1
    · intro hx
      by_cases hmem : x ∈ unitComb m t a
      · exact ⟨unitComb m t a, Or.inl rfl, hmem⟩
      · exact ⟨{x}, Or.inr ⟨x, ⟨hx, hmem⟩, rfl⟩, Finset.mem_singleton_self x⟩
  bot_notMem := by
    simp only [Finset.mem_insert, Finset.mem_image, not_or, not_exists]
    refine ⟨fun h ↦ ?_, fun x h ↦ Finset.singleton_ne_empty x (Finset.bot_eq_empty ▸ h.2)⟩
    exact (nonempty_unitComb (m := m) (a := a) (by omega)).ne_empty (Finset.bot_eq_empty ▸ h.symm)

private lemma singleCombTiling_mem {m t N a : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (ha1 : 1 ≤ a)
    (haN : a + (t - 1) * m ≤ N) :
    singleCombTiling m t N a ht ha1 haN ∈ boardCombTilings m t N 1 := by
  rw [mem_boardCombTilings_iff]
  refine ⟨fun I hI ↦ ?_, ?_⟩
  · simp only [singleCombTiling, Finset.mem_insert, Finset.mem_image] at hI
    rcases hI with rfl | ⟨x, _, rfl⟩
    · exact isCombTile_unitComb m t a
    · exact isCombTile_singleton m t x
  · have hfilter : (singleCombTiling m t N a ht ha1 haN).parts.filter (fun I ↦ #I = t) =
        {unitComb m t a} := by
      ext I
      simp only [singleCombTiling, Finset.mem_filter, Finset.mem_insert, Finset.mem_image,
        Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | ⟨x, _, rfl⟩, hcard⟩
        · rfl
        · rw [Finset.card_singleton] at hcard
          omega
      · rintro rfl
        exact ⟨Or.inl rfl, card_unitComb hm t a⟩
    rw [combCount_def, hfilter, Finset.card_singleton]

private lemma exists_singleCombTiling_of_mem {m t N : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t)
    {P : Finpartition (Finset.Icc 1 N)} (hP : P ∈ boardCombTilings m t N 1) :
    ∃ (a : ℕ) (ha1 : 1 ≤ a) (haN : a + (t - 1) * m ≤ N),
      P = singleCombTiling m t N a ht ha1 haN := by
  obtain ⟨hPt, hPc⟩ := mem_boardCombTilings_iff.mp hP
  rw [combCount_def] at hPc
  rcases Finset.card_eq_one.mp hPc with ⟨C, hC⟩
  have hCmem : C ∈ P.parts.filter fun I ↦ #I = t := hC ▸ Finset.mem_singleton_self C
  obtain ⟨hCP, hCcard⟩ := Finset.mem_filter.mp hCmem
  rcases hPt C hCP with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [Finset.card_singleton] at hCcard
    omega
  · have ha1 : 1 ≤ a :=
      (Finset.mem_Icc.mp (P.le hCP (mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩))).1
    have haN : a + (t - 1) * m ≤ N :=
      (Finset.mem_Icc.mp (P.le hCP (mem_unitComb_iff.mpr ⟨t - 1, by omega, rfl⟩))).2
    refine ⟨a, ha1, haN, eq_of_parts_subset fun I hI ↦ ?_⟩
    simp only [singleCombTiling, Finset.mem_insert, Finset.mem_image]
    rcases hPt I hI with ⟨x, rfl⟩ | ⟨b, rfl⟩
    · refine Or.inr ⟨x, Finset.mem_sdiff.mpr
        ⟨P.le hI (Finset.mem_singleton_self x), fun hx ↦ ?_⟩, rfl⟩
      have hne : ({x} : Finset ℕ) ≠ unitComb m t a := by
        intro heq
        have h1 := congrArg Finset.card heq
        rw [Finset.card_singleton, card_unitComb hm t a] at h1
        omega
      exact Finset.disjoint_left.mp (P.disjoint hI hCP hne) (Finset.mem_singleton_self x) hx
    · have hmem : unitComb m t b ∈ P.parts.filter fun J ↦ #J = t :=
        Finset.mem_filter.mpr ⟨hI, card_unitComb hm t b⟩
      rw [hC, Finset.mem_singleton] at hmem
      exact Or.inl hmem

/-- For `1 ≤ n`, `1 ≤ m`, and `2 ≤ t`, `chb m t n 1` equals `0` if `n < (m - 1) * (t - 1) + 1`,
and `n - (m - 1) * (t - 1)` otherwise. -/
theorem chb_one_right {n m t : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (ht : 2 ≤ t) :
    chb m t n 1 = if n < (m - 1) * (t - 1) + 1 then 0 else n - (m - 1) * (t - 1) := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, chb_ofNat]
  have h1n : (if 1 ≤ n then #(boardCombTilings m t (n + (t - 1) * 1) 1) else 0) =
      #(boardCombTilings m t (n + (t - 1) * 1) 1) := by
    split_ifs
    omega
  rw [h1n, mul_one]
  set N := n + (t - 1)
  have hmul : (t - 1) * m = (m - 1) * (t - 1) + (t - 1) := by
    have hm1 : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
    conv_lhs => rw [hm1]
    ring
  have hiff : ∀ a : ℕ,
      a ∈ Finset.Icc 1 (n - (m - 1) * (t - 1)) ↔ 1 ≤ a ∧ a + (t - 1) * m ≤ N := by
    intro a
    rw [Finset.mem_Icc, hmul]
    omega
  have hcard : #(boardCombTilings m t N 1) = #(Finset.Icc 1 (n - (m - 1) * (t - 1))) := by
    refine (Finset.card_bij
      (fun a (ha : a ∈ Finset.Icc 1 (n - (m - 1) * (t - 1))) ↦
        singleCombTiling m t N a ht ((hiff a).mp ha).1 ((hiff a).mp ha).2)
      ?_ ?_ ?_).symm
    · intro a ha
      exact singleCombTiling_mem hm ht ((hiff a).mp ha).1 ((hiff a).mp ha).2
    · intro a₁ ha₁ a₂ ha₂ heq
      have hmem : unitComb m t a₁ ∈
          (singleCombTiling m t N a₂ ht ((hiff a₂).mp ha₂).1 ((hiff a₂).mp ha₂).2).parts := by
        rw [← heq]
        exact Finset.mem_insert_self _ _
      simp only [singleCombTiling, Finset.mem_insert, Finset.mem_image] at hmem
      rcases hmem with hunit | ⟨x, _, hx⟩
      · exact (unitComb_inj (m := m) (t := t) (by omega)).mp hunit
      · have h1 := congrArg Finset.card hx
        rw [card_unitComb hm t a₁, Finset.card_singleton] at h1
        omega
    · intro P hP
      rcases exists_singleCombTiling_of_mem hm ht hP with ⟨a, ha1, haN, rfl⟩
      exact ⟨a, (hiff a).mpr ⟨ha1, haN⟩, rfl⟩
  rw [hcard, Nat.card_Icc]
  set K := (m - 1) * (t - 1)
  split_ifs <;> omega

end Papers.arxiv_2209_01377

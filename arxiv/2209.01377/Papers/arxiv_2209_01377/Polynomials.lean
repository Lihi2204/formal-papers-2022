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

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2209_01377.Basic

import PaperLib.Combinatorics.BoardTiling.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Fibonacci Polynomials and Two-Parameter Triangles

Formalization of Section 3 of Michael A. Allen, *On a Two-Parameter Family
of Generalizations of Pascal's Triangle* (`arXiv:2209.01377`), relating the entries of the
two-parameter Pascal-like triangles $\langle n \mid k \rangle_{m,t}$ to products of powers of
consecutive $(1, t)$-bonacci polynomials and their antidiagonal sums to $(1, t)$-bonacci numbers.

## Main declarations

- `Papers.arxiv_2209_01377.genFibPoly`: the $(1, t)$-bonacci polynomials $f^{(t)}_n(x)$.
- `Papers.arxiv_2209_01377.genFibNum`: the $(1, t)$-bonacci numbers $f^{(t)}_n$.
- `Papers.arxiv_2209_01377.genFibPoly_eval_one`,
  `Papers.arxiv_2209_01377.sum_coeffs_genFibPoly`: evaluation at $x = 1$ and coefficient-sum
  identities.
- `Papers.arxiv_2209_01377.coeff_genFibPoly_eq_ch_one`: combinatorial interpretation of the
  coefficients $[x^k] f^{(t)}_n(x)$ as $t$-omino board tilings $\binom{n}{k}_{1,t}$.
- `Papers.arxiv_2209_01377.coeff_genFibPoly_eq_choose`: binomial coefficient closed form for
  $[x^s] f^{(t)}_n(x)$.
- `Papers.arxiv_2209_01377.chb_eq_coeff_pow_mul`: expression of
  $\langle mj + r - (t - 1)k \mid k \rangle_{m,t}$ as $[x^k] (f^{(t)}_j(x))^{m-r}
  (f^{(t)}_{j+1}(x))^r$.
- `Papers.arxiv_2209_01377.sum_chb_antidiag_eq_pow_mul`: $(1, t - 1)$-antidiagonal sum identity
  $\sum_{k=0}^{\lfloor (mj+r)/t \rfloor} \langle mj + r - (t - 1)k \mid k \rangle_{m,t} =
  (f^{(t)}_j)^{m-r} (f^{(t)}_{j+1})^r$.

## Source correspondence

- `GenFibPwrTri_00.tex`:
  - Section 3: Eq. `\label{e:f(x)}` (`genFibPoly`), Eq. `\label{e:f}`
    (`genFibNum`), Lemma `\label{L:sumcoeff}` (`genFibPoly_eval_one`, `sum_coeffs_genFibPoly`),
    Lemma `\label{L:f=t}` (`coeff_genFibPoly_eq_ch_one`), Theorem `\label{T:poly}` / Eq.
    `\label{e:poly}` (`chb_eq_coeff_pow_mul`), Identity `\label{I:adiagsum}`
    (`sum_chb_antidiag_eq_pow_mul`).

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2209_01377

open Finset

/-! ### Generalized Fibonacci Polynomials and Numbers -/

/-- The $(1, t)$-bonacci polynomial $f^{(t)}_n(x)$, defined by
$f^{(t)}_n(x) = f^{(t)}_{n-1}(x) + x f^{(t)}_{n-t}(x) + \delta_{n,0}$ for $n \ge 0$ and
$f^{(t)}_n(x) = 0$ for $n < 0$. -/
noncomputable def genFibPoly (t : ℕ) (n : ℤ) : Polynomial ℤ :=
  if n < 0 then 0
  else if n = 0 then 1
  else
    genFibPoly t (n - 1) +
      Polynomial.X * (if 1 ≤ t then genFibPoly t (n - t) else 0)
termination_by n.toNat
decreasing_by
  · omega
  · omega

/-- Unfolding lemma for `genFibPoly`. -/
theorem genFibPoly_def (t : ℕ) (n : ℤ) :
    genFibPoly t n =
      if n < 0 then 0
      else if n = 0 then 1
      else genFibPoly t (n - 1) +
        Polynomial.X * (if 1 ≤ t then genFibPoly t (n - t) else 0) := by
  rw [genFibPoly]

@[simp]
theorem genFibPoly_of_neg (t : ℕ) {n : ℤ} (hn : n < 0) : genFibPoly t n = 0 := by
  rw [genFibPoly_def]
  simp [hn]

@[simp]
theorem genFibPoly_zero (t : ℕ) : genFibPoly t 0 = 1 := by
  rw [genFibPoly_def]
  simp

/-- Recurrence relation for `genFibPoly` when `1 ≤ t`:
$f^{(t)}_n(x) = f^{(t)}_{n-1}(x) + x f^{(t)}_{n-t}(x) + \delta_{n,0}$ for all $n \in \mathbb{Z}$. -/
theorem genFibPoly_rec {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    genFibPoly t n =
      genFibPoly t (n - 1) + Polynomial.X * genFibPoly t (n - t) +
        if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn1 : n - 1 < 0 := by omega
    have hnt : n - t < 0 := by omega
    have hne : n ≠ 0 := by omega
    simp [genFibPoly_of_neg t hn, genFibPoly_of_neg t hn1, genFibPoly_of_neg t hnt, hne]
  · have h1 : (0 : ℤ) - 1 < 0 := by omega
    have hnt : (0 : ℤ) - t < 0 := by omega
    rw [genFibPoly_zero, genFibPoly_of_neg t h1, genFibPoly_of_neg t hnt]
    simp
  · rw [genFibPoly_def]
    have hnotneg : ¬ n < 0 := by omega
    have hne : n ≠ 0 := by omega
    simp [hnotneg, hne, ht]

/-- The $(1, t)$-bonacci number $f^{(t)}_n$, defined by
$f^{(t)}_n = f^{(t)}_{n-1} + f^{(t)}_{n-t} + \delta_{n,0}$ for $n \ge 0$ and
$f^{(t)}_n = 0$ for $n < 0$. -/
def genFibNum (t : ℕ) (n : ℤ) : ℕ :=
  if n < 0 then 0
  else if n = 0 then 1
  else
    genFibNum t (n - 1) + (if 1 ≤ t then genFibNum t (n - t) else 0)
termination_by n.toNat
decreasing_by
  · omega
  · omega

/-- Unfolding lemma for `genFibNum`. -/
theorem genFibNum_def (t : ℕ) (n : ℤ) :
    genFibNum t n =
      if n < 0 then 0
      else if n = 0 then 1
      else genFibNum t (n - 1) + (if 1 ≤ t then genFibNum t (n - t) else 0) := by
  rw [genFibNum]

@[simp]
theorem genFibNum_of_neg (t : ℕ) {n : ℤ} (hn : n < 0) : genFibNum t n = 0 := by
  rw [genFibNum_def]
  simp [hn]

@[simp]
theorem genFibNum_zero (t : ℕ) : genFibNum t 0 = 1 := by
  rw [genFibNum_def]
  simp

/-- Recurrence relation for `genFibNum` when `1 ≤ t`:
$f^{(t)}_n = f^{(t)}_{n-1} + f^{(t)}_{n-t} + \delta_{n,0}$ for all $n \in \mathbb{Z}$. -/
theorem genFibNum_rec {t : ℕ} (ht : 1 ≤ t) (n : ℤ) :
    genFibNum t n =
      genFibNum t (n - 1) + genFibNum t (n - t) + if n = 0 then 1 else 0 := by
  rcases lt_trichotomy n 0 with hn | rfl | hn
  · have hn1 : n - 1 < 0 := by omega
    have hnt : n - t < 0 := by omega
    have hne : n ≠ 0 := by omega
    simp [genFibNum_of_neg t hn, genFibNum_of_neg t hn1, genFibNum_of_neg t hnt, hne]
  · have h1 : (0 : ℤ) - 1 < 0 := by omega
    have hnt : (0 : ℤ) - t < 0 := by omega
    rw [genFibNum_zero, genFibNum_of_neg t h1, genFibNum_of_neg t hnt]
    simp
  · rw [genFibNum_def]
    have hnotneg : ¬ n < 0 := by omega
    have hne : n ≠ 0 := by omega
    simp [hnotneg, hne, ht]

/-- Evaluating $f^{(t)}_n(x)$ at $x = 1$ yields the $(1, t)$-bonacci number $f^{(t)}_n$. -/
theorem genFibPoly_eval_one {t : ℕ} (ht : 2 ≤ t) (n : ℤ) :
    (genFibPoly t n).eval 1 = (genFibNum t n : ℤ) := by
  by_cases hn : n < 0
  · simp [genFibPoly_of_neg t hn, genFibNum_of_neg t hn]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hn)
    clear hn
    induction k using Nat.strongRecOn with
    | ind m ih =>
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have ht1 : 1 ≤ t := by omega
        have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
        rw [genFibPoly_rec ht1 (m : ℤ), genFibNum_rec ht1 (m : ℤ)]
        simp only [hmZ, ↓reduceIte, add_zero, Polynomial.eval_add, Polynomial.eval_mul,
          Polynomial.eval_X, one_mul, Nat.cast_add]
        have h1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [h1, ih (m - 1) (by omega)]
        congr 1
        by_cases hmt : t ≤ m
        · have h2 : ((m : ℤ) - t) = ((m - t : ℕ) : ℤ) := by omega
          rw [h2, ih (m - t) (by omega)]
        · have hlt : (m : ℤ) - t < 0 := by omega
          simp [genFibPoly_of_neg t hlt, genFibNum_of_neg t hlt]

/-- The sum of the coefficients of $f^{(t)}_n(x)$ equals the $(1, t)$-bonacci number
$f^{(t)}_n$. -/
theorem sum_coeffs_genFibPoly {t : ℕ} (ht : 2 ≤ t) (n : ℤ) :
    (genFibPoly t n).sum (fun _ c ↦ c) = (genFibNum t n : ℤ) := by
  have heval : (genFibPoly t n).sum (fun _ c ↦ c) = (genFibPoly t n).eval 1 := by
    simp [Polynomial.eval_eq_sum]
  exact heval.trans (genFibPoly_eval_one ht n)

/-! ### Combinatorial Interpretation of Coefficients (`L:f=t`) -/

private lemma isCombTiling_one_iff_isBoardTiling {t n : ℕ} (ht : 2 ≤ t)
    (P : Finpartition (Finset.Icc 1 n)) :
    IsCombTiling 1 t n P ↔ P.IsBoardTiling ({1, t} : Set ℕ) := by
  rw [isCombTiling_iff, Finpartition.isBoardTiling_iff]
  constructor
  · intro hP I hI
    rcases (isCombTile_iff.mp (hP I hI)) with ⟨a, rfl⟩ | ⟨a, ha_eq⟩
    · have ha : 1 ≤ a := (Finset.mem_Icc.mp (P.le hI (Finset.mem_singleton_self a))).1
      exact ⟨Finpartition.isContiguousInterval_singleton ha, by simp⟩
    · subst ha_eq
      have ha_mem : a ∈ unitComb 1 t a := mem_unitComb_iff.mpr ⟨0, by omega, by simp⟩
      have ha : 1 ≤ a := (Finset.mem_Icc.mp (P.le hI ha_mem)).1
      rw [unitComb_one_eq_Icc (by omega : 1 ≤ t)]
      refine ⟨Finpartition.isContiguousInterval_Icc ha (by omega), ?_⟩
      simp [Nat.card_Icc]
      omega
  · intro hP I hI
    rcases hP I hI with ⟨hcont, hcard⟩
    rcases Finpartition.isContiguousInterval_iff.mp hcont with ⟨a, b, _, hab, hIeq⟩
    subst hIeq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Nat.card_Icc] at hcard
    rw [isCombTile_iff]
    rcases hcard with h1 | ht_eq
    · have hba : b = a := by omega
      rw [hba, Finset.Icc_self]
      exact Or.inl ⟨a, rfl⟩
    · have hbat : b = a + t - 1 := by omega
      rw [hbat, ← unitComb_one_eq_Icc (a := a) (by omega : 1 ≤ t)]
      exact Or.inr ⟨a, rfl⟩

private lemma parts_boardTilingOfWord_cons {Λ : Set ℕ} {n l : ℕ} {v : List ℕ}
    (hw : l :: v ∈ Finpartition.boardWords Λ n) :
    (Finpartition.boardTilingOfWord n (l :: v)).parts =
      insert (Finset.Icc 1 l)
        ((Finpartition.boardTilingOfWord (n - l) v).parts.image fun J ↦ J.image (· + l)) := by
  have hv := (Finpartition.cons_mem_boardWords_iff.mp hw).2.2.2
  have hw_univ := Finpartition.boardWords_mono (Set.subset_univ _) n hw
  have hv_univ := Finpartition.boardWords_mono (Set.subset_univ _) (n - l) hv
  ext I
  rw [Finpartition.mem_parts_boardTilingOfWord_iff hw_univ, Finset.mem_insert, Finset.mem_image]
  constructor
  · rintro ⟨u, l', v', hsplit, rfl⟩
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons.injEq, List.sum_nil, zero_add] at hsplit ⊢
      rcases hsplit with ⟨rfl, _⟩
      exact Or.inl rfl
    | cons a u₁ =>
      simp only [List.cons_append, List.cons.injEq] at hsplit
      rcases hsplit with ⟨rfl, hv_eq⟩
      refine Or.inr ⟨Finset.Icc (u₁.sum + 1) (u₁.sum + l'),
        (Finpartition.mem_parts_boardTilingOfWord_iff hv_univ).mpr ⟨u₁, l', v', hv_eq, rfl⟩, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_Icc, List.sum_cons]
      exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨x - l, ⟨by omega, by omega⟩, by omega⟩⟩
  · rintro (rfl | ⟨J, hJ, rfl⟩)
    · exact ⟨[], l, v, rfl, by simp⟩
    · rcases (Finpartition.mem_parts_boardTilingOfWord_iff hv_univ).mp hJ with
        ⟨u₁, l', v', rfl, rfl⟩
      refine ⟨l :: u₁, l', v', rfl, ?_⟩
      ext x
      simp only [Finset.mem_image, Finset.mem_Icc, List.sum_cons]
      exact ⟨fun ⟨y, ⟨hy1, hy2⟩, hyx⟩ ↦ ⟨by omega, by omega⟩,
        fun ⟨hx1, hx2⟩ ↦ ⟨x - l, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma combCount_boardTilingOfWord {Λ : Set ℕ} :
    ∀ (w : List ℕ) (n t : ℕ), w ∈ Finpartition.boardWords Λ n →
      combCount t (Finpartition.boardTilingOfWord n w) = w.count t
  | [], n, t, hw => by
    have hn : n = 0 := (Finpartition.mem_boardWords.mp hw).1.symm
    subst hn
    rw [combCount_def,
      (Finpartition.boardTilingOfWord 0 []).parts_eq_empty_iff.mpr (by simp)]
    simp
  | l :: v, n, t, hw => by
    rcases Finpartition.cons_mem_boardWords_iff.mp hw with ⟨hl1, _, _, hv⟩
    let Q := Finpartition.boardTilingOfWord (n - l) v
    have hnotMem :
        Finset.Icc 1 l ∉ Q.parts.image (fun J : Finset ℕ ↦ J.image (· + l)) := by
      rw [Finset.mem_image]
      rintro ⟨J, hJ, hEq⟩
      have h1_mem : 1 ∈ Finset.Icc 1 l := Finset.mem_Icc.mpr ⟨le_rfl, hl1⟩
      rw [← hEq, Finset.mem_image] at h1_mem
      rcases h1_mem with ⟨y, hyJ, hyEq⟩
      have hy1 : 1 ≤ y := (Finset.mem_Icc.mp (Q.le hJ hyJ)).1
      omega
    have hinj : Function.Injective (fun J : Finset ℕ ↦ J.image (· + l)) :=
      Finset.image_injective (add_left_injective l)
    have hcard_map :
        #((Q.parts.image (fun J : Finset ℕ ↦ J.image (· + l))).filter fun I ↦ #I = t) =
          #(Q.parts.filter fun J ↦ #J = t) := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ hinj]
      refine congrArg Finset.card (Finset.filter_congr fun J _ ↦ ?_)
      rw [Finset.card_image_of_injective J (add_left_injective l)]
    have hcard_Icc : #(Finset.Icc 1 l) = l := by
      rw [Nat.card_Icc]
      omega
    rw [combCount_def, parts_boardTilingOfWord_cons hw, Finset.filter_insert, hcard_Icc]
    split_ifs with hlt
    · subst hlt
      rw [Finset.card_insert_of_notMem (fun h ↦ hnotMem (Finset.mem_filter.mp h).1),
        hcard_map, ← combCount_def, combCount_boardTilingOfWord v (n - l) l hv,
        List.count_cons_self]
    · rw [hcard_map, ← combCount_def, combCount_boardTilingOfWord v (n - l) t hv,
        List.count_cons_of_ne hlt]

private lemma ch_one_eq_card_boardWords_filter {t : ℕ} (ht : 2 ≤ t) (n k : ℕ) :
    ch 1 t n k =
      #((Finpartition.boardWords ({1, t} : Set ℕ) n).filter fun w ↦ w.count t = k) := by
  rw [ch_ofNat]
  let e := Finpartition.boardTilingsEquivWords ({1, t} : Set ℕ) n
  refine Finset.card_bij
    (fun P hP ↦ (e ⟨P, (isCombTiling_one_iff_isBoardTiling ht P).mp
      (mem_boardCombTilings_iff.mp hP).1⟩).1)
    ?_ ?_ ?_
  · intro P hP
    rcases mem_boardCombTilings_iff.mp hP with ⟨hcomb, hcnt⟩
    have hboard := (isCombTiling_one_iff_isBoardTiling ht P).mp hcomb
    have hw_eq : (e ⟨P, hboard⟩).1 = Finpartition.wordOfBoardTiling P :=
      Finpartition.coe_boardTilingsEquivWords_apply ⟨P, hboard⟩
    have hw_mem : Finpartition.wordOfBoardTiling P ∈ Finpartition.boardWords ({1, t} : Set ℕ) n :=
      Finpartition.wordOfBoardTiling_mem_boardWords hboard
    have hcount := combCount_boardTilingOfWord (Finpartition.wordOfBoardTiling P) n t hw_mem
    rw [Finpartition.boardTilingOfWord_wordOfBoardTiling hboard] at hcount
    refine Finset.mem_filter.mpr ⟨(e ⟨P, hboard⟩).2, ?_⟩
    rw [hw_eq]
    exact hcount.symm.trans hcnt
  · intro P₁ hP₁ P₂ hP₂ hEq
    exact congrArg Subtype.val (e.injective (Subtype.ext hEq))
  · intro w hw
    rcases Finset.mem_filter.mp hw with ⟨hw_mem, hw_cnt⟩
    let P := (e.symm ⟨w, hw_mem⟩).1
    have hboard : P.IsBoardTiling ({1, t} : Set ℕ) := (e.symm ⟨w, hw_mem⟩).2
    have hcomb : IsCombTiling 1 t n P := (isCombTiling_one_iff_isBoardTiling ht P).mpr hboard
    have hP_eq : P = Finpartition.boardTilingOfWord n w :=
      Finpartition.coe_boardTilingsEquivWords_symm_apply ⟨w, hw_mem⟩
    have hcnt : combCount t P = k := by
      rw [hP_eq, combCount_boardTilingOfWord w n t hw_mem, hw_cnt]
    refine ⟨P, mem_boardCombTilings_iff.mpr ⟨hcomb, hcnt⟩, ?_⟩
    exact congrArg Subtype.val (e.apply_symm_apply ⟨w, hw_mem⟩)

private lemma boardWords_one_pair_split {t n : ℕ} (ht : 2 ≤ t) (hn : 1 ≤ n) (w : List ℕ) :
    w ∈ Finpartition.boardWords ({1, t} : Set ℕ) n ↔
      (∃ v ∈ Finpartition.boardWords ({1, t} : Set ℕ) (n - 1), w = 1 :: v) ∨
      (t ≤ n ∧ ∃ v ∈ Finpartition.boardWords ({1, t} : Set ℕ) (n - t), w = t :: v) := by
  constructor
  · intro hw
    cases w with
    | nil =>
      have hsum := (Finpartition.mem_boardWords.mp hw).1
      simp only [List.sum_nil] at hsum
      omega
    | cons l v =>
      rcases Finpartition.cons_mem_boardWords_iff.mp hw with ⟨_, hln, hl_mem, hv⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hl_mem
      rcases hl_mem with rfl | rfl
      · exact Or.inl ⟨v, hv, rfl⟩
      · exact Or.inr ⟨hln, v, hv, rfl⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨htn, v, hv, rfl⟩)
    · exact Finpartition.cons_mem_boardWords_iff.mpr ⟨le_rfl, hn, by simp, hv⟩
    · exact Finpartition.cons_mem_boardWords_iff.mpr ⟨by omega, htn, by simp, hv⟩

private lemma coeff_genFibPoly_eq_card_boardWords_filter {t : ℕ} (ht : 2 ≤ t) :
    ∀ n k : ℕ, (genFibPoly t n).coeff k =
      (#((Finpartition.boardWords ({1, t} : Set ℕ) n).filter fun w ↦ w.count t = k) : ℤ) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind m ih =>
    intro k
    rcases eq_or_ne m 0 with rfl | hm
    · simp only [Nat.cast_zero, genFibPoly_zero, Finpartition.boardWords_zero,
        Finset.filter_singleton]
      split_ifs with hcnt
      · simp only [List.count_nil] at hcnt
        subst hcnt
        simp
      · have hk : k ≠ 0 := fun h ↦ hcnt (by simp [h])
        simp [Polynomial.coeff_one, hk]
    · have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero hm
      have ht1 : 1 ≤ t := by omega
      have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
      rw [genFibPoly_rec ht1 (m : ℤ)]
      simp only [hmZ, ↓reduceIte, add_zero, Polynomial.coeff_add]
      have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
      let W : ℕ → ℕ → Finset (List ℕ) := fun len cnt ↦
        (Finpartition.boardWords ({1, t} : Set ℕ) len).filter fun w ↦ w.count t = cnt
      let S₁ : Finset (List ℕ) := (W (m - 1) k).image (List.cons 1)
      have h1_ne_t : (1 : ℕ) ≠ t := by omega
      have hcard_S₁ : #S₁ = #(W (m - 1) k) :=
        Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
      cases k with
      | zero =>
        rw [Polynomial.coeff_X_mul_zero, add_zero, hm1, ih (m - 1) (by omega) 0]
        have hW_eq : W m 0 = S₁ := by
          ext w
          simp only [W, S₁, Finset.mem_filter, Finset.mem_image,
            boardWords_one_pair_split ht hm_pos]
          constructor
          · rintro ⟨(⟨v, hv, rfl⟩ | ⟨_, v, hv, rfl⟩), hcnt⟩
            · exact ⟨v, ⟨hv, by simpa [List.count_cons, h1_ne_t] using hcnt⟩, rfl⟩
            · simp at hcnt
          · rintro ⟨v, ⟨hv, hcnt⟩, rfl⟩
            exact ⟨Or.inl ⟨v, hv, rfl⟩, by simpa [List.count_cons, h1_ne_t] using hcnt⟩
        change (#(W (m - 1) 0) : ℤ) = (#(W m 0) : ℤ)
        rw [hW_eq, hcard_S₁]
      | succ k' =>
        rw [Polynomial.coeff_X_mul, hm1, ih (m - 1) (by omega) (k' + 1)]
        by_cases hmt : t ≤ m
        · have hmtZ : ((m : ℤ) - t) = ((m - t : ℕ) : ℤ) := by omega
          rw [hmtZ, ih (m - t) (by omega) k']
          let S₂ : Finset (List ℕ) := (W (m - t) k').image (List.cons t)
          have hcard_S₂ : #S₂ = #(W (m - t) k') :=
            Finset.card_image_of_injective _ fun _ _ h ↦ (List.cons.inj h).2
          have hdisj : Disjoint S₁ S₂ := by
            rw [Finset.disjoint_left]
            intro w hw₁ hw₂
            rcases Finset.mem_image.mp hw₁ with ⟨v₁, _, rfl⟩
            rcases Finset.mem_image.mp hw₂ with ⟨v₂, _, hEq⟩
            exact h1_ne_t (List.cons.inj hEq).1.symm
          have hW_eq : W m (k' + 1) = S₁ ∪ S₂ := by
            ext w
            simp only [W, S₁, S₂, Finset.mem_union, Finset.mem_filter, Finset.mem_image,
              boardWords_one_pair_split ht hm_pos]
            constructor
            · rintro ⟨(⟨v, hv, rfl⟩ | ⟨_, v, hv, rfl⟩), hcnt⟩
              · exact Or.inl ⟨v, ⟨hv, by simpa [List.count_cons, h1_ne_t] using hcnt⟩, rfl⟩
              · exact Or.inr ⟨v, ⟨hv, by simpa [List.count_cons] using hcnt⟩, rfl⟩
            · rintro (⟨v, ⟨hv, hcnt⟩, rfl⟩ | ⟨v, ⟨hv, hcnt⟩, rfl⟩)
              · exact ⟨Or.inl ⟨v, hv, rfl⟩, by simpa [List.count_cons, h1_ne_t] using hcnt⟩
              · exact ⟨Or.inr ⟨hmt, v, hv, rfl⟩, by simpa [List.count_cons] using hcnt⟩
          change (#(W (m - 1) (k' + 1)) : ℤ) + (#(W (m - t) k') : ℤ) =
            (#(W m (k' + 1)) : ℤ)
          rw [hW_eq, Finset.card_union_of_disjoint hdisj, hcard_S₁, hcard_S₂, Nat.cast_add]
        · have hltZ : (m : ℤ) - t < 0 := by omega
          rw [genFibPoly_of_neg t hltZ, Polynomial.coeff_zero, add_zero]
          have hW_eq : W m (k' + 1) = S₁ := by
            ext w
            simp only [W, S₁, Finset.mem_filter, Finset.mem_image,
              boardWords_one_pair_split ht hm_pos]
            constructor
            · rintro ⟨(⟨v, hv, rfl⟩ | ⟨ht_le, _⟩), hcnt⟩
              · exact ⟨v, ⟨hv, by simpa [List.count_cons, h1_ne_t] using hcnt⟩, rfl⟩
              · exact (hmt ht_le).elim
            · rintro ⟨v, ⟨hv, hcnt⟩, rfl⟩
              exact ⟨Or.inl ⟨v, hv, rfl⟩, by simpa [List.count_cons, h1_ne_t] using hcnt⟩
          change (#(W (m - 1) (k' + 1)) : ℤ) = (#(W m (k' + 1)) : ℤ)
          rw [hW_eq, hcard_S₁]

/-- For `2 ≤ t` and `n, k : ℕ`, the coefficient $[x^k] f^{(t)}_n(x)$ equals
$\binom{n}{k}_{1,t}$, the number of tilings of an $n$-board with squares and $t$-ominoes
using exactly $k$ $t$-ominoes. -/
theorem coeff_genFibPoly_eq_ch_one {t : ℕ} (ht : 2 ≤ t) (n k : ℕ) :
    (genFibPoly t n).coeff k = (ch 1 t n k : ℤ) := by
  rw [coeff_genFibPoly_eq_card_boardWords_filter ht n k, ch_one_eq_card_boardWords_filter ht n k]

/-! ### Binomial Coefficient Formula for Generalized Fibonacci Polynomials -/

/-- Closed-form binomial coefficient formula for $(1, t)$-bonacci polynomials: for `2 ≤ t` and
`n, s : ℕ`, $[x^s] f^{(t)}_n(x) = \binom{n - (t - 1)s}{s}$ when $(t - 1)s \le n$ and `0`
otherwise. -/
theorem coeff_genFibPoly_eq_choose {t : ℕ} (ht : 2 ≤ t) (n s : ℕ) :
    (genFibPoly t n).coeff s =
      if n < (t - 1) * s then 0 else (Nat.choose (n - (t - 1) * s) s : ℤ) := by
  induction n using Nat.strongRecOn generalizing s with
  | ind m ih =>
    cases s with
    | zero =>
      simp only [mul_zero, Nat.not_lt_zero, ↓reduceIte, Nat.choose_zero_right, Nat.cast_one]
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      · have ht1 : 1 ≤ t := by omega
        have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
        rw [genFibPoly_rec ht1 (m : ℤ)]
        simp only [hmZ, ↓reduceIte, add_zero, Polynomial.coeff_add, Polynomial.coeff_X_mul_zero]
        have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hm1, ih (m - 1) (by omega) 0]
        simp
    | succ s' =>
      rcases eq_or_ne m 0 with rfl | hm
      · have hpos : 0 < (t - 1) * (s' + 1) := by
          have ht1 : 0 < t - 1 := by omega
          exact Nat.mul_pos ht1 (Nat.succ_pos s')
        simp [Polynomial.coeff_one, hpos]
      · have ht1 : 1 ≤ t := by omega
        have hmZ : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm
        rw [genFibPoly_rec ht1 (m : ℤ)]
        simp only [hmZ, ↓reduceIte, add_zero, Polynomial.coeff_add, Polynomial.coeff_X_mul]
        have hm1 : ((m : ℤ) - 1) = ((m - 1 : ℕ) : ℤ) := by omega
        rw [hm1, ih (m - 1) (by omega) (s' + 1)]
        by_cases hmt : t ≤ m
        · have hmtZ : ((m : ℤ) - t) = ((m - t : ℕ) : ℤ) := by omega
          rw [hmtZ, ih (m - t) (by omega) s']
          have hmul_succ : (t - 1) * (s' + 1) = (t - 1) * s' + (t - 1) := by ring
          by_cases hlt : m < (t - 1) * (s' + 1)
          · have hlt1 : m - 1 < (t - 1) * (s' + 1) := by omega
            have hlt2 : m - t < (t - 1) * s' := by omega
            simp [hlt, hlt1, hlt2]
          · have hle : (t - 1) * (s' + 1) ≤ m := not_lt.mp hlt
            rw [ite_eq_right hlt]
            rcases eq_or_lt_of_le hle with heq | hstrict
            · have hlt1 : m - 1 < (t - 1) * (s' + 1) := by omega
              have hlt2 : m - t < (t - 1) * s' := by omega
              rw [ite_eq_left hlt1, ite_eq_left hlt2, ← heq, Nat.sub_self, Nat.choose_zero_succ]
              simp
            · have hle1 : ¬ (m - 1 < (t - 1) * (s' + 1)) := by omega
              have hle2 : ¬ (m - t < (t - 1) * s') := by omega
              rw [ite_eq_right hle1, ite_eq_right hle2]
              set M := m - (t - 1) * (s' + 1)
              have hM_pos : 1 ≤ M := by omega
              have hsub1 : m - 1 - (t - 1) * (s' + 1) = M - 1 := by omega
              have hsub2 : m - t - (t - 1) * s' = M - 1 := by omega
              have hM_eq : M = (M - 1) + 1 := (Nat.sub_add_cancel hM_pos).symm
              rw [hsub1, hsub2]
              conv_rhs => rw [hM_eq, Nat.choose_succ_succ]
              push_cast
              ring
        · have hltZ : (m : ℤ) - t < 0 := by omega
          rw [genFibPoly_of_neg t hltZ, Polynomial.coeff_zero, add_zero]
          by_cases hlt : m < (t - 1) * (s' + 1)
          · have hlt1 : m - 1 < (t - 1) * (s' + 1) := by omega
            simp [hlt, hlt1]
          · have hle : (t - 1) * (s' + 1) ≤ m := not_lt.mp hlt
            have hs0 : s' = 0 := by
              by_contra hs_ne
              have h2 : 2 ≤ s' + 1 := by omega
              have htm : t ≤ m := calc
                t ≤ 2 * (t - 1) := by omega
                _ ≤ (s' + 1) * (t - 1) := Nat.mul_le_mul_right (t - 1) h2
                _ = (t - 1) * (s' + 1) := Nat.mul_comm _ _
                _ ≤ m := hle
              exact hmt htm
            subst hs0
            have hm_eq : m = t - 1 := by omega
            have hlt1 : m - 1 < (t - 1) * (0 + 1) := by omega
            rw [ite_eq_left hlt1, ite_eq_right hlt, hm_eq]
            simp

/-! ### Polynomial Identity for Two-Parameter Triangles (`T:poly` and `I:adiagsum`) -/

private lemma coeff_fin_prod :
    ∀ (m : ℕ) (P : Fin m → Polynomial ℤ) (k : ℕ),
      (∏ i : Fin m, P i).coeff k =
        ∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
          ∏ i : Fin m, (P i).coeff (f i).val
  | 0, P, k => by
    simp only [Fin.prod_univ_zero, Polynomial.coeff_one]
    have huniv : (Finset.univ : Finset (Fin 0 → Fin (k + 1))) = {Fin.elim0} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      ext i
      exact Fin.elim0 i
    rw [huniv, Finset.filter_singleton]
    by_cases hk : k = 0
    · subst hk
      simp
    · have hfalse : ¬ (∑ i : Fin 0, (Fin.elim0 i : Fin (k + 1)).val = k) := by
        simp [Ne.symm hk]
      rw [ite_eq_right hfalse, ite_eq_right hk]
      simp
  | m + 1, P, k => by
    rw [Fin.prod_univ_succ, Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ (P 0).coeff a * (∏ i : Fin m, P i.succ).coeff b),
      Nat.succ_eq_add_one]
    simp_rw [coeff_fin_prod m (fun i ↦ P i.succ), Finset.mul_sum]
    trans (∑ x ∈ (Finset.range (k + 1)).sigma (fun a ↦
        (Finset.univ : Finset (Fin m → Fin (k - a + 1))).filter
          (fun g ↦ ∑ i, (g i).val = k - a)),
      (P 0).coeff x.1 * ∏ i : Fin m, (P i.succ).coeff (x.2 i).val)
    · exact Finset.sum_sigma' (Finset.range (k + 1))
        (fun a ↦ (Finset.univ : Finset (Fin m → Fin (k - a + 1))).filter
          (fun g ↦ ∑ i, (g i).val = k - a))
        (fun a g ↦ (P 0).coeff a * ∏ i : Fin m, (P i.succ).coeff (g i).val)
    let f_map : (a : ℕ) × (Fin m → Fin (k - a + 1)) → Fin (m + 1) → Fin (k + 1) :=
      fun x ↦ if h : x.1 ≤ k then
        Fin.cons ⟨x.1, Nat.lt_succ_of_le h⟩ fun i ↦ ⟨(x.2 i).val, by omega⟩
      else fun _ ↦ 0
    refine Finset.sum_bij (fun x _ ↦ f_map x) ?_ ?_ ?_ ?_
    · rintro ⟨a, g⟩ hmem
      rcases Finset.mem_sigma.mp hmem with ⟨ha, hg⟩
      have hak : a ≤ k := Finset.mem_range_succ_iff.mp ha
      have hg_sum : ∑ i : Fin m, (g i).val = k - a := (Finset.mem_filter.mp hg).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      simp only [f_map, dite_eq_left hak]
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [hg_sum]
      omega
    · rintro ⟨a₁, g₁⟩ hmem₁ ⟨a₂, g₂⟩ hmem₂ hEq
      have hak₁ : a₁ ≤ k := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem₁).1
      have hak₂ : a₂ ≤ k := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem₂).1
      simp only [f_map, dite_eq_left hak₁, dite_eq_left hak₂] at hEq
      have ha12 : a₁ = a₂ := by
        have h0 := congrArg (fun f : Fin (m + 1) → Fin (k + 1) ↦ (f 0).val) hEq
        simpa using h0
      subst ha12
      congr 1
      ext i
      have hi := congrArg (fun f : Fin (m + 1) → Fin (k + 1) ↦ (f i.succ).val) hEq
      simpa using hi
    · intro f hf
      rcases Finset.mem_filter.mp hf with ⟨_, hf_sum⟩
      rw [Fin.sum_univ_succ] at hf_sum
      have hf0 : (f 0).val ≤ k := by omega
      let g : Fin m → Fin (k - (f 0).val + 1) := fun i ↦ ⟨(f i.succ).val, by
        have hle_sum : (f i.succ).val ≤ ∑ j : Fin m, (f j.succ).val :=
          Finset.single_le_sum_of_canonicallyOrdered
            (f := fun j : Fin m ↦ (f j.succ).val) (Finset.mem_univ i)
        omega⟩
      have hg_sum : ∑ i : Fin m, (g i).val = k - (f 0).val := by
        simp only [g]
        omega
      refine ⟨⟨(f 0).val, g⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range_succ_iff.mpr hf0,
          Finset.mem_filter.mpr ⟨Finset.mem_univ g, hg_sum⟩⟩, ?_⟩
      simp only [f_map, dite_eq_left hf0]
      ext i
      refine Fin.cases rfl (fun j ↦ rfl) i
    · rintro ⟨a, g⟩ hmem
      have hak : a ≤ k := Finset.mem_range_succ_iff.mp (Finset.mem_sigma.mp hmem).1
      simp only [f_map, dite_eq_left hak]
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]

private lemma prod_ite_fin (m r : ℕ) (hr : r ≤ m) (p q : Polynomial ℤ) :
    (∏ i : Fin m, if i.val < r then p else q) = q ^ (m - r) * p ^ r := by
  rw [Finset.prod_ite]
  have hcard_lt : #(Finset.univ.filter (fun i : Fin m ↦ i.val < r)) = r := by
    conv_rhs => rw [← Fintype.card_fin r, ← Finset.card_univ]
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (congrArg (Fin.val : Fin r → ℕ) h))
      (fun x _ ↦ ⟨⟨x.val, lt_of_lt_of_le x.isLt hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.isLt⟩, Fin.ext rfl⟩)
  have hcard_sum :
      #(Finset.univ.filter (fun i : Fin m ↦ i.val < r)) +
        #(Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < r)) = m := by
    rw [Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hcard_ge : #(Finset.univ.filter (fun i : Fin m ↦ ¬ i.val < r)) = m - r := by omega
  rw [Finset.prod_const, Finset.prod_const, hcard_lt, hcard_ge, mul_comm]

/-- For `1 ≤ m`, `2 ≤ t`, `r < m`, and `j, k : ℕ`,
$\langle mj + r - (t - 1)k \mid k \rangle_{m,t} = [x^k] (f^{(t)}_j(x))^{m-r}
(f^{(t)}_{j+1}(x))^r$. -/
theorem chb_eq_coeff_pow_mul {m t r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hr : r < m) (j k : ℕ) :
    (chb m t ((m : ℤ) * j + r - ((t : ℤ) - 1) * k) k : ℤ) =
      ((genFibPoly t j) ^ (m - r) * (genFibPoly t (j + 1)) ^ r).coeff k := by
  have hch := ch_eq_chb_int hm ht ((m : ℤ) * j + r) k
  rw [← hch, ch_eq_sum_prod_omino hm ht (Nat.le_of_lt hr) k]
  push_cast
  have hprod_eq :
      (∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
        ∏ i : Fin m, (ch 1 t (if i.val < r then j + 1 else j) (f i).val : ℤ)) =
      ∑ f ∈ (Finset.univ : Finset (Fin m → Fin (k + 1))).filter (fun f ↦ ∑ i, (f i).val = k),
        ∏ i : Fin m,
          (if i.val < r then genFibPoly t (j + 1) else genFibPoly t j).coeff (f i).val := by
    refine Finset.sum_congr rfl fun f _ ↦ Finset.prod_congr rfl fun i _ ↦ ?_
    split_ifs with hir
    · have hj1 : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; rfl
      rw [hj1, ← coeff_genFibPoly_eq_ch_one ht (j + 1) (f i).val]
    · rw [← coeff_genFibPoly_eq_ch_one ht j (f i).val]
  rw [hprod_eq, ← coeff_fin_prod m
    (fun i : Fin m ↦ if i.val < r then genFibPoly t (j + 1) else genFibPoly t j) k,
    prod_ite_fin m r (Nat.le_of_lt hr) (genFibPoly t (j + 1)) (genFibPoly t j)]

/-- For `1 ≤ m`, `2 ≤ t`, `r < m`, and `j : ℕ`, the sum of the $(mj + r)$-th
$(1, t - 1)$-antidiagonal of $\langle n \mid k \rangle_{m,t}$ equals
$(f^{(t)}_j)^{m-r} (f^{(t)}_{j+1})^r$. -/
theorem sum_chb_antidiag_eq_pow_mul {m t r : ℕ} (hm : 1 ≤ m) (ht : 2 ≤ t) (hr : r < m)
    (j : ℕ) :
    ∑ k ∈ Finset.range ((m * j + r) / t + 1),
        chb m t ((m : ℤ) * j + r - ((t : ℤ) - 1) * k) k =
      (genFibNum t j) ^ (m - r) * (genFibNum t (j + 1)) ^ r := by
  let F : Polynomial ℤ := (genFibPoly t j) ^ (m - r) * (genFibPoly t (j + 1)) ^ r
  have hcoeff : ∀ k : ℕ,
      (chb m t ((m : ℤ) * j + r - ((t : ℤ) - 1) * k) k : ℤ) = F.coeff k :=
    fun k ↦ chb_eq_coeff_pow_mul hm ht hr j k
  have hsupp : F.support ⊆ Finset.range ((m * j + r) / t + 1) := by
    intro k hk
    rw [Polynomial.mem_support_iff] at hk
    rw [Finset.mem_range]
    by_contra hnot
    have hdiv : (m * j + r) / t < k := by omega
    have ht_pos : 0 < t := by omega
    have hmul : m * j + r < k * t := (Nat.div_lt_iff_lt_mul ht_pos).mp hdiv
    have hzero : ch m t (m * j + r) k = 0 := ch_eq_zero_of_lt_mul hm ht hmul
    have hch := ch_eq_chb_int hm ht ((m : ℤ) * j + r) k
    rw [hzero] at hch
    have hck : F.coeff k = 0 := by
      rw [← hcoeff k, ← hch]
      rfl
    exact hk hck
  have hsumZ :
      (∑ k ∈ Finset.range ((m * j + r) / t + 1),
          (chb m t ((m : ℤ) * j + r - ((t : ℤ) - 1) * k) k : ℤ)) =
        ((genFibNum t j : ℤ) ^ (m - r) * (genFibNum t (j + 1) : ℤ) ^ r) := by
    simp_rw [hcoeff]
    rw [← Finset.sum_subset hsupp (fun k _ hk_not ↦ Polynomial.notMem_support_iff.mp hk_not)]
    have heval_sum : ∑ k ∈ F.support, F.coeff k = F.eval 1 := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
      simp
    rw [heval_sum]
    simp only [F, Polynomial.eval_mul, Polynomial.eval_pow, genFibPoly_eval_one ht]
  exact_mod_cast hsumZ

end Papers.arxiv_2209_01377

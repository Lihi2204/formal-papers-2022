module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Perling, "Unfocused notes on the
   Markoff equation and T-Singularities", arXiv:2210.12982, https://arxiv.org/abs/2210.12982.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2210_12982.TSingularityCF
import Mathlib.Data.List.Chain
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Continued Fractions on Fibonacci/Pell Branches, Partial Quotients, and Flip Symmetry

Section 7, Part IB (lines 1846–2035) of Markus Perling, *Unfocused notes on the Markoff equation
and T-Singularities* (`arXiv:2210.12982v1`), plus reversal-sum flip symmetry (Prop. 7.5,
Cor. 7.6, Cor. 7.7).

## Main declarations & source correspondence
- Cyclic repetition & insertion: `cyclicRepeat`, `insertAt1`, `example_fib_cf_list`,
  `example_pell_cf_list`.
- Branch/mutated CFs & flip sum: `fib_branch_split`, `tSingCF_fibonacci_branch`,
  `pell_branch_split`, `tSingCF_pell_branch`, `tSingCF_fibonacci_rightMut`, `tSingCF_pell_leftMut`,
  `tSingCF_zipWith_add_reverse_flip`.
- Partial quotients & subtrees: `mem_tSingCF_subset`, `isChain_ne_tSingCF`, `tSingCF_pell_subtree`,
  `four_mem_tSingCF_iff`, `five_mem_tSingCF_iff`, `tSingCF_f_eq_five_entries`,
  `tSingCF_pell_subtree_iff`, `tSingCF_pell_subtree_or_root_iff`, `tSingCF_fibonacci_subtree_iff`,
  `cor_7_7_paper_counterexample`.

## Formalization Notes
- Corollary 7.7(iii)–(iv) (`arXiv:2210.12982v1`, lines 1961–1975): `p = .L :: replicate k .R`
  (`k ≥ 1`, e.g. `(13, 194, 5)` with `[6, 3, 1, 6, 8, 1, 3, 6]`) is in the `(1, 13, 5)` subtree
  with `g > 13` yet has entries in `{1, 3, 6, 8}`, refuting `(iii)` and `(iv)`.
  For `(iv)`, `tSingCF_pell_subtree_iff` assumes `p ≠ []` and `(markoffAt p).f ≠ 5`, while
  `tSingCF_pell_subtree_or_root_iff` includes the root `(1, 5, 2)` (`tSingCF = [6, 4]`) under
  `(markoffAt p).f ≠ 5` alone.
-/
public section
namespace Papers.arxiv_2210_12982
open GenContFract List RegularMarkoffTriple
/-! ### 1. Cyclic Repetition and 1-Indexed Insertion -/
section
variable {α : Type*}
section
variable [Inhabited α]
/-- Prefix of length `n` obtained by repeating `a` cyclically (`b_k = a_{k mod m}`). -/
@[expose] def cyclicRepeat (a : List α) (n : ℕ) : List α := (range n).map fun k ↦ a[k % a.length]!
/-- Defining equation for `cyclicRepeat`. -/
theorem cyclicRepeat_def (a : List α) (n : ℕ) :
    cyclicRepeat a n = (range n).map fun k ↦ a[k % a.length]! := rfl
/-- Zero-length cyclic repetition is empty. -/
@[simp] theorem cyclicRepeat_zero (a : List α) : cyclicRepeat a 0 = [] := rfl
/-- Appending one more element to `cyclicRepeat a n`. -/
theorem cyclicRepeat_succ (a : List α) (n : ℕ) : cyclicRepeat a (n + 1) =
    cyclicRepeat a n ++ [a[n % a.length]!] := by simp [cyclicRepeat, range_succ]
/-- Length of `cyclicRepeat a n` is `n`. -/
@[simp] theorem cyclicRepeat_length (a : List α) (n : ℕ) : (cyclicRepeat a n).length = n := by
  simp [cyclicRepeat]
/-- Indexing into `cyclicRepeat a n` when `a` is nonempty reduces modulo `a.length`. -/
@[simp] theorem cyclicRepeat_getElem {a : List α} {n k : ℕ} (ha : a ≠ [])
    (hk : k < (cyclicRepeat a n).length) :
    (cyclicRepeat a n)[k] = a[k % a.length]'(Nat.mod_lt k (length_pos_of_ne_nil ha)) := by
  simp [cyclicRepeat, Nat.mod_lt k (length_pos_of_ne_nil ha)]
/-- Shifting `cyclicRepeat [x, y] (n + 1)` from the front swaps `x` and `y`. -/
@[simp] theorem cyclicRepeat_pair_succ (x y : α) (n : ℕ) :
    cyclicRepeat [x, y] (n + 1) = x :: cyclicRepeat [y, x] n :=
  ext_getElem (by simp) fun i hi1 _ ↦ by
    rcases i with _ | j; · simp [cyclicRepeat]
    rw [cyclicRepeat_getElem (by simp) hi1, getElem_cons_succ,
      cyclicRepeat_getElem (by simp) (by simp at hi1 ⊢; omega)]
    rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
      simp [show (j + 1) % 2 = (j % 2 + 1) % 2 by omega, h]
/-- Two-step unfolding `cyclicRepeat [x, y] (n + 2) = x :: y :: cyclicRepeat [x, y] n`. -/
theorem cyclicRepeat_pair_add_two (x y : α) (n : ℕ) : cyclicRepeat [x, y] (n + 2) =
    x :: y :: cyclicRepeat [x, y] n := by rw [cyclicRepeat_pair_succ, cyclicRepeat_pair_succ]
/-- Odd-length `cyclicRepeat [x, y] (2 * k + 1)` is a palindrome. -/
theorem cyclicRepeat_pair_odd_reverse (x y : α) (k : ℕ) :
    (cyclicRepeat [x, y] (2 * k + 1)).reverse = cyclicRepeat [x, y] (2 * k + 1) :=
  ext_getElem (by simp) fun i _ hi2 ↦ by
    have hi : i < 2 * k + 1 := by simpa using hi2
    rw [getElem_reverse, cyclicRepeat_getElem (by simp) (by simp),
      cyclicRepeat_getElem (by simp) hi2]
    simp only [cyclicRepeat_length, length_cons, length_nil]; congr 1; omega
/-- Even-length `cyclicRepeat [x, y] (2 * k)` reverses to `cyclicRepeat [y, x] (2 * k)`. -/
theorem cyclicRepeat_pair_even_reverse (x y : α) (k : ℕ) :
    (cyclicRepeat [x, y] (2 * k)).reverse = cyclicRepeat [y, x] (2 * k) :=
  ext_getElem (by simp) fun i _ hi2 ↦ by
    have hi : i < 2 * k := by simpa using hi2
    rw [getElem_reverse, cyclicRepeat_getElem (by simp) (by simp; omega),
      cyclicRepeat_getElem (by simp) hi2]
    simp only [cyclicRepeat_length, length_cons, length_nil]; rcases k with _ | k; · simp at hi
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      simp [show (2 * (k + 1) - 1 - i) % 2 = 1 - i % 2 by omega, h]
end
/-- 1-indexed insertion of `x` at position `k` (`a.take (k - 1) ++ [x] ++ a.drop (k - 1)`). -/
@[expose] def insertAt1 (x : α) (k : ℕ) (a : List α) : List α :=
  a.take (k - 1) ++ [x] ++ a.drop (k - 1)
/-- Defining equation for `insertAt1`. -/
theorem insertAt1_def (x : α) (k : ℕ) (a : List α) :
    insertAt1 x k a = a.take (k - 1) ++ [x] ++ a.drop (k - 1) := rfl
/-- Length of `insertAt1 x k a` is `a.length + 1`. -/
@[simp] theorem insertAt1_length (x : α) (k : ℕ) (a : List α) :
    (insertAt1 x k a).length = a.length + 1 := by
  simp only [insertAt1, length_append, length_take, length_singleton, length_drop]; omega
/-- Inserting at position `1` prepends `x`. -/
@[simp] theorem insertAt1_one (x : α) (a : List α) : insertAt1 x 1 a = x :: a := by simp [insertAt1]
/-- Inserting at position `k + 2` into `y :: a` recurses into `a` at `k + 1`. -/
@[simp] theorem insertAt1_succ_succ_cons (x y : α) (k : ℕ) (a : List α) :
    insertAt1 x (k + 2) (y :: a) = y :: insertAt1 x (k + 1) a := by simp [insertAt1]
end
private lemma cyc_take (a : List ℕ) {m n : ℕ} (h : m ≤ n) : (cyclicRepeat a n).take m =
    cyclicRepeat a m := by simp [cyclicRepeat, ← map_take, take_range, min_eq_left h]
private lemma mem_cyc_pair {x y z n : ℕ} (hz : z ∈ cyclicRepeat [x, y] n) : z = x ∨ z = y := by
  obtain ⟨i, hi, rfl⟩ := getElem_of_mem hz; rw [cyclicRepeat_getElem (by simp) hi]
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
private lemma ins_rev_pal (x : ℕ) {k : ℕ} {a : List ℕ} (hk1 : 1 ≤ k) (hkl : k ≤ a.length + 1)
    (hp : a.reverse = a) : (insertAt1 x k a).reverse = insertAt1 x (a.length + 2 - k) a := by
  have hj : k - 1 ≤ a.length := by omega
  have hr : (insertAt1 x k a).reverse = insertAt1 x (a.length + 2 - k) a.reverse := by
    rw [insertAt1_def, insertAt1_def, show a.length + 2 - k - 1 = a.length - (k - 1) by omega]
    simp [reverse_append, append_assoc, take_reverse, drop_reverse, Nat.sub_sub_self hj]
  rw [hr, hp]
private lemma ins_appL (x : ℕ) {k : ℕ} {a b : List ℕ} (hk : k ≤ a.length + 1) :
    insertAt1 x k (a ++ b) = insertAt1 x k a ++ b := by
  have hj : k - 1 ≤ a.length := by omega
  simp [insertAt1_def, take_append_of_le_length hj, drop_append_of_le_length hj]
private lemma ins_appR (x : ℕ) {k : ℕ} (a b : List ℕ) (hk : 1 ≤ k) :
    a ++ insertAt1 x k b = insertAt1 x (a.length + k) (a ++ b) := by
  rw [insertAt1_def, insertAt1_def, show a.length + k - 1 = a.length + (k - 1) by omega,
    take_append, drop_append, take_of_length_le (Nat.le_add_right _ _),
    drop_of_length_le (Nat.le_add_right _ _)]; simp [append_assoc]
private lemma ins_app2 (x y : ℕ) {k₁ k₂ : ℕ} {a b : List ℕ} (hk₁ : k₁ ≤ a.length + 1)
    (hk₂ : 1 ≤ k₂) : insertAt1 x k₁ a ++ insertAt1 y k₂ b =
      insertAt1 y (a.length + 1 + k₂) (insertAt1 x k₁ (a ++ b)) := by
  rw [ins_appR y (insertAt1 x k₁ a) b hk₂, insertAt1_length, ← ins_appL x hk₁]
private lemma pos_ins {x k : ℕ} (hx : 0 < x) {l : List ℕ} (hl : ∀ y ∈ l, 0 < y) :
    ∀ y ∈ insertAt1 x k l, 0 < y := fun y hy ↦ by
  simp only [insertAt1_def, mem_append, mem_singleton] at hy; rcases hy with (hy | rfl) | hy <;>
    [exact hl y (take_subset _ _ hy); exact hx; exact hl y (drop_subset _ _ hy)]
/-! ### 2. Fibonacci and Pell Branch Continued Fractions -/
private lemma last_eq {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.getLast hl = l.getLast! := by
  induction l with | nil => exact absurd rfl hl | cons _ xs ih =>
    cases xs <;> [rfl; exact ih (by simp)]
private lemma last!_snoc {α : Type*} [Inhabited α] (l : List α) (a : α) : (l ++ [a]).getLast! = a :=
  by induction l with | nil => rfl | cons _ xs _ => cases xs <;> simp [getLast!]
private lemma rev_last {α : Type*} [Inhabited α] {l : List α} (hl : l ≠ []) :
    l.reverse = l.getLast! :: l.dropLast.reverse := by
  (conv_lhs => rw [← dropLast_append_getLast hl, last_eq hl, reverse_append]); rfl
private lemma can_of_last {l : List ℕ} (hne : l ≠ []) (hpos : ∀ x ∈ l, 0 < x)
    (hlast : 2 ≤ l.getLast!) : IsCanonicalCF l := ⟨hne, hpos, Or.inr fun h ↦ last_eq h ▸ hlast⟩
private lemma can_rev {l : List ℕ} (hl : IsCanonicalCF l) (h2 : 2 ≤ l.head!) :
    IsCanonicalCF l.reverse :=
  can_of_last (by simp [hl.1]) (fun x hx ↦ hl.2.1 x (mem_reverse.mp hx)) (by
    obtain ⟨x, xs, hx⟩ := exists_cons_of_ne_nil hl.1; rw [hx, reverse_cons, last!_snoc]
    simpa [hx] using h2)
private lemma eq_of_cf_int {a b : List ℕ} (ha : IsCanonicalCF a) (hb : IsCanonicalCF b)
    (hK : ((continuant a : ℕ) : ℤ) = continuant b) (hKt : ((continuant a.tail : ℕ) : ℤ) =
    continuant b.tail) : a = b := cfNat_inj_of_isCanonicalCF ha hb (by
  rw [cfNat_def, cfNat_def, Int.ofNat.inj hK, Int.ofNat.inj hKt])
private lemma k_int (U : RegularMarkoffTriple) : ((continuant (tSingCF U) : ℕ) : ℤ) = U.g ^ 2 ∧
  ((continuant (tSingCF U).tail : ℕ) : ℤ) = U.g * U.wG - 1 ∧ ((continuant (tSingCF U).reverse.tail :
  ℕ) : ℤ) = U.g * U.wG + 1 := by
  refine ⟨by rw [continuant_tSingCF]; push_cast; rw [abs_of_pos U.g_pos], ?_, ?_⟩
  · rw [continuant_tSingCF_tail, Nat.cast_sub (Nat.mul_pos (Int.natAbs_pos.mpr U.g_pos.ne')
      (Int.natAbs_pos.mpr U.wG_bounds.1.ne'))]; push_cast
    rw [abs_of_pos U.g_pos, abs_of_pos U.wG_bounds.1]
  · rw [show (tSingCF U).reverse.tail = (tSingCF U).dropLast.reverse by
      rw [rev_last (tSingCF_ne_nil U)]; rfl, continuant_reverse, continuant_tSingCF_dropLast]
    push_cast; rw [abs_of_pos U.g_pos, abs_of_pos U.wG_bounds.1]
/-- Explicit block decomposition of the Fibonacci-branch continued fraction list (`k ≥ 0`). -/
theorem fib_branch_split (k : ℕ) : insertAt1 3 (k + 3) ([6] ++ cyclicRepeat [1, 5] (2 * k + 1) ++
  [6]) = [6] ++ cyclicRepeat [1, 5] (k + 1) ++ [3] ++ (cyclicRepeat [1, 5] k).reverse ++ [6] := by
  rw [ins_appL 3 (by simp; omega),
    show [6] ++ cyclicRepeat [1, 5] (2 * k + 1) = 6 :: cyclicRepeat [1, 5] (2 * k + 1) from rfl,
    show k + 3 = (k + 1) + 2 from rfl, insertAt1_succ_succ_cons, insertAt1_def,
    show k + 1 + 1 - 1 = k + 1 by omega, cyc_take [1, 5] (by omega),
    show (cyclicRepeat [1, 5] (2 * k + 1)).drop (k + 1) =
      ((cyclicRepeat [1, 5] (2 * k + 1)).reverse.take k).reverse by
      rw [take_reverse]; simp [show 2 * k + 1 - k = k + 1 by omega],
    cyclicRepeat_pair_odd_reverse 1 5 k, cyc_take [1, 5] (by omega)]; simp [append_assoc]
private lemma fib_cf_eq : ∀ k : ℕ, tSingCF (markoffAt (replicate (k + 1) .L)) =
    insertAt1 3 (k + 3) ([6] ++ cyclicRepeat [1, 5] (2 * k + 1) ++ [6])
  | 0 => by
    have hwG : (markoffAt [.L]).wG = 2 := by
      simpa [show fibInt 3 = 2 from rfl] using
        (fibonacci_pell_t_weights (n := 3) (by omega)).1.2.2.2.2.1
    rw [replicate_one, show insertAt1 3 3 ([6] ++ cyclicRepeat [1, 5] 1 ++ [6]) = [6, 1, 3, 6] by
      decide, tSingCF_def]
    refine canonicalCFNat_eq_of_isCanonicalCF ⟨by simp, by decide, Or.inr fun _ ↦ by norm_num⟩ ?_
    rw [show (markoffAt [.L]).g = 13 from rfl, hwG]; norm_num [cfNat_def]
  | k + 1 => by
    set b := insertAt1 3 (k + 4) ([6] ++ cyclicRepeat [1, 5] (2 * (k + 1) + 1) ++ [6])
    set r := cyclicRepeat [1, 5] k ++ [3] ++ (cyclicRepeat [1, 5] (k + 1)).reverse ++ [6]
    obtain ⟨d, ds, hr_eq⟩ := exists_cons_of_ne_nil (by simp [r] : r ≠ [])
    have harev : (insertAt1 3 (k + 3) ([6] ++ cyclicRepeat [1, 5] (2 * k + 1) ++ [6])).reverse =
        6 :: d :: ds := by rw [fib_branch_split k, ← hr_eq]; simp [r, reverse_append, append_assoc]
    have hb_eq : b = 6 :: 1 :: 5 :: d :: ds := by
      rw [show b = _ from fib_branch_split (k + 1), cyclicRepeat_pair_add_two, ← hr_eq]
      simp [r, append_assoc]
    set U := markoffAt (replicate (k + 1) .L); set T := markoffAt (replicate (k + 2) .L)
    obtain ⟨hKU, _, hKUr⟩ := k_int U; obtain ⟨hKT, hKTt, _⟩ := k_int T
    rw [fib_cf_eq k, harev, tail_cons] at hKUr
    rw [← continuant_reverse, fib_cf_eq k, harev, continuant_cons_cons] at hKU; push_cast at hKU
    have hwU := (fibonacci_pell_t_weights (n := k + 3) (by omega)).1; dsimp only at hwU
    have he1 : U.e = 1 := hwU.1; have hwE1 : U.wE = -1 := hwU.2.2.2.1
    have hT_mut : T = U.leftMut := by dsimp only [T, U]; rw [replicate_succ', markoffAt_snoc_L]
    have hcU := (t_cofactor_lemma U).1.2.1; have hcT := (t_cofactor_lemma T).1.2.1
    have hTg : T.g = 3 * U.g - U.f := by rw [hT_mut, leftMut_g, he1]; ring
    have hmU := U.markoff_eq; rw [he1] at hmU; rw [he1, hwE1] at hcU
    rw [hT_mut, leftMut_e, leftMut_f, (tcofactor_lemma U).1.1, he1, hwE1, ← hT_mut, hTg] at hcT
    refine eq_of_cf_int (isCanonicalCF_tSingCF T) (can_of_last (by simp [hb_eq])
      (pos_ins (by omega) fun y hy ↦ by
        simp only [mem_append, mem_singleton] at hy; rcases hy with (rfl | hy) | rfl <;>
          [omega; (rcases mem_cyc_pair hy with rfl | rfl <;> omega); omega])
      (by rw [show b = _ from fib_branch_split (k + 1), last!_snoc]; omega)) ?_ ?_
    · rw [hKT, hb_eq, continuant_cons_cons, continuant_cons_cons, continuant_cons_cons, hTg]
      push_cast; linear_combination -7 * hKU + U.g * hcU + hKUr + hmU
    · rw [hKTt, hb_eq, tail_cons, continuant_cons_cons, continuant_cons_cons, hTg,
        show T.wG = U.f by linarith]; push_cast; linear_combination -hKU - hmU
/-- Continued fraction expansions on the Fibonacci branch `(1, F_{2n+1}, F_{2n-1})` (`n ≥ 3`). -/
theorem tSingCF_fibonacci_branch {n : ℕ} (hn : 3 ≤ n) : let T := markoffAt (replicate (n - 2) .L)
    tSingCF T = insertAt1 3 n ([6] ++ cyclicRepeat [1, 5] (2 * n - 5) ++ [6]) ∧
      insertAt1 3 n ([6] ++ cyclicRepeat [1, 5] (2 * n - 3)) = (tSingCF T).dropLast ++ [5, 1] ∧
      cfNat (insertAt1 3 n ([6] ++ cyclicRepeat [1, 5] (2 * n - 5) ++ [6])) =
        (Nat.fib (2 * n + 1) : ℚ) ^ 2 / (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 3) - 1) ∧
      cfNat (insertAt1 3 n ([6] ++ cyclicRepeat [1, 5] (2 * n - 3))) =
        (Nat.fib (2 * n + 1) : ℚ) ^ 2 / (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 3) - 1) := by
  set c5 := cyclicRepeat [1, 5] (2 * n - 5)
  have h1 : tSingCF (markoffAt (replicate (n - 2) .L)) = insertAt1 3 n ([6] ++ c5 ++ [6]) := by
    simpa [c5, show n - 3 + 1 = n - 2 by omega, show n - 3 + 3 = n by omega,
      show 2 * (n - 3) + 1 = 2 * n - 5 by omega] using fib_cf_eq (n - 3)
  have htr : insertAt1 3 n ([6] ++ cyclicRepeat [1, 5] (2 * n - 3)) =
      (insertAt1 3 n ([6] ++ c5 ++ [6])).dropLast ++ [5, 1] := by
    rw [show 2 * n - 3 = (2 * n - 5) + 2 by omega, cyclicRepeat_succ, cyclicRepeat_succ]
    simp only [length_cons, length_nil, zero_add, show (2 * n - 5) % 2 = 1 by omega,
      show (2 * n - 5 + 1) % 2 = 0 by omega, getElem!_cons_succ, getElem!_cons_zero]
    rw [show c5 ++ [5] ++ [1] = c5 ++ [5, 1] by simp, ← append_assoc,
      ins_appL 3 (by simp [c5]; omega), ins_appL 3 (a := [6] ++ c5) (by simp [c5]; omega),
      dropLast_concat]
  have hw := (fibonacci_pell_t_weights (n := n) (by omega)).1; dsimp only at hw ⊢
  have h2 : cfNat (insertAt1 3 n ([6] ++ c5 ++ [6])) =
      (Nat.fib (2 * n + 1) : ℚ) ^ 2 / (Nat.fib (2 * n + 1) * Nat.fib (2 * n - 3) - 1) := by
    rw [← h1, cfNat_tSingCF, hw.2.1, hw.2.2.2.2.1,
      show 2 * (n : ℤ) - 3 = ((2 * n - 3 : ℕ) : ℤ) by omega, fibInt_ofNat]; push_cast; rfl
  have hsp := ins_appL 3 (k := n) (a := [6] ++ c5) (b := [6]) (by simp [c5]; omega)
  exact ⟨h1, h1 ▸ htr, h2, by rw [htr, cfNat_append_one, hsp, dropLast_concat, ← hsp, h2]⟩
/-- Explicit block decomposition of the Pell-branch continued fraction list (`n ≥ 1`). -/
theorem pell_branch_split {n : ℕ} (hn : 1 ≤ n) : insertAt1 6 n (cyclicRepeat [4, 8] (2 * n - 1)) =
  cyclicRepeat [4, 8] (n - 1) ++ [6] ++ (cyclicRepeat [4, 8] n).reverse := by
  rw [insertAt1_def, cyc_take [4, 8] (by omega : n - 1 ≤ 2 * n - 1),
    show (cyclicRepeat [4, 8] (2 * n - 1)).drop (n - 1) =
      ((cyclicRepeat [4, 8] (2 * n - 1)).reverse.take n).reverse by
      rw [take_reverse]; simp [show 2 * n - 1 - n = n - 1 by omega],
    show 2 * n - 1 = 2 * (n - 1) + 1 by omega, cyclicRepeat_pair_odd_reverse 4 8 (n - 1),
    cyc_take [4, 8] (by omega)]
private lemma pell_cf_eq : ∀ k : ℕ, tSingCF (markoffAt (replicate k .R)) =
    insertAt1 6 (k + 1) (cyclicRepeat [4, 8] (2 * k + 1))
  | 0 => by
    simpa [show insertAt1 6 1 (cyclicRepeat [4, 8] 1) = [6, 4] by decide] using tSingCF_rootTriple
  | k + 1 => by
    set a := insertAt1 6 (k + 1) (cyclicRepeat [4, 8] (2 * k + 1))
    set b := insertAt1 6 (k + 2) (cyclicRepeat [4, 8] (2 * (k + 1) + 1))
    have hb_sp := pell_branch_split (n := k + 2) (by omega)
    have hbrev : b.reverse = 4 :: 8 :: a := by
      rw [show b = _ from hb_sp]; simp only [reverse_append, reverse_reverse, reverse_singleton]
      rw [cyclicRepeat_pair_add_two 4 8 k, show a = _ from pell_branch_split (n := k + 1)
        (by omega)]; simp [append_assoc]
    set U := markoffAt (replicate k .R); set T := markoffAt (replicate (k + 1) .R)
    have ih : tSingCF U = a := pell_cf_eq k
    have hT_mut : T = U.rightMut := by simp [T, U, replicate_succ', markoffAt_snoc_R]
    obtain ⟨d, ds, ha_eq⟩ := exists_cons_of_ne_nil (ih ▸ tSingCF_ne_nil U)
    obtain ⟨hKa, hKat, _⟩ := k_int U; rw [ih, ha_eq] at hKa; rw [ih, ha_eq, tail_cons] at hKat
    obtain ⟨hKT, _, hKTr⟩ := k_int T; have hUf : U.f = 2 := (markoffAt_replicate_R k).2.2
    have hUwF : U.wF = 1 := by have := U.wF_bounds; omega
    have hcU := (t_cofactor_lemma U).1.1; have hcT := (t_cofactor_lemma T).1.1
    have hTg : T.g = 6 * U.g - U.e := by rw [hT_mut, rightMut_g, hUf]; ring
    have hmU := U.markoff_eq; rw [hUf] at hmU; rw [hUf, hUwF] at hcU
    rw [hT_mut, rightMut_e, rightMut_f, (tcofactor_lemma U).2.1.1, hUf, hUwF, ← hT_mut, hTg] at hcT
    refine reverse_injective (eq_of_cf_int
      (can_rev (isCanonicalCF_tSingCF T) (two_le_head!_tSingCF T))
      (can_of_last (by simp [hbrev]) (fun x hx ↦ pos_ins (by omega) (fun y hy ↦ by
          rcases mem_cyc_pair hy with rfl | rfl <;> omega) x (mem_reverse.mp hx))
        (by rw [show b = _ from hb_sp, show k + 2 - 1 = k + 1 from rfl, cyclicRepeat_pair_succ,
              cons_append, cons_append, reverse_cons, last!_snoc]; omega)) ?_ ?_)
    · rw [continuant_reverse, hKT, hbrev, ha_eq, continuant_cons_cons, continuant_cons_cons]
      push_cast; linarith [show 2 * ((4 * (8 * ((continuant (d :: ds) : ℕ) : ℤ) + continuant ds) +
          continuant (d :: ds)) - T.g ^ 2) = 0 by
        rw [hKa, hKat, hTg]; linear_combination -2 * hmU - 4 * U.g * hcU]
    · rw [hKTr, hbrev, ha_eq, tail_cons, continuant_cons_cons]; push_cast
      linarith [show 2 * ((8 * ((continuant (d :: ds) : ℕ) : ℤ) + continuant ds) -
          (T.g * T.wG + 1)) = 0 by
        rw [hKa, hKat, hTg]; linear_combination -hmU - U.g * hcU + (6 * U.g - U.e) * hcT]
/-- Continued fraction expansions on the Pell branch `(P_{2n-1}, P_{2n+1}, 2)` (`n ≥ 1`). -/
theorem tSingCF_pell_branch {n : ℕ} (hn : 1 ≤ n) : let T := markoffAt (replicate (n - 1) .R)
    tSingCF T = insertAt1 6 n (cyclicRepeat [4, 8] (2 * n - 1)) ∧
      cfNat (insertAt1 6 n (cyclicRepeat [4, 8] (2 * n - 1))) =
        (pell (2 * n + 1) : ℚ) ^ 2 / (pell (2 * n + 1) * pellS (2 * (n : ℤ) - 1) - 1) := by
  have h1 : tSingCF (markoffAt (replicate (n - 1) .R)) =
      insertAt1 6 n (cyclicRepeat [4, 8] (2 * n - 1)) := by
    simpa [show n - 1 + 1 = n by omega, show 2 * (n - 1) + 1 = 2 * n - 1 by omega] using
      pell_cf_eq (n - 1)
  refine ⟨h1, ?_⟩; rw [← h1, cfNat_tSingCF]; rcases eq_or_lt_of_le hn with rfl | hn2
  · have hw1 : rootTriple.wG = 1 := by
      simpa [replicate_zero, markoffAt_nil, show fibInt 1 = 1 from rfl] using
        (fibonacci_pell_t_weights (n := 2) le_rfl).1.2.2.2.2.1
    push_cast; rw [markoffAt_nil, rootTriple_g, hw1, show pell 3 = 5 from rfl,
      show pellS 1 = 1 from rfl]; norm_num
  · have hw := (fibonacci_pell_t_weights (n := n) hn2).2; dsimp only at hw
    rw [hw.2.1, hw.2.2.2.2.1]; push_cast; rfl
/-- Concrete Fibonacci-branch continued fraction example `[6, 1, 5, 1, 3, 5, 1, 6]`. -/
theorem example_fib_cf_list : insertAt1 3 5 ([6] ++ cyclicRepeat [1, 5] 5 ++ [6]) = [6, 1, 5, 1, 3,
  5, 1, 6] ∧ tSingCF (markoffAt [.L, .L, .L]) = [6, 1, 5, 1, 3, 5, 1, 6] ∧ cfNat [6, 1, 5, 1, 3, 5,
  1, 6] = (89 : ℚ) ^ 2 / (89 * 13 - 1) :=
  ⟨by decide, (fib_cf_eq 2).trans (by decide), by norm_num [cfNat_def]⟩
/-- Concrete Pell-branch continued fraction example `[4, 8, 4, 6, 8, 4, 8, 4]`. -/
theorem example_pell_cf_list : insertAt1 6 4 (cyclicRepeat [4, 8] 7) = [4, 8, 4, 6, 8, 4, 8, 4] ∧
  tSingCF (markoffAt [.R, .R, .R]) = [4, 8, 4, 6, 8, 4, 8, 4] ∧ cfNat [4, 8, 4, 6, 8, 4, 8, 4] =
  (985 : ℚ) ^ 2 / (985 * 239 - 1) :=
  ⟨by decide, (pell_cf_eq 3).trans (by decide), by norm_num [cfNat_def]⟩
/-! ### 3. Mutations Off the Fibonacci and Pell Branches -/
/-- Continued fraction of `(F_{2n+1}, 3 F_{2n-1} F_{2n+1} - 1, F_{2n-1})` (`n ≥ 3`). -/
theorem tSingCF_fibonacci_rightMut {n : ℕ} (hn : 3 ≤ n) :
    let T := (markoffAt (replicate (n - 2) .L)).rightMut
    tSingCF T = insertAt1 3 (n - 1) ([6] ++ cyclicRepeat [1, 5] (2 * n - 5) ++ [6]) ++ [8] ++
        insertAt1 3 (n - 1) (cyclicRepeat [1, 5] (2 * n - 5) ++ [6]) ∧
      tSingCF T = insertAt1 3 (3 * n - 2) (insertAt1 3 (n - 1)
        ([6] ++ cyclicRepeat [1, 5] (2 * n - 5) ++ [6, 8] ++
          cyclicRepeat [1, 5] (2 * n - 5) ++ [6])) := by
  set U := markoffAt (replicate (n - 2) .L); set c := cyclicRepeat [1, 5] (2 * n - 5)
  have hf2 : 2 < U.f := by
    have hge : 5 ≤ Nat.fib (2 * (n - 2) + 3) :=
      (show 5 = Nat.fib 5 from rfl).trans_le (Nat.fib_mono (by omega))
    rw [(markoffAt_replicate_L (n - 2)).2.2]; omega
  set base := [6] ++ c ++ [6]; have hbase_len : base.length = 2 * n - 3 := by simp [base, c]; omega
  have hU_rev : (tSingCF U).reverse = insertAt1 3 (n - 1) base := by
    rw [(tSingCF_fibonacci_branch hn).1, ins_rev_pal 3 (by omega) (by rw [hbase_len]; omega)
      (by rw [reverse_append, reverse_append, show 2 * n - 5 = 2 * (n - 3) + 1 by omega,
        cyclicRepeat_pair_odd_reverse 1 5]; simp),
      hbase_len, show 2 * n - 3 + 2 - n = n - 1 by omega]
  have hpart1 : tSingCF U.rightMut = insertAt1 3 (n - 1) base ++ [8] ++
      insertAt1 3 (n - 1) (c ++ [6]) := by
    suffices [1, (tSingCFF U).getLast! - 1] ++ (tSingCFF U).reverse.tail =
        insertAt1 3 (n - 1) (c ++ [6]) by
      rw [tSingCF_rightMut hf2, juxtaposeCF_def, hU_rev, ← this]; simp [append_assoc]
    rcases eq_or_lt_of_le hn with rfl | hn4
    · rw [show U = rootTriple.leftMut from rfl, ← tSingCF_eq_tSingCFF_leftMut, tSingCF_rootTriple]
      decide
    · have hF_sp : tSingCFF U = [6] ++ cyclicRepeat [1, 5] (n - 3) ++ [3] ++
          (cyclicRepeat [1, 5] (n - 4)).reverse ++ [6] := by
        rw [show U = (markoffAt (replicate (n - 3) .L)).leftMut by
          dsimp only [U]; rw [show n - 2 = (n - 3) + 1 by omega, replicate_succ', markoffAt_snoc_L],
          ← tSingCF_eq_tSingCFF_leftMut]
        simpa [show n - 4 + 1 = n - 3 by omega] using
          (fib_cf_eq (n - 4)).trans (fib_branch_split (n - 4))
      have hsp := fib_branch_split (n - 3)
      rw [show n - 3 + 3 = (n - 2) + 2 by omega, show 2 * (n - 3) + 1 = 2 * n - 5 by omega,
        show [6] ++ c ++ [6] = 6 :: (c ++ [6]) by simp [c], insertAt1_succ_succ_cons,
        show n - 2 + 1 = n - 1 by omega, show n - 3 + 1 = n - 2 by omega] at hsp
      rw [show (tSingCFF U).getLast! = 6 by rw [hF_sp, last!_snoc],
        show (tSingCFF U).reverse.tail = cyclicRepeat [1, 5] (n - 4) ++ [3] ++
          (cyclicRepeat [1, 5] (n - 3)).reverse ++ [6] by
          rw [hF_sp]; simp [reverse_append, append_assoc],
        show insertAt1 3 (n - 1) (c ++ [6]) = _ by simpa [append_assoc] using congrArg tail hsp,
        show n - 2 = (n - 4) + 2 by omega, cyclicRepeat_pair_add_two]; simp [append_assoc]
  have hlen8 : (base ++ [8]).length + 1 + (n - 1) = 3 * n - 2 := by simp [hbase_len]; omega
  refine ⟨hpart1, ?_⟩; rw [hpart1, ← ins_appL 3 (b := [8]) (by rw [hbase_len]; omega),
    ins_app2 3 3 (by simp [hbase_len]; omega) (by omega), hlen8]; simp [base, append_assoc]
/-- Continued fraction of `(P_{2n-1}, 3 P_{2n-1} P_{2n+1} - 2, P_{2n+1})` (`n ≥ 1`). -/
theorem tSingCF_pell_leftMut {n : ℕ} (hn : 1 ≤ n) :
    let T := (markoffAt (replicate (n - 1) .R)).leftMut
    tSingCF T = insertAt1 6 n (cyclicRepeat [4, 8] (2 * n - 2)) ++
        insertAt1 6 (n + 2) ([1, 3] ++ cyclicRepeat [8, 4] (2 * n - 2)) ∧
      tSingCF T = insertAt1 6 (3 * n + 1) (insertAt1 6 n
        (cyclicRepeat [4, 8] (2 * n - 2) ++ [1, 3] ++ cyclicRepeat [8, 4] (2 * n - 2))) := by
  set U := markoffAt (replicate (n - 1) .R)
  set c48 := cyclicRepeat [4, 8] (2 * n - 2); set c84 := cyclicRepeat [8, 4] (2 * n - 2)
  have hpart1 : tSingCF U.leftMut = insertAt1 6 n c48 ++ insertAt1 6 (n + 2) ([1, 3] ++ c84) := by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · rw [show U.leftMut = markoffAt (replicate 1 .L) from rfl, fib_cf_eq 0]; decide
    · have hU_mut : U = (markoffAt (replicate (n - 2) .R)).rightMut := by
        simp [U, show n - 1 = (n - 2) + 1 by omega, replicate_succ', markoffAt_snoc_R]
      have he1 : 1 < U.e := by
        rw [hU_mut, rightMut_e]; linarith [(markoffAt (replicate (n - 2) .R)).five_le_g]
      have hE_rev8 : (tSingCFE U).reverse ++ [8] = insertAt1 6 n c48 := by
        rw [hU_mut, ← tSingCF_eq_tSingCFE_rightMut, pell_cf_eq (n - 2),
          ins_rev_pal 6 (by omega) (by simp; omega) (cyclicRepeat_pair_odd_reverse 4 8 (n - 2)),
          cyclicRepeat_length, show 2 * (n - 2) + 1 + 2 - (n - 2 + 1) = n by omega,
          ← ins_appL 6 (by simp; omega), show 2 * (n - 2) + 1 = 2 * n - 3 by omega]
        simp [c48, show 2 * n - 2 = (2 * n - 3) + 1 by omega, cyclicRepeat_succ,
          show (2 * n - 3) % 2 = 1 by omega]
      have hU_rev : (tSingCF U).reverse = 4 :: insertAt1 6 n c84 := by
        rw [(tSingCF_pell_branch hn).1, ins_rev_pal 6 hn (by simp; omega)
          (by simpa [show 2 * (n - 1) + 1 = 2 * n - 1 by omega] using
            cyclicRepeat_pair_odd_reverse 4 8 (n - 1)), cyclicRepeat_length,
          show 2 * n - 1 + 2 - n = (n - 1) + 2 by omega,
          show 2 * n - 1 = (2 * n - 2) + 1 by omega, cyclicRepeat_pair_succ,
          insertAt1_succ_succ_cons, show n - 1 + 1 = n by omega]
      have hU_last : (tSingCF U).getLast! = 4 := by
        have hc := congrArg head! hU_rev; rwa [rev_last (tSingCF_ne_nil U)] at hc
      rw [tSingCF_leftMut he1, juxtaposeCF_def,
        show (tSingCFE U).reverse ++ [8, 1, (tSingCF U).getLast! - 1] ++ (tSingCF U).reverse.tail =
          ((tSingCFE U).reverse ++ [8]) ++
            ([1, (tSingCF U).getLast! - 1] ++ (tSingCF U).reverse.tail) by simp [append_assoc],
        hE_rev8, hU_last, hU_rev, tail_cons, show 4 - 1 = 3 from rfl, ins_appR 6 [1, 3] _ hn]
      simp [show 2 + n = n + 2 by omega]
  refine ⟨hpart1, ?_⟩; rw [hpart1, ins_app2 6 6 (by simp [c48]; omega) (by omega)]
  simp [c48, show 2 * n - 2 + 1 + (n + 2) = 3 * n + 1 by omega, append_assoc]
/-! ### 4. Opposite-Position Reversal-Sum Symmetry -/
private lemma flip_inv (p : TreePath) : (p.map TreeDir.flip).map TreeDir.flip = p := by
  simp [map_map, Function.comp_def]
private lemma e1_and_flip (p : TreePath) : ((markoffAt p).e = 1 ↔ ∃ k : ℕ, p = replicate k .L) ∧ (1
  < (markoffAt p).e ↔ 2 < (markoffAt (p.map TreeDir.flip)).f) := by
  suffices h : ((markoffAt p).e = 1 ↔ ∃ k : ℕ, p = replicate k .L) ∧
      ((markoffAt p).e = 1 ↔ (markoffAt (p.map TreeDir.flip)).f = 2) by
    have := (markoffAt p).e_pos; have := (markoffAt (p.map TreeDir.flip)).two_le_f
    exact ⟨h.1, by omega⟩
  induction p using reverseRecOn with
  | nil => exact ⟨⟨fun _ ↦ ⟨0, rfl⟩, fun _ ↦ rfl⟩, by decide⟩
  | append_singleton q d ih =>
    cases d <;> simp only [map_append, map_singleton, TreeDir.flip_L, TreeDir.flip_R,
      markoffAt_snoc_L, markoffAt_snoc_R, leftMut_e, rightMut_f, rightMut_e, leftMut_f]
    · refine ⟨⟨fun h ↦ ?_, fun ⟨k, hk⟩ ↦ ?_⟩, ih.2⟩
      · obtain ⟨k, rfl⟩ := ih.1.mp h; exact ⟨k + 1, replicate_succ'.symm⟩
      · rcases k with _ | k; · simp at hk
        rw [replicate_succ'] at hk; exact ih.1.mpr ⟨k, (append_inj' hk rfl).1⟩
    · have hne : (markoffAt q).g ≠ 1 := by linarith [(markoffAt q).five_le_g]
      have hne' : (markoffAt (q.map TreeDir.flip)).g ≠ 2 := by
        linarith [(markoffAt (q.map TreeDir.flip)).five_le_g]
      refine ⟨⟨fun h ↦ absurd h hne, fun ⟨k, hk⟩ ↦ ?_⟩, fun h ↦ absurd h hne,
        fun h ↦ absurd h hne'⟩
      rcases k with _ | k <;> simp [replicate_succ'] at hk
private def OppZip (a b : List ℕ) : Prop := a.length = b.length ∧ 2 ≤ a.length ∧ 2 ≤ a.getLast! ∧
  2 ≤ b.getLast! ∧ zipWith (· + ·) a b.reverse = [10] ++ replicate (a.length - 2) 9 ++ [10]
private lemma rev_zw {u v : List ℕ} (h : u.length = v.length) :
    (zipWith (· + ·) u v).reverse = zipWith (· + ·) u.reverse v.reverse :=
  ext_getElem (by simp [h]) fun i hi1 _ ↦ by
    have : i < u.length := by simpa [h] using hi1
    simp [getElem_reverse, getElem_zipWith, h]
private lemma oppZip_symm {a b : List ℕ} (h : OppZip a b) : OppZip b a := by
  obtain ⟨hlen, h2, ha_lt, hb_lt, hzw⟩ := h; have hr := congrArg reverse hzw
  rw [rev_zw (by simp [hlen]), reverse_reverse, zipWith_comm_of_comm Nat.add_comm] at hr
  exact ⟨hlen.symm, hlen ▸ h2, hb_lt, ha_lt, by simpa [← hlen, append_assoc] using hr⟩
private lemma oz_fp (k : ℕ) : OppZip (tSingCF (markoffAt (replicate (k + 1) .L))) (tSingCF
  (markoffAt (replicate (k + 1) .R))) := by
  have ha := (fib_cf_eq k).trans (fib_branch_split k)
  have hb_sp := (pell_cf_eq (k + 1)).trans (pell_branch_split (n := k + 2) (by omega))
  have hb : (tSingCF (markoffAt (replicate (k + 1) .R))).reverse =
      [4] ++ cyclicRepeat [8, 4] (k + 1) ++ [6] ++ (cyclicRepeat [8, 4] k).reverse ++ [4] := by
    rw [hb_sp]; simp only [reverse_append, reverse_reverse, reverse_singleton]
    rw [show k + 2 - 1 = k + 1 from rfl, cyclicRepeat_pair_succ 4 8 (k + 1),
      cyclicRepeat_pair_succ 4 8 k, reverse_cons]; simp [append_assoc]
  have hzw_cyc : ∀ m : ℕ, zipWith (· + ·) (cyclicRepeat [1, 5] m) (cyclicRepeat [8, 4] m) =
      replicate m 9 := fun m ↦ ext_getElem (by simp) fun i hi1 _ ↦ by
    have hi : i < m := by simpa using hi1
    rw [getElem_zipWith, cyclicRepeat_getElem (by simp) (by simpa using hi),
      cyclicRepeat_getElem (by simp) (by simpa using hi), getElem_replicate]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]
  refine ⟨by rw [ha, hb_sp]; simp; omega, by rw [ha]; simp, two_le_getLast!_tSingCF _,
    two_le_getLast!_tSingCF _, ?_⟩
  rw [show (tSingCF (markoffAt (replicate (k + 1) .L))).length - 2 = 2 * k + 2 by
      rw [ha]; simp; omega, ha, hb]
  simp only [append_assoc, zipWith_append, length_singleton, cyclicRepeat_length, length_reverse,
    hzw_cyc (k + 1), show zipWith (· + ·) (cyclicRepeat [1, 5] k).reverse
      (cyclicRepeat [8, 4] k).reverse = replicate k 9 by
      rw [← rev_zw (by simp), hzw_cyc k, reverse_replicate]]
  change [10] ++ (replicate (k + 1) 9 ++ ([9] ++ (replicate k 9 ++ [10]))) =
    [10] ++ (replicate (2 * k + 2) 9 ++ [10])
  rw [show [9] ++ (replicate k 9 ++ [10]) = replicate (k + 1) 9 ++ [10] by
      rw [replicate_succ]; simp, ← append_assoc (replicate (k + 1) 9), ← replicate_add,
    show k + 1 + (k + 1) = 2 * k + 2 by omega]
private lemma oz_hd {x y : List ℕ} (hxl : 2 ≤ x.length) (hy : y ≠ []) (hx2 : 2 ≤ x.head!)
    (h : zipWith (· + ·) x y = [10] ++ replicate (x.length - 2) 9 ++ [10]) :
    zipWith (· + ·) ((x.head! - 1) :: x.tail) y = replicate (x.length - 1) 9 ++ [10] := by
  rcases x with _ | ⟨a, as⟩; · simp at hxl
  rcases y with _ | ⟨b, bs⟩; · exact absurd rfl hy
  have ha2 : 2 ≤ a := hx2
  simp only [cons_append, zipWith_cons_cons, cons.injEq, head!_cons, tail_cons, length_cons,
    Nat.add_sub_cancel] at hxl h ⊢
  rw [show a - 1 + b = 9 by omega, h.2, nil_append, ← cons_append, ← replicate_succ,
    show as.length + 1 - 2 + 1 = as.length by omega]
private lemma oppZip_jux {u v u' v' : List ℕ} (h1 : OppZip u v') (h2 : OppZip v u')
    (hj_lt : 2 ≤ (juxtaposeCF u v).getLast!) (hj'_lt : 2 ≤ (juxtaposeCF u' v').getLast!) :
    OppZip (juxtaposeCF u v) (juxtaposeCF u' v') := by
  have h2s := (oppZip_symm h2).2.2.2.2
  rcases h1 with ⟨hul, hu2, _, hv'lt, h1z⟩; rcases h2 with ⟨hvl, hv2, hvlt, _, _⟩
  rw [zipWith_comm_of_comm Nat.add_comm] at h1z h2s
  have hu_ne : u ≠ [] := ne_nil_of_length_pos (by omega)
  have hv_ne : v ≠ [] := ne_nil_of_length_pos (by omega)
  have hu'_ne : u' ≠ [] := ne_nil_of_length_pos (by omega)
  have hv'_ne : v' ≠ [] := ne_nil_of_length_pos (by omega)
  have hp2 := oz_hd (x := v.reverse) (by simp [hv2]) hu'_ne
    (by rw [rev_last hv_ne]; exact hvlt) (by simpa [← hvl] using h2s)
  rw [show v.reverse.head! = v.getLast! by rw [rev_last hv_ne]; rfl, length_reverse] at hp2
  have hp1 := congrArg reverse (oz_hd (x := v'.reverse) (by simp [← hul, hu2]) hu_ne
    (by rw [rev_last hv'_ne]; exact hv'lt) (by simpa [← hul] using h1z))
  rw [rev_zw (by simp [hul]; omega), zipWith_comm_of_comm Nat.add_comm,
    show ((v'.reverse.head! - 1) :: v'.reverse.tail).reverse = v'.dropLast ++ [v'.getLast! - 1] by
      rw [rev_last hv'_ne]; simp, length_reverse, ← hul, reverse_append, reverse_replicate,
    reverse_singleton] at hp1
  have hl1 : u.reverse.length = (v'.dropLast ++ [v'.getLast! - 1]).length := by simp; omega
  have hj1 : (juxtaposeCF u v).length = u.length + v.length + 2 := by
    simp [juxtaposeCF_def, rev_last hv_ne]; omega
  refine ⟨by rw [hj1]; simp [juxtaposeCF_def, rev_last hv'_ne]; omega, by omega, hj_lt, hj'_lt, ?_⟩
  rw [hj1, show juxtaposeCF u v = (u.reverse ++ [8, 1]) ++ ((v.getLast! - 1) :: v.reverse.tail) by
      simp [juxtaposeCF_def, append_assoc],
    show (juxtaposeCF u' v').reverse = ((v'.dropLast ++ [v'.getLast! - 1]) ++ [1, 8]) ++ u' by
      rw [juxtaposeCF_def, show v'.reverse.tail = v'.dropLast.reverse by rw [rev_last hv'_ne]; rfl]
      simp [reverse_append, append_assoc],
    zipWith_append (by simp [hl1]), zipWith_append hl1, hp1, hp2,
    show zipWith (· + ·) [8, 1] [1, 8] = replicate 2 9 from rfl, append_assoc [10],
    ← replicate_add, append_assoc [10], ← append_assoc (replicate _ 9), ← replicate_add,
    show u.length - 1 + 2 + (v.length - 1) = u.length + v.length + 2 - 2 by omega]; simp
private def OppNode (p : TreePath) : Prop := let q := p.map TreeDir.flip
  OppZip (tSingCF (markoffAt p)) (tSingCF (markoffAt q)) ∧
    (1 < (markoffAt p).e → OppZip (tSingCFE (markoffAt p)) (tSingCFF (markoffAt q))) ∧
    (2 < (markoffAt p).f → OppZip (tSingCFF (markoffAt p)) (tSingCFE (markoffAt q)))
private lemma on_L {q : TreePath} (hq : OppNode q) : OppNode (q ++ [TreeDir.L]) := by
  obtain ⟨ihG, ihE, _⟩ := hq; set U := markoffAt q; set U' := markoffAt (q.map TreeDir.flip)
  dsimp only [OppNode]; rw [map_append, map_singleton, TreeDir.flip_L]
  refine ⟨?_, fun he ↦ by
      rw [markoffAt_snoc_L, markoffAt_snoc_R, tSingCFE_leftMut, tSingCFF_rightMut]
      exact ihE (by simpa using he),
    fun _ ↦ by rwa [markoffAt_snoc_L, markoffAt_snoc_R, ← tSingCF_eq_tSingCFF_leftMut,
      ← tSingCF_eq_tSingCFE_rightMut]⟩
  rcases eq_or_lt_of_le (show 1 ≤ U.e from U.e_pos) with he1 | he1
  · obtain ⟨k, rfl⟩ := (e1_and_flip q).1.mp he1.symm
    rw [show (replicate k TreeDir.L).map TreeDir.flip = replicate k TreeDir.R by simp,
      ← replicate_succ', ← replicate_succ']; exact oz_fp k
  · rw [markoffAt_snoc_L, markoffAt_snoc_R]
    have hlt1 := two_le_getLast!_tSingCF U.leftMut; have hlt2 := two_le_getLast!_tSingCF U'.rightMut
    rw [tSingCF_leftMut he1] at hlt1 ⊢; rw [tSingCF_rightMut ((e1_and_flip q).2.mp he1)] at hlt2 ⊢
    exact oppZip_jux (ihE he1) ihG hlt1 hlt2
private lemma on_sym {p : TreePath} (hp : OppNode (p.map TreeDir.flip)) : OppNode p := by
  obtain ⟨hG, hE, hF⟩ := hp; dsimp only [OppNode] at hG hE hF ⊢; rw [flip_inv] at hG hE hF
  exact ⟨oppZip_symm hG, fun he ↦ oppZip_symm (hF ((e1_and_flip p).2.mp he)),
    fun hf ↦ oppZip_symm (hE ((e1_and_flip (p.map TreeDir.flip)).2.mpr (by rwa [flip_inv])))⟩
private lemma on_all : ∀ n : ℕ, ∀ p : TreePath, p.length = n → OppNode p
  | 0, p, hp => by
    rw [eq_nil_of_length_eq_zero hp]
    refine ⟨⟨rfl, by rw [markoffAt_nil, tSingCF_rootTriple]; decide, two_le_getLast!_tSingCF _,
      two_le_getLast!_tSingCF _, ?_⟩, fun h ↦ by simp at h, fun h ↦ by simp at h⟩
    rw [map_nil, markoffAt_nil, tSingCF_rootTriple]; decide
  | n + 1, p, hp => by
    rcases p.eq_nil_or_concat with rfl | ⟨q, d, hqd⟩; · simp at hp
    rw [concat_eq_append] at hqd; subst hqd; have hq : q.length = n := by simp at hp; omega
    cases d <;> [exact on_L (on_all n q hq);
      exact on_sym (by simpa using on_L (on_all n (q.map TreeDir.flip) (by simp [hq])))]
/-- Opposite-position reversal-sum `[10, 9, ..., 9, 10]` symmetry for `tSingCF`. -/
theorem tSingCF_zipWith_add_reverse_flip (p : TreePath) :
    let a := tSingCF (markoffAt p); let b := tSingCF (markoffAt (p.map TreeDir.flip))
    a.length = b.length ∧ zipWith (· + ·) a b.reverse = [10] ++ replicate (a.length - 2) 9 ++ [10]
    := by obtain ⟨hlen, _, _, _, hzw⟩ := (on_all p.length p rfl).1; exact ⟨hlen, hzw⟩
/-! ### 5. Partial-Quotient Structure and Subtree Characterizations -/
private def Chain56 (m : List ℕ) : Prop :=
  ∀ c₁ ∈ ({5, 6} : Finset ℕ), ∀ c₂ ∈ ({5, 6} : Finset ℕ), ([c₁] ++ m ++ [c₂]).IsChain (· ≠ ·)
private def FibGood (a : List ℕ) : Prop :=
  ∃ m, m ≠ [] ∧ a = [6] ++ m ++ [6] ∧ (∀ x ∈ m, x ∈ ({1, 3, 5, 6, 8} : Finset ℕ)) ∧ Chain56 m
private lemma fg_mem {a : List ℕ} (h : FibGood a) : ∀ x ∈ a, x ∈ ({1, 3, 5, 6, 8} : Finset ℕ) := by
  obtain ⟨m, _, rfl, hm, _⟩ := h; intro x hx; simp only [mem_append, mem_singleton] at hx
  rcases hx with (rfl | hx) | rfl <;> [decide; exact hm x hx; decide]
private lemma not_fg_64 : ¬ FibGood [6, 4] := fun ⟨m, _, hm, _, _⟩ ↦ by
  have := congrArg getLast! hm; rw [last!_snoc] at this; simp [getLast!] at this
private lemma repR_noL {q : TreePath} (hno : .L ∉ q) : q = replicate q.length .R :=
  ext_getElem (by simp) fun i hi1 _ ↦ by
    rw [getElem_replicate]; cases hd : q[i] <;> [exact absurd (hd ▸ getElem_mem hi1) hno; rfl]
private lemma ch_app {l₁ l₂ : List ℕ} {b : ℕ} (hne : l₁ ≠ []) (h₁ : l₁.IsChain (· ≠ ·))
    (h₂ : (b :: l₂).IsChain (· ≠ ·)) (hlast : l₁.getLast! ≠ b) : (l₁ ++ b :: l₂).IsChain (· ≠ ·) :=
  isChain_append.mpr ⟨h₁, h₂, fun x hx y hy ↦ by
    rw [getLast?_eq_some_getLast hne, last_eq hne, Option.mem_some_iff] at hx
    rw [head?_cons, Option.mem_some_iff] at hy; omega⟩
private lemma chain56_rev {m : List ℕ} (h : Chain56 m) : Chain56 m.reverse := fun c₁ hc₁ c₂ hc₂ ↦ by
  simpa [reverse_append, append_assoc] using
    isChain_reverse.mpr ((h c₂ hc₂ c₁ hc₁).imp fun _ _ hne ↦ hne.symm)
private lemma cyc15_last_ne3 {c : ℕ} (m : ℕ) : (c :: cyclicRepeat [1, 5] (m + 1)).getLast! ≠ 3 := by
  have hm := last_eq (l := cyclicRepeat [1, 5] (m + 1)) (by simp) ▸
    getLast_mem (l := cyclicRepeat [1, 5] (m + 1)) (by simp)
  rw [show (c :: cyclicRepeat [1, 5] (m + 1)).getLast! = (cyclicRepeat [1, 5] (m + 1)).getLast! by
    rw [cyclicRepeat_pair_succ]; simp [getLast!]]; rcases mem_cyc_pair hm with h | h <;> omega
private lemma cyc15_c (m : ℕ) {c : ℕ} (hc : c ∈ ({5, 6} : Finset ℕ)) :
    (c :: cyclicRepeat [1, 5] m ++ [3]).IsChain (· ≠ ·) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases m with _ | m; · rcases hc with rfl | rfl <;> decide
  have hch : (cyclicRepeat [1, 5] (m + 1)).IsChain (· ≠ ·) := isChain_iff_getElem.mpr fun i hi ↦ by
    rw [cyclicRepeat_getElem (by simp) (by omega), cyclicRepeat_getElem (by simp) hi]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
      simp [show (i + 1) % 2 = (i % 2 + 1) % 2 by omega, h]
  rw [cyclicRepeat_pair_succ] at hch
  exact ch_app (by simp) (by rw [cyclicRepeat_pair_succ]; exact IsChain.cons_cons (by omega) hch)
    (.singleton 3) (cyc15_last_ne3 m)
private lemma fg_br (k : ℕ) : FibGood (tSingCF (markoffAt (replicate (k + 1) .L))) ∧
    (1 ≤ k → 5 ∈ tSingCF (markoffAt (replicate (k + 1) .L))) := by
  rw [(fib_cf_eq k).trans (fib_branch_split k)]
  set m := cyclicRepeat [1, 5] (k + 1) ++ [3] ++ (cyclicRepeat [1, 5] k).reverse
  refine ⟨⟨m, by simp [m], by simp [m, append_assoc], fun x hx ↦ ?_, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩,
    fun hk1 ↦ by obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0); simp⟩
  · simp only [m, mem_append, mem_singleton, mem_reverse] at hx
    rcases hx with (hx | rfl) | hx <;>
      [(rcases mem_cyc_pair hx with rfl | rfl <;> decide); decide;
       (rcases mem_cyc_pair hx with rfl | rfl <;> decide)]
  · have hr := isChain_reverse.mpr ((cyc15_c k hc₂).imp fun _ _ h ↦ h.symm)
    simp only [cons_append, reverse_append, reverse_cons, reverse_nil, nil_append] at hr
    simpa [m, append_assoc] using ch_app (by simp) (isChain_append.mp (cyc15_c (k + 1) hc₁)).1 hr
      (cyc15_last_ne3 k)
private lemma fg_step {u v : List ℕ} (hu : FibGood u) (hv : v = [6, 4] ∨ FibGood v) :
    FibGood (juxtaposeCF u v) ∧ (5 ∈ juxtaposeCF u v ↔ 5 ∈ u ∨ FibGood v) := by
  obtain ⟨m₁, _, rfl, hm₁_mem, hm₁_ch⟩ := hu
  have hur : ([6] ++ m₁ ++ [6]).reverse = [6] ++ m₁.reverse ++ [6] := by simp [reverse_append]
  rcases hv with rfl | ⟨m₂, hm₂_ne, rfl, hm₂_mem, hm₂_ch⟩
  · set m' := m₁.reverse ++ [6, 8, 1, 3]
    have hj_eq : juxtaposeCF ([6] ++ m₁ ++ [6]) [6, 4] = [6] ++ m' ++ [6] := by
      rw [juxtaposeCF_def, hur]; simp [m', append_assoc]
    refine ⟨⟨m', by simp [m'], hj_eq, fun x hx ↦ ?_, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩,
      by rw [hj_eq]; simp [m', not_fg_64]⟩
    · simp only [m', mem_append, mem_reverse, mem_cons, not_mem_nil, or_false] at hx
      rcases hx with hx | rfl | rfl | rfl | rfl <;> first | exact hm₁_mem x hx | decide
    · have hl := chain56_rev hm₁_ch c₁ hc₁ 6 (by decide)
      have hr : (8 :: [1, 3, c₂]).IsChain (· ≠ ·) := by
        rcases (by simpa using hc₂ : c₂ = 5 ∨ c₂ = 6) with rfl | rfl <;> decide
      simpa [m', append_assoc] using ch_app (by simp) hl hr (by rw [last!_snoc]; decide)
  · set m' := m₁.reverse ++ [6, 8, 1, 5] ++ m₂.reverse
    have hvr : ([6] ++ m₂ ++ [6]).reverse.tail = m₂.reverse ++ [6] := by simp [reverse_append]
    have hj_eq : juxtaposeCF ([6] ++ m₁ ++ [6]) ([6] ++ m₂ ++ [6]) = [6] ++ m' ++ [6] := by
      rw [juxtaposeCF_def, hur, last!_snoc, hvr]; simp [m', append_assoc]
    have hfg2 : FibGood ([6] ++ m₂ ++ [6]) := ⟨m₂, hm₂_ne, rfl, hm₂_mem, hm₂_ch⟩
    refine ⟨⟨m', by simp [m'], hj_eq, fun x hx ↦ ?_, fun c₁ hc₁ c₂ hc₂ ↦ ?_⟩,
      by rw [hj_eq]; exact ⟨fun _ ↦ Or.inr hfg2, fun _ ↦ by simp [m']⟩⟩
    · simp only [m', mem_append, mem_reverse, mem_cons, not_mem_nil, or_false] at hx
      rcases hx with (hx | rfl | rfl | rfl | rfl) | hx <;>
        first | exact hm₁_mem x hx | exact hm₂_mem x hx | decide
    · have hl := ch_app (by simp) (chain56_rev hm₁_ch c₁ hc₁ 6 (by decide))
        (by decide : (8 :: [1]).IsChain _) (by rw [last!_snoc]; decide)
      have hr := chain56_rev hm₂_ch 5 (by decide) c₂ hc₂
      have hl_lt : (([c₁] ++ m₁.reverse ++ [6]) ++ [8, 1]).getLast! ≠ 5 := by
        rw [show ([8, 1] : List ℕ) = [8] ++ [1] from rfl, ← append_assoc, last!_snoc]; decide
      simpa [m', append_assoc] using ch_app (by simp) hl (by simpa [append_assoc] using hr) hl_lt
private lemma fib_inv (q : TreePath) : let T := markoffAt (.L :: q)
    FibGood (tSingCF T) ∧ (.L ∈ q ↔ 5 ∈ tSingCF T) ∧ (1 < T.e → FibGood (tSingCFE T)) ∧
      ((T.f = 5 ∧ tSingCFF T = [6, 4]) ∨ (5 < T.f ∧ FibGood (tSingCFF T))) := by
  induction q using reverseRecOn with
  | nil =>
    exact ⟨(fg_br 0).1, by rw [← replicate_one, fib_cf_eq 0]; decide, fun h ↦ absurd h (by decide),
      Or.inl ⟨rfl, by rw [show markoffAt [.L] = rootTriple.leftMut from rfl,
        ← tSingCF_eq_tSingCFF_leftMut, tSingCF_rootTriple]⟩⟩
  | append_singleton q d ih =>
    rcases ih with ⟨hG, hG_5, hE, hF⟩; set U := markoffAt (.L :: q)
    have ⟨hf5_le, hf2⟩ : 5 ≤ U.f ∧ 2 < U.f := by rcases hF with ⟨hf, _⟩ | ⟨hf, _⟩ <;> omega
    rw [← cons_append]; cases d
    · rw [markoffAt_snoc_L]; have hF' : 5 < U.leftMut.f := by rw [leftMut_f]; linarith [U.f_lt_g]
      have hmain : FibGood (tSingCF U.leftMut) ∧ 5 ∈ tSingCF U.leftMut ∧
          (1 < U.leftMut.e → FibGood (tSingCFE U.leftMut)) := by
        rcases eq_or_lt_of_le (show 1 ≤ U.e from U.e_pos) with he1 | he1
        · obtain ⟨k, hk⟩ := (e1_and_flip (.L :: q)).1.mp he1.symm
          have hk1 : 1 ≤ k := by cases k <;> [simp at hk; omega]
          have hUL : U.leftMut = markoffAt (replicate (k + 1) .L) := by
            rw [← markoffAt_snoc_L, hk, replicate_succ']
          exact ⟨hUL ▸ (fg_br k).1, hUL ▸ (fg_br k).2 hk1,
            fun h ↦ by rw [leftMut_e, ← he1] at h; omega⟩
        · obtain ⟨hg_new, h5_iff⟩ := fg_step (hE he1) (Or.inr hG)
          exact ⟨(tSingCF_leftMut he1).symm ▸ hg_new, (tSingCF_leftMut he1).symm ▸ h5_iff.mpr
            (Or.inr hG), fun _ ↦ (tSingCFE_leftMut U).symm ▸ hE he1⟩
      exact ⟨hmain.1, ⟨fun _ ↦ hmain.2.1, fun _ ↦ by simp⟩, hmain.2.2,
        Or.inr ⟨hF', by rwa [← tSingCF_eq_tSingCFF_leftMut]⟩⟩
    · rw [markoffAt_snoc_R]; rcases hF with ⟨hf5, hF_eq⟩ | ⟨hf_gt5, hF_good⟩
      · obtain ⟨hg_new, h5_eq⟩ := fg_step hG (Or.inl hF_eq)
        rw [← tSingCF_rightMut hf2] at hg_new h5_eq
        exact ⟨hg_new, by rw [mem_append, mem_singleton, h5_eq, hF_eq]; simp [hG_5, not_fg_64],
          fun _ ↦ by rwa [← tSingCF_eq_tSingCFE_rightMut],
          Or.inl ⟨by simpa using hf5, by rw [tSingCFF_rightMut, hF_eq]⟩⟩
      · obtain ⟨hg_new, h5_iff⟩ := fg_step hG (Or.inr hF_good)
        have h5_in := h5_iff.mpr (Or.inr hF_good); rw [← tSingCF_rightMut hf2] at hg_new h5_in
        have hLq : .L ∈ q := by
          by_contra hno
          have : U.f = 5 := (markoffAt_f_eq_five_iff (.L :: q)).mpr ⟨q.length, by
            rw [← repR_noL hno]⟩; omega
        exact ⟨hg_new, ⟨fun _ ↦ h5_in, fun _ ↦ mem_append_left _ hLq⟩,
          fun _ ↦ by rwa [← tSingCF_eq_tSingCFE_rightMut],
          Or.inr ⟨by simpa using hf_gt5, by rwa [tSingCFF_rightMut]⟩⟩
/-- Every non-root path `p ≠ []` (`5 < (markoffAt p).g`) has length `≥ 4` for `tSingCF`. -/
theorem four_le_length_tSingCF_of_ne_nil {p : TreePath} (hp : p ≠ []) : 4 ≤
    (tSingCF (markoffAt p)).length := by
  have hL : ∀ q : TreePath, 4 ≤ (tSingCF (markoffAt (.L :: q))).length := fun q ↦ by
    obtain ⟨m, hm_ne, h_eq, _, _⟩ := (fib_inv q).1; obtain ⟨k, hk⟩ := even_length_tSingCF _
    have hpos := length_pos_of_ne_nil hm_ne; rw [h_eq] at hk ⊢; simp at hk ⊢; omega
  rcases p with _ | ⟨_ | _, q⟩ <;> [exact absurd rfl hp; exact hL q;
    (rw [(tSingCF_zipWith_add_reverse_flip (.R :: q)).1]; exact hL (q.map TreeDir.flip))]
private lemma pell_sub (q : TreePath) : let a := tSingCF (markoffAt (.R :: q))
    4 ∈ a ∧ (∀ x ∈ a, x ∈ ({1, 3, 4, 6, 8} : Finset ℕ)) ∧ a.IsChain (· ≠ ·) := by
  set a := tSingCF (markoffAt (.R :: q)); set b := tSingCF (markoffAt (.L :: q.map TreeDir.flip))
  obtain ⟨hlen, hzw⟩ : a.length = b.length ∧
      zipWith (· + ·) a b.reverse = [10] ++ replicate (a.length - 2) 9 ++ [10] := by
    simpa [a, b] using tSingCF_zipWith_add_reverse_flip (.R :: q)
  have ha2 : 2 ≤ a.length := two_le_length_tSingCF (markoffAt (.R :: q))
  obtain ⟨m, _, hb_eq, hm_mem, hm_ch⟩ : FibGood b := (fib_inv (q.map TreeDir.flip)).1
  set b' := [5] ++ m.reverse ++ [5]; have hm_len : m.length = a.length - 2 := by simp [hlen, hb_eq]
  have hb'_mem : ∀ y ∈ b', y ∈ ({1, 3, 5, 6, 8} : Finset ℕ) := fun y hy ↦ by
    simp only [b', mem_append, mem_singleton, mem_reverse] at hy
    rcases hy with (rfl | hy) | rfl <;> [decide; exact hm_mem y hy; decide]
  have hb'_le : ∀ y ∈ b', y ≤ 8 := fun y hy ↦ by have := hb'_mem y hy; simp at this; omega
  have hzw' : zipWith (· + ·) (b'.map (9 - ·)) b.reverse =
      [10] ++ replicate (a.length - 2) 9 ++ [10] := by
    have hmid : zipWith (· + ·) (m.reverse.map (9 - ·)) m.reverse = replicate m.length 9 :=
      ext_getElem (by simp) fun i hi1 _ ↦ by
        have hi : i < m.reverse.length := by simpa using hi1
        have hle := hb'_le m.reverse[i] (by simp [b'])
        simp only [getElem_zipWith, getElem_map, getElem_replicate]; omega
    simp only [b', map_append, map_singleton, show b.reverse = [6] ++ m.reverse ++ [6] by
      simp [hb_eq, reverse_append]]
    rw [zipWith_append (by simp), zipWith_append (by simp), hmid, hm_len]; rfl
  have ha_eq : a = b'.map (9 - ·) := ext_getElem (by simp [b', hm_len]; omega) fun i hi1 _ ↦ by
    have hg := congrArg (·[i]?) (hzw.trans hzw'.symm)
    rw [getElem?_eq_getElem (by simp [← hlen, hi1]), getElem?_eq_getElem
      (by simp [b', ← hlen, hm_len]; omega), getElem_zipWith, getElem_zipWith,
      Option.some.injEq] at hg; omega
  have hb'_ch : b'.IsChain (· ≠ ·) := chain56_rev hm_ch 5 (by decide) 5 (by decide)
  refine ⟨by rw [ha_eq]; simp [b'], fun x hx ↦ ?_, ha_eq ▸ isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
  · rw [ha_eq, mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx; have hym := hb'_mem y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hym ⊢
    rcases hym with rfl | rfl | rfl | rfl | rfl <;> decide
  · simp only [length_map, getElem_map] at hi ⊢; have := isChain_iff_getElem.mp hb'_ch i hi
    have := hb'_le b'[i] (getElem_mem (by omega)); have := hb'_le b'[i + 1] (getElem_mem hi); omega
/-- Every partial quotient of `tSingCF T` belongs to `{1, 3, 4, 5, 6, 8}`. -/
theorem mem_tSingCF_subset (T : RegularMarkoffTriple) :
    ∀ x ∈ tSingCF T, x ∈ ({1, 3, 4, 5, 6, 8} : Finset ℕ) := by
  obtain ⟨p, rfl⟩ := T.mem_range_markoffAt; rcases p with _ | ⟨_ | _, q⟩ <;>
    [(rw [markoffAt_nil, tSingCF_rootTriple]; decide);
     (intro x hx; have := fg_mem (fib_inv q).1 x hx; simp at this ⊢; omega);
     (intro x hx; have := (pell_sub q).2.1 x hx; simp at this ⊢; omega)]
/-- Adjacent partial quotients of `tSingCF T` are distinct (`a_i ≠ a_{i+1}`). -/
theorem isChain_ne_tSingCF (T : RegularMarkoffTriple) : (tSingCF T).IsChain (· ≠ ·) := by
  obtain ⟨p, rfl⟩ := T.mem_range_markoffAt; rcases p with _ | ⟨_ | _, q⟩ <;>
    [(rw [markoffAt_nil, tSingCF_rootTriple]; decide);
     (obtain ⟨_, _, h, _, hc⟩ := (fib_inv q).1; exact h ▸ hc 6 (by decide) 6 (by decide));
     exact (pell_sub q).2.2]
/-- Pell-branch descendants `p = .R :: q` satisfy `4 ∈ tSingCF` and entries in `{1, 3, 4, 6, 8}`. -/
theorem tSingCF_pell_subtree (q : TreePath) : 4 ∈ tSingCF (markoffAt (.R :: q)) ∧
    ∀ x ∈ tSingCF (markoffAt (.R :: q)), x ∈ ({1, 3, 4, 6, 8} : Finset ℕ) :=
  ⟨(pell_sub q).1, (pell_sub q).2.1⟩
/-- Exact characterization of when `4` occurs in `tSingCF (markoffAt p)`. -/
theorem four_mem_tSingCF_iff (p : TreePath) : 4 ∈ tSingCF (markoffAt p) ↔ p = [] ∨ ∃ q, p = .R :: q
  := by rcases p with _ | ⟨_ | _, q⟩ <;> [simp [tSingCF_rootTriple];
    exact ⟨fun h4 ↦ by have := fg_mem (fib_inv q).1 4 h4; simp at this, by simp⟩;
    exact ⟨fun _ ↦ Or.inr ⟨q, rfl⟩, fun _ ↦ (tSingCF_pell_subtree q).1⟩]
/-- Exact characterization of when `5` occurs in `tSingCF (markoffAt p)`. -/
theorem five_mem_tSingCF_iff (p : TreePath) :
    5 ∈ tSingCF (markoffAt p) ↔ ∃ q, p = .L :: q ∧ .L ∈ q := by
  rcases p with _ | ⟨_ | _, q⟩ <;> [simp [tSingCF_rootTriple]; simp [(fib_inv q).2.1.symm];
    exact ⟨fun h5 ↦ by have := (tSingCF_pell_subtree q).2 5 h5; simp at this,
      fun ⟨_, h, _⟩ ↦ by simp at h⟩]
/-- On `p = .L :: replicate k .R`, `tSingCF` lies in `{1, 3, 6, 8}`, omitting `4` and `5`. -/
theorem tSingCF_f_eq_five_entries (k : ℕ) : let T := markoffAt (.L :: replicate k .R)
    (∀ x ∈ tSingCF T, x ∈ ({1, 3, 6, 8} : Finset ℕ)) ∧ 4 ∉ tSingCF T ∧ 5 ∉ tSingCF T := by
  set p : TreePath := .L :: replicate k .R
  have h4 : 4 ∉ tSingCF (markoffAt p) := by rw [four_mem_tSingCF_iff]; simp [p]
  have h5 : 5 ∉ tSingCF (markoffAt p) := by
    rw [five_mem_tSingCF_iff]; rintro ⟨q, hq, hL⟩; simp [← (cons.inj hq).2] at hL
  refine ⟨fun x hx ↦ ?_, h4, h5⟩; have hsub := mem_tSingCF_subset (markoffAt p) x hx
  have hx4 : x ≠ 4 := fun h ↦ h4 (h ▸ hx); have hx5 : x ≠ 5 := fun h ↦ h5 (h ▸ hx)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hsub ⊢
  rcases hsub with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
/-- Repaired Pell-subtree equivalence for `p ≠ []` with `(markoffAt p).f ≠ 5`. -/
theorem tSingCF_pell_subtree_iff {p : TreePath} (hp : p ≠ []) (hf5 : (markoffAt p).f ≠ 5) : ((∃ q, p
  = .R :: q) ↔ 4 ∈ tSingCF (markoffAt p)) ∧ (4 ∈ tSingCF (markoffAt p) ↔ ∀ x ∈ tSingCF (markoffAt
  p), x ∈ ({1, 3, 4, 6, 8} : Finset ℕ)) := by
  have h1 : (∃ q, p = .R :: q) ↔ 4 ∈ tSingCF (markoffAt p) := by
    rw [four_mem_tSingCF_iff]; simp [hp]
  refine ⟨h1, fun h4 ↦ by obtain ⟨q, rfl⟩ := h1.mpr h4; exact (tSingCF_pell_subtree q).2,
    fun hsub ↦ ?_⟩
  rcases p with _ | ⟨_ | _, q⟩ <;> [exact absurd rfl hp; skip; exact (tSingCF_pell_subtree q).1]
  exfalso; exact hf5 ((markoffAt_f_eq_five_iff (.L :: q)).mpr ⟨q.length, by
    rw [← repR_noL fun hL ↦ by
      have := hsub 5 ((five_mem_tSingCF_iff (.L :: q)).mpr ⟨q, rfl, hL⟩); simp at this]⟩)
/-- Root-inclusive Pell-subtree equivalence for `(markoffAt p).f ≠ 5`: the root `(1, 5, 2)`
(`p = []`) has `tSingCF = [6, 4]`, so `p = [] ∨ ∃ q, p = .R :: q` holds without `p ≠ []`. -/
theorem tSingCF_pell_subtree_or_root_iff {p : TreePath} (hf5 : (markoffAt p).f ≠ 5) :
    ((p = [] ∨ ∃ q, p = .R :: q) ↔ 4 ∈ tSingCF (markoffAt p)) ∧
      (4 ∈ tSingCF (markoffAt p) ↔
        ∀ x ∈ tSingCF (markoffAt p), x ∈ ({1, 3, 4, 6, 8} : Finset ℕ)) := by
  refine ⟨(four_mem_tSingCF_iff p).symm, ?_⟩
  rcases eq_or_ne p [] with rfl | hp
  · simp [tSingCF_rootTriple]
  · exact (tSingCF_pell_subtree_iff hp hf5).2
/-- Repaired Fibonacci-subtree equivalence for `(markoffAt p).g > 13` with `(markoffAt p).f ≠ 5`. -/
theorem tSingCF_fibonacci_subtree_iff {p : TreePath} (hg : 13 < (markoffAt p).g) (hf5 : (markoffAt
  p).f ≠ 5) : ((∃ q, p = .L :: q) ↔ 5 ∈ tSingCF (markoffAt p)) ∧ (5 ∈ tSingCF (markoffAt p) ↔ ∀ x ∈
  tSingCF (markoffAt p), x ∈ ({1, 3, 5, 6, 8} : Finset ℕ)) := by
  rcases p with _ | ⟨_ | _, q⟩; · simp at hg
  · have h5 := (five_mem_tSingCF_iff (.L :: q)).mpr ⟨q, rfl, by
      by_contra hnoL
      exact hf5 ((markoffAt_f_eq_five_iff (.L :: q)).mpr ⟨q.length, by rw [← repR_noL hnoL]⟩)⟩
    exact ⟨⟨fun _ ↦ h5, fun _ ↦ ⟨q, rfl⟩⟩, fun _ ↦ fg_mem (fib_inv q).1, fun _ ↦ h5⟩
  · have hno5 : 5 ∉ tSingCF (markoffAt (.R :: q)) := by rw [five_mem_tSingCF_iff]; simp
    exact ⟨⟨by simp, fun h ↦ absurd h hno5⟩, fun h ↦ absurd h hno5, fun hsub ↦ by
      have := hsub 4 (tSingCF_pell_subtree q).1; simp at this⟩
/-- Counterexample at `T = markoffAt [.L, .R]` (`(13, 194, 5)`) showing a left-subtree Markoff
triple with `g > 13` can omit `5` and have partial quotients in `{1, 3, 4, 6, 8}`. -/
theorem cor_7_7_paper_counterexample : let T := markoffAt [.L, .R]
    T.e = 13 ∧ T.g = 194 ∧ T.f = 5 ∧ 13 < T.g ∧ (∃ q, pathOfTriple T = .L :: q) ∧
      (¬ ∃ q, pathOfTriple T = .R :: q) ∧ tSingCF T = [6, 3, 1, 6, 8, 1, 3, 6] ∧ 5 ∉ tSingCF T ∧
      (∀ x ∈ tSingCF T, x ∈ ({1, 3, 4, 6, 8} : Finset ℕ)) := by
  have hcf : tSingCF (markoffAt [.L, .R]) = [6, 3, 1, 6, 8, 1, 3, 6] :=
    (tSingCF_fibonacci_rightMut (n := 3) le_rfl).1.trans (by decide)
  refine ⟨rfl, rfl, rfl, by decide, ⟨[.R], by simp⟩, by simp, hcf, ?_, ?_⟩ <;> rw [hcf] <;> decide
end Papers.arxiv_2210_12982

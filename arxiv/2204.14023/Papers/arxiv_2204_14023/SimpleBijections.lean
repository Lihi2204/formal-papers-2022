module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Heuberger, Sarah J. Selkirk,
   Stephan Wagner, "Enumeration of Generalized Dyck Paths Based on the Height of Down-Steps
   Modulo $k$", arXiv:2204.14023 (v1), https://arxiv.org/abs/2204.14023, DOI:
   https://doi.org/10.37236/11218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Papers.arxiv_2204_14023.Defs
public import Papers.arxiv_2204_14023.DyckStats
public import Papers.arxiv_2204_14023.GridModel
public import Papers.arxiv_2204_14023.OddDownDecomp
public import Papers.arxiv_2204_14023.StepExpansion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Special-Case Bijections for $2_t$-Dyck Paths

This module formalizes the three bijective correspondences of Section 3.1 (,
Figure 4 ) of `arXiv:2204.14023v1` under standard Lean axioms:

1. Bijection between $\mathcal{K}_{2, 1}^n(1, n - 1)$ and marked peaks in classical Dyck words of
   semilength $n$ (OEIS A001700), together with the Figure 4 benchmark examples.
2. Bijection between $\mathcal{K}_{2, 0}^n(1, n - 1)$ and marked valleys in classical Dyck words of
   semilength $n$ (OEIS A002054).
3. Bijection between $\mathcal{K}_{2, 0}^n(n - 1, 1)$ and classical Dyck words of semilength
   $n - 1$ for $n \ge 1$ (Catalan numbers, OEIS A000108), together with the $n = 0$ boundary case.

## Main declarations

- `Papers.arxiv_2204_14023.splitOddUDU`: computable extractor of `(L, R)` around the unique odd
  down-step block `[.U, .D, .U]`.
- `Papers.arxiv_2204_14023.equivTwoOneMarkedPeak`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_one_eq_card_markedPeak`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_one_eq_sum_peaks`,
  `Papers.arxiv_2204_14023.fig4Path`, `Papers.arxiv_2204_14023.fig4Path_equivTwoOneMarkedPeak`,
  `Papers.arxiv_2204_14023.fig4SmallPath`,
  `Papers.arxiv_2204_14023.fig4SmallPath_equivTwoOneMarkedPeak`: bijection with marked peaks
  (OEIS A001700) and Figure 4 benchmark checks.
- `Papers.arxiv_2204_14023.equivTwoZeroMarkedValley`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_one_eq_card_markedValley`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_one_eq_sum_valleys`: bijection with
  marked valleys (OEIS A002054).
- `Papers.arxiv_2204_14023.upBeforeDown_last_eq_two_mul_of_downStepCountMod_eq`,
  `Papers.arxiv_2204_14023.equivTwoZeroLastEvenDyckWord`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_last_even_eq_catalan`,
  `Papers.arxiv_2204_14023.card_pathsWithModCounts_two_zero_last_even_zero`: bijection with
  shorter Dyck words counted by `catalan (n - 1)` (OEIS A000108) and the $n = 0$ boundary check.

## Source correspondence

- `modk.tex` (lines 754–815, , Figure 4
  , OEIS A001700): `equivTwoOneMarkedPeak`,
  `card_pathsWithModCounts_two_one_eq_card_markedPeak`,
  `card_pathsWithModCounts_two_one_eq_sum_peaks`, `fig4Path`, `fig4Path_equivTwoOneMarkedPeak`,
  `fig4SmallPath`, `fig4SmallPath_equivTwoOneMarkedPeak`.
- `modk.tex` (lines 817–820, OEIS A002054):
  `equivTwoZeroMarkedValley`, `card_pathsWithModCounts_two_zero_one_eq_card_markedValley`,
  `card_pathsWithModCounts_two_zero_one_eq_sum_valleys`.
- `modk.tex` (lines 822–826, OEIS A000108):
  `upBeforeDown_last_eq_two_mul_of_downStepCountMod_eq`, `equivTwoZeroLastEvenDyckWord`,
  `card_pathsWithModCounts_two_zero_last_even_eq_catalan`,
  `card_pathsWithModCounts_two_zero_last_even_zero`.

## Formalization Notes

None.
-/

public section

open scoped Finset

namespace Papers.arxiv_2204_14023

/-! ### 1. Shared 2-adic parity-automaton and displacement helpers -/

private lemma modEq_two_even_iff {a : ℕ} :
    ((a : ℤ) ≡ (2 : ℤ) [ZMOD (2 : ℤ)]) ↔ Even a := by rw [Int.ModEq, Nat.even_iff]; omega

private lemma sum_fin_two (f : Fin 2 → ℕ) : ∑ j : Fin 2, f j = f 0 + f 1 := by
  have h : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [h, Finset.sum_pair (by decide)]

private lemma downStepCountMod_two_pair_eq {t n : ℕ} (p : GenDyckPath 2 t n)
    (a b : ℕ) (h0 : p.downStepCountMod 0 = a) (h1 : p.downStepCountMod 1 = b) :
    p.downStepCountMod = ![a, b] := by
  ext j; rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
  · exact h0
  · obtain rfl : j' = 0 := Subsingleton.elim _ _; exact h1

private lemma downStepCountMod_two_snd_of_fst {t n : ℕ} (p : GenDyckPath 2 t n)
    (h0 : p.downStepCountMod 0 = 1) : p.downStepCountMod = ![1, n - 1] := by
  have hsum := GenDyckPath.sum_downStepCountMod (by decide : 0 < 2) p
  rw [sum_fin_two, h0] at hsum; exact downStepCountMod_two_pair_eq p 1 (n - 1) h0 (by omega)

private lemma downStepCountMod_two_fst_of_snd {t n : ℕ} (p : GenDyckPath 2 t n)
    (h1 : p.downStepCountMod 1 = 1) : p.downStepCountMod = ![n - 1, 1] := by
  have hsum := GenDyckPath.sum_downStepCountMod (by decide : 0 < 2) p
  rw [sum_fin_two, h1] at hsum; exact downStepCountMod_two_pair_eq p (n - 1) 1 (by omega) h1

private lemma oddDownCountAux_append (b : Bool) (l₁ l₂ : List DyckStep) :
    oddDownCountAux b (l₁ ++ l₂) =
      oddDownCountAux b l₁ + oddDownCountAux (xor b (l₁.count .U % 2 == 1)) l₂ := by
  induction l₁ generalizing b with
  | nil => simp
  | cons s r ih => cases s with
    | U =>
      simp only [List.cons_append, oddDownCountAux_cons_U, List.count_cons_self, ih (!b)]
      congr 2
      rcases Nat.mod_two_eq_zero_or_one (r.count .U) with h | h <;> cases b <;>
        simp [h, show (r.count .U + 1) % 2 = 1 - r.count .U % 2 by omega]
    | D => cases b <;> simp [ih, Nat.add_assoc]

private lemma oddDownCountAux_add_flip (b : Bool) (l : List DyckStep) :
    oddDownCountAux b l + oddDownCountAux (!b) l = l.count .D := by
  induction l generalizing b with
  | nil => simp
  | cons s r ih => cases s with
    | U =>
      simp only [oddDownCountAux_cons_U, Bool.not_not,
        List.count_cons_of_ne (by decide : DyckStep.U ≠ .D)]
      rw [add_comm, ih]
    | D =>
      have h := ih false
      cases b <;>
        simp only [oddDownCountAux_false_cons_D, oddDownCountAux_true_cons_D, Bool.not_false,
          Bool.not_true, List.count_cons_self] at h ⊢ <;> omega

private lemma countP_odd_upCountsFrom (c : ℕ) (l : List DyckStep) :
    (GenDyckPath.upCountsFrom c l).countP (fun u ↦ u % 2 == 1) =
      oddDownCountAux (c % 2 == 1) l := by
  induction l generalizing c with
  | nil => simp
  | cons s r ih => cases s with
    | U =>
      simp only [GenDyckPath.upCountsFrom_cons_U, oddDownCountAux_cons_U, ih]; congr 1
      rcases Nat.mod_two_eq_zero_or_one c with hc | hc <;>
        simp [hc, show (c + 1) % 2 = 1 - c % 2 by omega]
    | D =>
      simp only [GenDyckPath.upCountsFrom_cons_D, List.countP_cons, ih]
      cases h : (c % 2 == 1) <;> simp [Nat.add_comm]

private lemma length_upCountsFrom_eq (c : ℕ) (l : List DyckStep) :
    (GenDyckPath.upCountsFrom c l).length = l.count .D := by
  induction l generalizing c with | nil => simp | cons s r ih => cases s <;> simp [ih]

private lemma card_fin_filter_mod_two_eq_countP :
    ∀ us : List ℕ,
      #{m : Fin us.length | (us[m.val] : ℤ) ≡ 1 [ZMOD 2]} =
        us.countP (fun u ↦ u % 2 == 1)
  | [] => by simp
  | u :: rest => by
    rw [Finset.card_filter]
    change (∑ m : Fin (rest.length + 1),
      if ((u :: rest)[m.val] : ℤ) ≡ 1 [ZMOD 2] then 1 else 0) = _
    rw [Fin.sum_univ_succ, List.countP_cons]
    simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    rw [← Finset.card_filter, card_fin_filter_mod_two_eq_countP rest]
    have hiff : ((u : ℤ) ≡ 1 [ZMOD 2]) ↔ u % 2 = 1 := by rw [Int.ModEq]; omega
    by_cases h : u % 2 = 1 <;> simp [hiff, h, Nat.add_comm]

private lemma downStepCountMod_zero_eq_oddDownCountAux_gen {t n : ℕ} (p : GenDyckPath 2 t n) :
    p.downStepCountMod 0 = oddDownCountAux false p.steps := by
  rw [GenDyckPath.downStepCountMod_eq_card_upBeforeDown]
  simp only [Fin.val_zero, Nat.cast_zero, zero_add, Nat.cast_ofNat]
  set us := GenDyckPath.upCountsFrom 0 p.steps
  have hlen : us.length = n := by rw [length_upCountsFrom_eq, p.count_down]
  have hbij : #{m : Fin n | (p.upBeforeDown m : ℤ) ≡ 1 [ZMOD 2]} =
      #{m : Fin us.length | (us[m.val] : ℤ) ≡ 1 [ZMOD 2]} := by
    refine Finset.card_bij (fun m _ ↦ (⟨m.val, hlen.symm ▸ m.isLt⟩ : Fin us.length))
      (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)) fun m hm ↦ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      simpa [GenDyckPath.upBeforeDown_eq_upCountsFrom, us] using hm
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢
      refine ⟨⟨m.val, hlen ▸ m.isLt⟩, ?_, rfl⟩
      simpa [GenDyckPath.upBeforeDown_eq_upCountsFrom, us] using hm
  rw [hbij, card_fin_filter_mod_two_eq_countP]
  simpa [us] using countP_odd_upCountsFrom 0 p.steps

private lemma downStepCountMod_one_eq_oddDownCountAux_true {t n : ℕ} (p : GenDyckPath 2 t n) :
    p.downStepCountMod 1 = oddDownCountAux true p.steps := by
  have hsum := GenDyckPath.sum_downStepCountMod (by decide : 0 < 2) p
  have hflip := oddDownCountAux_add_flip false p.steps
  rw [sum_fin_two, downStepCountMod_zero_eq_oddDownCountAux_gen] at hsum
  rw [p.count_down] at hflip; simp only [Bool.not_false] at hflip; omega

private lemma oddDownCountAux_evenUp_zero {L : List DyckStep} (hL : IsEvenUpList L) :
    oddDownCountAux false L = 0 ∧ L.count .U % 2 = 0 := by
  obtain ⟨u, rfl⟩ := isEvenUpList_iff_exists_expandSteps.mp hL
  refine ⟨?_, by simp⟩
  induction u with | nil => simp | cons s u ih => cases s <;> simpa using ih

private lemma oddDownCountAux_eq_zero_iff_even {l : List DyckStep} (heven : l.count .U % 2 = 0) :
    oddDownCountAux false l = 0 ↔ IsEvenUpList l := by
  match l with
  | [] => simp
  | [.U] => simp at heven
  | .U :: .D :: _ => simp
  | .D :: rest =>
    simpa using oddDownCountAux_eq_zero_iff_even (l := rest) (by simpa using heven)
  | .U :: .U :: rest =>
    have hrest : rest.count .U % 2 = 0 := by simp only [List.count_cons_self] at heven; omega
    simpa using oddDownCountAux_eq_zero_iff_even hrest

private lemma oddDownCountAux_eq_zero_iff_odd {l : List DyckStep} (hodd : l.count .U % 2 = 1) :
    oddDownCountAux false l = 0 ↔ ∃ M, IsEvenUpList M ∧ l = M ++ [.U] := by
  constructor
  · intro h0
    match l with
    | [] => simp at hodd
    | [.U] => exact ⟨[], isEvenUpList_nil, rfl⟩
    | .U :: .D :: _ => simp at h0
    | .D :: rest =>
      simp only [oddDownCountAux_false_cons_D] at h0
      obtain ⟨M, hM, rfl⟩ := (oddDownCountAux_eq_zero_iff_odd (by simpa using hodd)).mp h0
      exact ⟨.D :: M, isEvenUpList_D_cons.mpr hM, rfl⟩
    | .U :: .U :: rest =>
      simp only [oddDownCountAux_cons_U, Bool.not_false, Bool.not_true] at h0
      have hrest : rest.count .U % 2 = 1 := by simp only [List.count_cons_self] at hodd; omega
      obtain ⟨M, hM, rfl⟩ := (oddDownCountAux_eq_zero_iff_odd hrest).mp h0
      exact ⟨.U :: .U :: M, isEvenUpList_U_U_cons.mpr hM, rfl⟩
  · rintro ⟨M, hM, rfl⟩
    obtain ⟨hM0, hMeven⟩ := oddDownCountAux_evenUp_zero hM
    rw [oddDownCountAux_append, hM0, hMeven]; simp

private lemma oddDownCountAux_eq_one_iff {l : List DyckStep} (heven : l.count .U % 2 = 0) :
    oddDownCountAux false l = 1 ↔
      ∃ L R, IsEvenUpList L ∧ IsEvenUpList R ∧ l = L ++ [.U, .D, .U] ++ R := by
  constructor
  · intro h1
    match l with
    | [] => simp at h1
    | [.U] => simp at heven
    | .D :: rest =>
      simp only [oddDownCountAux_false_cons_D] at h1
      obtain ⟨L, R, hL, hR, rfl⟩ := (oddDownCountAux_eq_one_iff (by simpa using heven)).mp h1
      exact ⟨.D :: L, R, isEvenUpList_D_cons.mpr hL, hR, rfl⟩
    | .U :: .U :: rest =>
      simp only [oddDownCountAux_cons_U, Bool.not_false, Bool.not_true] at h1
      have hrest : rest.count .U % 2 = 0 := by simp only [List.count_cons_self] at heven; omega
      obtain ⟨L, R, hL, hR, rfl⟩ := (oddDownCountAux_eq_one_iff hrest).mp h1
      exact ⟨.U :: .U :: L, R, isEvenUpList_U_U_cons.mpr hL, hR, rfl⟩
    | .U :: .D :: tail =>
      simp only [oddDownCountAux_cons_U, Bool.not_false, oddDownCountAux_true_cons_D] at h1
      cases tail with
      | nil => simp at heven
      | cons s R => cases s with
        | D => simp at h1
        | U =>
          simp only [oddDownCountAux_cons_U, Bool.not_true] at h1
          have hR_even : R.count .U % 2 = 0 := by
            simp only [List.count_cons_self,
              List.count_cons_of_ne (by decide : DyckStep.D ≠ .U)] at heven; omega
          exact ⟨[], R, isEvenUpList_nil,
            (oddDownCountAux_eq_zero_iff_even hR_even).mp (by omega), rfl⟩
  · rintro ⟨L, R, hL, hR, rfl⟩
    obtain ⟨hL0, hLe⟩ := oddDownCountAux_evenUp_zero hL
    obtain ⟨hR0, _⟩ := oddDownCountAux_evenUp_zero hR
    rw [List.append_assoc, oddDownCountAux_append, hL0, hLe]; simp [hR0]

private lemma neg_t_le_disp2_take {t n : ℕ} (p : GenDyckPath 2 t n) (j : ℕ) :
    -(t : ℤ) ≤ disp2 (p.steps.take j) := by
  have h := p.neg_t_le_height j; rw [p.height_eq_count_up_sub] at h; simpa [disp2_def] using h

private lemma height_ge_one_of_neg_one_le_disp2 {l : List DyckStep}
    (hge : ∀ j, -(1 : ℤ) ≤ disp2 (l.take j)) :
    ∀ m ≤ l.length, -(1 : ℤ) ≤ ((l.take m).map (GenDyckPath.stepDisplacement 2)).sum := fun m _ ↦
  by rw [GenDyckPath.sum_map_stepDisplacement]; simpa [disp2_def] using hge m

private lemma take_expandSteps_split :
    ∀ (u : List DyckStep) (k : ℕ), (∃ j, (expandSteps u).take k = expandSteps (u.take j)) ∨
      ∃ j, (expandSteps u).take k = expandSteps (u.take j) ++ [.U]
  | [], _ => Or.inl ⟨0, by simp⟩
  | .D :: _, 0 | .U :: _, 0 => Or.inl ⟨0, by simp⟩
  | .U :: _, 1 => Or.inr ⟨0, by simp⟩
  | .D :: u, k' + 1 => (take_expandSteps_split u k').imp (fun ⟨j, hj⟩ ↦ ⟨j + 1, by simp [hj]⟩)
      fun ⟨j, hj⟩ ↦ ⟨j + 1, by simp [hj]⟩
  | .U :: u, k' + 2 => (take_expandSteps_split u k').imp (fun ⟨j, hj⟩ ↦ ⟨j + 1, by simp [hj]⟩)
      fun ⟨j, hj⟩ ↦ ⟨j + 1, by simp [hj]⟩

private lemma isTwoZeroPrefix_of_neg_one_le_disp2 {l : List DyckStep} (hl : IsEvenUpList l)
    (hge : ∀ j, -(1 : ℤ) ≤ disp2 (l.take j)) : IsTwoZeroPrefix l := by
  obtain ⟨u, rfl⟩ := isEvenUpList_iff_exists_expandSteps.mp hl
  rw [isTwoZeroPrefix_iff]; intro k
  rcases take_expandSteps_split u k with ⟨j, hj⟩ | ⟨j, hj⟩
  · have hk := hge k; rw [hj, disp2_expandSteps] at hk ⊢; omega
  · have hsplit : expandSteps u = expandSteps (u.take j) ++ expandSteps (u.drop j) := by
      rw [← expandSteps_append, List.take_append_drop]
    have hpre := hge (expandSteps (u.take j)).length
    rw [show (expandSteps u).take (expandSteps (u.take j)).length = expandSteps (u.take j) by
      rw [hsplit, List.take_left], disp2_expandSteps] at hpre
    rw [hj, disp2_append, disp2_expandSteps, disp2_cons_U, disp2_nil]; omega

/-- Computable extraction of `(L, R)` from `L ++ [.U, .D, .U] ++ R` (`IsEvenUpList L`). -/
def splitOddUDU : List DyckStep → List DyckStep × List DyckStep
  | .D :: rest => let p := splitOddUDU rest; (.D :: p.1, p.2)
  | .U :: .U :: rest => let p := splitOddUDU rest; (.U :: .U :: p.1, p.2)
  | .U :: .D :: .U :: rest => ([], rest)
  | _ => ([], [])

@[simp, grind =] theorem splitOddUDU_D_cons (rest : List DyckStep) :
    splitOddUDU (.D :: rest) = (.D :: (splitOddUDU rest).1, (splitOddUDU rest).2) := by rfl

@[simp, grind =] theorem splitOddUDU_U_U_cons (rest : List DyckStep) :
    splitOddUDU (.U :: .U :: rest) =
      (.U :: .U :: (splitOddUDU rest).1, (splitOddUDU rest).2) := by rfl

@[simp, grind =] theorem splitOddUDU_U_D_U_cons (rest : List DyckStep) :
    splitOddUDU (.U :: .D :: .U :: rest) = ([], rest) := by rfl

private lemma splitOddUDU_eq (L R : List DyckStep) (hL : IsEvenUpList L) :
    splitOddUDU (L ++ [.U, .D, .U] ++ R) = (L, R) := by
  cases L with
  | nil => rfl
  | cons s rest => cases s with
    | D =>
      rw [isEvenUpList_D_cons] at hL; have ih := splitOddUDU_eq rest R hL
      simp only [List.cons_append, splitOddUDU_D_cons, ih]
    | U => cases rest with
      | nil => exact absurd hL not_isEvenUpList_singleton_U
      | cons s' rest' => cases s' with
        | D => exact absurd hL (not_isEvenUpList_U_D_cons rest')
        | U =>
          rw [isEvenUpList_U_U_cons] at hL; have ih := splitOddUDU_eq rest' R hL
          simp only [List.cons_append, splitOddUDU_U_U_cons, ih]
termination_by L.length

private lemma list_split_of_getElem?_pair {l : List DyckStep} {k : ℕ} {a b : DyckStep}
    (ha : l[k]? = some a) (hb : l[k + 1]? = some b) :
    l = l.take k ++ [a, b] ++ l.drop (k + 2) := by
  have hk : k + 1 < l.length := by
    by_contra! hge; rw [List.getElem?_eq_none hge] at hb; cases hb
  have ha' : l[k]'(Nat.lt_of_succ_lt hk) = a :=
    Option.some.inj (by rw [← List.getElem?_eq_getElem (Nat.lt_of_succ_lt hk)]; exact ha)
  have hb' : l[k + 1]'hk = b := Option.some.inj (by rw [← List.getElem?_eq_getElem hk]; exact hb)
  conv_lhs => rw [← List.take_append_drop k l,
    List.drop_eq_getElem_cons (Nat.lt_of_succ_lt hk), List.drop_eq_getElem_cons hk]
  rw [ha', hb']; simp [List.append_assoc]

private lemma reduceEvenSteps_UUD (R : List DyckStep) :
    reduceEvenSteps ([DyckStep.U, .U, .D] ++ R) = [.U, .D] ++ reduceEvenSteps R := by
  rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    reduceEvenSteps_U_U_cons, reduceEvenSteps_D_cons]; rfl

private lemma reduceEvenSteps_DUU (R : List DyckStep) :
    reduceEvenSteps ([DyckStep.D, .U, .U] ++ R) = [.D, .U] ++ reduceEvenSteps R := by
  rw [List.cons_append, List.cons_append, List.cons_append, List.nil_append,
    reduceEvenSteps_D_cons, reduceEvenSteps_U_U_cons]; rfl

private lemma count_swap3_eq (L mid₁ mid₂ R : List DyckStep) (s : DyckStep)
    (h : mid₁.count s = mid₂.count s) : (L ++ mid₂ ++ R).count s = (L ++ mid₁ ++ R).count s := by
  simp only [List.append_assoc, List.count_append, h]

private lemma take_swap3_ge (L M R : List DyckStep) {j : ℕ} (hj : L.length + M.length ≤ j) :
    (L ++ M ++ R).take j = L ++ M ++ R.take (j - (L.length + M.length)) := by
  have hlen : (L ++ M).length = L.length + M.length := List.length_append
  rw [List.take_append, List.take_of_length_le (by rw [hlen]; omega), hlen]

private lemma disp2_take_swap3 (L mid₁ mid₂ R : List DyckStep)
    (hlen₁ : mid₁.length = 3) (hlen₂ : mid₂.length = 3)
    (hdisp : disp2 mid₁ = disp2 mid₂) (j : ℕ) :
    (j ≤ L.length → disp2 ((L ++ mid₂ ++ R).take j) = disp2 ((L ++ mid₁ ++ R).take j)) ∧
    (j = L.length + 1 → disp2 ((L ++ mid₂ ++ R).take j) = disp2 L + disp2 (mid₂.take 1)) ∧
    (j = L.length + 2 → disp2 ((L ++ mid₂ ++ R).take j) = disp2 L + disp2 (mid₂.take 2)) ∧
    (L.length + 3 ≤ j → disp2 ((L ++ mid₂ ++ R).take j) = disp2 ((L ++ mid₁ ++ R).take j)) := by
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_, fun hj ↦ ?_⟩
  · rw [List.append_assoc, List.append_assoc, List.take_append_of_le_length hj,
      List.take_append_of_le_length hj]
  · rw [hj, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega), disp2_append]
  · rw [hj, List.append_assoc, List.take_append, List.take_of_length_le (by omega),
      Nat.add_sub_cancel_left, List.take_append_of_le_length (by omega), disp2_append]
  · rw [take_swap3_ge L mid₂ R (by omega), take_swap3_ge L mid₁ R (by omega), hlen₁, hlen₂,
      disp2_append, disp2_append, disp2_append, disp2_append, hdisp]

private lemma disp2_swap3_bound {L mid₁ mid₂ R : List DyckStep} {c : ℤ}
    (hlen₁ : mid₁.length = 3) (hlen₂ : mid₂.length = 3) (hdisp : disp2 mid₁ = disp2 mid₂)
    (hpre : ∀ j, c ≤ disp2 ((L ++ mid₁ ++ R).take j))
    (h1 : c ≤ disp2 L + disp2 (mid₂.take 1)) (h2 : c ≤ disp2 L + disp2 (mid₂.take 2)) :
    ∀ j, c ≤ disp2 ((L ++ mid₂ ++ R).take j) := fun j ↦ by
  have hsw := disp2_take_swap3 L mid₁ mid₂ R hlen₁ hlen₂ hdisp j
  rcases (by omega : j ≤ L.length ∨ j = L.length + 1 ∨ j = L.length + 2 ∨ L.length + 3 ≤ j) with
    h | h | h | h
  · rw [hsw.1 h]; exact hpre j
  · rw [hsw.2.1 h]; exact h1
  · rw [hsw.2.2.1 h]; exact h2
  · rw [hsw.2.2.2 h]; exact hpre j

private lemma expandSteps_take_drop_pair {L R ab w : List DyckStep} (hL : IsEvenUpList L)
    (hR : IsEvenUpList R) (hab : ab.length = 2)
    (hw : w = reduceEvenSteps L ++ ab ++ reduceEvenSteps R) :
    expandSteps (w.take (reduceEvenSteps L).length) ++ [DyckStep.U, .D, .U] ++
      expandSteps (w.drop ((reduceEvenSteps L).length + 2)) = L ++ [.U, .D, .U] ++ R := by
  have htake : w.take (reduceEvenSteps L).length = reduceEvenSteps L := by
    rw [hw, List.append_assoc, List.take_left]
  have hdrop : w.drop ((reduceEvenSteps L).length + 2) = reduceEvenSteps R := by
    have hlen : (reduceEvenSteps L ++ ab).length = (reduceEvenSteps L).length + 2 := by simp [hab]
    rw [hw, ← hlen, List.drop_left]
  rw [htake, hdrop, expandSteps_reduceEvenSteps hL, expandSteps_reduceEvenSteps hR]

/-! ### 2. Bijection 1: $\mathcal{K}_{2, 1}^n(1, n - 1) \simeq \mathrm{MarkedPeak}\ n$ -/

private lemma udu_to_uud_word_aux {n : ℕ} (p : GenDyckPath 2 1 n)
    (hc0 : p.downStepCountMod 0 = 1) :
    let (L, R) := splitOddUDU p.steps
    ∃ (_ : IsEvenUpList L) (_ : IsEvenUpList R),
      p.steps = L ++ [DyckStep.U, .D, .U] ++ R ∧
      (L ++ [DyckStep.U, .U, .D] ++ R).count .U =
        2 * (L ++ [DyckStep.U, .U, .D] ++ R).count .D ∧
      IsTwoZeroPrefix (L ++ [DyckStep.U, .U, .D] ++ R) ∧
      IsEvenUpList (L ++ [DyckStep.U, .U, .D] ++ R) := by
  rw [downStepCountMod_zero_eq_oddDownCountAux_gen] at hc0
  obtain ⟨L, R, hL, hR, hsteps⟩ :=
    (oddDownCountAux_eq_one_iff (by rw [p.count_up]; omega)).mp hc0
  rw [show splitOddUDU p.steps = (L, R) by rw [hsteps, splitOddUDU_eq L R hL]]; dsimp only
  have heven' : IsEvenUpList (L ++ [DyckStep.U, .U, .D] ++ R) :=
    isEvenUpList_append (isEvenUpList_append hL (by decide)) hR
  have hdisp_p : ∀ j, -(1 : ℤ) ≤ disp2 ((L ++ [DyckStep.U, .D, .U] ++ R).take j) := fun j ↦ by
    simpa [hsteps] using neg_t_le_disp2_take p j
  have hdisp_L : -(1 : ℤ) ≤ disp2 L := by
    simpa [List.append_assoc, List.take_left] using hdisp_p L.length
  have hge' := disp2_swap3_bound (mid₁ := [DyckStep.U, .D, .U]) (mid₂ := [DyckStep.U, .U, .D])
    rfl rfl (by simp) hdisp_p (by simp; omega) (by simp; omega)
  refine ⟨hL, hR, hsteps, ?_, isTwoZeroPrefix_of_neg_one_le_disp2 heven' hge', heven'⟩
  rw [count_swap3_eq L [.U, .D, .U] [.U, .U, .D] R .U rfl,
    count_swap3_eq L [.U, .D, .U] [.U, .U, .D] R .D rfl, ← hsteps, p.count_up, p.count_down]

private def toMarkedPeak {n : ℕ}
    (p : {p : GenDyckPath 2 1 n // p.downStepCountMod = ![1, n - 1]}) : MarkedPeak n :=
  let hc0 : p.1.downStepCountMod 0 = 1 := by simpa using congrFun p.2 0
  let L := (splitOddUDU p.1.steps).1; let R := (splitOddUDU p.1.steps).2
  let haux := udu_to_uud_word_aux p.1 hc0
  let w : DyckWord :=
    ofEvenUpList (L ++ [.U, .U, .D] ++ R) haux.2.2.2.1
      (count_D_le_of_isTwoZeroPrefix haux.2.2.2.2.1) haux.2.2.2.2.2
  have hsem : w.semilength = n := by
    rw [semilength_ofEvenUpList, count_swap3_eq L [.U, .D, .U] [.U, .U, .D] R .D rfl,
      ← haux.2.2.1, p.1.count_down]
  have hw_list : w.toList = reduceEvenSteps L ++ [.U, .D] ++ reduceEvenSteps R := by
    rw [toList_ofEvenUpList, List.append_assoc, reduceEvenSteps_append haux.1, reduceEvenSteps_UUD,
      ← List.append_assoc]
  have hidx_lt : (reduceEvenSteps L).length + 1 < 2 * n := by
    rw [← hsem, DyckWord.two_mul_semilength_eq_length, hw_list]; simp
  { word := w, semilength_eq := hsem, peakIdx := ⟨(reduceEvenSteps L).length, by omega⟩
    isPeak := by rw [isPeak_iff_getElem?]; simp [hw_list, List.append_assoc] }

private def ofMarkedPeak {n : ℕ} (mp : MarkedPeak n) :
    {p : GenDyckPath 2 1 n // p.downStepCountMod = ![1, n - 1]} :=
  let wL := mp.word.toList.take mp.peakIdx.val; let wR := mp.word.toList.drop (mp.peakIdx.val + 2)
  have hpk := isPeak_iff_getElem?.mp mp.isPeak
  have hsplit_w : mp.word.toList = wL ++ [.U, .D] ++ wR := list_split_of_getElem?_pair hpk.1 hpk.2
  let L := expandSteps wL; let R := expandSteps wR
  have hexp_eq : expandSteps mp.word.toList = L ++ [.U, .U, .D] ++ R := by
    conv_lhs => rw [hsplit_w]
    simp only [expandSteps_append, expandSteps_cons_U, expandSteps_cons_D, expandSteps_nil, L, R]
  let p : GenDyckPath 2 1 n :=
    { steps := L ++ [DyckStep.U, .D, .U] ++ R
      count_up := by
        rw [count_swap3_eq L [.U, .U, .D] [.U, .D, .U] R .U rfl, ← hexp_eq, count_U_expandSteps]
        exact congrArg (2 * ·) mp.semilength_eq
      count_down := by
        rw [count_swap3_eq L [.U, .U, .D] [.U, .D, .U] R .D rfl, ← hexp_eq, count_D_expandSteps,
          ← DyckWord.semilength_eq_count_D, mp.semilength_eq]
      height_ge := height_ge_one_of_neg_one_le_disp2 <| by
        have hpre : ∀ k, 0 ≤ disp2 ((L ++ [DyckStep.U, .U, .D] ++ R).take k) := fun k ↦ by
          simpa [hexp_eq] using isTwoZeroPrefix_iff.mp (isTwoZeroPrefix_expandSteps_word mp.word) k
        have hL0 : 0 ≤ disp2 L := by simpa [List.append_assoc, List.take_left] using hpre L.length
        exact disp2_swap3_bound (mid₁ := [DyckStep.U, .U, .D]) (mid₂ := [DyckStep.U, .D, .U])
          rfl rfl (by simp) (fun k ↦ by have := hpre k; omega) (by simp; omega) (by simp; omega) }
  have h0 : p.downStepCountMod 0 = 1 := by
    rw [downStepCountMod_zero_eq_oddDownCountAux_gen,
      oddDownCountAux_eq_one_iff (by rw [p.count_up]; omega)]
    exact ⟨L, R, isEvenUpList_expandSteps wL, isEvenUpList_expandSteps wR, rfl⟩
  ⟨p, downStepCountMod_two_snd_of_fst p h0⟩

/-- Bijection between $\mathcal{K}_{2, 1}^n(1, n - 1)$ and `MarkedPeak n` (OEIS A001700). -/
def equivTwoOneMarkedPeak (n : ℕ) :
    {p : GenDyckPath 2 1 n // p.downStepCountMod = ![1, n - 1]} ≃ MarkedPeak n where
  toFun := toMarkedPeak
  invFun := ofMarkedPeak
  left_inv p := by
    have haux := udu_to_uud_word_aux p.1 (by simpa using congrFun p.2 0)
    set L := (splitOddUDU p.1.steps).1; set R := (splitOddUDU p.1.steps).2
    have hw : (toMarkedPeak p).word.toList = reduceEvenSteps L ++ [.U, .D] ++ reduceEvenSteps R :=
      by
        change (ofEvenUpList (L ++ [.U, .U, .D] ++ R) _ _ _).toList = _
        rw [toList_ofEvenUpList, List.append_assoc, reduceEvenSteps_append haux.1,
          reduceEvenSteps_UUD, ← List.append_assoc]
    ext1; ext1
    exact (expandSteps_take_drop_pair haux.1 haux.2.1 rfl hw).trans haux.2.2.1.symm
  right_inv mp := by
    have hpk := isPeak_iff_getElem?.mp mp.isPeak
    let wL := mp.word.toList.take mp.peakIdx.val; let wR := mp.word.toList.drop (mp.peakIdx.val + 2)
    have hsplit_w : mp.word.toList = wL ++ [.U, .D] ++ wR := list_split_of_getElem?_pair hpk.1 hpk.2
    have hsp : splitOddUDU (ofMarkedPeak mp).1.steps = (expandSteps wL, expandSteps wR) :=
      splitOddUDU_eq (expandSteps wL) (expandSteps wR) (isEvenUpList_expandSteps wL)
    ext1
    · apply DyckWord.ext
      change (ofEvenUpList ((splitOddUDU (ofMarkedPeak mp).1.steps).1 ++ [.U, .U, .D] ++
        (splitOddUDU (ofMarkedPeak mp).1.steps).2) _ _ _).toList = mp.word.toList
      rw [toList_ofEvenUpList, hsp, List.append_assoc,
        reduceEvenSteps_append (isEvenUpList_expandSteps wL), reduceEvenSteps_UUD,
        reduceEvenSteps_expandSteps, reduceEvenSteps_expandSteps, hsplit_w]
      simp [List.append_assoc]
    · simp only [Fin.ext_iff]
      change (reduceEvenSteps (splitOddUDU (ofMarkedPeak mp).1.steps).1).length = mp.peakIdx.val
      rw [hsp, reduceEvenSteps_expandSteps, List.length_take_of_le]
      rw [← mp.word.two_mul_semilength_eq_length, mp.semilength_eq]; exact mp.peakIdx.isLt.le

@[simp, grind =] theorem word_toList_equivTwoOneMarkedPeak {n : ℕ}
    (p : {p : GenDyckPath 2 1 n // p.downStepCountMod = ![1, n - 1]}) :
    (equivTwoOneMarkedPeak n p).word.toList =
      reduceEvenSteps ((splitOddUDU p.1.steps).1 ++ [.U, .U, .D] ++ (splitOddUDU p.1.steps).2) := by
  change (ofEvenUpList _ _ _ _).toList = _; rw [toList_ofEvenUpList]

@[simp, grind =] theorem peakIdx_equivTwoOneMarkedPeak {n : ℕ}
    (p : {p : GenDyckPath 2 1 n // p.downStepCountMod = ![1, n - 1]}) :
    (equivTwoOneMarkedPeak n p).peakIdx.val =
      (reduceEvenSteps (splitOddUDU p.1.steps).1).length := by rfl

@[simp, grind =] theorem steps_equivTwoOneMarkedPeak_symm {n : ℕ} (mp : MarkedPeak n) :
    ((equivTwoOneMarkedPeak n).symm mp).1.steps =
      expandSteps (mp.word.toList.take mp.peakIdx.val) ++ [.U, .D, .U] ++
        expandSteps (mp.word.toList.drop (mp.peakIdx.val + 2)) := by rfl

/-- Cardinality equality $|\mathcal{K}_{2, 1}^n(1, n - 1)| = |\mathrm{MarkedPeak}\ n|$
(OEIS A001700). -/
theorem card_pathsWithModCounts_two_one_eq_card_markedPeak (n : ℕ) :
    #(GenDyckPath.pathsWithModCounts 2 1 n ![1, n - 1]) = Fintype.card (MarkedPeak n) := by
  rw [GenDyckPath.pathsWithModCounts_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (equivTwoOneMarkedPeak n)

/-- Cardinality equality equating $|\mathcal{K}_{2, 1}^n(1, n - 1)|$ with the total number of
peaks in all classical Dyck words of semilength `n`. -/
theorem card_pathsWithModCounts_two_one_eq_sum_peaks (n : ℕ) :
    #(GenDyckPath.pathsWithModCounts 2 1 n ![1, n - 1]) =
      ∑ w : {w : DyckWord // w.semilength = n}, #{p ∈ Finset.range (2 * n) | IsPeak w.1 p} := by
  rw [card_pathsWithModCounts_two_one_eq_card_markedPeak, card_markedPeak_eq_sum]

/-- Benchmark $2_1$-Dyck path of length $12$: `[1, -2, 1, 1, 1, 1, 1, -2, -2, 1, 1, -2]`. -/
def fig4Path : GenDyckPath 2 1 4 where
  steps := [.U, .D, .U, .U, .U, .U, .U, .D, .D, .U, .U, .D]
  count_up := by decide
  count_down := by decide
  height_ge m hm := by
    rw [GenDyckPath.sum_map_stepDisplacement]
    rcases (by simp at hm; omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨
        m = 7 ∨ m = 8 ∨ m = 9 ∨ m = 10 ∨ m = 11 ∨ m = 12) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem downStepCountMod_fig4Path : fig4Path.downStepCountMod = ![1, 3] :=
  downStepCountMod_two_snd_of_fst fig4Path
    (by rw [downStepCountMod_zero_eq_oddDownCountAux_gen]; simp [fig4Path])

/-- Mapping check: `fig4Path` maps to `[.U, .D, .U, .U, .D, .D, .U, .D]` with marked peak at
index `0`. -/
theorem fig4Path_equivTwoOneMarkedPeak :
    (equivTwoOneMarkedPeak 4 ⟨fig4Path, downStepCountMod_fig4Path⟩).word.toList =
        [.U, .D, .U, .U, .D, .D, .U, .D] ∧
      (equivTwoOneMarkedPeak 4 ⟨fig4Path, downStepCountMod_fig4Path⟩).peakIdx.val = 0 := by
  rw [word_toList_equivTwoOneMarkedPeak, peakIdx_equivTwoOneMarkedPeak]
  simp only [fig4Path, splitOddUDU_U_D_U_cons, List.nil_append, List.cons_append,
    reduceEvenSteps_U_U_cons, reduceEvenSteps_D_cons, reduceEvenSteps_nil, List.length_nil,
    and_self]

/-- Length-3 benchmark $2_1$-Dyck path `[1, -2, 1]`. -/
def fig4SmallPath : GenDyckPath 2 1 1 where
  steps := [.U, .D, .U]
  count_up := by decide
  count_down := by decide
  height_ge m hm := by
    rw [GenDyckPath.sum_map_stepDisplacement]
    rcases (by simp at hm; omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with
      rfl | rfl | rfl | rfl <;> decide

theorem downStepCountMod_fig4SmallPath : fig4SmallPath.downStepCountMod = ![1, 0] :=
  downStepCountMod_two_snd_of_fst fig4SmallPath
    (by rw [downStepCountMod_zero_eq_oddDownCountAux_gen]; simp [fig4SmallPath])

/-- Small-path mapping check: `[.U, .D, .U]` maps to `[.U, .D]` with marked peak at index `0`. -/
theorem fig4SmallPath_equivTwoOneMarkedPeak :
    (equivTwoOneMarkedPeak 1 ⟨fig4SmallPath, downStepCountMod_fig4SmallPath⟩).word.toList =
        [.U, .D] ∧
      (equivTwoOneMarkedPeak 1 ⟨fig4SmallPath, downStepCountMod_fig4SmallPath⟩).peakIdx.val =
        0 := by
  rw [word_toList_equivTwoOneMarkedPeak, peakIdx_equivTwoOneMarkedPeak]
  simp only [fig4SmallPath, splitOddUDU_U_D_U_cons, List.nil_append, List.cons_append,
    reduceEvenSteps_U_U_cons, reduceEvenSteps_D_cons, reduceEvenSteps_nil, List.length_nil,
    and_self]

/-! ### 3. Bijection 2: $\mathcal{K}_{2, 0}^n(1, n - 1) \simeq \mathrm{MarkedValley}\ n$ -/

private lemma udu_to_duu_word_aux {n : ℕ} (p : GenDyckPath 2 0 n)
    (hc0 : p.downStepCountMod 0 = 1) :
    let (L, R) := splitOddUDU p.steps
    ∃ (_ : IsEvenUpList L) (_ : IsEvenUpList R),
      p.steps = L ++ [DyckStep.U, .D, .U] ++ R ∧
      (L ++ [DyckStep.D, .U, .U] ++ R).count .U =
        2 * (L ++ [DyckStep.D, .U, .U] ++ R).count .D ∧
      IsTwoZeroPrefix (L ++ [DyckStep.D, .U, .U] ++ R) ∧
      IsEvenUpList (L ++ [DyckStep.D, .U, .U] ++ R) := by
  rw [downStepCountMod_zero_eq_oddDownCountAux] at hc0
  obtain ⟨L, R, hL, hR, hsteps⟩ :=
    (oddDownCountAux_eq_one_iff (by rw [p.count_up]; omega)).mp hc0
  rw [show splitOddUDU p.steps = (L, R) by rw [hsteps, splitOddUDU_eq L R hL]]; dsimp only
  have heven' : IsEvenUpList (L ++ [DyckStep.D, .U, .U] ++ R) :=
    isEvenUpList_append (isEvenUpList_append hL (by decide)) hR
  have hdisp_p : ∀ j, 0 ≤ disp2 ((L ++ [DyckStep.U, .D, .U] ++ R).take j) := fun j ↦ by
    simpa [hsteps] using isTwoZeroPrefix_iff.mp (isTwoZeroPrefix_of_genDyckPath p) j
  have hL2 : 2 ≤ disp2 L := by
    have h2 := hdisp_p (L.length + 2)
    have htake : (L ++ [DyckStep.U, .D, .U] ++ R).take (L.length + 2) = L ++ [.U, .D] := by
      rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
        Nat.add_sub_cancel_left]; rfl
    rw [htake, disp2_append, disp2_cons_U, disp2_cons_D, disp2_nil] at h2
    obtain ⟨m, hm⟩ := two_dvd_disp2_of_evenUp hL; omega
  have hpre' : IsTwoZeroPrefix (L ++ [DyckStep.D, .U, .U] ++ R) := isTwoZeroPrefix_iff.mpr <|
    disp2_swap3_bound (mid₁ := [DyckStep.U, .D, .U]) (mid₂ := [DyckStep.D, .U, .U])
      rfl rfl (by simp) hdisp_p (by simp; omega) (by simp; omega)
  refine ⟨hL, hR, hsteps, ?_, hpre', heven'⟩
  rw [count_swap3_eq L [.U, .D, .U] [.D, .U, .U] R .U rfl,
    count_swap3_eq L [.U, .D, .U] [.D, .U, .U] R .D rfl, ← hsteps, p.count_up, p.count_down]

private def toMarkedValley {n : ℕ}
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![1, n - 1]}) : MarkedValley n :=
  let hc0 : p.1.downStepCountMod 0 = 1 := by simpa using congrFun p.2 0
  let L := (splitOddUDU p.1.steps).1; let R := (splitOddUDU p.1.steps).2
  let haux := udu_to_duu_word_aux p.1 hc0
  let w : DyckWord :=
    ofEvenUpList (L ++ [.D, .U, .U] ++ R) haux.2.2.2.1
      (count_D_le_of_isTwoZeroPrefix haux.2.2.2.2.1) haux.2.2.2.2.2
  have hsem : w.semilength = n := by
    rw [semilength_ofEvenUpList, count_swap3_eq L [.U, .D, .U] [.D, .U, .U] R .D rfl,
      ← haux.2.2.1, p.1.count_down]
  have hw_list : w.toList = reduceEvenSteps L ++ [.D, .U] ++ reduceEvenSteps R := by
    rw [toList_ofEvenUpList, List.append_assoc, reduceEvenSteps_append haux.1, reduceEvenSteps_DUU,
      ← List.append_assoc]
  have hidx_lt : (reduceEvenSteps L).length + 1 < 2 * n := by
    rw [← hsem, DyckWord.two_mul_semilength_eq_length, hw_list]; simp
  { word := w, semilength_eq := hsem, valleyIdx := ⟨(reduceEvenSteps L).length, by omega⟩
    isValley := by rw [isValley_iff_getElem?]; simp [hw_list, List.append_assoc] }

private def ofMarkedValley {n : ℕ} (mv : MarkedValley n) :
    {p : GenDyckPath 2 0 n // p.downStepCountMod = ![1, n - 1]} :=
  let wL := mv.word.toList.take mv.valleyIdx.val
  let wR := mv.word.toList.drop (mv.valleyIdx.val + 2)
  have hvl := isValley_iff_getElem?.mp mv.isValley
  have hsplit_w : mv.word.toList = wL ++ [.D, .U] ++ wR := list_split_of_getElem?_pair hvl.1 hvl.2
  let L := expandSteps wL; let R := expandSteps wR
  have hexp_eq : expandSteps mv.word.toList = L ++ [.D, .U, .U] ++ R := by
    conv_lhs => rw [hsplit_w]
    simp only [expandSteps_append, expandSteps_cons_U, expandSteps_cons_D, expandSteps_nil, L, R]
  have hpre_p : IsTwoZeroPrefix (L ++ [DyckStep.U, .D, .U] ++ R) := isTwoZeroPrefix_iff.mpr <| by
    have hpre : ∀ k, 0 ≤ disp2 ((L ++ [DyckStep.D, .U, .U] ++ R).take k) := fun k ↦ by
      simpa [hexp_eq] using isTwoZeroPrefix_iff.mp (isTwoZeroPrefix_expandSteps_word mv.word) k
    have hL2 : 2 ≤ disp2 L := by
      have h1 := hpre (L.length + 1)
      have htake : (L ++ [DyckStep.D, .U, .U] ++ R).take (L.length + 1) = L ++ [.D] := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le (by omega),
          Nat.add_sub_cancel_left]; rfl
      rw [htake, disp2_append, disp2_cons_D, disp2_nil] at h1; omega
    exact disp2_swap3_bound (mid₁ := [DyckStep.D, .U, .U]) (mid₂ := [DyckStep.U, .D, .U])
      rfl rfl (by simp) hpre (by simp; omega) (by simp; omega)
  let p : GenDyckPath 2 0 n :=
    { steps := L ++ [DyckStep.U, .D, .U] ++ R
      count_up := by
        rw [count_swap3_eq L [.D, .U, .U] [.U, .D, .U] R .U rfl, ← hexp_eq, count_U_expandSteps]
        exact congrArg (2 * ·) mv.semilength_eq
      count_down := by
        rw [count_swap3_eq L [.D, .U, .U] [.U, .D, .U] R .D rfl, ← hexp_eq, count_D_expandSteps,
          ← DyckWord.semilength_eq_count_D, mv.semilength_eq]
      height_ge := height_ge_of_isTwoZeroPrefix hpre_p }
  have h0 : p.downStepCountMod 0 = 1 := by
    rw [downStepCountMod_zero_eq_oddDownCountAux,
      oddDownCountAux_eq_one_iff (by rw [p.count_up]; omega)]
    exact ⟨L, R, isEvenUpList_expandSteps wL, isEvenUpList_expandSteps wR, rfl⟩
  ⟨p, downStepCountMod_two_snd_of_fst p h0⟩

/-- Bijection between $\mathcal{K}_{2, 0}^n(1, n - 1)$ and `MarkedValley n` (OEIS A002054). -/
def equivTwoZeroMarkedValley (n : ℕ) :
    {p : GenDyckPath 2 0 n // p.downStepCountMod = ![1, n - 1]} ≃ MarkedValley n where
  toFun := toMarkedValley
  invFun := ofMarkedValley
  left_inv p := by
    have haux := udu_to_duu_word_aux p.1 (by simpa using congrFun p.2 0)
    set L := (splitOddUDU p.1.steps).1; set R := (splitOddUDU p.1.steps).2
    have hw : (toMarkedValley p).word.toList =
        reduceEvenSteps L ++ [.D, .U] ++ reduceEvenSteps R := by
      change (ofEvenUpList (L ++ [.D, .U, .U] ++ R) _ _ _).toList = _
      rw [toList_ofEvenUpList, List.append_assoc, reduceEvenSteps_append haux.1,
        reduceEvenSteps_DUU, ← List.append_assoc]
    ext1; ext1
    exact (expandSteps_take_drop_pair haux.1 haux.2.1 rfl hw).trans haux.2.2.1.symm
  right_inv mv := by
    have hvl := isValley_iff_getElem?.mp mv.isValley
    let wL := mv.word.toList.take mv.valleyIdx.val
    let wR := mv.word.toList.drop (mv.valleyIdx.val + 2)
    have hsplit_w : mv.word.toList = wL ++ [.D, .U] ++ wR := list_split_of_getElem?_pair hvl.1 hvl.2
    have hsp : splitOddUDU (ofMarkedValley mv).1.steps = (expandSteps wL, expandSteps wR) :=
      splitOddUDU_eq (expandSteps wL) (expandSteps wR) (isEvenUpList_expandSteps wL)
    ext1
    · apply DyckWord.ext
      change (ofEvenUpList ((splitOddUDU (ofMarkedValley mv).1.steps).1 ++ [.D, .U, .U] ++
        (splitOddUDU (ofMarkedValley mv).1.steps).2) _ _ _).toList = mv.word.toList
      rw [toList_ofEvenUpList, hsp, List.append_assoc,
        reduceEvenSteps_append (isEvenUpList_expandSteps wL), reduceEvenSteps_DUU,
        reduceEvenSteps_expandSteps, reduceEvenSteps_expandSteps, hsplit_w]
      simp [List.append_assoc]
    · simp only [Fin.ext_iff]
      change (reduceEvenSteps (splitOddUDU (ofMarkedValley mv).1.steps).1).length = mv.valleyIdx.val
      rw [hsp, reduceEvenSteps_expandSteps, List.length_take_of_le]
      rw [← mv.word.two_mul_semilength_eq_length, mv.semilength_eq]; exact mv.valleyIdx.isLt.le

@[simp, grind =] theorem word_toList_equivTwoZeroMarkedValley {n : ℕ}
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![1, n - 1]}) :
    (equivTwoZeroMarkedValley n p).word.toList =
      reduceEvenSteps ((splitOddUDU p.1.steps).1 ++ [.D, .U, .U] ++ (splitOddUDU p.1.steps).2) := by
  change (ofEvenUpList _ _ _ _).toList = _; rw [toList_ofEvenUpList]

@[simp, grind =] theorem valleyIdx_equivTwoZeroMarkedValley {n : ℕ}
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![1, n - 1]}) :
    (equivTwoZeroMarkedValley n p).valleyIdx.val =
      (reduceEvenSteps (splitOddUDU p.1.steps).1).length := by rfl

@[simp, grind =] theorem steps_equivTwoZeroMarkedValley_symm {n : ℕ} (mv : MarkedValley n) :
    ((equivTwoZeroMarkedValley n).symm mv).1.steps =
      expandSteps (mv.word.toList.take mv.valleyIdx.val) ++ [.U, .D, .U] ++
        expandSteps (mv.word.toList.drop (mv.valleyIdx.val + 2)) := by rfl

/-- Cardinality equality $|\mathcal{K}_{2, 0}^n(1, n - 1)| = |\mathrm{MarkedValley}\ n|$
(OEIS A002054). -/
theorem card_pathsWithModCounts_two_zero_one_eq_card_markedValley (n : ℕ) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![1, n - 1]) = Fintype.card (MarkedValley n) := by
  rw [GenDyckPath.pathsWithModCounts_def, ← Fintype.card_subtype]
  exact Fintype.card_congr (equivTwoZeroMarkedValley n)

/-- Cardinality equality equating $|\mathcal{K}_{2, 0}^n(1, n - 1)|$ with the total number of
valleys in all classical Dyck words of semilength `n`. -/
theorem card_pathsWithModCounts_two_zero_one_eq_sum_valleys (n : ℕ) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![1, n - 1]) =
      ∑ w : {w : DyckWord // w.semilength = n}, #{v ∈ Finset.range (2 * n) | IsValley w.1 v} := by
  rw [card_pathsWithModCounts_two_zero_one_eq_card_markedValley, card_markedValley_eq_sum]

/-! ### 4. Bijection 3: $\mathcal{K}_{2, 0}^n(n - 1, 1)$ and Dyck words of semilength $n - 1$ -/

/-- For `1 ≤ n`, in any $2_0$-Dyck path `p` with `p.downStepCountMod = ![n - 1, 1]`, the last
down-step occurs after all `2 * n` up-steps and is the unique down-step with an even number of
preceding up-steps. -/
theorem upBeforeDown_last_eq_two_mul_of_downStepCountMod_eq {n : ℕ} (hn : 1 ≤ n)
    (p : GenDyckPath 2 0 n) (hp : p.downStepCountMod = ![n - 1, 1]) :
    p.upBeforeDown ⟨n - 1, by omega⟩ = 2 * n ∧
      ∀ m : Fin n, Even (p.upBeforeDown m) ↔ m.val = n - 1 := by
  have hval := GenDyckPath.isValidUpSeq_iff.mp p.isValidUpSeq_upBeforeDown
  have hlast : p.upBeforeDown ⟨n - 1, by omega⟩ = 2 * n := by
    have hle := hval.2.1 ⟨n - 1, by omega⟩; have hge := hval.2.2 ⟨n - 1, by omega⟩
    dsimp only at hge; omega
  refine ⟨hlast, fun m ↦ ?_⟩
  have h1 : p.downStepCountMod 1 = 1 := by simpa using congrFun hp 1
  rw [GenDyckPath.downStepCountMod_eq_card_upBeforeDown, Finset.card_eq_one] at h1
  obtain ⟨m₀, hm₀⟩ := h1
  simp only [Fin.val_one, Nat.cast_one, Nat.cast_ofNat] at hm₀
  have hmem_iff (x : Fin n) : x = m₀ ↔ Even (p.upBeforeDown x) := by
    have : x ∈ ({j : Fin n | (p.upBeforeDown j : ℤ) ≡ (1 + 1 : ℤ) [ZMOD (2 : ℤ)]} :
        Finset (Fin n)) ↔ x = m₀ := by rw [hm₀, Finset.mem_singleton]
    rw [← this, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    exact modEq_two_even_iff
  have hm₀_eq : m₀ = ⟨n - 1, by omega⟩ :=
    ((hmem_iff ⟨n - 1, by omega⟩).mpr (by rw [hlast]; exact even_two_mul n)).symm
  rw [← hmem_iff m, hm₀_eq, Fin.ext_iff]

private lemma lastEven_split_aux {n : ℕ} (hn : 1 ≤ n) (p : GenDyckPath 2 0 n)
    (hp : p.downStepCountMod = ![n - 1, 1]) :
    let M := (p.steps.drop 1).take (3 * n - 3)
    p.steps = [.U] ++ M ++ [.U, .D] ∧ M.count .U = 2 * (n - 1) ∧ M.count .D = n - 1 ∧
      IsEvenUpList M ∧ IsTwoZeroPrefix M := by
  have h1 : oddDownCountAux true p.steps = 1 := by
    rw [← downStepCountMod_one_eq_oddDownCountAux_true]; simpa using congrFun hp 1
  have hlen : p.steps.length = 3 * n := p.length_steps
  have hpre_p : ∀ k, 0 ≤ disp2 (p.steps.take k) :=
    isTwoZeroPrefix_iff.mp (isTwoZeroPrefix_of_genDyckPath p)
  have hhead : ∃ rest, p.steps = .U :: rest := by
    cases h : p.steps with
    | nil => rw [h] at hlen; simp at hlen; omega
    | cons s rest =>
      rcases DyckStep.dichotomy s with rfl | rfl
      · exact ⟨rest, rfl⟩
      · have h0 := hpre_p 1; rw [h] at h0; simp at h0
  obtain ⟨rest, hrest⟩ := hhead
  have hne : p.steps ≠ [] := by rw [hrest]; simp
  have hlast_D : p.steps.getLast hne = .D := by
    rcases DyckStep.dichotomy (p.steps.getLast hne) with hU | hD
    · exfalso
      set dl := p.steps.dropLast
      have hdl : dl ++ [p.steps.getLast hne] = p.steps := List.dropLast_append_getLast hne
      have h0 := hpre_p dl.length
      have htake : p.steps.take dl.length = dl := by
        conv_lhs => rw [← hdl]
        exact List.take_left
      rw [htake] at h0
      have hdisp_all : disp2 p.steps = 0 := by
        rw [disp2_def, p.count_up, p.count_down]; push_cast; ring
      have hdisp_split : disp2 p.steps = disp2 dl + disp2 [.U] := by
        conv_lhs => rw [← hdl, hU]; rw [disp2_append]
      rw [hdisp_all, disp2_cons_U, disp2_nil] at hdisp_split; omega
    · exact hD
  have hrest_ne : rest ≠ [] := by intro heq; rw [hrest, heq] at hlen; simp at hlen; omega
  have hrest_last : rest.getLast hrest_ne = .D := by
    have : p.steps.getLast hne = rest.getLast hrest_ne := by
      simpa [hrest] using List.getLast_cons hrest_ne
    rw [← this, hlast_D]
  set mid := rest.dropLast
  have hrest_eq : rest = mid ++ [.D] := by
    rw [← hrest_last, List.dropLast_append_getLast hrest_ne]
  have hmid_U : mid.count .U % 2 = 1 := by
    have hU := p.count_up
    rw [hrest, hrest_eq, List.count_cons_self, List.count_append,
      List.count_cons_of_ne (by decide : DyckStep.D ≠ .U), List.count_nil, add_zero] at hU; omega
  have hmid0 : oddDownCountAux false mid = 0 := by
    rw [hrest, oddDownCountAux_cons_U, Bool.not_true, hrest_eq, oddDownCountAux_append, hmid_U]
      at h1
    simp only [beq_self_eq_true, Bool.false_xor, oddDownCountAux_true_cons_D,
      oddDownCountAux_nil, add_zero] at h1; omega
  obtain ⟨M, hM_even, hmid_eq⟩ := (oddDownCountAux_eq_zero_iff_odd hmid_U).mp hmid0
  have hp_final : p.steps = [.U] ++ M ++ [.U, .D] := by
    rw [hrest, hrest_eq, hmid_eq]; simp [List.append_assoc]
  have hM_len : M.length = 3 * n - 3 := by
    have := congrArg List.length hp_final; rw [hlen] at this; simp at this; omega
  have hM_eq : (p.steps.drop 1).take (3 * n - 3) = M := by
    rw [hp_final, List.append_assoc, List.singleton_append, List.drop_succ_cons, List.drop_zero,
      ← hM_len, List.take_left]
  have hMU : M.count .U = 2 * (n - 1) := by
    have hU := hp_final ▸ p.count_up
    simp only [List.append_assoc, List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : DyckStep.D ≠ .U), List.count_nil] at hU; omega
  have hMD : M.count .D = n - 1 := by
    have hD := hp_final ▸ p.count_down
    simp only [List.append_assoc, List.count_append, List.count_cons_self,
      List.count_cons_of_ne (by decide : DyckStep.U ≠ .D), List.count_nil] at hD; omega
  have hM_pre : IsTwoZeroPrefix M :=
    isTwoZeroPrefix_of_neg_one_le_disp2 hM_even fun j ↦ by
      rcases le_or_gt j M.length with hj | hj
      · have h0 := hpre_p (j + 1)
        have htake : p.steps.take (j + 1) = .U :: M.take j := by
          rw [hp_final, List.append_assoc, List.singleton_append, List.take_succ_cons,
            List.take_append_of_le_length hj]
        rw [htake, disp2_cons_U] at h0; omega
      · rw [List.take_of_length_le hj.le, disp2_def, hMU, hMD]; push_cast; omega
  simpa only [hM_eq] using ⟨hp_final, hMU, hMD, hM_even, hM_pre⟩

/-- Bijection between $\mathcal{K}_{2, 0}^n(n - 1, 1)$ and classical Dyck words of semilength
`n - 1` for `1 ≤ n` (OEIS A000108). -/
def equivTwoZeroLastEvenDyckWord {n : ℕ} (hn : 1 ≤ n) :
    {p : GenDyckPath 2 0 n // p.downStepCountMod = ![n - 1, 1]} ≃
      {w : DyckWord // w.semilength = n - 1} where
  toFun p :=
    let haux := lastEven_split_aux hn p.1 p.2
    let M := (p.1.steps.drop 1).take (3 * n - 3)
    ⟨ofEvenUpList M (by rw [haux.2.1, haux.2.2.1])
        (count_D_le_of_isTwoZeroPrefix haux.2.2.2.2) haux.2.2.2.1,
      by rw [semilength_ofEvenUpList, haux.2.2.1]⟩
  invFun w :=
    let M := expandSteps w.1.toList
    have hMU : M.count .U = 2 * (n - 1) := by
      rw [count_U_expandSteps]; exact congrArg (2 * ·) w.2
    have hMD : M.count .D = n - 1 := by
      rw [count_D_expandSteps, ← DyckWord.semilength_eq_count_D, w.2]
    have hpre : IsTwoZeroPrefix ([DyckStep.U] ++ M ++ [.U, .D]) := by
      rw [List.append_assoc, isTwoZeroPrefix_iff_append]
      refine ⟨isTwoZeroPrefix_iff.mpr fun k ↦ by cases k <;> simp, fun k ↦ ?_⟩
      rw [disp2_cons_U, disp2_nil, zero_add]
      rcases le_or_gt k M.length with hk | hk
      · rw [List.take_append_of_le_length hk]
        have hM : 0 ≤ disp2 (M.take k) :=
          isTwoZeroPrefix_iff.mp (isTwoZeroPrefix_expandSteps_word w.1) k
        omega
      · rw [List.take_append, List.take_of_length_le hk.le, disp2_append]
        have hM0 : disp2 M = 0 := by rw [disp2_def, hMU, hMD]; push_cast; ring
        rw [hM0, zero_add]
        rcases (by omega : k - M.length = 1 ∨ 2 ≤ k - M.length) with h1 | h2
        · rw [h1]; simp
        · rw [List.take_of_length_le (by simpa using h2)]; simp
    let p : GenDyckPath 2 0 n :=
      { steps := [.U] ++ M ++ [.U, .D]
        count_up := by
          simp only [List.append_assoc, List.count_append, List.count_cons_self,
            List.count_cons_of_ne (by decide : DyckStep.D ≠ .U), List.count_nil, hMU]; omega
        count_down := by
          simp only [List.append_assoc, List.count_append, List.count_cons_self,
            List.count_cons_of_ne (by decide : DyckStep.U ≠ .D), List.count_nil, hMD]; omega
        height_ge := height_ge_of_isTwoZeroPrefix hpre }
    have h1 : p.downStepCountMod 1 = 1 := by
      rw [downStepCountMod_one_eq_oddDownCountAux_true]
      obtain ⟨hM0, hMe⟩ := oddDownCountAux_evenUp_zero (isEvenUpList_expandSteps w.1.toList)
      change oddDownCountAux true ([DyckStep.U] ++ M ++ [.U, .D]) = 1
      rw [List.append_assoc, List.singleton_append, oddDownCountAux_cons_U, Bool.not_true,
        oddDownCountAux_append, hM0, hMe]; simp
    ⟨p, downStepCountMod_two_fst_of_snd p h1⟩
  left_inv p := by
    have haux := lastEven_split_aux hn p.1 p.2
    ext1; ext1; dsimp only
    rw [toList_ofEvenUpList, expandSteps_reduceEvenSteps haux.2.2.2.1, ← haux.1]
  right_inv w := by
    ext1; apply DyckWord.ext; dsimp only
    rw [toList_ofEvenUpList]
    have hlen : (expandSteps w.1.toList).length = 3 * n - 3 := by
      rw [length_expandSteps, ← w.1.two_mul_semilength_eq_length, ← DyckWord.semilength, w.2]
      omega
    rw [List.append_assoc, List.singleton_append, List.drop_succ_cons, List.drop_zero,
      ← hlen, List.take_left, reduceEvenSteps_expandSteps]

@[simp, grind =] theorem toList_equivTwoZeroLastEvenDyckWord {n : ℕ} (hn : 1 ≤ n)
    (p : {p : GenDyckPath 2 0 n // p.downStepCountMod = ![n - 1, 1]}) :
    (equivTwoZeroLastEvenDyckWord hn p).1.toList =
      reduceEvenSteps ((p.1.steps.drop 1).take (3 * n - 3)) := by
  change (ofEvenUpList _ _ _ _).toList = _; rw [toList_ofEvenUpList]

@[simp, grind =] theorem steps_equivTwoZeroLastEvenDyckWord_symm {n : ℕ} (hn : 1 ≤ n)
    (w : {w : DyckWord // w.semilength = n - 1}) :
    ((equivTwoZeroLastEvenDyckWord hn).symm w).1.steps =
      [.U] ++ expandSteps w.1.toList ++ [.U, .D] := by rfl

/-- For `1 ≤ n`, $|\mathcal{K}_{2, 0}^n(n - 1, 1)|$ equals the `(n - 1)`-th Catalan number
(OEIS A000108). -/
theorem card_pathsWithModCounts_two_zero_last_even_eq_catalan {n : ℕ} (hn : 1 ≤ n) :
    #(GenDyckPath.pathsWithModCounts 2 0 n ![n - 1, 1]) = catalan (n - 1) := by
  rw [GenDyckPath.pathsWithModCounts_def, ← Fintype.card_subtype,
    Fintype.card_congr (equivTwoZeroLastEvenDyckWord hn),
    DyckWord.card_dyckWord_semilength_eq_catalan]

/-- Boundary check at `n = 0`: no $2_0$-Dyck path of length `0` has `downStepCountMod = ![0, 1]`. -/
theorem card_pathsWithModCounts_two_zero_last_even_zero :
    #(GenDyckPath.pathsWithModCounts 2 0 0 ![0 - 1, 1]) = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro p hp
  rw [GenDyckPath.pathsWithModCounts_def, Finset.mem_filter] at hp
  have hsum := GenDyckPath.sum_downStepCountMod (by decide : 0 < 2) p
  rw [hp.2, sum_fin_two] at hsum; simp at hsum

end Papers.arxiv_2204_14023

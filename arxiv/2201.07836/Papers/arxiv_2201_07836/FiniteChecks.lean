module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gargi Mukherjee, "Log-convexity and the
   overpartition function", arXiv:2201.07836, https://arxiv.org/abs/2201.07836, DOI:
   https://doi.org/10.1007/s11139-022-00578-0. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2201_07836.LogBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.Basic

/-!
# Certified Overpartition Evaluator, Finite-Range Verifications, and Open Problem

This module formalizes under standard Lean axioms the certified dynamic-programming evaluator for
the overpartition function $\overline{p}(n)$, rational brackets for $\log \overline{p}(n)$,
finite-range strict log-convexity verifications and threshold-sharpness witnesses for the normalized
root sequences $r_1(n)$ and $r_0(n)$, the finite-range upper ratio bound, and the higher-order
forward-difference asymptotic predicate from Gargi Mukherjee, *Log-convexity and the overpartition
function* (`arXiv:2201.07836`).

## Main declarations

- `Papers.arxiv_2201_07836.overpartFast`,
  `Papers.arxiv_2201_07836.overpartFast_eq_overpartitionCount`,
  `Papers.arxiv_2201_07836.overpartitionCount_four`,
  `Papers.arxiv_2201_07836.overpartitionCount_two_hundred`,
  `Papers.arxiv_2201_07836.overpartitionCount_four_three_four`: computable dynamic-programming
  evaluator for $\overline{p}(n)$, equivalence with `Nat.Partition.overpartitionCount`, and exact
  benchmark values.
- `Papers.arxiv_2201_07836.logOverpartLower`, `Papers.arxiv_2201_07836.logOverpartUpper`,
  `Papers.arxiv_2201_07836.logOverpart_bounds`: certified rational lower and upper bounds (with
  denominator $10^9$) for $\log \overline{p}(n)$ up to $n = 305$.
- `Papers.arxiv_2201_07836.finite_fwdDiff_two_log_overpartitionRoot_one_pos`,
  `Papers.arxiv_2201_07836.finite_strictLogConvexAt_overpartitionRoot_one`,
  `Papers.arxiv_2201_07836.finite_isLogConvexAt_overpartitionRoot_one`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_one_eighteen_neg`,
  `Papers.arxiv_2201_07836.not_isLogConvexAt_overpartitionRoot_one_eighteen`: strict log-convexity
  of $r_1(n) = (\overline{p}(n) / n)^{1/n}$ on $19 \le n \le 280$ and failure at $n = 18$.
- `Papers.arxiv_2201_07836.finite_fwdDiff_two_log_overpartitionRoot_zero_pos`,
  `Papers.arxiv_2201_07836.finite_strictLogConvexAt_overpartitionRoot_zero`,
  `Papers.arxiv_2201_07836.finite_isLogConvexAt_overpartitionRoot_zero`,
  `Papers.arxiv_2201_07836.fwdDiff_two_log_overpartitionRoot_zero_three_neg`,
  `Papers.arxiv_2201_07836.not_isLogConvexAt_overpartitionRoot_zero_three`: strict log-convexity
  of $r_0(n) = \overline{p}(n)^{1/n}$ on $4 \le n \le 254$ and failure at $n = 3$.
- `Papers.arxiv_2201_07836.finite_cor3_upper_bound`,
  `Papers.arxiv_2201_07836.finite_cor3_ratio_bound`: upper bound
  $\Delta^2 \log r_0(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$ and multiplicative ratio
  form on $2 \le n \le 304$.
- `Papers.arxiv_2201_07836.HasHigherOrderDiffAsymptotic`,
  `Papers.arxiv_2201_07836.hasHigherOrderDiffAsymptotic_def`,
  `Papers.arxiv_2201_07836.hasHigherOrderDiffAsymptotic_iff`,
  `Papers.arxiv_2201_07836.HasHigherOrderDiffAsymptotic.exists_tendsto`,
  `Papers.arxiv_2201_07836.hasHigherOrderDiffAsymptotic_iff_exists_tendsto`: open-problem
  predicate on two-sided bounds and asymptotic growth of $(-1)^r \Delta^r \log r_\alpha(n)$.

## Source correspondence

Source file: `main.tex`:

- Section 1, lines 140–142: `overpartFast`, `overpartFast_eq_overpartitionCount`,
  `overpartitionCount_four`, `overpartitionCount_two_hundred`, `overpartitionCount_four_three_four`.
- Section 1, lines 192–207:
  `finite_fwdDiff_two_log_overpartitionRoot_one_pos`,
  `finite_strictLogConvexAt_overpartitionRoot_one`,
  `finite_isLogConvexAt_overpartitionRoot_one`,
  `not_isLogConvexAt_overpartitionRoot_one_eighteen`,
  `finite_fwdDiff_two_log_overpartitionRoot_zero_pos`,
  `finite_strictLogConvexAt_overpartitionRoot_zero`,
  `finite_isLogConvexAt_overpartitionRoot_zero`,
  `not_isLogConvexAt_overpartitionRoot_zero_three`,
  `finite_cor3_upper_bound`, `finite_cor3_ratio_bound`.
- Section 3, lines 595–601: `HasHigherOrderDiffAsymptotic`,
  `hasHigherOrderDiffAsymptotic_def`, `hasHigherOrderDiffAsymptotic_iff`,
  `HasHigherOrderDiffAsymptotic.exists_tendsto`,
  `hasHigherOrderDiffAsymptotic_iff_exists_tendsto`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2201_07836

/-! ### 1. Certified Binary-Tree Dynamic-Programming Evaluator for `overpartitionCount` -/

private inductive Fuel : Type
  | leaf
  | node (l r : Fuel)

private def fuel0 : Fuel := .leaf
private def fuel1 : Fuel := .node fuel0 fuel0
private def fuel2 : Fuel := .node fuel1 fuel1
private def fuel3 : Fuel := .node fuel2 fuel2
private def fuel4 : Fuel := .node fuel3 fuel3
private def fuel5 : Fuel := .node fuel4 fuel4
private def fuel6 : Fuel := .node fuel5 fuel5
private def fuel7 : Fuel := .node fuel6 fuel6
private def fuel8 : Fuel := .node fuel7 fuel7
private def fuel9 : Fuel := .node fuel8 fuel8

private def fuelSize : Fuel → ℕ
  | .leaf => 0
  | .node l r => fuelSize l + fuelSize r + 1

private lemma fuelSize_fuel6 : fuelSize fuel6 = 63 := by
  simp [fuel6, fuel5, fuel4, fuel3, fuel2, fuel1, fuel0, fuelSize]

private lemma fuelSize_fuel9 : fuelSize fuel9 = 511 := by
  simp [fuel9, fuel8, fuel7, fuel6, fuel5, fuel4, fuel3, fuel2, fuel1, fuel0, fuelSize]

private def listDrop : ℕ → List ℕ → List ℕ
  | 0, l => l
  | _ + 1, [] => []
  | k + 1, _ :: xs => listDrop k xs

private lemma listDrop_nil : ∀ k, listDrop k [] = []
  | 0 => rfl
  | _ + 1 => rfl

private lemma listDrop_listDrop : ∀ a b (l : List ℕ),
    listDrop a (listDrop b l) = listDrop (b + a) l
  | a, 0, l => by simp [listDrop]
  | a, b + 1, [] => by simp [listDrop, listDrop_nil]
  | a, b + 1, _ :: xs => by rw [listDrop, listDrop_listDrop a b xs, Nat.add_right_comm]; rfl

private structure DropState where
  rem : ℕ
  lst : List ℕ

private def listDropTree : Fuel → DropState → DropState
  | .leaf, st => st
  | .node l r, st =>
    let st1 := listDropTree l st
    match Nat.beq st1.rem 0 with
    | true => st1
    | false =>
      match st1.lst with
      | [] => ⟨0, []⟩
      | _ :: xs =>
        let r' := Nat.sub st1.rem 1
        match Nat.beq r' 0 with
        | true => ⟨0, xs⟩
        | false => listDropTree r ⟨r', xs⟩

private lemma listDropTree_spec :
    ∀ (t : Fuel) (rem : ℕ) (lst : List ℕ),
      (listDropTree t ⟨rem, lst⟩).lst = listDrop (min rem (fuelSize t)) lst ∧
        ((listDropTree t ⟨rem, lst⟩).rem = rem - fuelSize t ∨
          ((listDropTree t ⟨rem, lst⟩).rem = 0 ∧ (listDropTree t ⟨rem, lst⟩).lst = []))
  | .leaf, rem, lst => by simp [listDropTree, fuelSize, listDrop]
  | .node l r, rem, lst => by
    rw [listDropTree]; dsimp only
    obtain ⟨hl_lst, hl_rem⟩ := listDropTree_spec l rem lst
    set st1 := listDropTree l ⟨rem, lst⟩
    cases hbeq : Nat.beq st1.rem 0
    · have hrem_pos : 0 < st1.rem := by
        have hne : st1.rem ≠ 0 := fun h0 ↦ by simp [h0] at hbeq
        omega
      rcases hl_rem with hl_sub | ⟨h0, _⟩
      · have hcap_lt : fuelSize l < rem := by omega
        have hmin_l : min rem (fuelSize l) = fuelSize l := Nat.min_eq_right hcap_lt.le
        cases hlst1 : st1.lst with
        | nil =>
          dsimp only
          refine ⟨?_, Or.inr ⟨rfl, rfl⟩⟩
          have hmore : fuelSize l ≤ min rem (fuelSize (.node l r)) := by rw [fuelSize]; omega
          obtain ⟨d, hd⟩ : ∃ d, min rem (fuelSize (.node l r)) = fuelSize l + d :=
            ⟨min rem (fuelSize (.node l r)) - fuelSize l, by omega⟩
          rw [hd, ← listDrop_listDrop, ← hmin_l, ← hl_lst, hlst1, listDrop_nil]
        | cons x xs =>
          dsimp only
          have hr'_eq : Nat.sub st1.rem 1 = rem - fuelSize l - 1 := by
            change st1.rem - 1 = _; omega
          have hxs_drop : xs = listDrop (fuelSize l + 1) lst := by
            have hcons : x :: xs = listDrop (fuelSize l) lst := by
              rw [← hmin_l, ← hl_lst, hlst1]
            rw [← listDrop_listDrop 1 (fuelSize l) lst, ← hcons]; rfl
          cases hbeq2 : Nat.beq (Nat.sub st1.rem 1) 0
          · dsimp only
            have hrem2_pos : 0 < rem - fuelSize l - 1 := by
              have hne2 : st1.rem - 1 ≠ 0 := fun h0 ↦ by
                have hbeq_t : Nat.beq (st1.rem - 1) 0 = true := Nat.beq_eq.mpr h0
                exact Bool.false_ne_true (hbeq2.symm.trans hbeq_t)
              omega
            obtain ⟨hr_lst, hr_rem⟩ := listDropTree_spec r (Nat.sub st1.rem 1) xs
            refine ⟨?_, ?_⟩
            · rw [hr_lst, hxs_drop, listDrop_listDrop]
              congr 1; rw [hr'_eq, fuelSize]; omega
            · rcases hr_rem with hr_sub | hnil
              · left; rw [hr_sub, hr'_eq, fuelSize]; omega
              · right; exact hnil
          · dsimp only
            have hr0 : rem - fuelSize l - 1 = 0 := by
              have h0 := Nat.beq_eq.mp hbeq2; omega
            have hrem_eq : rem = fuelSize l + 1 := by omega
            have hmin_node : min rem (fuelSize (.node l r)) = fuelSize l + 1 := by
              rw [fuelSize]; omega
            exact ⟨by rw [hxs_drop, hmin_node], Or.inl (by rw [fuelSize]; omega)⟩
      · omega
    · dsimp only
      have h0 : st1.rem = 0 := Nat.beq_eq.mp hbeq
      rcases hl_rem with hl_sub | ⟨_, hnil⟩
      · have hle : rem ≤ fuelSize l := by omega
        have hmin1 : min rem (fuelSize l) = rem := Nat.min_eq_left hle
        have hmin2 : min rem (fuelSize (.node l r)) = rem := by
          rw [fuelSize]; exact Nat.min_eq_left (by omega)
        exact ⟨by rw [hl_lst, hmin1, hmin2], Or.inl (by rw [fuelSize]; omega)⟩
      · refine ⟨?_, Or.inr ⟨h0, hnil⟩⟩
        have hnil' : listDrop (min rem (fuelSize l)) lst = [] := hl_lst.symm.trans hnil
        by_cases hle : rem ≤ fuelSize l
        · have hmin1 : min rem (fuelSize l) = rem := Nat.min_eq_left hle
          have hmin2 : min rem (fuelSize (.node l r)) = rem := by
            rw [fuelSize]; exact Nat.min_eq_left (by omega)
          rw [hmin1] at hnil'; rw [hnil, hmin2, hnil']
        · have hmin1 : min rem (fuelSize l) = fuelSize l := Nat.min_eq_right (by omega)
          rw [hmin1] at hnil'
          obtain ⟨d, hd⟩ : ∃ d, min rem (fuelSize (.node l r)) = fuelSize l + d := by
            rw [fuelSize]; exact ⟨min rem (fuelSize l + fuelSize r + 1) - fuelSize l, by omega⟩
          rw [hnil, hd, ← listDrop_listDrop, hnil', listDrop_nil]

private lemma listDropTree_fuel6_eq {k : ℕ} (hk : k ≤ 63) (lst : List ℕ) :
    (listDropTree fuel6 ⟨k, lst⟩).lst = listDrop k lst := by
  rw [(listDropTree_spec fuel6 k lst).1, fuelSize_fuel6, Nat.min_eq_left hk]

private def revSeq (f : ℕ → ℕ) : ℕ → List ℕ
  | 0 => [f 0]
  | m + 1 => f (m + 1) :: revSeq f m

private lemma listDrop_revSeq_eq (f : ℕ → ℕ) :
    ∀ k n, k ≤ n → listDrop k (revSeq f n) = revSeq f (n - k)
  | 0, n, _ => by simp [listDrop]
  | k + 1, 0, h => by omega
  | k + 1, m + 1, h => by
    rw [revSeq, listDrop, listDrop_revSeq_eq f k m (by omega), Nat.succ_sub_succ_eq_sub]

private lemma listDrop_revSeq_of_gt (f : ℕ → ℕ) :
    ∀ k n, n < k → listDrop k (revSeq f n) = []
  | 0, _, h => by omega
  | k + 1, 0, _ => by simp [revSeq, listDrop, listDrop_nil]
  | k + 1, m + 1, h => by rw [revSeq, listDrop]; exact listDrop_revSeq_of_gt f k m (by omega)

private lemma revSeq_eq_cons_listDrop (f : ℕ → ℕ) {m k : ℕ} (hk : k ≤ m) :
    listDrop k (revSeq f m) = f (m - k) :: listDrop (k + 1) (revSeq f m) := by
  rw [listDrop_revSeq_eq f k m hk]
  rcases eq_or_lt_of_le hk with rfl | hlt
  · rw [Nat.sub_self, revSeq, listDrop_revSeq_of_gt f (k + 1) k (by omega)]
  · obtain ⟨d, hd⟩ : ∃ d, m - k = d + 1 := ⟨m - k - 1, by omega⟩
    rw [hd, revSeq, listDrop_revSeq_eq f (k + 1) m (by omega)]
    have hd' : m - (k + 1) = d := by omega
    rw [hd']

private lemma nat_beq_zero_false_of_ne {n : ℕ} (hn : n ≠ 0) : Nat.beq n 0 = false := by
  cases h : Nat.beq n 0
  · rfl
  · exact absurd (Nat.beq_eq.mp h) hn

private def overpartStepOddEven : ℕ → ℕ → Bool → ℕ → ℕ → List ℕ → (ℕ × ℕ)
  | 0, _, _, oddAcc, evenAcc, _ => (oddAcc, evenAcc)
  | _ + 1, _, _, oddAcc, evenAcc, [] => (oddAcc, evenAcc)
  | fuel + 1, j, isOdd, oddAcc, evenAcc, x :: xs =>
    let xs' := (listDropTree fuel6 ⟨Nat.mul 2 j, xs⟩).lst
    let j' := Nat.add j 1
    match Nat.beq j' 0 with
    | true => (oddAcc, evenAcc)
    | false =>
      match isOdd with
      | true =>
        let o' := Nat.add oddAcc x
        match Nat.beq o' 0 with
        | true => overpartStepOddEven fuel j' false 0 evenAcc xs'
        | false => overpartStepOddEven fuel j' false o' evenAcc xs'
      | false =>
        let e' := Nat.add evenAcc x
        match Nat.beq e' 0 with
        | true => overpartStepOddEven fuel j' true oddAcc 0 xs'
        | false => overpartStepOddEven fuel j' true oddAcc e' xs'

private lemma overpartStepOddEven_cons (fuel j : ℕ) (isOdd : Bool) (oddAcc evenAcc x : ℕ)
    (xs : List ℕ) :
    overpartStepOddEven (fuel + 1) j isOdd oddAcc evenAcc (x :: xs) =
      let xs' := (listDropTree fuel6 ⟨2 * j, xs⟩).lst
      if isOdd then
        overpartStepOddEven fuel (j + 1) false (oddAcc + x) evenAcc xs'
      else
        overpartStepOddEven fuel (j + 1) true oddAcc (evenAcc + x) xs' := by
  conv_lhs => unfold overpartStepOddEven
  have hj_ne : Nat.beq (Nat.add j 1) 0 = false :=
    nat_beq_zero_false_of_ne (by change j + 1 ≠ 0; omega)
  dsimp only; rw [hj_ne]
  cases isOdd
  · dsimp only
    cases he : Nat.beq (Nat.add evenAcc x) 0
    · rfl
    · dsimp only; have h0 : evenAcc + x = 0 := Nat.beq_eq.mp he; rw [← h0]; rfl
  · dsimp only
    cases ho : Nat.beq (Nat.add oddAcc x) 0
    · rfl
    · dsimp only; have h0 : oddAcc + x = 0 := Nat.beq_eq.mp ho; rw [← h0]; rfl

private lemma overpartStepOddEven_revSeq (f : ℕ → ℕ) {m : ℕ} (hm : m < 512) :
    ∀ fuel j (oAcc eAcc : ℕ),
      1 ≤ j → m + 1 < (j + fuel) ^ 2 →
      ((overpartStepOddEven fuel j (decide (Odd j)) oAcc eAcc
          (listDrop (j ^ 2 - 1) (revSeq f m))).2 : ℤ) -
        ((overpartStepOddEven fuel j (decide (Odd j)) oAcc eAcc
          (listDrop (j ^ 2 - 1) (revSeq f m))).1 : ℤ) =
        ((eAcc : ℤ) - (oAcc : ℤ)) +
          ∑ i ∈ Finset.Icc j (Nat.sqrt (m + 1)), (-1 : ℤ) ^ i * (f (m + 1 - i ^ 2) : ℤ)
  | 0, j, oAcc, eAcc, _, hfuel => by
    have hgt : Nat.sqrt (m + 1) < j := Nat.sqrt_lt'.mpr (by simpa using hfuel)
    rw [overpartStepOddEven, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  | fuel + 1, j, oAcc, eAcc, hj, hfuel => by
    by_cases hsq : j ^ 2 ≤ m + 1
    · have hj_pos : 1 ≤ j ^ 2 := by nlinarith
      have hk_le : j ^ 2 - 1 ≤ m := by omega
      have hidx : m - (j ^ 2 - 1) = m + 1 - j ^ 2 := by omega
      have h2j_le : 2 * j ≤ 63 := by nlinarith
      have hnext : j ^ 2 - 1 + 1 + 2 * j = (j + 1) ^ 2 - 1 := by
        have h1 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
        omega
      have hfuel' : m + 1 < (j + 1 + fuel) ^ 2 := by
        have heq : j + 1 + fuel = j + (fuel + 1) := by omega
        rwa [heq]
      have hj_sqrt : j ≤ Nat.sqrt (m + 1) := Nat.le_sqrt'.mpr hsq
      have hins : Finset.Icc j (Nat.sqrt (m + 1)) =
          insert j (Finset.Icc (j + 1) (Nat.sqrt (m + 1))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [revSeq_eq_cons_listDrop f hk_le, overpartStepOddEven_cons,
        listDropTree_fuel6_eq h2j_le, listDrop_listDrop, hnext, hidx, hins,
        Finset.sum_insert (by simp)]
      by_cases hodd : Odd j
      · have hnot_odd1 : ¬ Odd (j + 1) := by
          obtain ⟨q, rfl⟩ := hodd; intro ⟨r, hr⟩; omega
        rw [decide_eq_true hodd, ite_eq_left rfl,
          show (false : Bool) = decide (Odd (j + 1)) from (decide_eq_false hnot_odd1).symm,
          overpartStepOddEven_revSeq f hm fuel (j + 1) (oAcc + f (m + 1 - j ^ 2)) eAcc
            (by omega) hfuel',
          hodd.neg_one_pow]
        push_cast; ring
      · have heven : Even j := Nat.not_odd_iff_even.mp hodd
        have hodd1 : Odd (j + 1) := heven.add_one
        rw [decide_eq_false hodd, ite_eq_right Bool.false_ne_true,
          show (true : Bool) = decide (Odd (j + 1)) from (decide_eq_true hodd1).symm,
          overpartStepOddEven_revSeq f hm fuel (j + 1) oAcc (eAcc + f (m + 1 - j ^ 2))
            (by omega) hfuel',
          heven.neg_one_pow]
        push_cast; ring
    · have hgt : m < j ^ 2 - 1 := by
        have hj_pos : 1 ≤ j ^ 2 := by nlinarith
        omega
      have hsqrt : Nat.sqrt (m + 1) < j := Nat.sqrt_lt'.mpr (by omega)
      rw [listDrop_revSeq_of_gt f _ m hgt, overpartStepOddEven,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]

private structure RevState where
  cur : ℕ
  rev : List ℕ

private def overpartRevTree : Fuel → ℕ → RevState → RevState
  | .leaf, _, st => st
  | .node l r, target, st =>
    let st1 := overpartRevTree l target st
    match Nat.ble st1.cur target with
    | true =>
      let (oddS, evenS) := overpartStepOddEven 25 1 true 0 0 st1.rev
      let val := Nat.sub (Nat.mul 2 oddS) (Nat.mul 2 evenS)
      let cNext := Nat.add st1.cur 1
      match Nat.beq cNext 0, Nat.beq val 0 with
      | true, _ => st1
      | false, true => overpartRevTree r target ⟨cNext, 0 :: st1.rev⟩
      | false, false => overpartRevTree r target ⟨cNext, val :: st1.rev⟩
    | false => st1

private lemma overpartRevTree_spec {target : ℕ} (ht : target < 512) :
    ∀ (t : Fuel) {m : ℕ}, m ≤ target →
      overpartRevTree t target ⟨m + 1, revSeq Nat.Partition.overpartitionCount m⟩ =
        ⟨min (m + fuelSize t) target + 1,
          revSeq Nat.Partition.overpartitionCount (min (m + fuelSize t) target)⟩
  | .leaf, m, hm => by simp [overpartRevTree, fuelSize, Nat.min_eq_left hm]
  | .node l r, m, hm => by
    rw [overpartRevTree]; dsimp only
    rw [overpartRevTree_spec ht l hm]; dsimp only
    set m1 := min (m + fuelSize l) target
    by_cases hle : m1 + 1 ≤ target
    · have hm1_eq : m1 = m + fuelSize l := Nat.min_eq_left (by omega)
      have hble : Nat.ble (m1 + 1) target = true := Nat.ble_eq.mpr hle
      rw [hble]; dsimp only
      have hc_ne : Nat.beq (Nat.add (m1 + 1) 1) 0 = false :=
        nat_beq_zero_false_of_ne (by change m1 + 1 + 1 ≠ 0; omega)
      rw [hc_ne]
      set res := overpartStepOddEven 25 1 true 0 0 (revSeq Nat.Partition.overpartitionCount m1)
      have hsum : (res.2 : ℤ) - (res.1 : ℤ) =
          ∑ i ∈ Finset.Icc 1 (Nat.sqrt (m1 + 1)),
            (-1 : ℤ) ^ i * (Nat.Partition.overpartitionCount (m1 + 1 - i ^ 2) : ℤ) := by
        have hm1_lt : m1 < 512 := by omega
        have h := overpartStepOddEven_revSeq Nat.Partition.overpartitionCount hm1_lt 25 1 0 0
          le_rfl (by omega)
        have hd1 : decide (Odd 1) = true := by decide
        have hdrop0 : listDrop (1 ^ 2 - 1) (revSeq Nat.Partition.overpartitionCount m1) =
            revSeq Nat.Partition.overpartitionCount m1 := rfl
        rw [hd1, hdrop0] at h; simpa using h
      have hrec := overpartitionCount_eq_neg_two_mul_sum (by omega : 1 ≤ m1 + 1)
      have hval_int : 2 * (res.1 : ℤ) - 2 * (res.2 : ℤ) =
          (Nat.Partition.overpartitionCount (m1 + 1) : ℤ) := by linarith
      have hval_nat : Nat.sub (Nat.mul 2 res.1) (Nat.mul 2 res.2) =
          Nat.Partition.overpartitionCount (m1 + 1) := by change 2 * res.1 - 2 * res.2 = _; omega
      have hcNext_eq : Nat.add (m1 + 1) 1 = (m1 + 1) + 1 := rfl
      have hmin_node : min ((m1 + 1) + fuelSize r) target =
          min (m + fuelSize (.node l r)) target := by rw [hm1_eq, fuelSize]; congr 1; omega
      cases hv : Nat.beq (Nat.sub (Nat.mul 2 res.1) (Nat.mul 2 res.2)) 0
      · dsimp only
        rw [hval_nat, hcNext_eq, ← revSeq, overpartRevTree_spec ht r hle, hmin_node]
      · dsimp only
        have h0 := Nat.beq_eq.mp hv
        rw [hval_nat] at h0
        rw [← h0, hcNext_eq, ← revSeq, overpartRevTree_spec ht r hle, hmin_node]
    · have hm1_eq : m1 = target := Nat.min_eq_right (by omega)
      have hble : Nat.ble (m1 + 1) target = false := by
        cases hb : Nat.ble (m1 + 1) target
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hle
      rw [hble]; dsimp only
      have hmin_node : min (m + fuelSize (.node l r)) target = target := by
        rw [fuelSize]; have : target ≤ m + fuelSize l := by omega
        exact Nat.min_eq_right (by omega)
      rw [hm1_eq, hmin_node]

private def overpartRevFast511 (n : ℕ) : List ℕ :=
  (overpartRevTree fuel9 n ⟨1, [1]⟩).rev

private lemma overpartRevFast511_eq_revSeq {n : ℕ} (hn : n ≤ 511) :
    overpartRevFast511 n = revSeq Nat.Partition.overpartitionCount n := by
  have h := overpartRevTree_spec (target := n) (by omega) fuel9 (m := 0) (Nat.zero_le n)
  rw [fuelSize_fuel9, Nat.zero_add, Nat.min_eq_right hn] at h
  change (overpartRevTree fuel9 n ⟨1, revSeq Nat.Partition.overpartitionCount 0⟩).rev = _
  rw [h]

private def overpartStepPlain : ℕ → ℕ → ℤ → List ℕ → ℤ
  | 0, _, _, _ => 0
  | _ + 1, _, _, [] => 0
  | fuel + 1, j, sign, x :: xs =>
    sign * (x : ℤ) + overpartStepPlain fuel (j + 1) (-sign) (listDrop (2 * j) xs)

private lemma overpartStepPlain_revSeq (f : ℕ → ℕ) (m : ℕ) :
    ∀ fuel j, 1 ≤ j → m + 2 ≤ j + fuel →
      overpartStepPlain fuel j ((-1 : ℤ) ^ j) (listDrop (j ^ 2 - 1) (revSeq f m)) =
        ∑ i ∈ Finset.Icc j (Nat.sqrt (m + 1)), (-1 : ℤ) ^ i * (f (m + 1 - i ^ 2) : ℤ)
  | 0, j, _, hfuel => by
    have hgt : Nat.sqrt (m + 1) < j := Nat.sqrt_lt'.mpr (by nlinarith)
    rw [overpartStepPlain, Finset.Icc_eq_empty (by omega), Finset.sum_empty]
  | fuel + 1, j, hj, hfuel => by
    by_cases hsq : j ^ 2 ≤ m + 1
    · have hj_pos : 1 ≤ j ^ 2 := by nlinarith
      have hk_le : j ^ 2 - 1 ≤ m := by omega
      have hidx : m - (j ^ 2 - 1) = m + 1 - j ^ 2 := by omega
      have hnext : j ^ 2 - 1 + 1 + 2 * j = (j + 1) ^ 2 - 1 := by
        have h1 : (j + 1) ^ 2 = j ^ 2 + 2 * j + 1 := by ring
        omega
      have hneg : -((-1 : ℤ) ^ j) = (-1 : ℤ) ^ (j + 1) := by ring
      rw [revSeq_eq_cons_listDrop f hk_le, overpartStepPlain, hidx, listDrop_listDrop, hnext, hneg,
        overpartStepPlain_revSeq f m fuel (j + 1) (by omega) (by omega)]
      have hj_le : j ≤ Nat.sqrt (m + 1) := Nat.le_sqrt'.mpr hsq
      have hins : Finset.Icc j (Nat.sqrt (m + 1)) =
          insert j (Finset.Icc (j + 1) (Nat.sqrt (m + 1))) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
    · have hgt : m < j ^ 2 - 1 := by
        have hj_pos : 1 ≤ j ^ 2 := by nlinarith
        omega
      have hsqrt : Nat.sqrt (m + 1) < j := Nat.sqrt_lt'.mpr (by omega)
      rw [listDrop_revSeq_of_gt f _ m hgt, overpartStepPlain,
        Finset.Icc_eq_empty (by omega), Finset.sum_empty]

private def overpartRevPlain : ℕ → List ℕ
  | 0 => [1]
  | m + 1 =>
    let rev := overpartRevPlain m
    ((-2 * overpartStepPlain (m + 1) 1 (-1) rev).natAbs) :: rev

private lemma overpartRevPlain_eq_revSeq :
    ∀ N, overpartRevPlain N = revSeq Nat.Partition.overpartitionCount N
  | 0 => by simp [overpartRevPlain, revSeq]
  | m + 1 => by
    rw [overpartRevPlain, overpartRevPlain_eq_revSeq m, revSeq]; congr 1
    have hstep := overpartStepPlain_revSeq Nat.Partition.overpartitionCount m (m + 1) 1
      le_rfl (by omega)
    simp only [one_pow, Nat.sub_self, listDrop, pow_one] at hstep
    rw [hstep, ← overpartitionCount_eq_neg_two_mul_sum (by omega : 1 ≤ m + 1), Int.natAbs_natCast]

/-- Computable dynamic-programming evaluator returning the exact overpartition count
$\overline{p}(n)$ via the Gauss theta recurrence. -/
def overpartFast (n : ℕ) : ℕ :=
  match Nat.ble n 511 with
  | true => (overpartRevFast511 n).headD 1
  | false => (overpartRevPlain n).headD 1

/-- Evaluation theorem proving `overpartFast n = Nat.Partition.overpartitionCount n` for all
$n \in \mathbb{N}$. -/
@[simp, grind =]
theorem overpartFast_eq_overpartitionCount (n : ℕ) :
    overpartFast n = Nat.Partition.overpartitionCount n := by
  rw [overpartFast]
  cases h : Nat.ble n 511
  · rw [overpartRevPlain_eq_revSeq]; cases n <;> rfl
  · rw [overpartRevFast511_eq_revSeq (Nat.ble_eq.mp h)]; cases n <;> rfl

/-- Exact evaluation $\overline{p}(4) = 14$. -/
theorem overpartitionCount_four : Nat.Partition.overpartitionCount 4 = 14 := by
  rw [← overpartFast_eq_overpartitionCount]; decide

/-- Exact evaluation $\overline{p}(200) = 12055596613448604$. -/
theorem overpartitionCount_two_hundred :
    Nat.Partition.overpartitionCount 200 = 12055596613448604 := by
  rw [← overpartFast_eq_overpartitionCount]; decide

/-- Exact evaluation $\overline{p}(434) = 7521961319721761451429856$. -/
theorem overpartitionCount_four_three_four :
    Nat.Partition.overpartitionCount 434 = 7521961319721761451429856 := by
  rw [← overpartFast_eq_overpartitionCount]; decide

/-! ### 2. Certified Rational Brackets for $\log \overline{p}(n)$ -/

/-- Certified rational lower bound (with denominator $10^9$) for $\log \overline{p}(n)$. -/
@[expose] def logOverpartLower (n : ℕ) : ℚ := (logIntLower (overpartFast n) : ℚ) / 10 ^ 9

/-- Definitional equation for `logOverpartLower`. -/
theorem logOverpartLower_def (n : ℕ) :
    logOverpartLower n = (logIntLower (overpartFast n) : ℚ) / 10 ^ 9 := rfl

/-- Certified rational upper bound (with denominator $10^9$) for $\log \overline{p}(n)$. -/
@[expose] def logOverpartUpper (n : ℕ) : ℚ := (logIntUpper (overpartFast n) : ℚ) / 10 ^ 9

/-- Definitional equation for `logOverpartUpper`. -/
theorem logOverpartUpper_def (n : ℕ) :
    logOverpartUpper n = (logIntUpper (overpartFast n) : ℚ) / 10 ^ 9 := rfl

private def allLt68Tree : Fuel → Bool × List ℕ → Bool × List ℕ
  | .leaf, st => st
  | .node l r, st =>
    let st1 := allLt68Tree l st
    match st1.1, st1.2 with
    | false, _ => st1
    | true, [] => (true, [])
    | true, x :: xs =>
      if Nat.blt x (Nat.pow 2 68) then allLt68Tree r (true, xs) else (false, xs)

private lemma allLt68Tree_spec :
    ∀ (t : Fuel) (lst : List ℕ),
      (allLt68Tree t (true, lst)).1 = true →
      allLt68Tree t (true, lst) = (true, listDrop (fuelSize t) lst) ∧
        ∀ k < fuelSize t, ∀ x, listDrop k lst = x :: listDrop (k + 1) lst → x < 2 ^ 68
  | .leaf, lst, _ => by simp [allLt68Tree, fuelSize, listDrop]
  | .node l r, lst, hok => by
    rw [allLt68Tree] at hok ⊢
    have hok1 : (allLt68Tree l (true, lst)).1 = true := by
      cases h1 : (allLt68Tree l (true, lst)).1
      · simp [h1] at hok
      · rfl
    obtain ⟨hl_eq, hl_all⟩ := allLt68Tree_spec l lst hok1
    rw [hl_eq] at hok ⊢; dsimp only at hok ⊢
    cases hdrop : listDrop (fuelSize l) lst with
    | nil =>
      dsimp only at hok ⊢
      refine ⟨?_, ?_⟩
      · rw [fuelSize, show fuelSize l + fuelSize r + 1 = fuelSize l + (fuelSize r + 1) by omega,
          ← listDrop_listDrop, hdrop, listDrop_nil]
      · intro k hk x hdropk
        by_cases hk_lt : k < fuelSize l
        · exact hl_all k hk_lt x hdropk
        · obtain ⟨d, rfl⟩ : ∃ d, k = fuelSize l + d := ⟨k - fuelSize l, by omega⟩
          rw [← listDrop_listDrop, hdrop, listDrop_nil] at hdropk
          cases hdropk
    | cons x0 xs =>
      rw [hdrop] at hok; dsimp only at hok ⊢
      cases hblt : Nat.blt x0 (Nat.pow 2 68)
      · rw [hblt] at hok; simp at hok
      · rw [hblt] at hok; simp only [↓reduceIte] at hok ⊢
        have hx0 : x0 < 2 ^ 68 := Nat.blt_eq.mp hblt
        obtain ⟨hr_eq, hr_all⟩ := allLt68Tree_spec r xs hok
        have hxs_eq : xs = listDrop (fuelSize l + 1) lst := by
          rw [← listDrop_listDrop 1 (fuelSize l) lst, hdrop]; rfl
        refine ⟨?_, ?_⟩
        · rw [hr_eq, hxs_eq, listDrop_listDrop, fuelSize]; congr 2; omega
        · intro k hk x hdropk
          rcases lt_trichotomy k (fuelSize l) with hk_lt | rfl | hk_gt
          · exact hl_all k hk_lt x hdropk
          · rw [hdrop] at hdropk; injection hdropk with hxeq _; rwa [← hxeq]
          · obtain ⟨d, rfl⟩ : ∃ d, k = fuelSize l + 1 + d := ⟨k - (fuelSize l + 1), by omega⟩
            refine hr_all d (by rw [fuelSize] at hk; omega) x ?_
            rw [hxs_eq, listDrop_listDrop, listDrop_listDrop]
            simpa [Nat.add_assoc] using hdropk

private lemma overpart_all_lt_two_pow_68 :
    (allLt68Tree fuel9 (true, overpartRevFast511 305)).1 = true := by
  decide

private lemma overpartitionCount_lt_two_pow_68 {n : ℕ} (hn : n ≤ 305) :
    Nat.Partition.overpartitionCount n < 2 ^ 68 := by
  have hok := overpart_all_lt_two_pow_68
  rw [overpartRevFast511_eq_revSeq (by decide : 305 ≤ 511)] at hok
  have hall := (allLt68Tree_spec fuel9 (revSeq Nat.Partition.overpartitionCount 305) hok).2
  have hk_lt : 305 - n < fuelSize fuel9 := by rw [fuelSize_fuel9]; omega
  have hcons := revSeq_eq_cons_listDrop Nat.Partition.overpartitionCount (m := 305)
    (k := 305 - n) (by omega)
  have hidx : 305 - (305 - n) = n := by omega
  rw [hidx] at hcons
  exact hall (305 - n) hk_lt _ hcons

/-- Soundness of the rational brackets `logOverpartLower` and `logOverpartUpper` for
$n \le 305$. -/
theorem logOverpart_bounds {n : ℕ} (hn : n ≤ 305) :
    (logOverpartLower n : ℝ) ≤ Real.log (Nat.Partition.overpartitionCount n : ℝ) ∧
      Real.log (Nat.Partition.overpartitionCount n : ℝ) ≤ (logOverpartUpper n : ℝ) := by
  have hp1 : 1 ≤ Nat.Partition.overpartitionCount n := overpartitionCount_pos n
  have hp68 : Nat.Partition.overpartitionCount n < 2 ^ 68 := overpartitionCount_lt_two_pow_68 hn
  obtain ⟨h1, h2⟩ := logInt_bounds hp1 hp68
  rw [logOverpartLower_def, logOverpartUpper_def, overpartFast_eq_overpartitionCount]
  push_cast; exact ⟨h1, h2⟩

/-! ### 3. Finite-Range Log-Convexity, Sharpness Witnesses, and Upper Ratio Bounds -/

private structure WindowState where
  ok : Bool
  idx : ℕ
  rev : List ℕ

private def walkRevTriple (stepPred : ℕ → ℕ → ℕ → ℕ → Bool) (minIdx : ℕ) :
    Fuel → WindowState → WindowState
  | .leaf, st => st
  | .node l r, st =>
    let st1 := walkRevTriple stepPred minIdx l st
    match st1.ok with
    | false => st1
    | true =>
      match Nat.ble minIdx st1.idx with
      | false => st1
      | true =>
        match st1.rev with
        | pNext :: pCur :: pPrev :: rest =>
          match stepPred st1.idx pPrev pCur pNext with
          | false => ⟨false, st1.idx, st1.rev⟩
          | true =>
            let idx' := Nat.sub st1.idx 1
            match Nat.beq idx' 0 with
            | true => ⟨true, 0, pCur :: pPrev :: rest⟩
            | false => walkRevTriple stepPred minIdx r ⟨true, idx', pCur :: pPrev :: rest⟩
        | _ => ⟨false, st1.idx, st1.rev⟩

private lemma revSeq_triple_at (f : ℕ → ℕ) {B k : ℕ} (h1 : 2 ≤ B - k) (h2 : k ≤ B) :
    listDrop k (revSeq f B) =
      f (B - k) :: f (B - k - 1) :: f (B - k - 2) :: listDrop (k + 3) (revSeq f B) := by
  have hc1 := revSeq_eq_cons_listDrop f (m := B) (k := k) h2
  have hc2 := revSeq_eq_cons_listDrop f (m := B) (k := k + 1) (by omega)
  have hc3 := revSeq_eq_cons_listDrop f (m := B) (k := k + 2) (by omega)
  have hi1 : B - (k + 1) = B - k - 1 := by omega
  have hi2 : B - (k + 2) = B - k - 2 := by omega
  have hk3 : k + 2 + 1 = k + 3 := by omega
  rw [hi1] at hc2; rw [hi2, hk3] at hc3; rw [hc1, hc2, hc3]

private lemma walkRevTriple_sound (stepPred : ℕ → ℕ → ℕ → ℕ → Bool)
    {minIdx B : ℕ} (hmin : 2 ≤ minIdx) (f : ℕ → ℕ) :
    ∀ (t : Fuel) {k : ℕ}, minIdx ≤ B - k →
      (walkRevTriple stepPred minIdx t
        ⟨true, B - 1 - k, listDrop k (revSeq f B)⟩).ok = true →
      walkRevTriple stepPred minIdx t ⟨true, B - 1 - k, listDrop k (revSeq f B)⟩ =
          ⟨true, B - 1 - (k + min (fuelSize t) (B - k - minIdx)),
            listDrop (k + min (fuelSize t) (B - k - minIdx)) (revSeq f B)⟩ ∧
        ∀ j < min (fuelSize t) (B - k - minIdx),
          stepPred (B - 1 - k - j) (f (B - 2 - k - j))
            (f (B - 1 - k - j)) (f (B - k - j)) = true
  | .leaf, k, _, _ => by simp [walkRevTriple, fuelSize]
  | .node l r, k, hge, hok => by
    rw [walkRevTriple] at hok ⊢; dsimp only at hok ⊢
    have hok1 : (walkRevTriple stepPred minIdx l
        ⟨true, B - 1 - k, listDrop k (revSeq f B)⟩).ok = true := by
      cases h1 : (walkRevTriple stepPred minIdx l
          ⟨true, B - 1 - k, listDrop k (revSeq f B)⟩).ok
      · simp [h1] at hok
      · rfl
    obtain ⟨hst1_eq, hall_l⟩ := walkRevTriple_sound stepPred hmin f l hge hok1
    set dl := min (fuelSize l) (B - k - minIdx)
    rw [hst1_eq] at hok ⊢; dsimp only at hok ⊢
    by_cases hble_cond : minIdx ≤ B - 1 - (k + dl)
    · have hble_t : Nat.ble minIdx (B - 1 - (k + dl)) = true := Nat.ble_eq.mpr hble_cond
      have hdl_eq : dl = fuelSize l := Nat.min_eq_left (by omega)
      rw [hble_t] at hok ⊢; dsimp only at hok ⊢
      have htri := revSeq_triple_at f (B := B) (k := k + dl) (by omega) (by omega)
      rw [htri] at hok ⊢; dsimp only at hok ⊢
      have hidx_cur : B - (k + dl) - 1 = B - 1 - (k + dl) := by omega
      have hidx_prev : B - (k + dl) - 2 = B - 2 - (k + dl) := by omega
      rw [hidx_cur, hidx_prev] at hok ⊢
      cases hpred : stepPred (B - 1 - (k + dl)) (f (B - 2 - (k + dl)))
          (f (B - 1 - (k + dl))) (f (B - (k + dl)))
      · rw [hpred] at hok; dsimp only at hok; cases hok
      · rw [hpred] at hok; dsimp only at hok ⊢
        have htail_eq : f (B - 1 - (k + dl)) :: f (B - 2 - (k + dl)) ::
            listDrop (k + dl + 3) (revSeq f B) = listDrop (k + dl + 1) (revSeq f B) := by
          have hc2 := revSeq_eq_cons_listDrop f (m := B) (k := k + dl + 1) (by omega)
          have hc3 := revSeq_eq_cons_listDrop f (m := B) (k := k + dl + 2) (by omega)
          have hi1 : B - (k + dl + 1) = B - 1 - (k + dl) := by omega
          have hi2 : B - (k + dl + 2) = B - 2 - (k + dl) := by omega
          have hk3 : k + dl + 2 + 1 = k + dl + 3 := by omega
          rw [hc2, hc3, hi1, hi2, hk3]
        have hidx_ne : Nat.beq (Nat.sub (B - 1 - (k + dl)) 1) 0 = false :=
          nat_beq_zero_false_of_ne (by change B - 1 - (k + dl) - 1 ≠ 0; omega)
        rw [hidx_ne] at hok ⊢; dsimp only at hok ⊢
        have hidx'_eq : Nat.sub (B - 1 - (k + dl)) 1 = B - 1 - (k + dl + 1) := by
          change B - 1 - (k + dl) - 1 = _; omega
        rw [hidx'_eq, htail_eq] at hok ⊢
        obtain ⟨hst2_eq, hall_r⟩ := walkRevTriple_sound stepPred hmin f r
          (B := B) (k := k + dl + 1) (by omega) hok
        set dr := min (fuelSize r) (B - (k + dl + 1) - minIdx)
        have hd_total : min (fuelSize (.node l r)) (B - k - minIdx) = dl + 1 + dr := by
          rw [fuelSize, hdl_eq]; omega
        rw [hd_total, hst2_eq]
        refine ⟨by congr 2 <;> omega, ?_⟩
        intro j hj
        rcases lt_trichotomy j dl with hj_lt | rfl | hj_gt
        · exact hall_l j hj_lt
        · have he1 : B - 1 - k - dl = B - 1 - (k + dl) := by omega
          have he2 : B - 2 - k - dl = B - 2 - (k + dl) := by omega
          have he3 : B - k - dl = B - (k + dl) := by omega
          rwa [he1, he2, he3]
        · obtain ⟨j', rfl⟩ : ∃ j', j = dl + 1 + j' := ⟨j - (dl + 1), by omega⟩
          have hj'_lt : j' < dr := by omega
          have hstep_r := hall_r j' hj'_lt
          have he1 : B - 1 - (k + dl + 1) - j' = B - 1 - k - (dl + 1 + j') := by omega
          have he2 : B - 2 - (k + dl + 1) - j' = B - 2 - k - (dl + 1 + j') := by omega
          have he3 : B - (k + dl + 1) - j' = B - k - (dl + 1 + j') := by omega
          rwa [he1, he2, he3] at hstep_r
    · have hble_f : Nat.ble minIdx (B - 1 - (k + dl)) = false := by
        cases hb : Nat.ble minIdx (B - 1 - (k + dl))
        · rfl
        · exact absurd (Nat.ble_eq.mp hb) hble_cond
      rw [hble_f]; dsimp only
      have hdl_eq : dl = B - k - minIdx := Nat.min_eq_right (by omega)
      have hd_total : min (fuelSize (.node l r)) (B - k - minIdx) = dl := by
        rw [hdl_eq, fuelSize]
        have : B - k - minIdx ≤ fuelSize l := by omega
        exact Nat.min_eq_right (by omega)
      rw [hd_total]; exact ⟨rfl, hall_l⟩

private lemma walkRevTriple_range (stepPred : ℕ → ℕ → ℕ → ℕ → Bool)
    {minIdx maxIdx : ℕ} (hmin : 2 ≤ minIdx) (hle : minIdx ≤ maxIdx)
    (hcap : maxIdx + 1 - minIdx ≤ 511)
    (hrun : (walkRevTriple stepPred minIdx fuel9
      ⟨true, maxIdx, overpartRevFast511 (maxIdx + 1)⟩).ok = true)
    (hma : maxIdx + 1 ≤ 511) :
    ∀ n, minIdx ≤ n → n ≤ maxIdx →
      stepPred n (Nat.Partition.overpartitionCount (n - 1))
        (Nat.Partition.overpartitionCount n)
        (Nat.Partition.overpartitionCount (n + 1)) = true := by
  rw [overpartRevFast511_eq_revSeq hma] at hrun
  have hsound := (walkRevTriple_sound stepPred hmin Nat.Partition.overpartitionCount
    (B := maxIdx + 1) fuel9 (k := 0) (by omega)
    (by simpa [listDrop] using hrun)).2
  rw [fuelSize_fuel9, Nat.sub_zero, Nat.min_eq_right hcap] at hsound
  intro n hn1 hn2
  have hstep := hsound (maxIdx - n) (by omega)
  have he1 : maxIdx + 1 - 1 - 0 - (maxIdx - n) = n := by omega
  have he2 : maxIdx + 1 - 2 - 0 - (maxIdx - n) = n - 1 := by omega
  have he3 : maxIdx + 1 - (maxIdx - n) = n + 1 := by omega
  rwa [he1, he2, he3] at hstep

/-! #### 3.1 Strict Log-Convexity of $r_1(n)$ for $19 \le n \le 280$ and Failure at $n = 18$ -/

private def stepAlphaOne (n pPrev pCur pNext : ℕ) : Bool :=
  let loPrev := logIntLower pPrev - logIntUpper (n - 1)
  let hiCur := logIntUpper pCur - logIntLower n
  let loNext := logIntLower pNext - logIntUpper (n + 1)
  decide (0 < tripleNum n loPrev hiCur loNext)

private lemma walk_alpha_one_19_280 :
    (walkRevTriple stepAlphaOne 19 fuel9 ⟨true, 280, overpartRevFast511 281⟩).ok = true := by
  decide

private lemma fwdDiff_two_log_overpartitionRoot_one_eq_div {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 1 k))) (n - 1) =
      ((fwdDiff 1)^[2] (fun k : ℕ ↦
        (Real.log (Nat.Partition.overpartitionCount k : ℝ) - Real.log (k : ℝ)) / (k : ℝ)))
        (n - 1) := by
  have hn1 : 1 ≤ n := by omega
  rw [fwdDiff_two_pred hn1, fwdDiff_two_pred hn1,
    log_overpartitionRoot (by omega : 1 ≤ n + 1),
    log_overpartitionRoot (by omega : 1 ≤ n - 1),
    log_overpartitionRoot hn1]
  ring

/-- Strict positivity $\Delta^2 \log r_1(n - 1) > 0$ for every $19 \le n \le 280$. -/
theorem finite_fwdDiff_two_log_overpartitionRoot_one_pos {n : ℕ} (hn1 : 19 ≤ n) (hn2 : n ≤ 280) :
    0 < ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 1 k))) (n - 1) := by
  let fLo : ℕ → ℤ := fun k ↦ logIntLower (Nat.Partition.overpartitionCount k) - logIntUpper k
  let fHi : ℕ → ℤ := fun k ↦ logIntUpper (Nat.Partition.overpartitionCount k) - logIntLower k
  let g : ℕ → ℝ := fun k ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) - Real.log (k : ℝ)
  have hstep := walkRevTriple_range stepAlphaOne (by decide) (by decide) (by decide)
    walk_alpha_one_19_280 (by decide) n hn1 hn2
  have hnum : 0 < tripleNum n (fLo (n - 1)) (fHi n) (fLo (n + 1)) :=
    of_decide_eq_true hstep
  have hg_bds : ∀ k, 1 ≤ k → k ≤ 305 →
      (fLo k : ℝ) / 10 ^ 9 ≤ g k ∧ g k ≤ (fHi k : ℝ) / 10 ^ 9 := by
    intro k hk1 hk2
    obtain ⟨hp_lo, hp_hi⟩ := logInt_bounds (overpartitionCount_pos k)
      (overpartitionCount_lt_two_pow_68 hk2)
    obtain ⟨hn_lo, hn_hi⟩ := logInt_bounds hk1 (lt_of_le_of_lt hk2 (by decide))
    dsimp only [fLo, fHi, g]; push_cast; rw [sub_div, sub_div]
    exact ⟨by linarith, by linarith⟩
  rw [fwdDiff_two_log_overpartitionRoot_one_eq_div (by omega)]
  exact fwdDiff_two_div_pos_of_tripleNum (by omega)
    (hg_bds (n - 1) (by omega) (by omega)).1
    (hg_bds n (by omega) (by omega)).2
    (hg_bds (n + 1) (by omega) (by omega)).1
    hnum

/-- Strict log-convexity of $r_1(n) = (\overline{p}(n) / n)^{1/n}$ on the finite range
$19 \le n \le 280$. -/
theorem finite_strictLogConvexAt_overpartitionRoot_one {n : ℕ} (hn1 : 19 ≤ n) (hn2 : n ≤ 280) :
    IsStrictLogConvexAt (overpartitionRoot 1) n :=
  (fwdDiff_two_log_overpartitionRoot_pred_pos_iff (by omega)).mp
    (finite_fwdDiff_two_log_overpartitionRoot_one_pos hn1 hn2)

/-- Log-convexity of $r_1(n) = (\overline{p}(n) / n)^{1/n}$ on the finite range
$19 \le n \le 280$. -/
theorem finite_isLogConvexAt_overpartitionRoot_one {n : ℕ} (hn1 : 19 ≤ n) (hn2 : n ≤ 280) :
    IsLogConvexAt (overpartitionRoot 1) n :=
  (finite_strictLogConvexAt_overpartitionRoot_one hn1 hn2).isLogConvexAt

/-- Strict negativity $\Delta^2 \log r_1(17) < 0$ at the boundary index $n = 18$. -/
theorem fwdDiff_two_log_overpartitionRoot_one_eighteen_neg :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 1 k))) 17 < 0 := by
  let fLo : ℕ → ℤ := fun k ↦ logIntLower (overpartFast k) - logIntUpper k
  let fHi : ℕ → ℤ := fun k ↦ logIntUpper (overpartFast k) - logIntLower k
  let g : ℕ → ℝ := fun k ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) - Real.log (k : ℝ)
  have hneg_num : tripleNum 18 (fHi 17) (fLo 18) (fHi 19) < 0 := by decide
  have hg_bds : ∀ k, 1 ≤ k → k ≤ 305 →
      (fLo k : ℝ) / 10 ^ 9 ≤ g k ∧ g k ≤ (fHi k : ℝ) / 10 ^ 9 := by
    intro k hk1 hk2
    obtain ⟨hp_lo, hp_hi⟩ := logInt_bounds (overpartitionCount_pos k)
      (overpartitionCount_lt_two_pow_68 hk2)
    obtain ⟨hn_lo, hn_hi⟩ := logInt_bounds hk1 (lt_of_le_of_lt hk2 (by decide))
    dsimp only [fLo, fHi, g]; rw [overpartFast_eq_overpartitionCount]; push_cast
    rw [sub_div, sub_div]; exact ⟨by linarith, by linarith⟩
  have hle := fwdDiff_two_div_le_of_bounds (g := g) (fLo := fLo) (fHi := fHi) (n := 18) (by decide)
    (hg_bds 17 (by decide) (by decide)).2
    (hg_bds 18 (by decide) (by decide)).1
    (hg_bds 19 (by decide) (by decide)).2
  have hrew := fwdDiff_two_log_overpartitionRoot_one_eq_div (n := 18) (by decide)
  change ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 1 k))) 17 = _ at hrew
  rw [hrew]
  refine lt_of_le_of_lt hle (div_neg_of_neg_of_pos ?_ (by norm_num))
  exact_mod_cast hneg_num

/-- Sharpness witness at $n = 18$: the sequence $r_1(n) = (\overline{p}(n) / n)^{1/n}$ is not
log-convex at $n = 18$. -/
theorem not_isLogConvexAt_overpartitionRoot_one_eighteen :
    ¬ IsLogConvexAt (overpartitionRoot 1) 18 := by
  rw [← fwdDiff_two_log_overpartitionRoot_pred_nonneg_iff (by decide : 2 ≤ 18)]
  exact not_le.mpr fwdDiff_two_log_overpartitionRoot_one_eighteen_neg

/-! #### 3.2 Strict Log-Convexity of $r_0(n)$ for $4 \le n \le 254$ and Failure at $n = 3$ -/

private def stepAlphaZero (n pPrev pCur pNext : ℕ) : Bool :=
  decide (0 < tripleNum n (logIntLower pPrev) (logIntUpper pCur) (logIntLower pNext))

private lemma walk_alpha_zero_4_254 :
    (walkRevTriple stepAlphaZero 4 fuel9 ⟨true, 254, overpartRevFast511 255⟩).ok = true := by
  decide

private lemma fwdDiff_two_log_overpartitionRoot_zero_eq_div {n : ℕ} (hn : 2 ≤ n) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) =
      ((fwdDiff 1)^[2]
        (fun k : ℕ ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ) / (k : ℝ))) (n - 1) := by
  simpa using fwdDiff_two_log_overpartitionRoot_eq_sub (α := 0) hn

/-- Strict positivity $\Delta^2 \log r_0(n - 1) > 0$ for every $4 \le n \le 254$. -/
theorem finite_fwdDiff_two_log_overpartitionRoot_zero_pos {n : ℕ} (hn1 : 4 ≤ n) (hn2 : n ≤ 254) :
    0 < ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) := by
  let fLo : ℕ → ℤ := fun k ↦ logIntLower (Nat.Partition.overpartitionCount k)
  let fHi : ℕ → ℤ := fun k ↦ logIntUpper (Nat.Partition.overpartitionCount k)
  let g : ℕ → ℝ := fun k ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ)
  have hstep := walkRevTriple_range stepAlphaZero (by decide) (by decide) (by decide)
    walk_alpha_zero_4_254 (by decide) n hn1 hn2
  have hnum : 0 < tripleNum n (fLo (n - 1)) (fHi n) (fLo (n + 1)) :=
    of_decide_eq_true hstep
  rw [fwdDiff_two_log_overpartitionRoot_zero_eq_div (by omega)]
  exact fwdDiff_two_div_pos_of_tripleNum (g := g) (fLo := fLo) (fHi := fHi) (by omega)
    (logInt_bounds (overpartitionCount_pos (n - 1))
      (overpartitionCount_lt_two_pow_68 (by omega))).1
    (logInt_bounds (overpartitionCount_pos n)
      (overpartitionCount_lt_two_pow_68 (by omega))).2
    (logInt_bounds (overpartitionCount_pos (n + 1))
      (overpartitionCount_lt_two_pow_68 (by omega))).1
    hnum

/-- Strict log-convexity of $r_0(n) = \overline{p}(n)^{1/n}$ on the finite range
$4 \le n \le 254$. -/
theorem finite_strictLogConvexAt_overpartitionRoot_zero {n : ℕ} (hn1 : 4 ≤ n) (hn2 : n ≤ 254) :
    IsStrictLogConvexAt (overpartitionRoot 0) n :=
  (fwdDiff_two_log_overpartitionRoot_pred_pos_iff (by omega)).mp
    (finite_fwdDiff_two_log_overpartitionRoot_zero_pos hn1 hn2)

/-- Log-convexity of $r_0(n) = \overline{p}(n)^{1/n}$ on the finite range $4 \le n \le 254$. -/
theorem finite_isLogConvexAt_overpartitionRoot_zero {n : ℕ} (hn1 : 4 ≤ n) (hn2 : n ≤ 254) :
    IsLogConvexAt (overpartitionRoot 0) n :=
  (finite_strictLogConvexAt_overpartitionRoot_zero hn1 hn2).isLogConvexAt

/-- Strict negativity $\Delta^2 \log r_0(2) < 0$ at the boundary index $n = 3$. -/
theorem fwdDiff_two_log_overpartitionRoot_zero_three_neg :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) 2 < 0 := by
  let fLo : ℕ → ℤ := fun k ↦ logIntLower (overpartFast k)
  let fHi : ℕ → ℤ := fun k ↦ logIntUpper (overpartFast k)
  let g : ℕ → ℝ := fun k ↦ Real.log (Nat.Partition.overpartitionCount k : ℝ)
  have hneg_num : tripleNum 3 (fHi 2) (fLo 3) (fHi 4) < 0 := by decide
  have hg_bds : ∀ k, k ≤ 305 → (fLo k : ℝ) / 10 ^ 9 ≤ g k ∧ g k ≤ (fHi k : ℝ) / 10 ^ 9 := by
    intro k hk; dsimp only [fLo, fHi, g]; rw [overpartFast_eq_overpartitionCount]
    exact logInt_bounds (overpartitionCount_pos k) (overpartitionCount_lt_two_pow_68 hk)
  have hle := fwdDiff_two_div_le_of_bounds (g := g) (fLo := fLo) (fHi := fHi) (n := 3) (by decide)
    (hg_bds 2 (by decide)).2 (hg_bds 3 (by decide)).1 (hg_bds 4 (by decide)).2
  have hrew := fwdDiff_two_log_overpartitionRoot_zero_eq_div (n := 3) (by decide)
  change ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) 2 = _ at hrew
  rw [hrew]
  refine lt_of_le_of_lt hle (div_neg_of_neg_of_pos ?_ (by norm_num))
  exact_mod_cast hneg_num

/-- Sharpness witness at $n = 3$: the sequence $r_0(n) = \overline{p}(n)^{1/n}$ is not log-convex
at $n = 3$. -/
theorem not_isLogConvexAt_overpartitionRoot_zero_three :
    ¬ IsLogConvexAt (overpartitionRoot 0) 3 := by
  rw [← fwdDiff_two_log_overpartitionRoot_pred_nonneg_iff (by decide : 2 ≤ 3)]
  exact not_le.mpr fwdDiff_two_log_overpartitionRoot_zero_three_neg

/-! #### 3.3 Upper Bound and Ratio Inequality for $2 \le n \le 304$ -/

private lemma walk_cor3_upper_2_304 :
    (walkRevTriple stepCor3Upper 2 fuel9 ⟨true, 304, overpartRevFast511 305⟩).ok = true := by
  decide

/-- Upper bound $\Delta^2 \log r_0(n - 1) < \log\bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$ for every
$2 \le n \le 304$. -/
theorem finite_cor3_upper_bound {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 304) :
    ((fwdDiff 1)^[2] (fun k ↦ Real.log (overpartitionRoot 0 k))) (n - 1) <
      Real.log (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) :=
  cor3_upper_of_stepCor3Upper hn1
    (overpartitionCount_lt_two_pow_68 (by omega))
    (overpartitionCount_lt_two_pow_68 (by omega))
    (overpartitionCount_lt_two_pow_68 (by omega))
    (walkRevTriple_range stepCor3Upper (by decide) (by decide) (by decide)
      walk_cor3_upper_2_304 (by decide) n hn1 hn2)

/-- Multiplicative ratio form
$\frac{r_0(n - 1)}{r_0(n)} < \frac{r_0(n)}{r_0(n + 1)} \bigl(1 + \frac{3\pi}{4 n^{5/2}}\bigr)$
for every $2 \le n \le 304$. -/
theorem finite_cor3_ratio_bound {n : ℕ} (hn1 : 2 ≤ n) (hn2 : n ≤ 304) :
    overpartitionRoot 0 (n - 1) / overpartitionRoot 0 n <
      (overpartitionRoot 0 n / overpartitionRoot 0 (n + 1)) *
        (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) := by
  have hlog := finite_cor3_upper_bound hn1 hn2
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrhs_pos : 0 < 1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) := by
    have hp : 0 < 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2)) :=
      div_pos (mul_pos (by norm_num) Real.pi_pos)
        (mul_pos (by norm_num) (Real.rpow_pos_of_pos hn_pos _))
    linarith
  have hexp := Real.exp_lt_exp.mpr hlog
  rw [exp_fwdDiff_two_log_overpartitionRoot_pred hn1, Real.exp_log hrhs_pos] at hexp
  have hr_prev : 0 < overpartitionRoot 0 (n - 1) := overpartitionRoot_pos (by omega)
  have hr_cur : 0 < overpartitionRoot 0 n := overpartitionRoot_pos (by omega)
  have hr_next : 0 < overpartitionRoot 0 (n + 1) := overpartitionRoot_pos (by omega)
  rw [div_lt_iff₀ (pow_pos hr_cur 2)] at hexp
  rw [div_lt_iff₀ hr_cur]
  have hrew : overpartitionRoot 0 n / overpartitionRoot 0 (n + 1) *
      (1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) * overpartitionRoot 0 n =
      ((1 + 3 * Real.pi / (4 * (n : ℝ) ^ ((5 : ℝ) / 2))) * overpartitionRoot 0 n ^ 2) /
        overpartitionRoot 0 (n + 1) := by
    field_simp [hr_next.ne']
  rw [hrew, lt_div_iff₀ hr_next]; linarith

/-! ### 4. Open Problem Predicate on Higher-Order Differences of $\log r_\alpha(n)$ -/

/-- Predicate for the open problem on higher-order forward differences of $\log r_\alpha(n)$:
there exist a positive integer threshold $N_0 \ge 1$, lower and upper bounding sequences
$L, U : \mathbb{N} \to \mathbb{R}$, an asymptotic constant $c > 0$, and a power-law exponent
$\beta \in \mathbb{R}$ such that $L(n) < (-1)^r \Delta^r \log r_\alpha(n) < U(n)$ for all
$n \ge N_0$, and both $n^\beta L(n)$ and $n^\beta U(n)$ converge to $c$ as $n \to \infty$. -/
@[expose] def HasHigherOrderDiffAsymptotic (α : ℝ) (r : ℕ) : Prop :=
  ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ L U : ℕ → ℝ, ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ,
    (∀ n : ℕ, N₀ ≤ n →
      L n < (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n ∧
        (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n < U n) ∧
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * L n) Filter.atTop (nhds c) ∧
    Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * U n) Filter.atTop (nhds c)

/-- Definitional equation for `HasHigherOrderDiffAsymptotic`. -/
theorem hasHigherOrderDiffAsymptotic_def (α : ℝ) (r : ℕ) :
    HasHigherOrderDiffAsymptotic α r =
      (∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ L U : ℕ → ℝ, ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ,
        (∀ n : ℕ, N₀ ≤ n →
          L n < (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n ∧
            (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n < U n) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * L n) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * U n) Filter.atTop (nhds c)) := rfl

/-- Unfolding equivalence for `HasHigherOrderDiffAsymptotic`. -/
@[simp, grind =]
theorem hasHigherOrderDiffAsymptotic_iff {α : ℝ} {r : ℕ} :
    HasHigherOrderDiffAsymptotic α r ↔
      ∃ N₀ : ℕ, 1 ≤ N₀ ∧ ∃ L U : ℕ → ℝ, ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ,
        (∀ n : ℕ, N₀ ≤ n →
          L n < (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n ∧
            (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n < U n) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * L n) Filter.atTop (nhds c) ∧
        Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * U n) Filter.atTop (nhds c) := Iff.rfl

/-- Two-sided asymptotically matching bounds in `HasHigherOrderDiffAsymptotic` squeeze
$n^\beta (-1)^r \Delta^r \log r_\alpha(n)$ to the positive limit $c$. -/
theorem HasHigherOrderDiffAsymptotic.exists_tendsto {α : ℝ} {r : ℕ}
    (h : HasHigherOrderDiffAsymptotic α r) :
    ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ,
      Filter.Tendsto
        (fun n : ℕ ↦
          (n : ℝ) ^ β *
            ((-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n))
        Filter.atTop (nhds c) := by
  rcases h with ⟨N₀, hN₀, L, U, c, hc, β, hbds, hL, hU⟩
  refine ⟨c, hc, β, tendsto_of_tendsto_of_tendsto_of_le_of_le' hL hU ?_ ?_⟩
  · refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_le_mul_of_nonneg_left (hbds n hn).1.le (Real.rpow_pos_of_pos hn_pos β).le
  · refine Filter.eventually_atTop.mpr ⟨N₀, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact mul_le_mul_of_nonneg_left (hbds n hn).2.le (Real.rpow_pos_of_pos hn_pos β).le

/-- Equivalence between `HasHigherOrderDiffAsymptotic α r` and the existence of a power-law
scaling $n^\beta (-1)^r \Delta^r \log r_\alpha(n) \to c > 0$. -/
theorem hasHigherOrderDiffAsymptotic_iff_exists_tendsto {α : ℝ} {r : ℕ} :
    HasHigherOrderDiffAsymptotic α r ↔
      ∃ c : ℝ, 0 < c ∧ ∃ β : ℝ,
        Filter.Tendsto
          (fun n : ℕ ↦
            (n : ℝ) ^ β *
              ((-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n))
          Filter.atTop (nhds c) := by
  refine ⟨HasHigherOrderDiffAsymptotic.exists_tendsto, ?_⟩
  rintro ⟨c, hc, β, htend⟩
  let D : ℕ → ℝ := fun n ↦
    (-1 : ℝ) ^ r * ((fwdDiff 1)^[r] (fun k ↦ Real.log (overpartitionRoot α k))) n
  let err : ℕ → ℝ := fun n ↦ |(n : ℝ) ^ β * D n - c| + 1 / ((n : ℝ) + 1)
  let L : ℕ → ℝ := fun n ↦ (c - err n) / (n : ℝ) ^ β
  let U : ℕ → ℝ := fun n ↦ (c + err n) / (n : ℝ) ^ β
  have herr0 : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have hsub : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β * D n - c) Filter.atTop (nhds (c - c)) :=
      htend.sub (tendsto_const_nhds (x := c))
    rw [sub_self] at hsub
    have h1 : Filter.Tendsto (fun n : ℕ ↦ |(n : ℝ) ^ β * D n - c|) Filter.atTop (nhds 0) := by
      simpa using hsub.abs
    simpa [err, add_zero] using h1.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨1, le_rfl, L, U, c, hc, β, ?_, ?_, ?_⟩
  · intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hpow_pos : (0 : ℝ) < (n : ℝ) ^ β := Real.rpow_pos_of_pos hn_pos β
    have h1_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have habs_lo : -|(n : ℝ) ^ β * D n - c| ≤ (n : ℝ) ^ β * D n - c := neg_abs_le _
    have habs_hi : (n : ℝ) ^ β * D n - c ≤ |(n : ℝ) ^ β * D n - c| := le_abs_self _
    dsimp only [L, U, err]
    exact ⟨(div_lt_iff₀ hpow_pos).mpr (by linarith), (lt_div_iff₀ hpow_pos).mpr (by linarith)⟩
  · have hc_sub : Filter.Tendsto (fun n : ℕ ↦ c - err n) Filter.atTop (nhds c) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := c)).sub herr0
    refine hc_sub.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpow_ne : (n : ℝ) ^ β ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) β).ne'
    dsimp only [L]; exact (mul_div_cancel₀ _ hpow_ne).symm
  · have hc_add : Filter.Tendsto (fun n : ℕ ↦ c + err n) Filter.atTop (nhds c) := by
      simpa [add_zero] using (tendsto_const_nhds (x := c)).add herr0
    refine hc_add.congr' ?_
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hpow_ne : (n : ℝ) ^ β ≠ 0 :=
      (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) β).ne'
    dsimp only [U]; exact (mul_div_cancel₀ _ hpow_ne).symm

end Papers.arxiv_2201_07836

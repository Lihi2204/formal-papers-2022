module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reuben Wheeler, "Root structures of
   polynomials with sparse exponents", arXiv:2204.05046, https://arxiv.org/abs/2204.05046.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2204_05046.SparsePolyDefs

import Mathlib.Data.Nat.Choose.Sum

/-!
# Highlighted-Root Series Expansions and Recurrence Relations

Formalizes the subset-splitting identity (`lem:serHighlight`), the combinatorial recurrence
(`eq:recRel`, `lem:recRelSol`), and the distinguished-root series expansions
(`lem:highlightToRecurrence`, `lem:serDistinguished`) of `arXiv:2204.05046`, Sec. 6, together
with explicit counterexamples and sharp repairs for two source discrepancies:
1. The closed form for `a_m(j, l)` holds on `b ≤ l ≤ m` when `b = 1` (`m ≤ D - m`) and in general
   on `b + j - 1 ≤ l ≤ m` (preserving `a_m(j, m)` for all `1 ≤ j ≤ D - m`), whereas at
   `D = 5, m = 3, j = 2, l = 2` one has `a_3(2, 2) = -9 ≠ -8`.
2. The error bound in the distinguished-root expansion has exponent `D - m - 1` (matching
   `lem:serDistinguished`) rather than `D - m` (as misstated in `lem:highlightToRecurrence`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2204_05046

open Finset

section HighlightSplitting

/-- Truncated convolution identity for `esymmNeg` on a sum of two multisets. -/
theorem esymmNeg_add_eq_sum_min (s t : Multiset ℂ) (k : ℕ) : esymmNeg (s + t) k =
    ∑ l ∈ Finset.range (min s.card k + 1), esymmNeg s l * esymmNeg t (k - l) := by
  rw [esymmNeg_add]; symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun l hl hnot ↦ ?_
  rw [Finset.mem_range] at hl hnot; rw [esymmNeg_of_card_lt (by omega), zero_mul]

/-- Multiset highlighted-root splitting identity for `u ≤ v`. -/
theorem esymmNeg_sub_card_eq_sum_multiset {v u : Multiset ℂ} (huv : u ≤ v) :
    esymmNeg v (v.card - u.card) = ∑ l ∈ Finset.range (min u.card (v.card - u.card) + 1),
      esymmNeg u l * esymmNeg (v - u) (v.card - u.card - l) := by
  conv_lhs => arg 1; rw [← add_tsub_cancel_of_le huv]
  exact esymmNeg_add_eq_sum_min u (v - u) (v.card - u.card)

/-- Truncated subset-splitting convolution for `esymmNeg` on `u ⊆ v`. -/
theorem esymmNeg_finset_split_min {ι : Type*} [DecidableEq ι] {v u : Finset ι} (huv : u ⊆ v)
    (z : ι → ℂ) (k : ℕ) : esymmNeg (v.val.map z) k = ∑ l ∈ Finset.range (min u.card k + 1),
      esymmNeg (u.val.map z) l * esymmNeg ((v \ u).val.map z) (k - l) := by
  conv_lhs =>
    rw [show v = u.disjUnion (v \ u) disjoint_sdiff_self_right by
      rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset huv],
      Finset.disjUnion_val, Multiset.map_add]
  simpa only [Multiset.card_map, Finset.card_def] using
    esymmNeg_add_eq_sum_min (u.val.map z) ((v \ u).val.map z) k

/-- Highlighted-root splitting identity for `u ⊆ v` at degree `v.card - u.card`. -/
theorem esymmNeg_sub_card_eq_sum {ι : Type*} [DecidableEq ι] {v u : Finset ι} (huv : u ⊆ v)
    (z : ι → ℂ) : esymmNeg (v.val.map z) (v.card - u.card) =
      ∑ l ∈ Finset.range (min u.card (v.card - u.card) + 1),
        esymmNeg (u.val.map z) l * esymmNeg ((v \ u).val.map z) (v.card - u.card - l) :=
  esymmNeg_finset_split_min huv z (v.card - u.card)

/-- Top-degree `esymmNeg` on the excluded subset `v \ u` equals `∏ i ∈ v \ u, (-z i)`. -/
theorem esymmNeg_sdiff_card {ι : Type*} [DecidableEq ι] {v u : Finset ι} (huv : u ⊆ v)
    (z : ι → ℂ) : esymmNeg ((v \ u).val.map z) (v.card - u.card) = ∏ i ∈ v \ u, (-z i) := by
  have hcard : ((v \ u).val.map z).card = v.card - u.card := by
    rw [Multiset.card_map, ← Finset.card_def, Finset.card_sdiff_of_subset huv]
  rw [← hcard, esymmNeg_card, Multiset.map_map]; rfl

end HighlightSplitting

section Recurrence

/-- Base index `b = max 1 (m + 1 - (D - m))` for the series-expansion recurrence. -/
def recBase (D m : ℕ) : ℕ := max 1 (m + 1 - (D - m))

theorem recBase_def (D m : ℕ) : recBase D m = max 1 (m + 1 - (D - m)) := by rfl

theorem one_le_recBase (D m : ℕ) : 1 ≤ recBase D m := le_max_left 1 _

theorem recBase_eq_one_of_le {D m : ℕ} (h : m ≤ D - m) : recBase D m = 1 := by
  rw [recBase_def]; omega

/-- Recursive coefficients `a_m(j, l)` defined by the series-expansion recurrence relation. -/
def recCoeff (D m : ℕ) : ℕ → ℤ → ℤ
  | 0, _ => 0
  | 1, l => if (recBase D m : ℤ) ≤ l ∧ l ≤ m then (m.choose (l - 1).toNat : ℤ) else 0
  | j + 2, l => if (recBase D m : ℤ) ≤ l ∧ l ≤ m then
      -(m.choose (l - 1).toNat : ℤ) * recCoeff D m (j + 1) m + recCoeff D m (j + 1) (l - 1)
    else recCoeff D m (j + 1) (l - 1)

@[simp] theorem recCoeff_zero (D m : ℕ) (l : ℤ) : recCoeff D m 0 l = 0 := by rfl

theorem recCoeff_one (D m : ℕ) (l : ℤ) : recCoeff D m 1 l =
    if (recBase D m : ℤ) ≤ l ∧ l ≤ m then (m.choose (l - 1).toNat : ℤ) else 0 := by rfl

theorem recCoeff_add_two (D m j : ℕ) (l : ℤ) : recCoeff D m (j + 2) l =
    if (recBase D m : ℤ) ≤ l ∧ l ≤ m then
      -(m.choose (l - 1).toNat : ℤ) * recCoeff D m (j + 1) m + recCoeff D m (j + 1) (l - 1)
    else recCoeff D m (j + 1) (l - 1) := by rfl

theorem recCoeff_succ (D m : ℕ) {j : ℕ} (hj : 1 ≤ j) (l : ℤ) : recCoeff D m (j + 1) l =
    if (recBase D m : ℤ) ≤ l ∧ l ≤ m then
      -(m.choose (l - 1).toNat : ℤ) * recCoeff D m j m + recCoeff D m j (l - 1)
    else recCoeff D m j (l - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj; exact recCoeff_add_two D m k l

theorem recCoeff_of_lt_recBase (D m j : ℕ) {l : ℤ} (hl : l < recBase D m) :
    recCoeff D m j l = 0 := by
  induction j generalizing l with
  | zero => simp
  | succ k ih =>
    rcases k with _ | k
    · rw [recCoeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hl)]
    · rw [recCoeff_add_two, ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le.mpr hl)]
      exact ih (by omega)

/-- Closed-form expression `(-1)^(j - 1) * binom(m - 1 + j, l - 1) * binom(m - 1 + j - l, j - 1)`.
-/
def recCoeffClosed (m j : ℕ) (l : ℤ) : ℤ :=
  (-1 : ℤ) ^ (j - 1) * ((m - 1 + j).choose (l - 1).toNat : ℤ) *
    ((m - 1 + j - l.toNat).choose (j - 1) : ℤ)

theorem recCoeffClosed_def (m j : ℕ) (l : ℤ) : recCoeffClosed m j l =
    (-1 : ℤ) ^ (j - 1) * ((m - 1 + j).choose (l - 1).toNat : ℤ) *
      ((m - 1 + j - l.toNat).choose (j - 1) : ℤ) := by rfl

/-- Distinguished-root expansion coefficient `a_m(j) = (-1)^(j - 1) * binom(m - 1 + j, m - 1)`. -/
def distinguishedCoeff (m j : ℕ) : ℤ :=
  (-1 : ℤ) ^ (j - 1) * ((m - 1 + j).choose (m - 1) : ℤ)

theorem distinguishedCoeff_def (m j : ℕ) :
    distinguishedCoeff m j = (-1 : ℤ) ^ (j - 1) * ((m - 1 + j).choose (m - 1) : ℤ) := by rfl

theorem recCoeffClosed_one {m : ℕ} (hm : 1 ≤ m) (l : ℤ) :
    recCoeffClosed m 1 l = (m.choose (l - 1).toNat : ℤ) := by
  rw [recCoeffClosed_def]; simp [show m - 1 + 1 = m by omega]

theorem recCoeffClosed_top {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    recCoeffClosed m j m = distinguishedCoeff m j := by
  rw [recCoeffClosed_def, distinguishedCoeff_def, show ((m : ℤ) - 1).toNat = m - 1 by omega,
    show (m : ℤ).toNat = m by omega, show m - 1 + j - m = j - 1 by omega, Nat.choose_self]
  simp

/-- Counterexample showing the closed-form solution of the recurrence fails at `l = b > 1`:
for `D = 5, m = 3, b = 2, j = 2, l = 2`, `recCoeff 5 3 2 2 = -9 ≠ -8 = recCoeffClosed 3 2 2`. -/
theorem erratum_recRelSol_counterexample :
    recCoeff 5 3 2 2 = -9 ∧ recCoeffClosed 3 2 2 = -8 ∧
      recCoeff 5 3 2 2 ≠ recCoeffClosed 3 2 2 := by
  have hb : recBase 5 3 = 2 := by decide
  have h13 : recCoeff 5 3 1 3 = 3 := by rw [recCoeff_one, hb]; decide
  have h11 : recCoeff 5 3 1 1 = 0 := by rw [recCoeff_one, hb]; decide
  have h22 : recCoeff 5 3 2 2 = -9 := by rw [recCoeff_add_two, hb]; norm_num [h13, h11]
  have hc : recCoeffClosed 3 2 2 = -8 := by rw [recCoeffClosed_def]; decide
  exact ⟨h22, hc, by omega⟩

private lemma choose_rec_nat {m j l : ℕ} (hj : 1 ≤ j) (hl2 : 2 ≤ l) (hlm : l ≤ m) :
    m.choose (l - 1) * (m - 1 + j).choose (m - 1) =
      (m + j).choose (l - 1) * (m + j - l).choose j +
        (m - 1 + j).choose (l - 2) * (m + j - l).choose (j - 1) := by
  set a := l - 1; set b := m - l + 1
  rw [show l - 2 = a - 1 by omega, show m + j - l = b + j - 1 by omega]
  set K := a.factorial * b.factorial * j.factorial * (b + j) * (m - 1).factorial *
    (b + j - 1).factorial
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < K)
  have hch (n k r : ℕ) (h : k ≤ n) (hr : n - k = r) :
      n.choose k * k.factorial * r.factorial = n.factorial := by
    simpa [hr] using Nat.choose_mul_factorial_mul_factorial h
  have fbj := (Nat.mul_factorial_pred (by omega : b + j ≠ 0)).symm
  have fmj : (m + j).factorial = (m + j) * (m - 1 + j).factorial := by
    simpa [show m + j - 1 = m - 1 + j by omega] using
      (Nat.mul_factorial_pred (by omega : m + j ≠ 0)).symm
  rw [add_mul,
    show m.choose a * (m - 1 + j).choose (m - 1) * K =
        m.factorial * (m - 1 + j).factorial * (b + j) * (b + j - 1).factorial by
      rw [← hch m a b (by omega) (by omega), ← hch (m - 1 + j) (m - 1) j (by omega) (by omega)]
      dsimp [K]; ring,
    show (m + j).choose a * (b + j - 1).choose j * K =
        (m + j).factorial * (b + j - 1).factorial * b * (m - 1).factorial by
      rw [← hch (m + j) a (b + j) (by omega) (by omega),
        ← hch (b + j - 1) j (b - 1) (by omega) (by omega), fbj]
      dsimp [K]; rw [(Nat.mul_factorial_pred (by omega : b ≠ 0)).symm]; ring,
    show (m - 1 + j).choose (a - 1) * (b + j - 1).choose (j - 1) * K =
        (m - 1 + j).factorial * (b + j - 1).factorial * a * j * (m - 1).factorial by
      rw [← hch (m - 1 + j) (a - 1) (b + j) (by omega) (by omega),
        ← hch (b + j - 1) (j - 1) b (by omega) (by omega), fbj]
      dsimp [K]; rw [(Nat.mul_factorial_pred (by omega : a ≠ 0)).symm,
        (Nat.mul_factorial_pred (by omega : j ≠ 0)).symm]; ring,
    (Nat.mul_factorial_pred (by omega : m ≠ 0)).symm, fmj, show m = a + b by omega]
  ring

private lemma recCoeffClosed_step_ge_two {m j : ℕ} {l : ℤ} (hj : 1 ≤ j) (hl2 : 2 ≤ l)
    (hlm : l ≤ m) : -(m.choose (l - 1).toNat : ℤ) * distinguishedCoeff m j +
      recCoeffClosed m j (l - 1) = recCoeffClosed m (j + 1) l := by
  have hcast := congrArg (Nat.cast (R := ℤ))
    (choose_rec_nat hj (by omega : 2 ≤ l.toNat) (by omega : l.toNat ≤ m))
  push_cast at hcast
  rw [distinguishedCoeff_def, recCoeffClosed_def, recCoeffClosed_def,
    show (l - 1).toNat = l.toNat - 1 by omega, show (l - 1 - 1).toNat = l.toNat - 2 by omega,
    show m - 1 + j - (l.toNat - 1) = m + j - l.toNat by omega,
    show m - 1 + (j + 1) = m + j by omega, show j + 1 - 1 = j by omega,
    show (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) by
      conv_rhs => rw [← neg_one_mul, ← pow_succ', Nat.sub_add_cancel hj]]
  linear_combination ((-1 : ℤ) ^ (j - 1)) * (-hcast)

private lemma recCoeffClosed_step_one {m j : ℕ} (hm : 1 ≤ m) (hj : 1 ≤ j) :
    -(m.choose ((1 : ℤ) - 1).toNat : ℤ) * distinguishedCoeff m j =
      recCoeffClosed m (j + 1) 1 := by
  have hsym : (m - 1 + j).choose (m - 1) = (m - 1 + j).choose j := by
    simpa [show m - 1 + j - (m - 1) = j by omega] using
      (Nat.choose_symm (by omega : m - 1 ≤ m - 1 + j)).symm
  rw [distinguishedCoeff_def, recCoeffClosed_def, show ((1 : ℤ) - 1).toNat = 0 by decide,
    show (1 : ℤ).toNat = 1 by decide, show m - 1 + (j + 1) - 1 = m - 1 + j by omega,
    show j + 1 - 1 = j by omega, Nat.choose_zero_right, Nat.choose_zero_right, hsym,
    show (-1 : ℤ) ^ j = -((-1 : ℤ) ^ (j - 1)) by
      conv_rhs => rw [← neg_one_mul, ← pow_succ', Nat.sub_add_cancel hj]]
  ring

/-- When `b = 1` (i.e. `m ≤ D - m`), the recurrence equals the closed form for all `j ≥ 1` and
`1 ≤ l ≤ m`. -/
theorem recCoeff_eq_recCoeffClosed_of_le {D m j : ℕ} {l : ℤ} (hm : 1 ≤ m) (hmd : m ≤ D - m)
    (hj : 1 ≤ j) (hl1 : 1 ≤ l) (hlm : l ≤ m) :
    recCoeff D m j l = recCoeffClosed m j l := by
  have hb : recBase D m = 1 := recBase_eq_one_of_le hmd
  induction j generalizing l with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [recCoeff_one, hb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hlm⟩ h,
        recCoeffClosed_one hm]
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      rw [recCoeff_add_two, hb, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hlm⟩ h,
        ih hk1 (by omega) le_rfl, recCoeffClosed_top hm]
      by_cases hl : l = 1
      · subst hl; rw [recCoeff_of_lt_recBase D m (k + 1) (by rw [hb]; omega), add_zero]
        exact recCoeffClosed_step_one hm hk1
      · rw [ih hk1 (by omega) (by omega)]; exact recCoeffClosed_step_ge_two hk1 (by omega) hlm

/-- Sharp general repair: for arbitrary `D, m`, the closed form holds whenever `j ≥ 1` and
`recBase D m + j - 1 ≤ l ≤ m`. -/
theorem recCoeff_eq_recCoeffClosed {D m j : ℕ} {l : ℤ} (hj : 1 ≤ j)
    (hl1 : (recBase D m : ℤ) + j - 1 ≤ l) (hlm : l ≤ m) :
    recCoeff D m j l = recCoeffClosed m j l := by
  have hb1 : 1 ≤ recBase D m := one_le_recBase D m
  have hm : 1 ≤ m := by omega
  induction j generalizing l with
  | zero => omega
  | succ k ih =>
    rcases k with _ | k
    · rw [recCoeff_one, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hlm⟩ h,
        recCoeffClosed_one hm]
    · have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
      rw [recCoeff_add_two, ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, hlm⟩ h,
        ih hk1 (by omega) le_rfl, recCoeffClosed_top hm, ih hk1 (by omega) (by omega)]
      exact recCoeffClosed_step_ge_two hk1 (by omega) hlm

/-- Top recurrence value `a_m(j, m)` equals `distinguishedCoeff m j` for all `1 ≤ j ≤ D - m`. -/
theorem recCoeff_top_eq_distinguishedCoeff {D m j : ℕ} (hm : 1 ≤ m) (hj1 : 1 ≤ j)
    (hjD : j ≤ D - m) :
    recCoeff D m j m = distinguishedCoeff m j := by
  by_cases hmd : m ≤ D - m
  · rw [recCoeff_eq_recCoeffClosed_of_le hm hmd hj1 (by omega) le_rfl, recCoeffClosed_top hm]
  · have hb : (recBase D m : ℤ) + j - 1 ≤ m := by rw [recBase_def]; omega
    rw [recCoeff_eq_recCoeffClosed hj1 hb le_rfl, recCoeffClosed_top hm]

end Recurrence

section SeriesExpansion

private lemma sum_pow_mul_esymmNeg_cons (w : ℂ) (t : Multiset ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), w ^ j * esymmNeg (w ::ₘ t) (N - j) = esymmNeg t N := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ']
    have hshift :
        ∑ j ∈ Finset.range (n + 1), w ^ (j + 1) * esymmNeg (w ::ₘ t) (n + 1 - (j + 1)) =
          w * ∑ j ∈ Finset.range (n + 1), w ^ j * esymmNeg (w ::ₘ t) (n - j) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Nat.add_sub_add_right, pow_succ']; ring
    rw [hshift, ih, pow_zero, one_mul, Nat.sub_zero, esymmNeg_cons]; ring

private lemma sum_choose_mul_esymmNeg_cons (m' : ℕ) (w : ℂ) (t : Multiset ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1),
        ((m' + 1 + j).choose (m' + 1) : ℂ) * w ^ j * esymmNeg (w ::ₘ t) (N - j) =
      ∑ j ∈ Finset.range (N + 1),
        ((m' + j).choose m' : ℂ) * w ^ j * esymmNeg t (N - j) := by
  let f : ℕ → ℂ := fun j ↦ ((m' + 1 + j).choose (m' + 1) : ℂ) * w ^ j * esymmNeg t (N - j)
  let g : ℕ → ℂ := fun j ↦
    ((m' + 1 + j).choose (m' + 1) : ℂ) * w ^ (j + 1) * esymmNeg t (N - 1 - j)
  have hcons : ∑ j ∈ Finset.range N, ((m' + 1 + j).choose (m' + 1) : ℂ) * w ^ j *
        esymmNeg (w ::ₘ t) (N - j) = ∑ j ∈ Finset.range N, f j - ∑ j ∈ Finset.range N, g j := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjN : j < N := Finset.mem_range.mp hj
    dsimp [f, g]; rw [show N - j = (N - 1 - j) + 1 by omega, esymmNeg_cons, pow_succ']; ring
  have hLHS : ∑ j ∈ Finset.range (N + 1), ((m' + 1 + j).choose (m' + 1) : ℂ) * w ^ j *
        esymmNeg (w ::ₘ t) (N - j) =
      (∑ j ∈ Finset.range (N + 1), f j) - ∑ j ∈ Finset.range N, g j := by
    rw [Finset.sum_range_succ, hcons, Nat.sub_self, esymmNeg_zero,
      show ((m' + 1 + N).choose (m' + 1) : ℂ) * w ^ N * 1 = f N by simp [f],
      Finset.sum_range_succ]; ring
  rw [hLHS, Finset.sum_range_succ', Finset.sum_range_succ', add_sub_right_comm,
    show f 0 = ((m' + 0).choose m' : ℂ) * w ^ 0 * esymmNeg t (N - 0) by simp [f]]
  congr 1; rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  dsimp [f, g]
  have hpas : ((m' + 1 + (j + 1)).choose (m' + 1) : ℂ) =
      ((m' + (j + 1)).choose m' : ℂ) + ((m' + 1 + j).choose (m' + 1) : ℂ) := by
    exact_mod_cast (show (m' + 1 + (j + 1)).choose (m' + 1) =
        (m' + (j + 1)).choose m' + (m' + 1 + j).choose (m' + 1) by
      rw [show m' + 1 + (j + 1) = (m' + 1 + j) + 1 by omega, Nat.choose_succ_succ]
      congr 1; congr 1; omega)
  rw [show N - 1 - j = N - (j + 1) by omega, hpas]; ring

private lemma sum_choose_mul_esymmNeg_replicate_add {m : ℕ} (hm : 1 ≤ m) (w : ℂ)
    (s : Multiset ℂ) (N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), ((m - 1 + j).choose (m - 1) : ℂ) * w ^ j *
        esymmNeg (Multiset.replicate m w + s) (N - j) = esymmNeg s N := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm; simp only [Nat.add_sub_cancel]
  induction m' with
  | zero => simpa [Multiset.replicate_one] using sum_pow_mul_esymmNeg_cons w s N
  | succ k ih =>
    rw [show Multiset.replicate (k + 1 + 1) w + s = w ::ₘ (Multiset.replicate (k + 1) w + s) by
      rw [Multiset.replicate_succ, Multiset.cons_add]]
    exact (sum_choose_mul_esymmNeg_cons k w _ N).trans ih

private lemma distinguishedCoeff_mul_neg_pow {m j : ℕ} (hj : 1 ≤ j) (w : ℂ) :
    (distinguishedCoeff m j : ℂ) * (-w) ^ j = -(((m - 1 + j).choose (m - 1) : ℂ) * w ^ j) := by
  rw [distinguishedCoeff_def]; push_cast; rw [neg_eq_neg_one_mul w, mul_pow]
  have hneg : (-1 : ℂ) ^ (j - 1) * (-1 : ℂ) ^ j = -1 := by
    rw [← pow_add, show j - 1 + j = 2 * (j - 1) + 1 by omega, pow_succ, pow_mul]; norm_num
  linear_combination ((m - 1 + j).choose (m - 1) : ℂ) * w ^ j * hneg

private lemma expansion_residual_eq_sum_diff {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) :
    let z₀ : ι → ℂ := fun i ↦ if i ∈ u then z i₀ else z i
    let N := v.card - u.card
    esymmNeg (v.val.map z) N - esymmNeg ((v \ u).val.map z) N -
        ∑ j ∈ Finset.Icc 1 N,
          (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j * esymmNeg (v.val.map z) (N - j) =
      ∑ j ∈ Finset.range N, ((u.card - 1 + j).choose (u.card - 1) : ℂ) * (z i₀) ^ j *
          (esymmNeg (v.val.map z) (N - j) - esymmNeg (v.val.map z₀) (N - j)) := by
  intro z₀ N
  let c : ℕ → ℂ := fun j ↦ ((u.card - 1 + j).choose (u.card - 1) : ℂ) * (z i₀) ^ j
  have hval : v.val.map z₀ = Multiset.replicate u.card (z i₀) + (v \ u).val.map z := by
    conv_lhs =>
      rw [show v = u.disjUnion (v \ u) disjoint_sdiff_self_right by
        rw [Finset.disjUnion_eq_union, Finset.union_sdiff_of_subset huv],
        Finset.disjUnion_val, Multiset.map_add]
    congr 1
    · rw [show u.val.map z₀ = u.val.map (fun _ ↦ z i₀) from
        Multiset.map_congr rfl fun i hi ↦ ite_eq_left_iff.mpr fun h ↦ absurd hi h,
        Multiset.map_const', Finset.card_def]
    · exact Multiset.map_congr rfl fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_sdiff.mp hi).2
  have hexact : ∑ j ∈ Finset.range (N + 1), c j * esymmNeg (v.val.map z₀) (N - j) =
      esymmNeg ((v \ u).val.map z) N := by
    rw [hval]; exact sum_choose_mul_esymmNeg_replicate_add
      (Finset.card_pos.mpr ⟨i₀, hi₀⟩) (z i₀) ((v \ u).val.map z) N
  have hsum_z : esymmNeg (v.val.map z) N - ∑ j ∈ Finset.Icc 1 N,
        (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j * esymmNeg (v.val.map z) (N - j) =
      ∑ j ∈ Finset.range (N + 1), c j * esymmNeg (v.val.map z) (N - j) := by
    rw [show Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) by ext; simp; omega,
      Finset.sum_insert (by simp)]
    simp only [c, add_zero, Nat.choose_self, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]; congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [distinguishedCoeff_mul_neg_pow (Finset.mem_Icc.mp hj).1]; ring
  rw [sub_right_comm, hsum_z, ← hexact, ← Finset.sum_sub_distrib,
    show (∑ j ∈ Finset.range (N + 1), (c j * esymmNeg (v.val.map z) (N - j) -
        c j * esymmNeg (v.val.map z₀) (N - j))) = ∑ j ∈ Finset.range (N + 1),
        c j * (esymmNeg (v.val.map z) (N - j) - esymmNeg (v.val.map z₀) (N - j)) from
      Finset.sum_congr rfl fun j _ ↦ by ring,
    Finset.sum_range_succ, Nat.sub_self, esymmNeg_zero, esymmNeg_zero, sub_self, mul_zero,
    add_zero]

private lemma norm_prod_sub_prod_le {ι : Type*} (t : Finset ι) (f g : ι → ℂ) {H δ : ℝ}
    (hH : 0 ≤ H) (hf : ∀ i ∈ t, ‖f i‖ ≤ H) (hg : ∀ i ∈ t, ‖g i‖ ≤ H)
    (hfg : ∀ i ∈ t, ‖f i - g i‖ ≤ δ) :
    ‖∏ i ∈ t, f i - ∏ i ∈ t, g i‖ ≤ (t.card : ℝ) * δ * H ^ (t.card - 1) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hga := hg a (Finset.mem_insert_self a s)
    have hfga := hfg a (Finset.mem_insert_self a s)
    by_cases hs : s = ∅
    · subst hs; simpa using hfga
    · have hs_pos : 1 ≤ s.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hs)
      have hih := ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))
      have hPf : ‖∏ i ∈ s, f i‖ ≤ H ^ s.card := by
        rw [norm_prod]; simpa using Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
          (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      rw [show f a * ∏ i ∈ s, f i - g a * ∏ i ∈ s, g i =
          (f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i) by ring]
      calc ‖(f a - g a) * ∏ i ∈ s, f i + g a * (∏ i ∈ s, f i - ∏ i ∈ s, g i)‖
          ≤ δ * H ^ s.card + H * ((s.card : ℝ) * δ * H ^ (s.card - 1)) :=
            (norm_add_le _ _).trans (by
              rw [norm_mul, norm_mul]
              exact add_le_add (mul_le_mul hfga hPf (norm_nonneg _) ((norm_nonneg _).trans hfga))
                (mul_le_mul hga hih (norm_nonneg _) hH))
        _ = _ := by
            have hpow : H * H ^ (s.card - 1) = H ^ s.card := by
              conv_rhs => rw [show s.card = (s.card - 1) + 1 by omega, pow_succ']
            rw [Nat.add_sub_cancel]; push_cast; linear_combination (s.card : ℝ) * δ * hpow

private lemma norm_esymmNeg_sub_le {ι : Type*} (v : Finset ι) (f g : ι → ℂ) {H δ : ℝ}
    (hH : 0 ≤ H) (hf : ∀ i ∈ v, ‖f i‖ ≤ H) (hg : ∀ i ∈ v, ‖g i‖ ≤ H)
    (hfg : ∀ i ∈ v, ‖f i - g i‖ ≤ δ) (k : ℕ) :
    ‖esymmNeg (v.val.map f) k - esymmNeg (v.val.map g) k‖ ≤
      (v.card.choose k : ℝ) * (k : ℝ) * δ * H ^ (k - 1) := by
  rw [esymmNeg_map_finset_eq_sum_powersetCard, esymmNeg_map_finset_eq_sum_powersetCard,
    ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ _t ∈ v.powersetCard k, (k : ℝ) * δ * H ^ (k - 1) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        obtain ⟨htv, htc⟩ := Finset.mem_powersetCard.mp ht
        simpa [htc] using norm_prod_sub_prod_le t (fun i ↦ -f i) (fun i ↦ -g i) hH
          (fun i hi ↦ by simpa [norm_neg] using hf i (htv hi))
          (fun i hi ↦ by simpa [norm_neg] using hg i (htv hi))
          (fun i hi ↦ by rw [neg_sub_neg, norm_sub_rev]; exact hfg i (htv hi))
    _ = _ := by simp [Finset.card_powersetCard, mul_assoc]

private lemma sum_range_choose_hockey {m : ℕ} (hm : 1 ≤ m) (N : ℕ) :
    ∑ j ∈ Finset.range N, (m - 1 + j).choose (m - 1) = (m - 1 + N).choose m := by
  induction N with
  | zero => simp [Nat.choose_eq_zero_of_lt (by omega : m - 1 < m)]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show m - 1 + (n + 1) = (m - 1 + n) + 1 by omega,
      show m = (m - 1) + 1 by omega, Nat.choose_succ_succ]; simp [add_comm]

private lemma choose_le_two_pow (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · calc n.choose k ≤ ∑ i ∈ Finset.range (n + 1), n.choose i :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  · rw [Nat.choose_eq_zero_of_lt (by omega)]; exact Nat.zero_le _

private lemma sum_recCoeff_eq_sum_distinguishedCoeff {ι : Type*} {v u : Finset ι}
    (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) :
    ∑ j ∈ Finset.Icc 1 (v.card - u.card),
        (recCoeff v.card u.card j u.card : ℂ) * (-z i₀) ^ j *
          esymmNeg (v.val.map z) (v.card - u.card - j) =
      ∑ j ∈ Finset.Icc 1 (v.card - u.card),
        (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
          esymmNeg (v.val.map z) (v.card - u.card - j) := by
  have hm : 1 ≤ u.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjD⟩ := Finset.mem_Icc.mp hj
  rw [recCoeff_top_eq_distinguishedCoeff hm hj1 hjD]

/-- Exact distinguished-root series expansion when `u.card = 1` or `v.card = u.card`. -/
theorem series_expansion_distinguished_exact {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) (hcase : u.card = 1 ∨ v.card = u.card) :
    esymmNeg (v.val.map z) (v.card - u.card) =
      esymmNeg ((v \ u).val.map z) (v.card - u.card) +
        ∑ j ∈ Finset.Icc 1 (v.card - u.card),
          (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j) := by
  have hzero :
      esymmNeg (v.val.map z) (v.card - u.card) - esymmNeg ((v \ u).val.map z) (v.card - u.card) -
          ∑ j ∈ Finset.Icc 1 (v.card - u.card),
            (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
              esymmNeg (v.val.map z) (v.card - u.card - j) = 0 := by
    rw [expansion_residual_eq_sum_diff huv z hi₀]
    rcases hcase with h1 | hD
    · refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hu_eq : u = {i₀} := Finset.card_eq_one.mp h1 |>.elim fun a ha ↦
        (Finset.mem_singleton.mp (ha ▸ hi₀)) ▸ ha
      have hmap : v.val.map (fun i ↦ if i ∈ u then z i₀ else z i) = v.val.map z :=
        Multiset.map_congr rfl fun i _ ↦ by
          by_cases hi : i ∈ u
          · have hia : i = i₀ := Finset.mem_singleton.mp (hu_eq ▸ hi); simp [hia]
          · simp [hi]
      rw [hmap, sub_self, mul_zero]
    · simp [hD]
  linear_combination hzero

/-- Exact highlighted-root recurrence expansion when `u.card = 1` or `v.card = u.card`. -/
theorem series_expansion_highlightToRecurrence_exact {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) (hcase : u.card = 1 ∨ v.card = u.card) :
    esymmNeg (v.val.map z) (v.card - u.card) =
      esymmNeg ((v \ u).val.map z) (v.card - u.card) +
        ∑ j ∈ Finset.Icc 1 (v.card - u.card),
          (recCoeff v.card u.card j u.card : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j) := by
  rw [sum_recCoeff_eq_sum_distinguishedCoeff z hi₀]
  exact series_expansion_distinguished_exact huv z hi₀ hcase

/-- Exact distinguished-root expansion with `∏ i ∈ v \ u, (-z i)` when `u.card = 1` or
`v.card = u.card`. -/
theorem series_expansion_distinguished_prod_exact {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) (hcase : u.card = 1 ∨ v.card = u.card) :
    esymmNeg (v.val.map z) (v.card - u.card) =
      (∏ i ∈ v \ u, (-z i)) +
        ∑ j ∈ Finset.Icc 1 (v.card - u.card),
          (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j) := by
  rw [← esymmNeg_sdiff_card huv z]; exact series_expansion_distinguished_exact huv z hi₀ hcase

/-- Quantitative error bound for the distinguished-root expansion under an explicit perturbation
radius `δ` around `z i₀`. -/
theorem norm_series_expansion_distinguished_le {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) {H δ : ℝ}
    (hH : ∀ i ∈ v, ‖z i‖ ≤ H) (hδ0 : 0 ≤ δ) (hδ : ∀ i ∈ u, ‖z i - z i₀‖ ≤ δ) :
    ‖esymmNeg (v.val.map z) (v.card - u.card) - esymmNeg ((v \ u).val.map z) (v.card - u.card) -
        ∑ j ∈ Finset.Icc 1 (v.card - u.card),
          (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j)‖ ≤
      (2 : ℝ) ^ (3 * v.card) * δ * H ^ (v.card - u.card - 1) := by
  have hm : 1 ≤ u.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
  have hH0 : 0 ≤ H := (norm_nonneg (z i₀)).trans (hH i₀ (huv hi₀))
  set z₀ : ι → ℂ := fun i ↦ if i ∈ u then z i₀ else z i; set N := v.card - u.card
  rw [expansion_residual_eq_sum_diff huv z hi₀]
  have hz₀H : ∀ i ∈ v, ‖z₀ i‖ ≤ H := fun i hi ↦ by
    dsimp [z₀]; split_ifs; exacts [hH i₀ (huv hi₀), hH i hi]
  have hzdiff : ∀ i ∈ v, ‖z i - z₀ i‖ ≤ δ := fun i _ ↦ by
    dsimp [z₀]; split_ifs with hiu; exacts [hδ i hiu, by simpa using hδ0]
  have hterm : ∀ j ∈ Finset.range N, ‖((u.card - 1 + j).choose (u.card - 1) : ℂ) * (z i₀) ^ j *
        (esymmNeg (v.val.map z) (N - j) - esymmNeg (v.val.map z₀) (N - j))‖ ≤
      ((u.card - 1 + j).choose (u.card - 1) : ℝ) *
        ((2 : ℝ) ^ (2 * v.card) * δ * H ^ (N - 1)) := by
    intro j hj
    have hjN : j < N := Finset.mem_range.mp hj
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    have hcoeff : (v.card.choose (N - j) : ℝ) * ((N - j : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * v.card) := by
      rw [two_mul, pow_add]; refine mul_le_mul ?_ ?_ (Nat.cast_nonneg _) (by positivity)
      · exact_mod_cast choose_le_two_pow v.card (N - j)
      · exact_mod_cast (lt_of_le_of_lt (by omega : N - j ≤ v.card) Nat.lt_two_pow_self).le
    have hpow : H ^ j * H ^ (N - j - 1) = H ^ (N - 1) := by rw [← pow_add]; congr 1; omega
    set Cj : ℝ := ((u.card - 1 + j).choose (u.card - 1) : ℝ)
    calc _ ≤ Cj * H ^ j *
              ((v.card.choose (N - j) : ℝ) * ((N - j : ℕ) : ℝ) * δ * H ^ (N - j - 1)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
              (hH i₀ (huv hi₀)) j) (Nat.cast_nonneg _))
              (norm_esymmNeg_sub_le v z z₀ hH0 hH hz₀H hzdiff (N - j))
              (norm_nonneg _) (by positivity)
      _ = Cj * ((v.card.choose (N - j) : ℝ) * ((N - j : ℕ) : ℝ)) * (δ * H ^ (N - 1)) := by
          linear_combination Cj * ((v.card.choose (N - j) : ℝ) * ((N - j : ℕ) : ℝ)) * δ * hpow
      _ ≤ Cj * (2 : ℝ) ^ (2 * v.card) * (δ * H ^ (N - 1)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hcoeff (Nat.cast_nonneg _)) (by positivity)
      _ = _ := by ring
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ((∑ j ∈ Finset.range N, (u.card - 1 + j).choose (u.card - 1) : ℕ) : ℝ) *
            ((2 : ℝ) ^ (2 * v.card) * δ * H ^ (N - 1)) := by
        rw [Nat.cast_sum, Finset.sum_mul]; exact Finset.sum_le_sum hterm
    _ ≤ (2 : ℝ) ^ v.card * ((2 : ℝ) ^ (2 * v.card) * δ * H ^ (N - 1)) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [sum_range_choose_hockey hm N]
        have hsub : u.card - 1 + N ≤ v.card := by have := Finset.card_le_card huv; omega
        exact_mod_cast (choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by omega) hsub)
    _ = _ := by rw [show 3 * v.card = v.card + 2 * v.card by omega, pow_add]; ring

/-- Quantitative distinguished-root expansion bound in terms of the highlighted-root diameter
`δ = max_{a, b ∈ u} ‖z a - z b‖`. -/
theorem series_expansion_distinguished {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) {H : ℝ} (hH : ∀ i ∈ v, ‖z i‖ ≤ H) :
    let δ : ℝ := u.sup' ⟨i₀, hi₀⟩ fun a ↦ u.sup' ⟨i₀, hi₀⟩ fun b ↦ ‖z a - z b‖
    ‖esymmNeg (v.val.map z) (v.card - u.card) - esymmNeg ((v \ u).val.map z) (v.card - u.card) -
        ∑ j ∈ Finset.Icc 1 (v.card - u.card), (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j)‖ ≤
      (2 : ℝ) ^ (3 * v.card) * δ * H ^ (v.card - u.card - 1) := by
  intro δ
  have hδ : ∀ i ∈ u, ‖z i - z i₀‖ ≤ δ := fun i hi ↦
    (Finset.le_sup' (fun b ↦ ‖z i - z b‖) hi₀).trans
      (Finset.le_sup' (fun a ↦ u.sup' ⟨i₀, hi₀⟩ fun b ↦ ‖z a - z b‖) hi)
  exact norm_series_expansion_distinguished_le huv z hi₀ hH ((norm_nonneg _).trans (hδ i₀ hi₀)) hδ

/-- Corollary of `series_expansion_distinguished` with `∏ i ∈ v \ u, (-z i)` replacing
`esymmNeg ((v \ u).val.map z) (v.card - u.card)`. -/
theorem series_expansion_distinguished_prod {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) {H : ℝ} (hH : ∀ i ∈ v, ‖z i‖ ≤ H) :
    let δ : ℝ := u.sup' ⟨i₀, hi₀⟩ fun a ↦ u.sup' ⟨i₀, hi₀⟩ fun b ↦ ‖z a - z b‖
    ‖esymmNeg (v.val.map z) (v.card - u.card) - (∏ i ∈ v \ u, (-z i)) -
        ∑ j ∈ Finset.Icc 1 (v.card - u.card), (distinguishedCoeff u.card j : ℂ) * (-z i₀) ^ j *
            esymmNeg (v.val.map z) (v.card - u.card - j)‖ ≤
      (2 : ℝ) ^ (3 * v.card) * δ * H ^ (v.card - u.card - 1) := by
  rw [← esymmNeg_sdiff_card huv z]; exact series_expansion_distinguished huv z hi₀ hH

/-- Repaired quantitative expansion bound using the recurrence coefficients
`recCoeff v.card u.card j u.card` and the sharp exponent `v.card - u.card - 1`. -/
theorem series_expansion_highlightToRecurrence {ι : Type*} [DecidableEq ι] {v u : Finset ι}
    (huv : u ⊆ v) (z : ι → ℂ) {i₀ : ι} (hi₀ : i₀ ∈ u) {H : ℝ} (hH : ∀ i ∈ v, ‖z i‖ ≤ H) :
    let δ : ℝ := u.sup' ⟨i₀, hi₀⟩ fun a ↦ u.sup' ⟨i₀, hi₀⟩ fun b ↦ ‖z a - z b‖
    ‖esymmNeg (v.val.map z) (v.card - u.card) - esymmNeg ((v \ u).val.map z) (v.card - u.card) -
        ∑ j ∈ Finset.Icc 1 (v.card - u.card), (recCoeff v.card u.card j u.card : ℂ) *
            (-z i₀) ^ j * esymmNeg (v.val.map z) (v.card - u.card - j)‖ ≤
      (2 : ℝ) ^ (3 * v.card) * δ * H ^ (v.card - u.card - 1) := by
  dsimp only; rw [sum_recCoeff_eq_sum_distinguishedCoeff z hi₀]
  exact series_expansion_distinguished huv z hi₀ hH

/-- Counterexample refuting the exponent `H ^ (D - m)` in the recurrence-expansion error bound:
for every `C : ℝ`, taking `D = 3, m = 2`, roots `{h, -h, h}` with highlighted subset `{h, -h}`
(exact diameter `δ = 2h` and uniform root norm `‖z i‖ = h`) and sufficiently small `h > 0` yields
a residual `2h` strictly larger than `C * δ * h ^ (D - m)`. -/
theorem erratum_highlightToRecurrence_exponent (C : ℝ) :
    ∃ (D m : ℕ) (v u : Finset ℕ) (z : ℕ → ℂ) (i₀ : ℕ) (H δ : ℝ),
      v.card = D ∧ u ⊆ v ∧ u.card = m ∧ 2 ≤ m ∧ m < D ∧ i₀ ∈ u ∧
      (∀ i ∈ v, z i ≠ 0) ∧ (∀ i ∈ v, ‖z i‖ = H) ∧ 0 < H ∧
      (∀ a ∈ u, ∀ b ∈ u, ‖z a - z b‖ ≤ δ) ∧
      (∃ a ∈ u, ∃ b ∈ u, ‖z a - z b‖ = δ) ∧
      C * δ * H ^ (D - m) <
        ‖esymmNeg (v.val.map z) (D - m) - esymmNeg ((v \ u).val.map z) (D - m) -
          ∑ j ∈ Finset.Icc 1 (D - m),
            (recCoeff D m j m : ℂ) * (-z i₀) ^ j * esymmNeg (v.val.map z) (D - m - j)‖ := by
  let h : ℝ := 1 / (2 * (max C 0 + 1))
  have hh_pos : 0 < h := by have := le_max_right C 0; dsimp [h]; positivity
  let v : Finset ℕ := {0, 1, 2}; let u : Finset ℕ := {0, 1}
  let z : ℕ → ℂ := fun i ↦ if i = 1 then -(h : ℂ) else (h : ℂ)
  have hnorm_eq : ∀ i ∈ v, ‖z i‖ = h := fun i _ ↦ by
    dsimp [z]; split_ifs
    · rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
    · rw [Complex.norm_real, Real.norm_of_nonneg hh_pos.le]
  have hdiff01 : ‖z 0 - z 1‖ = 2 * h := by
    change ‖(h : ℂ) - -(h : ℂ)‖ = 2 * h
    rw [show (h : ℂ) - -(h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  refine ⟨3, 2, v, u, z, 0, h, 2 * h, by decide, by decide, by decide, by omega, by omega,
    by decide, fun i _ ↦ ?_, hnorm_eq, hh_pos, ?_, ⟨0, by decide, 1, by decide, hdiff01⟩, ?_⟩
  · have hne := Complex.ofReal_ne_zero.mpr hh_pos.ne'
    dsimp [z]; split_ifs; exacts [neg_ne_zero.mpr hne, hne]
  · intro a ha b hb
    have ha' : a = 0 ∨ a = 1 := by simpa [u] using ha
    have hb' : b = 0 ∨ b = 1 := by simpa [u] using hb
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · simp only [sub_self, norm_zero]; positivity
    · exact hdiff01.le
    · rw [norm_sub_rev]; exact hdiff01.le
    · simp only [sub_self, norm_zero]; positivity
  · have hv_sum : esymmNeg (v.val.map z) 1 = -(h : ℂ) := by
      rw [esymmNeg_one]; change -(∑ i ∈ ({0, 1, 2} : Finset ℕ), z i) = -(h : ℂ); simp [z]
    have hvu_sum : esymmNeg ((v \ u).val.map z) 1 = -(h : ℂ) := by
      rw [show v \ u = {2} by decide, esymmNeg_one]
      change -(∑ i ∈ ({2} : Finset ℕ), z i) = -(h : ℂ); simp [z]
    have hrc : recCoeff 3 2 1 (2 : ℕ) = 2 := by
      rw [recCoeff_one, show recBase 3 2 = 2 by decide]; decide
    rw [show Finset.Icc 1 (3 - 2) = {1} by decide, Finset.sum_singleton,
      show 3 - 2 = 1 by decide, Nat.sub_self, esymmNeg_zero, mul_one,
      hv_sum, hvu_sum, hrc, show z 0 = (h : ℂ) from rfl, pow_one, pow_one,
      show -(h : ℂ) - -(h : ℂ) - ((2 : ℤ) : ℂ) * -(h : ℂ) = ((2 * h : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hCh : C * h < 1 := by
      have hden : 0 < 2 * (max C 0 + 1) := by have := le_max_right C 0; positivity
      dsimp [h]; rw [mul_one_div, div_lt_one hden]; linarith [le_max_left C 0, le_max_right C 0]
    nlinarith

end SeriesExpansion

end Papers.arxiv_2204_05046

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Kronenburg, "Computation of P(n,m),
   the Number of Integer Partitions of n into Exactly m Parts", arXiv:2205.04988 (v4),
   https://arxiv.org/abs/2205.04988v4. Original paper copyright (c) 2022 M. J. Kronenburg, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements, algorithms, and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original author is implied. See
   README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2205_04988.Basic
public import Papers.arxiv_2205_04988.DistinctIdentity

/-!
# Algorithms 1 & 2, Step Counts, Crossover, and $O(n^{3/2})$ (`arXiv:2205.04988v4`, §§2, 4)

Formalization of Sections 2 (*First Algorithm for Computing $P(n,m)$*) and 4 (*Second Algorithm for
Computing $P(n,m)$*) of M. J. Kronenburg, *"Computation of $P(n,m)$, the Number of Integer
Partitions of $n$ into Exactly $m$ Parts"* (`arXiv:2205.04988v4`, 2022-06-06), under standard Lean
axioms.

## Main declarations

- **Shared DP pass (`Papers.arxiv_2205_04988`)**: `dpPassLoop`, `dpPass`, `dpPassFold`,
  `dpPass_def`,
  `dpPass_size`, `dpPass_empty`, `dpPass_eq_self_of_lt`, `dpPass_getElem!_of_lt`,
  `dpPass_getElem!_of_gt`, `dpPass_getElem!_of_le`, `dpPass_spec`, `dpPass_spec_two_le`,
  `dpPass_toList_take`, `dpPass_eq_ofFn`, `dpPass_toList_eq_ofFn`, `dpPassFold_spec`.
- **Algorithm 1 & step count $S_1(n, m)$**: `algo1Array`, `algo1Raw`, `algo1`, `algo1Array_spec`,
  `algo1Array_spec_min`, `algo1Array_eq_ofFn`, `algo1Array_toList`, `algo1Raw_eq_card_exactParts`,
  `algo1_eq_card_exactParts`, `algo1Steps`, `two_mul_algo1Steps_eq`, `algo1Steps_eq_rat`,
  `algo1Steps_eq_real`, `algo1Steps_le`, `algo1Steps_le_of_le_mul_sqrt`.
- **Algorithm 2**: `algo2Loop`, `algo2`, `algo2_eq_card_exactParts`.
- **Step count $S_2(n, m)$ & crossover $m_{\mathrm{worst}}$**: `algo2Steps`, `algo2StepApprox`,
  `algo2StepApprox_nonneg`, `algo2StepApprox_le`, `algo2Steps_le_algo2StepApprox`,
  `algo2Steps_le_mul_algo2StepApprox`, `algo2Steps_le_linear`, `mWorst`, `mWorst_nonneg`,
  `three_mul_mWorst_sq_add`, `mWorst_le_sqrt`, `mWorst_le_practicalThreshold`,
  `le_practicalThreshold_iff`, `iMax_le_mWorst_of_mWorst_le`, `iMaxNat_le_mWorst_of_mWorst_le`,
  `mWorst_lt_iMax_add_one_of_le`, `mWorst_le_iMax_add_one_of_le`, `mWorst_le_iMaxNat_add_one_of_le`,
  `algo2Steps_le_of_mWorst_le`.
- **Combined $O(n^{3/2})$ bounds & witnesses**: `combinedStepsTheoretical`,
  `combinedStepsPractical`, `worstCaseStepsTheoretical`, `worstCaseStepsPractical`,
  `combinedStepsTheoretical_le_rpow`, `combinedStepsPractical_le_rpow`,
  `combinedStepsTheoretical_isBigO`, `combinedStepsPractical_isBigO`,
  `worstCaseStepsTheoretical_isBigO`, `worstCaseStepsPractical_isBigO`, `algorithms_witnesses`.

## Source correspondence

- Section 2 (`mjk34paper.ltx`, lines 146–179):
  - Algorithm 1 (lines 158–173): `dpPassLoop`, `dpPass`, `dpPassFold`, `algo1Array`, `algo1Raw`,
    `algo1`, `algo1Array_spec`, `algo1Raw_eq_card_exactParts`, `algo1_eq_card_exactParts`.
  - `\label{s1}`, Eq. (2.1) (lines 175–178): `algo1Steps`, `two_mul_algo1Steps_eq`,
    `algo1Steps_eq_rat`, `algo1Steps_eq_real`.
- Section 4 (`mjk34paper.ltx`, lines 230–293):
  - Algorithm 2 (lines 239–263): `algo2Loop`, `algo2`, `algo2_eq_card_exactParts`.
  - `\label{s2}`, Eq. (4.1) (lines 265–270): `algo2Steps`, `algo2StepApprox`,
    `algo2Steps_le_algo2StepApprox`, `algo2Steps_le_mul_algo2StepApprox`, `algo2Steps_le_linear`.
  - Eq. (4.2) & practical threshold `2.7 * √n` (lines 271–285): `mWorst`,
    `three_mul_mWorst_sq_add`, `mWorst_le_sqrt`, `iMax_le_mWorst_of_mWorst_le`,
    `mWorst_le_iMax_add_one_of_le`, `algo1Steps_le_of_le_mul_sqrt`, `algo2Steps_le_of_mWorst_le`,
    `combinedStepsTheoretical_isBigO`, `combinedStepsPractical_isBigO`,
    `worstCaseStepsTheoretical_isBigO`, `worstCaseStepsPractical_isBigO`, `algorithms_witnesses`.

## Formalization notes

None.
-/

@[expose] public section

open scoped Asymptotics Finset

namespace Papers.arxiv_2205_04988

open Nat.Partition

/-! ### Shared Computable DP Pass (`dpPass`) and `Array` / `List` Specifications -/

private lemma getElem!_of_lt {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.size) : xs[i]! = xs[i] := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
private lemma getElem!_setIfInBounds_self_of_lt {α : Type*} [Inhabited α] (xs : Array α)
    {i : ℕ} (hi : i < xs.size) (x : α) : (xs.setIfInBounds i x)[i]! = x := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_self xs i x hi
private lemma getElem!_setIfInBounds_ne {α : Type*} [Inhabited α] (xs : Array α)
    {i j : ℕ} (hij : i ≠ j) (x : α) : (xs.setIfInBounds i x)[j]! = xs[j]! := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_ne xs i j x hij

/-- Tail-recursive inner loop updating `a[p] ← a[p] + a[p - i]` for `rem` consecutive indices
starting at `p`. -/
def dpPassLoop (i p : ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, a => a
  | rem + 1, a => dpPassLoop i (p + 1) rem (a.setIfInBounds p (a[p]! + a[p - i]!))
@[simp] theorem dpPassLoop_zero (i p : ℕ) (a : Array ℕ) : dpPassLoop i p 0 a = a := rfl
theorem dpPassLoop_succ (i p rem : ℕ) (a : Array ℕ) :
    dpPassLoop i p (rem + 1) a =
      dpPassLoop i (p + 1) rem (a.setIfInBounds p (a[p]! + a[p - i]!)) := rfl

/-- Single in-place-style dynamic-programming pass updating `a[p] ← a[p] + a[p - i]` in
increasing order for `p = i, i + 1, ..., bound`. -/
def dpPass (i bound : ℕ) (a : Array ℕ) : Array ℕ :=
  dpPassLoop i i (bound + 1 - i) a
theorem dpPass_def (i bound : ℕ) (a : Array ℕ) :
    dpPass i bound a = dpPassLoop i i (bound + 1 - i) a := rfl

private lemma dpPassLoop_size (i p rem : ℕ) (a : Array ℕ) :
    (dpPassLoop i p rem a).size = a.size := by
  induction rem generalizing p a with
  | zero => rfl
  | succ rem ih => rw [dpPassLoop_succ, ih, Array.size_setIfInBounds]
private lemma dpPassLoop_getElem!_of_lt (i p rem : ℕ) (a : Array ℕ) {q : ℕ} (hq : q < p) :
    (dpPassLoop i p rem a)[q]! = a[q]! := by
  induction rem generalizing p a with
  | zero => rfl
  | succ rem ih =>
    rw [dpPassLoop_succ, ih (p + 1) _ (by omega), getElem!_setIfInBounds_ne _ (by omega)]
private lemma dpPassLoop_getElem!_of_ge (i p rem : ℕ) (a : Array ℕ) {q : ℕ}
    (hq : p + rem ≤ q) : (dpPassLoop i p rem a)[q]! = a[q]! := by
  induction rem generalizing p a with
  | zero => rfl
  | succ rem ih =>
    rw [dpPassLoop_succ, ih (p + 1) _ (by omega), getElem!_setIfInBounds_ne _ (by omega)]
@[simp, grind =] theorem dpPass_size (i bound : ℕ) (a : Array ℕ) :
    (dpPass i bound a).size = a.size := by rw [dpPass_def, dpPassLoop_size]
@[simp] theorem dpPass_empty (i bound : ℕ) : dpPass i bound #[] = #[] := by
  apply Array.ext_getElem?; intro q; simp only [Array.getElem?_empty]
  rw [Array.getElem?_eq_none]; simp
/-- When `bound < i`, `dpPass i bound a` performs zero updates and returns `a`. -/
theorem dpPass_eq_self_of_lt {i bound : ℕ} (hbi : bound < i) (a : Array ℕ) :
    dpPass i bound a = a := by
  rw [dpPass_def, show bound + 1 - i = 0 by omega, dpPassLoop_zero]
/-- Entries at indices `p < i` are unchanged by `dpPass i bound`. -/
theorem dpPass_getElem!_of_lt {i bound p : ℕ} (hp : p < i) (a : Array ℕ) :
    (dpPass i bound a)[p]! = a[p]! := by
  rw [dpPass_def]; exact dpPassLoop_getElem!_of_lt i i (bound + 1 - i) a hp
/-- Entries at indices `bound < p` are unchanged by `dpPass i bound`. -/
theorem dpPass_getElem!_of_gt {i bound p : ℕ} (hp : bound < p) (a : Array ℕ) :
    (dpPass i bound a)[p]! = a[p]! := by
  by_cases hpi : p < i
  · exact dpPass_getElem!_of_lt hpi a
  · rw [dpPass_def]; exact dpPassLoop_getElem!_of_ge i i (bound + 1 - i) a (by omega)

private lemma dpPassLoop_getElem!_of_le (i s rem : ℕ) (a : Array ℕ) (hi : 1 ≤ i)
    (his : i ≤ s) (hsz : s + rem ≤ a.size) {p : ℕ} (hsp : s ≤ p) (hpr : p < s + rem) :
    (dpPassLoop i s rem a)[p]! = a[p]! + (dpPassLoop i s rem a)[p - i]! := by
  induction rem generalizing s a with
  | zero => omega
  | succ rem ih =>
    rw [dpPassLoop_succ]; set a' := a.setIfInBounds s (a[s]! + a[s - i]!)
    have ha'_sz : a'.size = a.size := Array.size_setIfInBounds
    rcases eq_or_lt_of_le hsp with hpeq | hlt
    · subst p; rw [dpPassLoop_getElem!_of_lt i (s + 1) rem a' (by omega),
        dpPassLoop_getElem!_of_lt i (s + 1) rem a' (by omega),
        getElem!_setIfInBounds_self_of_lt a (by omega), getElem!_setIfInBounds_ne a (by omega)]
    · have ihs := ih (s + 1) a' (by omega) (by rw [ha'_sz]; omega) (by omega) (by omega)
      rw [getElem!_setIfInBounds_ne a (by omega)] at ihs; exact ihs

/-- Recurrence relation satisfied by `dpPass i bound a` for `1 ≤ i`, `i ≤ p ≤ bound`, and
`bound < a.size`: `(dpPass i bound a)[p]! = a[p]! + (dpPass i bound a)[p - i]!`. -/
theorem dpPass_getElem!_of_le {i bound p : ℕ} {a : Array ℕ} (hi : 1 ≤ i) (hip : i ≤ p)
    (hpb : p ≤ bound) (hbound : bound < a.size) :
    (dpPass i bound a)[p]! = a[p]! + (dpPass i bound a)[p - i]! := by
  rw [dpPass_def]
  exact dpPassLoop_getElem!_of_le i i (bound + 1 - i) a hi le_rfl (by omega) hip (by omega)

private lemma card_exactParts_add_eq_pred {p i : ℕ} (hi : 1 ≤ i) (hpi : p < i) :
    #(exactParts (p + i) i) = #(exactParts (p + (i - 1)) (i - 1)) := by
  rcases eq_or_lt_of_le hi with rfl | _
  · have hp0 : p = 0 := by omega
    subst hp0; simp
  · rw [card_exactParts_eq_add (by omega) hi, show p + i - i = p by omega,
      show p + i - 1 = p + (i - 1) by omega, card_exactParts_eq_zero_of_lt hpi, zero_add]

/-- Core recurrence invariant for `dpPass`: if `1 ≤ i`, `bound < a.size`, and
`∀ p ≤ bound, a[p]! = #(exactParts (p + (i - 1)) (i - 1))`, then after `dpPass i bound a`,
`∀ p ≤ bound, (dpPass i bound a)[p]! = #(exactParts (p + i) i)`. -/
theorem dpPass_spec {i bound : ℕ} {a : Array ℕ} (hi : 1 ≤ i) (hbound : bound < a.size)
    (ha : ∀ p ≤ bound, a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    ∀ p ≤ bound, (dpPass i bound a)[p]! = #(exactParts (p + i) i) := by
  intro p hp; induction p using Nat.strongRecOn with
  | ind p ih =>
    by_cases hpi : p < i
    · rw [dpPass_getElem!_of_lt hpi, ha p hp, card_exactParts_add_eq_pred hi hpi]
    · have hip : i ≤ p := not_lt.mp hpi
      rw [dpPass_getElem!_of_le hi hip hp hbound, ha p hp, ih (p - i) (by omega) (by omega),
        show p - i + i = p by omega, show p + (i - 1) = p + i - 1 by omega, add_comm,
        card_exactParts_add_eq p hi]
/-- Variant of `dpPass_spec` for `2 ≤ i` written with `p + i - 1`. -/
theorem dpPass_spec_two_le {i bound : ℕ} {a : Array ℕ} (hi : 2 ≤ i) (hbound : bound < a.size)
    (ha : ∀ p ≤ bound, a[p]! = #(exactParts (p + i - 1) (i - 1))) :
    ∀ p ≤ bound, (dpPass i bound a)[p]! = #(exactParts (p + i) i) := by
  refine dpPass_spec (by omega) hbound fun p hp ↦ ?_
  rw [show p + (i - 1) = p + i - 1 by omega]; exact ha p hp
/-- List prefix specification for `dpPass i bound a` over `0 .. bound`. -/
theorem dpPass_toList_take {i bound : ℕ} {a : Array ℕ} (hi : 1 ≤ i) (hbound : bound < a.size)
    (ha : ∀ p ≤ bound, a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    (dpPass i bound a).toList.take (bound + 1) =
      List.ofFn fun p : Fin (bound + 1) ↦ #(exactParts (p.1 + i) i) := by
  have hspec := dpPass_spec hi hbound ha
  have hlen : ((dpPass i bound a).toList.take (bound + 1)).length = bound + 1 := by
    rw [List.length_take, Array.length_toList, dpPass_size]; omega
  refine List.ext_getElem (by simp [hlen]) fun p hp1 hp2 ↦ ?_
  have hp_lt : p < bound + 1 := by simpa using hp2
  have hp_sz : p < (dpPass i bound a).size := by rw [dpPass_size]; omega
  rw [List.getElem_take, List.getElem_ofFn, Array.getElem_toList, ← getElem!_of_lt _ hp_sz,
    hspec p (Nat.lt_succ_iff.mp hp_lt)]
/-- Exact `Array.ofFn` specification for `dpPass i bound a` when `a.size = bound + 1`. -/
theorem dpPass_eq_ofFn {i bound : ℕ} {a : Array ℕ} (hi : 1 ≤ i) (hsize : a.size = bound + 1)
    (ha : ∀ p ≤ bound, a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    dpPass i bound a = Array.ofFn fun p : Fin (bound + 1) ↦ #(exactParts (p.1 + i) i) := by
  have hspec := dpPass_spec hi (by omega : bound < a.size) ha
  refine Array.ext (by simp [hsize]) fun p hp1 _ ↦ ?_
  have hp_lt : p < bound + 1 := by simpa [hsize] using hp1
  rw [Array.getElem_ofFn, ← getElem!_of_lt _ hp1, hspec p (Nat.lt_succ_iff.mp hp_lt)]
/-- Exact `List.ofFn` specification for `(dpPass i bound a).toList` when `a.size = bound + 1`. -/
theorem dpPass_toList_eq_ofFn {i bound : ℕ} {a : Array ℕ} (hi : 1 ≤ i)
    (hsize : a.size = bound + 1)
    (ha : ∀ p ≤ bound, a[p]! = #(exactParts (p + (i - 1)) (i - 1))) :
    (dpPass i bound a).toList =
      List.ofFn fun p : Fin (bound + 1) ↦ #(exactParts (p.1 + i) i) := by
  rw [dpPass_eq_ofFn hi hsize ha, Array.toList_ofFn]
/-- Multi-step tail-recursive iteration applying `dpPass i (b i)` for
`i = s, ..., s + count - 1`. -/
def dpPassFold (s : ℕ) (b : ℕ → ℕ) : ℕ → Array ℕ → Array ℕ
  | 0, a => a
  | count + 1, a => dpPassFold (s + 1) b count (dpPass s (b s) a)
@[simp] theorem dpPassFold_zero (s : ℕ) (b : ℕ → ℕ) (a : Array ℕ) :
    dpPassFold s b 0 a = a := rfl
theorem dpPassFold_succ (s : ℕ) (b : ℕ → ℕ) (count : ℕ) (a : Array ℕ) :
    dpPassFold s b (count + 1) a = dpPassFold (s + 1) b count (dpPass s (b s) a) := rfl
@[simp, grind =] theorem dpPassFold_size (s : ℕ) (b : ℕ → ℕ) (count : ℕ) (a : Array ℕ) :
    (dpPassFold s b count a).size = a.size := by
  induction count generalizing s a with
  | zero => rfl
  | succ count ih => rw [dpPassFold_succ, ih, dpPass_size]

/-- Multi-step invariant for `dpPassFold s b count a` starting from `1 ≤ s` with any
nonincreasing bound `b` (`b i ≤ b (i - 1)` for `s ≤ i < s + count`) and initial invariant
`∀ p ≤ b (s - 1), a[p]! = #(exactParts (p + (s - 1)) (s - 1))`. -/
theorem dpPassFold_spec (s count : ℕ) (b : ℕ → ℕ) (a : Array ℕ) (hs : 1 ≤ s)
    (hb_anti : ∀ k, k < count → b (s + k) ≤ b (s + k - 1))
    (hb_sz : b (s - 1) < a.size)
    (ha : ∀ p ≤ b (s - 1), a[p]! = #(exactParts (p + (s - 1)) (s - 1))) :
    let res := dpPassFold s b count a
    res.size = a.size ∧
      ∀ p ≤ b (s + count - 1), res[p]! = #(exactParts (p + (s + count - 1)) (s + count - 1)) := by
  induction count generalizing s a with
  | zero => refine ⟨rfl, fun p hp ↦ by rw [Nat.add_zero]; exact ha p hp⟩
  | succ count ih =>
    have hb0 : b s ≤ b (s - 1) := by simpa using hb_anti 0 (Nat.zero_lt_succ count)
    have hdp := dpPass_spec hs (lt_of_le_of_lt hb0 hb_sz) fun p hp ↦ ha p (hp.trans hb0)
    have hb_rec : ∀ k < count, b (s + 1 + k) ≤ b (s + 1 + k - 1) := fun k hk ↦ by
      rw [show s + 1 + k = s + (k + 1) by omega, show s + (k + 1) - 1 = s + k by omega]
      simpa [show s + (k + 1) - 1 = s + k by omega] using hb_anti (k + 1) (by omega)
    have hnext := ih (s + 1) (dpPass s (b s) a) (by omega) hb_rec
      (by simpa [dpPass_size] using lt_of_le_of_lt hb0 hb_sz) (fun p hp ↦ by simpa using hdp p hp)
    dsimp only at hnext ⊢
    rw [dpPassFold_succ]; rw [dpPass_size, show s + 1 + count - 1 = s + count by omega] at hnext
    rw [show s + (count + 1) - 1 = s + count by omega]; exact hnext

/-! ### Algorithm 1 and Step Count $S_1(n, m)$ (Section 2) -/

/-- Dynamic-programming array computed by Algorithm 1 for `(n, m)`, initializing
`Array.replicate (n - m + 1) 1` and applying `dpPass i (n - m)` for `i = 2 .. min m (n - m)`. -/
def algo1Array (n m : ℕ) : Array ℕ :=
  dpPassFold 2 (fun _ ↦ n - m) (min m (n - m) - 1) (Array.replicate (n - m + 1) 1)
theorem algo1Array_def (n m : ℕ) :
    algo1Array n m =
      dpPassFold 2 (fun _ ↦ n - m) (min m (n - m) - 1) (Array.replicate (n - m + 1) 1) := rfl
@[simp, grind =] theorem algo1Array_size (n m : ℕ) :
    (algo1Array n m).size = n - m + 1 := by
  rw [algo1Array_def, dpPassFold_size, Array.size_replicate]

private lemma card_exactParts_add_eq_of_lt {p a b : ℕ} (hab : a ≤ b)
    (hpa : p ≤ a) : #(exactParts (p + b) b) = #(exactParts (p + a) a) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show a + (d + 1) = a + d + 1 by omega,
      card_exactParts_add_eq_pred (by omega) (by omega), show a + d + 1 - 1 = a + d by omega]
    exact ih (by omega)

/-- For `1 ≤ m` and `p ≤ n - m`, `(algo1Array n m)[p]! = #(exactParts (p + min m (n - m))
(min m (n - m)))`. -/
theorem algo1Array_spec_min {n m : ℕ} (hm : 1 ≤ m) {p : ℕ} (hp : p ≤ n - m) :
    (algo1Array n m)[p]! = #(exactParts (p + min m (n - m)) (min m (n - m))) := by
  have hfold := (dpPassFold_spec 2 (min m (n - m) - 1) (fun _ ↦ n - m)
    (Array.replicate (n - m + 1) 1) (by omega) (fun _ _ ↦ le_rfl) (by simp) fun q hq ↦ by
      have hq' : q < (Array.replicate (n - m + 1) 1).size := by simp; omega
      rw [getElem!_of_lt _ hq', Array.getElem_replicate, card_exactParts_one]; simp).2 p hp
  rw [← algo1Array_def] at hfold
  rcases eq_or_lt_of_le (Nat.zero_le (min m (n - m))) with h0 | _
  · have hnm : n - m = 0 := by omega
    have hp0 : p = 0 := by omega
    subst hp0; rw [hfold, ← h0]; simp
  · rwa [show 2 + (min m (n - m) - 1) - 1 = min m (n - m) by omega] at hfold

/-- Specification of Algorithm 1's output array: for `1 ≤ m` and `p ≤ n - m`,
`(algo1Array n m)[p]! = #(exactParts (p + m) m)`. -/
theorem algo1Array_spec {n m : ℕ} (hm : 1 ≤ m) {p : ℕ} (hp : p ≤ n - m) :
    (algo1Array n m)[p]! = #(exactParts (p + m) m) := by
  rw [algo1Array_spec_min hm hp]
  rcases le_or_gt m (n - m) with hle | hlt
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right hlt.le, (card_exactParts_add_eq_of_lt hlt.le hp).symm]
/-- `Array.ofFn` specification for `algo1Array n m` when `1 ≤ m`. -/
theorem algo1Array_eq_ofFn {n m : ℕ} (hm : 1 ≤ m) :
    algo1Array n m = Array.ofFn fun p : Fin (n - m + 1) ↦ #(exactParts (p.1 + m) m) := by
  refine Array.ext (by simp) fun p hp1 _ ↦ ?_
  have hp_lt : p < n - m + 1 := by simpa using hp1
  rw [Array.getElem_ofFn, ← getElem!_of_lt _ hp1, algo1Array_spec hm (Nat.lt_succ_iff.mp hp_lt)]
/-- List specification for `(algo1Array n m).toList` when `1 ≤ m`, producing
`P(m, m), P(m + 1, m), ..., P(n, m)` when `m ≤ n`. -/
theorem algo1Array_toList {n m : ℕ} (hm : 1 ≤ m) :
    (algo1Array n m).toList =
      List.ofFn fun p : Fin (n - m + 1) ↦ #(exactParts (p.1 + m) m) := by
  rw [algo1Array_eq_ofFn hm, Array.toList_ofFn]
/-- Core return value `(algo1Array n m)[n - m]!` of Algorithm 1. -/
def algo1Raw (n m : ℕ) : ℕ := (algo1Array n m)[n - m]!
theorem algo1Raw_def (n m : ℕ) : algo1Raw n m = (algo1Array n m)[n - m]! := rfl
/-- Correctness of `algo1Raw`: for `1 ≤ m ≤ n`, `algo1Raw n m = #(exactParts n m)`. -/
theorem algo1Raw_eq_card_exactParts {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    algo1Raw n m = #(exactParts n m) := by
  rw [algo1Raw_def, algo1Array_spec hm le_rfl, Nat.sub_add_cancel hmn]
/-- Full guarded Algorithm 1 for computing `P(n, m)` across all `(n, m) : ℕ × ℕ`. -/
def algo1 (n m : ℕ) : ℕ :=
  if n = 0 ∧ m = 0 then 1 else if m = 0 ∨ n < m then 0 else algo1Raw n m
theorem algo1_def (n m : ℕ) :
    algo1 n m =
      if n = 0 ∧ m = 0 then 1 else if m = 0 ∨ n < m then 0 else algo1Raw n m := rfl
@[simp, grind =] theorem algo1_zero_zero : algo1 0 0 = 1 := rfl
@[simp] theorem algo1_zero_right {n : ℕ} (hn : n ≠ 0) : algo1 n 0 = 0 := by
  simp [algo1_def, hn]
/-- When `n < m`, `algo1 n m = 0`. -/
theorem algo1_of_lt {n m : ℕ} (hnm : n < m) : algo1 n m = 0 := by
  simp only [algo1_def]; split_ifs with h1 h2
  · omega
  · rfl
  · exact absurd (Or.inr hnm) h2
/-- Correctness of `algo1` for all `n, m : ℕ`: `algo1 n m = #(exactParts n m)`. -/
theorem algo1_eq_card_exactParts (n m : ℕ) : algo1 n m = #(exactParts n m) := by
  rw [algo1_def]; split_ifs with h1 h2
  · rcases h1 with ⟨rfl, rfl⟩; simp
  · rcases h2 with rfl | hnm
    · rw [card_exactParts_zero_right]; split_ifs with hn
      · exact absurd ⟨hn, rfl⟩ h1
      · rfl
    · rw [card_exactParts_eq_zero_of_lt hnm]
  · push Not at h2; exact algo1Raw_eq_card_exactParts (Nat.pos_of_ne_zero h2.1) h2.2
/-- Exact step count `S₁(n, m) = ∑_{i=2}^{min(m, n - m)} (n - m + 1 - i)` of Algorithm 1
(excluding array initialization). -/
def algo1Steps (n m : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 2 (min m (n - m)), (n - m + 1 - i)
theorem algo1Steps_def (n m : ℕ) :
    algo1Steps n m = ∑ i ∈ Finset.Icc 2 (min m (n - m)), (n - m + 1 - i) := rfl
@[simp, grind =] theorem algo1Steps_zero_left (m : ℕ) : algo1Steps 0 m = 0 := by
  simp [algo1Steps_def]
@[simp, grind =] theorem algo1Steps_zero_right (n : ℕ) : algo1Steps n 0 = 0 := by
  simp [algo1Steps_def]
@[simp] theorem algo1Steps_self (n : ℕ) : algo1Steps n n = 0 := by simp [algo1Steps_def]

private lemma two_mul_sum_Icc_sub (M R : ℕ) (hMR : M ≤ R) :
    2 * ∑ i ∈ Finset.Icc 2 M, (R + 1 - i) = (M - 1) * (2 * R - M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rcases M with _ | M
    · simp
    · rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ M + 2), mul_add, ih (by omega)]
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMR
      rw [show M + 1 - 1 = M by omega, show 2 * (M + 2 + d) - (M + 1) = M + 3 + 2 * d by omega,
        show M + 2 + d + 1 - (M + 2) = d + 1 by omega, show M + 2 - 1 = M + 1 by omega,
        show 2 * (M + 2 + d) - (M + 2) = M + 2 + 2 * d by omega]; ring

/-- Doubled natural-number identity for Algorithm 1's step count:
`2 * algo1Steps n m = (min m (n - m) - 1) * (2 * (n - m) - min m (n - m))`. -/
theorem two_mul_algo1Steps_eq (n m : ℕ) :
    2 * algo1Steps n m = (min m (n - m) - 1) * (2 * (n - m) - min m (n - m)) := by
  rw [algo1Steps_def]; exact two_mul_sum_Icc_sub (min m (n - m)) (n - m) (min_le_right _ _)

/-- Closed-form step count `S₁(n, m)` over `ℚ` for `1 ≤ m ≤ n`:
`algo1Steps n m = (min m (n - m) - 1) * (2 * (n - m) - min m (n - m)) / 2`. -/
theorem algo1Steps_eq_rat {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (algo1Steps n m : ℚ) =
      (((min m (n - m) : ℕ) : ℚ) - 1) *
        (2 * ((n : ℚ) - m) - ((min m (n - m) : ℕ) : ℚ)) / 2 := by
  have h2 := congrArg (Nat.cast : ℕ → ℚ) (two_mul_algo1Steps_eq n m); rw [← Nat.cast_sub hmn]
  rcases eq_or_lt_of_le hmn with rfl | _
  · simp only [Nat.sub_self, min_zero, Nat.cast_zero, mul_zero, sub_self] at h2 ⊢
    push_cast at h2; rw [show (algo1Steps m m : ℚ) = 0 by linarith]; norm_num
  · have hM1 : 1 ≤ min m (n - m) := le_min hm (by omega)
    have hMR : min m (n - m) ≤ 2 * (n - m) := by have := min_le_right m (n - m); omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hM1, Nat.cast_sub hMR, Nat.cast_mul,
      Nat.cast_ofNat, Nat.cast_one] at h2; linarith

/-- Closed-form step count `S₁(n, m)` over `ℝ` for `1 ≤ m ≤ n`. -/
theorem algo1Steps_eq_real {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    (algo1Steps n m : ℝ) =
      (((min m (n - m) : ℕ) : ℝ) - 1) *
        (2 * ((n : ℝ) - m) - ((min m (n - m) : ℕ) : ℝ)) / 2 := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (algo1Steps_eq_rat hm hmn); push_cast at hq ⊢; exact hq
/-- Quadratic upper bound `algo1Steps n m ≤ min m (n - m) * (n - m)`. -/
theorem algo1Steps_le (n m : ℕ) : algo1Steps n m ≤ min m (n - m) * (n - m) := by
  have h2 := two_mul_algo1Steps_eq n m
  have hmul : (min m (n - m) - 1) * (2 * (n - m) - min m (n - m)) ≤
      min m (n - m) * (2 * (n - m)) := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  rw [← mul_assoc, mul_comm (min m (n - m)) 2, mul_assoc] at hmul; omega
private lemma rpow_three_halves_eq (n : ℕ) : (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rw [Real.rpow_div_two_eq_sqrt 3 (Nat.cast_nonneg n),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ,
    Real.sq_sqrt (Nat.cast_nonneg n)]
/-- Sub-cubic step bound for Algorithm 1 when `m ≤ c * √n`:
`(algo1Steps n m : ℝ) ≤ c * n ^ (3 / 2 : ℝ)`. -/
theorem algo1Steps_le_of_le_mul_sqrt {n m : ℕ} {c : ℝ} (hm : (m : ℝ) ≤ c * Real.sqrt n) :
    (algo1Steps n m : ℝ) ≤ c * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have h1 : (algo1Steps n m : ℝ) ≤ ((min m (n - m) : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := by
    exact_mod_cast algo1Steps_le n m
  have h2 : ((min m (n - m) : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast min_le_left m (n - m)
  have h3 : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
  calc (algo1Steps n m : ℝ)
      ≤ ((min m (n - m) : ℕ) : ℝ) * ((n - m : ℕ) : ℝ) := h1
    _ ≤ (m : ℝ) * (n : ℝ) := mul_le_mul h2 h3 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    _ ≤ (c * Real.sqrt n) * (n : ℝ) := mul_le_mul_of_nonneg_right hm (Nat.cast_nonneg n)
    _ = c * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_eq]; ring

/-! ### Algorithm 2 (Section 4) -/

/-- Bounded tail-recursive loop helper for Algorithm 2, updating `a` via `dpPass i (kMax - kMin)`
and accumulating `(-1)^i * ∑_{k=kMin}^{kMax} a[k - kMin]! * P(kMax - k)` while
`i * (i + 1) / 2 ≤ n - m * (i + 1)`. -/
def algo2Loop (P : ℕ → ℕ) (n m i : ℕ) : ℕ → Array ℕ → ℤ → ℤ
  | 0, _, x => x
  | fuel + 1, a, x =>
    let kMin := i * (i + 1) / 2
    let kMax := n - m * (i + 1)
    if kMin ≤ kMax then
      let a' := dpPass i (kMax - kMin) a
      let term : ℤ := (-1 : ℤ) ^ i *
        ∑ k ∈ Finset.Icc kMin kMax, (a'[k - kMin]! : ℤ) * (P (kMax - k) : ℤ)
      algo2Loop P n m (i + 1) fuel a' (x + term)
    else x
@[simp] theorem algo2Loop_zero (P : ℕ → ℕ) (n m i : ℕ) (a : Array ℕ) (x : ℤ) :
    algo2Loop P n m i 0 a x = x := rfl
theorem algo2Loop_succ (P : ℕ → ℕ) (n m i fuel : ℕ) (a : Array ℕ) (x : ℤ) :
    algo2Loop P n m i (fuel + 1) a x =
      let kMin := i * (i + 1) / 2
      let kMax := n - m * (i + 1)
      if kMin ≤ kMax then
        let a' := dpPass i (kMax - kMin) a
        let term : ℤ := (-1 : ℤ) ^ i *
          ∑ k ∈ Finset.Icc kMin kMax, (a'[k - kMin]! : ℤ) * (P (kMax - k) : ℤ)
        algo2Loop P n m (i + 1) fuel a' (x + term)
      else x := rfl

/-- Algorithm 2 for computing `P(n, m)` using cached values `P(0)..P(n - m)` of `P`. -/
def algo2 (P : ℕ → ℕ) (n m : ℕ) : ℤ :=
  let a := Array.replicate (n - m + 1) 1
  let x : ℤ := (P (n - m) : ℤ) - ∑ k ∈ Finset.Icc 1 (n - 2 * m), (P (n - 2 * m - k) : ℤ)
  algo2Loop P n m 2 n a x
theorem algo2_def (P : ℕ → ℕ) (n m : ℕ) :
    algo2 P n m =
      algo2Loop P n m 2 n (Array.replicate (n - m + 1) 1)
        ((P (n - m) : ℤ) - ∑ k ∈ Finset.Icc 1 (n - 2 * m), (P (n - 2 * m - k) : ℤ)) := rfl
private lemma tri_pred_add_self (i : ℕ) : i * (i - 1) / 2 + i = i * (i + 1) / 2 := by
  rcases i with _ | i
  · rfl
  · have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (i + 1)))
    have h3 : (i + 1) * (i + 1 + 1) = i * (i + 1) + 2 * (i + 1) := by ring
    rw [Nat.add_sub_cancel, Nat.mul_comm (i + 1) i]; omega
private lemma algo2_bound_anti (n m i : ℕ) :
    (n - m * (i + 2)) - (i + 1) * (i + 2) / 2 ≤ (n - m * (i + 1)) - i * (i + 1) / 2 := by
  have htri : i * (i + 1) / 2 ≤ (i + 1) * (i + 2) / 2 := by
    have h := tri_pred_add_self (i + 1)
    rw [Nat.add_sub_cancel, Nat.mul_comm (i + 1) i, show i + 1 + 1 = i + 2 by rfl] at h
    omega
  have hm : m * (i + 1) ≤ m * (i + 2) := Nat.mul_le_mul_left m (by omega)
  omega

private lemma sum_Icc_eq_add_sum_Icc_succ {α : Type*} [AddCommMonoid α] {a b : ℕ}
    (hab : a ≤ b) (f : ℕ → α) :
    ∑ i ∈ Finset.Icc a b, f i = f a + ∑ i ∈ Finset.Icc (a + 1) b, f i := by
  rw [← Finset.add_sum_erase _ f (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)]
  congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [Finset.mem_erase, Finset.mem_Icc]; omega

private lemma algo2Loop_invariant {P : ℕ → ℕ} {n m : ℕ} (hmn : m ≤ n)
    (hP : ∀ k ≤ n - m, P k = Fintype.card k.Partition)
    (fuel i : ℕ) (hi2 : 2 ≤ i) (hfuel : iMaxNat n m + 1 ≤ i + fuel)
    (a : Array ℕ) (hsize : a.size = n - m + 1)
    (ha : ∀ p ≤ n - m * (i + 1) - i * (i + 1) / 2, a[p]! = #(exactParts (p + (i - 1)) (i - 1)))
    (x : ℤ) :
    algo2Loop P n m i fuel a x = x +
      ∑ j ∈ Finset.Icc i (iMaxNat n m), (-1 : ℤ) ^ j *
        ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (n - m * (j + 1)),
          (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
            (Fintype.card (n - k - m * (j + 1)).Partition : ℤ) := by
  induction fuel generalizing i a x with
  | zero =>
    have hgt : iMaxNat n m < i := by omega
    rw [algo2Loop_zero, Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  | succ fuel ih =>
    rw [algo2Loop_succ]; dsimp only; split_ifs with hle
    · have hiI : i ≤ iMaxNat n m := (le_iMaxNat_iff hmn).mpr hle
      set kMin := i * (i + 1) / 2; set kMax := n - m * (i + 1)
      have hkMax_le : kMax ≤ n - m :=
        Nat.sub_le_sub_left (Nat.le_mul_of_pos_right m (by omega)) n
      have hbound : kMax - kMin < a.size := by rw [hsize]; omega
      have hdp := dpPass_spec (by omega : 1 ≤ i) hbound ha
      set a' := dpPass i (kMax - kMin) a
      have ha'_size : a'.size = n - m + 1 := by simp [a', hsize]
      have ha'_next : ∀ p ≤ n - m * (i + 2) - (i + 1) * (i + 2) / 2,
          a'[p]! = #(exactParts (p + (i + 1 - 1)) (i + 1 - 1)) := fun p hp ↦ by
        rw [Nat.add_sub_cancel]; exact hdp p (hp.trans (algo2_bound_anti n m i))
      have hterm : (-1 : ℤ) ^ i *
            ∑ k ∈ Finset.Icc kMin kMax, (a'[k - kMin]! : ℤ) * (P (kMax - k) : ℤ) =
          (-1 : ℤ) ^ i * ∑ k ∈ Finset.Icc kMin kMax,
            (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
              (Fintype.card (n - k - m * (i + 1)).Partition : ℤ) := by
        congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_; rw [Finset.mem_Icc] at hk
        have h1 : a'[k - kMin]! = #(exactParts (k - i * (i - 1) / 2) i) := by
          rw [hdp (k - kMin) (Nat.sub_le_sub_right hk.2 kMin)]
          have hadd := tri_pred_add_self i
          have hsub : k - kMin + i = k - i * (i - 1) / 2 := by
            change k - i * (i + 1) / 2 + i = k - i * (i - 1) / 2
            have hk_ge : i * (i + 1) / 2 ≤ k := hk.1; omega
          rw [hsub]
        have hk_eq : kMax - k = n - k - m * (i + 1) := by dsimp only [kMax]; rw [Nat.sub_right_comm]
        rw [h1, hP (kMax - k) (le_trans (Nat.sub_le _ _) hkMax_le), hk_eq]
      rw [hterm, ih (i + 1) (by omega) (by omega) a' ha'_size ha'_next,
        sum_Icc_eq_add_sum_Icc_succ hiI]; ring
    · have hgt : iMaxNat n m < i := by
        by_contra hle'; exact hle ((le_iMaxNat_iff hmn).mp (not_lt.mp hle'))
      rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]

/-- Correctness of Algorithm 2: for `1 ≤ m ≤ n`, if `P k = Fintype.card k.Partition` for all
`k ≤ n - m`, then `algo2 P n m = (#(exactParts n m) : ℤ)`. -/
theorem algo2_eq_card_exactParts {P : ℕ → ℕ} {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n)
    (hP : ∀ k ≤ n - m, P k = Fintype.card k.Partition) :
    algo2 P n m = (#(exactParts n m) : ℤ) := by
  rw [algo2_def]
  have ha0 : ∀ p ≤ n - m * (2 + 1) - 2 * (2 + 1) / 2,
      (Array.replicate (n - m + 1) 1)[p]! = #(exactParts (p + (2 - 1)) (2 - 1)) := fun p hp ↦ by
    have hm3 : m ≤ m * 3 := Nat.le_mul_of_pos_right m (by omega)
    have hp_lt : p < (Array.replicate (n - m + 1) 1).size := by simp; omega
    rw [getElem!_of_lt _ hp_lt, Array.getElem_replicate, card_exactParts_one]; simp
  have hloop := algo2Loop_invariant hmn hP n 2 le_rfl
    (by have := iMaxNat_le n m; omega) (Array.replicate (n - m + 1) 1) (by simp) ha0
    ((P (n - m) : ℤ) - ∑ k ∈ Finset.Icc 1 (n - 2 * m), (P (n - 2 * m - k) : ℤ))
  rw [hloop, hP (n - m) le_rfl]
  have hsum1 : ∑ k ∈ Finset.Icc 1 (n - 2 * m), (P (n - 2 * m - k) : ℤ) =
      ∑ k ∈ Finset.Icc 1 (n - 2 * m), (Fintype.card (n - 2 * m - k).Partition : ℤ) :=
    Finset.sum_congr rfl fun k hk ↦ by rw [hP (n - 2 * m - k) (by omega)]
  rw [hsum1, card_exactParts_eq_card_partition_add_sum_iMaxNat hmn]
  rcases eq_or_lt_of_le (Nat.zero_le (iMaxNat n m)) with h0 | hpos
  · have hn2m : n - 2 * m = 0 := by
      by_contra hne; have h1 : 1 ≤ iMaxNat n m := (le_iMaxNat_iff hmn).mpr (by simp; omega); omega
    rw [← h0, hn2m, Finset.Icc_eq_empty (by omega), Finset.Icc_eq_empty (by omega),
      Finset.sum_empty, Finset.sum_empty, sub_zero, add_zero]
  · rw [sum_Icc_eq_add_sum_Icc_succ hpos]
    have hi1 : (-1 : ℤ) ^ 1 * ∑ k ∈ Finset.Icc (1 * (1 + 1) / 2) (n - m * (1 + 1)),
          (#(exactParts (k - 1 * (1 - 1) / 2) 1) : ℤ) *
            (Fintype.card (n - k - m * (1 + 1)).Partition : ℤ) =
        -∑ k ∈ Finset.Icc 1 (n - 2 * m), (Fintype.card (n - 2 * m - k).Partition : ℤ) := by
      rw [show 1 * (1 + 1) / 2 = 1 by rfl, show m * (1 + 1) = 2 * m by ring, pow_one, neg_one_mul]
      congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      rw [show k - 1 * (1 - 1) / 2 = k by simp, card_exactParts_one]
      simp [show k ≠ 0 by omega, Nat.sub_right_comm]
    rw [hi1]; ring

/-! ### Step Count $S_2(n, m)$ and Crossover $m_{\mathrm{worst}}$ (Section 4) -/

private lemma iMaxNat_zero_left (m : ℕ) : iMaxNat 0 m = 0 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simpa using iMaxNat_le 0 0
  · exact iMaxNat_eq_zero_of_lt hm

/-- Exact number of inner loop updates executed by Algorithm 2 (excluding cached `P` computation):
`(n - m + 1)` initialization updates, `(n - 2m)` updates in the `i = 1` loop, plus both inner
loops for `2 ≤ i ≤ iMaxNat n m`. -/
noncomputable def algo2Steps (n m : ℕ) : ℕ :=
  (n - m + 1) + (n - 2 * m) +
    ∑ i ∈ Finset.Icc 2 (iMaxNat n m),
      let kMin := i * (i + 1) / 2
      let kMax := n - m * (i + 1)
      ((kMax - kMin + 1 - i) + (kMax - kMin + 1))
theorem algo2Steps_def (n m : ℕ) :
    algo2Steps n m =
      (n - m + 1) + (n - 2 * m) +
        ∑ i ∈ Finset.Icc 2 (iMaxNat n m),
          ((n - m * (i + 1) - i * (i + 1) / 2 + 1 - i) +
           (n - m * (i + 1) - i * (i + 1) / 2 + 1)) := rfl
@[simp, grind =] theorem algo2Steps_zero_left (m : ℕ) : algo2Steps 0 m = 1 := by
  rw [algo2Steps_def, iMaxNat_zero_left]; simp
/-- When `n < m`, `algo2Steps n m = 1`. -/
theorem algo2Steps_of_lt {n m : ℕ} (hnm : n < m) : algo2Steps n m = 1 := by
  rw [algo2Steps_def, iMaxNat_eq_zero_of_lt hnm]
  simp [show n - m = 0 by omega, show n - 2 * m = 0 by omega]

/-- Paper's Eq. (4.1) asymptotic approximation
`S₂(n, m) ≃ (1 / 2) * iMaxNat n m * (2 * (n - m) - iMaxNat n m)`. -/
noncomputable def algo2StepApprox (n m : ℕ) : ℝ :=
  (iMaxNat n m : ℝ) * (2 * ((n : ℝ) - m) - iMaxNat n m) / 2
theorem algo2StepApprox_def (n m : ℕ) :
    algo2StepApprox n m = (iMaxNat n m : ℝ) * (2 * ((n : ℝ) - m) - iMaxNat n m) / 2 := rfl
@[simp, grind =] theorem algo2StepApprox_zero_left (m : ℕ) : algo2StepApprox 0 m = 0 := by
  rw [algo2StepApprox_def, iMaxNat_zero_left]; simp
/-- When `n < m`, `algo2StepApprox n m = 0`. -/
theorem algo2StepApprox_of_lt {n m : ℕ} (hnm : n < m) : algo2StepApprox n m = 0 := by
  rw [algo2StepApprox_def, iMaxNat_eq_zero_of_lt hnm]; simp

private lemma iMaxNat_le_sub {n m : ℕ} (hmn : m ≤ n) : iMaxNat n m ≤ n - m := by
  rcases eq_or_lt_of_le (Nat.zero_le (iMaxNat n m)) with h0 | hpos
  · rw [← h0]; exact Nat.zero_le _
  · have htri := (le_iMaxNat_iff hmn).mp le_rfl
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (iMaxNat n m)))
    have hle1 : iMaxNat n m ≤ iMaxNat n m * (iMaxNat n m + 1) / 2 := by nlinarith
    have hle2 : m ≤ m * (iMaxNat n m + 1) := Nat.le_mul_of_pos_right m (by omega); omega

/-- When `m ≤ n`, `algo2StepApprox n m` is nonnegative. -/
theorem algo2StepApprox_nonneg {n m : ℕ} (hmn : m ≤ n) : 0 ≤ algo2StepApprox n m := by
  rw [algo2StepApprox_def]
  have h1 : (iMaxNat n m : ℝ) ≤ (n : ℝ) - m := by
    rw [← Nat.cast_sub hmn]; exact_mod_cast iMaxNat_le_sub hmn
  have h2 : (0 : ℝ) ≤ (n : ℝ) - m := by rw [← Nat.cast_sub hmn]; exact Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ 2 * ((n : ℝ) - m) - iMaxNat n m := by linarith
  positivity

/-- Upper bound `algo2StepApprox n m ≤ iMaxNat n m * (n - m)`. -/
theorem algo2StepApprox_le (n m : ℕ) :
    algo2StepApprox n m ≤ (iMaxNat n m : ℝ) * ((n : ℝ) - m) := by
  rcases lt_or_ge n m with hnm | _
  · rw [algo2StepApprox_of_lt hnm, iMaxNat_eq_zero_of_lt hnm]; simp
  · rw [algo2StepApprox_def]; have h0 : (0 : ℝ) ≤ iMaxNat n m := Nat.cast_nonneg _; nlinarith

/-- Comparison of exact `algo2Steps` against the Eq. (4.1) approximation:
`(algo2Steps n m : ℝ) ≤ 2 * algo2StepApprox n m + 2 * (n - m : ℕ) + 1`. -/
theorem algo2Steps_le_algo2StepApprox (n m : ℕ) :
    (algo2Steps n m : ℝ) ≤ 2 * algo2StepApprox n m + 2 * ((n - m : ℕ) : ℝ) + 1 := by
  by_cases hnm : n < m
  · rw [algo2Steps_of_lt hnm, algo2StepApprox_of_lt hnm, show n - m = 0 by omega]; norm_num
  · have hmn : m ≤ n := not_lt.mp hnm
    have hloop : ∑ i ∈ Finset.Icc 2 (iMaxNat n m),
          ((n - m * (i + 1) - i * (i + 1) / 2 + 1 - i) +
           (n - m * (i + 1) - i * (i + 1) / 2 + 1)) ≤
        2 * ∑ i ∈ Finset.Icc 2 (iMaxNat n m), (n - m + 1 - i) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_; rw [Finset.mem_Icc] at hi
      have htri_le : i * (i + 1) / 2 ≤ n - m * (i + 1) := (le_iMaxNat_iff hmn).mp hi.2
      have htri_ge : i + 1 ≤ i * (i + 1) / 2 := by
        have h := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self i))
        have hmul : 2 * (i + 1) ≤ i * (i + 1) := Nat.mul_le_mul_right (i + 1) hi.1; omega
      have hmi : m ≤ m * (i + 1) := Nat.le_mul_of_pos_right m (by omega); omega
    have hsum2 := congrArg (Nat.cast : ℕ → ℝ)
      (two_mul_sum_Icc_sub (iMaxNat n m) (n - m) (iMaxNat_le_sub hmn))
    have hsum_real : ((∑ i ∈ Finset.Icc 2 (iMaxNat n m), (n - m + 1 - i) : ℕ) : ℝ) ≤
        algo2StepApprox n m := by
      rcases eq_or_lt_of_le (Nat.zero_le (iMaxNat n m)) with h0 | hpos
      · have hi0 : iMaxNat n m = 0 := h0.symm; rw [algo2StepApprox_def, hi0]; simp
      · have hI_sub : iMaxNat n m ≤ 2 * (n - m) := by have := iMaxNat_le_sub hmn; omega
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hpos, Nat.cast_sub hI_sub, Nat.cast_mul,
          Nat.cast_sub hmn, Nat.cast_ofNat, Nat.cast_one] at hsum2
        rw [algo2StepApprox_def]
        have h0' : (0 : ℝ) ≤ 2 * ((n : ℝ) - m) - iMaxNat n m := by
          have : (iMaxNat n m : ℝ) ≤ (n : ℝ) - m := by
            rw [← Nat.cast_sub hmn]; exact_mod_cast iMaxNat_le_sub hmn
          have : (0 : ℝ) ≤ (n : ℝ) - m := by rw [← Nat.cast_sub hmn]; exact Nat.cast_nonneg _
          linarith
        have hmul := mul_le_mul_of_nonneg_right
          (show (iMaxNat n m : ℝ) - 1 ≤ iMaxNat n m by linarith) h0'
        linarith
    have hinit : (n - m + 1) + (n - 2 * m) ≤ 2 * (n - m) + 1 := by omega
    have hnat : algo2Steps n m ≤
        2 * (n - m) + 1 + 2 * ∑ i ∈ Finset.Icc 2 (iMaxNat n m), (n - m + 1 - i) := by
      rw [algo2Steps_def]; omega
    have hcast : (algo2Steps n m : ℝ) ≤ 2 * ((n - m : ℕ) : ℝ) + 1 +
        2 * ((∑ i ∈ Finset.Icc 2 (iMaxNat n m), (n - m + 1 - i) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    linarith

/-- Multiplicative comparison when `1 ≤ iMaxNat n m`:
`(algo2Steps n m : ℝ) ≤ 8 * algo2StepApprox n m`. -/
theorem algo2Steps_le_mul_algo2StepApprox {n m : ℕ} (hi : 1 ≤ iMaxNat n m) :
    (algo2Steps n m : ℝ) ≤ 8 * algo2StepApprox n m := by
  have hmn : m ≤ n := by
    by_contra hlt; have := iMaxNat_eq_zero_of_lt (not_le.mp hlt); omega
  have hI_le : (iMaxNat n m : ℝ) ≤ ((n - m : ℕ) : ℝ) := by exact_mod_cast iMaxNat_le_sub hmn
  have h1 : (1 : ℝ) ≤ iMaxNat n m := by exact_mod_cast hi
  have hnm_ge : (1 : ℝ) ≤ ((n - m : ℕ) : ℝ) := by linarith
  have hA : ((n - m : ℕ) : ℝ) ≤ 2 * algo2StepApprox n m := by
    rw [Nat.cast_sub hmn, algo2StepApprox_def]
    have hI_le' : (iMaxNat n m : ℝ) ≤ (n : ℝ) - m := by rwa [← Nat.cast_sub hmn]
    have h2 : (n : ℝ) - m ≤ 2 * ((n : ℝ) - m) - iMaxNat n m := by linarith
    nlinarith
  have hmain := algo2Steps_le_algo2StepApprox n m
  have h1A : (1 : ℝ) ≤ 2 * algo2StepApprox n m := hnm_ge.trans hA
  linarith
/-- Explicit `O(iMaxNat n m * n + n)` bound on `algo2Steps n m`:
`algo2Steps n m ≤ 2 * iMaxNat n m * n + 2 * n + 1`. -/
theorem algo2Steps_le_linear (n m : ℕ) :
    algo2Steps n m ≤ 2 * iMaxNat n m * n + 2 * n + 1 := by
  have h1 := algo2Steps_le_algo2StepApprox n m
  have h2 : algo2StepApprox n m ≤ (iMaxNat n m : ℝ) * (n : ℝ) :=
    (algo2StepApprox_le n m).trans (mul_le_mul_of_nonneg_left
      (by linarith [Nat.cast_nonneg (α := ℝ) m]) (Nat.cast_nonneg _))
  have h3 : ((n - m : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n m
  have hreal : (algo2Steps n m : ℝ) ≤ ((2 * iMaxNat n m * n + 2 * n + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  exact_mod_cast hreal

/-- Theoretical crossover point (Eq. (4.2)) where `i_max(n, m) = m`:
`m_worst(n) = (√(24n + 9) - 3) / 6`. -/
noncomputable def mWorst (n : ℕ) : ℝ := (Real.sqrt (24 * (n : ℝ) + 9) - 3) / 6
theorem mWorst_def (n : ℕ) : mWorst n = (Real.sqrt (24 * (n : ℝ) + 9) - 3) / 6 := rfl
@[simp, grind =] theorem mWorst_zero : mWorst 0 = 0 := by
  rw [mWorst_def]; norm_num; rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; ring
/-- `mWorst n` is nonnegative for every `n : ℕ`. -/
theorem mWorst_nonneg (n : ℕ) : 0 ≤ mWorst n := by
  rw [mWorst_def]
  have h3 : (3 : ℝ) ≤ Real.sqrt (24 * (n : ℝ) + 9) := by
    rw [show (3 : ℝ) = Real.sqrt (3 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) n])
  linarith
/-- Quadratic equation solved by `mWorst n`: `3 * mWorst n ^ 2 + 3 * mWorst n = 2 * n`. -/
theorem three_mul_mWorst_sq_add (n : ℕ) : 3 * mWorst n ^ 2 + 3 * mWorst n = 2 * (n : ℝ) := by
  have hsq : Real.sqrt (24 * (n : ℝ) + 9) ^ 2 = 24 * (n : ℝ) + 9 := Real.sq_sqrt (by positivity)
  have h6 : 6 * mWorst n + 3 = Real.sqrt (24 * (n : ℝ) + 9) := by rw [mWorst_def]; ring
  have h := congrArg (· ^ 2) h6; rw [hsq] at h; linarith
/-- Upper bound `mWorst n ≤ √(2 / 3) * √n` for all `n : ℕ`. -/
theorem mWorst_le_sqrt (n : ℕ) : mWorst n ≤ Real.sqrt (2 / 3) * Real.sqrt n := by
  have h0 := mWorst_nonneg n; have hquad := three_mul_mWorst_sq_add n
  have hsq : mWorst n ^ 2 ≤ (Real.sqrt (2 / 3) * Real.sqrt n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (Nat.cast_nonneg n)]; linarith
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2
/-- Practical threshold comparison: `mWorst n ≤ (27 / 10) * √n`. -/
theorem mWorst_le_practicalThreshold (n : ℕ) :
    mWorst n ≤ (27 / 10 : ℝ) * Real.sqrt n := by
  have hsqrt : Real.sqrt (2 / 3 : ℝ) ≤ 27 / 10 := by
    rw [Real.sqrt_le_iff]; constructor <;> norm_num
  exact (mWorst_le_sqrt n).trans (mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg n))
/-- Exact integer characterization of the paper's practical switch threshold
`m ≤ (27 / 10) * √n ↔ 100 * m^2 ≤ 729 * n`. -/
theorem le_practicalThreshold_iff (n m : ℕ) :
    (m : ℝ) ≤ (27 / 10 : ℝ) * Real.sqrt n ↔ 100 * m ^ 2 ≤ 729 * n := by
  have h1 : (m : ℝ) ≤ (27 / 10 : ℝ) * Real.sqrt n ↔ 10 * (m : ℝ) ≤ 27 * Real.sqrt n :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : 10 * (m : ℝ) ≤ 27 * Real.sqrt n ↔ (10 * (m : ℝ)) ^ 2 ≤ (27 * Real.sqrt n) ^ 2 :=
    ⟨fun h ↦ sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) m]) h,
      fun h ↦ (abs_le_of_sq_le_sq' h (by positivity)).2⟩
  rw [h1, h2, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  have h3 : (10 : ℝ) ^ 2 * (m : ℝ) ^ 2 ≤ (27 : ℝ) ^ 2 * (n : ℝ) ↔
      ((100 * m ^ 2 : ℕ) : ℝ) ≤ ((729 * n : ℕ) : ℝ) := by
    push_cast; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h3, Nat.cast_le]

private lemma mWorst_quad_diff (n m : ℕ) :
    (2 * mWorst n + 2 * (m : ℝ) + 1) ^ 2 - (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) =
      8 * (mWorst n + 1) * ((m : ℝ) - mWorst n) := by
  have h8n : 8 * (n : ℝ) = 12 * mWorst n ^ 2 + 12 * mWorst n := by
    linarith [three_mul_mWorst_sq_add n]
  rw [h8n]; ring

private lemma iMax_real_le_mWorst_iff (n m : ℕ) :
    (Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2 ≤ mWorst n ↔
      mWorst n ≤ (m : ℝ) := by
  have hw0 := mWorst_nonneg n
  have h1 : (Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2 ≤ mWorst n ↔
      Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) ≤ 2 * mWorst n + 2 * (m : ℝ) + 1 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Real.sqrt_le_left (by positivity), ← sub_nonneg, mWorst_quad_diff,
    mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

private lemma mWorst_le_iMax_real_iff (n m : ℕ) :
    mWorst n ≤ (Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2 ↔
      (m : ℝ) ≤ mWorst n := by
  have hw0 := mWorst_nonneg n
  have h1 : mWorst n ≤ (Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - 2 * (m : ℝ) - 1) / 2 ↔
      2 * mWorst n + 2 * (m : ℝ) + 1 ≤ Real.sqrt (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  rw [h1, Real.le_sqrt (by positivity) (by positivity), ← sub_nonneg,
    show (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2) - (2 * mWorst n + 2 * (m : ℝ) + 1) ^ 2 =
      -((2 * mWorst n + 2 * (m : ℝ) + 1) ^ 2 - (8 * (n : ℝ) + (2 * (m : ℝ) - 1) ^ 2)) by ring,
    mWorst_quad_diff,
    show -(8 * (mWorst n + 1) * ((m : ℝ) - mWorst n)) =
      8 * (mWorst n + 1) * (mWorst n - (m : ℝ)) by ring,
    mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg]

/-- Above the crossover `mWorst n ≤ m`, `iMax n m ≤ mWorst n`. -/
theorem iMax_le_mWorst_of_mWorst_le {n m : ℕ} (hm : mWorst n ≤ (m : ℝ)) :
    (iMax n m : ℝ) ≤ mWorst n := by
  rw [iMax_def]; exact (Int.floor_le _).trans ((iMax_real_le_mWorst_iff n m).mpr hm)

/-- Above the crossover `mWorst n ≤ m`, `iMaxNat n m ≤ mWorst n`. -/
theorem iMaxNat_le_mWorst_of_mWorst_le {n m : ℕ} (hm : mWorst n ≤ (m : ℝ)) :
    (iMaxNat n m : ℝ) ≤ mWorst n := by
  by_cases hmn : m ≤ n
  · have hreal : (iMaxNat n m : ℝ) = (iMax n m : ℝ) := by exact_mod_cast natCast_iMaxNat_of_le hmn
    rw [hreal]; exact iMax_le_mWorst_of_mWorst_le hm
  · rw [iMaxNat_eq_zero_of_lt (not_le.mp hmn), Nat.cast_zero]; exact mWorst_nonneg n

/-- Below the crossover `m ≤ mWorst n`, `mWorst n < iMax n m + 1`. -/
theorem mWorst_lt_iMax_add_one_of_le {n m : ℕ} (hm : (m : ℝ) ≤ mWorst n) :
    mWorst n < (iMax n m : ℝ) + 1 := by
  rw [iMax_def]; exact ((mWorst_le_iMax_real_iff n m).mpr hm).trans_lt (Int.lt_floor_add_one _)

/-- Below the crossover `m ≤ mWorst n`, `mWorst n ≤ iMax n m + 1`. -/
theorem mWorst_le_iMax_add_one_of_le {n m : ℕ} (hm : (m : ℝ) ≤ mWorst n) :
    mWorst n ≤ (iMax n m : ℝ) + 1 :=
  (mWorst_lt_iMax_add_one_of_le hm).le

/-- Below the crossover `m ≤ mWorst n`, `mWorst n ≤ iMaxNat n m + 1`. -/
theorem mWorst_le_iMaxNat_add_one_of_le {n m : ℕ} (hm : (m : ℝ) ≤ mWorst n) :
    mWorst n ≤ (iMaxNat n m : ℝ) + 1 := by
  have hle_n : m ≤ n := by
    have hsq : mWorst n ≤ (n : ℝ) := by
      have hs1 : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
      have hs2 : Real.sqrt (n : ℝ) ≤ n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · simp
        · have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
          rw [Real.sqrt_le_iff]; exact ⟨Nat.cast_nonneg n, by nlinarith⟩
      exact (mWorst_le_sqrt n).trans (mul_le_mul_of_nonneg_right hs1 (Real.sqrt_nonneg n) |>.trans
        (by simpa using hs2))
    exact_mod_cast hm.trans hsq
  have hcast : (iMaxNat n m : ℝ) = (iMax n m : ℝ) := by exact_mod_cast natCast_iMaxNat_of_le hle_n
  rw [hcast]; exact mWorst_le_iMax_add_one_of_le hm

/-- Sub-cubic step bound for Algorithm 2 above crossover `mWorst n ≤ m` when `1 ≤ m ≤ n`:
`(algo2Steps n m : ℝ) ≤ (2 * √(2 / 3) + 2) * n ^ (3 / 2 : ℝ)`. -/
theorem algo2Steps_le_of_mWorst_le {n m : ℕ} (hmw : mWorst n ≤ (m : ℝ)) (hm : 1 ≤ m)
    (hmn : m ≤ n) :
    (algo2Steps n m : ℝ) ≤ (2 * Real.sqrt (2 / 3) + 2) * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hm.trans hmn
  have hsqrt1 : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  have hn_rpow : (n : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_eq]; nlinarith
  have happrox : algo2StepApprox n m ≤ Real.sqrt (2 / 3) * (n : ℝ) ^ (3 / 2 : ℝ) := by
    have ha1 := algo2StepApprox_le n m
    have hi := (iMaxNat_le_mWorst_of_mWorst_le hmw).trans (mWorst_le_sqrt n)
    have hnm_le : (n : ℝ) - m ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hnm_nn : (0 : ℝ) ≤ (n : ℝ) - m := by rw [← Nat.cast_sub hmn]; exact Nat.cast_nonneg _
    calc algo2StepApprox n m
        ≤ (iMaxNat n m : ℝ) * ((n : ℝ) - m) := ha1
      _ ≤ (Real.sqrt (2 / 3) * Real.sqrt n) * (n : ℝ) :=
          mul_le_mul hi hnm_le hnm_nn (by positivity)
      _ = Real.sqrt (2 / 3) * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_eq]; ring
  have hlin : 2 * ((n - m : ℕ) : ℝ) + 1 ≤ 2 * (n : ℝ) := by
    have hsub : n - m ≤ n - 1 := Nat.sub_le_sub_left hm n
    exact_mod_cast (by omega : 2 * (n - m) + 1 ≤ 2 * n)
  have hmain := algo2Steps_le_algo2StepApprox n m; linarith

/-! ### Combined $O(n^{3/2})$ Complexity Bounds -/

/-- Step count of the combined algorithm splitting at the theoretical crossover `mWorst n`. -/
noncomputable def combinedStepsTheoretical (n m : ℕ) : ℕ :=
  if (m : ℝ) ≤ mWorst n then algo1Steps n m else algo2Steps n m
theorem combinedStepsTheoretical_def (n m : ℕ) :
    combinedStepsTheoretical n m =
      if (m : ℝ) ≤ mWorst n then algo1Steps n m else algo2Steps n m := rfl
/-- Step count of the combined algorithm splitting at the practical threshold `2.7 * √n`. -/
noncomputable def combinedStepsPractical (n m : ℕ) : ℕ :=
  if (m : ℝ) ≤ (27 / 10 : ℝ) * Real.sqrt n then algo1Steps n m else algo2Steps n m
theorem combinedStepsPractical_def (n m : ℕ) :
    combinedStepsPractical n m =
      if (m : ℝ) ≤ (27 / 10 : ℝ) * Real.sqrt n then algo1Steps n m else algo2Steps n m := rfl
/-- Worst-case step count over `1 ≤ m ≤ n` for the theoretical crossover combination. -/
noncomputable def worstCaseStepsTheoretical (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (combinedStepsTheoretical n)
theorem worstCaseStepsTheoretical_def (n : ℕ) :
    worstCaseStepsTheoretical n = (Finset.Icc 1 n).sup (combinedStepsTheoretical n) := rfl
@[simp, grind =] theorem worstCaseStepsTheoretical_zero : worstCaseStepsTheoretical 0 = 0 := by
  simp [worstCaseStepsTheoretical_def]
/-- Worst-case step count over `1 ≤ m ≤ n` for the practical `2.7 * √n` combination. -/
noncomputable def worstCaseStepsPractical (n : ℕ) : ℕ :=
  (Finset.Icc 1 n).sup (combinedStepsPractical n)
theorem worstCaseStepsPractical_def (n : ℕ) :
    worstCaseStepsPractical n = (Finset.Icc 1 n).sup (combinedStepsPractical n) := rfl
@[simp, grind =] theorem worstCaseStepsPractical_zero : worstCaseStepsPractical 0 = 0 := by
  simp [worstCaseStepsPractical_def]

private lemma one_le_rpow_three_halves {n : ℕ} (hn : 1 ≤ n) :
    (1 : ℝ) ≤ (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hs1 : (1 : ℝ) ≤ Real.sqrt n := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hn1
  rw [rpow_three_halves_eq]; nlinarith
private lemma combinedSteps_le_rpow_aux {n m : ℕ} (hn : 1 ≤ n) {t : ℝ}
    (ht_lo : mWorst n ≤ t) (ht_hi : t ≤ 4 * Real.sqrt n) :
    ((if (m : ℝ) ≤ t then algo1Steps n m else algo2Steps n m : ℕ) : ℝ) ≤
      4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  have hr := one_le_rpow_three_halves hn
  have hsqrt_lt : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  split_ifs with hle
  · exact algo1Steps_le_of_le_mul_sqrt (hle.trans ht_hi)
  · have hmw : mWorst n ≤ (m : ℝ) := ht_lo.trans (not_le.mp hle).le
    rcases le_or_gt m n with hmn | hnm
    · have hm1 : 1 ≤ m := by
        by_contra hm0; have : m = 0 := by omega
        subst this; exact hle (by simpa using (mWorst_nonneg n).trans ht_lo)
      exact (algo2Steps_le_of_mWorst_le hmw hm1 hmn).trans
        (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    · rw [algo2Steps_of_lt hnm, Nat.cast_one]; linarith

/-- Explicit `O(n^{3/2})` step bound for the theoretical crossover combination:
for `1 ≤ n` and any `m : ℕ`, `combinedStepsTheoretical n m ≤ 4 * n ^ (3 / 2 : ℝ)`. -/
theorem combinedStepsTheoretical_le_rpow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (combinedStepsTheoretical n m : ℝ) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [combinedStepsTheoretical_def]
  have hsqrt_lt : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  exact combinedSteps_le_rpow_aux hn le_rfl
    ((mWorst_le_sqrt n).trans (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg n)))

/-- Explicit `O(n^{3/2})` step bound for the practical `2.7 * √n` combination:
for `1 ≤ n` and any `m : ℕ`, `combinedStepsPractical n m ≤ 4 * n ^ (3 / 2 : ℝ)`. -/
theorem combinedStepsPractical_le_rpow {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    (combinedStepsPractical n m : ℝ) ≤ 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [combinedStepsPractical_def]
  exact combinedSteps_le_rpow_aux hn (mWorst_le_practicalThreshold n)
    (mul_le_mul_of_nonneg_right (by norm_num) (Real.sqrt_nonneg n))

private lemma isBigO_rpow_of_eventually_le {f : ℕ → ℕ} {C : ℝ}
    (hle : ∀ n, 1 ≤ n → (f n : ℝ) ≤ C * (n : ℝ) ^ (3 / 2 : ℝ)) :
    (fun n ↦ (f n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨C, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]; exact hle n hn
/-- For any choice sequence `m : ℕ → ℕ`, the theoretical crossover combination is `O(n^{3/2})`. -/
theorem combinedStepsTheoretical_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (combinedStepsTheoretical n (m n) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  isBigO_rpow_of_eventually_le fun n hn ↦ combinedStepsTheoretical_le_rpow hn (m n)
/-- For any choice sequence `m : ℕ → ℕ`, the practical `2.7 * √n` combination is `O(n^{3/2})`. -/
theorem combinedStepsPractical_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (combinedStepsPractical n (m n) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) :=
  isBigO_rpow_of_eventually_le fun n hn ↦ combinedStepsPractical_le_rpow hn (m n)
/-- Worst-case complexity of the theoretical crossover combination over `1 ≤ m ≤ n` is
`O(n^{3/2})`. -/
theorem worstCaseStepsTheoretical_isBigO :
    (fun n ↦ (worstCaseStepsTheoretical n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine isBigO_rpow_of_eventually_le (C := 4) fun n hn ↦ ?_
  rw [worstCaseStepsTheoretical_def]
  have hsup := Finset.sup_le (s := Finset.Icc 1 n) (f := combinedStepsTheoretical n)
    fun m _ ↦ Nat.le_floor (combinedStepsTheoretical_le_rpow hn m)
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))
/-- Worst-case complexity of the practical `2.7 * √n` combination over `1 ≤ m ≤ n` is
`O(n^{3/2})`. -/
theorem worstCaseStepsPractical_isBigO :
    (fun n ↦ (worstCaseStepsPractical n : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  refine isBigO_rpow_of_eventually_le (C := 4) fun n hn ↦ ?_
  rw [worstCaseStepsPractical_def]
  have hsup := Finset.sup_le (s := Finset.Icc 1 n) (f := combinedStepsPractical n)
    fun m _ ↦ Nat.le_floor (combinedStepsPractical_le_rpow hn m)
  exact (Nat.cast_le.mpr hsup).trans (Nat.floor_le (by positivity))

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses verifying Algorithm 1, Algorithm 2, `dpPass`, `algo1Steps`, `mWorst`,
crossover inequalities, and exact agreement with `#(exactParts n m)` for `n = 0..12`. -/
theorem algorithms_witnesses :
    algo1 0 0 = 1 ∧ algo1 5 0 = 0 ∧ algo1 3 5 = 0 ∧ algo1 10 2 = 5 ∧ algo1 12 4 = 15 ∧
    (algo1Array 10 4).toList = [1, 1, 2, 3, 5, 6, 9] ∧
    algo2 (fun k ↦ algo1 (2 * k) k) 10 2 = 5 ∧ algo2 (fun k ↦ algo1 (2 * k) k) 12 4 = 15 ∧
    algo2 (fun k ↦ algo1 (2 * k) k) 12 2 = 6 ∧
    algo2 (fun k ↦ #[1, 1, 2, 3, 5, 7, 11, 15, 22, 30, 42][k]!) 12 2 = 6 ∧
    algo1Steps 10 2 = 7 ∧ algo1Steps 12 4 = 18 ∧
    mWorst 0 = 0 ∧ mWorst 400 < 16 ∧ 15 < mWorst 400 ∧
    iMax 400 16 ≤ 15 ∧ 15 ≤ iMax 400 15 ∧
    (∀ n ≤ 12, ∀ m ≤ 12, (algo1 n m : ℤ) = (#(exactParts n m) : ℤ) ∧
      (1 ≤ m → m ≤ n → algo2 (fun k ↦ algo1 (2 * k) k) n m = (algo1 n m : ℤ))) := by
  have hP : ∀ k, algo1 (2 * k) k = Fintype.card k.Partition := fun k ↦ by
    rw [algo1_eq_card_exactParts, card_partition_eq_card_exactParts_two_mul]
  have ha2_12_2 : algo2 (fun k ↦ algo1 (2 * k) k) 12 2 = 6 := by
    rw [algo2_eq_card_exactParts (by decide) (by decide) (fun k _ ↦ hP k),
      ← algo1_eq_card_exactParts]; decide
  have hmw_lt : mWorst 400 < 16 := by
    rw [mWorst_def]; have hsq : Real.sqrt (24 * ((400 : ℕ) : ℝ) + 9) < 99 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num at hsq ⊢; linarith
  have hmw_gt : 15 < mWorst 400 := by
    rw [mWorst_def]; have hsq : 93 < Real.sqrt (24 * ((400 : ℕ) : ℝ) + 9) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    norm_num at hsq ⊢; linarith
  have hi_le : iMax 400 16 ≤ 15 := by
    rw [← Int.lt_add_one_iff]
    exact not_le.mp (mt (le_iMax_iff (n := 400) (m := 16) (i := 16) (by decide)).mp (by decide))
  refine ⟨rfl, rfl, rfl, by decide, by decide, by decide, by decide, by decide, ha2_12_2,
    by decide, by decide, by decide, mWorst_zero, hmw_lt, hmw_gt, hi_le,
    (le_iMax_iff (n := 400) (m := 15) (i := 15) (by decide)).mpr (by decide),
    fun n _ m _ ↦ ⟨(algo1_eq_card_exactParts n m).symm ▸ rfl, fun hm hmn ↦ by
      rw [algo2_eq_card_exactParts hm hmn (fun k _ ↦ hP k), algo1_eq_card_exactParts]⟩⟩

end Papers.arxiv_2205_04988

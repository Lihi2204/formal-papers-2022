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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2205_04988.ListConvolve

/-!
# Column Convolution Routine, Full Thresholds, and Ewell `Q(n)` Update (`arXiv:2205.04988v4`, §7)

Formalization of Section 7's `partitionsinpartsplist1[n, m]`, unified `PartitionsInPartsPList[n, m]`
and `PartitionsInPartsQList[n, m]` (`0.21 * Exp[0.78 * Log[n]]` threshold), and incremental
`partqupdateewell[n]` of M. J. Kronenburg (`arXiv:2205.04988v4`, 2022-06-06), under standard Lean
axioms.

## Main declarations

- **Column bound & convolution**: `mListConvolveMmax*`, `le_mListConvolveMmax_iff`,
  `iMaxNat_le_mListConvolveMmax`, `mListConvolveMmax_le*`, `addConvRangeM`, `pListMConvolveLoop`,
  `partitionsInPartsPListMConvolve*`.
- **Unified thresholds & incremental `Q(n)`**: `partitionsInPartsPListFull*`,
  `partitionsInPartsQListFull*`, `ewellQIncLoop`, `ewellQArrayInc*`, `partitionsQListInc*`.
- **Complexity & witnesses**: `pListMConvolveKmax*`, `pListMConvolveWork*`,
  `pListMConvolveFFTCost*`, `pListMConvolveWithCacheCost*`, `partitionsInPartsPListFullCost*`,
  `partitionsInPartsQListFullCost*`, `*_le_rpow`, `*_le_sq`, `*_isBigO*`, `listConvolveM_witnesses`.

## Source correspondence

`mjk34paper.ltx`: lines 471–476 (`ewellQIncLoop`,
`ewellQArrayInc*`, `partitionsQListInc*`), lines 447–449 & 451–452 (`partitionsInPartsPListFull*`,
`partitionsInPartsQListFull*`, `partitionsInPartsQListFullCost*`), lines 512–521
(`mListConvolveMmax*`, `addConvRangeM`, `pListMConvolveLoop`, `partitionsInPartsPListMConvolve*`,
complexity bounds).

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04988

open scoped Asymptotics Finset
open Nat.Partition

/-! ### Private Arithmetic and Array Helpers -/

private lemma getElem!_of_lt_cm {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.size) : xs[i]! = xs[i] := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]
private lemma getElem!_setIfInBounds_self_cm {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.size) (x : α) : (xs.setIfInBounds i x)[i]! = x := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_self xs i x hi
private lemma getElem!_setIfInBounds_ne_cm {α : Type*} [Inhabited α] (xs : Array α) {i j : ℕ}
    (hij : i ≠ j) (x : α) : (xs.setIfInBounds i x)[j]! = xs[j]! := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_ne xs i j x hij
private lemma two_mul_tri_cm (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
private lemma two_mul_tri_pred_cm (k : ℕ) : 2 * (k * (k - 1) / 2) = k * (k - 1) := by
  rcases k with _ | j; · rfl
  · simpa [Nat.mul_comm] using two_mul_tri_cm j
private lemma natSqrt_eq_of_sq_le_lt_cm {x a : ℕ} (h1 : a ^ 2 ≤ x) (h2 : x < (a + 1) ^ 2) :
    Nat.sqrt x = a :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr (by rwa [← sq]))

/-! ### Column Convolution Loop Bound `mListConvolveMmax` -/

/-- Computable loop upper bound `⌊(√(8n + 4m(m - 1) + 9) - 2m - 1) / 2⌋` for
`partitionsinpartsplist1[n, m]` (line 514). Note that `mListConvolveMmax 0 0 = 1`. -/
def mListConvolveMmax (n m : ℕ) : ℕ :=
  (Nat.sqrt (8 * n + 4 * m * (m - 1) + 9) - 2 * m - 1) / 2
/-- Definitional unfolding of `mListConvolveMmax`. -/
theorem mListConvolveMmax_def (n m : ℕ) :
    mListConvolveMmax n m = (Nat.sqrt (8 * n + 4 * m * (m - 1) + 9) - 2 * m - 1) / 2 := rfl

/-- Exact index equivalence for `1 ≤ m` and `1 ≤ i`: `i ≤ mListConvolveMmax n m` holds iff
`i * (i + 1) / 2 + m * (i + 1) ≤ n + 1`. -/
theorem le_mListConvolveMmax_iff {n m i : ℕ} (hm : 1 ≤ m) (hi : 1 ≤ i) :
    i ≤ mListConvolveMmax n m ↔ i * (i + 1) / 2 + m * (i + 1) ≤ n + 1 := by
  rcases m with _ | m'; · omega
  rw [mListConvolveMmax_def, Nat.add_sub_cancel]
  set S := Nat.sqrt (8 * n + 4 * (m' + 1) * m' + 9)
  have hdiv : i ≤ (S - 2 * (m' + 1) - 1) / 2 ↔ 2 * i ≤ S - 2 * (m' + 1) - 1 := by
    rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]
  have hsub : 2 * i ≤ S - 2 * (m' + 1) - 1 ↔ 2 * i + 2 * (m' + 1) + 1 ≤ S := by omega
  have hsq : 2 * i + 2 * (m' + 1) + 1 ≤ S ↔
      (2 * i + 2 * (m' + 1) + 1) ^ 2 ≤ 8 * n + 4 * (m' + 1) * m' + 9 := by rw [Nat.le_sqrt, ← sq]
  have htri := two_mul_tri_cm i
  have hexp : (2 * i + 2 * (m' + 1) + 1) ^ 2 =
      4 * (i * (i + 1)) + 8 * ((m' + 1) * (i + 1)) + 4 * (m' + 1) * m' + 1 := by ring
  rw [hdiv, hsub, hsq, hexp]; omega

/-- At `n = 0`, `mListConvolveMmax 0 m = 0` whenever `1 ≤ m`. -/
@[simp] theorem mListConvolveMmax_zero_left {m : ℕ} (hm : 1 ≤ m) :
    mListConvolveMmax 0 m = 0 := by
  by_contra hne
  have hle := (le_mListConvolveMmax_iff hm (Nat.pos_of_ne_zero hne)).mp le_rfl
  have htri := one_le_tri_lc (Nat.pos_of_ne_zero hne); nlinarith

/-- The Algorithm 2 summation bound `iMaxNat n m` never exceeds `mListConvolveMmax n m`. -/
theorem iMaxNat_le_mListConvolveMmax (n m : ℕ) : iMaxNat n m ≤ mListConvolveMmax n m := by
  rcases Nat.eq_zero_or_pos (iMaxNat n m) with h0 | hi; · rw [h0]; exact Nat.zero_le _
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h2 := le_iMax_iff_two_mul.mp (natCast_iMaxNat_of_le (Nat.zero_le n)).le
    have hsq : (2 * iMaxNat n 0 + 1) ^ 2 ≤ 8 * n + 9 := by
      have : (2 * iMaxNat n 0 + 1) ^ 2 = 4 * (iMaxNat n 0 * (iMaxNat n 0 + 1)) + 1 := by ring
      omega
    have hle : 2 * iMaxNat n 0 + 1 ≤ Nat.sqrt (8 * n + 9) :=
      Nat.le_sqrt.mpr (by rw [← sq]; exact hsq)
    rw [mListConvolveMmax_def]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.sub_zero]
    omega
  · by_cases hmn : m ≤ n
    · have := (le_iMaxNat_iff hmn).mp le_rfl; have := one_le_tri_lc hi
      exact (le_mListConvolveMmax_iff hm hi).mpr (by omega)
    · exact absurd hi (by rw [iMaxNat_eq_zero_of_lt (not_le.mp hmn)]; omega)

/-- `mListConvolveMmax n m` exceeds `iMaxNat n m` by at most `1`. -/
theorem mListConvolveMmax_le_iMaxNat_add_one (n m : ℕ) :
    mListConvolveMmax n m ≤ iMaxNat n m + 1 := by
  set M := mListConvolveMmax n m; rcases le_or_gt M 1 with hM1 | hM2; · omega
  have hsub : (M - 1) * M + 2 * M = M * (M + 1) := by
    rcases M with _ | k; · omega
    simp only [Nat.add_sub_cancel]; ring
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hle : 2 * M + 1 ≤ Nat.sqrt (8 * n + 9) := by
      rw [show M = (Nat.sqrt (8 * n + 9) - 1) / 2 by simp [M, mListConvolveMmax_def]] at hM2 ⊢
      omega
    have hsq : (2 * M + 1) ^ 2 ≤ 8 * n + 9 := by
      rw [sq]; exact (Nat.mul_le_mul hle hle).trans (Nat.sqrt_le _)
    have hexp : (2 * M + 1) ^ 2 = 4 * (M * (M + 1)) + 1 := by ring
    have him : ((M - 1 : ℕ) : ℤ) ≤ iMax n 0 := by
      rw [le_iMax_iff_two_mul]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using (by omega : (M - 1) * M ≤ 2 * n)
    rw [← natCast_iMaxNat_of_le (Nat.zero_le n), Int.ofNat_le] at him; omega
  · have hle := (le_mListConvolveMmax_iff hm (by omega : 1 ≤ M)).mp le_rfl
    have ht1 := two_mul_tri_cm M; have ht2 := two_mul_tri_pred_cm M
    have htri_pos : 1 ≤ M * (M + 1) / 2 := by nlinarith
    have hmn : m ≤ n := by nlinarith
    have hm_le : m * M + m = m * (M + 1) := by ring
    have htri_diff : (M - 1) * M / 2 + M = M * (M + 1) / 2 := by
      rw [Nat.mul_comm (M - 1) M] at hsub ⊢; omega
    have him : M - 1 ≤ iMaxNat n m := by
      rw [le_iMaxNat_iff hmn]
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ M)] using (by omega : (M - 1) * M / 2 ≤ n - m * M)
    omega
/-- Linear bound `mListConvolveMmax n m ≤ n` for `1 ≤ m`. -/
theorem mListConvolveMmax_le {n m : ℕ} (hm : 1 ≤ m) : mListConvolveMmax n m ≤ n := by
  set M := mListConvolveMmax n m; rcases Nat.eq_zero_or_pos M with h0 | hpos; · omega
  have := (le_mListConvolveMmax_iff hm hpos).mp le_rfl; have := two_mul_tri_cm M
  have : 2 * M ≤ M * (M + 1) := by nlinarith
  have : 2 ≤ m * (M + 1) := by nlinarith
  omega

/-- Square-root upper bound `(mListConvolveMmax n m : ℝ) ≤ 3 * Real.sqrt n` for `1 ≤ n`. -/
theorem mListConvolveMmax_le_three_sqrt {n m : ℕ} (hn : 1 ≤ n) :
    (mListConvolveMmax n m : ℝ) ≤ 3 * Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hle_add : (mListConvolveMmax n m : ℝ) ≤ (iMaxNat n m : ℝ) + 1 := by
    exact_mod_cast mListConvolveMmax_le_iMaxNat_add_one n m
  have hi_le : (iMaxNat n m : ℝ) ≤ 2 * Real.sqrt n := by
    rcases Nat.eq_zero_or_pos (iMaxNat n m) with h0 | hpos; · simp [h0]
    · have hmn : m ≤ n := by
        by_contra hlt; exact absurd hpos (by rw [iMaxNat_eq_zero_of_lt (not_le.mp hlt)]; omega)
      have h2 := le_iMax_iff_two_mul.mp (natCast_iMaxNat_of_le hmn).le
      have hsq : (iMaxNat n m) ^ 2 ≤ 4 * n := by nlinarith
      rw [← Real.sqrt_sq (Nat.cast_nonneg (iMaxNat n m)),
        show (2 : ℝ) * Real.sqrt n = Real.sqrt (4 * (n : ℝ)) by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2), ← Real.sqrt_mul (by norm_num)]; norm_num]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hsq)
  linarith

/-! ### Section 7 `partitionsinpartsplist1[n, m]` (`ListConvolve` Column Optimization) -/

/-- Strided range update adding `sign * conv[idx - start]!` into `res[idx]!`. -/
def addConvRangeM (res : Array ℤ) (conv : Array ℕ) (start : ℕ) (sign : ℤ) : ℕ → ℕ → Array ℤ
  | _, 0 => res
  | idx, rem + 1 =>
    addConvRangeM (res.setIfInBounds idx (res[idx]! + sign * (conv[idx - start]! : ℤ)))
      conv start sign (idx + 1) rem
private lemma addConvRangeM_size (res : Array ℤ) (conv : Array ℕ) (start : ℕ) (sign : ℤ)
    (idx rem : ℕ) : (addConvRangeM res conv start sign idx rem).size = res.size := by
  induction rem generalizing res idx with
  | zero => rfl
  | succ rem ih => rw [addConvRangeM, ih, Array.size_setIfInBounds]
private lemma addConvRangeM_getElem! (res : Array ℤ) (conv : Array ℕ) (start : ℕ) (sign : ℤ)
    (idx₀ rem : ℕ) {q : ℕ} (hq : q < res.size) :
    (addConvRangeM res conv start sign idx₀ rem)[q]! = res[q]! +
      if idx₀ ≤ q ∧ q < idx₀ + rem then sign * (conv[q - start]! : ℤ) else 0 := by
  induction rem generalizing res idx₀ with
  | zero => simp [addConvRangeM]
  | succ rem ih =>
    rw [addConvRangeM]
    set res' := res.setIfInBounds idx₀ (res[idx₀]! + sign * (conv[idx₀ - start]! : ℤ))
    rw [ih res' (idx₀ + 1) (by rw [Array.size_setIfInBounds]; exact hq)]
    by_cases hq0 : q = idx₀
    · subst hq0
      rw [getElem!_setIfInBounds_self_cm res hq,
        ite_eq_right (by omega : ¬ (q + 1 ≤ q ∧ q < q + 1 + rem)),
        ite_eq_left (by omega : q ≤ q ∧ q < q + (rem + 1)), add_zero]
    · rw [getElem!_setIfInBounds_ne_cm res (Ne.symm hq0)]
      congr 1; apply if_congr _ rfl rfl; omega
/-- Outer loop of `partitionsinpartsplist1[n, m]` over `i = 1 .. mListConvolveMmax n m`. -/
def pListMConvolveLoop (n m : ℕ) (pArr : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℤ → Array ℤ
  | _, 0, _, res => res
  | i, rem + 1, temp, res =>
    let kmin := i * (i + 1) / 2; let kmax := n + 1 - m * (i + 1) - kmin
    let temp' := if 1 < i then dpPass i kmax temp else temp
    let conv := listConvolve temp' pArr kmax; let start := m * i + kmin
    pListMConvolveLoop n m pArr (i + 1) rem temp'
      (addConvRangeM res conv start ((-1 : ℤ) ^ i) start kmax)
/-- Faithful implementation of Mathematica's `partitionsinpartsplist1[n, m]` (lines 512–521). -/
def partitionsInPartsPListMConvolve (n m : ℕ) : List ℕ :=
  if m = 0 then 1 :: List.replicate n 0 else if n < m then []
  else
    let pArr := ewellPArray (n - m)
    let initRes : Array ℤ := Array.ofFn fun idx : Fin (n - m + 1) ↦ (pArr[idx.1]! : ℤ)
    (pListMConvolveLoop n m pArr 1 (mListConvolveMmax n m)
      (Array.replicate (n + 1) 1) initRes).toList.map Int.toNat
/-- Definitional unfolding of `partitionsInPartsPListMConvolve`. -/
theorem partitionsInPartsPListMConvolve_def (n m : ℕ) :
    partitionsInPartsPListMConvolve n m = if m = 0 then 1 :: List.replicate n 0
      else if n < m then []
      else let pArr := ewellPArray (n - m)
        let initRes : Array ℤ := Array.ofFn fun idx : Fin (n - m + 1) ↦ (pArr[idx.1]! : ℤ)
        (pListMConvolveLoop n m pArr 1 (mListConvolveMmax n m)
          (Array.replicate (n + 1) 1) initRes).toList.map Int.toNat := rfl

private lemma pListMConvolveLoop_spec (n m : ℕ) (hm : 1 ≤ m) (hmn : m ≤ n)
    (pArr : Array ℕ) (hpArr : ∀ r ≤ n - m, pArr[r]! = Fintype.card r.Partition)
    (i rem : ℕ) (hi : 1 ≤ i) (hirem : i + rem = mListConvolveMmax n m + 1)
    (temp : Array ℕ) (htemp_sz : temp.size = n + 1)
    (htemp : ∀ j ≤ n + 1 - m * (i + 1) - i * (i + 1) / 2,
      temp[j]! = if i = 1 then 1 else #(exactParts (j + (i - 1)) (i - 1)))
    (res : Array ℤ) (hres_sz : res.size = n - m + 1)
    (hres : ∀ q ≤ n - m, res[q]! = (Fintype.card (q + m - m).Partition : ℤ) +
      ∑ j ∈ Finset.Icc 1 (min (i - 1) (iMaxNat (q + m) m)), (-1 : ℤ) ^ j *
        ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (q + m - m * (j + 1)),
          (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
            (Fintype.card (q + m - k - m * (j + 1)).Partition : ℤ)) :
    let out := pListMConvolveLoop n m pArr i rem temp res
    out.size = n - m + 1 ∧ ∀ q ≤ n - m, out[q]! = (Fintype.card (q + m - m).Partition : ℤ) +
      ∑ j ∈ Finset.Icc 1 (min (mListConvolveMmax n m) (iMaxNat (q + m) m)), (-1 : ℤ) ^ j *
        ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (q + m - m * (j + 1)),
          (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
            (Fintype.card (q + m - k - m * (j + 1)).Partition : ℤ) := by
  induction rem generalizing i temp res with
  | zero => have him : i = mListConvolveMmax n m + 1 := by omega
            subst him; exact ⟨hres_sz, hres⟩
  | succ rem ih =>
    rw [pListMConvolveLoop]; dsimp only
    set kmin := i * (i + 1) / 2; set kmax := n + 1 - m * (i + 1) - kmin
    set temp' := if 1 < i then dpPass i kmax temp else temp
    have hkmax_le : kmax ≤ n := by
      have := one_le_tri_lc hi; have : 2 ≤ m * (i + 1) := by nlinarith
      omega
    have htemp'_sz : temp'.size = n + 1 := by dsimp only [temp']; split_ifs <;> simp [htemp_sz]
    have htemp' : ∀ j ≤ kmax, temp'[j]! = #(exactParts (j + i) i) := fun j hj ↦ by
      dsimp only [temp']; split_ifs with hi1
      · exact dpPass_spec hi (by omega : kmax < temp.size) (fun r hr ↦ by
          simpa [show i ≠ 1 by omega] using htemp r hr) j hj
      · have hi_eq : i = 1 := by omega
        subst hi_eq; simpa [card_exactParts_one] using htemp j hj
    set conv := listConvolve temp' pArr kmax; set start := m * i + kmin
    set res' := addConvRangeM res conv start ((-1 : ℤ) ^ i) start kmax
    have hbound : kmin + m * (i + 1) ≤ n + 1 := by
      have := (le_mListConvolveMmax_iff hm hi).mp (by omega : i ≤ mListConvolveMmax n m); omega
    have hres' : ∀ q ≤ n - m, res'[q]! = (Fintype.card (q + m - m).Partition : ℤ) +
        ∑ j ∈ Finset.Icc 1 (min i (iMaxNat (q + m) m)), (-1 : ℤ) ^ j *
          ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (q + m - m * (j + 1)),
            (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
              (Fintype.card (q + m - k - m * (j + 1)).Partition : ℤ) := by
      intro q hq; set p := q + m; have hmul_eq : m * (i + 1) = m * i + m := by ring
      have hstart_add : start + kmax = n - m + 1 := by omega
      rw [addConvRangeM_getElem! _ _ _ _ _ _ (by omega : q < res.size)]
      have hle_iff : i ≤ iMaxNat p m ↔ start ≤ q := by
        rw [le_iMaxNat_iff (by omega : m ≤ p)]; have := one_le_tri_lc hi; omega
      by_cases him : i ≤ iMaxNat p m
      · have hsq := hle_iff.mp him; have hsub_eq : q - start = p - m * (i + 1) - kmin := by omega
        have hconv := listConvolve_eq_inner_sum (temp := temp') (pArr := pArr) (kmax := kmax)
          (p := p) (m := m) (i := i) hi (by omega) (by omega) (fun j hj ↦ htemp' j (by omega))
          (fun r hr ↦ hpArr r (by have := Nat.le_mul_of_pos_right m (by omega : 0 < i + 1); omega))
        rw [ite_eq_left ⟨hsq, by omega⟩, hsub_eq, hconv, hres q hq,
          show min i (iMaxNat p m) = i by omega, show min (i - 1) (iMaxNat p m) = i - 1 by omega,
          show Finset.Icc 1 i = Finset.Icc 1 (i - 1) ∪ {i} by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega,
          Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
          Finset.sum_singleton, add_assoc]
      · rw [ite_eq_right (fun h ↦ him (hle_iff.mpr h.1)), add_zero, hres q hq,
          show min i (iMaxNat p m) = min (i - 1) (iMaxNat p m) by omega]
    have hkmax_next : n + 1 - m * (i + 1 + 1) - (i + 1) * (i + 1 + 1) / 2 ≤ kmax := by
      have := Nat.mul_le_mul_left m (by omega : i + 1 ≤ i + 1 + 1)
      have := Nat.div_le_div_right (c := 2)
        (Nat.mul_le_mul (by omega : i ≤ i + 1) (by omega : i + 1 ≤ i + 1 + 1))
      omega
    exact ih (i + 1) (by omega) (by omega) temp' htemp'_sz
      (fun j hj ↦ by rw [ite_eq_right (by omega)]; exact htemp' j (hj.trans hkmax_next))
      res' (by rw [addConvRangeM_size, hres_sz]) (fun q hq ↦ by simpa using hres' q hq)
/-- Exact `List.ofFn` specification for `partitionsInPartsPListMConvolve n m` when `1 ≤ m ≤ n`:
entry `p` equals `P(p + m, m)`. -/
theorem partitionsInPartsPListMConvolve_eq_ofFn {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    partitionsInPartsPListMConvolve n m =
      List.ofFn fun p : Fin (n - m + 1) ↦ #(exactParts (p.1 + m) m) := by
  rw [partitionsInPartsPListMConvolve_def, ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only; set pArr := ewellPArray (n - m)
  set initRes : Array ℤ := Array.ofFn fun idx : Fin (n - m + 1) ↦ (pArr[idx.1]! : ℤ)
  have hspec := pListMConvolveLoop_spec n m hm hmn pArr (fun r hr ↦ ewellPArray_getElem! hr)
    1 (mListConvolveMmax n m) le_rfl (by omega) (Array.replicate (n + 1) 1) (by simp)
    (fun j hj ↦ by
      simp [getElem!_of_lt_cm _ (by simp; omega : j < (Array.replicate (n + 1) 1).size)])
    initRes (by simp [initRes]) (fun q hq ↦ by
      rw [getElem!_of_lt_cm _ (by simp [initRes]; omega)]
      simp only [initRes, Array.getElem_ofFn, Nat.sub_self, Nat.zero_min]
      rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, add_zero,
        Nat.add_sub_cancel, ewellPArray_getElem! hq])
  dsimp only at hspec
  refine List.ext_getElem
    (by rw [List.length_map, Array.length_toList, List.length_ofFn]; exact hspec.1) fun q hq1 _ ↦ ?_
  have hq : q ≤ n - m := by
    simp only [List.length_map, Array.length_toList, hspec.1] at hq1; omega
  rw [List.getElem_map, List.getElem_ofFn, Array.getElem_toList,
    ← getElem!_of_lt_cm _ (by rw [hspec.1]; omega), hspec.2 q hq,
    min_eq_right ((iMaxNat_mono_left_lc (by omega : q + m ≤ n)).trans
      (iMaxNat_le_mListConvolveMmax n m)),
    ← card_exactParts_eq_card_partition_add_sum_iMaxNat (by omega : m ≤ q + m), Int.toNat_natCast]
/-- `partitionsInPartsPListMConvolve n m` agrees with `partitionsInPartsPList n m`. -/
theorem partitionsInPartsPListMConvolve_eq (n m : ℕ) :
    partitionsInPartsPListMConvolve n m = partitionsInPartsPList n m := by
  by_cases hm0 : m = 0
  · subst hm0; rw [partitionsInPartsPListMConvolve_def, partitionsInPartsPList_zero_right]; rfl
  · have hm : 1 ≤ m := Nat.pos_of_ne_zero hm0
    by_cases hlt : n < m
    · rw [partitionsInPartsPListMConvolve_def, partitionsInPartsPList_def,
        ite_eq_right hm0, ite_eq_left hlt, ite_eq_right hm0, ite_eq_left hlt]
    · have hmn : m ≤ n := not_lt.mp hlt
      rw [partitionsInPartsPListMConvolve_eq_ofFn hm hmn,
        partitionsInPartsPList_eq_algo1Array_toList hm hmn, algo1Array_toList hm]

/-! ### Unified `PartitionsInPartsPList[n, m]` and `PartitionsInPartsQList[n, m]` -/

/-- Full unified algorithm (`PartitionsInPartsPList[n, m]`, lines 447–449) with the
`m < 0.21 * exp(0.78 * log n)` threshold. -/
noncomputable def partitionsInPartsPListFull (n m : ℕ) : List ℕ :=
  if m = 0 then 1 :: List.replicate n 0 else if n < m then []
  else if (m : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log n) then
    (algo1Array n m).toList
  else partitionsInPartsPListMConvolve n m
/-- Definitional unfolding of `partitionsInPartsPListFull`. -/
theorem partitionsInPartsPListFull_def (n m : ℕ) : partitionsInPartsPListFull n m =
    if m = 0 then 1 :: List.replicate n 0 else if n < m then []
    else if (m : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log n) then
      (algo1Array n m).toList else partitionsInPartsPListMConvolve n m := rfl
/-- `partitionsInPartsPListFull n m` agrees with `partitionsInPartsPList n m`. -/
theorem partitionsInPartsPListFull_eq (n m : ℕ) :
    partitionsInPartsPListFull n m = partitionsInPartsPList n m := by
  rw [partitionsInPartsPListFull_def]; split_ifs with hm0 hlt _
  · subst hm0; rw [partitionsInPartsPList_zero_right]
  · rw [partitionsInPartsPList_def, ite_eq_right hm0, ite_eq_left hlt]
  · exact (partitionsInPartsPList_eq_algo1Array_toList (Nat.pos_of_ne_zero hm0)
      (not_lt.mp hlt)).symm
  · exact partitionsInPartsPListMConvolve_eq n m
/-- Full unified algorithm (`PartitionsInPartsQList[n, m]`, lines 451–452). -/
noncomputable def partitionsInPartsQListFull (n m : ℕ) : List ℕ :=
  if n - m * (m - 1) / 2 < m then [] else partitionsInPartsPListFull (n - m * (m - 1) / 2) m
/-- Definitional unfolding of `partitionsInPartsQListFull`. -/
theorem partitionsInPartsQListFull_def (n m : ℕ) :
    partitionsInPartsQListFull n m = if n - m * (m - 1) / 2 < m then []
      else partitionsInPartsPListFull (n - m * (m - 1) / 2) m := rfl
/-- `partitionsInPartsQListFull n m` agrees with `partitionsInPartsQList n m`. -/
theorem partitionsInPartsQListFull_eq (n m : ℕ) :
    partitionsInPartsQListFull n m = partitionsInPartsQList n m := by
  rw [partitionsInPartsQListFull_def, partitionsInPartsQList_def, partitionsInPartsPListFull_eq]

/-! ### Incremental Ewell `Q(n)` Cache Update (`partqupdateewell[n]`) -/

/-- Inner incremental loop of `partqupdateewell[n]` (lines 473–475), decrementing 1-based `kk`
by `6 * k - 2` and accumulating `(-1)^k * (pArr[kk - 1]! + pArr[kk + 2 * k - 1]!)`. -/
def ewellQIncLoop (pArr : Array ℕ) : ℕ → ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, _, kk, acc => (kk, acc)
  | rem + 1, k, kk, acc =>
    let kk' := kk - (6 * k - 2)
    ewellQIncLoop pArr rem (k + 1) kk'
      (acc + (-1 : ℤ) ^ k * ((pArr[kk' - 1]! : ℤ) + (pArr[kk' + 2 * k - 1]! : ℤ)))
private lemma ewellQIncLoop_spec (pArr : Array ℕ) (i k rem kk : ℕ) (acc : ℤ)
    (hk : 1 ≤ k) (hrem : k - 1 + rem = kmaxEwellQNat i)
    (hkk : kk = i + 1 - (k - 1) * (3 * (k - 1) + 1)) :
    ewellQIncLoop pArr rem k kk acc =
      (i + 1 - kmaxEwellQNat i * (3 * kmaxEwellQNat i + 1),
       acc + ∑ j ∈ Finset.Ico k (kmaxEwellQNat i + 1), (-1 : ℤ) ^ j *
         ((pArr[i - j * (3 * j - 1)]! : ℤ) + (pArr[i - j * (3 * j + 1)]! : ℤ))) := by
  induction rem generalizing k kk acc with
  | zero => have hK : k = kmaxEwellQNat i + 1 := by omega
            subst hK; rw [hkk]; simp [ewellQIncLoop]
  | succ rem ih =>
    rw [ewellQIncLoop]
    have hk_pent : k * (3 * k + 1) ≤ i :=
      (two_mul_pentagonal_neg_le_iff_le_kmaxEwellQ i k).mpr (by rw [← kmaxEwellQNat_eq]; omega)
    have hstep_eq : (k - 1) * (3 * (k - 1) + 1) + (6 * k - 2) = k * (3 * k + 1) := by
      rcases k with _ | j; · omega
      rw [Nat.add_sub_cancel, show 6 * (j + 1) - 2 = 6 * j + 4 by omega]; ring
    have htwo_k : k * (3 * k - 1) + 2 * k = k * (3 * k + 1) := by
      rcases k with _ | j; · omega
      rw [show 3 * (j + 1) - 1 = 3 * j + 2 by omega]; ring
    have hkk'_eq : kk - (6 * k - 2) = i + 1 - k * (3 * k + 1) := by omega
    have hidx1 : kk - (6 * k - 2) - 1 = i - k * (3 * k + 1) := by omega
    have hidx2 : kk - (6 * k - 2) + 2 * k - 1 = i - k * (3 * k - 1) := by omega
    have hih := ih (k + 1) (kk - (6 * k - 2)) (acc + (-1 : ℤ) ^ k *
      ((pArr[kk - (6 * k - 2) - 1]! : ℤ) + (pArr[kk - (6 * k - 2) + 2 * k - 1]! : ℤ)))
      (by omega) (by omega) (by simpa using hkk'_eq)
    rw [hih, Finset.sum_eq_sum_Ico_succ_bot (by omega : k < kmaxEwellQNat i + 1), hidx1, hidx2,
      add_comm (pArr[i - k * (3 * k + 1)]! : ℤ) (pArr[i - k * (3 * k - 1)]! : ℤ), add_assoc]
/-- Cached array `[Q(0), Q(1), ..., Q(n)]` computed via `partqupdateewell[n]` (lines 471–476). -/
def ewellQArrayInc (n : ℕ) : Array ℕ :=
  let pArr := ewellPArrayInc n
  Array.ofFn fun i : Fin (n + 1) ↦
    let K := kmaxEwellQNat i.1
    let (kk0, acc0) := ewellQIncLoop pArr K 1 (i.1 + 1) (pArr[i.1]! : ℤ)
    let kk := kk0 - (4 * K + 2)
    (if 0 < kk then acc0 - (-1 : ℤ) ^ K * (pArr[kk - 1]! : ℤ) else acc0).toNat
/-- Definitional unfolding of `ewellQArrayInc`. -/
theorem ewellQArrayInc_def (n : ℕ) : ewellQArrayInc n =
    let pArr := ewellPArrayInc n
    Array.ofFn fun i : Fin (n + 1) ↦
      let K := kmaxEwellQNat i.1
      let (kk0, acc0) := ewellQIncLoop pArr K 1 (i.1 + 1) (pArr[i.1]! : ℤ)
      let kk := kk0 - (4 * K + 2)
      (if 0 < kk then acc0 - (-1 : ℤ) ^ K * (pArr[kk - 1]! : ℤ) else acc0).toNat := rfl
/-- Size of `ewellQArrayInc n` is `n + 1`. -/
@[simp, grind =] theorem ewellQArrayInc_size (n : ℕ) : (ewellQArrayInc n).size = n + 1 := by
  simp [ewellQArrayInc_def]

/-- `ewellQArrayInc n` agrees with `ewellQArray n` for all `n : ℕ`. -/
theorem ewellQArrayInc_eq (n : ℕ) : ewellQArrayInc n = ewellQArray n := by
  refine Array.ext (by rw [ewellQArrayInc_size, ewellQArray_size]) fun j hj1 hj2 ↦ ?_
  have hj : j ≤ n := by rw [ewellQArrayInc_size] at hj1; omega
  rw [← getElem!_of_lt_cm _ hj1, ← getElem!_of_lt_cm _ hj2, ewellQArray_getElem! hj,
    getElem!_of_lt_cm _ hj1]
  simp only [ewellQArrayInc_def, Array.getElem_ofFn, ewellPArrayInc_eq]
  set pArr := ewellPArray n; set K := kmaxEwellQNat j
  rw [ewellQIncLoop_spec pArr j 1 K (j + 1) (pArr[j]! : ℤ) le_rfl (by omega) rfl]; dsimp only
  have hIco : Finset.Ico 1 (K + 1) = Finset.Icc 1 K := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
  have htail_mul : K * (3 * K + 1) + (4 * K + 2) = (K + 1) * (3 * (K + 1) - 1) := by
    rw [show 3 * (K + 1) - 1 = 3 * K + 2 by omega]; ring
  have hkk_pos : 0 < j + 1 - K * (3 * K + 1) - (4 * K + 2) ↔
      (K + 1) * (3 * (K + 1) - 1) ≤ j := by omega
  have hrew : ∀ m ≤ j, pArr[m]! = Fintype.card m.Partition := fun m hm ↦
    ewellPArray_getElem! (hm.trans hj)
  have h2 : ∑ k ∈ Finset.Ico 1 (K + 1), (-1 : ℤ) ^ k *
        ((pArr[j - k * (3 * k - 1)]! : ℤ) + (pArr[j - k * (3 * k + 1)]! : ℤ)) =
      ∑ k ∈ Finset.Icc 1 (kmaxEwellQ j), (-1 : ℤ) ^ k *
        ((Fintype.card (j - k * (3 * k - 1)).Partition : ℤ) +
         (Fintype.card (j - k * (3 * k + 1)).Partition : ℤ)) := by
    rw [hIco, show K = kmaxEwellQ j from kmaxEwellQNat_eq j]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hrew _ (by omega), hrew _ (by omega)]
  rw [hrew j le_rfl, h2, ← Int.toNat_natCast #(distincts j)]; congr 1
  rw [card_distincts_eq_ewell_kmax j]; dsimp only
  by_cases hpos : 0 < j + 1 - K * (3 * K + 1) - (4 * K + 2)
  · have hle : (kmaxEwellQ j + 1) * (3 * (kmaxEwellQ j + 1) - 1) ≤ j := by
      rw [← kmaxEwellQNat_eq j]; exact hkk_pos.mp hpos
    have hsub : j + 1 - K * (3 * K + 1) - (4 * K + 2) - 1 =
        j - (kmaxEwellQ j + 1) * (3 * (kmaxEwellQ j + 1) - 1) := by
      rw [← kmaxEwellQNat_eq j]
      change j + 1 - K * (3 * K + 1) - (4 * K + 2) - 1 = j - (K + 1) * (3 * (K + 1) - 1); omega
    rw [ite_eq_left hpos, ite_eq_left hle, hrew _ (by omega), hsub, ← kmaxEwellQNat_eq j]
  · have hle : ¬ (kmaxEwellQ j + 1) * (3 * (kmaxEwellQ j + 1) - 1) ≤ j := by
      rw [← kmaxEwellQNat_eq j]; exact mt hkk_pos.mpr hpos
    rw [ite_eq_right hpos, ite_eq_right hle, sub_zero]

/-- Computable list `[Q(1), ..., Q(n)]` via `partqupdateewell[n]` (lines 471–476; proved equal
to `partitionsQList`). -/
def partitionsQListInc (n : ℕ) : List ℕ := (ewellQArrayInc n).toList.drop 1
/-- Definitional unfolding of `partitionsQListInc`. -/
theorem partitionsQListInc_def (n : ℕ) : partitionsQListInc n = (ewellQArrayInc n).toList.drop 1 :=
    rfl
/-- `partitionsQListInc n` agrees with `partitionsQList n`. -/
theorem partitionsQListInc_eq (n : ℕ) : partitionsQListInc n = partitionsQList n := by
  rw [partitionsQListInc_def, ewellQArrayInc_eq, partitionsQList_def]

/-! ### Complexity Bounds for Column `ListConvolve` and Full Threshold Routine -/

/-- Convolution length `kmax_i = n + 1 - m * (i + 1) - i * (i + 1) / 2` at iteration `i`. -/
def pListMConvolveKmax (n m i : ℕ) : ℕ := n + 1 - m * (i + 1) - i * (i + 1) / 2
/-- Definitional unfolding of `pListMConvolveKmax`. -/
theorem pListMConvolveKmax_def (n m i : ℕ) :
    pListMConvolveKmax n m i = n + 1 - m * (i + 1) - i * (i + 1) / 2 := rfl
/-- Total DP update + linear convolution length work of `partitionsInPartsPListMConvolve n m`. -/
def pListMConvolveWork (n m : ℕ) : ℕ :=
  if m = 0 ∨ n < m then 0
  else ∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
    ((pListMConvolveKmax n m i + 1 - i) + pListMConvolveKmax n m i)
/-- Definitional unfolding of `pListMConvolveWork`. -/
theorem pListMConvolveWork_def (n m : ℕ) : pListMConvolveWork n m =
    if m = 0 ∨ n < m then 0 else ∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
      ((pListMConvolveKmax n m i + 1 - i) + pListMConvolveKmax n m i) := rfl
/-- FFT-modeled cost (`O(L log L)` per `ListConvolve` plus DP updates). -/
noncomputable def pListMConvolveFFTCost (n m : ℕ) : ℝ :=
  if m = 0 ∨ n < m then 0
  else ∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
    (((pListMConvolveKmax n m i + 1 - i : ℕ) : ℝ) +
      (pListMConvolveKmax n m i : ℝ) * Real.log ((pListMConvolveKmax n m i : ℝ) + 2))
/-- Definitional unfolding of `pListMConvolveFFTCost`. -/
theorem pListMConvolveFFTCost_def (n m : ℕ) : pListMConvolveFFTCost n m =
    if m = 0 ∨ n < m then 0 else ∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
      (((pListMConvolveKmax n m i + 1 - i : ℕ) : ℝ) +
        (pListMConvolveKmax n m i : ℝ) * Real.log ((pListMConvolveKmax n m i : ℝ) + 2)) := rfl
/-- Total FFT-modeled convolution cost including `ewellPListSteps (n - m)`. -/
noncomputable def pListMConvolveWithCacheCost (n m : ℕ) : ℝ :=
  pListMConvolveFFTCost n m + (ewellPListSteps (n - m) : ℝ)
/-- Definitional unfolding of `pListMConvolveWithCacheCost`. -/
theorem pListMConvolveWithCacheCost_def (n m : ℕ) :
    pListMConvolveWithCacheCost n m =
      pListMConvolveFFTCost n m + (ewellPListSteps (n - m) : ℝ) := rfl
/-- Combined cost model for `partitionsInPartsPListFull n m` across both branches. -/
noncomputable def partitionsInPartsPListFullCost (n m : ℕ) : ℝ :=
  if m = 0 ∨ n < m then 0
  else if (m : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log n) then
    (algo1Steps n m : ℝ)
  else pListMConvolveWithCacheCost n m
/-- Definitional unfolding of `partitionsInPartsPListFullCost`. -/
theorem partitionsInPartsPListFullCost_def (n m : ℕ) : partitionsInPartsPListFullCost n m =
    if m = 0 ∨ n < m then 0
    else if (m : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log n) then
      (algo1Steps n m : ℝ) else pListMConvolveWithCacheCost n m := rfl
private lemma pListMConvolveKmax_le (n m i : ℕ) (hi : 1 ≤ i) : pListMConvolveKmax n m i ≤ n := by
  rw [pListMConvolveKmax_def]; have := one_le_tri_lc hi; omega
/-- Explicit `O(n^{3/2})` bound `pListMConvolveWork n m ≤ 6 * n ^ (3 / 2)`. -/
theorem pListMConvolveWork_le_rpow (n m : ℕ) :
    (pListMConvolveWork n m : ℝ) ≤ 6 * (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [pListMConvolveWork_def]; split_ifs with hguard; · rw [Nat.cast_zero]; positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn; · push Not at hguard; omega
  have hsum : (∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
      ((pListMConvolveKmax n m i + 1 - i) + pListMConvolveKmax n m i)) ≤
      mListConvolveMmax n m * (2 * n) := by
    calc ∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
          ((pListMConvolveKmax n m i + 1 - i) + pListMConvolveKmax n m i)
        ≤ ∑ _i ∈ Finset.Icc 1 (mListConvolveMmax n m), (2 * n) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have := pListMConvolveKmax_le n m i hi1
          omega
      _ = mListConvolveMmax n m * (2 * n) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  calc ((∑ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
        ((pListMConvolveKmax n m i + 1 - i) + pListMConvolveKmax n m i) : ℕ) : ℝ)
      ≤ (mListConvolveMmax n m : ℝ) * (2 * n) := by exact_mod_cast hsum
    _ ≤ (3 * Real.sqrt n) * (2 * n) :=
        mul_le_mul_of_nonneg_right (mListConvolveMmax_le_three_sqrt hn) (by positivity)
    _ = 6 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_lc]; ring
/-- Total DP + linear-length work of `partitionsInPartsPListMConvolve n (m n)` is `O(n^{3/2})`. -/
theorem pListMConvolveWork_isBigO (m : ℕ → ℕ) :
    (fun n ↦ (pListMConvolveWork n (m n) : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨6, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  exact pListMConvolveWork_le_rpow n (m n)
/-- Explicit quadratic bound `pListMConvolveFFTCost n m ≤ 15 * n ^ 2`. -/
theorem pListMConvolveFFTCost_le_sq (n m : ℕ) :
    pListMConvolveFFTCost n m ≤ 15 * (n : ℝ) ^ 2 := by
  rw [pListMConvolveFFTCost_def]; split_ifs with hguard; · positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn; · push Not at hguard; omega
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hterm : ∀ i ∈ Finset.Icc 1 (mListConvolveMmax n m),
      (((pListMConvolveKmax n m i + 1 - i : ℕ) : ℝ) + (pListMConvolveKmax n m i : ℝ) *
        Real.log ((pListMConvolveKmax n m i : ℝ) + 2)) ≤ 5 * (n : ℝ) * Real.sqrt n := by
    intro i hi; have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hk_le := pListMConvolveKmax_le n m i hi1
    have hk_real : (pListMConvolveKmax n m i : ℝ) ≤ n := Nat.cast_le.mpr hk_le
    have hdp_real : ((pListMConvolveKmax n m i + 1 - i : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    have hlog_k := (Real.log_le_log (by positivity) (by linarith :
      (pListMConvolveKmax n m i : ℝ) + 2 ≤ n + 2)).trans (log_add_two_le_four_sqrt hn)
    have hmul := mul_le_mul hk_real hlog_k
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pListMConvolveKmax n m i)]))
      (Nat.cast_nonneg n)
    have hn_le : (n : ℝ) ≤ (n : ℝ) * Real.sqrt n := by nlinarith
    linarith
  calc _ ≤ ∑ _i ∈ Finset.Icc 1 (mListConvolveMmax n m), (5 * (n : ℝ) * Real.sqrt n) :=
        Finset.sum_le_sum hterm
    _ = (mListConvolveMmax n m : ℝ) * (5 * (n : ℝ) * Real.sqrt n) := by
        rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
    _ ≤ (3 * Real.sqrt n) * (5 * (n : ℝ) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (mListConvolveMmax_le_three_sqrt hn) (by positivity)
    _ = 15 * (n : ℝ) ^ 2 := by
        rw [show (3 * Real.sqrt n) * (5 * (n : ℝ) * Real.sqrt n) =
          15 * (n : ℝ) * (Real.sqrt n) ^ 2 by ring, Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Exact quadratic bound `pListMConvolveWithCacheCost n m ≤ 18 * n ^ 2`. -/
theorem pListMConvolveWithCacheCost_le_sq (n m : ℕ) :
    pListMConvolveWithCacheCost n m ≤ 18 * (n : ℝ) ^ 2 := by
  rw [pListMConvolveWithCacheCost_def]; have hfft := pListMConvolveFFTCost_le_sq n m
  have hcache : (ewellPListSteps (n - m) : ℝ) ≤ 3 * (n : ℝ) ^ 2 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
    have hew := ewellPListSteps_le_rpow (n - m)
    have hrpow_sub := Real.rpow_le_rpow (Nat.cast_nonneg _)
      (Nat.cast_le.mpr (Nat.sub_le n m)) (by norm_num : (0 : ℝ) ≤ 3 / 2)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hsqrt_le : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by nlinarith⟩
    have hrpow_sq : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [rpow_three_halves_lc, sq]; exact mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg n)
    linarith
  linarith
private lemma pListMConvolveFFTCost_nonneg (n m : ℕ) : 0 ≤ pListMConvolveFFTCost n m := by
  rw [pListMConvolveFFTCost_def]; split_ifs; · exact le_rfl
  · exact Finset.sum_nonneg fun i _ ↦ add_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pListMConvolveKmax n m i)])))
private lemma pListMConvolveWithCacheCost_nonneg (n m : ℕ) :
    0 ≤ pListMConvolveWithCacheCost n m := by
  rw [pListMConvolveWithCacheCost_def]
  exact add_nonneg (pListMConvolveFFTCost_nonneg n m) (Nat.cast_nonneg _)
/-- Total FFT-modeled convolution cost including Ewell cache precomputation is `O(n^2)`. -/
theorem pListMConvolveWithCacheCost_isBigO_sq (m : ℕ → ℕ) :
    (fun n ↦ pListMConvolveWithCacheCost n (m n)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨18, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (pListMConvolveWithCacheCost_nonneg n (m n)),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact pListMConvolveWithCacheCost_le_sq n (m n)
private lemma partitionsInPartsPListFullCost_nonneg (n m : ℕ) :
    0 ≤ partitionsInPartsPListFullCost n m := by
  rw [partitionsInPartsPListFullCost_def]; split_ifs
  exacts [le_rfl, Nat.cast_nonneg _, pListMConvolveWithCacheCost_nonneg n m]
private lemma partitionsInPartsPListFullCost_le_sq (n m : ℕ) :
    partitionsInPartsPListFullCost n m ≤ 18 * (n : ℝ) ^ 2 := by
  rw [partitionsInPartsPListFullCost_def]; split_ifs
  · positivity
  · have h1 : algo1Steps n m ≤ n ^ 2 := by
      have := algo1Steps_le n m; have := Nat.sub_le n m
      have : min m (n - m) ≤ n := (min_le_right _ _).trans this; nlinarith
    have hsq : ((algo1Steps n m : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      simpa [Nat.cast_pow] using
        (Nat.cast_le.mpr h1 : ((algo1Steps n m : ℕ) : ℝ) ≤ ((n ^ 2 : ℕ) : ℝ))
    nlinarith [sq_nonneg (n : ℝ)]
  · exact pListMConvolveWithCacheCost_le_sq n m
/-- Combined `PartitionsInPartsPList[n, m]` cost across both threshold branches is `O(n^2)`. -/
theorem partitionsInPartsPListFullCost_isBigO_sq (m : ℕ → ℕ) :
    (fun n ↦ partitionsInPartsPListFullCost n (m n)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨18, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (partitionsInPartsPListFullCost_nonneg n (m n)),
    Real.norm_of_nonneg (sq_nonneg _)]
  exact partitionsInPartsPListFullCost_le_sq n (m n)
/-- Combined cost model for `partitionsInPartsQListFull n m` (`PartitionsInPartsQList[n, m]`). -/
noncomputable def partitionsInPartsQListFullCost (n m : ℕ) : ℝ :=
  if n - m * (m - 1) / 2 < m then 0
  else partitionsInPartsPListFullCost (n - m * (m - 1) / 2) m
/-- Definitional unfolding of `partitionsInPartsQListFullCost`. -/
theorem partitionsInPartsQListFullCost_def (n m : ℕ) :
    partitionsInPartsQListFullCost n m =
      if n - m * (m - 1) / 2 < m then 0
      else partitionsInPartsPListFullCost (n - m * (m - 1) / 2) m := rfl
/-- Combined `PartitionsInPartsQList[n, m]` cost across both threshold branches is `O(n^2)`. -/
theorem partitionsInPartsQListFullCost_isBigO_sq (m : ℕ → ℕ) :
    (fun n ↦ partitionsInPartsQListFullCost n (m n)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨18, Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩⟩
  have hnn : 0 ≤ partitionsInPartsQListFullCost n (m n) := by
    rw [partitionsInPartsQListFullCost_def]; split_ifs
    exacts [le_rfl, partitionsInPartsPListFullCost_nonneg _ _]
  have hle : partitionsInPartsQListFullCost n (m n) ≤ 18 * (n : ℝ) ^ 2 := by
    rw [partitionsInPartsQListFullCost_def]; split_ifs
    · positivity
    · have hsub : ((n - m n * (m n - 1) / 2 : ℕ) : ℝ) ≤ (n : ℝ) :=
        Nat.cast_le.mpr (Nat.sub_le _ _)
      have hsq : ((n - m n * (m n - 1) / 2 : ℕ) : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [Nat.cast_nonneg (α := ℝ) (n - m n * (m n - 1) / 2)]) hsub
      exact (partitionsInPartsPListFullCost_le_sq _ _).trans
        (mul_le_mul_of_nonneg_left hsq (by norm_num))
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]; exact hle

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses exercising `mListConvolveMmax`, multi-pass `partitionsInPartsPListMConvolve`,
both branches of `partitionsInPartsPListFull` (`(20, 1)` vs `(20, 3)`),
`partitionsInPartsQListFull`, and `partitionsQListInc 8`. -/
theorem listConvolveM_witnesses :
    mListConvolveMmax 0 1 = 0 ∧ mListConvolveMmax 12 4 = 1 ∧
    mListConvolveMmax 20 2 = 4 ∧ mListConvolveMmax 20 3 = 3 ∧
    partitionsInPartsPListMConvolve 12 4 = [1, 1, 2, 3, 5, 6, 9, 11, 15] ∧
    partitionsInPartsPListMConvolve 20 2 =
      [1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10] ∧
    (1 : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log 20) ∧
    ¬ ((3 : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log 20)) ∧
    partitionsInPartsPListFull 4 0 = [1, 0, 0, 0, 0] ∧ partitionsInPartsPListFull 3 5 = [] ∧
    partitionsInPartsPListFull 20 1 = List.replicate 20 1 ∧
    partitionsInPartsPListFull 20 3 =
      [1, 1, 2, 3, 4, 5, 7, 8, 10, 12, 14, 16, 19, 21, 24, 27, 30, 33] ∧
    partitionsInPartsQListFull 10 3 = [1, 1, 2, 3, 4] ∧ partitionsInPartsQListFull 5 3 = [] ∧
    partitionsQListInc 8 = [1, 1, 2, 2, 3, 4, 5, 6] := by
  have hmmax : ∀ n m s r : ℕ, s ^ 2 ≤ 8 * n + 4 * m * (m - 1) + 9 →
      8 * n + 4 * m * (m - 1) + 9 < (s + 1) ^ 2 → (s - 2 * m - 1) / 2 = r →
      mListConvolveMmax n m = r := fun n m s r h1 h2 hr ↦ by
    rw [mListConvolveMmax_def, natSqrt_eq_of_sq_le_lt_cm h1 h2]; exact hr
  have hmc : ∀ n m l, 1 ≤ m → m ≤ n → (algo1Array n m).toList = l →
      partitionsInPartsPListMConvolve n m = l := fun n m l hm hmn hl ↦ by
    rw [partitionsInPartsPListMConvolve_eq, partitionsInPartsPList_eq_algo1Array_toList hm hmn, hl]
  have hpow20 : Real.exp ((39 / 50 : ℝ) * Real.log 20) = (20 : ℝ) ^ ((39 : ℝ) / 50) := by
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 20)]
  have hpow50 : ((20 : ℝ) ^ ((39 : ℝ) / 50)) ^ (50 : ℕ) = (20 : ℝ) ^ (39 : ℝ) := by
    rw [← Real.rpow_natCast ((20 : ℝ) ^ ((39 : ℝ) / 50)) 50,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 20)]; norm_num
  have hlo20 : (1 : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log 20) := by
    rw [hpow20]
    have h5 : (5 : ℝ) ^ (50 : ℕ) < ((20 : ℝ) ^ ((39 : ℝ) / 50)) ^ (50 : ℕ) := by
      rw [hpow50]; norm_num
    linarith [lt_of_pow_lt_pow_left₀ 50 (Real.rpow_nonneg (by norm_num) _) h5]
  have hhi20 : ¬ ((3 : ℝ) < (21 / 100 : ℝ) * Real.exp ((39 / 50 : ℝ) * Real.log 20)) := by
    rw [hpow20]
    have h11 : ((20 : ℝ) ^ ((39 : ℝ) / 50)) ^ (50 : ℕ) ≤ (11 : ℝ) ^ (50 : ℕ) := by
      rw [hpow50]; norm_num
    linarith [le_of_pow_le_pow_left₀ (by decide) (by norm_num) h11]
  have hfull : ∀ n m l, 1 ≤ m → m ≤ n → (algo1Array n m).toList = l →
      partitionsInPartsPListFull n m = l := fun n m l hm hmn hl ↦ by
    rw [partitionsInPartsPListFull_eq, partitionsInPartsPList_eq_algo1Array_toList hm hmn, hl]
  exact ⟨mListConvolveMmax_zero_left le_rfl,
    hmmax 12 4 12 1 (by decide) (by decide) (by decide),
    hmmax 20 2 13 4 (by decide) (by decide) (by decide),
    hmmax 20 3 13 3 (by decide) (by decide) (by decide),
    hmc 12 4 _ (by omega) (by omega) (by decide), hmc 20 2 _ (by omega) (by omega) (by decide),
    hlo20, hhi20,
    by rw [partitionsInPartsPListFull_eq, partitionsInPartsPList_zero_right]; decide,
    by rw [partitionsInPartsPListFull_eq, partitionsInPartsPList_def]; decide,
    hfull 20 1 _ (by omega) (by omega) (by decide), hfull 20 3 _ (by omega) (by omega) (by decide),
    by rw [partitionsInPartsQListFull_eq]
       exact computerAlgebra_witnesses.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    by rw [partitionsInPartsQListFull_eq, partitionsInPartsQList_def]; decide,
    by rw [partitionsQListInc_eq]; exact computerAlgebra_witnesses.2.1⟩

end Papers.arxiv_2205_04988

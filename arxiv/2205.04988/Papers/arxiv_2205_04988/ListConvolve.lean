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
public import Papers.arxiv_2205_04988.ComputerAlgebra

/-!
# Crossover, Ewell/Euler Updates, and `ListConvolve` (`arXiv:2205.04988v4`, §§4, 7)

Formalization of the Section 4 crossover fixed-point equation ($i_{\max}(n, m) = m \iff
m = m_{\mathrm{worst}}(n)$), the Section 7 Euler and incremental Ewell cache updates
(`partpupdateeuler[n]` and `partpupdateewell[n]`), and the row convolution routine
`partitionsinpartsplist1[n]` of M. J. Kronenburg, *"Computation of $P(n,m)$, the Number of Integer
Partitions of $n$ into Exactly $m$ Parts"* (`arXiv:2205.04988v4`, 2022-06-06), under standard Lean
axioms (the column routine `partitionsinpartsplist1[n, m]` is formalized in `ListConvolveM`).

## Main declarations

- **Section 4 crossover fixed point (`Papers.arxiv_2205_04988`)**:
  `iMaxReal_eq_self_iff`, `iMaxReal_mWorst`.
- **Section 7 Euler cache update (`partpupdateeuler[n]`)**:
  `kmaxEulerNat`, `kmaxEulerNat_def`, `kmaxEulerNat_eq`, `eulerPArray`, `eulerPArray_size`,
  `eulerPArray_getElem!`, `partitionsPListEuler`, `partitionsPListEuler_def`,
  `partitionsPListEuler_eq`.
- **Section 7 incremental Ewell cache update (`partpupdateewell[n]`)**:
  `ewellStartInc`, `ewellStartInc_def`, `ewellTriIncLoop`, `ewellTriInc`, `ewellTriInc_def`,
  `ewellTriInc_eq`, `ewellPArrayInc`, `ewellPArrayInc_eq`, `partitionsPListInc`,
  `partitionsPListInc_def`, `partitionsPListInc_eq`.
- **Discrete Cauchy convolution (`ListConvolve[a, b, {1, 1}, 0]`)**:
  `listConvolve`, `listConvolve_def`, `listConvolve_size`, `listConvolve_getElem`,
  `listConvolve_getElem!`, `listConvolve_eq_inner_sum`.
- **Section 7 `partitionsinpartsplist1[n]`**:
  `mWorstCeilNat`, `mWorstCeilNat_def`, `mWorstCeilNat_eq_ceil`, `iMaxNat_le_mWorstCeilNat`,
  `partitionsInPartsPListNConvolve`, `partitionsInPartsPListNConvolve_def`,
  `partitionsInPartsPListNConvolve_eq_ofFn`, `partitionsInPartsPListNConvolve_eq`,
  `pListNConvolveKmax`, `pListNConvolveWork`, `pListNConvolveFFTCost`,
  `pListNConvolveWithCacheCost`, `pListNConvolveWork_isBigO`, `pListNConvolveFFTCost_isBigO_sq`,
  `pListNConvolveWithCacheCost_isBigO_sq`.
- **Non-vacuity witnesses**: `listConvolveN_witnesses`.

## Source correspondence

`mjk34paper.ltx`:
- Section 4 crossover equation $i_{\max}(n, m) = m \iff m = m_{\mathrm{worst}}$ (lines 273–276):
  `iMaxReal_eq_self_iff`, `iMaxReal_mWorst`.
- Section 7 `partpupdateeuler[n]` (lines 455–460): `kmaxEulerNat`, `eulerPArray`,
  `partitionsPListEuler`, `partitionsPListEuler_eq`.
- Section 7 `partpupdateewell[n]` (lines 461–470): `ewellStartInc`, `ewellTriIncLoop`,
  `ewellTriInc`, `ewellTriInc_eq`, `ewellPArrayInc`, `ewellPArrayInc_eq`,
  `partitionsPListInc`, `partitionsPListInc_eq`.
- Section 7 `partitionsinpartsplist1[n]` (lines 388–391, 500–511): `mWorstCeilNat`,
  `mWorstCeilNat_eq_ceil`, `iMaxNat_le_mWorstCeilNat`, `partitionsInPartsPListNConvolve`,
  `partitionsInPartsPListNConvolve_eq`, `pListNConvolveWork_isBigO`,
  `pListNConvolveFFTCost_isBigO_sq`, `pListNConvolveWithCacheCost_isBigO_sq`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_04988

open scoped Asymptotics Finset
open Nat.Partition

/-! ### Shared Array, Arithmetic, and Convolution Helpers -/

private lemma getElem!_of_lt_lc {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.size) : xs[i]! = xs[i] := by
  simp [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hi]

private lemma getElem!_push_lt_lc {α : Type*} [Inhabited α] (xs : Array α) (x : α) {i : ℕ}
    (hi : i < xs.size) : (xs.push x)[i]! = xs[i]! := by
  rw [getElem!_of_lt_lc _ (by rw [Array.size_push]; omega), getElem!_of_lt_lc _ hi,
    Array.getElem_push_lt hi]

private lemma getElem!_push_eq_lc {α : Type*} [Inhabited α] (xs : Array α) (x : α) :
    (xs.push x)[xs.size]! = x := by
  rw [getElem!_of_lt_lc _ (by rw [Array.size_push]; omega), Array.getElem_push_eq]

private lemma getElem!_setIfInBounds_self_lc {α : Type*} [Inhabited α] (xs : Array α) {i : ℕ}
    (hi : i < xs.size) (x : α) : (xs.setIfInBounds i x)[i]! = x := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_self xs i x hi

private lemma getElem!_setIfInBounds_ne_lc {α : Type*} [Inhabited α] (xs : Array α) {i j : ℕ}
    (hij : i ≠ j) (x : α) : (xs.setIfInBounds i x)[j]! = xs[j]! := by
  rw [← Array.set!_eq_setIfInBounds]; exact Array.getElem!_set!_ne xs i j x hij

private lemma two_mul_tri_lc (k : ℕ) : 2 * (k * (k + 1) / 2) = k * (k + 1) :=
  Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))

private lemma two_mul_pent_pos_lc (k : ℕ) : 2 * (k * (3 * k + 1) / 2) = k * (3 * k + 1) := by
  refine Nat.mul_div_cancel' (even_iff_two_dvd.mp ?_)
  rcases Nat.even_or_odd k with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · exact ⟨r * (3 * (r + r) + 1), by ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 2), by ring⟩

/-- For `1 ≤ i`, the triangular number `i * (i + 1) / 2` is at least `1`. -/
theorem one_le_tri_lc {i : ℕ} (hi : 1 ≤ i) : 1 ≤ i * (i + 1) / 2 := by
  have h := two_mul_tri_lc i; nlinarith

/-- Monotonicity of `iMaxNat p m` in its first argument `p`. -/
theorem iMaxNat_mono_left_lc {p n m : ℕ} (hpn : p ≤ n) :
    iMaxNat p m ≤ iMaxNat n m := by
  by_cases hmp : m ≤ p
  · exact (le_iMaxNat_iff (hmp.trans hpn)).mpr
      (((le_iMaxNat_iff hmp).mp le_rfl).trans (Nat.sub_le_sub_right hpn _))
  · rw [iMaxNat_eq_zero_of_lt (not_le.mp hmp)]; exact Nat.zero_le _

/-- Expresses `(n : ℝ) ^ (3 / 2 : ℝ)` as `(n : ℝ) * Real.sqrt n`. -/
theorem rpow_three_halves_lc (n : ℕ) :
    (n : ℝ) ^ (3 / 2 : ℝ) = (n : ℝ) * Real.sqrt n := by
  rw [Real.rpow_div_two_eq_sqrt 3 (Nat.cast_nonneg n),
    show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_succ,
    Real.sq_sqrt (Nat.cast_nonneg n)]

/-- Logarithmic upper bound `Real.log (n + 2) ≤ 4 * Real.sqrt n` for `1 ≤ n`. -/
theorem log_add_two_le_four_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 2) ≤ 4 * Real.sqrt n := by
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  have hu : 0 < Real.sqrt ((n : ℝ) + 2) := Real.sqrt_pos.mpr (by linarith)
  have hlog : Real.log ((n : ℝ) + 2) = 2 * Real.log (Real.sqrt ((n : ℝ) + 2)) := by
    rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ n + 2), Real.log_pow]
    norm_num
  have hle1 : Real.log (Real.sqrt ((n : ℝ) + 2)) ≤ Real.sqrt ((n : ℝ) + 2) - 1 :=
    Real.log_le_sub_one_of_pos hu
  have hle2 : Real.sqrt ((n : ℝ) + 2) ≤ 2 * Real.sqrt n := by
    rw [Real.sqrt_le_iff]
    exact ⟨by positivity, by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; linarith⟩
  linarith

private lemma natSqrt_eq_of_sq_le_lt {x a : ℕ} (h1 : a ^ 2 ≤ x) (h2 : x < (a + 1) ^ 2) :
    Nat.sqrt x = a :=
  Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr (by rwa [← sq]))

/-! ### Section 4 Crossover Fixed-Point Equation -/

/-- Exact real fixed-point characterization of the Section 4 crossover point: for `0 ≤ m`,
`(√(8n + (2m - 1)²) - 2m - 1) / 2 = m` holds if and only if `m = mWorst n`. -/
theorem iMaxReal_eq_self_iff {n : ℕ} {m : ℝ} (hm : 0 ≤ m) :
    (Real.sqrt (8 * (n : ℝ) + (2 * m - 1) ^ 2) - 2 * m - 1) / 2 = m ↔ m = mWorst n := by
  have h1 : (Real.sqrt (8 * (n : ℝ) + (2 * m - 1) ^ 2) - 2 * m - 1) / 2 = m ↔
      Real.sqrt (8 * (n : ℝ) + (2 * m - 1) ^ 2) = 4 * m + 1 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have h2 : Real.sqrt (8 * (n : ℝ) + (2 * m - 1) ^ 2) = 4 * m + 1 ↔
      8 * (n : ℝ) + (2 * m - 1) ^ 2 = (4 * m + 1) ^ 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by linarith)]
  have h3 : 8 * (n : ℝ) + (2 * m - 1) ^ 2 = (4 * m + 1) ^ 2 ↔
      3 * m ^ 2 + 3 * m = 2 * (n : ℝ) :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hquad := three_mul_mWorst_sq_add n
  have hpos : 0 < m + mWorst n + 1 := by linarith [mWorst_nonneg n]
  rw [h1, h2, h3]
  constructor
  · intro h
    have hfac : 3 * (m - mWorst n) * (m + mWorst n + 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h0 <;> linarith
  · rintro rfl; exact hquad

/-- The crossover value `mWorst n` solves the Section 4 fixed-point equation
`(√(8n + (2m - 1)²) - 2m - 1) / 2 = m`. -/
theorem iMaxReal_mWorst (n : ℕ) :
    (Real.sqrt (8 * (n : ℝ) + (2 * mWorst n - 1) ^ 2) - 2 * mWorst n - 1) / 2 = mWorst n :=
  (iMaxReal_eq_self_iff (mWorst_nonneg n)).mpr rfl

/-! ### Section 7 Euler Cache Update (`partpupdateeuler[n]`) -/

/-- Computable `Nat.sqrt` formula `(Nat.sqrt (24 * n + 1) - 1) / 6` for `kmaxEuler n`. -/
def kmaxEulerNat (n : ℕ) : ℕ := (Nat.sqrt (24 * n + 1) - 1) / 6

/-- Definitional unfolding of `kmaxEulerNat`. -/
theorem kmaxEulerNat_def (n : ℕ) : kmaxEulerNat n = (Nat.sqrt (24 * n + 1) - 1) / 6 := rfl

@[simp] theorem kmaxEulerNat_zero : kmaxEulerNat 0 = 0 := by
  rw [kmaxEulerNat_def]; decide

/-- `kmaxEulerNat n` coincides with `kmaxEuler n` for all `n : ℕ`. -/
theorem kmaxEulerNat_eq (n : ℕ) : kmaxEulerNat n = kmaxEuler n := by
  have hiff (k : ℕ) : k ≤ kmaxEulerNat n ↔ k ≤ kmaxEuler n := by
    rw [kmaxEulerNat_def, ← pentagonal_neg_le_iff_le_kmaxEuler]
    have h1 : 1 ≤ Nat.sqrt (24 * n + 1) := Nat.le_sqrt.mpr (by omega)
    have hdiv : k ≤ (Nat.sqrt (24 * n + 1) - 1) / 6 ↔ 6 * k + 1 ≤ Nat.sqrt (24 * n + 1) := by
      rw [Nat.le_div_iff_mul_le (by decide), Nat.mul_comm]; omega
    have h2 := two_mul_pent_pos_lc k
    have hsq : (6 * k + 1) ^ 2 = 12 * (k * (3 * k + 1)) + 1 := by ring
    rw [hdiv, Nat.le_sqrt, ← sq, hsq]; omega
  exact le_antisymm ((hiff _).mp le_rfl) ((hiff _).mpr le_rfl)

/-- Cached array `[P(0), P(1), ..., P(n)]` computed via Euler's pentagonal recurrence
(`partpupdateeuler[n]`). -/
def eulerPArray : ℕ → Array ℕ
  | 0 => #[1]
  | n + 1 =>
    let a := eulerPArray n
    let i := n + 1
    let K := kmaxEulerNat i
    let paired : ℤ := ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k *
      ((a[i - k * (3 * k - 1) / 2]! : ℤ) + (a[i - k * (3 * k + 1) / 2]! : ℤ))
    let tail : ℤ :=
      let k := K + 1
      if k * (3 * k - 1) / 2 ≤ i then (-1 : ℤ) ^ K * (a[i - k * (3 * k - 1) / 2]! : ℤ) else 0
    a.push (-paired + tail).toNat

@[simp] theorem eulerPArray_zero : eulerPArray 0 = #[1] := rfl

private lemma eulerPArray_succ (n : ℕ) :
    eulerPArray (n + 1) =
      let a := eulerPArray n
      let i := n + 1
      let K := kmaxEulerNat i
      let paired : ℤ := ∑ k ∈ Finset.Icc 1 K, (-1 : ℤ) ^ k *
        ((a[i - k * (3 * k - 1) / 2]! : ℤ) + (a[i - k * (3 * k + 1) / 2]! : ℤ))
      let tail : ℤ :=
        let k := K + 1
        if k * (3 * k - 1) / 2 ≤ i then (-1 : ℤ) ^ K * (a[i - k * (3 * k - 1) / 2]! : ℤ) else 0
      a.push (-paired + tail).toNat := rfl

/-- Size of `eulerPArray n` is `n + 1`. -/
@[simp, grind =] theorem eulerPArray_size (n : ℕ) : (eulerPArray n).size = n + 1 := by
  induction n with
  | zero => rw [eulerPArray_zero]; rfl
  | succ n ih => rw [eulerPArray_succ]; simp [ih]

/-- Exactness of `eulerPArray n`: `(eulerPArray n)[j]! = P(j)` for all `j ≤ n`. -/
theorem eulerPArray_getElem! {n j : ℕ} (hj : j ≤ n) :
    (eulerPArray n)[j]! = Fintype.card j.Partition := by
  induction n generalizing j with
  | zero =>
    have hj0 : j = 0 := by omega
    subst hj0; rw [eulerPArray_zero]; simp [Fintype.card_unique]
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le hj with hlt | rfl
    · have hsz : j < (eulerPArray n).size := by rw [eulerPArray_size]; omega
      rw [eulerPArray_succ, getElem!_push_lt_lc _ _ hsz]; exact ih (Nat.lt_succ_iff.mp hlt)
    · have hsz : (eulerPArray n).size = n + 1 := eulerPArray_size n
      have hpush : ∀ v : ℕ, ((eulerPArray n).push v)[n + 1]! = v := fun v ↦
        (congrArg (fun k ↦ ((eulerPArray n).push v)[k]!) hsz.symm).trans (getElem!_push_eq_lc _ v)
      rw [eulerPArray_succ, hpush]
      have hpent1 : ∀ k, 1 ≤ k → 1 ≤ k * (3 * k - 1) / 2 := fun k hk ↦ by
        rcases k with _ | k'; · omega
        have : 2 ≤ (k' + 1) * (3 * (k' + 1) - 1) := by
          rw [show 3 * (k' + 1) - 1 = 3 * k' + 2 by omega]; nlinarith
        omega
      have hpent2 : ∀ k, 1 ≤ k → 1 ≤ k * (3 * k + 1) / 2 := fun k hk ↦ by
        have : 2 ≤ k * (3 * k + 1) := by nlinarith
        omega
      have hpair : ∑ k ∈ Finset.Icc 1 (kmaxEulerNat (n + 1)), (-1 : ℤ) ^ k *
            (((eulerPArray n)[n + 1 - k * (3 * k - 1) / 2]! : ℤ) +
             ((eulerPArray n)[n + 1 - k * (3 * k + 1) / 2]! : ℤ)) =
          ∑ k ∈ Finset.Icc 1 (kmaxEuler (n + 1)), (-1 : ℤ) ^ k *
            ((Fintype.card (n + 1 - k * (3 * k - 1) / 2).Partition : ℤ) +
             (Fintype.card (n + 1 - k * (3 * k + 1) / 2).Partition : ℤ)) := by
        rw [kmaxEulerNat_eq]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hp1 := hpent1 k hk1; have hp2 := hpent2 k hk1
        rw [ih (by omega), ih (by omega)]
      have htail :
          (if (kmaxEulerNat (n + 1) + 1) * (3 * (kmaxEulerNat (n + 1) + 1) - 1) / 2 ≤ n + 1 then
            (-1 : ℤ) ^ kmaxEulerNat (n + 1) *
              ((eulerPArray n)[n + 1 -
                (kmaxEulerNat (n + 1) + 1) * (3 * (kmaxEulerNat (n + 1) + 1) - 1) / 2]! : ℤ)
          else 0) =
          (if (kmaxEuler (n + 1) + 1) * (3 * (kmaxEuler (n + 1) + 1) - 1) / 2 ≤ n + 1 then
            (-1 : ℤ) ^ kmaxEuler (n + 1) *
              (Fintype.card (n + 1 -
                (kmaxEuler (n + 1) + 1) * (3 * (kmaxEuler (n + 1) + 1) - 1) / 2).Partition : ℤ)
          else 0) := by
        rw [kmaxEulerNat_eq]; split_ifs with h
        · have hp1 := hpent1 (kmaxEuler (n + 1) + 1) (by omega)
          rw [ih (by omega)]
        · rfl
      have heul := card_partition_eq_euler_kmax (n + 1)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_sub] at heul
      dsimp only at heul ⊢
      rw [hpair, htail, ← heul]
      exact Int.toNat_natCast _

/-- Computable list `[P(1), P(2), ..., P(n)]` via Euler's recurrence (`partpupdateeuler[n]`). -/
def partitionsPListEuler (n : ℕ) : List ℕ := (eulerPArray n).toList.drop 1

/-- Definitional unfolding of `partitionsPListEuler`. -/
theorem partitionsPListEuler_def (n : ℕ) :
    partitionsPListEuler n = (eulerPArray n).toList.drop 1 := rfl

/-- `partitionsPListEuler n` agrees with `partitionsPList n` for all `n : ℕ`. -/
theorem partitionsPListEuler_eq (n : ℕ) : partitionsPListEuler n = partitionsPList n := by
  refine List.ext_getElem (by simp [partitionsPListEuler_def]) fun i hi1 hi2 ↦ ?_
  have hin : i < n := by simpa [partitionsPListEuler_def] using hi1
  have hsz : 1 + i < (eulerPArray n).size := by rw [eulerPArray_size]; omega
  simp only [partitionsPListEuler_def, List.getElem_drop, Array.getElem_toList]
  rw [← getElem!_of_lt_lc _ hsz, eulerPArray_getElem! (by omega), add_comm,
    partitionsPList_getElem hi2]

/-! ### Section 7 Incremental Ewell Cache Update (`partpupdateewell[n]`) -/

/-- Starting increments and triangular offsets `(k₁, k₂, T₁, T₂)` for the incremental Ewell
cache update (`partpupdateewell[n]`, line 463), matching Mathematica's lookup table
`ks = {{9, 11, 15, 13}, {14, 10, 2, 6}, {0, 1, 6, 3}, {28, 21, 10, 15}}`. -/
def ewellStartInc (r : Fin 4) : ℕ × ℕ × ℕ × ℕ :=
  let p := ewellStartPair r
  (2 * p.1 + 9, 2 * (p.2 - p.1), p.1 * (p.1 + 1) / 2, p.2 * (p.2 + 1) / 2)

/-- Definitional unfolding of `ewellStartInc`. -/
theorem ewellStartInc_def (r : Fin 4) :
    ewellStartInc r =
      let p := ewellStartPair r
      (2 * p.1 + 9, 2 * (p.2 - p.1), p.1 * (p.1 + 1) / 2, p.2 * (p.2 + 1) / 2) := rfl

private lemma ewellStartInc_spec (r : Fin 4) :
    (ewellStartPair r).1 < (ewellStartPair r).2 ∧
      (ewellStartPair r).2 < (ewellStartPair r).1 + 8 ∧
      ((ewellStartPair r).1 * ((ewellStartPair r).1 + 1) / 2) % 4 = r.1 ∧
      ((ewellStartPair r).2 * ((ewellStartPair r).2 + 1) / 2) % 4 = r.1 := by
  fin_cases r <;> decide

private lemma tri_strictMono_lc {x y : ℕ} (hxy : x < y) :
    x * (x + 1) / 2 < y * (y + 1) / 2 := by
  have h1 := two_mul_tri_lc x; have h2 := two_mul_tri_lc y; nlinarith

private lemma ewellInc_step_sub {i k₀ t : ℕ} (hmod : (k₀ * (k₀ + 1) / 2) % 4 = i % 4)
    (hle : (k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2 ≤ i) :
    ((i - (k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2) / 4 + 1) - (2 * k₀ + 16 * t + 9) =
      if (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2 ≤ i then
        (i - (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2) / 4 + 1
      else 0 := by
  set T := (k₀ + 8 * t) * (k₀ + 8 * t + 1) / 2
  set T' := (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) / 2
  have h1 := two_mul_tri_lc (k₀ + 8 * t)
  have h2 := two_mul_tri_lc (k₀ + 8 * (t + 1))
  have h0 := two_mul_tri_lc k₀
  have hdiff_mul : (k₀ + 8 * (t + 1)) * (k₀ + 8 * (t + 1) + 1) =
      (k₀ + 8 * t) * (k₀ + 8 * t + 1) + 8 * (2 * k₀ + 16 * t + 9) := by ring
  have hbase_mul : (k₀ + 8 * t) * (k₀ + 8 * t + 1) =
      k₀ * (k₀ + 1) + 8 * (2 * k₀ * t + 8 * t ^ 2 + t) := by ring
  have hstep : T' = T + 4 * (2 * k₀ + 16 * t + 9) := by omega
  have hT_mod : T % 4 = i % 4 := by omega
  have hT'_mod : T' % 4 = i % 4 := by omega
  split_ifs <;> omega

/-- Incremental `For` loop summing the two interleaved mod-`8` triangular progressions using
1-based positions `kk1, kk2 : ℕ` (`For[k = k1, kk2 > 0, ...]; Which[kk1 > 0, ...]`). -/
def ewellTriIncLoop (a : Array ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 0
  | rem + 1, k2, k, kk1, kk2 =>
    if 0 < kk2 then
      (a[kk1 - 1]! : ℤ) + (a[kk2 - 1]! : ℤ) +
        ewellTriIncLoop a rem k2 (k + 16) (kk1 - k) (kk2 - (k2 + k))
    else if 0 < kk1 then (a[kk1 - 1]! : ℤ) else 0

@[simp] theorem ewellTriIncLoop_zero (a : Array ℕ) (k2 k kk1 kk2 : ℕ) :
    ewellTriIncLoop a 0 k2 k kk1 kk2 = 0 := rfl

private lemma ewellTriIncLoop_spec (a : Array ℕ) (i : ℕ) (r : Fin 4) (hr : r.1 = i % 4)
    (rem t k kk1 kk2 : ℕ) (hrem : t + rem = i + 1)
    (hk : k = 2 * (ewellStartPair r).1 + 16 * t + 9)
    (hkk1 : kk1 = if ((ewellStartPair r).1 + 8 * t) * ((ewellStartPair r).1 + 8 * t + 1) / 2 ≤ i
      then (i - ((ewellStartPair r).1 + 8 * t) * ((ewellStartPair r).1 + 8 * t + 1) / 2) / 4 + 1
      else 0)
    (hkk2 : kk2 = if ((ewellStartPair r).2 + 8 * t) * ((ewellStartPair r).2 + 8 * t + 1) / 2 ≤ i
      then (i - ((ewellStartPair r).2 + 8 * t) * ((ewellStartPair r).2 + 8 * t + 1) / 2) / 4 + 1
      else 0) :
    ewellTriIncLoop a rem (2 * ((ewellStartPair r).2 - (ewellStartPair r).1)) k kk1 kk2 =
      (∑ t' ∈ Finset.Ico t (i + 1),
        if ((ewellStartPair r).1 + 8 * t') * ((ewellStartPair r).1 + 8 * t' + 1) / 2 ≤ i then
          (a[(i - ((ewellStartPair r).1 + 8 * t') *
            ((ewellStartPair r).1 + 8 * t' + 1) / 2) / 4]! : ℤ)
        else 0) +
      (∑ t' ∈ Finset.Ico t (i + 1),
        if ((ewellStartPair r).2 + 8 * t') * ((ewellStartPair r).2 + 8 * t' + 1) / 2 ≤ i then
          (a[(i - ((ewellStartPair r).2 + 8 * t') *
            ((ewellStartPair r).2 + 8 * t' + 1) / 2) / 4]! : ℤ)
        else 0) := by
  set p := ewellStartPair r
  obtain ⟨hp12, hp28, hmod1, hmod2⟩ := ewellStartInc_spec r
  change p.1 < p.2 at hp12
  change p.2 < p.1 + 8 at hp28
  induction rem generalizing t k kk1 kk2 with
  | zero =>
    have ht : t = i + 1 := by omega
    subst ht; simp
  | succ rem ih =>
    have hti : t < i + 1 := by omega
    rw [ewellTriIncLoop]
    by_cases h2 : 0 < kk2
    · rw [ite_eq_left h2]
      have hT2 : (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2 ≤ i := by
        by_contra hnot; rw [ite_eq_right hnot] at hkk2; omega
      have hT1 : (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2 ≤ i :=
        (tri_strictMono_lc (by omega : p.1 + 8 * t < p.2 + 8 * t)).le.trans hT2
      have hkk1_val : kk1 = (i - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4 + 1 := by
        rw [hkk1, ite_eq_left hT1]
      have hkk2_val : kk2 = (i - (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2) / 4 + 1 := by
        rw [hkk2, ite_eq_left hT2]
      have hsub1 : kk1 - k =
          if (p.1 + 8 * (t + 1)) * (p.1 + 8 * (t + 1) + 1) / 2 ≤ i then
            (i - (p.1 + 8 * (t + 1)) * (p.1 + 8 * (t + 1) + 1) / 2) / 4 + 1
          else 0 := by
        rw [hkk1_val, hk]
        exact ewellInc_step_sub (hr ▸ hmod1) hT1
      have hsub2 : kk2 - (2 * (p.2 - p.1) + k) =
          if (p.2 + 8 * (t + 1)) * (p.2 + 8 * (t + 1) + 1) / 2 ≤ i then
            (i - (p.2 + 8 * (t + 1)) * (p.2 + 8 * (t + 1) + 1) / 2) / 4 + 1
          else 0 := by
        rw [hkk2_val, show 2 * (p.2 - p.1) + k = 2 * p.2 + 16 * t + 9 by omega]
        exact ewellInc_step_sub (hr ▸ hmod2) hT2
      have hih := ih (t + 1) (k + 16) (kk1 - k) (kk2 - (2 * (p.2 - p.1) + k))
        (by omega) (by omega) hsub1 hsub2
      rw [hih, Finset.sum_eq_sum_Ico_succ_bot hti, Finset.sum_eq_sum_Ico_succ_bot hti,
        ite_eq_left hT1, ite_eq_left hT2,
        show kk1 - 1 = (i - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4 by omega,
        show kk2 - 1 = (i - (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2) / 4 by omega]
      ring
    · rw [ite_eq_right h2]
      have hnot2 : ¬ (p.2 + 8 * t) * (p.2 + 8 * t + 1) / 2 ≤ i := fun hT2 ↦ by
        rw [ite_eq_left hT2] at hkk2; omega
      have htail1 : ∑ t' ∈ Finset.Ico (t + 1) (i + 1),
          (if (p.1 + 8 * t') * (p.1 + 8 * t' + 1) / 2 ≤ i then
            (a[(i - (p.1 + 8 * t') * (p.1 + 8 * t' + 1) / 2) / 4]! : ℤ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_
        have hlt_t' : t + 1 ≤ t' := (Finset.mem_Ico.mp ht').1
        have hlt_tri := tri_strictMono_lc (by omega : p.2 + 8 * t < p.1 + 8 * t')
        exact ite_eq_right (fun h ↦ hnot2 (hlt_tri.le.trans h))
      have htail2 : ∑ t' ∈ Finset.Ico (t + 1) (i + 1),
          (if (p.2 + 8 * t') * (p.2 + 8 * t' + 1) / 2 ≤ i then
            (a[(i - (p.2 + 8 * t') * (p.2 + 8 * t' + 1) / 2) / 4]! : ℤ)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun t' ht' ↦ ?_
        have hlt_t' : t + 1 ≤ t' := (Finset.mem_Ico.mp ht').1
        have hlt_tri := tri_strictMono_lc (by omega : p.2 + 8 * t < p.2 + 8 * t')
        exact ite_eq_right (fun h ↦ hnot2 (hlt_tri.le.trans h))
      rw [Finset.sum_eq_sum_Ico_succ_bot hti, Finset.sum_eq_sum_Ico_succ_bot hti,
        htail1, htail2, ite_eq_right hnot2, add_zero, add_zero]
      by_cases hT1 : (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2 ≤ i
      · have hkk1_val : kk1 = (i - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4 + 1 := by
          rw [hkk1, ite_eq_left hT1]
        rw [ite_eq_left (by omega : 0 < kk1), ite_eq_left hT1,
          show kk1 - 1 = (i - (p.1 + 8 * t) * (p.1 + 8 * t + 1) / 2) / 4 by omega, add_zero]
      · have hkk1_val : kk1 = 0 := by rw [hkk1, ite_eq_right hT1]
        rw [ite_eq_right (by omega : ¬ 0 < kk1), ite_eq_right hT1, add_zero]

/-- Incremental triangular sum in Ewell's recurrence (`partpupdateewell[n]`, lines 466–469). -/
def ewellTriInc (a : Array ℕ) (i : ℕ) : ℤ :=
  let s := ewellStartInc ⟨i % 4, Nat.mod_lt i (by decide)⟩
  let kk1 := if s.2.2.1 ≤ i then (i - s.2.2.1) / 4 + 1 else 0
  let kk2 := if s.2.2.2 ≤ i then (i - s.2.2.2) / 4 + 1 else 0
  ewellTriIncLoop a (i + 1) s.2.1 s.1 kk1 kk2

/-- Definitional unfolding of `ewellTriInc`. -/
theorem ewellTriInc_def (a : Array ℕ) (i : ℕ) :
    ewellTriInc a i =
      let s := ewellStartInc ⟨i % 4, Nat.mod_lt i (by decide)⟩
      let kk1 := if s.2.2.1 ≤ i then (i - s.2.2.1) / 4 + 1 else 0
      let kk2 := if s.2.2.2 ≤ i then (i - s.2.2.2) / 4 + 1 else 0
      ewellTriIncLoop a (i + 1) s.2.1 s.1 kk1 kk2 := rfl

private lemma ewellTriBranch_eq_range_succ (a : Array ℕ) (i b : ℕ) :
    ewellTriBranch a i b (kmaxEwellTriNat i) =
      ∑ t ∈ Finset.range (i + 1),
        if (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i then
          (a[(i - (b + 8 * t) * (b + 8 * t + 1) / 2) / 4]! : ℤ)
        else 0 := by
  rw [ewellTriBranch_def, kmaxEwellTriNat_eq]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (kmaxEwellTri_le i)))
    fun t _ hnot ↦ ?_
  rw [Finset.mem_range, not_lt] at hnot
  have hgt : ¬ (b + 8 * t) * (b + 8 * t + 1) / 2 ≤ i := by
    rw [tri_le_iff_le_kmaxEwellTri]; omega
  exact ite_eq_right hgt

/-- Exactness of `ewellTriInc`: matches `s₁ + s₂` in `ewellPArray` for all `a : Array ℕ` and
`i : ℕ`. -/
theorem ewellTriInc_eq (a : Array ℕ) (i : ℕ) :
    ewellTriInc a i =
      ewellTriBranch a i (ewellStartPair ⟨i % 4, Nat.mod_lt i (by decide)⟩).1
        (kmaxEwellTriNat i) +
      ewellTriBranch a i (ewellStartPair ⟨i % 4, Nat.mod_lt i (by decide)⟩).2
        (kmaxEwellTriNat i) := by
  set r : Fin 4 := ⟨i % 4, Nat.mod_lt i (by decide)⟩
  have hspec := ewellTriIncLoop_spec a i r rfl (i + 1) 0
    (2 * (ewellStartPair r).1 + 9)
    (if (ewellStartPair r).1 * ((ewellStartPair r).1 + 1) / 2 ≤ i then
      (i - (ewellStartPair r).1 * ((ewellStartPair r).1 + 1) / 2) / 4 + 1 else 0)
    (if (ewellStartPair r).2 * ((ewellStartPair r).2 + 1) / 2 ≤ i then
      (i - (ewellStartPair r).2 * ((ewellStartPair r).2 + 1) / 2) / 4 + 1 else 0)
    (zero_add _) (by simp) (by simp) (by simp)
  rw [Nat.Ico_zero_eq_range, ← ewellTriBranch_eq_range_succ, ← ewellTriBranch_eq_range_succ]
    at hspec
  exact hspec

/-- Cached array `[P(0), P(1), ..., P(n)]` computed via Ewell's incremental mod-`4` recurrence
(`partpupdateewell[n]`, lines 461–470). -/
def ewellPArrayInc : ℕ → Array ℕ
  | 0 => #[1]
  | n + 1 =>
    let a := ewellPArrayInc n
    let i := n + 1
    let triSum := ewellTriInc a i
    let sqSum : ℤ := ∑ k ∈ Finset.Icc 1 (kmaxEwellSqNat i),
      (-1 : ℤ) ^ k * (a[i - 2 * k ^ 2]! : ℤ)
    a.push (triSum - 2 * sqSum).toNat

@[simp] theorem ewellPArrayInc_zero : ewellPArrayInc 0 = #[1] := rfl

/-- `ewellPArrayInc n` agrees with `ewellPArray n` for all `n : ℕ`. -/
theorem ewellPArrayInc_eq (n : ℕ) : ewellPArrayInc n = ewellPArray n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [ewellPArrayInc, ewellPArray_succ, ih, ewellTriInc_eq]

/-- Computable list `[P(1), P(2), ..., P(n)]` via Ewell's incremental cache update
(`partpupdateewell[n]`, lines 461–470). -/
def partitionsPListInc (n : ℕ) : List ℕ := (ewellPArrayInc n).toList.drop 1

/-- Definitional unfolding of `partitionsPListInc`. -/
theorem partitionsPListInc_def (n : ℕ) :
    partitionsPListInc n = (ewellPArrayInc n).toList.drop 1 := rfl

/-- `partitionsPListInc n` agrees with `partitionsPList n` for all `n : ℕ`. -/
theorem partitionsPListInc_eq (n : ℕ) : partitionsPListInc n = partitionsPList n := by
  rw [partitionsPListInc_def, ewellPArrayInc_eq, partitionsPList_def]

/-! ### Discrete Cauchy Convolution (`ListConvolve[a, b, {1, 1}, 0]`) -/

/-- Discrete Cauchy convolution of length `k`: entry `t < k` equals
`∑_{j=0}^t a[j]! * b[t - j]!`, matching `ListConvolve[a, b, {1, 1}, 0]`. -/
def listConvolve (a b : Array ℕ) (k : ℕ) : Array ℕ :=
  Array.ofFn fun t : Fin k ↦ ∑ j ∈ Finset.range (t.1 + 1), a[j]! * b[t.1 - j]!

/-- Definitional unfolding of `listConvolve`. -/
theorem listConvolve_def (a b : Array ℕ) (k : ℕ) :
    listConvolve a b k =
      Array.ofFn fun t : Fin k ↦ ∑ j ∈ Finset.range (t.1 + 1), a[j]! * b[t.1 - j]! := rfl

/-- Size of `listConvolve a b k` is `k`. -/
@[simp, grind =] theorem listConvolve_size (a b : Array ℕ) (k : ℕ) :
    (listConvolve a b k).size = k := by simp [listConvolve_def]

/-- Indexed lookup for `listConvolve`. -/
theorem listConvolve_getElem (a b : Array ℕ) (k : ℕ) {t : ℕ}
    (ht : t < (listConvolve a b k).size) :
    (listConvolve a b k)[t] = ∑ j ∈ Finset.range (t + 1), a[j]! * b[t - j]! := by
  simp only [listConvolve_def, Array.getElem_ofFn]

/-- Defaulted lookup for `listConvolve` at `t < k`. -/
theorem listConvolve_getElem! (a b : Array ℕ) {k t : ℕ} (ht : t < k) :
    (listConvolve a b k)[t]! = ∑ j ∈ Finset.range (t + 1), a[j]! * b[t - j]! := by
  rw [getElem!_of_lt_lc _ (by simp [ht]), listConvolve_getElem]

/-- Convolution entry matching the inner sum of `card_exactParts_eq_card_partition_add_sum_iMaxNat`
at index `t = p - m * (i + 1) - i * (i + 1) / 2`. -/
theorem listConvolve_eq_inner_sum {temp pArr : Array ℕ} {kmax p m i : ℕ}
    (hi : 1 ≤ i) (ht : p - m * (i + 1) - i * (i + 1) / 2 < kmax)
    (hle : m * (i + 1) + i * (i + 1) / 2 ≤ p)
    (htemp : ∀ j ≤ p - m * (i + 1) - i * (i + 1) / 2, temp[j]! = #(exactParts (j + i) i))
    (hpArr : ∀ r ≤ p - m * (i + 1) - i * (i + 1) / 2, pArr[r]! = Fintype.card r.Partition) :
    ((listConvolve temp pArr kmax)[p - m * (i + 1) - i * (i + 1) / 2]! : ℤ) =
      ∑ k ∈ Finset.Icc (i * (i + 1) / 2) (p - m * (i + 1)),
        (#(exactParts (k - i * (i - 1) / 2) i) : ℤ) *
          (Fintype.card (p - k - m * (i + 1)).Partition : ℤ) := by
  set kmin := i * (i + 1) / 2
  set t := p - m * (i + 1) - kmin
  rw [listConvolve_getElem! temp pArr ht, Nat.cast_sum]
  have htri_diff : i * (i - 1) / 2 + i = kmin := by
    have h1 := two_mul_tri_lc i
    have h2 : 2 * (i * (i - 1) / 2) = i * (i - 1) := by
      rcases i with _ | j; · omega
      simpa [Nat.mul_comm] using two_mul_tri_lc j
    have hm : i * (i + 1) = i * (i - 1) + 2 * i := by
      rcases i with _ | j; · omega
      simp only [Nat.add_sub_cancel]; ring
    omega
  refine Finset.sum_nbij' (· + kmin) (· - kmin)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Icc]; omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega)
    (fun _ _ ↦ by omega)
    (fun k hk ↦ by rw [Finset.mem_Icc] at hk; omega)
    (fun j hj ↦ ?_)
  rw [Finset.mem_range] at hj
  rw [Nat.cast_mul, htemp j (by omega), hpArr (t - j) (by omega)]
  have h1 : j + kmin - i * (i - 1) / 2 = j + i := by omega
  have h2 : p - (j + kmin) - m * (i + 1) = t - j := by omega
  rw [h1, h2]

/-! ### Section 7 `partitionsinpartsplist1[n]` (`ListConvolve` Optimization) -/

/-- Computable ceiling `⌈mWorst n⌉` via `Nat.sqrt`: takes `k = (Nat.sqrt (24n + 9) - 3) / 6` and
returns `k` when `2n ≤ 3k(k + 1)` and `k + 1` otherwise. -/
def mWorstCeilNat (n : ℕ) : ℕ :=
  let k := (Nat.sqrt (24 * n + 9) - 3) / 6
  if 2 * n ≤ 3 * k * (k + 1) then k else k + 1

/-- Definitional unfolding of `mWorstCeilNat`. -/
theorem mWorstCeilNat_def (n : ℕ) :
    mWorstCeilNat n =
      let k := (Nat.sqrt (24 * n + 9) - 3) / 6
      if 2 * n ≤ 3 * k * (k + 1) then k else k + 1 := rfl

private lemma mWorst_le_natCast_iff (n m : ℕ) :
    mWorst n ≤ (m : ℝ) ↔ 2 * n ≤ 3 * m * (m + 1) := by
  have hquad := three_mul_mWorst_sq_add n
  have hpos : 0 < (m : ℝ) + mWorst n + 1 := by
    linarith [mWorst_nonneg n, Nat.cast_nonneg (α := ℝ) m]
  have hfac : 3 * ((m : ℝ) - mWorst n) * ((m : ℝ) + mWorst n + 1) =
      3 * ((m : ℝ) * ((m : ℝ) + 1)) - 2 * (n : ℝ) := by linarith
  have hiff : mWorst n ≤ (m : ℝ) ↔ 2 * (n : ℝ) ≤ 3 * ((m : ℝ) * ((m : ℝ) + 1)) := by
    rw [← sub_nonneg, ← mul_nonneg_iff_of_pos_right hpos,
      ← mul_nonneg_iff_of_pos_left (by norm_num : (0 : ℝ) < 3), ← mul_assoc, hfac, sub_nonneg]
  rw [hiff, ← mul_assoc]
  exact ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩

/-- `mWorstCeilNat n` equals `⌈mWorst n⌉` for all `n : ℕ`. -/
theorem mWorstCeilNat_eq_ceil (n : ℕ) : (mWorstCeilNat n : ℤ) = ⌈mWorst n⌉ := by
  rw [mWorstCeilNat_def]
  set s := Nat.sqrt (24 * n + 9)
  set k := (s - 3) / 6
  have hs3 : 3 ≤ s := Nat.le_sqrt.mpr (by omega)
  have hlo_s : 6 * k + 3 ≤ s := by omega
  have hhi_s : s < 6 * (k + 1) + 3 := by omega
  have hlo_sq : (6 * k + 3) ^ 2 ≤ 24 * n + 9 :=
    (Nat.pow_le_pow_left hlo_s 2).trans (by rw [sq]; exact Nat.sqrt_le (24 * n + 9))
  have hhi_sq : 24 * n + 9 < (6 * (k + 1) + 3) ^ 2 := by
    have hlt := Nat.lt_succ_sqrt (24 * n + 9)
    have hle : s + 1 ≤ 6 * (k + 1) + 3 := by omega
    calc 24 * n + 9 < (s + 1) * (s + 1) := hlt
      _ = (s + 1) ^ 2 := (sq _).symm
      _ ≤ (6 * (k + 1) + 3) ^ 2 := Nat.pow_le_pow_left hle 2
  have hlo : 3 * k * (k + 1) ≤ 2 * n := by nlinarith
  have hhi : 2 * n < 3 * (k + 1) * (k + 2) := by nlinarith
  symm; dsimp only; split_ifs with hle
  · rw [Int.ceil_eq_iff, Int.cast_natCast]
    refine ⟨?_, (mWorst_le_natCast_iff n k).mpr hle⟩
    rcases k with _ | j
    · simp only [Nat.cast_zero, zero_sub]; linarith [mWorst_nonneg n]
    · have hlt : ¬ 2 * n ≤ 3 * j * (j + 1) := by nlinarith
      have hgt : (j : ℝ) < mWorst n := not_le.mp (mt (mWorst_le_natCast_iff n j).mp hlt)
      push_cast; linarith
  · rw [Int.ceil_eq_iff, Int.cast_natCast]
    refine ⟨?_, (mWorst_le_natCast_iff n (k + 1)).mpr (by nlinarith)⟩
    have hgt : (k : ℝ) < mWorst n := not_le.mp (mt (mWorst_le_natCast_iff n k).mp hle)
    push_cast; linarith

private lemma mWorstCeilNat_le (n : ℕ) : mWorstCeilNat n ≤ n := by
  have h : ⌈mWorst n⌉ ≤ (n : ℤ) := Int.ceil_le.mpr (by
    rw [Int.cast_natCast]; exact (mWorst_le_natCast_iff n n).mpr (by nlinarith))
  rw [← mWorstCeilNat_eq_ceil] at h; exact_mod_cast h

/-- Above `mWorstCeilNat n + 1`, the outer Algorithm 2 summation bound satisfies
`iMaxNat n m ≤ mWorstCeilNat n`. -/
theorem iMaxNat_le_mWorstCeilNat {n m : ℕ} (hm : mWorstCeilNat n + 1 ≤ m) :
    iMaxNat n m ≤ mWorstCeilNat n := by
  have hmw : mWorst n ≤ (mWorstCeilNat n : ℝ) := by
    have h := Int.le_ceil (mWorst n)
    rw [← mWorstCeilNat_eq_ceil, Int.cast_natCast] at h; exact h
  have h1 : mWorst n ≤ (m : ℝ) := hmw.trans (Nat.cast_le.mpr (by omega))
  exact Nat.cast_le.mp ((iMaxNat_le_mWorst_of_mWorst_le h1).trans hmw)

/-- Strided range update adding `sign * conv[n - m * (i + 1) - kmin]!` into `res` for
`m, m + 1, ..., m + count - 1`. -/
def addConvRangeN (res : Array ℤ) (conv : Array ℕ) (n i kmin : ℕ) (sign : ℤ) :
    ℕ → ℕ → Array ℤ
  | _, 0 => res
  | m, count + 1 =>
    let res' := res.setIfInBounds (m - 1)
      (res[m - 1]! + sign * (conv[n - m * (i + 1) - kmin]! : ℤ))
    addConvRangeN res' conv n i kmin sign (m + 1) count

private lemma addConvRangeN_size (res : Array ℤ) (conv : Array ℕ) (n i kmin : ℕ) (sign : ℤ)
    (m count : ℕ) : (addConvRangeN res conv n i kmin sign m count).size = res.size := by
  induction count generalizing res m with
  | zero => rfl
  | succ count ih => rw [addConvRangeN, ih, Array.size_setIfInBounds]

private lemma addConvRangeN_getElem! (res : Array ℤ) (conv : Array ℕ) (n i kmin : ℕ) (sign : ℤ)
    (m₀ count : ℕ) (hm₀ : 1 ≤ m₀) {q : ℕ} (hq : q < res.size) :
    (addConvRangeN res conv n i kmin sign m₀ count)[q]! = res[q]! +
      if m₀ ≤ q + 1 ∧ q + 1 < m₀ + count then
        sign * (conv[n - (q + 1) * (i + 1) - kmin]! : ℤ)
      else 0 := by
  induction count generalizing res m₀ with
  | zero => simp [addConvRangeN]
  | succ count ih =>
    rw [addConvRangeN]
    set res' := res.setIfInBounds (m₀ - 1)
      (res[m₀ - 1]! + sign * (conv[n - m₀ * (i + 1) - kmin]! : ℤ))
    rw [ih res' (m₀ + 1) (by omega) (by rw [Array.size_setIfInBounds]; exact hq)]
    by_cases hqm : q = m₀ - 1
    · subst hqm
      have hne : ¬ (m₀ + 1 ≤ m₀ - 1 + 1 ∧ m₀ - 1 + 1 < m₀ + 1 + count) := by omega
      have hin : m₀ ≤ m₀ - 1 + 1 ∧ m₀ - 1 + 1 < m₀ + (count + 1) := by omega
      rw [getElem!_setIfInBounds_self_lc res hq, ite_eq_right hne, ite_eq_left hin, add_zero,
        show m₀ - 1 + 1 = m₀ by omega]
    · rw [getElem!_setIfInBounds_ne_lc res (Ne.symm hqm)]
      congr 1; apply if_congr _ rfl rfl; omega

/-- Outer loop of `partitionsinpartsplist1[n]` over `i = 1 .. mmax - 1`, recording `P(n, i)`
and adding `(-1)^i * conv` into indices `mmax .. pmax`. -/
def pListNConvolveLoop (n mmax : ℕ) (pArr : Array ℕ) :
    ℕ → ℕ → Array ℕ → Array ℤ → Array ℤ
  | _, 0, _, res => res
  | i, rem + 1, temp, res =>
    let temp' := if 1 < i then dpPass i n temp else temp
    let res₁ := res.setIfInBounds (i - 1) (temp'[n - i]! : ℤ)
    let kmin := i * (i + 1) / 2
    let res₂ :=
      if mmax * (i + 1) + kmin ≤ n then
        let kmax := n + 1 - mmax * (i + 1) - kmin
        let conv := listConvolve temp' pArr kmax
        let pmax := (n - kmin) / (i + 1)
        addConvRangeN res₁ conv n i kmin ((-1 : ℤ) ^ i) mmax (pmax + 1 - mmax)
      else res₁
    pListNConvolveLoop n mmax pArr (i + 1) rem temp' res₂

/-- Faithful implementation of Mathematica's `partitionsinpartsplist1[n]` (lines 500–511):
computes `[P(n, 1), P(n, 2), ..., P(n, n)]` by splitting at `mmax = ⌈mWorst n⌉ + 1`, using
`dpPass` for `m < mmax` and `listConvolve` with `ewellPArray (n - mmax)` for `m ≥ mmax`. -/
def partitionsInPartsPListNConvolve (n : ℕ) : List ℕ :=
  let mmax := mWorstCeilNat n + 1
  let pArr := ewellPArray (n - mmax)
  let initRes : Array ℤ := Array.ofFn fun idx : Fin n ↦
    if mmax ≤ idx.1 + 1 then (pArr[n - (idx.1 + 1)]! : ℤ) else 0
  let finalRes := pListNConvolveLoop n mmax pArr 1 (mmax - 1) (Array.replicate (n + 1) 1) initRes
  finalRes.toList.map Int.toNat

/-- Definitional unfolding of `partitionsInPartsPListNConvolve`. -/
theorem partitionsInPartsPListNConvolve_def (n : ℕ) :
    partitionsInPartsPListNConvolve n =
      let mmax := mWorstCeilNat n + 1
      let pArr := ewellPArray (n - mmax)
      let initRes : Array ℤ := Array.ofFn fun idx : Fin n ↦
        if mmax ≤ idx.1 + 1 then (pArr[n - (idx.1 + 1)]! : ℤ) else 0
      let finalRes :=
        pListNConvolveLoop n mmax pArr 1 (mmax - 1) (Array.replicate (n + 1) 1) initRes
      finalRes.toList.map Int.toNat := rfl

private lemma pListNConvolveLoop_spec (n mmax : ℕ) (hmmax : 1 ≤ mmax) (hmmax_le : mmax - 1 ≤ n)
    (pArr : Array ℕ) (hpArr : ∀ r ≤ n - mmax, pArr[r]! = Fintype.card r.Partition)
    (i rem : ℕ) (hi : 1 ≤ i) (hirem : i + rem = mmax)
    (temp : Array ℕ) (htemp_sz : temp.size = n + 1)
    (htemp : ∀ p ≤ n, temp[p]! = if i = 1 then 1 else #(exactParts (p + (i - 1)) (i - 1)))
    (res : Array ℤ) (hres_sz : res.size = n)
    (hres_lo : ∀ q < n, q + 1 < i → res[q]! = (#(exactParts n (q + 1)) : ℤ))
    (hres_hi : ∀ q < n, mmax ≤ q + 1 →
      res[q]! = (Fintype.card (n - (q + 1)).Partition : ℤ) +
        ∑ j ∈ Finset.Icc 1 (min (i - 1) (iMaxNat n (q + 1))), (-1 : ℤ) ^ j *
          ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (n - (q + 1) * (j + 1)),
            (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
              (Fintype.card (n - k - (q + 1) * (j + 1)).Partition : ℤ)) :
    let out := pListNConvolveLoop n mmax pArr i rem temp res
    out.size = n ∧
      (∀ q < n, q + 1 < mmax → out[q]! = (#(exactParts n (q + 1)) : ℤ)) ∧
      (∀ q < n, mmax ≤ q + 1 →
        out[q]! = (Fintype.card (n - (q + 1)).Partition : ℤ) +
          ∑ j ∈ Finset.Icc 1 (min (mmax - 1) (iMaxNat n (q + 1))), (-1 : ℤ) ^ j *
            ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (n - (q + 1) * (j + 1)),
              (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
                (Fintype.card (n - k - (q + 1) * (j + 1)).Partition : ℤ)) := by
  induction rem generalizing i temp res with
  | zero =>
    have him : i = mmax := by omega
    subst him; exact ⟨hres_sz, hres_lo, hres_hi⟩
  | succ rem ih =>
    rw [pListNConvolveLoop]; dsimp only
    set temp' := if 1 < i then dpPass i n temp else temp
    have htemp'_sz : temp'.size = n + 1 := by
      dsimp only [temp']; split_ifs <;> simp [htemp_sz]
    have htemp' : ∀ p ≤ n, temp'[p]! = #(exactParts (p + i) i) := by
      intro p hp; dsimp only [temp']; split_ifs with hi1
      · refine dpPass_spec hi (by omega) (fun r hr ↦ ?_) p hp
        simpa [show i ≠ 1 by omega] using htemp r hr
      · have hi_eq : i = 1 := by omega
        subst hi_eq; simpa [card_exactParts_one] using htemp p hp
    set res₁ := res.setIfInBounds (i - 1) (temp'[n - i]! : ℤ)
    have hres₁_sz : res₁.size = n := by rw [Array.size_setIfInBounds, hres_sz]
    set kmin := i * (i + 1) / 2
    set res₂ := if mmax * (i + 1) + kmin ≤ n then
        let kmax := n + 1 - mmax * (i + 1) - kmin
        let conv := listConvolve temp' pArr kmax
        let pmax := (n - kmin) / (i + 1)
        addConvRangeN res₁ conv n i kmin ((-1 : ℤ) ^ i) mmax (pmax + 1 - mmax)
      else res₁
    have hres₂_sz : res₂.size = n := by
      dsimp only [res₂]; split_ifs
      · rw [addConvRangeN_size, hres₁_sz]
      · exact hres₁_sz
    have hres₂_lo : ∀ q < n, q + 1 < i + 1 → res₂[q]! = (#(exactParts n (q + 1)) : ℤ) := by
      intro q hq hqi
      have hres₂_eq : res₂[q]! = res₁[q]! := by
        dsimp only [res₂]; split_ifs
        · rw [addConvRangeN_getElem! _ _ _ _ _ _ _ _ hmmax (by omega)]
          have hnot : ¬ (mmax ≤ q + 1 ∧ q + 1 < mmax + ((n - kmin) / (i + 1) + 1 - mmax)) := by
            omega
          rw [ite_eq_right hnot, add_zero]
        · rfl
      rw [hres₂_eq]; dsimp only [res₁]
      by_cases hqe : q = i - 1
      · subst hqe
        rw [getElem!_setIfInBounds_self_lc res (by omega), htemp' (n - i) (by omega),
          Nat.sub_add_cancel (by omega), show i - 1 + 1 = i by omega]
      · rw [getElem!_setIfInBounds_ne_lc res (Ne.symm hqe)]
        exact hres_lo q hq (by omega)
    have hres₂_hi : ∀ q < n, mmax ≤ q + 1 →
        res₂[q]! = (Fintype.card (n - (q + 1)).Partition : ℤ) +
          ∑ j ∈ Finset.Icc 1 (min i (iMaxNat n (q + 1))), (-1 : ℤ) ^ j *
            ∑ k ∈ Finset.Icc (j * (j + 1) / 2) (n - (q + 1) * (j + 1)),
              (#(exactParts (k - j * (j - 1) / 2) j) : ℤ) *
                (Fintype.card (n - k - (q + 1) * (j + 1)).Partition : ℤ) := by
      intro q hq hqm
      set m := q + 1
      have hres₁_eq : res₁[q]! = res[q]! :=
        getElem!_setIfInBounds_ne_lc res (by omega) _
      have hkmin1 : 1 ≤ kmin := one_le_tri_lc hi
      have hle_iff : i ≤ iMaxNat n m ↔ m * (i + 1) + kmin ≤ n := by
        rw [le_iMaxNat_iff (by omega : m ≤ n)]; omega
      by_cases him : i ≤ iMaxNat n m
      · have hcond_m : m * (i + 1) + kmin ≤ n := hle_iff.mp him
        have hcond_mmax : mmax * (i + 1) + kmin ≤ n := by nlinarith
        have hdiv : m ≤ (n - kmin) / (i + 1) :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
        have hdiv_mmax : mmax ≤ (n - kmin) / (i + 1) := hqm.trans hdiv
        have hin : mmax ≤ m ∧ m < mmax + ((n - kmin) / (i + 1) + 1 - mmax) := by omega
        have hres₂_eq : res₂[q]! = res[q]! + (-1 : ℤ) ^ i *
            ((listConvolve temp' pArr (n + 1 - mmax * (i + 1) - kmin))[n - m * (i + 1) - kmin]! :
              ℤ) := by
          have hite1 : (if mmax * (i + 1) + kmin ≤ n then
              let kmax := n + 1 - mmax * (i + 1) - kmin
              let conv := listConvolve temp' pArr kmax
              let pmax := (n - kmin) / (i + 1)
              addConvRangeN res₁ conv n i kmin ((-1 : ℤ) ^ i) mmax (pmax + 1 - mmax)
            else res₁) =
            addConvRangeN res₁ (listConvolve temp' pArr (n + 1 - mmax * (i + 1) - kmin))
              n i kmin ((-1 : ℤ) ^ i) mmax ((n - kmin) / (i + 1) + 1 - mmax) :=
            ite_eq_left hcond_mmax
          have hstep := addConvRangeN_getElem! res₁
            (listConvolve temp' pArr (n + 1 - mmax * (i + 1) - kmin))
            n i kmin ((-1 : ℤ) ^ i) mmax ((n - kmin) / (i + 1) + 1 - mmax) hmmax
            (by omega : q < res₁.size)
          have hite2 : (if mmax ≤ q + 1 ∧ q + 1 < mmax + ((n - kmin) / (i + 1) + 1 - mmax) then
              (-1 : ℤ) ^ i *
                ((listConvolve temp' pArr (n + 1 - mmax * (i + 1) - kmin))[n - (q + 1) * (i + 1) -
                  kmin]! : ℤ)
            else 0) =
            (-1 : ℤ) ^ i *
              ((listConvolve temp' pArr (n + 1 - mmax * (i + 1) - kmin))[n - m * (i + 1) - kmin]! :
                ℤ) :=
            ite_eq_left hin
          dsimp only [res₂]
          rw [hite1, hstep, hite2, hres₁_eq]
        have hmmax_le_mul : mmax ≤ m * (i + 1) :=
          hqm.trans (Nat.le_mul_of_pos_right m (by omega))
        have hlt_kmax : n - m * (i + 1) - i * (i + 1) / 2 < n + 1 - mmax * (i + 1) - kmin := by
          have hm_mul : mmax * (i + 1) ≤ m * (i + 1) := Nat.mul_le_mul_right (i + 1) hqm
          omega
        have hconv := listConvolve_eq_inner_sum (temp := temp') (pArr := pArr)
          (kmax := n + 1 - mmax * (i + 1) - kmin) (p := n) (m := m) (i := i) hi
          hlt_kmax hcond_m
          (fun j hj ↦ htemp' j (by omega))
          (fun r hr ↦ hpArr r (by omega))
        rw [hres₂_eq, hconv, hres_hi q hq hqm,
          show min i (iMaxNat n m) = i by omega,
          show min (i - 1) (iMaxNat n m) = i - 1 by omega,
          show Finset.Icc 1 i = Finset.Icc 1 (i - 1) ∪ {i} by
            ext x; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]; omega,
          Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp; omega)),
          Finset.sum_singleton, add_assoc]
      · have hnot_m : ¬ m * (i + 1) + kmin ≤ n := mt hle_iff.mpr him
        have hres₂_eq : res₂[q]! = res[q]! := by
          dsimp only [res₂]; split_ifs with hcond
          · rw [addConvRangeN_getElem! _ _ _ _ _ _ _ _ hmmax (by omega)]
            have hnot_in : ¬ (mmax ≤ m ∧ m < mmax + ((n - kmin) / (i + 1) + 1 - mmax)) := by
              intro h; have hdiv : m ≤ (n - kmin) / (i + 1) := by omega
              have hmul : m * (i + 1) ≤ n - kmin := (Nat.le_div_iff_mul_le (by omega)).mp hdiv
              omega
            rw [ite_eq_right hnot_in, add_zero, hres₁_eq]
          · exact hres₁_eq
        rw [hres₂_eq, hres_hi q hq hqm,
          show min i (iMaxNat n m) = min (i - 1) (iMaxNat n m) by omega]
    exact ih (i + 1) (by omega) (by omega) temp' htemp'_sz
      (fun p hp ↦ by rw [ite_eq_right (by omega)]; exact htemp' p hp)
      res₂ hres₂_sz hres₂_lo (fun q hq hqm ↦ by simpa using hres₂_hi q hq hqm)

/-- Exact specification for `partitionsInPartsPListNConvolve`: entry `i` equals `P(n, i + 1)`. -/
theorem partitionsInPartsPListNConvolve_eq_ofFn (n : ℕ) :
    partitionsInPartsPListNConvolve n =
      List.ofFn fun i : Fin n ↦ #(exactParts n (i.1 + 1)) := by
  rw [partitionsInPartsPListNConvolve_def]
  set mmax := mWorstCeilNat n + 1
  set pArr := ewellPArray (n - mmax)
  set initRes : Array ℤ := Array.ofFn fun idx : Fin n ↦
    if mmax ≤ idx.1 + 1 then (pArr[n - (idx.1 + 1)]! : ℤ) else 0
  have hspec := pListNConvolveLoop_spec n mmax (by omega) (by simpa [mmax] using mWorstCeilNat_le n)
    pArr (fun r hr ↦ ewellPArray_getElem! hr) 1 (mmax - 1) le_rfl (by omega)
    (Array.replicate (n + 1) 1) (by simp)
    (fun p hp ↦ by simp [getElem!_of_lt_lc _ (by simp; omega : p < (Array.replicate (n +
      1) 1).size)])
    initRes (by simp [initRes]) (fun _ _ h ↦ by omega) (fun q hq hqm ↦ by
      have hsz : q < initRes.size := by simp [initRes, hq]
      rw [getElem!_of_lt_lc _ hsz]
      simp only [initRes, Array.getElem_ofFn, hqm, ↓reduceIte, Nat.sub_self, Nat.zero_min]
      rw [Finset.Icc_eq_empty_of_lt (by omega), Finset.sum_empty, add_zero,
        ewellPArray_getElem! (by omega : n - (q + 1) ≤ n - mmax)])
  have hsz_final : (pListNConvolveLoop n mmax pArr 1 (mmax - 1)
      (Array.replicate (n + 1) 1) initRes).size = n := hspec.1
  dsimp only at hspec
  refine List.ext_getElem
    (by rw [List.length_map, Array.length_toList, List.length_ofFn]; exact hsz_final)
    fun q hq1 hq2 ↦ ?_
  have hqn : q < n := by
    have : q < (pListNConvolveLoop n mmax pArr 1 (mmax - 1)
        (Array.replicate (n + 1) 1) initRes).size := by simpa using hq1
    omega
  rw [List.getElem_map, List.getElem_ofFn, Array.getElem_toList,
    ← getElem!_of_lt_lc _ (by rw [hsz_final]; exact hqn)]
  by_cases hqm : q + 1 < mmax
  · rw [hspec.2.1 q hqn hqm, Int.toNat_natCast]
  · have hge : mmax ≤ q + 1 := not_lt.mp hqm
    have him : iMaxNat n (q + 1) ≤ mmax - 1 := by
      simpa [mmax] using iMaxNat_le_mWorstCeilNat (n := n) (m := q + 1) hge
    rw [hspec.2.2 q hqn hge, min_eq_right him,
      ← card_exactParts_eq_card_partition_add_sum_iMaxNat (by omega : q + 1 ≤ n),
      Int.toNat_natCast]

/-- `partitionsInPartsPListNConvolve n` equals `partitionsInPartsPListN n` for all `n : ℕ`. -/
theorem partitionsInPartsPListNConvolve_eq (n : ℕ) :
    partitionsInPartsPListNConvolve n = partitionsInPartsPListN n := by
  rw [partitionsInPartsPListNConvolve_eq_ofFn, partitionsInPartsPListN_eq_ofFn]

/-- Convolution length `kmax_i` at outer iteration `i` of `partitionsInPartsPListNConvolve n`. -/
def pListNConvolveKmax (n i : ℕ) : ℕ :=
  let mmax := mWorstCeilNat n + 1
  let kmin := i * (i + 1) / 2
  if mmax * (i + 1) + kmin ≤ n then n + 1 - mmax * (i + 1) - kmin else 0

/-- Definitional unfolding of `pListNConvolveKmax`. -/
theorem pListNConvolveKmax_def (n i : ℕ) :
    pListNConvolveKmax n i =
      let mmax := mWorstCeilNat n + 1
      let kmin := i * (i + 1) / 2
      if mmax * (i + 1) + kmin ≤ n then n + 1 - mmax * (i + 1) - kmin else 0 := rfl

/-- Total DP update + convolution length work of `partitionsInPartsPListNConvolve n`. -/
def pListNConvolveWork (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (mWorstCeilNat n), ((n + 1 - i) + pListNConvolveKmax n i)

/-- Definitional unfolding of `pListNConvolveWork`. -/
theorem pListNConvolveWork_def (n : ℕ) :
    pListNConvolveWork n =
      ∑ i ∈ Finset.Icc 1 (mWorstCeilNat n), ((n + 1 - i) + pListNConvolveKmax n i) := rfl

/-- FFT-modeled cost (`O(L log L)` per `ListConvolve` plus DP updates) of
`partitionsInPartsPListNConvolve n`. -/
noncomputable def pListNConvolveFFTCost (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 (mWorstCeilNat n),
    (((n + 1 - i : ℕ) : ℝ) +
      (pListNConvolveKmax n i : ℝ) * Real.log ((pListNConvolveKmax n i : ℝ) + 2))

/-- Definitional unfolding of `pListNConvolveFFTCost`. -/
theorem pListNConvolveFFTCost_def (n : ℕ) :
    pListNConvolveFFTCost n =
      ∑ i ∈ Finset.Icc 1 (mWorstCeilNat n),
        (((n + 1 - i : ℕ) : ℝ) +
          (pListNConvolveKmax n i : ℝ) * Real.log ((pListNConvolveKmax n i : ℝ) + 2)) := rfl

/-- Total FFT-modeled convolution cost of `partitionsInPartsPListNConvolve n` including the
`O(n^{3/2})` Ewell cache precomputation `ewellPListSteps (n - (mWorstCeilNat n + 1))`. -/
noncomputable def pListNConvolveWithCacheCost (n : ℕ) : ℝ :=
  pListNConvolveFFTCost n + (ewellPListSteps (n - (mWorstCeilNat n + 1)) : ℝ)

/-- Definitional unfolding of `pListNConvolveWithCacheCost`. -/
theorem pListNConvolveWithCacheCost_def (n : ℕ) :
    pListNConvolveWithCacheCost n =
      pListNConvolveFFTCost n + (ewellPListSteps (n - (mWorstCeilNat n + 1)) : ℝ) := rfl

private lemma mWorstCeilNat_le_two_sqrt {n : ℕ} (hn : 1 ≤ n) :
    (mWorstCeilNat n : ℝ) ≤ 2 * Real.sqrt n := by
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hsq : Real.sqrt (2 / 3 : ℝ) ≤ 1 := by rw [Real.sqrt_le_iff]; constructor <;> norm_num
  have hceil : (mWorstCeilNat n : ℝ) < mWorst n + 1 := by
    have h := Int.ceil_lt_add_one (mWorst n)
    rw [← mWorstCeilNat_eq_ceil, Int.cast_natCast] at h; exact h
  have hmw := (mWorst_le_sqrt n).trans (mul_le_mul_of_nonneg_right hsq (Real.sqrt_nonneg n))
  linarith

/-- Total DP + linear-length work of `partitionsInPartsPListNConvolve n` is `O(n^{3/2})`. -/
theorem pListNConvolveWork_isBigO :
    (fun n ↦ (pListNConvolveWork n : ℝ)) =O[Filter.atTop] fun n ↦ (n : ℝ) ^ (3 / 2 : ℝ) := by
  rw [Asymptotics.isBigO_iff]; refine ⟨4, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]
  have hsum : pListNConvolveWork n ≤ mWorstCeilNat n * (2 * n) := by
    rw [pListNConvolveWork_def]
    calc ∑ i ∈ Finset.Icc 1 (mWorstCeilNat n), ((n + 1 - i) + pListNConvolveKmax n i)
        ≤ ∑ _i ∈ Finset.Icc 1 (mWorstCeilNat n), (2 * n) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hkmax : pListNConvolveKmax n i ≤ n := by
            rw [pListNConvolveKmax_def]; dsimp only; split_ifs with h
            · have := one_le_tri_lc hi1; omega
            · exact Nat.zero_le _
          omega
      _ = mWorstCeilNat n * (2 * n) := by
          rw [Finset.sum_const, smul_eq_mul, Nat.card_Icc, Nat.add_sub_cancel]
  have hcast : (pListNConvolveWork n : ℝ) ≤ (mWorstCeilNat n : ℝ) * (2 * n) := by
    exact_mod_cast hsum
  have hmw := mWorstCeilNat_le_two_sqrt hn
  calc (pListNConvolveWork n : ℝ)
      ≤ (mWorstCeilNat n : ℝ) * (2 * n) := hcast
    _ ≤ (2 * Real.sqrt n) * (2 * n) := mul_le_mul_of_nonneg_right hmw (by positivity)
    _ = 4 * (n : ℝ) ^ (3 / 2 : ℝ) := by rw [rpow_three_halves_lc]; ring

/-- FFT-modeled convolution cost of `partitionsInPartsPListNConvolve n` is `O(n^2)`
(lines 388–391). -/
theorem pListNConvolveFFTCost_isBigO_sq :
    pListNConvolveFFTCost =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  rw [Asymptotics.isBigO_iff]; refine ⟨10, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
  have hnn : 0 ≤ pListNConvolveFFTCost n := by
    refine Finset.sum_nonneg fun i _ ↦ add_nonneg (Nat.cast_nonneg _)
      (mul_nonneg (Nat.cast_nonneg _)
      (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pListNConvolveKmax n i)])))
  rw [Real.norm_of_nonneg hnn, Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : (1 : ℝ) ≤ Real.sqrt n := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr hn)
  have hlog := log_add_two_le_four_sqrt hn
  have hterm : ∀ i ∈ Finset.Icc 1 (mWorstCeilNat n),
      (((n + 1 - i : ℕ) : ℝ) +
        (pListNConvolveKmax n i : ℝ) * Real.log ((pListNConvolveKmax n i : ℝ) + 2)) ≤
      5 * (n : ℝ) * Real.sqrt n := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hk_le : pListNConvolveKmax n i ≤ n := by
      rw [pListNConvolveKmax_def]; dsimp only; split_ifs with h
      · have := one_le_tri_lc hi1; omega
      · exact Nat.zero_le _
    have hk_real : (pListNConvolveKmax n i : ℝ) ≤ n := Nat.cast_le.mpr hk_le
    have hdp_real : ((n + 1 - i : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr (by omega)
    have hlog_k : Real.log ((pListNConvolveKmax n i : ℝ) + 2) ≤ 4 * Real.sqrt n :=
      (Real.log_le_log (by positivity) (by linarith)).trans hlog
    have hmul : (pListNConvolveKmax n i : ℝ) * Real.log ((pListNConvolveKmax n i : ℝ) + 2) ≤
        (n : ℝ) * (4 * Real.sqrt n) :=
      mul_le_mul hk_real hlog_k
        (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (pListNConvolveKmax n i)]))
        (Nat.cast_nonneg n)
    have hn_le : (n : ℝ) ≤ (n : ℝ) * Real.sqrt n := by nlinarith
    linarith
  have hsum : pListNConvolveFFTCost n ≤ (mWorstCeilNat n : ℝ) * (5 * (n : ℝ) * Real.sqrt n) := by
    calc pListNConvolveFFTCost n
        ≤ ∑ _i ∈ Finset.Icc 1 (mWorstCeilNat n), (5 * (n : ℝ) * Real.sqrt n) :=
          Finset.sum_le_sum hterm
      _ = (mWorstCeilNat n : ℝ) * (5 * (n : ℝ) * Real.sqrt n) := by
          rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]; simp
  calc pListNConvolveFFTCost n
      ≤ (mWorstCeilNat n : ℝ) * (5 * (n : ℝ) * Real.sqrt n) := hsum
    _ ≤ (2 * Real.sqrt n) * (5 * (n : ℝ) * Real.sqrt n) :=
        mul_le_mul_of_nonneg_right (mWorstCeilNat_le_two_sqrt hn) (by positivity)
    _ = 10 * (n : ℝ) * (Real.sqrt n) ^ 2 := by ring
    _ = 10 * (n : ℝ) ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg n)]; ring

/-- Total FFT-modeled convolution cost including Ewell cache precomputation remains `O(n^2)`
(lines 388–391). -/
theorem pListNConvolveWithCacheCost_isBigO_sq :
    pListNConvolveWithCacheCost =O[Filter.atTop] fun n ↦ (n : ℝ) ^ 2 := by
  have hcache : (fun n ↦ (ewellPListSteps (n - (mWorstCeilNat n + 1)) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 2 := by
    rw [Asymptotics.isBigO_iff]; refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩⟩
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
    have hew := ewellPListSteps_le_rpow (n - (mWorstCeilNat n + 1))
    have hrpow_sub : ((n - (mWorstCeilNat n + 1) : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤
        (n : ℝ) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr (Nat.sub_le _ _)) (by norm_num)
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    have hsqrt_le : Real.sqrt n ≤ n := Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg n, by nlinarith⟩
    have hrpow_sq : (n : ℝ) ^ (3 / 2 : ℝ) ≤ (n : ℝ) ^ 2 := by
      rw [rpow_three_halves_lc, sq]
      exact mul_le_mul_of_nonneg_left hsqrt_le (Nat.cast_nonneg n)
    linarith
  have hsum : (fun n ↦ pListNConvolveFFTCost n +
      (ewellPListSteps (n - (mWorstCeilNat n + 1)) : ℝ)) =O[Filter.atTop]
      fun n ↦ (n : ℝ) ^ 2 :=
    pListNConvolveFFTCost_isBigO_sq.add hcache
  exact hsum.congr' (Filter.Eventually.of_forall fun n ↦ (pListNConvolveWithCacheCost_def n).symm)
    Filter.EventuallyEq.rfl

/-! ### Non-Vacuity and Concrete Witnesses -/

/-- Concrete witnesses checking `eulerPArray`, `partitionsPListEuler`, `partitionsPListInc`,
`listConvolve`, `mWorstCeilNat`, `partitionsInPartsPListNConvolve` (`n = 1, 2, 5, 10`), and
`iMaxReal_mWorst`. -/
theorem listConvolveN_witnesses :
    eulerPArray 8 = #[1, 1, 2, 3, 5, 7, 11, 15, 22] ∧
    partitionsPListEuler 8 = [1, 2, 3, 5, 7, 11, 15, 22] ∧
    partitionsPListInc 8 = [1, 2, 3, 5, 7, 11, 15, 22] ∧
    listConvolve #[1, 2, 3] #[4, 5, 6] 3 = #[4, 13, 28] ∧
    mWorstCeilNat 0 = 0 ∧ mWorstCeilNat 3 = 1 ∧ mWorstCeilNat 10 = 3 ∧ mWorstCeilNat 400 = 16 ∧
    partitionsInPartsPListNConvolve 1 = [1] ∧
    partitionsInPartsPListNConvolve 2 = [1, 1] ∧
    partitionsInPartsPListNConvolve 5 = [1, 2, 2, 1, 1] ∧
    partitionsInPartsPListNConvolve 10 = [1, 5, 8, 9, 7, 5, 3, 2, 1, 1] ∧
    (Real.sqrt (8 * (400 : ℝ) + (2 * mWorst 400 - 1) ^ 2) - 2 * mWorst 400 - 1) / 2 =
      mWorst 400 := by
  have heul_list : partitionsPListEuler 8 = [1, 2, 3, 5, 7, 11, 15, 22] := by
    rw [partitionsPListEuler_eq]; exact computerAlgebra_witnesses.1
  have hinc_list : partitionsPListInc 8 = [1, 2, 3, 5, 7, 11, 15, 22] := by
    rw [partitionsPListInc_eq]; exact computerAlgebra_witnesses.1
  have heul_arr : eulerPArray 8 = #[1, 1, 2, 3, 5, 7, 11, 15, 22] := by
    have hto : (eulerPArray 8).toList = 1 :: partitionsPListEuler 8 := by
      have hne : (eulerPArray 8).toList ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp at hlen
      have h0 : (eulerPArray 8).toList[0]'(List.length_pos_of_ne_nil hne) = 1 := by
        rw [Array.getElem_toList, ← getElem!_of_lt_lc _ (by simp), eulerPArray_getElem! (by omega)]
        simp [Fintype.card_unique]
      rw [partitionsPListEuler_def]
      cases h : (eulerPArray 8).toList with
      | nil => exact absurd h hne
      | cons hd tl =>
        simp only [h, List.getElem_cons_zero] at h0
        simp [h0]
    exact Array.toList_inj.mp (hto.trans (by rw [heul_list]))
  have hconv : listConvolve #[1, 2, 3] #[4, 5, 6] 3 = #[4, 13, 28] := by
    refine Array.ext (by simp) fun i hi1 _ ↦ ?_
    rw [listConvolve_getElem]
    have hi3 : i < 3 := by simpa using hi1
    rcases i with _ | _ | _ | i
    · simp
    · simp [Finset.sum_range_succ]
    · simp [Finset.sum_range_succ]
    · omega
  have hmwc : ∀ n s r : ℕ, s ^ 2 ≤ 24 * n + 9 → 24 * n + 9 < (s + 1) ^ 2 →
      (let k := (s - 3) / 6; if 2 * n ≤ 3 * k * (k + 1) then k else k + 1) = r →
      mWorstCeilNat n = r := by
    intro n s r h1 h2 hr
    rw [mWorstCeilNat_def, natSqrt_eq_of_sq_le_lt h1 h2]
    exact hr
  have hpN1 : partitionsInPartsPListNConvolve 1 = [1] := by
    rw [partitionsInPartsPListNConvolve_eq]; decide
  have hpN2 : partitionsInPartsPListNConvolve 2 = [1, 1] := by
    rw [partitionsInPartsPListNConvolve_eq]; decide
  have hpN5 : partitionsInPartsPListNConvolve 5 = [1, 2, 2, 1, 1] := by
    rw [partitionsInPartsPListNConvolve_eq]; decide
  have hpN10 : partitionsInPartsPListNConvolve 10 = [1, 5, 8, 9, 7, 5, 3, 2, 1, 1] := by
    rw [partitionsInPartsPListNConvolve_eq]; decide
  exact ⟨heul_arr, heul_list, hinc_list, hconv,
    hmwc 0 3 0 (by decide) (by decide) (by decide),
    hmwc 3 9 1 (by decide) (by decide) (by decide),
    hmwc 10 15 3 (by decide) (by decide) (by decide),
    hmwc 400 98 16 (by decide) (by decide) (by decide),
    hpN1, hpN2, hpN5, hpN10, iMaxReal_mWorst 400⟩

end Papers.arxiv_2205_04988

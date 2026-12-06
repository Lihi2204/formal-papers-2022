module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Chen, Sebastian Ohlig, "Associated
   Permutations of Complete Non-Ambiguous Trees", arXiv:2210.11117v2,
   https://arxiv.org/abs/2210.11117, DOI: https://doi.org/10.46298/dmtcs.11169. Original paper
   copyright (c) 2022-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Recurrence Algebra for Leading-Zero Counts of Upper-Diagonal CNMs

This module establishes the pure recurrence-solving algebra and closed-form binomial-factorial
identities used to enumerate upper-diagonal complete non-ambiguous matrices (CNMs) by the number
of leading zeros on their second diagonal, culminating in the reindexing identity matching
Laborde-Zubieta's formula for tree-like tableaux with no occupied corners (OEIS A184185).

## Main declarations

- `Papers.arxiv_2210_11117.NonAmbiguousTree.binomRepSum`: the closed-form alternating
  binomial-factorial sum `∑ j ∈ Finset.range (k + 1), C(k - j, j) * (-1)^j * (n - 2 - j)!`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.diagZeroSum`: the closed-form alternating sum
  `∑ j ∈ Finset.range n, C(n - j, j) * (-1)^j * (n - 1 - j)!`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.labordeZubietaFormula`: Laborde-Zubieta's
  alternating sum `∑ k ∈ Finset.Icc (n / 2) n, C(k + 1, n - k) * (-1)^(n - k) * k!`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.natDiv_two_eq_ceil`: equality
  `(n / 2 : ℤ) = ⌈((n : ℚ) - 1) / 2⌉`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_case2_of_rec`: Case 2 of the recursion formula
  for `f n (n - 1)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_zero_of_rec`: evaluation `f n 0 = (n - 2)!` for
  `2 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_one_of_rec`: evaluation `f n 1 = (n - 2)!` for
  `3 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_step_of_rec` and
  `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_step_int_of_rec`: the two-term difference
  recurrence `f(n, k) = f(n, k - 1) - f(n - 1, k - 2)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.rec_diag_of_rec`: diagonal recurrence
  `f(n, n - 1) = f(n + 1, n - 1) - f(n, n - 2)`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.binomRep_of_rec`: closed form
  `(f n k : ℤ) = binomRepSum n k` for `k < n - 1`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.diagZero_of_rec`: closed form
  `(f n (n - 1) : ℤ) = diagZeroSum n` for `1 ≤ n`.
- `Papers.arxiv_2210_11117.NonAmbiguousTree.diagZeroSum_succ_eq_labordeZubietaFormula`:
  reindexing identity `diagZeroSum (n + 1) = labordeZubietaFormula n`.

## Source correspondence

Formalizes the algebraic recurrence results in Section 4.1.3 (lines 704–902) of Chen and Ohlig,
`arXiv:2210.11117v2`:
- Theorem 4.21 (Case 2): `rec_case2_of_rec`
- Lemma 4.22: `rec_zero_of_rec`
- Lemma 4.23: `rec_one_of_rec`, `rec_step_of_rec`, `rec_step_int_of_rec`
- Lemma 4.24: `rec_diag_of_rec`
- Theorem 4.26: `binomRep_of_rec`
- Theorem 4.27: `diagZero_of_rec`
- Remark 4.28: `natDiv_two_eq_ceil`, `diagZeroSum_succ_eq_labordeZubietaFormula`

## Formalization Notes

In Remark 4.28 (line 894 of `main.tex`), after dropping zero terms with `j > n - j`,
the paper writes the lower limit of the `j`-sum as `\lfloor n / 2 \rfloor + 1` instead of summing
over `0 ≤ j ≤ ⌊(n + 1) / 2⌋` (at `n = 4`, `\lfloor 4 / 2 \rfloor + 1 = 3` omits the nonzero
`j = 2` term `\binom{3}{2}(-1)^2 2! = 6`). The resulting identity `f(n + 1, n) = a(n)` is
unaffected and is proved via `k = n - j` in `diagZeroSum_succ_eq_labordeZubietaFormula`.
-/

namespace Papers.arxiv_2210_11117

public section

namespace NonAmbiguousTree

/-! ### Closed-Form Sums -/

/-- Closed-form alternating binomial-factorial sum representing `f(n, k)` for `0 ≤ k < n - 1`:
`∑ j ∈ Finset.range (k + 1), C(k - j, j) * (-1)^j * (n - 2 - j)!`. -/
def binomRepSum (n k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose (k - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 2 - j) : ℤ)

/-- Definitional unfolding of `binomRepSum`. -/
theorem binomRepSum_def (n k : ℕ) :
    binomRepSum n k =
      ∑ j ∈ Finset.range (k + 1),
        (Nat.choose (k - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 2 - j) : ℤ) := by
  rw [binomRepSum]

/-- Closed-form alternating binomial-factorial sum representing `f(n, n - 1)`:
`∑ j ∈ Finset.range n, C(n - j, j) * (-1)^j * (n - 1 - j)!`. -/
def diagZeroSum (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range n,
    (Nat.choose (n - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 1 - j) : ℤ)

/-- Definitional unfolding of `diagZeroSum`. -/
theorem diagZeroSum_def (n : ℕ) :
    diagZeroSum n =
      ∑ j ∈ Finset.range n,
        (Nat.choose (n - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 1 - j) : ℤ) := by
  rw [diagZeroSum]

/-- Laborde-Zubieta's alternating formula for the number of irreducible permutations on `n`
letters (OEIS A184185):
`∑ k ∈ Finset.Icc (n / 2) n, C(k + 1, n - k) * (-1)^(n - k) * k!`. -/
def labordeZubietaFormula (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc (n / 2) n,
    (Nat.choose (k + 1) (n - k) : ℤ) * (-1 : ℤ) ^ (n - k) * (Nat.factorial k : ℤ)

/-- Definitional unfolding of `labordeZubietaFormula`. -/
theorem labordeZubietaFormula_def (n : ℕ) :
    labordeZubietaFormula n =
      ∑ k ∈ Finset.Icc (n / 2) n,
        (Nat.choose (k + 1) (n - k) : ℤ) * (-1 : ℤ) ^ (n - k) * (Nat.factorial k : ℤ) := by
  rw [labordeZubietaFormula]

/-- Integer extension of a two-argument counting function `f : ℕ → ℕ → ℕ` by zero on negative
second arguments, matching the paper's convention `f(n, k) = 0` for `k < 0`. -/
def zeroExtend (f : ℕ → ℕ → ℕ) (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then (f n k.toNat : ℤ) else 0

/-- Definitional unfolding of `zeroExtend`. -/
theorem zeroExtend_def (f : ℕ → ℕ → ℕ) (n : ℕ) (k : ℤ) :
    zeroExtend f n k = if 0 ≤ k then (f n k.toNat : ℤ) else 0 := by
  rw [zeroExtend]

@[simp]
theorem zeroExtend_ofNat (f : ℕ → ℕ → ℕ) (n k : ℕ) :
    zeroExtend f n (k : ℤ) = (f n k : ℤ) := by
  simp [zeroExtend]

@[simp]
theorem zeroExtend_neg (f : ℕ → ℕ → ℕ) (n : ℕ) {k : ℤ} (hk : k < 0) :
    zeroExtend f n k = 0 := by
  simp [zeroExtend, not_le.mpr hk]

/-- The integer floor quotient `n / 2` equals the ceiling `⌈((n : ℚ) - 1) / 2⌉`, linking the
lower index of `labordeZubietaFormula` to the paper's expression `⌈(n - 1) / 2⌉`. -/
theorem natDiv_two_eq_ceil (n : ℕ) :
    ((n / 2 : ℕ) : ℤ) = ⌈(((n : ℚ) - 1) / 2)⌉ := by
  symm
  rw [Int.ceil_eq_iff]
  have hdiv : 2 * (n / 2) ≤ n ∧ n ≤ 2 * (n / 2) + 1 := by omega
  have h1 : (2 : ℚ) * ((n / 2 : ℕ) : ℚ) ≤ (n : ℚ) := by exact_mod_cast hdiv.1
  have h2 : (n : ℚ) ≤ (2 : ℚ) * ((n / 2 : ℕ) : ℚ) + 1 := by exact_mod_cast hdiv.2
  simp only [Int.cast_natCast]
  constructor <;> linarith

/-! ### Pure Recurrence-Solving Theorems -/

/-- Case 2 of the recursion formula for `f`: any sequence satisfying the total-sum identity and
Case 1 recurrence satisfies `f n (n - 1) = ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * f (n - 1) j`
for all `2 ≤ n`. -/
theorem rec_case2_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 2 ≤ n) :
    f n (n - 1) = ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * f (n - 1) j := by
  have htot : ∑ i ∈ Finset.range (n - 1), f n i + f n (n - 1) = (n - 1).factorial := by
    have h := hsum n (by omega)
    have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by
      congr 1
      omega
    rw [hrange, Finset.sum_range_succ] at h
    exact h
  have hprev : ∑ j ∈ Finset.range (n - 1), f (n - 1) j = (n - 2).factorial := by
    have h := hsum (n - 1) (by omega)
    simpa [show n - 1 - 1 = n - 2 by omega] using h
  have hfact : (n - 1).factorial = (n - 1) * ∑ j ∈ Finset.range (n - 1), f (n - 1) j := by
    rw [hprev, show n - 1 = (n - 2) + 1 by omega, Nat.factorial_succ]
  have hinner :
      ∑ i ∈ Finset.range (n - 1), f n i =
        ∑ j ∈ Finset.range (n - 1), min (n - 1) (j + 2) * f (n - 1) j := by
    calc
      ∑ i ∈ Finset.range (n - 1), f n i
          = ∑ i ∈ Finset.range (n - 1),
              ∑ j ∈ Finset.Ico (i - 1) (n - 1), f (n - 1) j := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            exact hrec n hn i (Finset.mem_range.mp hi)
      _ = ∑ i ∈ Finset.range (n - 1),
            ∑ j ∈ Finset.range (n - 1), if i - 1 ≤ j then f (n - 1) j else 0 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ ↦ rfl)
            ext j
            simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
            omega
      _ = ∑ j ∈ Finset.range (n - 1),
            ∑ i ∈ Finset.range (n - 1), if i - 1 ≤ j then f (n - 1) j else 0 :=
            Finset.sum_comm
      _ = ∑ j ∈ Finset.range (n - 1), min (n - 1) (j + 2) * f (n - 1) j := by
            refine Finset.sum_congr rfl ?_
            intro j _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
            congr 1
            have hfilt :
                (Finset.range (n - 1)).filter (fun i ↦ i - 1 ≤ j) =
                  Finset.range (min (n - 1) (j + 2)) := by
              ext i
              simp only [Finset.mem_filter, Finset.mem_range, lt_min_iff]
              omega
            rw [hfilt, Finset.card_range]
  have hsplit :
      ∑ j ∈ Finset.range (n - 1),
          (min (n - 1) (j + 2) * f (n - 1) j + (n - 3 - j) * f (n - 1) j) =
        ∑ j ∈ Finset.range (n - 1), (n - 1) * f (n - 1) j := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [← Nat.add_mul]
    congr 1
    have hjlt : j < n - 1 := Finset.mem_range.mp hj
    omega
  have htail :
      ∑ j ∈ Finset.range (n - 1), (n - 3 - j) * f (n - 1) j =
        ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * f (n - 1) j := by
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) ?_
    intro j _ hjnot
    have : n - 3 ≤ j := by simpa [Finset.mem_range] using hjnot
    have hzero : n - 3 - j = 0 := by omega
    simp [hzero]
  have hsum_eq :
      ∑ i ∈ Finset.range (n - 1), f n i +
          ∑ j ∈ Finset.range (n - 3), (n - 3 - j) * f (n - 1) j =
        (n - 1).factorial := by
    rw [hinner, ← htail, ← Finset.sum_add_distrib, hsplit, ← Finset.mul_sum, ← hfact]
  omega

/-- Evaluation at `k = 0`: `f n 0 = (n - 2)!` for all `2 ≤ n`. -/
theorem rec_zero_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 2 ≤ n) :
    f n 0 = (n - 2).factorial := by
  have h := hrec n hn 0 (by omega)
  have hIco : Finset.Ico (0 - 1) (n - 1) = Finset.range (n - 1) := by
    ext j
    simp
  rw [hIco] at h
  rw [h, hsum (n - 1) (by omega), show n - 1 - 1 = n - 2 by omega]

/-- Evaluation at `k = 1`: `f n 1 = (n - 2)!` for all `3 ≤ n`. -/
theorem rec_one_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 3 ≤ n) :
    f n 1 = (n - 2).factorial := by
  have h := hrec n (by omega) 1 (by omega)
  have hIco : Finset.Ico (1 - 1) (n - 1) = Finset.range (n - 1) := by
    ext j
    simp
  rw [hIco] at h
  rw [h, hsum (n - 1) (by omega), show n - 1 - 1 = n - 2 by omega]

/-- Two-term difference recurrence for `2 ≤ k < n - 1`:
`(f n k : ℤ) = (f n (k - 1) : ℤ) - (f (n - 1) (k - 2) : ℤ)`. -/
theorem rec_step_of_rec (f : ℕ → ℕ → ℕ)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk2 : 2 ≤ k) (hkn : k < n - 1) :
    (f n k : ℤ) = (f n (k - 1) : ℤ) - (f (n - 1) (k - 2) : ℤ) := by
  have h1 := hrec n hn k hkn
  have h2 := hrec n hn (k - 1) (by omega)
  have hsplit :
      f (n - 1) (k - 2) + ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j =
        ∑ j ∈ Finset.Ico (k - 2) (n - 1), f (n - 1) j := by
    have hlt : k - 2 < n - 1 := by omega
    have hsucc : k - 2 + 1 = k - 1 := by omega
    rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hsucc]
  have hnat : f (n - 1) (k - 2) + f n k = f n (k - 1) := by
    rw [h1, h2]
    have hsub : k - 1 - 1 = k - 2 := by omega
    rwa [hsub]
  omega

/-- Integer-extended form of the two-term difference recurrence holding uniformly for all
`0 < k < n - 1` under the zero extension `zeroExtend f` for negative second arguments. -/
theorem rec_step_int_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk0 : 0 < k) (hkn : k < n - 1) :
    zeroExtend f n (k : ℤ) =
      zeroExtend f n ((k : ℤ) - 1) - zeroExtend f (n - 1) ((k : ℤ) - 2) := by
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hk0) with rfl | hk2
  · have h3 : 3 ≤ n := by omega
    have h0 := rec_zero_of_rec f hsum hrec n hn
    have h1 := rec_one_of_rec f hsum hrec n h3
    simp only [Nat.cast_one, sub_self, zeroExtend,
      show (1 : ℤ) - 2 = -1 by norm_num, show ¬(0 : ℤ) ≤ -1 by decide, ↓reduceIte, le_refl,
      Int.toNat_zero, sub_zero]
    exact_mod_cast h1.trans h0.symm
  · have hstep := rec_step_of_rec f hrec n hn k hk2 hkn
    have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
    have hk2' : ((k : ℤ) - 2) = ((k - 2 : ℕ) : ℤ) := by omega
    rw [hk1, hk2', zeroExtend_ofNat, zeroExtend_ofNat, zeroExtend_ofNat]
    exact hstep

/-- Diagonal recurrence: `(f n (n - 1) : ℤ) = (f (n + 1) (n - 1) : ℤ) - (f n (n - 2) : ℤ)`
for all `2 ≤ n`. -/
theorem rec_diag_of_rec (f : ℕ → ℕ → ℕ)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 2 ≤ n) :
    (f n (n - 1) : ℤ) = (f (n + 1) (n - 1) : ℤ) - (f n (n - 2) : ℤ) := by
  have h := hrec (n + 1) (by omega) (n - 1) (by omega)
  have hIco : Finset.Ico (n - 1 - 1) (n + 1 - 1) = {n - 2, n - 1} := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [hIco, Nat.add_sub_cancel, Finset.sum_pair (by omega : n - 2 ≠ n - 1)] at h
  omega

/-! ### Closed-Form Solutions via Pascal's Identity -/

/-- Algebraic Pascal step for `binomRepSum`: for `2 ≤ k`,
`binomRepSum n k = binomRepSum n (k - 1) - binomRepSum (n - 1) (k - 2)`. -/
private lemma binomRepSum_step (n k : ℕ) (hk2 : 2 ≤ k) :
    binomRepSum n k = binomRepSum n (k - 1) - binomRepSum (n - 1) (k - 2) := by
  rw [binomRepSum_def, binomRepSum_def, binomRepSum_def]
  have hk1 : k - 1 + 1 = k := by omega
  have hk2' : k - 2 + 1 = k - 1 := by omega
  rw [hk1, hk2']
  have hsplit1 :
      ∑ j ∈ Finset.range k,
          (Nat.choose (k - 1 - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 2 - j) : ℤ) =
        (Nat.factorial (n - 2) : ℤ) +
          ∑ j ∈ Finset.range (k - 1),
            (Nat.choose (k - 2 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
              (Nat.factorial (n - 3 - j) : ℤ) := by
    have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by
      congr 1
      omega
    rw [hrange, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show k - 1 - (j + 1) = k - 2 - j by omega, show n - 2 - (j + 1) = n - 3 - j by omega]
  have hcombine :
      ∑ j ∈ Finset.range (k - 1),
            (Nat.choose (k - 2 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
              (Nat.factorial (n - 3 - j) : ℤ) -
          ∑ j ∈ Finset.range (k - 1),
            (Nat.choose (k - 2 - j) j : ℤ) * (-1 : ℤ) ^ j *
              (Nat.factorial (n - 1 - 2 - j) : ℤ) =
        ∑ j ∈ Finset.range (k - 1),
          (Nat.choose (k - 1 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
            (Nat.factorial (n - 3 - j) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjlt : j < k - 1 := Finset.mem_range.mp hj
    have hsub : n - 1 - 2 - j = n - 3 - j := by omega
    have hpas :
        Nat.choose (k - 1 - j) (j + 1) =
          Nat.choose (k - 2 - j) j + Nat.choose (k - 2 - j) (j + 1) := by
      have hsucc : k - 1 - j = (k - 2 - j) + 1 := by omega
      rw [hsucc, Nat.choose_succ_succ]
    rw [hsub, hpas, Nat.cast_add, pow_succ]
    ring
  have hvanish :
      (Nat.choose (k - k) k : ℤ) * (-1 : ℤ) ^ k * (Nat.factorial (n - 2 - k) : ℤ) = 0 := by
    rw [Nat.sub_self, Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
    simp
  have hlhs :
      ∑ j ∈ Finset.range (k + 1),
          (Nat.choose (k - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 2 - j) : ℤ) =
        (Nat.factorial (n - 2) : ℤ) +
          ∑ j ∈ Finset.range (k - 1),
            (Nat.choose (k - 1 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
              (Nat.factorial (n - 3 - j) : ℤ) := by
    have hrange : Finset.range k = Finset.range ((k - 1) + 1) := by
      congr 1
      omega
    rw [Finset.sum_range_succ, hvanish, add_zero, hrange, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show k - (j + 1) = k - 1 - j by omega, show n - 2 - (j + 1) = n - 3 - j by omega]
  rw [hlhs, hsplit1, add_sub_assoc, hcombine]

/-- Closed-form binomial representation for `f(n, k)` with `0 ≤ k < n - 1`:
`(f n k : ℤ) = binomRepSum n k`. -/
theorem binomRep_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j) :
    ∀ n ≥ 2, ∀ k < n - 1, (f n k : ℤ) = binomRepSum n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn k
    induction k with
    | zero =>
      intro _
      rw [rec_zero_of_rec f hsum hrec n hn]
      simp [binomRepSum]
    | succ k ihk =>
      intro hkn
      rcases eq_or_ne k 0 with rfl | hk0
      · rw [rec_one_of_rec f hsum hrec n (by omega)]
        simp [binomRepSum, Finset.sum_range_succ]
      · have hk2 : 2 ≤ k + 1 := by omega
        rw [rec_step_of_rec f hrec n hn (k + 1) hk2 hkn,
          binomRepSum_step n (k + 1) hk2,
          Nat.add_sub_cancel, show k + 1 - 2 = k - 1 by omega]
        rw [ihk (by omega), ih (n - 1) (by omega) (by omega) (k - 1) (by omega)]

/-- Algebraic Pascal identity linking `binomRepSum` to `diagZeroSum`: for `2 ≤ n`,
`binomRepSum (n + 1) (n - 1) - binomRepSum n (n - 2) = diagZeroSum n`. -/
private lemma binomRepSum_sub_eq_diagZeroSum (n : ℕ) (hn : 2 ≤ n) :
    binomRepSum (n + 1) (n - 1) - binomRepSum n (n - 2) = diagZeroSum n := by
  rw [binomRepSum_def, binomRepSum_def, diagZeroSum_def]
  have hn1 : n - 1 + 1 = n := by omega
  have hn2 : n - 2 + 1 = n - 1 := by omega
  rw [hn1, hn2]
  have hrange : Finset.range n = Finset.range ((n - 1) + 1) := by
    congr 1
    omega
  have hsplit1 :
      ∑ j ∈ Finset.range n,
          (Nat.choose (n - 1 - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n + 1 - 2 - j) : ℤ) =
        (Nat.factorial (n - 1) : ℤ) +
          ∑ j ∈ Finset.range (n - 1),
            (Nat.choose (n - 2 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
              (Nat.factorial (n - 2 - j) : ℤ) := by
    rw [hrange, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    have hfac : n + 1 - 2 = n - 1 := by omega
    rw [hfac]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show n - 1 - (j + 1) = n - 2 - j by omega]
  have hrhs :
      ∑ j ∈ Finset.range n,
          (Nat.choose (n - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n - 1 - j) : ℤ) =
        (Nat.factorial (n - 1) : ℤ) +
          ∑ j ∈ Finset.range (n - 1),
            (Nat.choose (n - 1 - j) (j + 1) : ℤ) * (-1 : ℤ) ^ (j + 1) *
              (Nat.factorial (n - 2 - j) : ℤ) := by
    rw [hrange, Finset.sum_range_succ', add_comm]
    simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, one_mul]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [show n - (j + 1) = n - 1 - j by omega, show n - 1 - (j + 1) = n - 2 - j by omega]
  rw [hsplit1, hrhs, add_sub_assoc]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjlt : j < n - 1 := Finset.mem_range.mp hj
  have hpas :
      Nat.choose (n - 1 - j) (j + 1) =
        Nat.choose (n - 2 - j) j + Nat.choose (n - 2 - j) (j + 1) := by
    have hsucc : n - 1 - j = (n - 2 - j) + 1 := by omega
    rw [hsucc, Nat.choose_succ_succ]
  rw [hpas, Nat.cast_add, pow_succ]
  ring

/-- Closed-form alternating sum for the all-zero second-diagonal count `f(n, n - 1)`:
`(f n (n - 1) : ℤ) = diagZeroSum n` for all `1 ≤ n`. -/
theorem diagZero_of_rec (f : ℕ → ℕ → ℕ)
    (hsum : ∀ n ≥ 1, ∑ j ∈ Finset.range n, f n j = (n - 1).factorial)
    (hrec : ∀ n ≥ 2, ∀ k < n - 1,
      f n k = ∑ j ∈ Finset.Ico (k - 1) (n - 1), f (n - 1) j)
    (n : ℕ) (hn : 1 ≤ n) :
    (f n (n - 1) : ℤ) = diagZeroSum n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have h1 := hsum 1 (le_refl 1)
    simp only [Finset.sum_range_one, Nat.sub_self, Nat.factorial_zero] at h1
    simp [diagZeroSum, h1]
  · rw [rec_diag_of_rec f hrec n hn2,
      binomRep_of_rec f hsum hrec (n + 1) (by omega) (n - 1) (by omega),
      binomRep_of_rec f hsum hrec n hn2 (n - 2) (by omega),
      binomRepSum_sub_eq_diagZeroSum n hn2]

/-! ### Reindexing Identity and Small Values -/

/-- Reindexing identity matching `diagZeroSum (n + 1)` with Laborde-Zubieta's formula
`labordeZubietaFormula n` via the substitution `k = n - j`. -/
theorem diagZeroSum_succ_eq_labordeZubietaFormula (n : ℕ) :
    diagZeroSum (n + 1) = labordeZubietaFormula n := by
  rw [diagZeroSum_def, labordeZubietaFormula_def]
  have hrev :
      ∑ j ∈ Finset.range (n + 1),
          (Nat.choose (n + 1 - j) j : ℤ) * (-1 : ℤ) ^ j * (Nat.factorial (n + 1 - 1 - j) : ℤ) =
        ∑ k ∈ Finset.Icc 0 n,
          (Nat.choose (k + 1) (n - k) : ℤ) * (-1 : ℤ) ^ (n - k) * (Nat.factorial k : ℤ) := by
    refine Finset.sum_bij (fun j _ ↦ n - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_range] at hj
      simp only [Finset.mem_Icc]
      omega
    · intro j₁ hj₁ j₂ hj₂ heq
      simp only [Finset.mem_range] at hj₁ hj₂
      omega
    · intro k hk
      simp only [Finset.mem_Icc] at hk
      refine ⟨n - k, ?_, ?_⟩
      · simp only [Finset.mem_range]
        omega
      · omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      have h1 : n + 1 - j = n - j + 1 := by omega
      have h2 : n - (n - j) = j := by omega
      have h3 : n + 1 - 1 - j = n - j := by omega
      rw [h1, h2, h3]
  rw [hrev]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro k hk
    simp only [Finset.mem_Icc] at hk ⊢
    omega
  · intro k hk hknot
    simp only [Finset.mem_Icc] at hk hknot
    have hklt : k < n / 2 := by omega
    have hgt : k + 1 < n - k := by omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp

/-- Small-value verification: `labordeZubietaFormula 0 = 1`. -/
theorem labordeZubietaFormula_zero : labordeZubietaFormula 0 = 1 := by
  decide

/-- Small-value verification: `labordeZubietaFormula 1 = 0`. -/
theorem labordeZubietaFormula_one : labordeZubietaFormula 1 = 0 := by
  decide

/-- Small-value verification: `labordeZubietaFormula 2 = 0`. -/
theorem labordeZubietaFormula_two : labordeZubietaFormula 2 = 0 := by
  decide

/-- Small-value verification: `labordeZubietaFormula 3 = 1`. -/
theorem labordeZubietaFormula_three : labordeZubietaFormula 3 = 1 := by
  decide

/-- Small-value verification: `labordeZubietaFormula 4 = 6`. -/
theorem labordeZubietaFormula_four : labordeZubietaFormula 4 = 6 := by
  decide

end NonAmbiguousTree

end

end Papers.arxiv_2210_11117

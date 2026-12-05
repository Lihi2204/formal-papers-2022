module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Balister, Béla Bollobás, Robert Morris,
   Julian Sahasrabudhe, and Marius Tiba, "Erdős covering systems", arXiv:2211.01417v1
   (Acta Math. Hungar. 161 (2020), 540-549), https://arxiv.org/abs/2211.01417. Original paper
   copyright (c) 2020-2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Nth
public import Mathlib.Order.Interval.Finset.Nat

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserProof
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Prime Tables and Analytic Tail Bounds

Self-contained certification of the first `100` primes, the round-dependent distortion schedule
and weights, finite-prefix numerical bounds, and analytic Rosser-based tail estimates proving
that the total distortion union-bound expression is strictly less than `1` for every truncation
length `N`, under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2211.01417».PrimeTail.first100Primes`, `length_first100Primes`,
  `nth_prime_eq_first100Primes`, `le_nth_prime_100`.
- `Papers.«arxiv-2211.01417».PrimeTail.houghDelta`, `houghSchedule`, `houghWeight` and their
  basic bounds.
- `Papers.«arxiv-2211.01417».PrimeTail.houghPart1Bound`, `houghPrefixProd`,
  `hough_part1_prod_lt`, `hough_prefix_prod_lt`, `hough_tail_prod_le`, `hough_part2_sum_lt`,
  `hough_total_bound_lt_one`.

## Source correspondence

- Supporting prime-tail calculations for the unconditional distortion-method proof of Theorem 1.1
  (`\label{thm:Hough}`) in `main.tex` (`arXiv:2211.01417v1`,
  Section 1, lines 89–98).
-/

public section

namespace Papers.arxiv_2211_01417.PrimeTail

/-! ### First 100 primes certification -/

/-- The exact list of the first `100` prime numbers, from `2` through `541`. -/
def first100Primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29,
   31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113,
   127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
   179, 181, 191, 193, 197, 199, 211, 223, 227, 229,
   233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
   283, 293, 307, 311, 313, 317, 331, 337, 347, 349,
   353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
   419, 421, 431, 433, 439, 443, 449, 457, 461, 463,
   467, 479, 487, 491, 499, 503, 509, 521, 523, 541]

/-- The list `first100Primes` has length `100`. -/
@[simp]
theorem length_first100Primes : first100Primes.length = 100 := by
  unfold first100Primes; decide

private def hasDivisorFrom (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | fuel + 1 =>
    if d * d > n then false
    else if n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

private def isPrimeFast (n : ℕ) : Bool :=
  if n < 2 then false else !hasDivisorFrom n 2 n

private lemma hasDivisorFrom_eq_true_iff (n d fuel : ℕ) :
    hasDivisorFrom n d fuel = true ↔
      ∃ k, d ≤ k ∧ k < d + fuel ∧ k * k ≤ n ∧ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [hasDivisorFrom, Bool.false_eq_true, false_iff, not_exists]
    rintro k ⟨_, _, _, _⟩; omega
  | succ fuel ih =>
    unfold hasDivisorFrom
    by_cases hgt : d * d > n
    · simp only [hgt, ↓reduceIte, Bool.false_eq_true, false_iff, not_exists]
      rintro k ⟨_, _, _, _⟩; nlinarith
    · simp only [hgt, ↓reduceIte]
      by_cases hdiv : n % d = 0
      · simp only [hdiv, beq_self_eq_true, ↓reduceIte, true_iff]
        exact ⟨d, le_rfl, by omega, Nat.le_of_not_lt hgt, Nat.dvd_of_mod_eq_zero hdiv⟩
      · simp only [beq_false_of_ne hdiv, Bool.false_eq_true, ↓reduceIte, ih]
        constructor
        · rintro ⟨k, h1, h2, h3, h4⟩; exact ⟨k, by omega, by omega, h3, h4⟩
        · rintro ⟨k, h1, h2, h3, h4⟩
          have hne : k ≠ d := fun h ↦ hdiv (Nat.mod_eq_zero_of_dvd (h ▸ h4))
          exact ⟨k, by omega, by omega, h3, h4⟩

private lemma isPrimeFast_eq_true_iff (n : ℕ) : isPrimeFast n = true ↔ n.Prime := by
  unfold isPrimeFast
  by_cases h2 : n < 2
  · simp only [h2, ↓reduceIte, Bool.false_eq_true, false_iff]
    exact fun hp ↦ Nat.not_lt_of_ge hp.two_le h2
  · simp only [h2, ↓reduceIte, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
      hasDivisorFrom_eq_true_iff]
    have hn : 2 ≤ n := Nat.le_of_not_lt h2
    constructor
    · intro hno
      rw [Nat.prime_def_lt]
      refine ⟨hn, fun m hm ⟨q, hq⟩ ↦ ?_⟩
      by_contra hm1
      have hm2 : 2 ≤ m := by
        rcases eq_or_ne m 0 with rfl | h0
        · simp at hq; omega
        · omega
      have hq2 : 2 ≤ q := by
        by_contra hlt
        have : q = 0 ∨ q = 1 := by omega
        rcases this with rfl | rfl <;> nlinarith
      rcases le_total m q with hmq | hqm
      · exact hno ⟨m, hm2, by omega, by nlinarith, ⟨q, hq⟩⟩
      · exact hno ⟨q, hq2, by omega, by nlinarith, ⟨m, by linarith⟩⟩
    · intro hp ⟨k, hk1, _, hk3, hdvd⟩
      rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl <;> nlinarith

private lemma filter_range_547_chunks :
    (List.range 180).filter isPrimeFast ++
      ((List.range 180).map (180 + ·)).filter isPrimeFast ++
      ((List.range 187).map (360 + ·)).filter isPrimeFast = first100Primes := by
  unfold first100Primes; decide

private lemma filter_range_547_eq :
    (List.range 547).filter isPrimeFast = first100Primes := by
  have hr : List.range 547 =
      List.range 180 ++ (List.range 180).map (180 + ·) ++ (List.range 187).map (360 + ·) := by
    have h1 : (547 : ℕ) = 360 + 187 := rfl
    have h2 : (360 : ℕ) = 180 + 180 := rfl
    rw [h1, List.range_add, h2, List.range_add]
  rw [hr, List.filter_append, List.filter_append, filter_range_547_chunks]

private lemma first100Primes_pairwise : first100Primes.Pairwise (· < ·) := by
  rw [← filter_range_547_eq]
  exact List.Pairwise.filter _ List.pairwise_lt_range

private lemma mem_first100Primes_iff (p : ℕ) :
    p ∈ first100Primes ↔ p < 547 ∧ p.Prime := by
  rw [← filter_range_547_eq, List.mem_filter, List.mem_range, isPrimeFast_eq_true_iff]

private lemma nth_prime_eq_of_sorted_primes (L : List ℕ) (B : ℕ)
    (hpair : L.Pairwise (· < ·)) (hmem : ∀ p, p ∈ L ↔ p < B ∧ p.Prime) :
    (∀ i (hi : i < L.length), Nat.nth Nat.Prime i = L[i]'hi) ∧
      B ≤ Nat.nth Nat.Prime L.length := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hget_lt : ∀ i j (hi : i < L.length) (hj : j < L.length), i < j → L[i] < L[j] :=
    List.pairwise_iff_getElem.mp hpair
  have hmain : ∀ i (hi : i < L.length), Nat.nth Nat.Prime i = L[i]'hi := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      obtain ⟨hLi_ltB, hLi_prime⟩ := (hmem L[i]).mp (List.getElem_mem hi)
      have hle1 : Nat.nth Nat.Prime i ≤ L[i] := by
        by_contra hlt
        let k := Nat.count Nat.Prime L[i]
        have hk_eq : Nat.nth Nat.Prime k = L[i] := Nat.nth_count hLi_prime
        have hk_lt : k < i := hmono.lt_iff_lt.mp (by rw [hk_eq]; omega)
        have hki := ih k hk_lt (lt_trans hk_lt hi)
        have hlt_k := hget_lt k i (lt_trans hk_lt hi) hi hk_lt
        omega
      have hq_mem : Nat.nth Nat.Prime i ∈ L :=
        (hmem _).mpr ⟨lt_of_le_of_lt hle1 hLi_ltB, Nat.prime_nth_prime i⟩
      obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hq_mem
      have hi_le_k : i ≤ k := by
        by_contra hki
        have hkih := ih k (by omega) hk_lt
        have hlt_q : Nat.nth Nat.Prime k < Nat.nth Nat.Prime i := hmono (by omega)
        omega
      have hle2 : L[i] ≤ Nat.nth Nat.Prime i := by
        rw [← hk_eq]
        rcases eq_or_lt_of_le hi_le_k with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hget_lt i k hi hk_lt hlt)
      exact le_antisymm hle1 hle2
  refine ⟨hmain, ?_⟩
  by_contra hlt
  have hmem_top : Nat.nth Nat.Prime L.length ∈ L :=
    (hmem _).mpr ⟨Nat.lt_of_not_ge hlt, Nat.prime_nth_prime L.length⟩
  obtain ⟨k, hk_lt, hk_eq⟩ := List.getElem_of_mem hmem_top
  exact Nat.ne_of_lt (hmono hk_lt) (by rw [hmain k hk_lt, hk_eq])

/-- The `i`-th prime (zero-indexed) agrees with the `i`-th entry of `first100Primes` for
`i < 100`. -/
theorem nth_prime_eq_first100Primes (i : Fin 100) :
    Nat.nth Nat.Prime i.1 =
      first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2) :=
  (nth_prime_eq_of_sorted_primes first100Primes 547 first100Primes_pairwise
    mem_first100Primes_iff).1 i.1 (by rw [length_first100Primes]; exact i.2)

/-- The `100`-th prime (zero-indexed) is at least `547`. -/
theorem le_nth_prime_100 : 547 ≤ Nat.nth Nat.Prime 100 := by
  have h := (nth_prime_eq_of_sorted_primes first100Primes 547 first100Primes_pairwise
    mem_first100Primes_iff).2
  rwa [length_first100Primes] at h

/-! ### Distortion schedule and prime weights -/

/-- Distortion parameter `6 / 25` applied to primes beyond index `99`. -/
noncomputable def houghDelta : ℝ := 6 / 25

/-- Definitional equation for `houghDelta`. -/
theorem houghDelta_def : houghDelta = 6 / 25 := by unfold houghDelta; rfl

/-- `houghDelta` is strictly positive. -/
theorem houghDelta_pos : 0 < houghDelta := by rw [houghDelta_def]; norm_num

/-- `houghDelta` is strictly less than `1`. -/
theorem houghDelta_lt_one : houghDelta < 1 := by rw [houghDelta_def]; norm_num

/-- Round-dependent distortion schedule: `0` for `j < 100` and `houghDelta` for `j ≥ 100`. -/
noncomputable def houghSchedule (j : ℕ) : ℝ := if j < 100 then 0 else houghDelta

/-- Function-level definitional equation for `houghSchedule`. -/
theorem houghSchedule_def :
    houghSchedule = fun j ↦ if j < 100 then 0 else houghDelta := by
  unfold houghSchedule; rfl

/-- Pointwise evaluation of `houghSchedule`. -/
theorem houghSchedule_apply (j : ℕ) :
    houghSchedule j = if j < 100 then 0 else houghDelta := by
  rw [houghSchedule_def]

/-- Evaluation of `houghSchedule` below index `100`. -/
@[simp]
theorem houghSchedule_of_lt {j : ℕ} (hj : j < 100) : houghSchedule j = 0 := by
  rw [houghSchedule_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hj h

/-- Evaluation of `houghSchedule` at or above index `100`. -/
@[simp]
theorem houghSchedule_of_ge {j : ℕ} (hj : 100 ≤ j) : houghSchedule j = houghDelta := by
  rw [houghSchedule_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd hj (Nat.not_le_of_lt h)

/-- `houghSchedule` is everywhere nonnegative. -/
theorem houghSchedule_nonneg (j : ℕ) : 0 ≤ houghSchedule j := by
  by_cases hj : j < 100
  · rw [houghSchedule_of_lt hj]
  · rw [houghSchedule_of_ge (Nat.le_of_not_lt hj)]; exact le_of_lt houghDelta_pos

/-- `houghSchedule` is everywhere strictly less than `1`. -/
theorem houghSchedule_lt_one (j : ℕ) : houghSchedule j < 1 := by
  by_cases hj : j < 100
  · rw [houghSchedule_of_lt hj]; norm_num
  · rw [houghSchedule_of_ge (Nat.le_of_not_lt hj)]; exact houghDelta_lt_one

/-- Effective weight `((1 - houghSchedule j) * p_j)⁻¹` associated with the `j`-th prime `p_j`. -/
noncomputable def houghWeight (j : ℕ) : ℝ :=
  ((1 - houghSchedule j) * (Nat.nth Nat.Prime j : ℝ))⁻¹

/-- Function-level definitional equation for `houghWeight`. -/
theorem houghWeight_def :
    houghWeight = fun j ↦ ((1 - houghSchedule j) * (Nat.nth Nat.Prime j : ℝ))⁻¹ := by
  unfold houghWeight; rfl

/-- Pointwise evaluation of `houghWeight`. -/
theorem houghWeight_apply (j : ℕ) :
    houghWeight j = ((1 - houghSchedule j) * (Nat.nth Nat.Prime j : ℝ))⁻¹ := by
  rw [houghWeight_def]

/-- `houghWeight` is everywhere nonnegative. -/
theorem houghWeight_nonneg (j : ℕ) : 0 ≤ houghWeight j := by
  rw [houghWeight_apply]
  have h1 : 0 < 1 - houghSchedule j := sub_pos.mpr (houghSchedule_lt_one j)
  have h2 : (0 : ℝ) < (Nat.nth Nat.Prime j : ℝ) := by exact_mod_cast (Nat.prime_nth_prime j).pos
  positivity

/-- `houghWeight` is everywhere strictly less than `1`. -/
theorem houghWeight_lt_one (j : ℕ) : houghWeight j < 1 := by
  rw [houghWeight_apply]
  have hp : (2 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
    exact_mod_cast (Nat.prime_nth_prime j).two_le
  have hs : (19 / 25 : ℝ) ≤ 1 - houghSchedule j := by
    by_cases hj : j < 100
    · rw [houghSchedule_of_lt hj]; norm_num
    · rw [houghSchedule_of_ge (Nat.le_of_not_lt hj), houghDelta_def]; norm_num
  exact inv_lt_one_of_one_lt₀ (by nlinarith)

/-- For every prime index `j ≥ 100`, `houghWeight j ≤ 1 / 400`. -/
theorem houghWeight_le_inv_400 {j : ℕ} (hj : 100 ≤ j) : houghWeight j ≤ 1 / 400 := by
  rw [houghWeight_apply, houghSchedule_of_ge hj, houghDelta_def, one_div]
  have hp : (547 : ℝ) ≤ (Nat.nth Nat.Prime j : ℝ) := by
    exact_mod_cast le_trans le_nth_prime_100
      ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone hj)
  exact inv_anti₀ (by norm_num) (by linarith)

/-! ### Part 1: finite Rankin product over the first 100 primes -/

private def first100Sqrt100 : List ℕ :=
  [14, 17, 22, 26, 33, 36, 41, 43, 47, 53,
   55, 60, 64, 65, 68, 72, 76, 78, 81, 84,
   85, 88, 91, 94, 98, 100, 101, 103, 104, 106,
   112, 114, 117, 117, 122, 122, 125, 127, 129, 131,
   133, 134, 138, 138, 140, 141, 145, 149, 150, 151,
   152, 154, 155, 158, 160, 162, 164, 164, 166, 167,
   168, 171, 175, 176, 176, 178, 181, 183, 186, 186,
   187, 189, 191, 193, 194, 195, 197, 199, 200, 202,
   204, 205, 207, 208, 209, 210, 211, 213, 214, 215,
   216, 218, 220, 221, 223, 224, 225, 228, 228, 232]

private lemma length_first100Sqrt100 : first100Sqrt100.length = 100 := by
  unfold first100Sqrt100; decide

private lemma first100Sqrt100_valid :
    (List.zipWith (fun p a ↦ decide (10 < a ∧ a * a ≤ 100 * p))
      first100Primes first100Sqrt100).all id = true := by
  unfold first100Primes first100Sqrt100; decide

private lemma first100Sqrt100_getElem_valid (i : Fin 100) :
    10 < first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2) ∧
      (first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2)) *
        (first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2)) ≤
        100 * (first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2)) := by
  have hi_zip : i.1 < (List.zipWith (fun p a ↦ decide (10 < a ∧ a * a ≤ 100 * p))
      first100Primes first100Sqrt100).length := by
    rw [List.length_zipWith, length_first100Primes, length_first100Sqrt100, min_self]
    exact i.2
  have hmem := (List.all_eq_true.mp first100Sqrt100_valid) _ (List.getElem_mem hi_zip)
  simpa only [List.getElem_zipWith, id_eq, decide_eq_true_eq] using hmem

private lemma part1_nat_prod_lt :
    first100Sqrt100.prod < 10 ^ 6 * (first100Sqrt100.map (· - 10)).prod := by
  unfold first100Sqrt100; decide

private lemma part1_den_pos : 0 < (first100Sqrt100.map (· - 10)).prod := by
  unfold first100Sqrt100; decide

private lemma prod_fin_getElem_natCast (L : List ℕ) (n : ℕ) (hL : L.length = n) (f : ℕ → ℕ) :
    (∏ i : Fin n, (f (L[i.1]'(by rw [hL]; exact i.2)) : ℝ)) = (((L.map f).prod : ℕ) : ℝ) := by
  subst hL
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, Fin.prod_univ_succ, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ, List.map_cons, List.prod_cons,
      Nat.cast_mul, ih]

private lemma inv_one_sub_inv_sqrt_le {p a : ℕ} (ha : 10 < a) (hsq : a * a ≤ 100 * p) :
    (1 - (Real.sqrt (p : ℝ))⁻¹)⁻¹ ≤ (a : ℝ) / ((a - 10 : ℕ) : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hsq_r : ((a : ℝ) / 10) ^ 2 ≤ (p : ℝ) := by
    have h : ((a * a : ℕ) : ℝ) ≤ ((100 * p : ℕ) : ℝ) := by exact_mod_cast hsq
    push_cast at h; nlinarith
  have hsqrt : (a : ℝ) / 10 ≤ Real.sqrt (p : ℝ) := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (a : ℝ) / 10)]
    exact Real.sqrt_le_sqrt hsq_r
  have hinv : (Real.sqrt (p : ℝ))⁻¹ ≤ 10 / (a : ℝ) := by
    simpa [inv_div] using inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) / 10) hsqrt
  have hsub_pos : (0 : ℝ) < ((a - 10 : ℕ) : ℝ) / (a : ℝ) := by
    have : (0 : ℝ) < ((a - 10 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < a - 10)
    positivity
  have hsub_le : ((a - 10 : ℕ) : ℝ) / (a : ℝ) ≤ 1 - (Real.sqrt (p : ℝ))⁻¹ := by
    rw [Nat.cast_sub (by omega : 10 ≤ a)]
    have : ((a : ℝ) - 10) / (a : ℝ) = 1 - 10 / (a : ℝ) := by field_simp
    linarith
  simpa [inv_div] using inv_anti₀ hsub_pos hsub_le

/-- Small-prime Rankin product `(10^8)⁻¹ * ∏_{i < K} (1 - p_i^{-1/2})⁻¹`. -/
@[irreducible]
noncomputable def houghPart1Bound (K : ℕ) : ℝ :=
  (10 ^ 8 : ℝ)⁻¹ * ∏ i : Fin K, (1 - (Real.sqrt (Nat.nth Nat.Prime i.1 : ℝ))⁻¹)⁻¹

/-- Definitional equation for `houghPart1Bound`. -/
theorem houghPart1Bound_def (K : ℕ) :
    houghPart1Bound K =
      (10 ^ 8 : ℝ)⁻¹ * ∏ i : Fin K, (1 - (Real.sqrt (Nat.nth Nat.Prime i.1 : ℝ))⁻¹)⁻¹ := by
  unfold houghPart1Bound; rfl

/-- The small-prime Rankin product over the first `100` primes is strictly below `1 / 100`. -/
theorem hough_part1_prod_lt : houghPart1Bound 100 < 1 / 100 := by
  rw [houghPart1Bound_def]
  have hprod_le :
      (∏ i : Fin 100, (1 - (Real.sqrt (Nat.nth Nat.Prime i.1 : ℝ))⁻¹)⁻¹) ≤
        ∏ i : Fin 100,
          ((first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2) : ℝ) /
            (((first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2) - 10 : ℕ) :
              ℝ))) := by
    apply Finset.prod_le_prod₀
    · intro i _
      have hp2 : (2 : ℝ) ≤ (Nat.nth Nat.Prime i.1 : ℝ) := by
        exact_mod_cast (Nat.prime_nth_prime i.1).two_le
      have hsq1 : (1 : ℝ) < Real.sqrt (Nat.nth Nat.Prime i.1 : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      exact inv_nonneg.mpr (by linarith [inv_lt_one_of_one_lt₀ hsq1])
    · intro i _
      rw [nth_prime_eq_first100Primes i]
      exact inv_one_sub_inv_sqrt_le (first100Sqrt100_getElem_valid i).1
        (first100Sqrt100_getElem_valid i).2
  set num1 : ℕ := first100Sqrt100.prod
  set den1 : ℕ := (first100Sqrt100.map (· - 10)).prod
  have hrhs_eq :
      (∏ i : Fin 100,
        ((first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2) : ℝ) /
          (((first100Sqrt100[i.1]'(by rw [length_first100Sqrt100]; exact i.2) - 10 : ℕ) : ℝ)))) =
        (num1 : ℝ) / (den1 : ℝ) := by
    rw [Finset.prod_div_distrib,
      prod_fin_getElem_natCast first100Sqrt100 100 length_first100Sqrt100 (fun n ↦ n),
      prod_fin_getElem_natCast first100Sqrt100 100 length_first100Sqrt100 (· - 10), List.map_id']
  have hden_pos : (0 : ℝ) < (den1 : ℝ) := by exact_mod_cast part1_den_pos
  have hdiv_lt : (num1 : ℝ) / (den1 : ℝ) < (10 ^ 6 : ℝ) := by
    rw [div_lt_iff₀ hden_pos]; exact_mod_cast part1_nat_prod_lt
  have hprod_lt :
      (∏ i : Fin 100, (1 - (Real.sqrt (Nat.nth Nat.Prime i.1 : ℝ))⁻¹)⁻¹) < (10 ^ 6 : ℝ) :=
    lt_of_le_of_lt (hprod_le.trans_eq hrhs_eq) hdiv_lt
  nlinarith

/-! ### Finite prefix product over the first 100 primes -/

private lemma prefix_nat_prod_lt :
    (first100Primes.map (fun p ↦ p * (p + 1))).prod <
      870 * (first100Primes.map (fun p ↦ (p - 1) ^ 2)).prod := by
  unfold first100Primes; decide

private lemma prefix_den_pos :
    0 < (first100Primes.map (fun p ↦ (p - 1) ^ 2)).prod := by
  unfold first100Primes; decide

/-- Prefix distortion product `∏_{i < K} (1 + houghWeight i) / (1 - houghWeight i)^2`. -/
@[irreducible]
noncomputable def houghPrefixProd (K : ℕ) : ℝ :=
  ∏ i ∈ Finset.range K, (1 + houghWeight i) / (1 - houghWeight i) ^ 2

/-- Definitional equation for `houghPrefixProd`. -/
theorem houghPrefixProd_def (K : ℕ) :
    houghPrefixProd K =
      ∏ i ∈ Finset.range K, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 := by
  unfold houghPrefixProd; rfl

/-- The distortion prefix product over the first `100` primes is strictly less than `870`. -/
theorem hough_prefix_prod_lt : houghPrefixProd 100 < 870 := by
  rw [houghPrefixProd_def, ← Fin.prod_univ_eq_prod_range]
  have hterm : ∀ i : Fin 100,
      (1 + houghWeight i.1) / (1 - houghWeight i.1) ^ 2 =
        (((first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2) *
          (first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2) + 1) : ℕ) : ℝ)) /
          ((((first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2) - 1) ^ 2 : ℕ) :
            ℝ)) := by
    intro i
    rw [houghWeight_apply, houghSchedule_of_lt i.2, sub_zero, one_mul,
      nth_prime_eq_first100Primes i]
    set p := first100Primes[i.1]'(by rw [length_first100Primes]; exact i.2)
    have hp2 : 2 ≤ p := ((mem_first100Primes_iff p).mp (List.getElem_mem _)).2.two_le
    have hp_ne : (p : ℝ) ≠ 0 := by positivity
    have hp1_ne : (p : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
      linarith
    push_cast
    rw [Nat.cast_sub (Nat.one_le_of_lt hp2), Nat.cast_one]
    field_simp
  simp_rw [hterm]
  rw [Finset.prod_div_distrib,
    prod_fin_getElem_natCast first100Primes 100 length_first100Primes (fun p ↦ p * (p + 1)),
    prod_fin_getElem_natCast first100Primes 100 length_first100Primes (fun p ↦ (p - 1) ^ 2)]
  have hden_pos : (0 : ℝ) < (((first100Primes.map (fun p ↦ (p - 1) ^ 2)).prod : ℕ) : ℝ) := by
    exact_mod_cast prefix_den_pos
  rw [div_lt_iff₀ hden_pos]
  exact_mod_cast prefix_nat_prod_lt

/-! ### Analytic tail bounds (Part 2) -/

/-- Mean-value comparison `((i + 1) log (i + 1))⁻¹ ≤ log (log (i + 1)) - log (log i)` for
`i ≥ 100`. -/
theorem inv_mul_log_le_log_log_sub {i : ℕ} (hi : 100 ≤ i) :
    ((i + 1 : ℝ) * Real.log (i + 1 : ℝ))⁻¹ ≤
      Real.log (Real.log (i + 1 : ℝ)) - Real.log (Real.log (i : ℝ)) := by
  have hi_r : (100 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  let a : ℝ := (i : ℝ)
  let b : ℝ := (i + 1 : ℝ)
  have hab : a < b := by dsimp only [a, b]; linarith
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt (fun x ↦ Real.log (Real.log x)) (t * Real.log t)⁻¹ t := by
    intro t ht
    have ht1 : (1 : ℝ) < t := by have := ht.1; dsimp only [a] at this; linarith
    have hlog_pos : 0 < Real.log t := Real.log_pos ht1
    have hcomp := (Real.hasDerivAt_log (ne_of_gt hlog_pos)).comp t
      (Real.hasDerivAt_log (by linarith))
    rwa [show (Real.log t)⁻¹ * t⁻¹ = (t * Real.log t)⁻¹ by rw [mul_inv, mul_comm]] at hcomp
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.log (Real.log x))
    (fun t ↦ (t * Real.log t)⁻¹) hab
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  rw [show b - a = 1 by dsimp only [a, b]; ring, div_one] at hslope
  have hc1 : (1 : ℝ) < c := by have := hc.1; dsimp only [a] at this; linarith
  have hlogc_pos : 0 < Real.log c := Real.log_pos hc1
  have hle_prod : c * Real.log c ≤ b * Real.log b :=
    mul_le_mul (le_of_lt hc.2) (Real.log_le_log (by linarith) (le_of_lt hc.2))
      (le_of_lt hlogc_pos) (by linarith)
  simpa only [a, b, hslope] using inv_anti₀ (mul_pos (by linarith) hlogc_pos) hle_prod

/-- Elementary exponential upper bound for `(1 + x) / (1 - x)^2` on `[0, 1/400]`. -/
theorem one_add_div_one_sub_sq_le_exp {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 400) :
    (1 + x) / (1 - x) ^ 2 ≤ Real.exp ((1199 / 399 : ℝ) * x) := by
  have h1x_pos : 0 < 1 - x := by linarith
  have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
  have hinv_le : (1 - x)⁻¹ ≤ 400 / 399 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 399 / 400)
      (by linarith : (399 / 400 : ℝ) ≤ 1 - x)
    norm_num at h; exact h
  have hinv_eq : (1 - x)⁻¹ = 1 + x / (1 - x) := by field_simp; ring
  have hfrac_le : x / (1 - x) ≤ (400 / 399 : ℝ) * x := by
    rw [div_eq_mul_inv, mul_comm (400 / 399 : ℝ) x]
    exact mul_le_mul_of_nonneg_left hinv_le hx0
  have h2 : (1 - x)⁻¹ ≤ Real.exp ((400 / 399 : ℝ) * x) :=
    calc (1 - x)⁻¹ = x / (1 - x) + 1 := by linarith [hinv_eq]
      _ ≤ Real.exp (x / (1 - x)) := Real.add_one_le_exp _
      _ ≤ Real.exp ((400 / 399 : ℝ) * x) := Real.exp_le_exp.mpr hfrac_le
  have h2_sq : ((1 - x)⁻¹) ^ 2 ≤ Real.exp ((800 / 399 : ℝ) * x) := by
    have hsq := pow_le_pow_left₀ (inv_nonneg.mpr (le_of_lt h1x_pos)) h2 2
    rw [← Real.exp_nat_mul] at hsq
    rwa [show (2 : ℕ) * ((400 / 399 : ℝ) * x) = (800 / 399 : ℝ) * x by push_cast; ring] at hsq
  calc (1 + x) / (1 - x) ^ 2
      = (1 + x) * ((1 - x)⁻¹) ^ 2 := by rw [div_eq_mul_inv, inv_pow]
    _ ≤ Real.exp x * Real.exp ((800 / 399 : ℝ) * x) :=
        mul_le_mul h1 h2_sq (sq_nonneg _) (le_of_lt (Real.exp_pos _))
    _ = Real.exp ((1199 / 399 : ℝ) * x) := by rw [← Real.exp_add]; congr 1; ring

/-- Rosser-based exponential bound on each tail distortion factor for `i ≥ 100`. -/
theorem hough_factor_le_exp {i : ℕ} (hi : 100 ≤ i) :
    (1 + houghWeight i) / (1 - houghWeight i) ^ 2 ≤
      Real.exp (4 * ((i + 1 : ℝ) * Real.log (i + 1 : ℝ))⁻¹) := by
  refine (one_add_div_one_sub_sq_le_exp (houghWeight_nonneg i)
    (houghWeight_le_inv_400 hi)).trans (Real.exp_le_exp.mpr ?_)
  rw [houghWeight_apply, houghSchedule_of_ge hi, houghDelta_def]
  have hi_r : (100 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi
  have hden_pos : 0 < (i + 1 : ℝ) * Real.log (i + 1 : ℝ) :=
    mul_pos (by linarith) (Real.log_pos (by linarith))
  have hinv_p : (Nat.nth Nat.Prime i : ℝ)⁻¹ ≤ ((i + 1 : ℝ) * Real.log (i + 1 : ℝ))⁻¹ :=
    inv_anti₀ hden_pos (Nat.rosser_nth_prime_lower_bound i)
  rw [show (1199 / 399 : ℝ) * ((1 - 6 / 25) * (Nat.nth Nat.Prime i : ℝ))⁻¹ =
      (29975 / 7581 : ℝ) * (Nat.nth Nat.Prime i : ℝ)⁻¹ by rw [mul_inv]; ring]
  calc (29975 / 7581 : ℝ) * (Nat.nth Nat.Prime i : ℝ)⁻¹
      ≤ (29975 / 7581 : ℝ) * ((i + 1 : ℝ) * Real.log (i + 1 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_left hinv_p (by norm_num)
    _ ≤ 4 * ((i + 1 : ℝ) * Real.log (i + 1 : ℝ))⁻¹ :=
        mul_le_mul_of_nonneg_right (by norm_num) (inv_nonneg.mpr (le_of_lt hden_pos))

private lemma sum_Ico_sub_succ (g : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, (g (i + 1) - g i) = g b - g a := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hk ih => rw [Finset.sum_Ico_succ_top hk, ih]; ring

/-- Telescoping bound on the tail product of distortion factors from `100` to `j`. -/
theorem hough_tail_prod_le {j : ℕ} (hj : 100 ≤ j) :
    ∏ i ∈ Finset.Ico 100 j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 ≤
      (Real.log (j + 1 : ℝ) / Real.log (100 : ℝ)) ^ 4 := by
  have hprod_le :
      (∏ i ∈ Finset.Ico 100 j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) ≤
        ∏ i ∈ Finset.Ico 100 j,
          Real.exp (4 * (Real.log (Real.log (i + 1 : ℝ)) - Real.log (Real.log (i : ℝ)))) := by
    refine Finset.prod_le_prod₀
      (fun i _ ↦ div_nonneg (by linarith [houghWeight_nonneg i]) (sq_nonneg _))
      (fun i hi ↦ ?_)
    have hi100 : 100 ≤ i := (Finset.mem_Ico.mp hi).1
    exact (hough_factor_le_exp hi100).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (inv_mul_log_le_log_log_sub hi100) (by norm_num)))
  have hsum_eq :
      (∑ i ∈ Finset.Ico 100 j,
        4 * (Real.log (Real.log (i + 1 : ℝ)) - Real.log (Real.log (i : ℝ)))) =
        4 * (Real.log (Real.log (j : ℝ)) - Real.log (Real.log (100 : ℝ))) := by
    rw [← Finset.mul_sum]
    congr 1
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using
      sum_Ico_sub_succ (fun n ↦ Real.log (Real.log (n : ℝ))) hj
  have hj_r : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hlog100_pos : 0 < Real.log (100 : ℝ) := Real.log_pos (by norm_num)
  have hlogj_pos : 0 < Real.log (j : ℝ) := Real.log_pos (by linarith)
  have hlogj1_pos : 0 < Real.log (j + 1 : ℝ) := Real.log_pos (by linarith)
  have hlog_mono : Real.log (Real.log (j : ℝ)) ≤ Real.log (Real.log (j + 1 : ℝ)) :=
    Real.log_le_log hlogj_pos (Real.log_le_log (by linarith) (by linarith))
  calc ∏ i ∈ Finset.Ico 100 j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2
      ≤ Real.exp (∑ i ∈ Finset.Ico 100 j,
          4 * (Real.log (Real.log (i + 1 : ℝ)) - Real.log (Real.log (i : ℝ)))) := by
        rw [Real.exp_sum]; exact hprod_le
    _ = Real.exp (4 * (Real.log (Real.log (j : ℝ)) - Real.log (Real.log (100 : ℝ)))) := by
        rw [hsum_eq]
    _ ≤ Real.exp (4 * (Real.log (Real.log (j + 1 : ℝ)) - Real.log (Real.log (100 : ℝ)))) :=
        Real.exp_le_exp.mpr (by linarith)
    _ = (Real.exp (Real.log (Real.log (j + 1 : ℝ)) - Real.log (Real.log (100 : ℝ)))) ^ 4 := by
        rw [← Real.exp_nat_mul]; norm_num
    _ = (Real.log (j + 1 : ℝ) / Real.log (100 : ℝ)) ^ 4 := by
        rw [Real.exp_sub, Real.exp_log hlogj1_pos, Real.exp_log hlog100_pos]

private lemma log_div_antitone {c b : ℝ} (hc : 3 ≤ c) (hcb : c ≤ b) :
    Real.log b / b ≤ Real.log c / c := by
  rcases eq_or_lt_of_le hcb with rfl | hlt
  · exact le_rfl
  · have hderiv : ∀ t ∈ Set.Icc c b,
        HasDerivAt (fun x ↦ Real.log x / x) ((1 - Real.log t) / t ^ 2) t := by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      convert (Real.hasDerivAt_log ht0).div (hasDerivAt_id t) ht0 using 1
      · funext x; rfl
      · simp only [id_eq]; rw [inv_mul_cancel₀ ht0, mul_one]
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ Real.log x / x)
      (fun t ↦ (1 - Real.log t) / t ^ 2) hlt
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
    have hexp_lt : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
    have hlog_ge : 1 ≤ Real.log ξ := by
      rw [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith [hξ.1])
    have hnonpos : (Real.log b / b - Real.log c / c) / (b - c) ≤ 0 := by
      rw [← hslope]
      exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg ξ)
    have hbc_pos : 0 < b - c := sub_pos.mpr hlt
    have hmul := mul_nonpos_of_nonpos_of_nonneg hnonpos (le_of_lt hbc_pos)
    rw [div_mul_cancel₀ _ (ne_of_gt hbc_pos)] at hmul
    linarith

/-- Telescoping comparison for `(log (j + 1))^2 / (j + 1)^2` against the antiderivative
`((log t)^2 + 2 log t + 2) / t` for `j ≥ 100`. -/
theorem log_sq_div_sq_le_aux_sub {j : ℕ} (hj : 100 ≤ j) :
    (Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2 ≤
      ((Real.log (j : ℝ)) ^ 2 + 2 * Real.log (j : ℝ) + 2) / (j : ℝ) -
        ((Real.log (j + 1 : ℝ)) ^ 2 + 2 * Real.log (j + 1 : ℝ) + 2) / (j + 1 : ℝ) := by
  let a : ℝ := (j : ℝ)
  let b : ℝ := (j + 1 : ℝ)
  have hj_r : (100 : ℝ) ≤ a := by dsimp only [a]; exact_mod_cast hj
  have hab : a < b := by dsimp only [a, b]; linarith
  let h : ℝ → ℝ := fun t ↦ ((Real.log t) ^ 2 + 2 * Real.log t + 2) / t
  have hderiv : ∀ t ∈ Set.Icc a b,
      HasDerivAt h (-((Real.log t) ^ 2 / t ^ 2)) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hd_log := Real.hasDerivAt_log ht0
    have hd_num := ((hd_log.pow 2).add (hd_log.const_mul 2)).add (hasDerivAt_const t 2)
    convert hd_num.div (hasDerivAt_id t) ht0 using 1
    · funext x; rfl
    · simp only [Pi.add_apply, Pi.pow_apply, id_eq, Nat.cast_ofNat]
      field_simp; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope h
    (fun t ↦ -((Real.log t) ^ 2 / t ^ 2)) hab
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Set.Ioo_subset_Icc_self ht))
  rw [show b - a = 1 by dsimp only [a, b]; ring, div_one] at hslope
  have hanti := log_div_antitone (by linarith [hc.1]) (le_of_lt hc.2)
  have hlb_nn : 0 ≤ Real.log b / b := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hsq_le := pow_le_pow_left₀ hlb_nn hanti 2
  rw [div_pow, div_pow] at hsq_le
  have heq : (Real.log c) ^ 2 / c ^ 2 = h a - h b := by linarith
  simpa only [a, b, h, heq] using hsq_le

/-- Explicit lower bound `9 / 2 ≤ log 100`. -/
theorem nine_halves_le_log_hundred : (9 / 2 : ℝ) ≤ Real.log (100 : ℝ) := by
  have hexp9 : Real.exp 9 < (100 : ℝ) ^ 2 := by
    rw [show Real.exp 9 = (Real.exp 1) ^ 9 by rw [← Real.exp_nat_mul]; norm_num]
    have hpow : (Real.exp 1) ^ 9 < (11 / 4 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ (by linarith [Real.exp_one_lt_d9])
        (le_of_lt (Real.exp_pos 1)) (by norm_num)
    exact hpow.trans (by norm_num)
  have hlog : (9 : ℝ) ≤ Real.log ((100 : ℝ) ^ 2) := by
    rw [← Real.log_exp 9]
    exact Real.log_le_log (Real.exp_pos 9) (le_of_lt hexp9)
  rw [Real.log_pow] at hlog; push_cast at hlog; linarith

/-- The Part 2 tail sum over primes `j ≥ 100` is strictly below `95 / 100` for every `N`. -/
theorem hough_part2_sum_lt (N : ℕ) :
    (4 * houghDelta * (1 - houghDelta))⁻¹ *
      ∑ j ∈ Finset.Ico 100 N,
        ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ * (1 - houghWeight j)⁻¹ *
          ∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 < 95 / 100 := by
  set L : ℝ := Real.log (100 : ℝ)
  have hL_ge : (9 / 2 : ℝ) ≤ L := nine_halves_le_log_hundred
  have hL_pos : 0 < L := by linarith
  set C : ℝ := (400 / 399 : ℝ) * 870 / L ^ 4
  have hterm_le : ∀ j ∈ Finset.Ico 100 N,
      ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ * (1 - houghWeight j)⁻¹ *
          (∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) ≤
        C * ((Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2) := by
    intro j hj
    have hj100 : 100 ≤ j := (Finset.mem_Ico.mp hj).1
    have hj_r : (100 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj100
    have hj1_pos : (0 : ℝ) < (j + 1 : ℝ) := by linarith
    have hlj1_pos : 0 < Real.log (j + 1 : ℝ) := Real.log_pos (by linarith)
    have hfac_nn : ∀ i, 0 ≤ (1 + houghWeight i) / (1 - houghWeight i) ^ 2 := fun i ↦
      div_nonneg (by linarith [houghWeight_nonneg i]) (sq_nonneg _)
    have hprod_bound :
        (∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) ≤
          870 * (Real.log (j + 1 : ℝ) / L) ^ 4 := by
      have hpre :
          (∏ i ∈ Finset.range 100, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) < 870 := by
        simpa [houghPrefixProd_def] using hough_prefix_prod_lt
      rw [← Finset.prod_range_mul_prod_Ico _ hj100]
      exact mul_le_mul (le_of_lt hpre) (hough_tail_prod_le hj100)
        (Finset.prod_nonneg fun i _ ↦ hfac_nn i) (by norm_num)
    have hw_bound : (1 - houghWeight j)⁻¹ ≤ 400 / 399 :=
      (inv_anti₀ (by norm_num : (0 : ℝ) < 399 / 400)
        (by linarith [houghWeight_le_inv_400 hj100] :
          (399 / 400 : ℝ) ≤ 1 - houghWeight j)).trans_eq (by norm_num)
    have hp_bound :
        ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ ≤ (((j + 1 : ℝ) * Real.log (j + 1 : ℝ)) ^ 2)⁻¹ := by
      have hpos : 0 < (j + 1 : ℝ) * Real.log (j + 1 : ℝ) := mul_pos hj1_pos hlj1_pos
      exact inv_anti₀ (sq_pos_of_pos hpos)
        (pow_le_pow_left₀ (le_of_lt hpos) (Nat.rosser_nth_prime_lower_bound j) 2)
    have hmul1 := mul_le_mul hp_bound hw_bound
      (inv_nonneg.mpr (by linarith [houghWeight_lt_one j])) (inv_nonneg.mpr (sq_nonneg _))
    have hmul2 := mul_le_mul hmul1 hprod_bound
      (Finset.prod_nonneg fun i _ ↦ hfac_nn i) (by positivity)
    have hsimp :
        ((((j + 1 : ℝ) * Real.log (j + 1 : ℝ)) ^ 2)⁻¹ * (400 / 399 : ℝ)) *
            (870 * (Real.log (j + 1 : ℝ) / L) ^ 4) =
          C * ((Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2) := by
      dsimp only [C]
      have h1 : (j + 1 : ℝ) ≠ 0 := ne_of_gt hj1_pos
      have h2 : Real.log (j + 1 : ℝ) ≠ 0 := ne_of_gt hlj1_pos
      have h3 : L ≠ 0 := ne_of_gt hL_pos
      field_simp
    rwa [hsimp] at hmul2
  let aux : ℕ → ℝ := fun n ↦ ((Real.log (n : ℝ)) ^ 2 + 2 * Real.log (n : ℝ) + 2) / (n : ℝ)
  have haux_nn : ∀ n : ℕ, 100 ≤ n → 0 ≤ aux n := fun n hn ↦ by
    have hn_r : (100 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hln : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by linarith)
    dsimp only [aux]; positivity
  have hsum_aux :
      (∑ j ∈ Finset.Ico 100 N, (Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2) ≤ aux 100 := by
    by_cases hN : 100 ≤ N
    · calc ∑ j ∈ Finset.Ico 100 N, (Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2
          ≤ ∑ j ∈ Finset.Ico 100 N, (aux j - aux (j + 1)) := Finset.sum_le_sum fun j hj ↦ by
            simpa only [aux, Nat.cast_add, Nat.cast_one] using
              log_sq_div_sq_le_aux_sub (Finset.mem_Ico.mp hj).1
        _ = aux 100 - aux N := by
            have htel := sum_Ico_sub_succ (fun n ↦ -aux n) hN
            have hneg : ∀ j, aux j - aux (j + 1) = -aux (j + 1) - -aux j := fun j ↦ by ring
            simp_rw [hneg]; rw [htel]; ring
        _ ≤ aux 100 := by linarith [haux_nn N hN]
    · rw [Finset.Ico_eq_empty_of_le (by omega), Finset.sum_empty]
      exact haux_nn 100 le_rfl
  have hsum_le :
      (∑ j ∈ Finset.Ico 100 N,
        ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ * (1 - houghWeight j)⁻¹ *
          ∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2) ≤
        C * aux 100 :=
    calc _ ≤ ∑ j ∈ Finset.Ico 100 N, C * ((Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2) :=
            Finset.sum_le_sum hterm_le
      _ = C * ∑ j ∈ Finset.Ico 100 N, (Real.log (j + 1 : ℝ)) ^ 2 / (j + 1 : ℝ) ^ 2 := by
            rw [← Finset.mul_sum]
      _ ≤ C * aux 100 := mul_le_mul_of_nonneg_left hsum_aux (by positivity)
  have hLinv_le : L⁻¹ ≤ 2 / 9 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 9 / 2) hL_ge
    norm_num at h; exact h
  have hLinv_nn : 0 ≤ L⁻¹ := inv_nonneg.mpr (le_of_lt hL_pos)
  have hCaux_eq :
      C * aux 100 = (400 / 399 : ℝ) * 870 * ((L⁻¹ ^ 2 + 2 * L⁻¹ ^ 3 + 2 * L⁻¹ ^ 4) / 100) := by
    dsimp only [C, aux]
    have hL0 : L ≠ 0 := ne_of_gt hL_pos
    rw [show ((100 : ℕ) : ℝ) = (100 : ℝ) by norm_num]
    field_simp; ring
  have hCaux_le :
      C * aux 100 ≤ (400 / 399 : ℝ) * 870 *
        (((2 / 9 : ℝ) ^ 2 + 2 * (2 / 9 : ℝ) ^ 3 + 2 * (2 / 9 : ℝ) ^ 4) / 100) := by
    rw [hCaux_eq]
    have h2 := pow_le_pow_left₀ hLinv_nn hLinv_le 2
    have h3 := pow_le_pow_left₀ hLinv_nn hLinv_le 3
    have h4 := pow_le_pow_left₀ hLinv_nn hLinv_le 4
    exact mul_le_mul_of_nonneg_left (by linarith) (by norm_num)
  have hpref_pos : 0 < (4 * houghDelta * (1 - houghDelta))⁻¹ := by
    rw [houghDelta_def]; norm_num
  have hfinal_num :
      (4 * houghDelta * (1 - houghDelta))⁻¹ *
        ((400 / 399 : ℝ) * 870 *
          (((2 / 9 : ℝ) ^ 2 + 2 * (2 / 9 : ℝ) ^ 3 + 2 * (2 / 9 : ℝ) ^ 4) / 100)) < 95 / 100 := by
    rw [houghDelta_def]; norm_num
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_left (hsum_le.trans hCaux_le) (le_of_lt hpref_pos)) hfinal_num

/-- Combined Part 1 and Part 2 distortion union bound is strictly less than `1` for every `N`. -/
theorem hough_total_bound_lt_one (N : ℕ) :
    houghPart1Bound 100 +
      (4 * houghDelta * (1 - houghDelta))⁻¹ *
        ∑ j ∈ Finset.Ico 100 N,
          ((Nat.nth Nat.Prime j : ℝ) ^ 2)⁻¹ * (1 - houghWeight j)⁻¹ *
            ∏ i ∈ Finset.range j, (1 + houghWeight i) / (1 - houghWeight i) ^ 2 < 1 := by
  linarith [hough_part1_prod_lt, hough_part2_sum_lt N]

end Papers.arxiv_2211_01417.PrimeTail

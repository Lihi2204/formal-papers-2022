module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kannan Soundararajan, "The work of James
   Maynard", arXiv:2207.03463 (v1), https://arxiv.org/abs/2207.03463. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Nth
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Topology.ClusterPt
public import Papers.arxiv_2207_03463.SingularSeries

import PaperLib.NumberTheory.BoundedPrimeGaps.MaynardTao
import Mathlib.Data.Nat.Prime.Nth
import Mathlib.Data.Nat.PrimeFin

/-!
# Sieve Weights, First-Moment Prime Cluster Criteria, Bounded Prime Intervals, and Small Prime Gaps

This module formalizes the sieve-theoretic constructions, first-moment prime cluster arguments,
admissible $k$-tuple prime cluster theorems, bounded intervals containing many primes, and small
normalized prime spacings from Kannan Soundararajan's exposition of the work of James Maynard:

* **Selberg, Goldston–Pintz–Yıldırım, and Maynard–Tao sieve weights** (`selbergSieveWeight`,
  `gpySieveWeight`, `maynardTaoSieveWeight`), proved unconditionally under standard Lean axioms:
  exact divisor-sum definitions for $k$-tuples $(h_1, \dots, h_k)$, pointwise nonnegativity of all
  sieve weights, specialization of the Goldston–Pintz–Yıldırım weight at
  $\ell = 0$ to the standard Selberg $k$-tuple sieve weight, and benchmark evaluation of the
  Selberg and Maynard–Tao sieve weights for cutoffs $1 < R < 2$.
* **First-moment sieve criterion and weighted pigeonhole principle** (`tuplePrimeCount`,
  `weighted_sum_tuplePrimeCount_gt`, `exists_two_primes_of_weighted_sum_gt`,
  `exists_many_primes_of_weighted_sum_gt`), proved unconditionally under standard Lean axioms:
  counting prime translates in $n + \mathcal{H}$, compatibility with `Int.primeSet`, summation over
  $h \in \mathcal{H}$ transforming per-coordinate prime-weight lower bounds on $[x, 2x]$ into a
  strict first-moment inequality, and deduction of prime $2$-tuples and general prime $m$-clusters
  in $[x, 2x]$ from nonnegative sieve weights.
* **Maynard's admissible $k$-tuple prime clusters theorem and bounded-interval clusters**
  (`maynard_admissible_tuple_prime_clusters`, `maynard_admissible_tuple_prime_clusters_int`,
  `infinite_prime_clusters_factorialTuple`, `maynard_bounded_intervals_many_primes`), deduced from
  the `PaperLib` Maynard–Tao prime clusters pillar `Nat.maynard_tao_admissible_prime_clusters`
  together with the singular series admissibility equivalence and factorial admissible tuples from
  `Papers.arxiv_2207_03463.SingularSeries`.
* **Normalized prime spacings and the limit point $0 \in \mathcal{L}$** (`normalizedPrimeGap`,
  `normalizedPrimeGap_pos`, `infinite_prime_gap_le_mul_log`, `zero_clusterPt_normalizedPrimeGap`),
  formalizing $(p_{n+1} - p_n) / \log p_n > 0$, the infinitude of indices $n$ satisfying
  $p_{n+1} - p_n \le \varepsilon \log p_n$ for every $\varepsilon > 0$, and the fact that $0$ is a
  cluster point of the normalized prime spacings along `Filter.atTop` (via
  `Nat.exists_bounded_prime_gap` from `Nat.maynard_tao_admissible_prime_clusters`).

## Main declarations

* `Papers.arxiv_2207_03463.selbergSieveWeight`,
  `Papers.arxiv_2207_03463.selbergSieveWeight_nonneg`,
  `Papers.arxiv_2207_03463.gpySieveWeight`,
  `Papers.arxiv_2207_03463.gpySieveWeight_nonneg`,
  `Papers.arxiv_2207_03463.gpySieveWeight_zero_eq_selbergSieveWeight`,
  `Papers.arxiv_2207_03463.maynardTaoSieveWeight`,
  `Papers.arxiv_2207_03463.maynardTaoSieveWeight_nonneg`: Selberg, Goldston–Pintz–Yıldırım, and
  multi-dimensional Maynard–Tao sieve weights and their nonnegativity.
* `Papers.arxiv_2207_03463.tuplePrimeCount`,
  `Papers.arxiv_2207_03463.nonneg_and_toNat_prime_iff_mem_primeSet`,
  `Papers.arxiv_2207_03463.weighted_sum_tuplePrimeCount_gt`,
  `Papers.arxiv_2207_03463.exists_many_primes_of_weighted_sum_gt`,
  `Papers.arxiv_2207_03463.exists_two_primes_of_weighted_sum_gt`: prime count in $n + \mathcal{H}$
  and the first-moment sieve criterion on $[x, 2x]$.
* `Papers.arxiv_2207_03463.maynard_admissible_tuple_prime_clusters`,
  `Papers.arxiv_2207_03463.maynard_admissible_tuple_prime_clusters_int`,
  `Papers.arxiv_2207_03463.infinite_prime_clusters_factorialTuple`: Maynard's prime clusters
  theorem for finite integer sets $\mathcal{H}$ with $\mathfrak{S}(\mathcal{H}) > 0$, both over `ℕ`
  and over `ℤ`, instantiated on `factorialTuple`.
* `Papers.arxiv_2207_03463.maynard_bounded_intervals_many_primes`: Maynard's theorem that for
  every $m \ge 2$ there exists $C > 0$ such that $[n, n + C]$ contains at least $m$ primes for
  infinitely many $n \in \mathbb{N}$.
* `Papers.arxiv_2207_03463.normalizedPrimeGap`,
  `Papers.arxiv_2207_03463.normalizedPrimeGap_pos`,
  `Papers.arxiv_2207_03463.infinite_normalizedPrimeGap_lt`,
  `Papers.arxiv_2207_03463.infinite_prime_gap_le_mul_log`,
  `Papers.arxiv_2207_03463.zero_clusterPt_normalizedPrimeGap`: normalized consecutive prime
  spacings $(p_{n+1} - p_n) / \log p_n$ and the limit point $0 \in \mathcal{L}$.

## Source correspondence

* Kannan Soundararajan, *The work of James Maynard*, `arXiv:2207.03463v1` (`Laudatio.tex`):
  * *Opening headline Theorem 1* (lines 99–100):
    `maynard_bounded_intervals_many_primes`.
  * *Gaps between primes — normalized spacings and limit point $0 \in \mathcal{L}$* (lines
    179–186, 252): `normalizedPrimeGap`, `normalizedPrimeGap_pos`,
    `infinite_prime_gap_le_mul_log`, `zero_clusterPt_normalizedPrimeGap`.
  * *Gaps between primes — first-moment sieve criterion* (lines 190–201, displays `(5)` and `(6)`,
    and lines 227–228): `tuplePrimeCount`, `weighted_sum_tuplePrimeCount_gt`,
    `exists_two_primes_of_weighted_sum_gt`, `exists_many_primes_of_weighted_sum_gt`.
  * *Gaps between primes — Selberg, Goldston–Pintz–Yıldırım, and Maynard–Tao sieve weights* (lines
    202–226): `selbergSieveWeight`, `selbergSieveWeight_nonneg`, `gpySieveWeight`,
    `gpySieveWeight_nonneg`, `gpySieveWeight_zero_eq_selbergSieveWeight`, `maynardTaoSieveWeight`,
    `maynardTaoSieveWeight_nonneg`.
  * *Gaps between primes — Maynard's admissible $k$-tuple prime clusters theorem* (lines 229–231):
    `maynard_admissible_tuple_prime_clusters`, `maynard_admissible_tuple_prime_clusters_int`,
    `infinite_prime_clusters_factorialTuple`, and the deduction of Theorem 1 via `factorialTuple`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2207_03463

/-! ### 1. Selberg, Goldston–Pintz–Yıldırım, and Maynard–Tao Sieve Weights -/

/-- The standard Selberg $k$-tuple sieve weight
$$\Big(\sum_{\substack{1 \le d \le \lfloor R \rfloor \\ (d : \mathbb{Z}) \mid \prod_i (n + h_i)}}
  \mu(d) \Big(\frac{\log(R / d)}{\log R}\Big)^k\Big)^2$$
for shifts `h : Fin k → ℤ`, level parameter `R : ℝ`, and natural number `n : ℕ`. -/
noncomputable def selbergSieveWeight {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ ↦ (d : ℤ) ∣ ∏ i : Fin k, ((n : ℤ) + h i)),
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (R / (d : ℝ)) / Real.log R) ^ k) ^ 2

/-- Definitional unfolding of `selbergSieveWeight`. -/
theorem selbergSieveWeight_def {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (n : ℕ) :
    selbergSieveWeight h R n =
      (∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ ↦ (d : ℤ) ∣ ∏ i : Fin k, ((n : ℤ) + h i)),
        (ArithmeticFunction.moebius d : ℝ) * (Real.log (R / (d : ℝ)) / Real.log R) ^ k) ^ 2 := by
  rfl

/-- Pointwise nonnegativity of the Selberg $k$-tuple sieve weight. -/
theorem selbergSieveWeight_nonneg {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (n : ℕ) :
    0 ≤ selbergSieveWeight h R n :=
  sq_nonneg _

/-- For `R < 1`, the divisor range `1 ≤ d ≤ ⌊R⌋₊` is empty and `selbergSieveWeight` vanishes. -/
theorem selbergSieveWeight_eq_zero_of_lt_one {k : ℕ} (h : Fin k → ℤ) {R : ℝ} (hR : R < 1)
    (n : ℕ) : selbergSieveWeight h R n = 0 := by
  have hfl : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR
  simp [selbergSieveWeight, hfl]

/-- For cutoff `1 < R < 2`, the unique divisor in `selbergSieveWeight` is `d = 1`, and since
`Real.log R ≠ 0`, `Real.log (R / 1) / Real.log R = 1`, evaluating the weight to `1` for every
`k : ℕ`. -/
theorem selbergSieveWeight_of_one_lt_lt_two {k : ℕ} (h : Fin k → ℤ) {R : ℝ}
    (hR1 : 1 < R) (hR2 : R < 2) (n : ℕ) :
    selbergSieveWeight h R n = 1 := by
  have hfl : ⌊R⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using hR1.le, by norm_num; exact hR2⟩
  have hIcc : Finset.Icc 1 (1 : ℕ) = {1} := rfl
  rw [selbergSieveWeight, hfl, hIcc]
  have hfilt : ({1} : Finset ℕ).filter (fun d : ℕ ↦ (d : ℤ) ∣ ∏ i : Fin k, ((n : ℤ) + h i)) =
      {1} := by
    rw [Finset.filter_singleton, ite_eq_left_iff]
    intro hnot
    exact absurd (one_dvd _) hnot
  rw [hfilt, Finset.sum_singleton]
  have hlog_ne : Real.log R ≠ 0 := (Real.log_pos hR1).ne'
  simp [div_self hlog_ne]

/-- The Goldston–Pintz–Yıldırım $k$-tuple sieve weight with shifted exponent $k + \ell$,
$$\Big(\sum_{\substack{1 \le d \le \lfloor R \rfloor \\ (d : \mathbb{Z}) \mid \prod_i (n + h_i)}}
  \mu(d) \Big(\frac{\log(R / d)}{\log R}\Big)^{k + \ell}\Big)^2.$$ -/
noncomputable def gpySieveWeight {k : ℕ} (h : Fin k → ℤ) (ℓ : ℕ) (R : ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ ↦ (d : ℤ) ∣ ∏ i : Fin k, ((n : ℤ) + h i)),
    (ArithmeticFunction.moebius d : ℝ) * (Real.log (R / (d : ℝ)) / Real.log R) ^ (k + ℓ)) ^ 2

/-- Definitional unfolding of `gpySieveWeight`. -/
theorem gpySieveWeight_def {k : ℕ} (h : Fin k → ℤ) (ℓ : ℕ) (R : ℝ) (n : ℕ) :
    gpySieveWeight h ℓ R n =
      (∑ d ∈ (Finset.Icc 1 ⌊R⌋₊).filter (fun d : ℕ ↦ (d : ℤ) ∣ ∏ i : Fin k, ((n : ℤ) + h i)),
        (ArithmeticFunction.moebius d : ℝ) *
          (Real.log (R / (d : ℝ)) / Real.log R) ^ (k + ℓ)) ^ 2 := by
  rfl

/-- Pointwise nonnegativity of the Goldston–Pintz–Yıldırım sieve weight. -/
theorem gpySieveWeight_nonneg {k : ℕ} (h : Fin k → ℤ) (ℓ : ℕ) (R : ℝ) (n : ℕ) :
    0 ≤ gpySieveWeight h ℓ R n :=
  sq_nonneg _

/-- Setting the auxiliary exponent shift $\ell = 0$ in `gpySieveWeight` recovers the standard
Selberg $k$-tuple sieve weight `selbergSieveWeight`. -/
@[simp]
theorem gpySieveWeight_zero_eq_selbergSieveWeight {k : ℕ} (h : Fin k → ℤ) (R : ℝ) (n : ℕ) :
    gpySieveWeight h 0 R n = selbergSieveWeight h R n := by
  simp [gpySieveWeight, selbergSieveWeight]

/-- For `R < 1`, the divisor range `1 ≤ d ≤ ⌊R⌋₊` is empty and `gpySieveWeight` vanishes. -/
theorem gpySieveWeight_eq_zero_of_lt_one {k : ℕ} (h : Fin k → ℤ) (ℓ : ℕ) {R : ℝ} (hR : R < 1)
    (n : ℕ) : gpySieveWeight h ℓ R n = 0 := by
  have hfl : ⌊R⌋₊ = 0 := Nat.floor_eq_zero.mpr hR
  simp [gpySieveWeight, hfl]

/-- The multi-dimensional Maynard–Tao $k$-tuple sieve weight associated to shifts `h : Fin k → ℤ`,
test function `F : (Fin k → ℝ) → ℝ`, and level parameter `R : ℝ`:
$$\Big(\sum_{\substack{d \in \{1, \dots, \lfloor R \rfloor\}^k \\
  \forall i,\, (d_i : \mathbb{Z}) \mid n + h_i \\ \prod_i d_i \le R}}
  \Big(\prod_{i=1}^k \mu(d_i)\Big)
  F\Big(\frac{\log d_1}{\log R}, \dots, \frac{\log d_k}{\log R}\Big)\Big)^2.$$ -/
noncomputable def maynardTaoSieveWeight {k : ℕ} (h : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (R : ℝ) (n : ℕ) : ℝ :=
  (∑ d ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ⌊R⌋₊).filter
      (fun d : Fin k → ℕ ↦ (∀ i : Fin k, (d i : ℤ) ∣ (n : ℤ) + h i) ∧ (∏ i : Fin k, (d i : ℝ)) ≤ R),
    (∏ i : Fin k, (ArithmeticFunction.moebius (d i) : ℝ)) *
      F (fun i : Fin k ↦ Real.log (d i : ℝ) / Real.log R)) ^ 2

/-- Definitional unfolding of `maynardTaoSieveWeight`. -/
theorem maynardTaoSieveWeight_def {k : ℕ} (h : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (R : ℝ) (n : ℕ) :
    maynardTaoSieveWeight h F R n =
      (∑ d ∈ (Fintype.piFinset fun _ : Fin k ↦ Finset.Icc 1 ⌊R⌋₊).filter
          (fun d : Fin k → ℕ ↦
            (∀ i : Fin k, (d i : ℤ) ∣ (n : ℤ) + h i) ∧ (∏ i : Fin k, (d i : ℝ)) ≤ R),
        (∏ i : Fin k, (ArithmeticFunction.moebius (d i) : ℝ)) *
          F (fun i : Fin k ↦ Real.log (d i : ℝ) / Real.log R)) ^ 2 := by
  rfl

/-- Pointwise nonnegativity of the multi-dimensional Maynard–Tao sieve weight for every shift tuple
`h`, test function `F`, cutoff `R`, and integer `n`. -/
theorem maynardTaoSieveWeight_nonneg {k : ℕ} (h : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    (R : ℝ) (n : ℕ) : 0 ≤ maynardTaoSieveWeight h F R n :=
  sq_nonneg _

/-- For cutoff `1 < R < 2`, the unique divisor tuple in `maynardTaoSieveWeight` is
`d = fun _ ↦ 1`, and since `Real.log R ≠ 0`, `Real.log 1 / Real.log R = 0`, evaluating the weight
to `(F 0) ^ 2`. -/
theorem maynardTaoSieveWeight_of_one_lt_lt_two {k : ℕ} (h : Fin k → ℤ) (F : (Fin k → ℝ) → ℝ)
    {R : ℝ} (hR1 : 1 < R) (hR2 : R < 2) (n : ℕ) :
    maynardTaoSieveWeight h F R n = (F 0) ^ 2 := by
  have hfl : ⌊R⌋₊ = 1 :=
    (Nat.floor_eq_iff (by linarith)).mpr ⟨by simpa using hR1.le, by norm_num; exact hR2⟩
  have hIcc : Finset.Icc 1 (1 : ℕ) = {1} := rfl
  have hpi : (Fintype.piFinset fun _ : Fin k ↦ ({1} : Finset ℕ)) = {fun _ : Fin k ↦ 1} :=
    Fintype.piFinset_singleton (fun _ : Fin k ↦ (1 : ℕ))
  rw [maynardTaoSieveWeight, hfl, hIcc, hpi]
  have hfilt : ({fun _ : Fin k ↦ (1 : ℕ)} : Finset (Fin k → ℕ)).filter
      (fun d : Fin k → ℕ ↦
        (∀ i : Fin k, (d i : ℤ) ∣ (n : ℤ) + h i) ∧ (∏ i : Fin k, (d i : ℝ)) ≤ R) =
      {fun _ : Fin k ↦ 1} := by
    rw [Finset.filter_singleton, ite_eq_left_iff]
    intro hnot
    exfalso
    exact hnot ⟨fun _ ↦ one_dvd _, by simpa using hR1.le⟩
  rw [hfilt, Finset.sum_singleton]
  simp
  rfl

/-! ### 2. First-Moment Sieve Criterion for Prime Clusters -/

/-- The number of shifts `h ∈ H` for which `(n : ℤ) + h` is a prime natural number, expressed
computably via `0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime`. -/
def tuplePrimeCount (H : Finset ℤ) (n : ℕ) : ℕ :=
  (H.filter (fun h : ℤ ↦ 0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime)).card

/-- Definitional unfolding of `tuplePrimeCount`. -/
theorem tuplePrimeCount_def (H : Finset ℤ) (n : ℕ) :
    tuplePrimeCount H n =
      (H.filter (fun h : ℤ ↦ 0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime)).card := by
  rfl

/-- An integer `z : ℤ` is nonnegative with `z.toNat` prime if and only if `z` belongs to
`Int.primeSet`. -/
@[simp, grind =]
theorem nonneg_and_toNat_prime_iff_mem_primeSet {z : ℤ} :
    (0 ≤ z ∧ z.toNat.Prime) ↔ z ∈ Int.primeSet := by
  constructor
  · rintro ⟨hz, hp⟩
    exact Int.mem_primeSet_iff.mpr ⟨z.toNat, hp, Int.toNat_of_nonneg hz⟩
  · intro hz
    obtain ⟨p, hp, rfl⟩ := Int.mem_primeSet_iff.mp hz
    exact ⟨Nat.cast_nonneg p, by simpa using hp⟩

/-- The empty integer tuple contains zero prime translates at every `n`. -/
@[simp]
theorem tuplePrimeCount_empty (n : ℕ) : tuplePrimeCount ∅ n = 0 := by
  simp [tuplePrimeCount]

/-- Benchmark evaluation: at `n = 3`, the twin-prime shift set `{0, 2}` yields the twin-prime pair
`(3, 5)` and hence `tuplePrimeCount {0, 2} 3 = 2`. -/
theorem tuplePrimeCount_zero_two_three : tuplePrimeCount ({0, 2} : Finset ℤ) 3 = 2 := by
  decide

/-- `tuplePrimeCount H n` never exceeds `H.card`. -/
theorem tuplePrimeCount_le_card (H : Finset ℤ) (n : ℕ) :
    tuplePrimeCount H n ≤ H.card :=
  Finset.card_filter_le _ _

/-- Monotonicity of `tuplePrimeCount` with respect to subset inclusion on `H`. -/
theorem tuplePrimeCount_mono {H₁ H₂ : Finset ℤ} (hsub : H₁ ⊆ H₂) (n : ℕ) :
    tuplePrimeCount H₁ n ≤ tuplePrimeCount H₂ n :=
  Finset.card_le_card (Finset.filter_subset_filter _ hsub)

/-- Equivalence between finding a subset `S ⊆ H` of size at least `m` whose translates `n + h` lie
in `Int.primeSet` and the computable filter bound on `H`. -/
theorem exists_subset_card_le_mem_primeSet_iff (H : Finset ℤ) (n : ℤ) (m : ℕ) :
    (∃ S ⊆ H, m ≤ S.card ∧ ∀ h ∈ S, n + h ∈ Int.primeSet) ↔
      m ≤ (H.filter (fun h : ℤ ↦ 0 ≤ n + h ∧ (n + h).toNat.Prime)).card := by
  constructor
  · rintro ⟨S, hSH, hmS, hS⟩
    refine hmS.trans (Finset.card_le_card fun h hhS ↦ ?_)
    exact Finset.mem_filter.mpr ⟨hSH hhS, nonneg_and_toNat_prime_iff_mem_primeSet.mpr (hS h hhS)⟩
  · intro hm
    refine ⟨H.filter (fun h : ℤ ↦ 0 ≤ n + h ∧ (n + h).toNat.Prime),
      Finset.filter_subset _ H, hm, fun h hh ↦ ?_⟩
    exact nonneg_and_toNat_prime_iff_mem_primeSet.mp (Finset.mem_filter.mp hh).2

/-- **First-moment summation identity**: if a weight `w : ℕ → ℝ` on `Finset.Icc x (2 * x)` has
prime-translate weight strictly exceeding `(1 / H.card) * ∑ n ∈ Icc x (2 * x), w n` for every shift
`h ∈ H` of a nonempty finite integer tuple `H`, then the `tuplePrimeCount`-weighted sum strictly
exceeds the total weight `∑ n ∈ Icc x (2 * x), w n`. -/
theorem weighted_sum_tuplePrimeCount_gt {H : Finset ℤ} (hH : H.Nonempty) (x : ℕ) (w : ℕ → ℝ)
    (hsum : ∀ h ∈ H,
      (1 / (H.card : ℝ)) * ∑ n ∈ Finset.Icc x (2 * x), w n <
        ∑ n ∈ (Finset.Icc x (2 * x)).filter
          (fun n : ℕ ↦ 0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime), w n) :
    ∑ n ∈ Finset.Icc x (2 * x), w n <
      ∑ n ∈ Finset.Icc x (2 * x), (tuplePrimeCount H n : ℝ) * w n := by
  let I := Finset.Icc x (2 * x)
  have hcard_ne : (H.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hH).ne'
  have hlt := Finset.sum_lt_sum_of_nonempty hH hsum
  have hlhs : ∑ _h ∈ H, (1 / (H.card : ℝ)) * ∑ n ∈ I, w n = ∑ n ∈ I, w n := by
    rw [Finset.sum_const, nsmul_eq_mul, ← mul_assoc, mul_one_div_cancel hcard_ne, one_mul]
  have hrhs :
      (∑ h ∈ H, ∑ n ∈ I.filter (fun n : ℕ ↦ 0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime), w n) =
        ∑ n ∈ I, (tuplePrimeCount H n : ℝ) * w n := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, tuplePrimeCount_def]
  linarith

/-- **General `m`-cluster weighted pigeonhole criterion**: for `1 ≤ m`, if `w` is nonnegative on
`Finset.Icc x (2 * x)` and the `tuplePrimeCount`-weighted sum strictly exceeds `(m - 1)` times the
total weight, then some `n ∈ Finset.Icc x (2 * x)` produces at least `m` primes in `n + H`. -/
theorem exists_many_primes_of_weighted_sum_gt {H : Finset ℤ} {x m : ℕ} (hm : 1 ≤ m)
    {w : ℕ → ℝ} (hw : ∀ n ∈ Finset.Icc x (2 * x), 0 ≤ w n)
    (hgt : ((m - 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc x (2 * x), w n <
      ∑ n ∈ Finset.Icc x (2 * x), (tuplePrimeCount H n : ℝ) * w n) :
    ∃ n ∈ Finset.Icc x (2 * x), m ≤ tuplePrimeCount H n := by
  by_contra! hlt
  have hle : ∑ n ∈ Finset.Icc x (2 * x), (tuplePrimeCount H n : ℝ) * w n ≤
      ((m - 1 : ℕ) : ℝ) * ∑ n ∈ Finset.Icc x (2 * x), w n := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hcnt_lt : tuplePrimeCount H n < m := hlt n hn
    have hcnt_le : tuplePrimeCount H n ≤ m - 1 := by omega
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcnt_le) (hw n hn)
  linarith

/-- **Prime pair weighted pigeonhole criterion**: if `w` is nonnegative on `Finset.Icc x (2 * x)`
and the `tuplePrimeCount`-weighted sum strictly exceeds the total weight, then some
`n ∈ Finset.Icc x (2 * x)` produces at least `2` primes in `n + H`. -/
theorem exists_two_primes_of_weighted_sum_gt {H : Finset ℤ} {x : ℕ} {w : ℕ → ℝ}
    (hw : ∀ n ∈ Finset.Icc x (2 * x), 0 ≤ w n)
    (hgt : ∑ n ∈ Finset.Icc x (2 * x), w n <
      ∑ n ∈ Finset.Icc x (2 * x), (tuplePrimeCount H n : ℝ) * w n) :
    ∃ n ∈ Finset.Icc x (2 * x), 2 ≤ tuplePrimeCount H n :=
  exists_many_primes_of_weighted_sum_gt (by decide) hw (by simpa using hgt)

/-! ### 3. Maynard's Admissible $k$-Tuple Prime Clusters Theorem -/

/-- **Maynard's Admissible $k$-Tuple Prime Clusters Theorem**: for every natural number `m ≥ 2`,
there exists a threshold `K ≥ m` such that for every `k ≥ K` and every `k`-element integer set
`H : Finset ℤ` with `0 < singularSeries H`, infinitely many natural numbers `n` satisfy
`m ≤ tuplePrimeCount H n`. -/
theorem maynard_admissible_tuple_prime_clusters {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℕ, m ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ H : Finset ℤ, H.card = k → 0 < singularSeries H →
      {n : ℕ | m ≤ tuplePrimeCount H n}.Infinite := by
  obtain ⟨K, hmK, hMT⟩ := Nat.maynard_tao_admissible_prime_clusters_ge m
  refine ⟨K, hmK, fun k hk H hcard hpos ↦ ?_⟩
  have hne : H.Nonempty := Finset.card_pos.mp (by omega)
  let c : ℕ := (-H.min' hne).toNat
  have hc : ∀ h ∈ H, 0 ≤ h + (c : ℤ) := by
    intro h hh
    have hmin : H.min' hne ≤ h := H.min'_le h hh
    omega
  let H' : Finset ℕ := H.image (fun h : ℤ ↦ (h + (c : ℤ)).toNat)
  have hH'card : K ≤ H'.card := by
    rw [card_image_add_toNat hc, hcard]
    exact hk
  have hH'adm : H'.IsPrimeAdmissible :=
    isPrimeAdmissible_image_add_toNat_of_isAdmissibleIntTuple hc (singularSeries_pos_iff.mp hpos)
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun N ↦ ?_)
  obtain ⟨n', hn'N, hm_card⟩ := hMT H' hH'card hH'adm (N + 1)
  refine ⟨n' + c, ?_, by omega⟩
  rw [Set.mem_ofPred_eq, tuplePrimeCount_def]
  have hsub : H'.filter (fun h' : ℕ ↦ Nat.Prime (n' + h')) ⊆
      (H.filter (fun h : ℤ ↦
        0 ≤ ((n' + c : ℕ) : ℤ) + h ∧ (((n' + c : ℕ) : ℤ) + h).toNat.Prime)).image
        (fun h : ℤ ↦ (h + (c : ℤ)).toNat) := by
    intro h' hh'
    obtain ⟨hh'H', hprime⟩ := Finset.mem_filter.mp hh'
    obtain ⟨h, hhH, rfl⟩ := Finset.mem_image.mp hh'H'
    have hh_nonneg : 0 ≤ h + (c : ℤ) := hc h hhH
    have hsum_eq : ((n' + c : ℕ) : ℤ) + h = ((n' + (h + (c : ℤ)).toNat : ℕ) : ℤ) := by omega
    have hsum_nonneg : 0 ≤ ((n' + c : ℕ) : ℤ) + h := by omega
    have htoNat_eq : (((n' + c : ℕ) : ℤ) + h).toNat = n' + (h + (c : ℤ)).toNat := by omega
    exact Finset.mem_image.mpr ⟨h, Finset.mem_filter.mpr ⟨hhH, hsum_nonneg, htoNat_eq ▸ hprime⟩,
      rfl⟩
  exact hm_card.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)

/-- Integer-shift formulation of Maynard's admissible $k$-tuple prime clusters theorem: for every
`m ≥ 2`, there exists `K ≥ m` such that for every `k ≥ K` and every `k`-element integer set `H`
with `0 < singularSeries H`, infinitely many integers `n : ℤ` admit at least `m` elements `h ∈ H`
with `n + h ∈ Int.primeSet`. -/
theorem maynard_admissible_tuple_prime_clusters_int {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℕ, m ≤ K ∧ ∀ k : ℕ, K ≤ k → ∀ H : Finset ℤ, H.card = k → 0 < singularSeries H →
      {n : ℤ | ∃ S ⊆ H, m ≤ S.card ∧ ∀ h ∈ S, n + h ∈ Int.primeSet}.Infinite := by
  obtain ⟨K, hmK, hK⟩ := maynard_admissible_tuple_prime_clusters hm
  refine ⟨K, hmK, fun k hk H hcard hpos ↦ ?_⟩
  have hinf_nat := hK k hk H hcard hpos
  refine (hinf_nat.image Nat.cast_injective.injOn).mono ?_
  rintro _ ⟨n, hn, rfl⟩
  rw [Set.mem_ofPred_eq, exists_subset_card_le_mem_primeSet_iff, ← tuplePrimeCount_def]
  exact hn

/-- Concrete non-vacuity instantiation of Maynard's admissible $k$-tuple prime clusters theorem on
the explicit factorial-multiple tuple `factorialTuple K = {K!, 2 · K!, …, K · K!}`. -/
theorem infinite_prime_clusters_factorialTuple {m : ℕ} (hm : 2 ≤ m) :
    ∃ K : ℕ, m ≤ K ∧ {n : ℕ | m ≤ tuplePrimeCount (factorialTuple K) n}.Infinite := by
  obtain ⟨K, hmK, hK⟩ := maynard_admissible_tuple_prime_clusters hm
  exact ⟨K, hmK,
    hK K le_rfl (factorialTuple K) (card_factorialTuple K) (singularSeries_factorialTuple_pos K)⟩

/-! ### 4. Maynard's Bounded Intervals Containing Many Primes -/

/-- **Maynard's Bounded-Interval Prime Clusters Theorem**: for each natural number `m ≥ 2`, there
exists a positive integer `C` such that for infinitely many natural numbers `n`, the closed discrete
interval `Finset.Icc n (n + C)` contains at least `m` prime numbers.

Proved directly from `maynard_admissible_tuple_prime_clusters` specialized to the admissible
factorial-multiple tuple `factorialTuple K`, setting `C = K * K!`. -/
theorem maynard_bounded_intervals_many_primes {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℕ, 0 < C ∧
      {n : ℕ | m ≤ ((Finset.Icc n (n + C)).filter Nat.Prime).card}.Infinite := by
  obtain ⟨K, hmK, hinf⟩ := infinite_prime_clusters_factorialTuple hm
  let C : ℕ := K * K.factorial
  have hC_pos : 0 < C := Nat.mul_pos (by omega) (Nat.factorial_pos K)
  refine ⟨C, hC_pos, hinf.mono fun n hn ↦ ?_⟩
  rw [Set.mem_ofPred_eq] at hn ⊢
  rw [tuplePrimeCount_def] at hn
  let F := (factorialTuple K).filter (fun h : ℤ ↦ 0 ≤ (n : ℤ) + h ∧ ((n : ℤ) + h).toNat.Prime)
  have hsub : F.image (fun h : ℤ ↦ ((n : ℤ) + h).toNat) ⊆
      (Finset.Icc n (n + C)).filter Nat.Prime := by
    intro p hp
    obtain ⟨h, hhF, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨hh_mem, hh_nonneg, hh_prime⟩ := Finset.mem_filter.mp hhF
    rw [factorialTuple_def] at hh_mem
    obtain ⟨j, hjIcc, rfl⟩ := Finset.mem_image.mp hh_mem
    obtain ⟨hj1, hjK⟩ := Finset.mem_Icc.mp hjIcc
    have hj_le : j * K.factorial ≤ C := Nat.mul_le_mul_right K.factorial hjK
    have hh_bounds : 0 ≤ (j : ℤ) * (K.factorial : ℤ) ∧ (j : ℤ) * (K.factorial : ℤ) ≤ (C : ℤ) :=
      ⟨by positivity, by exact_mod_cast hj_le⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hh_prime⟩
  have hinj : Set.InjOn (fun h : ℤ ↦ ((n : ℤ) + h).toNat) ↑F := by
    intro h₁ hh₁ h₂ hh₂ heq
    dsimp only at heq
    have h₁_nonneg : 0 ≤ (n : ℤ) + h₁ := (Finset.mem_filter.mp hh₁).2.1
    have h₂_nonneg : 0 ≤ (n : ℤ) + h₂ := (Finset.mem_filter.mp hh₂).2.1
    omega
  calc
    m ≤ F.card := hn
    _ = (F.image (fun h : ℤ ↦ ((n : ℤ) + h).toNat)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc n (n + C)).filter Nat.Prime).card := Finset.card_le_card hsub

/-! ### 5. Normalized Prime Spacings and the Limit Point $0 \in \mathcal{L}$ -/

/-- The normalized spacing $(p_{n+1} - p_n) / \log p_n$ between consecutive primes, indexed by
`n : ℕ` via `Nat.nth Nat.Prime`. -/
noncomputable def normalizedPrimeGap (n : ℕ) : ℝ :=
  ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) /
    Real.log (Nat.nth Nat.Prime n : ℝ)

/-- Definitional unfolding of `normalizedPrimeGap`. -/
theorem normalizedPrimeGap_def (n : ℕ) :
    normalizedPrimeGap n =
      ((Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ)) /
        Real.log (Nat.nth Nat.Prime n : ℝ) := by
  rfl

private lemma log_nth_prime_pos (n : ℕ) : 0 < Real.log (Nat.nth Nat.Prime n : ℝ) := by
  have hp : (Nat.nth Nat.Prime n).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have hgt : (1 : ℝ) < (Nat.nth Nat.Prime n : ℝ) := by exact_mod_cast hp.one_lt
  exact Real.log_pos hgt

/-- Every normalized consecutive prime spacing `(p_{n+1} - p_n) / log p_n` is strictly positive. -/
theorem normalizedPrimeGap_pos (n : ℕ) : 0 < normalizedPrimeGap n := by
  have hlt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (Nat.lt_succ_self n)
  have hsub_pos : 0 < (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) :=
    sub_pos.mpr (Nat.cast_lt.mpr hlt)
  exact div_pos hsub_pos (log_nth_prime_pos n)

/-- Benchmark evaluation of the initial normalized prime spacing: since $p_0 = 2$ and $p_1 = 3$,
`normalizedPrimeGap 0 = 1 / log 2`. -/
theorem normalizedPrimeGap_zero : normalizedPrimeGap 0 = 1 / Real.log 2 := by
  rw [normalizedPrimeGap_def, zero_add, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
  norm_num

/-- For every `ε > 0`, there are infinitely many indices `n : ℕ` whose normalized prime spacing
satisfies `normalizedPrimeGap n < ε`. -/
theorem infinite_normalizedPrimeGap_lt {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | normalizedPrimeGap n < ε}.Infinite := by
  obtain ⟨B, _, hB⟩ := Nat.exists_bounded_prime_gap
  have hinf_primes : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  refine Set.infinite_of_not_bddAbove (not_bddAbove_iff.mpr fun M ↦ ?_)
  let N : ℕ := max (Nat.nth Nat.Prime (M + 1)) (⌈Real.exp ((B : ℝ) / ε)⌉₊ + 1)
  obtain ⟨p, q, hNp, hpq, hqpB, hp, hq⟩ := hB N
  let n : ℕ := Nat.count Nat.Prime p
  have hnth_n : Nat.nth Nat.Prime n = p := Nat.nth_count hp
  have hMn : M < n := by
    have hle_p : Nat.nth Nat.Prime (M + 1) ≤ Nat.nth Nat.Prime n := by
      rw [hnth_n]
      exact (le_max_left _ _).trans hNp
    have hle_idx : M + 1 ≤ n := (Nat.nth_le_nth hinf_primes).mp hle_p
    omega
  have hnth_succ_le : Nat.nth Nat.Prime (n + 1) ≤ q :=
    (Nat.nth_add_one_le_iff hinf_primes hq).mpr (hnth_n.symm ▸ hpq)
  have hgap_le_B : (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ≤ (B : ℝ) := by
    have hnat : Nat.nth Nat.Prime (n + 1) ≤ p + B := hnth_succ_le.trans hqpB
    rw [hnth_n]
    have hcast : (Nat.nth Nat.Prime (n + 1) : ℝ) ≤ (p : ℝ) + (B : ℝ) := by exact_mod_cast hnat
    linarith
  have hexp_lt_p : Real.exp ((B : ℝ) / ε) < (p : ℝ) := by
    have hceil_lt : ⌈Real.exp ((B : ℝ) / ε)⌉₊ < p := by
      have hmax : ⌈Real.exp ((B : ℝ) / ε)⌉₊ + 1 ≤ p := (le_max_right _ _).trans hNp
      omega
    exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr hceil_lt)
  have hdiv_lt_log : (B : ℝ) / ε < Real.log (p : ℝ) := by
    have hlog := Real.log_lt_log (Real.exp_pos _) hexp_lt_p
    rwa [Real.log_exp] at hlog
  have hB_lt : (B : ℝ) < ε * Real.log (Nat.nth Nat.Prime n : ℝ) := by
    rw [hnth_n, mul_comm]
    exact (div_lt_iff₀ hε).mp hdiv_lt_log
  have hn_lt : normalizedPrimeGap n < ε := by
    rw [normalizedPrimeGap_def, div_lt_iff₀ (log_nth_prime_pos n)]
    exact hgap_le_B.trans_lt hB_lt
  exact ⟨n, hn_lt, hMn⟩

/-- **Small gaps between consecutive primes**: for every `ε > 0`, there are infinitely many `n : ℕ`
such that `p_{n+1} - p_n ≤ ε * log p_n`. -/
theorem infinite_prime_gap_le_mul_log {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | (Nat.nth Nat.Prime (n + 1) : ℝ) - (Nat.nth Nat.Prime n : ℝ) ≤
      ε * Real.log (Nat.nth Nat.Prime n : ℝ)}.Infinite := by
  refine (infinite_normalizedPrimeGap_lt hε).mono fun n hn ↦ ?_
  rw [Set.mem_ofPred_eq] at hn ⊢
  rw [normalizedPrimeGap_def, div_lt_iff₀ (log_nth_prime_pos n)] at hn
  exact hn.le

/-- **Zero is a limit point of the normalized prime spacings**: `0 : ℝ` is a cluster point of
`normalizedPrimeGap` along `Filter.atTop`. -/
theorem zero_clusterPt_normalizedPrimeGap :
    ClusterPt (0 : ℝ) (Filter.map normalizedPrimeGap Filter.atTop) := by
  rw [← mapClusterPt_def, Metric.nhds_basis_ball.mapClusterPt_iff_frequently]
  intro ε hε
  rw [Filter.frequently_atTop]
  intro M
  obtain ⟨n, hn_lt, hMn⟩ := (infinite_normalizedPrimeGap_lt hε).exists_gt M
  refine ⟨n, hMn.le, ?_⟩
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (normalizedPrimeGap_pos n)]
  exact hn_lt

end Papers.arxiv_2207_03463

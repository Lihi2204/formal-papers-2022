module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On a curious integer
   sequence", arXiv:2204.10136v1, https://arxiv.org/abs/2204.10136. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Finite.Basic

/-!
# The Curious Integer Sequence: Preliminaries, Closed Formula, and Generating Function

This module formalizes Section 1 and the first part of Section 2 (Proposition 2.2 and
Corollary 2.3) of Bakir Farhi's paper *On a curious integer sequence* (`arXiv:2204.10136v1`).
It connects the paper's background on Legendre's factorial valuation formula, Stirling
orthogonality and logarithmic generating series, Genocchi numbers (including Genocchi's
integrality theorem and analytic exponential generating function) with the recurrent sequence
`aSeq` ($a_0 = 0$, $a_n = \frac{n}{2} a_{n-1} + (n - 1)!$ for $n \ge 1$), its closed factorial
harmonic sum formula, and both its formal and analytic exponential generating functions.

## Main declarations

- `Papers.arxiv_2204_10136.legendre_factorial_eq`,
  `Papers.arxiv_2204_10136.two_padicValNat_factorial`: Legendre's $p$-adic valuation formula
  for $n!$ and its $p = 2$ specialization
- `Papers.arxiv_2204_10136.stirling_orthogonality_Icc`: two-sided Stirling orthogonality over
  intervals $[k, n]$
- `Papers.arxiv_2204_10136.hasSum_log_pow_div_factorial_stirlingFirst`: analytic Stirling
  generating series for $\log^k(1 + x) / k!$ on $(-1, 1)$
- `Papers.arxiv_2204_10136.genocchi_theorem`, `Papers.arxiv_2204_10136.genocchiInt`:
  integrality of all Genocchi numbers $G_n \in \mathbb{Z}$
- `Papers.arxiv_2204_10136.hasSum_genocchiNumber_mul_pow_div_factorial`: convergent
  exponential generating series of Genocchi numbers on $(-\pi, \pi)$
- `Papers.arxiv_2204_10136.aSeq`, `Papers.arxiv_2204_10136.exists_int_aSeq_eq_div_two_pow`:
  definition of $a_n \in \mathbb{Q}$ and power-of-two denominator bound
- `Papers.arxiv_2204_10136.aSeq_eq_factorial_div_two_pow_mul_sum`: closed formula
  $a_n = \frac{n!}{2^n} \sum_{k=1}^n \frac{2^k}{k}$
- `Papers.arxiv_2204_10136.aEgf`, `Papers.arxiv_2204_10136.two_sub_X_mul_aEgf`,
  `Papers.arxiv_2204_10136.hasSum_aSeq_mul_pow_div_factorial`: formal and analytic exponential
  generating function $\sum_{n=0}^\infty a_n \frac{x^n}{n!} = \frac{-2\log(1-x)}{2-x}$

## Source correspondence

- `main.tex` (`arXiv:2204.10136v1`):
  - Section 1, Eq. (1.1) (`main.tex:94-96`): `legendre_factorial_eq`, `two_padicValNat_factorial`
  - Section 1, Eq. (1.2) (`main.tex:105-107`): `stirling_orthogonality_Icc`
  - Section 1, Eq. (1.3) (`main.tex:109-111`): `hasSum_log_pow_div_factorial_stirlingFirst`
  - Section 1, Eq. (1.4) & Genocchi theorem (`main.tex:113-116`): `genocchi_theorem`,
    `genocchiInt`, `hasSum_genocchiNumber_mul_pow_div_factorial`
  - Section 1, Eq. (1.5) (`main.tex:119-125`): `aSeq`, `aSeq_def`, `aSeq_zero`, `aSeq_succ`,
    `aSeq_rec_of_pos`, `exists_int_aSeq_eq_div_two_pow`
  - Proposition 2.2, Eq. (2.2) (`main.tex:141-146`): `aSeq_eq_factorial_div_two_pow_mul_sum`
  - Corollary 2.3, Eq. (2.3) (`main.tex:164-169`): `aEgf`, `two_sub_X_mul_aEgf`,
    `hasSum_aSeq_mul_pow_div_factorial`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10136

open Finset
open scoped PowerSeries

/-! ### Section 1: Legendre's formula, Stirling identities, and Genocchi numbers -/

section SectionOneBackground

/-- Legendre's $p$-adic valuation formula for factorials: for every prime $p$ and
natural number $n$, $\vartheta_p(n!) = \frac{n - s_p(n)}{p - 1}$. -/
theorem legendre_factorial_eq {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℚ) = ((n : ℚ) - ((p.digits n).sum : ℚ)) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < p := by exact_mod_cast hp.one_lt
  have hmul : (p - 1) * padicValNat p n.factorial = n - (p.digits n).sum := by
    rw [Nat.padicValNat_def]
    exact hp.sub_one_mul_multiplicity_factorial
  have hle : (p.digits n).sum ≤ n := Nat.digit_sum_le p n
  have hq : ((p : ℚ) - 1) * (padicValNat p n.factorial : ℚ) =
      (n : ℚ) - ((p.digits n).sum : ℚ) := by
    have := congrArg (Nat.cast (R := ℚ)) hmul
    rw [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_sub hle, Nat.cast_one] at this
    exact this
  exact eq_div_of_mul_eq (sub_ne_zero.mpr hp1.ne') (by rw [mul_comm]; exact hq)

/-- At $p = 2$, Legendre's formula gives $\vartheta_2(n!) = n - s_2(n)$ in $\mathbb{N}$ for all
$n \in \mathbb{N}$. -/
theorem two_padicValNat_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  rw [Nat.padicValNat_def]
  have h := Nat.Prime.sub_one_mul_multiplicity_factorial (n := n) Nat.prime_two
  simpa using h

/-- Two-sided Stirling orthogonality over intervals $[k, n]$: for all $n, k \in \mathbb{N}$,
$\sum_{i=k}^n s(n, i) S(i, k) = \delta_{n k}$ and
$\sum_{i=k}^n S(n, i) s(i, k) = \delta_{n k}$. -/
theorem stirling_orthogonality_Icc (n k : ℕ) :
    (∑ i ∈ Finset.Icc k n, Nat.signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ) =
      if n = k then 1 else 0) ∧
    (∑ i ∈ Finset.Icc k n, (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i k =
      if n = k then 1 else 0) := by
  by_cases hkn : k ≤ n
  · have hsub : Finset.Icc k n ⊆ Finset.range (n + 1) := fun i hi ↦
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
    have h1 :
        ∑ i ∈ Finset.Icc k n, Nat.signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ) =
          ∑ i ∈ Finset.range (n + 1),
            Nat.signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ) := by
      refine Finset.sum_subset hsub fun i hi hni ↦ ?_
      have hik : i < k := by
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_contra hle
        exact hni (Finset.mem_Icc.mpr ⟨by omega, hi'⟩)
      rw [Nat.stirlingSecond_eq_zero_of_lt hik, Nat.cast_zero, mul_zero]
    have h2 :
        ∑ i ∈ Finset.Icc k n, (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i k =
          ∑ i ∈ Finset.range (n + 1),
            (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i k := by
      refine Finset.sum_subset hsub fun i hi hni ↦ ?_
      have hik : i < k := by
        have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        by_contra hle
        exact hni (Finset.mem_Icc.mpr ⟨by omega, hi'⟩)
      rw [Nat.signedStirlingFirst_eq_zero_of_lt hik, mul_zero]
    exact ⟨h1.trans (Nat.sum_signedStirlingFirst_mul_stirlingSecond n k),
      h2.trans (Nat.sum_stirlingSecond_mul_signedStirlingFirst n k)⟩
  · have hemp : Finset.Icc k n = ∅ := Finset.Icc_eq_empty (by omega)
    have hne : n ≠ k := by omega
    simp [hemp, hne]

/-- Convergent exponential generating series for signed Stirling numbers of the first kind,
indexed from $n = k$: for every $k \in \mathbb{N}$ and $\lvert x \rvert < 1$,
$\sum_{m=0}^{\infty} s(m + k, k) \frac{x^{m+k}}{(m+k)!} = \frac{\log^k(1 + x)}{k!}$. -/
theorem hasSum_log_pow_div_factorial_stirlingFirst (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun m : ℕ ↦
        (Nat.signedStirlingFirst (m + k) k : ℝ) * x ^ (m + k) / ((m + k).factorial : ℝ))
      (Real.log (1 + x) ^ k / (k.factorial : ℝ)) := by
  have h := (hasSum_nat_add_iff' k).mpr (Real.hasSum_signedStirlingFirst_div_factorial k hx)
  have hzero :
      ∑ n ∈ Finset.range k,
        (Nat.signedStirlingFirst n k : ℝ) * x ^ n / (n.factorial : ℝ) = 0 :=
    Finset.sum_eq_zero fun n hn ↦ by
      rw [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hn), Int.cast_zero,
        zero_mul, zero_div]
  rw [hzero, sub_zero] at h
  simpa only [add_comm k] using h

private lemma prime_dvd_one_sub_two_pow {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hpk : p - 1 ∣ 2 * k) : (p : ℤ) ∣ 1 - (2 : ℤ) ^ (2 * k) := by
  have hcop : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun hd ↦
    hp2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp hd).symm
  have hflt : 2 ^ (p - 1) ≡ 1 [MOD p] := Nat.ModEq.pow_card_sub_one_eq_one hp hcop
  obtain ⟨m, hm⟩ := hpk
  have hpow : 2 ^ (2 * k) ≡ 1 [MOD p] := by
    rw [hm, pow_mul]
    simpa only [one_pow] using hflt.pow m
  have hdvd : p ∣ 2 ^ (2 * k) - 1 := (Nat.modEq_iff_dvd' (Nat.one_le_two_pow)).mp hpow.symm
  have hdvdZ : (p : ℤ) ∣ ((2 ^ (2 * k) - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd
  have hle : 1 ≤ 2 ^ (2 * k) := Nat.one_le_two_pow
  rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hdvdZ
  exact dvd_neg.mp (by simpa only [neg_sub] using hdvdZ)

/-- **Genocchi's theorem**: every Genocchi number $G_n$ ($n \in \mathbb{N}$) is an integer. -/
theorem genocchi_theorem (n : ℕ) : ∃ z : ℤ, genocchiNumber n = (z : ℚ) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · exact ⟨0, by simp⟩
  rcases eq_or_ne n 1 with rfl | hn1
  · exact ⟨1, by simp⟩
  rcases Nat.even_or_odd n with ⟨k, rfl⟩ | hodd
  · rw [← two_mul] at hn0 ⊢
    rw [genocchiNumber_eq_mul_bernoulli]
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    let S := Finset.filter (fun p : ℕ ↦ p.Prime ∧ p - 1 ∣ 2 * k) (Finset.range (2 * k + 2))
    have hB : bernoulli (2 * k) = (z : ℚ) - ∑ p ∈ S, (1 : ℚ) / (p : ℚ) := by
      linarith [hz]
    have hterm : ∀ p ∈ S,
        ∃ c : ℤ, (2 * (1 - (2 : ℚ) ^ (2 * k))) * ((1 : ℚ) / (p : ℚ)) = (c : ℚ) := by
      intro p hpS
      have hp_and := (Finset.mem_filter.mp hpS).2
      rcases eq_or_ne p 2 with rfl | hp2
      · refine ⟨1 - (2 : ℤ) ^ (2 * k), ?_⟩
        push_cast; ring
      · obtain ⟨c, hc⟩ := prime_dvd_one_sub_two_pow hp_and.1 hp2 hp_and.2
        refine ⟨2 * c, ?_⟩
        have hpne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_and.1.ne_zero
        have hcq : (1 - (2 : ℚ) ^ (2 * k)) = (p : ℚ) * (c : ℚ) := by exact_mod_cast hc
        rw [hcq]
        field_simp [hpne]
        push_cast; ring
    choose c hc using fun (p : S) ↦ hterm p.1 p.2
    refine ⟨2 * (1 - (2 : ℤ) ^ (2 * k)) * z - ∑ p : S, c p, ?_⟩
    rw [hB, mul_sub, Finset.mul_sum, ← Finset.sum_coe_sort S]
    have hsum_eq :
        ∑ p : S, (2 * (1 - (2 : ℚ) ^ (2 * k))) * ((1 : ℚ) / (p.1 : ℚ)) =
          ((∑ p : S, c p : ℤ) : ℚ) := by
      rw [Int.cast_sum]
      exact Finset.sum_congr rfl fun p _ ↦ hc p
    rw [hsum_eq]
    push_cast; ring
  · exact ⟨0, by rw [genocchiNumber_eq_zero_of_odd hodd (by omega), Int.cast_zero]⟩

/-- The integer value of the $n$-th Genocchi number $G_n \in \mathbb{Z}$. -/
def genocchiInt (n : ℕ) : ℤ := (genocchiNumber n).num

/-- Unfolding identity for `genocchiInt`. -/
theorem genocchiInt_def (n : ℕ) : genocchiInt n = (genocchiNumber n).num := by rw [genocchiInt]

/-- The denominator of every Genocchi number `genocchiNumber n` equals $1$. -/
@[simp, grind =] theorem genocchiNumber_den_eq_one (n : ℕ) : (genocchiNumber n).den = 1 := by
  obtain ⟨z, hz⟩ := genocchi_theorem n
  rw [hz, Rat.den_intCast]

/-- Casting `genocchiInt n` to $\mathbb{Q}$ recovers `genocchiNumber n`. -/
@[simp, grind =] theorem genocchiInt_cast (n : ℕ) : (genocchiInt n : ℚ) = genocchiNumber n := by
  rw [genocchiInt_def]
  exact Rat.num_div_den (genocchiNumber n) ▸ by simp

/-- Formal power series relation $G(X) = X \cdot \mathcal{E}(0, X)$ between the Genocchi
exponential generating series and the Euler polynomial generating series at $x = 0$. -/
theorem genocchi_eq_X_mul_eulerPoly_zero (A : Type*) [CommRing A] [Algebra ℚ A] :
    PowerSeries.genocchi A = PowerSeries.X * PowerSeries.eulerPoly (0 : A) := by
  have hu : IsUnit (PowerSeries.exp A + 1) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_add, PowerSeries.constantCoeff_exp, map_one,
      one_add_one_eq_two]
    simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ A)
  apply hu.mul_right_injective
  dsimp only
  rw [PowerSeries.exp_add_one_mul_genocchi, ← mul_assoc, mul_comm (PowerSeries.exp A + 1),
    mul_assoc, PowerSeries.exp_add_one_mul_eulerPoly_zero, two_smul, mul_two]

/-- Coefficient bridge between Genocchi numbers and Euler polynomials at $0$:
$G_{n+1} = (n + 1) E_n(0)$ for all $n \in \mathbb{N}$. -/
theorem genocchiNumber_succ_eq_mul_euler (n : ℕ) :
    genocchiNumber (n + 1) = ((n + 1 : ℕ) : ℚ) * (Polynomial.euler n).eval 0 := by
  have hc := congrArg (PowerSeries.coeff (n + 1)) (genocchi_eq_X_mul_eulerPoly_zero ℚ)
  rw [PowerSeries.coeff_genocchi, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_eulerPoly,
    Algebra.algebraMap_self, RingHom.id_apply, smul_eq_mul, Polynomial.coe_aeval_eq_eval] at hc
  have hn1 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
  have hc' := congrArg (· * ((n + 1).factorial : ℚ)) hc
  rw [div_mul_cancel₀ _ hn1, Nat.factorial_succ] at hc'
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  push_cast at hc'
  rw [hc', Nat.cast_add_one]
  field_simp [hnf]

/-- Convergent exponential generating series of the Genocchi numbers on $(-\pi, \pi)$:
$\sum_{n=0}^{\infty} G_n \frac{x^n}{n!} = \frac{2x}{e^x + 1}$. -/
theorem hasSum_genocchiNumber_mul_pow_div_factorial {x : ℝ} (hx : |x| < Real.pi) :
    HasSum (fun n : ℕ ↦ (genocchiNumber n : ℝ) * x ^ n / (n.factorial : ℝ))
      (2 * x / (Real.exp x + 1)) := by
  have he := hasSum_eulerFun_mul_pow_div_factorial 0 hx
  simp only [zero_mul, Real.exp_zero, mul_one] at he
  have hmul : HasSum (fun n : ℕ ↦ x * (eulerFun n 0 * x ^ n / (n.factorial : ℝ)))
      (x * (2 / (Real.exp x + 1))) := he.mul_left x
  have hrew : (fun n : ℕ ↦ x * (eulerFun n 0 * x ^ n / (n.factorial : ℝ))) =
      fun n : ℕ ↦ (genocchiNumber (n + 1) : ℝ) * x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    funext n
    have hg : (genocchiNumber (n + 1) : ℝ) = ((n + 1 : ℕ) : ℝ) * eulerFun n 0 := by
      have hcast := congrArg (Rat.cast (K := ℝ)) (genocchiNumber_succ_eq_mul_euler n)
      push_cast at hcast
      rw [eulerFun_def, ← Polynomial.eval_map_algebraMap, Polynomial.eval_zero_map]
      simpa using hcast
    rw [hg, Nat.factorial_succ, pow_succ']
    push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  rw [hrew, show x * (2 / (Real.exp x + 1)) = 2 * x / (Real.exp x + 1) by ring] at hmul
  refine (hasSum_nat_add_iff' 1).mp ?_
  simpa only [Finset.sum_range_one, genocchiNumber_zero, Rat.cast_zero, zero_mul, zero_div,
    sub_zero] using hmul

end SectionOneBackground

/-! ### Definition of $(a_n)_{n \in \mathbb{N}}$, Proposition 2.2, and Corollary 2.3 -/

section SequenceAndFormula

/-- The recurrent sequence $(a_n)_{n \in \mathbb{N}}$ defined by $a_0 = 0$ and
$a_{n+1} = \frac{n + 1}{2} a_n + n!$ for all $n \in \mathbb{N}$. -/
def aSeq : ℕ → ℚ
  | 0 => 0
  | n + 1 => ((n + 1 : ℚ) / 2) * aSeq n + (n.factorial : ℚ)

/-- Base value $a_0 = 0$. -/
@[simp, grind =] theorem aSeq_zero : aSeq 0 = 0 := by rw [aSeq]

/-- Step recurrence $a_{n+1} = \frac{n + 1}{2} a_n + n!$. -/
@[grind =] theorem aSeq_succ (n : ℕ) :
    aSeq (n + 1) = ((n + 1 : ℚ) / 2) * aSeq n + (n.factorial : ℚ) := by rw [aSeq]

/-- Pattern-matching definitional characterization of `aSeq`. -/
theorem aSeq_def (n : ℕ) :
    aSeq n =
      match n with
      | 0 => 0
      | m + 1 => ((m + 1 : ℚ) / 2) * aSeq m + (m.factorial : ℚ) := by
  cases n <;> rfl

/-- Positive-index recurrence $a_n = \frac{n}{2} a_{n-1} + (n - 1)!$ for all $n \ge 1$. -/
theorem aSeq_rec_of_pos {n : ℕ} (hn : 1 ≤ n) :
    aSeq n = ((n : ℚ) / 2) * aSeq (n - 1) + ((n - 1).factorial : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [aSeq_succ]

/-- Every term $a_n$ is nonnegative. -/
theorem aSeq_nonneg (n : ℕ) : 0 ≤ aSeq n := by
  induction n with
  | zero => simp
  | succ n ih => rw [aSeq_succ]; positivity

/-- Every term $a_n$ with $n \ge 1$ is strictly positive. -/
theorem aSeq_pos {n : ℕ} (hn : 1 ≤ n) : 0 < aSeq n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [aSeq_succ]
  have hm := aSeq_nonneg m
  positivity

/-- Every term $a_n$ with $n \ge 1$ is nonzero. -/
theorem aSeq_ne_zero {n : ℕ} (hn : 1 ≤ n) : aSeq n ≠ 0 := (aSeq_pos hn).ne'

/-- Immediate denominator bound: every $a_n$ is rational with denominator dividing $2^n$. -/
theorem exists_int_aSeq_eq_div_two_pow (n : ℕ) : ∃ z : ℤ, aSeq n = (z : ℚ) / (2 : ℚ) ^ n := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨(n + 1 : ℤ) * z + (2 : ℤ) ^ (n + 1) * (n.factorial : ℤ), ?_⟩
    rw [aSeq_succ, hz]
    have h2 : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
    push_cast
    rw [pow_succ']
    field_simp [h2]

/-- **Proposition 2.2**: for every natural number $n$,
$a_n = \frac{n!}{2^n} \sum_{k=1}^n \frac{2^k}{k}$. -/
theorem aSeq_eq_factorial_div_two_pow_mul_sum (n : ℕ) :
    aSeq n = (n.factorial : ℚ) / (2 : ℚ) ^ n * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
  let T : ℕ → ℚ := fun k ↦ (2 : ℚ) ^ k / (k.factorial : ℚ) * aSeq k
  have hstep : ∀ k : ℕ, T (k + 1) - T k = (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) := by
    intro k
    dsimp only [T]
    rw [aSeq_succ, Nat.factorial_succ, pow_succ']
    push_cast
    have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
    have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hkf]
    ring
  have htel := Finset.sum_range_sub T n
  have hsum_step :
      ∑ k ∈ Finset.range n, (T (k + 1) - T k) =
        ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
    calc
      ∑ k ∈ Finset.range n, (T (k + 1) - T k)
          = ∑ k ∈ Finset.range n, (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) :=
        Finset.sum_congr rfl fun k _ ↦ hstep k
      _ = ∑ k ∈ Finset.Ico 1 (n + 1), (2 : ℚ) ^ k / (k : ℚ) := by
        rw [Finset.sum_Ico_eq_sum_range, show n + 1 - 1 = n by omega]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [add_comm 1 k]
      _ = ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
        rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one]
  have hT0 : T 0 = 0 := by simp [T]
  rw [htel, hT0, sub_zero] at hsum_step
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    aSeq n = (n.factorial : ℚ) / (2 : ℚ) ^ n * T n := by
      dsimp only [T]
      field_simp [h2n, hnf]
    _ = (n.factorial : ℚ) / (2 : ℚ) ^ n * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
      rw [hsum_step]

end SequenceAndFormula

section ExponentialGeneratingFunction

/-- Formal exponential generating series $\sum_{n=0}^\infty a_n \frac{X^n}{n!}$ over any
commutative $\mathbb{Q}$-algebra $A$. -/
noncomputable def aEgf (A : Type*) [CommRing A] [Algebra ℚ A] : A⟦X⟧ :=
  PowerSeries.egf (fun n ↦ algebraMap ℚ A (aSeq n))

/-- Definitional unfolding of `aEgf`. -/
theorem aEgf_def (A : Type*) [CommRing A] [Algebra ℚ A] :
    aEgf A = PowerSeries.egf (fun n ↦ algebraMap ℚ A (aSeq n)) := by rw [aEgf]

/-- Coefficient extraction for `aEgf`: $[X^n]\,\widehat{\mathcal{E}}(a) = a_n / n!$. -/
@[simp, grind =] theorem coeff_aEgf (A : Type*) [CommRing A] [Algebra ℚ A] (n : ℕ) :
    PowerSeries.coeff n (aEgf A) = algebraMap ℚ A (aSeq n / (n.factorial : ℚ)) := by
  rw [aEgf_def, PowerSeries.coeff_egf, ← map_mul]
  congr 1
  ring

/-- Formal exponential generating identity $(2 - X)\,\widehat{\mathcal{E}}(a) = -2\log(1 - X)$
over any commutative $\mathbb{Q}$-algebra $A$. -/
theorem two_sub_X_mul_aEgf (A : Type*) [CommRing A] [Algebra ℚ A] :
    (2 - PowerSeries.X : A⟦X⟧) * aEgf A = -2 • (PowerSeries.log A).subst (-PowerSeries.X) := by
  ext n
  have hsubst : (PowerSeries.log A).subst (-PowerSeries.X) =
      PowerSeries.rescale (-1 : A) (PowerSeries.log A) := by
    rw [PowerSeries.rescale_eq_subst, PowerSeries.smul_eq_C_mul, map_neg, map_one, neg_one_mul]
  rw [hsubst, sub_mul, map_sub, PowerSeries.coeff_ofNat_mul, map_zsmul,
    PowerSeries.coeff_rescale, PowerSeries.coeff_log]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_X_mul, sub_zero, coeff_aEgf, aSeq_zero, zero_div, map_zero,
      mul_zero, ite_eq_left rfl]
    simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_aEgf, coeff_aEgf, ite_eq_right (Nat.succ_ne_zero k)]
    have hrat :
        2 * (aSeq (k + 1) / ((k + 1).factorial : ℚ)) - aSeq k / (k.factorial : ℚ) =
          2 / ((k + 1 : ℕ) : ℚ) := by
      rw [aSeq_succ, Nat.factorial_succ]
      push_cast
      have hk1 : (k : ℚ) + 1 ≠ 0 := by positivity
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      field_simp [hk1, hkf]
      ring
    have hlhs :
        2 * algebraMap ℚ A (aSeq (k + 1) / ((k + 1).factorial : ℚ)) -
            algebraMap ℚ A (aSeq k / (k.factorial : ℚ)) =
          algebraMap ℚ A (2 / ((k + 1 : ℕ) : ℚ)) := by
      rw [← map_ofNat (algebraMap ℚ A) 2, ← map_mul, ← map_sub, hrat]
    have hpow : (-1 : A) ^ (k + 1) * algebraMap ℚ A ((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ)) =
        -algebraMap ℚ A (1 / ((k + 1 : ℕ) : ℚ)) := by
      rw [show (-1 : A) ^ (k + 1) = algebraMap ℚ A ((-1 : ℚ) ^ (k + 1)) by simp]
      rw [← map_mul, ← map_neg]
      congr 1
      have hsign : (-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 + 1) = -1 := by
        rw [← pow_add, show k + 1 + (k + 1 + 1) = 2 * (k + 1) + 1 by omega, pow_succ, pow_mul,
          neg_one_sq, one_pow, one_mul]
      calc
        (-1 : ℚ) ^ (k + 1) * ((-1 : ℚ) ^ (k + 1 + 1) / ((k + 1 : ℕ) : ℚ))
            = ((-1 : ℚ) ^ (k + 1) * (-1 : ℚ) ^ (k + 1 + 1)) / ((k + 1 : ℕ) : ℚ) := by ring
        _ = -(1 / ((k + 1 : ℕ) : ℚ)) := by rw [hsign]; ring
    rw [hlhs, hpow, neg_smul, smul_neg, neg_neg, two_smul, ← map_add,
      show (1 / ((k + 1 : ℕ) : ℚ) + 1 / ((k + 1 : ℕ) : ℚ)) = 2 / ((k + 1 : ℕ) : ℚ) by ring]

/-- Over any commutative $\mathbb{Q}$-algebra $A$, $2 - X$ is a unit in $A\llbracket X \rrbracket$.
-/
theorem isUnit_two_sub_X (A : Type*) [CommRing A] [Algebra ℚ A] :
    IsUnit (2 - PowerSeries.X : A⟦X⟧) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, map_sub, map_ofNat, PowerSeries.constantCoeff_X,
    sub_zero]
  simpa only [map_ofNat] using (by norm_num : IsUnit (2 : ℚ)).map (algebraMap ℚ A)

private lemma hasSum_tail_div_two_pow (x : ℝ) (hx : |x| < 1) (k : ℕ) (hk : 1 ≤ k) :
    HasSum (fun n : ℕ ↦ if k ≤ n then ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ n else 0)
      ((2 / (2 - x)) * (x ^ k / (k : ℝ))) := by
  have hx2 : |x / 2| < 1 := by
    rw [abs_div, abs_two]
    linarith [abs_nonneg x]
  have hgeom := (hasSum_geometric_of_abs_lt_one hx2).mul_left
    (((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ k)
  have hmul : HasSum
      (fun m : ℕ ↦ ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ (m + k))
      ((((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ k) * (1 - x / 2)⁻¹) := by
    refine hgeom.congr_fun fun m ↦ ?_
    rw [pow_add, mul_comm ((x / 2) ^ m), mul_assoc]
  have hval : (((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ k) * (1 - x / 2)⁻¹ =
      (2 / (2 - x)) * (x ^ k / (k : ℝ)) := by
    have h2x : (2 : ℝ) - x ≠ 0 := by linarith [(abs_lt.mp hx).2]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [div_pow]
    field_simp [h2x, hk0]
  have hzero :
      ∑ m ∈ Finset.range k,
        (if k ≤ m then ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ m else 0) = 0 :=
    Finset.sum_eq_zero fun m hm ↦ ite_eq_right (not_le.mpr (Finset.mem_range.mp hm))
  refine (hasSum_nat_add_iff' (g := (2 / (2 - x)) * (x ^ k / (k : ℝ)))
    (f := fun n : ℕ ↦ if k ≤ n then ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ n else 0) k).mp ?_
  rw [hzero, sub_zero, ← hval]
  refine hmul.congr_fun fun m ↦ ?_
  rw [ite_eq_left (Nat.le_add_left k m)]

/-- **Corollary 2.3**: for every real number $x$ with $\lvert x \rvert < 1$, the exponential
generating series of $(a_n)_{n \in \mathbb{N}}$ converges to $\frac{-2\log(1-x)}{2-x}$:
$\sum_{n=0}^{\infty} a_n \frac{x^n}{n!} = \frac{-2\log(1 - x)}{2 - x}$. -/
theorem hasSum_aSeq_mul_pow_div_factorial {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ (aSeq n : ℝ) * x ^ n / (n.factorial : ℝ))
      (-2 * Real.log (1 - x) / (2 - x)) := by
  let f : ℕ → ℕ → ℝ := fun k n ↦
    if 1 ≤ k ∧ k ≤ n then ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ n else 0
  have hcol_norm : ∀ n : ℕ, Summable (fun k : ℕ ↦ ‖f k n‖) := fun n ↦ by
    refine summable_of_ne_finset_zero (s := Finset.Icc 1 n) fun k hk ↦ ?_
    have hnot : ¬ (1 ≤ k ∧ k ≤ n) := fun h ↦ hk (Finset.mem_Icc.mpr h)
    simp [f, hnot]
  have hcol_tsum : ∀ n : ℕ, (∑' k : ℕ, ‖f k n‖) ≤ 2 * |x| ^ n := fun n ↦ by
    have hsum : ∑' k : ℕ, ‖f k n‖ = ∑ k ∈ Finset.Icc 1 n, ‖f k n‖ := by
      refine tsum_eq_sum fun k hk ↦ ?_
      have hnot : ¬ (1 ≤ k ∧ k ≤ n) := fun h ↦ hk (Finset.mem_Icc.mpr h)
      simp [f, hnot]
    rw [hsum]
    have hterm : ∀ k ∈ Finset.Icc 1 n, ‖f k n‖ ≤ (2 : ℝ) ^ k * (|x| / 2) ^ n := by
      intro k hk
      have hk' := Finset.mem_Icc.mp hk
      dsimp only [f]
      rw [ite_eq_left hk', norm_mul, norm_div, norm_pow, Real.norm_ofNat, Real.norm_natCast,
        Real.norm_eq_abs, ← pow_abs, abs_div, abs_two]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk'.1
      have hdiv : (2 : ℝ) ^ k / (k : ℝ) ≤ (2 : ℝ) ^ k :=
        div_le_self (by positivity) hk1
      exact mul_le_mul_of_nonneg_right hdiv (by positivity)
    have h2sum : ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k ≤ 2 ^ (n + 1) := by
      calc
        ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k ≤ ∑ k ∈ Finset.range (n + 1), (2 : ℝ) ^ k := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
          exact fun k hk ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hk).2)
        _ = 2 ^ (n + 1) - 1 := by
          have := geom_sum_mul (2 : ℝ) (n + 1)
          linarith
        _ ≤ 2 ^ (n + 1) := by linarith
    calc
      ∑ k ∈ Finset.Icc 1 n, ‖f k n‖
          ≤ ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k * (|x| / 2) ^ n := Finset.sum_le_sum hterm
      _ = (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k) * (|x| / 2) ^ n := (Finset.sum_mul _ _ _).symm
      _ ≤ 2 ^ (n + 1) * (|x| / 2) ^ n :=
        mul_le_mul_of_nonneg_right h2sum (by positivity)
      _ = 2 * |x| ^ n := by
        rw [div_pow, pow_succ']
        field_simp
  have houter_norm : Summable (fun n : ℕ ↦ ∑' k : ℕ, ‖f k n‖) :=
    .of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hcol_tsum
      ((summable_geometric_of_lt_one (abs_nonneg x) hx).mul_left 2)
  have hprod_norm : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 p.2‖) := by
    have heq := (summable_prod_of_nonneg (f := fun p : ℕ × ℕ ↦ ‖f p.2 p.1‖)
      (fun _ ↦ norm_nonneg _)).mpr ⟨hcol_norm, houter_norm⟩
    exact ((Equiv.prodComm ℕ ℕ).summable_iff).mp heq
  have hprod : Summable (fun p : ℕ × ℕ ↦ f p.1 p.2) := hprod_norm.of_norm
  have hrow : ∀ k : ℕ, HasSum (fun n : ℕ ↦ f k n)
      (if 1 ≤ k then (2 / (2 - x)) * (x ^ k / (k : ℝ)) else 0) := fun k ↦ by
    by_cases hk : 1 ≤ k
    · rw [ite_eq_left hk]
      refine (hasSum_tail_div_two_pow x hx k hk).congr_fun fun n ↦ ?_
      dsimp only [f]
      simp [hk]
    · rw [ite_eq_right hk]
      refine hasSum_zero.congr_fun fun n ↦ ?_
      dsimp only [f]
      simp [hk]
  have hcol : ∀ n : ℕ, HasSum (fun k : ℕ ↦ f k n)
      ((aSeq n : ℝ) * x ^ n / (n.factorial : ℝ)) := fun n ↦ by
    have hfinite : (∑ k ∈ Finset.Icc 1 n, f k n) = (aSeq n : ℝ) * x ^ n / (n.factorial : ℝ) := by
      have haR := congrArg (Rat.cast (K := ℝ)) (aSeq_eq_factorial_div_two_pow_mul_sum n)
      push_cast at haR
      rw [haR]
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      calc
        ∑ k ∈ Finset.Icc 1 n, f k n
            = ∑ k ∈ Finset.Icc 1 n, ((2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ n :=
          Finset.sum_congr rfl fun k hk ↦ by
            dsimp only [f]; rw [ite_eq_left (Finset.mem_Icc.mp hk)]
        _ = (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ)) * (x / 2) ^ n :=
          (Finset.sum_mul _ _ _).symm
        _ = (n.factorial : ℝ) / (2 : ℝ) ^ n *
              (∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ)) * x ^ n / (n.factorial : ℝ) := by
          rw [div_pow]
          field_simp [hnf]
    rw [← hfinite]
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    have hnot : ¬ (1 ≤ k ∧ k ≤ n) := fun h ↦ hk (Finset.mem_Icc.mpr h)
    simp [f, hnot]
  have hlog := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left (2 / (2 - x))
  have hlog' : HasSum (fun k : ℕ ↦ if 1 ≤ k then (2 / (2 - x)) * (x ^ k / (k : ℝ)) else 0)
      (-2 * Real.log (1 - x) / (2 - x)) := by
    refine (hasSum_nat_add_iff' (g := -2 * Real.log (1 - x) / (2 - x))
      (f := fun k : ℕ ↦ if 1 ≤ k then (2 / (2 - x)) * (x ^ k / (k : ℝ)) else 0) 1).mp ?_
    rw [Finset.sum_range_one, ite_eq_right (by omega), sub_zero,
      show -2 * Real.log (1 - x) / (2 - x) = (2 / (2 - x)) * (-Real.log (1 - x)) by ring]
    refine hlog.congr_fun fun k ↦ ?_
    rw [ite_eq_left (by omega : 1 ≤ k + 1), Nat.cast_add_one]
  have hcomm := hprod.tsum_comm' (fun k ↦ (hrow k).summable) (fun n ↦ (hcol n).summable)
  have hsum_col :
      (∑' n : ℕ, ∑' k : ℕ, f k n) = ∑' n : ℕ, (aSeq n : ℝ) * x ^ n / (n.factorial : ℝ) :=
    tsum_congr fun n ↦ (hcol n).tsum_eq
  have hsum_row :
      (∑' k : ℕ, ∑' n : ℕ, f k n) = -2 * Real.log (1 - x) / (2 - x) := by
    rw [tsum_congr fun k ↦ (hrow k).tsum_eq]
    exact hlog'.tsum_eq
  have hsummable_lhs : Summable (fun n : ℕ ↦ (aSeq n : ℝ) * x ^ n / (n.factorial : ℝ)) := by
    have hs : Summable (fun n : ℕ ↦ ∑' k : ℕ, f k n) := hprod.prod_symm.prod
    exact hs.congr fun n ↦ (hcol n).tsum_eq
  have htsum_eq :
      (∑' n : ℕ, (aSeq n : ℝ) * x ^ n / (n.factorial : ℝ)) = -2 * Real.log (1 - x) / (2 - x) := by
    rw [← hsum_col, hcomm, hsum_row]
  exact htsum_eq ▸ hsummable_lhs.hasSum

end ExponentialGeneratingFunction

end Papers.arxiv_2204_10136

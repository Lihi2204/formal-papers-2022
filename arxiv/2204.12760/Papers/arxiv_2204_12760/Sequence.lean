module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "The integrality of the
   Genocchi numbers obtained through a new identity and other results", arXiv:2204.12760,
   https://arxiv.org/abs/2204.12760. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Stirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Section 1 Preliminaries, Sequence $a_n$, Recurrence, and Rockett's Identity

This module formalizes the Section 1 preliminaries, the auxiliary integer sequence
$a_n = \sum_{k=0}^{n-1} k!(n - 1 - k)!$, its first-order recurrence, closed form in terms of
$\sum_{k=1}^n 2^k / k$, and Rockett's reciprocal binomial sum identity from Bakir Farhi's paper
`arXiv:2204.12760`, under standard Lean axioms.

## Main declarations

- `sub_one_mul_padicValNat_factorial`, `padicValNat_factorial_eq_div`,
  `padicValNat_two_factorial`: Legendre's $p$-adic valuation formula for factorials.
- `descPochhammer_eq_sum_signedStirlingFirst_pow`,
  `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`,
  `sum_Icc_signedStirlingFirst_mul_stirlingSecond`,
  `sum_Icc_stirlingSecond_mul_signedStirlingFirst`,
  `stirlingFirstPow_eq_log_pow_div_factorial`,
  `hasSum_Ici_signedStirlingFirst_div_factorial`: Stirling polynomial bases, `Icc` orthogonality
  relations, and logarithmic exponential generating functions.
- `bernoulliPowerSeries_mul_exp_sub_one_rat`, `exp_add_one_mul_genocchi_rat`,
  `genocchiNumber_eq_two_mul_one_sub_two_pow_bernoulli`, `sum_choose_mul_genocchiNumber_add`:
  Bernoulli and Genocchi exponential generating functions, Bernoulli bridge, and Seidel's formula.
- `seqA`, `seqA_def`, `seqA_zero`, `seqA_of_pos`, `seqA_eq_sum_Icc`, `seqA_one`, `seqA_two`,
  `seqA_three`, `seqA_four`, `seqA_five`, `seqA_six`, `seqA_pos`, `two_mul_seqA`,
  `seqA_rat_recurrence`: the sequence $a_n$, small values, positivity, and recurrence.
- `seqA_eq_factorial_div_two_pow_mul_sum`, `seqA_real_eq_factorial_div_two_pow_mul_sum`,
  `sum_inv_choose_eq`, `sum_inv_choose_real_eq`: closed formula for $a_n$ and Rockett's identity
  over $\mathbb{Q}$ and $\mathbb{R}$.

## Source correspondence

- `main.tex`:
  - : `sub_one_mul_padicValNat_factorial`, `padicValNat_factorial_eq_div`,
    `padicValNat_two_factorial`.
  - Lines 110--114: `descPochhammer_eq_sum_signedStirlingFirst_pow`,
    `X_pow_eq_sum_stirlingSecond_mul_descPochhammer`.
  - : `sum_Icc_signedStirlingFirst_mul_stirlingSecond`,
    `sum_Icc_stirlingSecond_mul_signedStirlingFirst`.
  - : `stirlingFirstPow_eq_log_pow_div_factorial`,
    `hasSum_Ici_signedStirlingFirst_div_factorial`.
  - , lines 127, 129: `bernoulliPowerSeries_mul_exp_sub_one_rat`,
    `exp_add_one_mul_genocchi_rat`, `genocchiNumber_eq_two_mul_one_sub_two_pow_bernoulli`,
    `sum_choose_mul_genocchiNumber_add`.
  - : `seqA`, `seqA_def`, `seqA_zero`, `seqA_of_pos`, `seqA_eq_sum_Icc`,
    `seqA_one`, `seqA_two`, `seqA_three`, `seqA_four`, `seqA_five`, `seqA_six`, `seqA_pos`.
- `main.tex` (Section 2):
  - : `two_mul_seqA`, `seqA_rat_recurrence`.
  - , : `seqA_eq_factorial_div_two_pow_mul_sum`,
    `seqA_real_eq_factorial_div_two_pow_mul_sum`.
  - : `sum_inv_choose_eq`, `sum_inv_choose_real_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_12760

open scoped Polynomial

/-! ### Section 1: Legendre's formula, Stirling identities, and Bernoulli/Genocchi preliminaries -/

/-- Legendre's formula in natural numbers: for a prime $p$ and $n \in \mathbb{N}$,
$(p - 1)\,\vartheta_p(n!) = n - s_p(n)$. -/
theorem sub_one_mul_padicValNat_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (p - 1) * padicValNat p n.factorial = n - (Nat.digits p n).sum := by
  rw [Nat.padicValNat_def]
  exact hp.sub_one_mul_multiplicity_factorial

/-- Legendre's rational formula: for a prime $p$ and $n \in \mathbb{N}$,
$\vartheta_p(n!) = (n - s_p(n)) / (p - 1)$. -/
theorem padicValNat_factorial_eq_div {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (padicValNat p n.factorial : ℚ) =
      ((n : ℚ) - ((Nat.digits p n).sum : ℚ)) / ((p : ℚ) - 1) := by
  have h := congr_arg (Nat.cast (R := ℚ)) (sub_one_mul_padicValNat_factorial hp n)
  rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one,
    Nat.cast_sub (Nat.digit_sum_le p n)] at h
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have hp_gt : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
    linarith
  exact (eq_div_iff hp1).mpr (by rw [mul_comm]; exact h)

/-- Legendre's $2$-adic valuation formula for factorials:
$\vartheta_2(n!) = n - s_2(n)$. -/
theorem padicValNat_two_factorial (n : ℕ) :
    padicValNat 2 n.factorial = n - (Nat.digits 2 n).sum := by
  simpa using sub_one_mul_padicValNat_factorial Nat.prime_two n

/-- Monomial expansion of the falling Pochhammer polynomial in $\mathbb{Z}[X]$ in terms of signed
Stirling numbers of the first kind. -/
theorem descPochhammer_eq_sum_signedStirlingFirst_pow (n : ℕ) :
    descPochhammer ℤ n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (Nat.signedStirlingFirst n k) * (Polynomial.X : ℤ[X]) ^ k :=
  descPochhammer_eq_sum_C_signedStirlingFirst ℤ n

/-- Expansion of $X^n$ in $\mathbb{Z}[X]$ in the falling Pochhammer basis via Stirling numbers of
the second kind. -/
theorem X_pow_eq_sum_stirlingSecond_mul_descPochhammer (n : ℕ) :
    (Polynomial.X : ℤ[X]) ^ n =
      ∑ k ∈ Finset.range (n + 1), (Nat.stirlingSecond n k : ℤ) • descPochhammer ℤ k :=
  X_pow_eq_sum_stirlingSecond_descPochhammer ℤ n

/-- First Stirling orthogonality relation over $k \le i \le n$:
$\sum_{k \le i \le n} s(n, i)\,S(i, k) = \delta_{n, k}$. -/
theorem sum_Icc_signedStirlingFirst_mul_stirlingSecond {n k : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc k n, Nat.signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ)) =
      if n = k then 1 else 0 := by
  have hkn' : k ≤ n + 1 := Nat.le_succ_of_le hkn
  rw [← Nat.sum_signedStirlingFirst_mul_stirlingSecond n k, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn']
  have hbot :
      ∑ i ∈ Finset.Ico 0 k, Nat.signedStirlingFirst n i * (Nat.stirlingSecond i k : ℤ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [Nat.stirlingSecond_eq_zero_of_lt (Finset.mem_Ico.mp hi).2]
  rw [hbot, zero_add, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

/-- Second Stirling orthogonality relation over $k \le i \le n$:
$\sum_{k \le i \le n} S(n, i)\,s(i, k) = \delta_{n, k}$. -/
theorem sum_Icc_stirlingSecond_mul_signedStirlingFirst {n k : ℕ} (hkn : k ≤ n) :
    (∑ i ∈ Finset.Icc k n, (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i k) =
      if n = k then 1 else 0 := by
  have hkn' : k ≤ n + 1 := Nat.le_succ_of_le hkn
  rw [← Nat.sum_stirlingSecond_mul_signedStirlingFirst n k, ← Nat.Ico_zero_eq_range,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le k) hkn']
  have hbot :
      ∑ i ∈ Finset.Ico 0 k, (Nat.stirlingSecond n i : ℤ) * Nat.signedStirlingFirst i k = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_Ico.mp hi).2]
  rw [hbot, zero_add, ← Order.succ_eq_add_one, Finset.Ico_succ_right_eq_Icc]

/-- Formal logarithmic exponential generating series for signed Stirling numbers of the first kind
over $\mathbb{Q}$: $S_1(k) = (k!)^{-1} (\log(1 + X))^k$. -/
theorem stirlingFirstPow_eq_log_pow_div_factorial (k : ℕ) :
    PowerSeries.stirlingFirstPow ℚ k = ((k.factorial : ℚ)⁻¹) • (PowerSeries.log ℚ) ^ k := by
  simpa [one_div] using PowerSeries.stirlingFirstPow_eq_inv_factorial_smul_log_pow (R := ℚ) k

/-- Convergent logarithmic exponential generating series for signed Stirling numbers of the first
kind on $(-1, 1)$, indexed from $n = k$. -/
theorem hasSum_Ici_signedStirlingFirst_div_factorial (k : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum
      (fun m : ℕ ↦
        (Nat.signedStirlingFirst (k + m) k : ℝ) * x ^ (k + m) / ((k + m).factorial : ℝ))
      (Real.log (1 + x) ^ k / (k.factorial : ℝ)) := by
  have h := Real.hasSum_signedStirlingFirst_div_factorial k hx
  rw [← hasSum_nat_add_iff' k] at h
  have hzero :
      ∑ i ∈ Finset.range k, (Nat.signedStirlingFirst i k : ℝ) * x ^ i / (i.factorial : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    simp [Nat.signedStirlingFirst_eq_zero_of_lt (Finset.mem_range.mp hi)]
  rw [hzero, sub_zero] at h
  exact h.congr_fun fun m ↦ by simp [Nat.add_comm k m]

/-- Exponential generating series identity $B(X)(e^X - 1) = X$ for Bernoulli numbers over
$\mathbb{Q}$. -/
theorem bernoulliPowerSeries_mul_exp_sub_one_rat :
    bernoulliPowerSeries ℚ * (PowerSeries.exp ℚ - 1) = PowerSeries.X :=
  bernoulliPowerSeries_mul_exp_sub_one ℚ

/-- Exponential generating series identity $(e^X + 1)G(X) = 2 X$ for Genocchi numbers over
$\mathbb{Q}$. -/
theorem exp_add_one_mul_genocchi_rat :
    (PowerSeries.exp ℚ + 1) * PowerSeries.genocchi ℚ = 2 • PowerSeries.X :=
  PowerSeries.exp_add_one_mul_genocchi ℚ

/-- Bernoulli bridge formula for Genocchi numbers: $G_n = 2 (1 - 2^n) B_n$. -/
theorem genocchiNumber_eq_two_mul_one_sub_two_pow_bernoulli (n : ℕ) :
    genocchiNumber n = 2 * (1 - 2 ^ n) * bernoulli n :=
  genocchiNumber_eq_mul_bernoulli n

private noncomputable def genocchiLinear : ℚ[X] →ₗ[ℚ] ℚ :=
  Polynomial.lsum fun m ↦ LinearMap.mulRight ℚ (genocchiNumber m)

private lemma genocchiLinear_X_pow (m : ℕ) :
    genocchiLinear ((Polynomial.X : ℚ[X]) ^ m) = genocchiNumber m := by
  rw [← one_mul ((Polynomial.X : ℚ[X]) ^ m), ← RingHom.map_one Polynomial.C,
    Polynomial.C_mul_X_pow_eq_monomial, genocchiLinear, Polynomial.lsum_apply]
  simp [Polynomial.sum_monomial_index]

private lemma genocchiLinear_neg_one_sub_X_pow (m : ℕ) :
    genocchiLinear ((-1 - Polynomial.X : ℚ[X]) ^ m) =
      -genocchiLinear ((Polynomial.X : ℚ[X]) ^ m) := by
  have hpow : (-1 - Polynomial.X : ℚ[X]) ^ m =
      ((-1 : ℚ) ^ m) • ((Polynomial.X : ℚ[X]) + 1) ^ m := by
    have hsub : (-1 - Polynomial.X : ℚ[X]) = (-1 : ℚ) • ((Polynomial.X : ℚ[X]) + 1) := by
      rw [neg_one_smul]
      ring
    rw [hsub, smul_pow]
  have hadd : ((Polynomial.X : ℚ[X]) + 1) ^ m =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) • (Polynomial.X : ℚ[X]) ^ k := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, ← Polynomial.C_eq_natCast, ← Polynomial.smul_eq_C_mul]
  rw [hpow, hadd, map_smul, map_sum, genocchiLinear_X_pow]
  simp_rw [map_smul, genocchiLinear_X_pow, smul_eq_mul]
  have hsum : ∑ k ∈ Finset.range (m + 1), (m.choose k : ℚ) * genocchiNumber k =
      (if m = 1 then 2 else 0) - genocchiNumber m :=
    eq_sub_of_add_eq (sum_choose_genocchiNumber_add_genocchiNumber m)
  rw [hsum]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  · rcases eq_or_ne m 1 with rfl | hm1
    · simp; norm_num
    · have hm_gt : 1 < m := by omega
      rcases Nat.even_or_odd m with hm_even | hm_odd
      · simp [hm1, hm_even.neg_one_pow]
      · simp [hm1, genocchiNumber_eq_zero_of_odd hm_odd hm_gt]

private lemma genocchiLinear_comp_neg_one_sub_X (p : ℚ[X]) :
    genocchiLinear (p.comp (-1 - Polynomial.X)) = -genocchiLinear p := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, map_add, map_add, ihp, ihq, neg_add]
  | monomial n a =>
    have h1 : Polynomial.monomial n a = a • (Polynomial.X : ℚ[X]) ^ n := by
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.smul_eq_C_mul]
    rw [h1, Polynomial.smul_comp, Polynomial.pow_comp, Polynomial.X_comp, map_smul, map_smul,
      genocchiLinear_neg_one_sub_X_pow, smul_neg]

/-- Seidel's recurrence identity for Genocchi numbers:
$\sum_{k=0}^{n} \binom{n}{k} G_{n + k} = 0$ for every $n \in \mathbb{N}$. -/
theorem sum_choose_mul_genocchiNumber_add (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) * genocchiNumber (n + k) = 0 := by
  let p : ℚ[X] := (Polynomial.X : ℚ[X]) ^ n * ((Polynomial.X : ℚ[X]) + 1) ^ n
  have hp_comp : p.comp (-1 - Polynomial.X) = p := by
    dsimp [p]
    simp only [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.one_comp]
    rw [← mul_pow, ← mul_pow]
    congr 1
    ring
  have hp_zero : genocchiLinear p = 0 := by
    have h := genocchiLinear_comp_neg_one_sub_X p
    rw [hp_comp] at h
    linarith
  have hp_exp :
      p = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℚ) • (Polynomial.X : ℚ[X]) ^ (n + k) := by
    dsimp [p]
    rw [add_pow, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_comm (Polynomial.X ^ k), ← Polynomial.C_eq_natCast,
      ← Polynomial.smul_eq_C_mul, mul_smul_comm, pow_add]
  rw [hp_exp, map_sum] at hp_zero
  simpa [map_smul, genocchiLinear_X_pow, smul_eq_mul] using hp_zero

/-! ### Section 2: The sequence $a_n$, recurrence, Proposition 2.2, and Rockett's identity -/

/-- Auxiliary integer sequence $a_n = \sum_{k=0}^{n-1} k!(n - 1 - k)!$ (with $a_0 = 0$). -/
@[expose] def seqA (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, k.factorial * (n - 1 - k).factorial

/-- Definitional expansion of `seqA`. -/
theorem seqA_def (n : ℕ) :
    seqA n = ∑ k ∈ Finset.range n, k.factorial * (n - 1 - k).factorial :=
  rfl

/-- Base value $a_0 = 0$. -/
@[simp, grind =]
theorem seqA_zero : seqA 0 = 0 := by
  simp [seqA_def]

/-- Explicit summation form of $a_n$ for positive $n \ge 1$. -/
theorem seqA_of_pos {n : ℕ} (hn : 1 ≤ n) :
    seqA n = ∑ k ∈ Finset.range n, k.factorial * (n - k - 1).factorial := by
  cases n with
  | zero => omega
  | succ m =>
    rw [seqA_def]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Nat.sub_right_comm]

/-- Shifted summation form $a_n = \sum_{\ell=1}^{n} (\ell - 1)!(n - \ell)!$. -/
theorem seqA_eq_sum_Icc (n : ℕ) :
    seqA n = ∑ l ∈ Finset.Icc 1 n, (l - 1).factorial * (n - l).factorial := by
  rw [seqA_def]
  refine Finset.sum_bij (fun k _ ↦ k + 1) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc]
    exact ⟨Nat.succ_pos k, Finset.mem_range.mp hk⟩
  · intro k₁ _ k₂ _ h
    exact Nat.succ.inj h
  · intro l hl
    rw [Finset.mem_Icc] at hl
    refine ⟨l - 1, Finset.mem_range.mpr ?_, Nat.sub_add_cancel hl.1⟩
    omega
  · intro k _
    rw [Nat.add_sub_cancel, ← Nat.sub_sub, Nat.sub_right_comm, Nat.sub_sub]

/-- Value $a_1 = 1$. -/
@[simp, grind =]
theorem seqA_one : seqA 1 = 1 := by
  simp [seqA_def]

/-- Value $a_2 = 2$. -/
@[simp, grind =]
theorem seqA_two : seqA 2 = 2 := by
  simp [seqA_def, Finset.sum_range_succ, Nat.factorial]

/-- Value $a_3 = 5$. -/
@[simp, grind =]
theorem seqA_three : seqA 3 = 5 := by
  simp [seqA_def, Finset.sum_range_succ, Nat.factorial]

/-- Value $a_4 = 16$. -/
@[simp, grind =]
theorem seqA_four : seqA 4 = 16 := by
  simp [seqA_def, Finset.sum_range_succ, Nat.factorial]

/-- Value $a_5 = 64$. -/
@[simp, grind =]
theorem seqA_five : seqA 5 = 64 := by
  simp [seqA_def, Finset.sum_range_succ, Nat.factorial]

/-- Value $a_6 = 312$. -/
@[simp, grind =]
theorem seqA_six : seqA 6 = 312 := by
  simp [seqA_def, Finset.sum_range_succ, Nat.factorial]

/-- Positivity $a_n > 0$ for all $n \ge 1$. -/
theorem seqA_pos {n : ℕ} (hn : 1 ≤ n) : 0 < seqA n := by
  rw [seqA_def]
  have hmem : 0 ∈ Finset.range n := Finset.mem_range.mpr hn
  have hterm : 0 < (0 : ℕ).factorial * (n - 1 - 0).factorial :=
    mul_pos (Nat.factorial_pos 0) (Nat.factorial_pos (n - 1 - 0))
  exact lt_of_lt_of_le hterm
    (Finset.single_le_sum (f := fun k ↦ k.factorial * (n - 1 - k).factorial)
      (fun _ _ ↦ Nat.zero_le _) hmem)

/-- Integer recurrence $2 a_n = n\, a_{n-1} + 2 (n - 1)!$ for all $n \ge 1$. -/
theorem two_mul_seqA {n : ℕ} (hn : 1 ≤ n) :
    2 * seqA n = n * seqA (n - 1) + 2 * (n - 1).factorial := by
  cases n with
  | zero => omega
  | succ m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Nat.add_sub_cancel]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          k.factorial * (m + 1 - k).factorial + (k + 1).factorial * (m - k).factorial =
            (m + 2) * (k.factorial * (m - k).factorial) := by
        intro k hk
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hsub : m + 1 - k = (m - k) + 1 := by omega
        rw [hsub, Nat.factorial_succ (m - k), Nat.factorial_succ k]
        have hadd : (m - k + 1) + (k + 1) = m + 2 := by omega
        calc
          k.factorial * ((m - k + 1) * (m - k).factorial) +
              (k + 1) * k.factorial * (m - k).factorial
              = ((m - k + 1) + (k + 1)) * (k.factorial * (m - k).factorial) := by ring
          _ = (m + 2) * (k.factorial * (m - k).factorial) := by rw [hadd]
      have hsum := Finset.sum_congr rfl hterm
      rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
      have h1 :
          (∑ k ∈ Finset.range (m + 1), k.factorial * (m + 1 - k).factorial) + (m + 1).factorial =
            seqA (m + 2) := by
        rw [seqA_def, show m + 2 - 1 = m + 1 from rfl, Finset.sum_range_succ (n := m + 1)]
        simp
      have h2 :
          (m + 1).factorial + ∑ k ∈ Finset.range (m + 1), (k + 1).factorial * (m - k).factorial =
            seqA (m + 2) := by
        rw [seqA_def, show m + 2 - 1 = m + 1 from rfl, Finset.sum_range_succ' _ (m + 1)]
        simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_zero, one_mul]
        exact add_comm _ _
      have hr : ∑ k ∈ Finset.range (m + 1), k.factorial * (m - k).factorial = seqA (m + 1) := by
        simp [seqA_def]
      rw [hr] at hsum
      change 2 * seqA (m + 2) = (m + 2) * seqA (m + 1) + 2 * (m + 1).factorial
      omega

/-- Rational recurrence $a_n = \frac{n}{2} a_{n-1} + (n - 1)!$ for all $n \ge 1$. -/
theorem seqA_rat_recurrence {n : ℕ} (hn : 1 ≤ n) :
    (seqA n : ℚ) = ((n : ℚ) / 2) * (seqA (n - 1) : ℚ) + ((n - 1).factorial : ℚ) := by
  have h : (2 : ℚ) * (seqA n : ℚ) = (n : ℚ) * (seqA (n - 1) : ℚ) + 2 * ((n - 1).factorial : ℚ) :=
    mod_cast two_mul_seqA hn
  linarith

/-- Closed formula $a_n = \frac{n!}{2^n} \sum_{k=1}^{n} \frac{2^k}{k}$ in $\mathbb{Q}$. -/
theorem seqA_eq_factorial_div_two_pow_mul_sum (n : ℕ) :
    (seqA n : ℚ) =
      ((n.factorial : ℚ) / (2 : ℚ) ^ n) * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [seqA_rat_recurrence (Nat.succ_pos n), Nat.succ_sub_one, ih]
    have hsplit : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by
      simp [Finset.mem_Icc]
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, Nat.factorial_succ, pow_succ]
    push_cast
    have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
    have h2 : (2 : ℚ) ^ n ≠ 0 := by positivity
    field_simp
    ring

/-- Closed formula $a_n = \frac{n!}{2^n} \sum_{k=1}^{n} \frac{2^k}{k}$ in $\mathbb{R}$. -/
theorem seqA_real_eq_factorial_div_two_pow_mul_sum (n : ℕ) :
    (seqA n : ℝ) =
      ((n.factorial : ℝ) / (2 : ℝ) ^ n) * ∑ k ∈ Finset.Icc 1 n, (2 : ℝ) ^ k / (k : ℝ) := by
  have h := congr_arg ((↑) : ℚ → ℝ) (seqA_eq_factorial_div_two_pow_mul_sum n)
  push_cast at h
  exact h

/-- Rockett's identity over $\mathbb{Q}$:
$\sum_{k=0}^{n} \binom{n}{k}^{-1} = \frac{n + 1}{2^{n + 1}} \sum_{k=1}^{n + 1} \frac{2^k}{k}$. -/
theorem sum_inv_choose_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (1 : ℚ) / (n.choose k : ℚ)) =
      (((n : ℚ) + 1) / (2 : ℚ) ^ (n + 1)) * ∑ k ∈ Finset.Icc 1 (n + 1), (2 : ℚ) ^ k / (k : ℚ) := by
  have hseq :
      (seqA (n + 1) : ℚ) =
        (n.factorial : ℚ) * ∑ k ∈ Finset.range (n + 1), (1 : ℚ) / (n.choose k : ℚ) := by
    rw [seqA_def, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hch : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
        (n.factorial : ℚ) := mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hch_ne : (n.choose k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [Nat.add_sub_cancel, Nat.cast_mul, mul_one_div, eq_div_iff hch_ne]
    linear_combination hch
  have hclosed := seqA_eq_factorial_div_two_pow_mul_sum (n + 1)
  rw [hseq, Nat.factorial_succ] at hclosed
  push_cast at hclosed
  have hfac_ne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfac_ne
  linear_combination hclosed

/-- Rockett's identity over $\mathbb{R}$:
$\sum_{k=0}^{n} \binom{n}{k}^{-1} = \frac{n + 1}{2^{n + 1}} \sum_{k=1}^{n + 1} \frac{2^k}{k}$. -/
theorem sum_inv_choose_real_eq (n : ℕ) :
    (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (n.choose k : ℝ)) =
      (((n : ℝ) + 1) / (2 : ℝ) ^ (n + 1)) * ∑ k ∈ Finset.Icc 1 (n + 1), (2 : ℝ) ^ k / (k : ℝ) := by
  have h := congr_arg ((↑) : ℚ → ℝ) (sum_inv_choose_eq n)
  push_cast at h
  exact h

end Papers.arxiv_2204_12760

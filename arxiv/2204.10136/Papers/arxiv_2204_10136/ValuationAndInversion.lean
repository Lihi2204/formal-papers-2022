module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakir Farhi, "On a curious integer
   sequence", arXiv:2204.10136v1, https://arxiv.org/abs/2204.10136. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10136.GenocchiIdentity

/-!
# 2-Adic Valuation Bound, Stirling Inversion for Genocchi Numbers, and Sequence Table

This module formalizes Corollary 2.5, Proposition 1, Corollary 2.6, and Table 1 of Bakir
Farhi's paper *On a curious integer sequence* (`arXiv:2204.10136v1`):

1. **Corollary 2.5**: for every positive integer $n \ge 1$, the $2$-adic valuation of the partial
   sum $\sum_{k=1}^n \frac{2^k}{k}$ satisfies $\vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right)
   \ge s_2(n)$.
2. **Proposition 1**: bidirectional Stirling inversion between $u_n = \sum_{k=0}^n v_k s(n, k)$
   and $v_n = \sum_{k=0}^n u_k S(n, k)$ over $\mathbb{R}$ and over any commutative ring.
3. **Corollary 2.6**: $G_n = \sum_{k=1}^n (-1)^{k-1} a_k S(n, k)$ for all $n \in \mathbb{N}$.
4. **Table 1**: exact values of $a_n$ for $0 \le n \le 12$.

## Main declarations

- `Papers.arxiv_2204_10136.padicValRat_two_aSeq_eq`: valuation decomposition
  $\vartheta_2(a_n) = \vartheta_2(n!) - n + \vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right)$
- `Papers.arxiv_2204_10136.s2_le_padicValRat_two_sum_two_pow_div`: Corollary 2.5 establishing
  $s_2(n) \le \vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right)$ for all $n \ge 1$
- `Papers.arxiv_2204_10136.stirling_inversion_ring_iff`,
  `Papers.arxiv_2204_10136.stirling_inversion_real_iff`: Proposition 1 establishing Stirling
  inversion equivalence
- `Papers.arxiv_2204_10136.genocchiNumber_eq_sum_neg_one_pow_mul_aSeq_stirlingSecond`,
  `Papers.arxiv_2204_10136.genocchiInt_eq_sum_neg_one_pow_mul_aInt_stirlingSecond`: Corollary 2.6
  expressing $G_n = \sum_{k=1}^n (-1)^{k-1} a_k S(n, k)$
- `Papers.arxiv_2204_10136.aSeq_values_le_twelve`: Table 1 values of $a_n$ for $0 \le n \le 12$

## Source correspondence

- `main.tex` (`arXiv:2204.10136v1`):
  - Corollary 2.5, Eq. (2.5) (`main.tex:223-228`): `sum_two_pow_div_pos`,
    `two_pow_mul_aSeq_eq_factorial_mul_sum`, `padicValRat_two_aSeq_eq`,
    `s2_le_padicValRat_two_sum_two_pow_div`
  - Proposition 1 (`main.tex:244-250`): `stirling_inversion_ring_iff`, `stirling_inversion_real_iff`
  - Corollary 2.6, Eq. (2.6) (`main.tex:256-261`):
    `genocchiNumber_eq_sum_neg_one_pow_mul_aSeq_stirlingSecond`,
    `genocchiInt_eq_sum_neg_one_pow_mul_aInt_stirlingSecond`
  - Table 1 (`main.tex:275-282`, $0 \leq n \leq 12$): `aSeq_values_le_twelve`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2204_10136

open Finset

/-! ### Corollary 2.5: Lower bound for the $2$-adic valuation of $\sum_{k=1}^n \frac{2^k}{k}$ -/

section TwoAdicValuation

/-- For every positive integer $n \ge 1$, the rational sum $\sum_{k=1}^n \frac{2^k}{k}$ is
strictly positive. -/
theorem sum_two_pow_div_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
  refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  positivity

/-- Product form of Proposition 2.2: $2^n a_n = n! \sum_{k=1}^n \frac{2^k}{k}$ for all
$n \in \mathbb{N}$. -/
theorem two_pow_mul_aSeq_eq_factorial_mul_sum (n : ℕ) :
    (2 : ℚ) ^ n * aSeq n = (n.factorial : ℚ) * ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) := by
  rw [aSeq_eq_factorial_div_two_pow_mul_sum]
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp [h2n]

/-- Valuation relation in the proof of Corollary 2.5: for every $n \ge 1$,
$\vartheta_2(a_n) = \vartheta_2(n!) - n + \vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right)$. -/
theorem padicValRat_two_aSeq_eq {n : ℕ} (hn : 1 ≤ n) :
    padicValRat 2 (aSeq n) =
      (padicValNat 2 n.factorial : ℤ) - (n : ℤ) +
        padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) := by
  have hfact2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2n : (2 : ℚ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  have ha : aSeq n ≠ 0 := aSeq_ne_zero hn
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hsum : ∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ) ≠ 0 :=
    (sum_two_pow_div_pos hn).ne'
  have hval := congrArg (padicValRat 2) (two_pow_mul_aSeq_eq_factorial_mul_sum n)
  have h2v : padicValRat 2 (2 : ℚ) = 1 := by
    rw [padicValRat_def, Rat.num_ofNat, Rat.den_ofNat]
    simp [padicValInt]
  rw [padicValRat.mul h2n ha, padicValRat.mul hnf hsum, padicValRat.pow, h2v, mul_one] at hval
  have hfac_val : padicValRat 2 (n.factorial : ℚ) = (padicValNat 2 n.factorial : ℤ) := by
    simp [padicValRat_def, Nat.padicValNat_def]
  rw [hfac_val] at hval
  linarith

/-- **Corollary 2.5**: for any positive integer $n \ge 1$,
$\vartheta_2\left(\sum_{k=1}^n \frac{2^k}{k}\right) \ge s_2(n)$. -/
theorem s2_le_padicValRat_two_sum_two_pow_div {n : ℕ} (hn : 1 ≤ n) :
    ((Nat.digits 2 n).sum : ℤ) ≤
      padicValRat 2 (∑ k ∈ Finset.Icc 1 n, (2 : ℚ) ^ k / (k : ℚ)) := by
  have ha_nonneg : 0 ≤ padicValRat 2 (aSeq n) := by
    simp [← aInt_cast, padicValRat_def]
  have hval := padicValRat_two_aSeq_eq hn
  have hleg : (padicValNat 2 n.factorial : ℤ) = (n : ℤ) - ((Nat.digits 2 n).sum : ℤ) := by
    have h := congrArg (Nat.cast (R := ℤ)) (two_padicValNat_factorial n)
    rwa [Nat.cast_sub (Nat.digit_sum_le 2 n)] at h
  linarith

end TwoAdicValuation

/-! ### Proposition 1 and Corollary 2.6: Stirling inversion and Genocchi formula -/

section StirlingInversionAndGenocchi

/-- Ring-valued form of **Proposition 1**: over any commutative ring $R$, two sequences
$(u_n)_{n \in \mathbb{N}}$ and $(v_n)_{n \in \mathbb{N}}$ satisfy
$u_n = \sum_{k=0}^n v_k s(n, k)$ for all $n$ if and only if
$v_n = \sum_{k=0}^n u_k S(n, k)$ for all $n$. -/
theorem stirling_inversion_ring_iff {R : Type*} [CommRing R] (u v : ℕ → R) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : R)) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : R)) := by
  have hsum1 : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : R)) =
        ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • v k := fun n ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [zsmul_eq_mul, mul_comm]
  have hsum2 : ∀ n : ℕ,
      (∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • u k) =
        ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : R) := fun n ↦
    Finset.sum_congr rfl fun k _ ↦ by rw [nsmul_eq_mul, mul_comm]
  have h1 :
      (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : R)) ↔
        (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), Nat.signedStirlingFirst n k • v k) :=
    forall_congr' fun n ↦ by rw [hsum1 n]
  have h2 :
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), Nat.stirlingSecond n k • u k) ↔
        (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : R)) :=
    forall_congr' fun n ↦ by rw [hsum2 n]
  exact h1.trans ((Nat.stirling_inversion_iff u v).symm.trans h2)

/-- **Proposition 1**: for two real sequences $(u_n)_{n \in \mathbb{N}}$ and
$(v_n)_{n \in \mathbb{N}}$, the identities
$(I)\; u_n = \sum_{k=0}^n v_k s(n, k)$ ($\forall n \in \mathbb{N}$) and
$(II)\; v_n = \sum_{k=0}^n u_k S(n, k)$ ($\forall n \in \mathbb{N}$) are equivalent. -/
theorem stirling_inversion_real_iff (u v : ℕ → ℝ) :
    (∀ n : ℕ, u n = ∑ k ∈ Finset.range (n + 1), v k * (Nat.signedStirlingFirst n k : ℝ)) ↔
      (∀ n : ℕ, v n = ∑ k ∈ Finset.range (n + 1), u k * (Nat.stirlingSecond n k : ℝ)) :=
  stirling_inversion_ring_iff u v

/-- **Corollary 2.6**: for every natural number $n$,
$G_n = \sum_{k=1}^n (-1)^{k - 1} a_k S(n, k)$. -/
theorem genocchiNumber_eq_sum_neg_one_pow_mul_aSeq_stirlingSecond (n : ℕ) :
    genocchiNumber n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * aSeq k * (Nat.stirlingSecond n k : ℚ) := by
  let u : ℕ → ℚ := fun m ↦ (-1 : ℚ) ^ (m - 1) * aSeq m
  let v : ℕ → ℚ := genocchiNumber
  have hI : ∀ m : ℕ,
      u m = ∑ k ∈ Finset.range (m + 1), v k * (Nat.signedStirlingFirst m k : ℚ) := by
    intro m
    dsimp only [u, v]
    rw [aSeq_eq_neg_one_pow_mul_sum_genocchi_stirlingFirst, ← mul_assoc, ← sq, ← pow_mul,
      mul_comm (m - 1) 2, pow_mul, neg_one_sq, one_pow, one_mul]
  have hII := (stirling_inversion_ring_iff u v).mp hI n
  dsimp only [u, v] at hII
  have hIco : Finset.Ico 1 n.succ = Finset.Icc 1 n := by
    ext k
    simp
  rw [hII, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos n)]
  simp only [aSeq_zero, mul_zero, zero_mul, zero_add, hIco]

/-- Integer-valued form of **Corollary 2.6**: for every natural number $n$,
$G_n = \sum_{k=1}^n (-1)^{k - 1} a_k S(n, k)$ in $\mathbb{Z}$. -/
theorem genocchiInt_eq_sum_neg_one_pow_mul_aInt_stirlingSecond (n : ℕ) :
    genocchiInt n =
      ∑ k ∈ Finset.Icc 1 n, (-1 : ℤ) ^ (k - 1) * aInt k * (Nat.stirlingSecond n k : ℤ) := by
  have hq := genocchiNumber_eq_sum_neg_one_pow_mul_aSeq_stirlingSecond n
  rw [← genocchiInt_cast] at hq
  have hcast :
      (∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (k - 1) * aSeq k * (Nat.stirlingSecond n k : ℚ)) =
        ((∑ k ∈ Finset.Icc 1 n,
          (-1 : ℤ) ^ (k - 1) * aInt k * (Nat.stirlingSecond n k : ℤ) : ℤ) : ℚ) := by
    push_cast
    simp only [aInt_cast]
  rw [hcast] at hq
  exact_mod_cast hq

end StirlingInversionAndGenocchi

/-! ### Table 1: Values of $a_n$ for $0 \le n \le 12$ -/

section TableValues

/-- **Table 1**: exact values of $(a_n)_{0 \le n \le 12}$ in $\mathbb{Q}$ and $\mathbb{Z}$:
$0, 1, 2, 5, 16, 64, 312, 1812, 12288, 95616, 840960, 8254080, 89441280$. -/
theorem aSeq_values_le_twelve :
    aSeq 0 = 0 ∧ aSeq 1 = 1 ∧ aSeq 2 = 2 ∧ aSeq 3 = 5 ∧ aSeq 4 = 16 ∧ aSeq 5 = 64 ∧
      aSeq 6 = 312 ∧ aSeq 7 = 1812 ∧ aSeq 8 = 12288 ∧ aSeq 9 = 95616 ∧ aSeq 10 = 840960 ∧
      aSeq 11 = 8254080 ∧ aSeq 12 = 89441280 := by
  have h0 : aSeq 0 = 0 := aSeq_zero
  have h1 : aSeq 1 = 1 := by rw [aSeq_succ, h0]; norm_num
  have h2 : aSeq 2 = 2 := by rw [aSeq_succ, h1]; norm_num
  have h3 : aSeq 3 = 5 := by rw [aSeq_succ, h2]; norm_num
  have h4 : aSeq 4 = 16 := by rw [aSeq_succ, h3]; norm_num
  have h5 : aSeq 5 = 64 := by rw [aSeq_succ, h4]; norm_num
  have h6 : aSeq 6 = 312 := by rw [aSeq_succ, h5]; norm_num
  have h7 : aSeq 7 = 1812 := by rw [aSeq_succ, h6]; norm_num
  have h8 : aSeq 8 = 12288 := by rw [aSeq_succ, h7]; norm_num
  have h9 : aSeq 9 = 95616 := by rw [aSeq_succ, h8]; norm_num
  have h10 : aSeq 10 = 840960 := by rw [aSeq_succ, h9]; norm_num
  have h11 : aSeq 11 = 8254080 := by rw [aSeq_succ, h10]; norm_num
  have h12 : aSeq 12 = 89441280 := by rw [aSeq_succ, h11]; norm_num
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end TableValues

end Papers.arxiv_2204_10136

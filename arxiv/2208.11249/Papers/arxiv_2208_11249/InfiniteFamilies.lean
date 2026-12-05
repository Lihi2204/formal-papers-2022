module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robson da Silva, James A. Sellers,
   "Elementary Proofs of Infinite Families of Congruences for Merca's Cubic Partitions",
   arXiv:2208.11249, https://arxiv.org/abs/2208.11249, DOI:
   https://doi.org/10.1007/s11139-022-00660-7. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_11249.InternalCongruences

/-!
# Two Infinite Families of Congruences Modulo 3 (Section 3, Part 2)

Formal proofs of the two main infinite families of non-nested Ramanujan-like congruences modulo $3$
for Merca's alternating cubic partition function $A(n)$ in da Silva and Sellers
(`arXiv:2208.11249v1`,
Section 3):

* Theorem 3.2: for all $j, n \ge 0$,
  $A(9^{j+1} n + (39 \cdot 9^j + 1) / 8) \equiv 0 \pmod 3$.
* Theorem 3.3: for all $j, n \ge 0$,
  $A(3 \cdot 9^{j+1} n + (23 \cdot 9^{j+1} + 1) / 8) \equiv 0 \pmod 3$.

We prove exact divisibility by $8$ of every fractional numerator appearing in the theorem statements
and establish both infinite families by induction on $j$, using Merca's congruences (Theorem 1.1,
Eqs. (1)--(2)) as base cases and the companion internal congruence
$A(27m+17) \equiv -A(3m+2) \pmod 3$ from `InternalCongruences` for the inductive steps. We also
record formal verifications showing that the rational arguments substituted into Theorem 3.1
(Eq. (6)) in the source proofs of Theorems 3.2 and 3.3 are never integers; see
`README.md#formalization-notes`.

## Main declarations

* `eight_dvd_thirty_nine_mul_nine_pow_add_one`,
  `eight_dvd_twenty_three_mul_nine_pow_succ_add_one`: exact divisibility guards for the index
  fractions.
* `cubicPartitionAltCount_infinite_family_one` (Theorem 3.2).
* `cubicPartitionAltCount_infinite_family_two` (Theorem 3.3).
* `cubicPartitionAltCount_eighty_one_mul_add_forty_four_modEq_zero`,
  `cubicPartitionAltCount_two_forty_three_mul_add_two_thirty_three_modEq_zero`: $j = 1$ instances.
* `infinite_family_one_source_arg_not_int`,
  `infinite_family_one_index_ne_twenty_seven_mul_add_eight`,
  `infinite_family_two_source_arg_not_int`,
  `infinite_family_two_index_ne_twenty_seven_mul_add_eight`:
  formal verifications documenting the proof-step notes in `README.md#formalization-notes`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2208.11249v1`), Section 3,
Theorem 3.2 (lines 292--331) and Theorem 3.3 (lines 333--372).
-/

public section

namespace Papers.arxiv_2208_11249

section DivisibilityGuards

/-- For every $j \ge 0$, $8 \mid 39 \cdot 9^j + 1$, so $(39 \cdot 9^j + 1) / 8$ is an exact
natural number. -/
theorem eight_dvd_thirty_nine_mul_nine_pow_add_one (j : ℕ) : 8 ∣ 39 * 9 ^ j + 1 := by
  induction j with
  | zero => exact ⟨5, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨39 * 9 ^ j + k, ?_⟩
    have hpow : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
    omega

/-- For every $j \ge 0$, $8 \mid 23 \cdot 9^{j+1} + 1$, so $(23 \cdot 9^{j+1} + 1) / 8$ is an exact
natural number. -/
theorem eight_dvd_twenty_three_mul_nine_pow_succ_add_one (j : ℕ) :
    8 ∣ 23 * 9 ^ (j + 1) + 1 := by
  induction j with
  | zero => exact ⟨26, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨23 * 9 ^ (j + 1) + k, ?_⟩
    have hpow : 9 ^ (j + 2) = 9 * 9 ^ (j + 1) := by rw [pow_succ, mul_comm]
    omega

private lemma five_le_thirteen_mul_nine_pow (j : ℕ) : 5 ≤ 13 * 9 ^ j := by
  have h1 : 1 ≤ 9 ^ j := Nat.one_le_pow j 9 (by decide)
  omega

private lemma eight_dvd_thirteen_mul_nine_pow_sub_five (j : ℕ) : 8 ∣ 13 * 9 ^ j - 5 := by
  induction j with
  | zero => exact ⟨1, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    have h5 : 5 ≤ 13 * 9 ^ j := five_le_thirteen_mul_nine_pow j
    have hpow : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
    exact ⟨13 * 9 ^ j + k, by omega⟩

private lemma five_le_sixty_nine_mul_nine_pow (j : ℕ) : 5 ≤ 69 * 9 ^ j := by
  have h1 : 1 ≤ 9 ^ j := Nat.one_le_pow j 9 (by decide)
  omega

private lemma eight_dvd_sixty_nine_mul_nine_pow_sub_five (j : ℕ) : 8 ∣ 69 * 9 ^ j - 5 := by
  induction j with
  | zero => exact ⟨8, by norm_num⟩
  | succ j ih =>
    obtain ⟨k, hk⟩ := ih
    have h5 : 5 ≤ 69 * 9 ^ j := five_le_sixty_nine_mul_nine_pow j
    have hpow : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
    exact ⟨69 * 9 ^ j + k, by omega⟩

end DivisibilityGuards

section InfiniteFamilies

/-- First infinite family of Ramanujan-like congruences modulo $3$ for Merca's alternating cubic
partition function: for all $j \ge 0$ and $n \ge 0$,
$A(9^{j+1} n + (39 \cdot 9^j + 1) / 8) \equiv 0 \pmod 3$. -/
theorem cubicPartitionAltCount_infinite_family_one (j n : ℕ) :
    cubicPartitionAltCount (9 ^ (j + 1) * n + (39 * 9 ^ j + 1) / 8) ≡ 0 [ZMOD 3] := by
  induction j generalizing n with
  | zero =>
    simpa [show (39 * 9 ^ 0 + 1) / 8 = 5 by decide] using
      cubicPartitionAltCount_nine_mul_add_five_modEq_zero n
  | succ j ih =>
    set m : ℕ := 3 * 9 ^ j * n + (13 * 9 ^ j - 5) / 8
    have h5 : 5 ≤ 13 * 9 ^ j := five_le_thirteen_mul_nine_pow j
    have hm_div : 8 * ((13 * 9 ^ j - 5) / 8) = 13 * 9 ^ j - 5 :=
      Nat.mul_div_cancel' (eight_dvd_thirteen_mul_nine_pow_sub_five j)
    have hcur_div : 8 * ((39 * 9 ^ j + 1) / 8) = 39 * 9 ^ j + 1 :=
      Nat.mul_div_cancel' (eight_dvd_thirty_nine_mul_nine_pow_add_one j)
    have hnext_div : 8 * ((39 * 9 ^ (j + 1) + 1) / 8) = 39 * (9 * 9 ^ j) + 1 := by
      rw [Nat.mul_div_cancel' (eight_dvd_thirty_nine_mul_nine_pow_add_one (j + 1)), pow_succ,
        mul_comm (9 ^ j) 9]
    have hpow1 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
    have hpow2 : 9 ^ (j + 2) = 81 * 9 ^ j := by
      rw [show j + 2 = (j + 1) + 1 by rfl, pow_succ, hpow1]; ring
    have h27 : 9 ^ (j + 2) * n + (39 * 9 ^ (j + 1) + 1) / 8 = 27 * m + 17 := by
      have h8 : 8 * (9 ^ (j + 2) * n + (39 * 9 ^ (j + 1) + 1) / 8) = 8 * (27 * m + 17) := by
        calc 8 * (9 ^ (j + 2) * n + (39 * 9 ^ (j + 1) + 1) / 8)
            = 648 * (9 ^ j * n) + 8 * ((39 * 9 ^ (j + 1) + 1) / 8) := by rw [hpow2]; ring
          _ = 648 * (9 ^ j * n) + (39 * (9 * 9 ^ j) + 1) := by rw [hnext_div]
          _ = 648 * (9 ^ j * n) + 27 * (13 * 9 ^ j - 5) + 136 := by omega
          _ = 648 * (9 ^ j * n) + 27 * (8 * ((13 * 9 ^ j - 5) / 8)) + 136 := by
                conv_lhs => rw [← hm_div]
          _ = 8 * (27 * m + 17) := by dsimp only [m]; ring
      omega
    have h3 : 9 ^ (j + 1) * n + (39 * 9 ^ j + 1) / 8 = 3 * m + 2 := by
      have h8 : 8 * (9 ^ (j + 1) * n + (39 * 9 ^ j + 1) / 8) = 8 * (3 * m + 2) := by
        calc 8 * (9 ^ (j + 1) * n + (39 * 9 ^ j + 1) / 8)
            = 72 * (9 ^ j * n) + 8 * ((39 * 9 ^ j + 1) / 8) := by rw [hpow1]; ring
          _ = 72 * (9 ^ j * n) + (39 * 9 ^ j + 1) := by rw [hcur_div]
          _ = 72 * (9 ^ j * n) + 3 * (13 * 9 ^ j - 5) + 16 := by omega
          _ = 72 * (9 ^ j * n) + 3 * (8 * ((13 * 9 ^ j - 5) / 8)) + 16 := by
                conv_lhs => rw [← hm_div]
          _ = 8 * (3 * m + 2) := by dsimp only [m]; ring
      omega
    rw [h27]
    have hstep := cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq m
    have hih : cubicPartitionAltCount (3 * m + 2) ≡ 0 [ZMOD 3] := by rw [← h3]; exact ih n
    exact hstep.trans (by simpa using hih.neg)

/-- Second infinite family of Ramanujan-like congruences modulo $3$ for Merca's alternating cubic
partition function: for all $j \ge 0$ and $n \ge 0$,
$A(3 \cdot 9^{j+1} n + (23 \cdot 9^{j+1} + 1) / 8) \equiv 0 \pmod 3$. -/
theorem cubicPartitionAltCount_infinite_family_two (j n : ℕ) :
    cubicPartitionAltCount (3 * 9 ^ (j + 1) * n + (23 * 9 ^ (j + 1) + 1) / 8) ≡ 0 [ZMOD 3] := by
  induction j generalizing n with
  | zero =>
    simpa [show (23 * 9 ^ 1 + 1) / 8 = 26 by decide] using
      cubicPartitionAltCount_twenty_seven_mul_add_twenty_six_modEq_zero n
  | succ j ih =>
    set m : ℕ := 9 ^ (j + 1) * n + (69 * 9 ^ j - 5) / 8
    have h5 : 5 ≤ 69 * 9 ^ j := five_le_sixty_nine_mul_nine_pow j
    have hm_div : 8 * ((69 * 9 ^ j - 5) / 8) = 69 * 9 ^ j - 5 :=
      Nat.mul_div_cancel' (eight_dvd_sixty_nine_mul_nine_pow_sub_five j)
    have hpow1 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
    have hpow2 : 9 ^ (j + 2) = 81 * 9 ^ j := by
      rw [show j + 2 = (j + 1) + 1 by rfl, pow_succ, hpow1]; ring
    have hcur_div : 8 * ((23 * 9 ^ (j + 1) + 1) / 8) = 207 * 9 ^ j + 1 := by
      rw [Nat.mul_div_cancel' (eight_dvd_twenty_three_mul_nine_pow_succ_add_one j), hpow1]; ring
    have hnext_div : 8 * ((23 * 9 ^ (j + 2) + 1) / 8) = 1863 * 9 ^ j + 1 := by
      rw [Nat.mul_div_cancel' (eight_dvd_twenty_three_mul_nine_pow_succ_add_one (j + 1)), hpow2]
      ring
    have h27 : 3 * 9 ^ (j + 2) * n + (23 * 9 ^ (j + 2) + 1) / 8 = 27 * m + 17 := by
      have h8 : 8 * (3 * 9 ^ (j + 2) * n + (23 * 9 ^ (j + 2) + 1) / 8) = 8 * (27 * m + 17) := by
        calc 8 * (3 * 9 ^ (j + 2) * n + (23 * 9 ^ (j + 2) + 1) / 8)
            = 1944 * (9 ^ j * n) + 8 * ((23 * 9 ^ (j + 2) + 1) / 8) := by rw [hpow2]; ring
          _ = 1944 * (9 ^ j * n) + (1863 * 9 ^ j + 1) := by rw [hnext_div]
          _ = 1944 * (9 ^ j * n) + 27 * (69 * 9 ^ j - 5) + 136 := by omega
          _ = 1944 * (9 ^ j * n) + 27 * (8 * ((69 * 9 ^ j - 5) / 8)) + 136 := by
                conv_lhs => rw [← hm_div]
          _ = 8 * (27 * m + 17) := by dsimp only [m]; rw [hpow1]; ring
      omega
    have h3 : 3 * 9 ^ (j + 1) * n + (23 * 9 ^ (j + 1) + 1) / 8 = 3 * m + 2 := by
      have h8 : 8 * (3 * 9 ^ (j + 1) * n + (23 * 9 ^ (j + 1) + 1) / 8) = 8 * (3 * m + 2) := by
        calc 8 * (3 * 9 ^ (j + 1) * n + (23 * 9 ^ (j + 1) + 1) / 8)
            = 216 * (9 ^ j * n) + 8 * ((23 * 9 ^ (j + 1) + 1) / 8) := by rw [hpow1]; ring
          _ = 216 * (9 ^ j * n) + (207 * 9 ^ j + 1) := by rw [hcur_div]
          _ = 216 * (9 ^ j * n) + 3 * (69 * 9 ^ j - 5) + 16 := by omega
          _ = 216 * (9 ^ j * n) + 3 * (8 * ((69 * 9 ^ j - 5) / 8)) + 16 := by
                conv_lhs => rw [← hm_div]
          _ = 8 * (3 * m + 2) := by dsimp only [m]; rw [hpow1]; ring
      omega
    rw [h27]
    have hstep := cubicPartitionAltCount_twenty_seven_mul_add_seventeen_modEq m
    have hih : cubicPartitionAltCount (3 * m + 2) ≡ 0 [ZMOD 3] := by rw [← h3]; exact ih n
    exact hstep.trans (by simpa using hih.neg)

/-- The $j = 1$ specialization of the first infinite family: $A(81n + 44) \equiv 0 \pmod 3$. -/
theorem cubicPartitionAltCount_eighty_one_mul_add_forty_four_modEq_zero (n : ℕ) :
    cubicPartitionAltCount (81 * n + 44) ≡ 0 [ZMOD 3] := by
  simpa [show (39 * 9 ^ 1 + 1) / 8 = 44 by decide] using
    cubicPartitionAltCount_infinite_family_one 1 n

/-- The $j = 1$ specialization of the second infinite family: $A(243n + 233) \equiv 0 \pmod 3$. -/
theorem cubicPartitionAltCount_two_forty_three_mul_add_two_thirty_three_modEq_zero (n : ℕ) :
    cubicPartitionAltCount (243 * n + 233) ≡ 0 [ZMOD 3] := by
  simpa [show (23 * 9 ^ 2 + 1) / 8 = 233 by decide] using
    cubicPartitionAltCount_infinite_family_two 1 n

end InfiniteFamilies

section ProofStepErrataVerifications

/-- For all $j, n \ge 0$, the rational expression
$3 \cdot 9^j n + \frac{13 \cdot 9^j}{8} - \frac{7}{24}$ is never an integer (for instance, at
$j = n = 0$ it equals $4/3$). -/
theorem infinite_family_one_source_arg_not_int (j n : ℕ) :
    ¬ ∃ m : ℤ, (m : ℚ) = 3 * (9 : ℚ) ^ j * (n : ℚ) + 13 * (9 : ℚ) ^ j / 8 - 7 / 24 := by
  rintro ⟨m, hm⟩
  have h24 : (24 * m : ℚ) = (72 * (9 : ℤ) ^ j * (n : ℤ) + 39 * (9 : ℤ) ^ j - 7 : ℤ) := by
    push_cast
    linarith
  have hz : 24 * m = 72 * (9 : ℤ) ^ j * (n : ℤ) + 39 * (9 : ℤ) ^ j - 7 := by
    exact_mod_cast h24
  have hmod : 3 * (8 * m - 24 * (9 : ℤ) ^ j * (n : ℤ) - 13 * (9 : ℤ) ^ j + 2) = -1 := by linarith
  omega

/-- For all $j, n \ge 0$, $9^{j+2} n + (39 \cdot 9^{j+1} + 1) / 8$ is congruent to $17 \pmod{27}$,
so it never equals $27 m + 8$ for any $m \in \mathbb{N}$. -/
theorem infinite_family_one_index_ne_twenty_seven_mul_add_eight (j n m : ℕ) :
    9 ^ (j + 2) * n + (39 * 9 ^ (j + 1) + 1) / 8 ≠ 27 * m + 8 := by
  have h5 : 5 ≤ 13 * 9 ^ j := five_le_thirteen_mul_nine_pow j
  obtain ⟨k, hk⟩ := eight_dvd_thirteen_mul_nine_pow_sub_five j
  have hpow1 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
  have hpow2 : 9 ^ (j + 2) = 81 * 9 ^ j := by
    rw [show j + 2 = (j + 1) + 1 by rfl, pow_succ, hpow1]; ring
  have hdiv : 8 * ((39 * 9 ^ (j + 1) + 1) / 8) = 216 * k + 136 := by
    rw [Nat.mul_div_cancel' (eight_dvd_thirty_nine_mul_nine_pow_add_one (j + 1)), hpow1]
    omega
  intro h
  have h8 : 648 * (9 ^ j * n) + (216 * k + 136) = 8 * (27 * m + 8) := by
    calc 648 * (9 ^ j * n) + (216 * k + 136)
        = 8 * (9 ^ (j + 2) * n + (39 * 9 ^ (j + 1) + 1) / 8) := by rw [← hdiv, hpow2]; ring
      _ = 8 * (27 * m + 8) := congrArg (8 * ·) h
  omega

/-- For all $j, n \ge 0$, the rational expression
$9^{j+1} n + \frac{3 \cdot 23 \cdot 9^j}{8} - \frac{7}{24}$ is never an integer (for instance, at
$j = n = 0$ it equals $25/3$). -/
theorem infinite_family_two_source_arg_not_int (j n : ℕ) :
    ¬ ∃ m : ℤ, (m : ℚ) = (9 : ℚ) ^ (j + 1) * (n : ℚ) + 3 * 23 * (9 : ℚ) ^ j / 8 - 7 / 24 := by
  rintro ⟨m, hm⟩
  have h24 : (24 * m : ℚ) = (24 * (9 : ℤ) ^ (j + 1) * (n : ℤ) + 207 * (9 : ℤ) ^ j - 7 : ℤ) := by
    push_cast
    linarith
  have hz : 24 * m = 24 * (9 : ℤ) ^ (j + 1) * (n : ℤ) + 207 * (9 : ℤ) ^ j - 7 := by
    exact_mod_cast h24
  have hmod : 3 * (8 * m - 8 * (9 : ℤ) ^ (j + 1) * (n : ℤ) - 69 * (9 : ℤ) ^ j + 2) = -1 := by
    linarith
  omega

/-- For all $j, n \ge 0$, $3 \cdot 9^{j+2} n + (23 \cdot 9^{j+2} + 1) / 8$ is congruent to
$17 \pmod{27}$, so it never equals $27 m + 8$ for any $m \in \mathbb{N}$. -/
theorem infinite_family_two_index_ne_twenty_seven_mul_add_eight (j n m : ℕ) :
    3 * 9 ^ (j + 2) * n + (23 * 9 ^ (j + 2) + 1) / 8 ≠ 27 * m + 8 := by
  have h5 : 5 ≤ 69 * 9 ^ j := five_le_sixty_nine_mul_nine_pow j
  obtain ⟨k, hk⟩ := eight_dvd_sixty_nine_mul_nine_pow_sub_five j
  have hpow1 : 9 ^ (j + 1) = 9 * 9 ^ j := by rw [pow_succ, mul_comm]
  have hpow2 : 9 ^ (j + 2) = 81 * 9 ^ j := by
    rw [show j + 2 = (j + 1) + 1 by rfl, pow_succ, hpow1]; ring
  have hdiv : 8 * ((23 * 9 ^ (j + 2) + 1) / 8) = 216 * k + 136 := by
    rw [Nat.mul_div_cancel' (eight_dvd_twenty_three_mul_nine_pow_succ_add_one (j + 1)), hpow2]
    omega
  intro h
  have h8 : 1944 * (9 ^ j * n) + (216 * k + 136) = 8 * (27 * m + 8) := by
    calc 1944 * (9 ^ j * n) + (216 * k + 136)
        = 8 * (3 * 9 ^ (j + 2) * n + (23 * 9 ^ (j + 2) + 1) / 8) := by rw [← hdiv, hpow2]; ring
      _ = 8 * (27 * m + 8) := congrArg (8 * ·) h
  omega

end ProofStepErrataVerifications

end Papers.arxiv_2208_11249

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Reynolds, Allan Stauffer, "Sum of
   the Hurwitz-Lerch Zeta Function over Prime Numbers: Derivation and Evaluation",
   arXiv:2204.03821 (v1), https://arxiv.org/abs/2204.03821. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_03821.Examples

/-!
# Statement Discrepancy Counterexamples and Non-Vacuity Witnesses

This module formalizes concrete counterexamples to the unguarded statements in Section 5 of
Reynolds and Stauffer (`arXiv:2204.03821v1`, `main.tex`), as well as
non-vacuity witnesses inhabiting the joint hypotheses of the repaired theorems:

1. **Exclusion of the even prime $n = 2$ (`counterexample_even_prime_two`)**:
   At $n = 2, q = 1, m = \pi / 6$, Example 5.2 (`main.tex:212`) fails:
   $$\tan\left(\frac{\pi}{6}\right) + \tan\left(\frac{\pi}{6} + \frac{\pi}{2}\right)
     = -\frac{2}{\sqrt{3}} \neq 2 \tan\left(\frac{\pi}{3}\right) = 2\sqrt{3}.$$
2. **Failure when $n \mid q$ (`counterexample_prime_divides_q`)**:
   At $n = 3, q = 6, m = \pi / 9$ (where $n \neq q$ but $n \mid q$), Example 5.2 fails:
   $$\sum_{p=0}^{2} \tan\left(\frac{\pi}{9} + 2\pi p\right)
     = 3 \tan\left(\frac{\pi}{9}\right) \neq 3 \tan\left(\frac{\pi}{3}\right).$$
3. **Spurious exponential prefactor in Example 5.5 (`counterexample_example_5_5_spurious_exp`)**:
   At $n = 3, q = 1, m = 0, r = \pi / 9$, the product equals $2$, whereas the printed formula
   in `main.tex:247` includes a spurious factor $e^{i(n-1)(m-r)} = e^{-2i\pi/9} \neq 1$.
4. **Principal-branch monodromy in Example 5.4 (`counterexample_example_5_4_branch_cut`,
   `counterexample_example_5_4_ne`)**:
   At $n = 5, q = 1, x = 4\pi / 5$, two factors in the product cross the negative real axis,
   introducing a factor $e^{-4\pi^2} \neq 1$ relative to the right-hand side of `main.tex:233-239`.
5. **Non-vacuity witnesses (`nonvacuity_theorem_fslf`, `nonvacuity_sum_range_tan_prime`,
   `nonvacuity_example_three_step_recurrence`)**:
   Explicit parameter tuples satisfying all joint hypotheses of the main theorems.

## Main declarations

- `Papers.arxiv_2204_03821.counterexample_even_prime_two`
- `Papers.arxiv_2204_03821.counterexample_prime_divides_q`
- `Papers.arxiv_2204_03821.counterexample_example_5_5_spurious_exp`
- `Papers.arxiv_2204_03821.counterexample_example_5_4_branch_cut`
- `Papers.arxiv_2204_03821.counterexample_example_5_4_ne`
- `Papers.arxiv_2204_03821.nonvacuity_theorem_fslf`
- `Papers.arxiv_2204_03821.nonvacuity_sum_range_tan_prime`
- `Papers.arxiv_2204_03821.nonvacuity_example_three_step_recurrence`

## Source correspondence

- `main.tex` (`arXiv:2204.03821v1`, Section 5):
  - Theorem 5.1 (`main.tex:195-204`, ): `nonvacuity_theorem_fslf`.
  - Example 5.2 (`main.tex:209-214`): `counterexample_even_prime_two`,
    `counterexample_prime_divides_q`, `nonvacuity_sum_range_tan_prime`.
  - Example 5.4 (`main.tex:232-240`): `counterexample_example_5_4_branch_cut`,
    `counterexample_example_5_4_ne`.
  - Example 5.5 (`main.tex:245-250`): `counterexample_example_5_5_spurious_exp`.
  - Example 5.7 (`main.tex:266-272`): `nonvacuity_example_three_step_recurrence`.
-/

public section

namespace Papers.arxiv_2204_03821

open Complex Real Filter Set
open scoped Topology

/-! ### Counterexamples to Unguarded Prime-Sum Identities -/

/-- Counterexample showing that the prime-indexed tangent sum fails for the even prime `n = 2`
(`q = 1`, `m = π / 6`): the left-hand side equals `-2 * √3 / 3`, whereas the right-hand side
equals `2 * √3`. -/
theorem counterexample_even_prime_two :
    (∑ p ∈ Finset.range 2, Complex.tan ((π : ℂ) / 6 + (p : ℂ) * (π : ℂ) * (1 : ℂ) / (2 : ℂ))) ≠
      (2 : ℂ) * Complex.tan ((π : ℂ) / 6 * (2 : ℂ)) := by
  intro heq
  rw [Finset.sum_range_succ, Finset.sum_range_one] at heq
  have harg0 : (π : ℂ) / 6 + ((0 : ℕ) : ℂ) * (π : ℂ) * (1 : ℂ) / (2 : ℂ) =
      ((π / 6 : ℝ) : ℂ) := by
    push_cast
    ring
  have harg1 : (π : ℂ) / 6 + ((1 : ℕ) : ℂ) * (π : ℂ) * (1 : ℂ) / (2 : ℂ) =
      ((π / 6 + π / 2 : ℝ) : ℂ) := by
    push_cast
    ring
  have hargR : (π : ℂ) / 6 * (2 : ℂ) = ((π / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg0, harg1, hargR, ← Complex.ofReal_tan, ← Complex.ofReal_tan, ← Complex.ofReal_tan] at heq
  have hreal_eq : Real.tan (π / 6) + Real.tan (π / 6 + π / 2) = 2 * Real.tan (π / 3) := by
    exact_mod_cast heq
  have htan_add : Real.tan (π / 6 + π / 2) = -Real.sqrt 3 := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two,
      Real.cos_pi_div_six, Real.sin_pi_div_six]
    ring
  rw [Real.tan_pi_div_six, htan_add, Real.tan_pi_div_three] at hreal_eq
  have hsqrt : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  field_simp [hsqrt.ne'] at hreal_eq
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]

/-- Counterexample showing that `n ≠ q` does not suffice when `n ∣ q` (`n = 3`, `q = 6`,
`m = π / 9`): the left-hand side equals `3 * tan(π / 9)`, whereas the right-hand side equals
`3 * tan(π / 3)`. -/
theorem counterexample_prime_divides_q :
    (∑ p ∈ Finset.range 3, Complex.tan ((π : ℂ) / 9 + (p : ℂ) * (π : ℂ) * (6 : ℂ) / (3 : ℂ))) ≠
      (3 : ℂ) * Complex.tan ((π : ℂ) / 9 * (3 : ℂ)) := by
  intro heq
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at heq
  have harg0 : (π : ℂ) / 9 + ((0 : ℕ) : ℂ) * (π : ℂ) * (6 : ℂ) / (3 : ℂ) = (π : ℂ) / 9 := by
    push_cast
    ring
  have harg1 : (π : ℂ) / 9 + ((1 : ℕ) : ℂ) * (π : ℂ) * (6 : ℂ) / (3 : ℂ) =
      (π : ℂ) / 9 + ((2 : ℕ) : ℂ) * (π : ℂ) := by
    push_cast
    ring
  have harg2 : (π : ℂ) / 9 + ((2 : ℕ) : ℂ) * (π : ℂ) * (6 : ℂ) / (3 : ℂ) =
      (π : ℂ) / 9 + ((4 : ℕ) : ℂ) * (π : ℂ) := by
    push_cast
    ring
  have hargR : (π : ℂ) / 9 * (3 : ℂ) = (π : ℂ) / 3 := by ring
  rw [harg0, harg1, harg2, hargR, Complex.tan_add_nat_mul_pi, Complex.tan_add_nat_mul_pi] at heq
  have h3tan : (3 : ℂ) * Complex.tan ((π : ℂ) / 9) = (3 : ℂ) * Complex.tan ((π : ℂ) / 3) := by
    linear_combination heq
  have htanC : Complex.tan ((π : ℂ) / 9) = Complex.tan ((π : ℂ) / 3) :=
    mul_left_cancel₀ (by norm_num : (3 : ℂ) ≠ 0) h3tan
  have hpi9 : ((π / 9 : ℝ) : ℂ) = (π : ℂ) / 9 := by push_cast; rfl
  have hpi3 : ((π / 3 : ℝ) : ℂ) = (π : ℂ) / 3 := by push_cast; rfl
  rw [← hpi9, ← hpi3, ← Complex.ofReal_tan, ← Complex.ofReal_tan] at htanC
  have htanR : Real.tan (π / 9) = Real.tan (π / 3) := Complex.ofReal_injective htanC
  have hlt : Real.tan (π / 9) < Real.tan (π / 3) :=
    Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])
  linarith

/-- Counterexample disproving the spurious exponential prefactor `exp (i (n - 1) (m - r))` printed
in Example 5.5 (`main.tex:247`) at `n = 3, q = 1, m = 0, r = π / 9`. -/
theorem counterexample_example_5_5_spurious_exp :
    (∏ p ∈ Finset.range 3,
      Complex.cos ((0 : ℂ) + (p : ℂ) * (π : ℂ) * (1 : ℂ) / (3 : ℂ)) *
        sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (3 : ℂ) + (π : ℂ) / 9)) ≠
      Complex.exp (Complex.I * ((3 : ℂ) - 1) * ((0 : ℂ) - (π : ℂ) / 9)) *
        Complex.cos ((0 : ℂ) * (3 : ℂ)) * sec ((3 : ℂ) * ((π : ℂ) / 9)) := by
  intro heq
  have hprod := example_cos_sec_prod (by decide : Nat.Prime 3) (by decide : 3 ≠ 2)
    (by decide : ¬ 3 ∣ 1) 0 ((π : ℂ) / 9)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hprod
  rw [hprod] at heq
  have hcos0 : Complex.cos ((0 : ℂ) * (3 : ℂ)) = 1 := by simp
  have hargR : (3 : ℂ) * ((π : ℂ) / 9) = ((π / 3 : ℝ) : ℂ) := by
    push_cast
    ring
  have hsecR : sec ((3 : ℂ) * ((π : ℂ) / 9)) = 2 := by
    rw [hargR, sec_eq_inv_cos, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  rw [hcos0, hsecR] at heq
  have hexp_one : Complex.exp (Complex.I * ((3 : ℂ) - 1) * ((0 : ℂ) - (π : ℂ) / 9)) = 1 := by
    have h2 : (1 : ℂ) * 2 =
        Complex.exp (Complex.I * ((3 : ℂ) - 1) * ((0 : ℂ) - (π : ℂ) / 9)) * 1 * 2 := heq
    linear_combination -h2 / 2
  rw [Complex.exp_eq_one_iff] at hexp_one
  obtain ⟨k, hk⟩ := hexp_one
  have hpiI : (π : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) Complex.I_ne_zero
  have hmul9 : ((9 * k : ℤ) : ℂ) * ((π : ℂ) * Complex.I) = (-1 : ℂ) * ((π : ℂ) * Complex.I) := by
    have hk9 : 9 * (Complex.I * ((3 : ℂ) - 1) * ((0 : ℂ) - (π : ℂ) / 9)) =
        9 * ((k : ℂ) * (2 * (π : ℂ) * Complex.I)) := congrArg (9 * ·) hk
    push_cast
    linear_combination -hk9 / 2
  have hk_cast : ((9 * k : ℤ) : ℂ) = ((-1 : ℤ) : ℂ) := by
    simpa using mul_right_cancel₀ hpiI hmul9
  have hk_int : 9 * k = -1 := Int.cast_injective hk_cast
  omega

/-! ### Principal-Branch Monodromy Counterexample for Example 5.4 -/

private noncomputable def ex54RealFactor (p : ℕ) : ℝ :=
  Real.cos ((p : ℝ) * π * 1 / 5 + 2 * π / 5) *
    (Real.cos ((p : ℝ) * π * 1 / 5 + 4 * π / 5))⁻¹

private lemma real_cos_pi_add (x : ℝ) : Real.cos (π + x) = -Real.cos x := by
  rw [add_comm, Real.cos_add_pi]

private lemma real_cos_pi_div_five_pos : 0 < Real.cos (π / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma real_cos_two_pi_div_five_pos : 0 < Real.cos (2 * π / 5) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

private lemma ex54Factor_eq_ofReal (p : ℕ) :
    Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5) *
        sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5) =
      (ex54RealFactor p : ℂ) := by
  rw [sec_eq_inv_cos, ex54RealFactor]
  push_cast
  rfl

private lemma ex54RealFactor_zero_lt : ex54RealFactor 0 < 0 := by
  dsimp only [ex54RealFactor]
  have h1 : (0 : ℕ) * π * 1 / 5 + 2 * π / 5 = 2 * π / 5 := by ring
  have h2 : (0 : ℕ) * π * 1 / 5 + 4 * π / 5 = π - π / 5 := by ring
  rw [h1, h2, Real.cos_pi_sub]
  exact mul_neg_of_pos_of_neg real_cos_two_pi_div_five_pos
    (inv_lt_zero.mpr (neg_lt_zero.mpr real_cos_pi_div_five_pos))

private lemma ex54RealFactor_one_pos : 0 < ex54RealFactor 1 := by
  dsimp only [ex54RealFactor]
  have h1 : ((1 : ℕ) : ℝ) * π * 1 / 5 + 2 * π / 5 = π - 2 * π / 5 := by push_cast; ring
  have h2 : ((1 : ℕ) : ℝ) * π * 1 / 5 + 4 * π / 5 = π := by push_cast; ring
  rw [h1, h2, Real.cos_pi_sub, Real.cos_pi]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr real_cos_two_pi_div_five_pos) (by norm_num)

private lemma ex54RealFactor_two_pos : 0 < ex54RealFactor 2 := by
  dsimp only [ex54RealFactor]
  have h1 : ((2 : ℕ) : ℝ) * π * 1 / 5 + 2 * π / 5 = π - π / 5 := by push_cast; ring
  have h2 : ((2 : ℕ) : ℝ) * π * 1 / 5 + 4 * π / 5 = π + π / 5 := by push_cast; ring
  rw [h1, h2, Real.cos_pi_sub, real_cos_pi_add]
  exact mul_pos_of_neg_of_neg (neg_lt_zero.mpr real_cos_pi_div_five_pos)
    (inv_lt_zero.mpr (neg_lt_zero.mpr real_cos_pi_div_five_pos))

private lemma ex54RealFactor_three_pos : 0 < ex54RealFactor 3 := by
  dsimp only [ex54RealFactor]
  have h1 : ((3 : ℕ) : ℝ) * π * 1 / 5 + 2 * π / 5 = π := by push_cast; ring
  have h2 : ((3 : ℕ) : ℝ) * π * 1 / 5 + 4 * π / 5 = π + 2 * π / 5 := by push_cast; ring
  rw [h1, h2, Real.cos_pi, real_cos_pi_add]
  exact mul_pos_of_neg_of_neg (by norm_num)
    (inv_lt_zero.mpr (neg_lt_zero.mpr real_cos_two_pi_div_five_pos))

private lemma ex54RealFactor_four_lt : ex54RealFactor 4 < 0 := by
  dsimp only [ex54RealFactor]
  have h1 : ((4 : ℕ) : ℝ) * π * 1 / 5 + 2 * π / 5 = π + π / 5 := by push_cast; ring
  have h2 : ((4 : ℕ) : ℝ) * π * 1 / 5 + 4 * π / 5 = 2 * π - 2 * π / 5 := by push_cast; ring
  rw [h1, h2, real_cos_pi_add, Real.cos_two_pi_sub]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr real_cos_pi_div_five_pos)
    (inv_pos.mpr real_cos_two_pi_div_five_pos)

private lemma ex54RealFactor_ne_zero {p : ℕ} (hp : p ∈ Finset.range 5) : ex54RealFactor p ≠ 0 := by
  fin_cases hp
  · exact ex54RealFactor_zero_lt.ne
  · exact ex54RealFactor_one_pos.ne'
  · exact ex54RealFactor_two_pos.ne'
  · exact ex54RealFactor_three_pos.ne'
  · exact ex54RealFactor_four_lt.ne

private lemma ex54_rhs_cos_sec_eq_one :
    Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) * sec ((5 : ℂ) * (4 * (π : ℂ) / 5)) = 1 := by
  have ha1 : (5 : ℂ) * (4 * (π : ℂ) / 5) / 2 = 2 * (π : ℂ) := by ring
  have ha2 : (5 : ℂ) * (4 * (π : ℂ) / 5) = ((2 : ℕ) : ℂ) * (2 * (π : ℂ)) := by push_cast; ring
  rw [ha1, ha2, sec_eq_inv_cos, Complex.cos_nat_mul_two_pi, Complex.cos_two_pi]
  norm_num

private lemma ex54RealFactor_prod_eq_one :
    ex54RealFactor 0 * ex54RealFactor 1 * ex54RealFactor 2 *
      ex54RealFactor 3 * ex54RealFactor 4 = 1 := by
  have hprodC := prod_range_cos_prime (by decide : Nat.Prime 5) (by decide : 5 ≠ 2)
    (by decide : ¬ 5 ∣ 1)
  have hp1 := hprodC (2 * (π : ℂ) / 5)
  have hp2 := hprodC (4 * (π : ℂ) / 5)
  simp only [Nat.cast_one, Nat.cast_ofNat] at hp1 hp2
  have hcos1 : Complex.cos ((5 : ℂ) * (2 * (π : ℂ) / 5)) = 1 := by
    have ha : (5 : ℂ) * (2 * (π : ℂ) / 5) = 2 * (π : ℂ) := by ring
    rw [ha, Complex.cos_two_pi]
  have hcos2 : Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5)) = 1 := by
    have ha : (5 : ℂ) * (4 * (π : ℂ) / 5) = ((2 : ℕ) : ℂ) * (2 * (π : ℂ)) := by push_cast; ring
    rw [ha, Complex.cos_nat_mul_two_pi]
  rw [hcos1, mul_one] at hp1
  rw [hcos2, mul_one] at hp2
  have h2n : (2 : ℂ) ^ (1 - (5 : ℤ)) ≠ 0 := zpow_ne_zero _ (by norm_num)
  have hsgn : (-1 : ℂ) ^ (1 * (5 - 1) / 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hw_prod :
      (∏ p ∈ Finset.range 5,
        Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5) *
          sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5)) = 1 := by
    simp only [add_comm] at hp1 hp2
    rw [Finset.prod_mul_distrib]
    simp only [sec_eq_inv_cos, Finset.prod_inv_distrib]
    rw [hp1, hp2]
    field_simp [hsgn, h2n]
  simp only [ex54Factor_eq_ofReal, Finset.prod_range_succ, Finset.prod_range_zero,
    one_mul] at hw_prod
  exact_mod_cast hw_prod

private lemma ofReal_cpow_of_pos {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (x : ℂ) ^ z = ((|x| : ℝ) : ℂ) ^ z := by
  rw [abs_of_pos hx]

private lemma ofReal_cpow_of_neg {x : ℝ} (hx : x < 0) (z : ℂ) :
    (x : ℂ) ^ z = ((|x| : ℝ) : ℂ) ^ z * Complex.exp ((π : ℂ) * Complex.I * z) := by
  have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne
  have habs_pos : 0 < |x| := abs_pos.mpr hx.ne
  have habs0 : ((|x| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_pos.ne'
  have hlog : Complex.log (x : ℂ) = Complex.log ((|x| : ℝ) : ℂ) + (π : ℂ) * Complex.I := by
    have hexp : Complex.exp (Complex.log ((|x| : ℝ) : ℂ) + (π : ℂ) * Complex.I) = (x : ℂ) := by
      rw [Complex.exp_add, Complex.exp_log habs0, Complex.exp_pi_mul_I, abs_of_neg hx]
      push_cast; ring
    have him : (Complex.log ((|x| : ℝ) : ℂ) + (π : ℂ) * Complex.I).im = π := by
      rw [← Complex.ofReal_log habs_pos.le, add_im, ofReal_im, zero_add, mul_I_im, ofReal_re]
    rw [← hexp]
    exact Complex.log_exp (by linarith [Real.pi_pos, him]) (by linarith [him])
  rw [Complex.cpow_def_of_ne_zero hx0, hlog, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero habs0]

private lemma abs_ofReal_cpow_mul {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : ℂ) :
    (a : ℂ) ^ z * (b : ℂ) ^ z = ((a * b : ℝ) : ℂ) ^ z := by
  have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hb0 : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hab0 : ((a * b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_pos ha hb).ne'
  have hlog : Complex.log ((a * b : ℝ) : ℂ) = Complex.log (a : ℂ) + Complex.log (b : ℂ) := by
    rw [← Complex.ofReal_log (mul_pos ha hb).le, ← Complex.ofReal_log ha.le,
      ← Complex.ofReal_log hb.le, Real.log_mul ha.ne' hb.ne', Complex.ofReal_add]
  rw [Complex.cpow_def_of_ne_zero hab0, hlog, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero ha0, ← Complex.cpow_def_of_ne_zero hb0]

/-- Exact principal-branch monodromy identity for Example 5.4 at `n = 5, q = 1, x = 4 * π / 5`:
two of the five real factors (`p = 0` and `p = 4`) are strictly negative, introducing an exact
pre-factor `Complex.exp (-4 * (π : ℂ) ^ 2)` relative to the unguarded right-hand side. -/
theorem counterexample_example_5_4_branch_cut :
    (∏ p ∈ Finset.range 5,
      Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5)) *
        (Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5) *
          sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5)) ^
            (2 * Complex.I * (π : ℂ))) =
      Complex.exp (-4 * (π : ℂ) ^ 2) *
        ((Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ^ (2 * Complex.I * (π : ℂ)) *
          Complex.exp
            (4 * (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
              sec ((5 : ℂ) * (4 * (π : ℂ) / 5)))) := by
  have hx_half : ∀ p ∈ Finset.range 5,
      Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + (4 * (π : ℂ) / 5) / 2) ≠ 0 := by
    intro p hp h0
    have harg : (p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + (4 * (π : ℂ) / 5) / 2 =
        (p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5 := by ring
    rw [harg] at h0
    have hfac := ex54Factor_eq_ofReal p
    rw [h0, zero_mul, eq_comm, Complex.ofReal_eq_zero] at hfac
    exact ex54RealFactor_ne_zero hp hfac
  have hx_full : ∀ p ∈ Finset.range 5,
      Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5) ≠ 0 := by
    intro p hp h0
    have hfac := ex54Factor_eq_ofReal p
    rw [sec_eq_inv_cos, h0, inv_zero, mul_zero, eq_comm, Complex.ofReal_eq_zero] at hfac
    exact ex54RealFactor_ne_zero hp hfac
  have hnx_half : Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) ≠ 0 := by
    have ha : (5 : ℂ) * (4 * (π : ℂ) / 5) / 2 = 2 * (π : ℂ) := by ring
    rw [ha, Complex.cos_two_pi]; norm_num
  have hnx : Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5)) ≠ 0 := by
    have ha : (5 : ℂ) * (4 * (π : ℂ) / 5) = ((2 : ℕ) : ℂ) * (2 * (π : ℂ)) := by push_cast; ring
    rw [ha, Complex.cos_nat_mul_two_pi]; norm_num
  have htan_x :
      (∑ p ∈ Finset.range 5,
        Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5)) =
        (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5)) := by
    have h := sum_range_tan_prime (by decide : Nat.Prime 5) (by decide : 5 ≠ 2)
      (by decide : ¬ 5 ∣ 1) (4 * (π : ℂ) / 5)
      (fun p hp ↦ by simp only [Nat.cast_one, Nat.cast_ofNat]; rw [add_comm]; exact hx_full p hp)
      (by simp only [Nat.cast_ofNat]; rw [mul_comm]; exact hnx)
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    simpa only [add_comm, mul_comm] using h
  have htan_half :
      (∑ p ∈ Finset.range 5,
        Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5)) =
        (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) := by
    have ha1 : (4 * (π : ℂ) / 5) / 2 = 2 * (π : ℂ) / 5 := by ring
    have ha2 : (4 * (π : ℂ) / 5) / 2 * ((5 : ℕ) : ℂ) = (5 : ℂ) * (4 * (π : ℂ) / 5) / 2 := by
      push_cast; ring
    have h := sum_range_tan_prime (by decide : Nat.Prime 5) (by decide : 5 ≠ 2)
      (by decide : ¬ 5 ∣ 1) ((4 * (π : ℂ) / 5) / 2)
      (fun p hp ↦ by simp only [Nat.cast_one, Nat.cast_ofNat]; rw [add_comm]; exact hx_half p hp)
      (by rwa [ha2])
    simp only [Nat.cast_one, Nat.cast_ofNat] at h
    have ha2' : 2 * (π : ℂ) / 5 * (5 : ℂ) = (5 : ℂ) * (4 * (π : ℂ) / 5) / 2 := by ring
    simpa only [add_comm, ha1, ha2'] using h
  have hexp_part :
      (∏ p ∈ Finset.range 5,
        Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5))) =
        Complex.exp
          (4 * (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) := by
    rw [← Complex.exp_sum, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      htan_x, htan_half]
    have h2u : (5 : ℂ) * (4 * (π : ℂ) / 5) = 2 * ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) := by ring
    have h2u_cos : Complex.cos (2 * ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2)) ≠ 0 := by rwa [← h2u]
    congr 1
    calc 4 * ((5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5))) -
            4 * ((5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2))
        = 4 * (5 : ℂ) * (Complex.tan (2 * ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2)) -
            Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2)) := by rw [← h2u]; ring
      _ = 4 * (5 : ℂ) * (Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec (2 * ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2))) := by
          rw [tan_two_mul_sub_tan hnx_half h2u_cos]
      _ = 4 * (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5)) := by rw [← h2u]; ring
  let z0 : ℂ := 2 * Complex.I * (π : ℂ)
  have hcpow_part :
      (∏ p ∈ Finset.range 5,
        (Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5) *
          sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5)) ^ z0) =
        Complex.exp (-4 * (π : ℂ) ^ 2) *
          (Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ^ z0 := by
    simp only [ex54Factor_eq_ofReal, Finset.prod_range_succ, Finset.prod_range_zero, one_mul]
    rw [ofReal_cpow_of_neg ex54RealFactor_zero_lt, ofReal_cpow_of_pos ex54RealFactor_one_pos,
      ofReal_cpow_of_pos ex54RealFactor_two_pos, ofReal_cpow_of_pos ex54RealFactor_three_pos,
      ofReal_cpow_of_neg ex54RealFactor_four_lt]
    have ha0 : 0 < |ex54RealFactor 0| := abs_pos.mpr ex54RealFactor_zero_lt.ne
    have ha1 : 0 < |ex54RealFactor 1| := abs_pos.mpr ex54RealFactor_one_pos.ne'
    have ha2 : 0 < |ex54RealFactor 2| := abs_pos.mpr ex54RealFactor_two_pos.ne'
    have ha3 : 0 < |ex54RealFactor 3| := abs_pos.mpr ex54RealFactor_three_pos.ne'
    have ha4 : 0 < |ex54RealFactor 4| := abs_pos.mpr ex54RealFactor_four_lt.ne
    have habs_prod :
        ((|ex54RealFactor 0| : ℝ) : ℂ) ^ z0 * ((|ex54RealFactor 1| : ℝ) : ℂ) ^ z0 *
            ((|ex54RealFactor 2| : ℝ) : ℂ) ^ z0 * ((|ex54RealFactor 3| : ℝ) : ℂ) ^ z0 *
            ((|ex54RealFactor 4| : ℝ) : ℂ) ^ z0 = 1 := by
      rw [abs_ofReal_cpow_mul ha0 ha1, abs_ofReal_cpow_mul (mul_pos ha0 ha1) ha2,
        abs_ofReal_cpow_mul (mul_pos (mul_pos ha0 ha1) ha2) ha3,
        abs_ofReal_cpow_mul (mul_pos (mul_pos (mul_pos ha0 ha1) ha2) ha3) ha4,
        ← abs_mul, ← abs_mul, ← abs_mul, ← abs_mul,
        ex54RealFactor_prod_eq_one, abs_one, Complex.ofReal_one, Complex.one_cpow]
    have hexp_sq :
        Complex.exp ((π : ℂ) * Complex.I * z0) * Complex.exp ((π : ℂ) * Complex.I * z0) =
          Complex.exp (-4 * (π : ℂ) ^ 2) := by
      rw [← Complex.exp_add]
      congr 1
      dsimp only [z0]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination 4 * (π : ℂ) ^ 2 * hI2
    calc (((|ex54RealFactor 0| : ℝ) : ℂ) ^ z0 * Complex.exp ((π : ℂ) * Complex.I * z0)) *
            ((|ex54RealFactor 1| : ℝ) : ℂ) ^ z0 * ((|ex54RealFactor 2| : ℝ) : ℂ) ^ z0 *
            ((|ex54RealFactor 3| : ℝ) : ℂ) ^ z0 *
            (((|ex54RealFactor 4| : ℝ) : ℂ) ^ z0 * Complex.exp ((π : ℂ) * Complex.I * z0))
        = (((|ex54RealFactor 0| : ℝ) : ℂ) ^ z0 * ((|ex54RealFactor 1| : ℝ) : ℂ) ^ z0 *
              ((|ex54RealFactor 2| : ℝ) : ℂ) ^ z0 * ((|ex54RealFactor 3| : ℝ) : ℂ) ^ z0 *
              ((|ex54RealFactor 4| : ℝ) : ℂ) ^ z0) *
            (Complex.exp ((π : ℂ) * Complex.I * z0) * Complex.exp ((π : ℂ) * Complex.I * z0)) := by
          ring
      _ = Complex.exp (-4 * (π : ℂ) ^ 2) *
            (Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
              sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ^ z0 := by
          rw [habs_prod, hexp_sq, ex54_rhs_cos_sec_eq_one, Complex.one_cpow]
          ring
  rw [Finset.prod_mul_distrib, hexp_part]
  dsimp only [z0] at hcpow_part
  rw [hcpow_part]
  ring

/-- Counterexample showing that Example 5.4 (`main.tex:233-239`) fails without a branch-cut
restriction at `n = 5, q = 1, x = 4 * π / 5`. -/
theorem counterexample_example_5_4_ne :
    (∏ p ∈ Finset.range 5,
      Complex.exp
          (4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5) -
            4 * Complex.tan ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5)) *
        (Complex.cos ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 2 * (π : ℂ) / 5) *
          sec ((p : ℂ) * (π : ℂ) * (1 : ℂ) / (5 : ℂ) + 4 * (π : ℂ) / 5)) ^
            (2 * Complex.I * (π : ℂ))) ≠
      (Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
          sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ^ (2 * Complex.I * (π : ℂ)) *
        Complex.exp
          (4 * (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) := by
  rw [counterexample_example_5_4_branch_cut]
  intro heq
  have hrhs_ne :
      (Complex.cos ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
          sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ^ (2 * Complex.I * (π : ℂ)) *
        Complex.exp
          (4 * (5 : ℂ) * Complex.tan ((5 : ℂ) * (4 * (π : ℂ) / 5) / 2) *
            sec ((5 : ℂ) * (4 * (π : ℂ) / 5))) ≠ 0 := by
    rw [ex54_rhs_cos_sec_eq_one, Complex.one_cpow, one_mul]
    exact Complex.exp_ne_zero _
  have hexp_one : Complex.exp (-4 * (π : ℂ) ^ 2) = 1 :=
    mul_right_cancel₀ hrhs_ne (by simpa only [one_mul] using heq)
  have hreal_exp : Real.exp (-4 * π ^ 2) = 1 := by
    have hnorm := congrArg norm hexp_one
    rw [Complex.norm_exp, norm_one] at hnorm
    have hre : (-4 * (π : ℂ) ^ 2).re = -4 * π ^ 2 := by
      have hcast : (((-4 * π ^ 2 : ℝ) : ℂ)) = -4 * (π : ℂ) ^ 2 := by push_cast; rfl
      rw [← hcast, Complex.ofReal_re]
    rwa [hre] at hnorm
  rw [Real.exp_eq_one_iff] at hreal_exp
  nlinarith [Real.pi_pos]

/-! ### Non-Vacuity Witnesses for Conditional Main Theorems -/

/-- Joint-hypothesis witness showing that `theorem_fslf` is non-vacuous at
`n = 3, q = 1, k = -2, a = 1, m = π / 3`. -/
theorem nonvacuity_theorem_fslf :
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ ¬ 3 ∣ 1 ∧
      (0 < ((π : ℂ) / 3).im ∨ (0 ≤ ((π : ℂ) / 3).im ∧ (-2 : ℂ).re < -1)) ∧
      (∀ y : ℕ, (y : ℂ) + lerchShiftLeft 1 ≠ 0) := by
  refine ⟨by decide, by decide, by decide, Or.inr ⟨?_, by norm_num⟩, ?_⟩
  · have hcast : (((π / 3 : ℝ) : ℂ)) = (π : ℂ) / 3 := by push_cast; rfl
    rw [← hcast, Complex.ofReal_im]
  · intro y
    simp only [lerchShiftLeft_apply, Complex.log_one, mul_zero, sub_zero]
    exact_mod_cast Nat.succ_ne_zero y

/-- Joint-hypothesis witness showing that `sum_range_tan_prime` is non-vacuous at
`n = 3, q = 1, m = 0`. -/
theorem nonvacuity_sum_range_tan_prime :
    Nat.Prime 3 ∧ (3 : ℕ) ≠ 2 ∧ ¬ 3 ∣ 1 ∧
      (∀ p ∈ Finset.range 3,
        Complex.cos ((0 : ℂ) + (p : ℂ) * (π : ℂ) * (1 : ℂ) / (3 : ℂ)) ≠ 0) ∧
      Complex.cos ((0 : ℂ) * (3 : ℂ)) ≠ 0 := by
  refine ⟨by decide, by decide, by decide, ?_, by simp⟩
  intro p hp
  fin_cases hp
  · simp
  · have ha : (0 : ℂ) + ((1 : ℕ) : ℂ) * (π : ℂ) * (1 : ℂ) / (3 : ℂ) =
        ((π / 3 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [ha, ← Complex.ofReal_cos, Real.cos_pi_div_three]
    norm_num
  · have ha : (0 : ℂ) + ((2 : ℕ) : ℂ) * (π : ℂ) * (1 : ℂ) / (3 : ℂ) =
        ((π - π / 3 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [ha, ← Complex.ofReal_cos, Real.cos_pi_sub, Real.cos_pi_div_three]
    norm_num

/-- Joint-hypothesis witness showing that `example_three_step_recurrence` is non-vacuous at
`q = 1, z = 1 / 2, s = 2, a = 1`. -/
theorem nonvacuity_example_three_step_recurrence :
    ¬ (3 : ℤ) ∣ 1 ∧
      (‖(1 / 2 : ℂ)‖ < 1 ∨ (‖(1 / 2 : ℂ)‖ ≤ 1 ∧ 1 < (2 : ℂ).re)) ∧
      (∀ y : ℕ, (y : ℂ) + 1 ≠ 0) := by
  refine ⟨by decide, Or.inl (by norm_num), ?_⟩
  intro y
  exact_mod_cast Nat.succ_ne_zero y

end Papers.arxiv_2204_03821

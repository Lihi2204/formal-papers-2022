module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lionel Ponton, "A direct proof of the
   irrationality of $\tan^2(r \pi)$", arXiv:2204.02168 (v1), https://arxiv.org/abs/2204.02168.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_02168.DoubleAngle
public import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Odd-Binomial Polynomial and Rational Root Theorem Analysis

Formalizes the complex root-of-unity identity, the monic integer polynomial
$Q(X) = \sum_{j=0}^m (-1)^{m+j} \binom{2m+1}{2j+1} X^j$, the Rational Root Theorem deduction that
$s = \tan^2(2r'\pi)$ is an odd integer, and the quadratic analysis `(E_u)` yielding $s = 3$ from
Lionel Ponton, *"A direct proof of the irrationality of $\tan^2(r \pi)$"* (`arXiv:2204.02168v1`).

## Main declarations

- `Papers.«arxiv-2204.02168».one_add_I_tan_pow_eq_one_sub`: complex identity
  $(1 + i \tan(2r'\pi))^n = (1 - i \tan(2r'\pi))^n$.
- `Papers.«arxiv-2204.02168».oddBinomPoly`: the monic polynomial
  $Q(X) = \sum_{j=0}^m (-1)^{m+j} \binom{2m+1}{2j+1} X^j \in \mathbb{Z}[X]$.
- `Papers.«arxiv-2204.02168».exists_odd_int_tan_two_mul_sq`: Rational Root Theorem deduction that
  $\tan^2(2r'\pi)$ is an odd integer dividing $(-1)^m(2m + 1)$.
- `Papers.«arxiv-2204.02168».quad_eq_of_double_sq` and
  `Papers.«arxiv-2204.02168».tan_two_mul_sq_eq_sqrt_expr`: quadratic `(E_u)` and radical formula
  `\eqref{eq_expression_of_s}`.
- `Papers.«arxiv-2204.02168».tan_sq_mem_third_three_of_odd_den`: proof that $s = 3$ and hence
  $\tan^2(r'\pi) \in \{1/3, 3\}$.

## Source correspondence

- `main.tex`, lines 131–146 (equation (2)).
-/

namespace Papers.arxiv_2204_02168

public section

/-- Complex root-of-unity identity (`main.tex`, line 132): if $r' \in \mathbb{Q}$ has
$r'.\mathrm{den} = n$ and $\cos(2r'\pi) \neq 0$, then $(1 + i \tan(2r'\pi))^n =
(1 - i \tan(2r'\pi))^n$. -/
theorem one_add_I_tan_pow_eq_one_sub {r' : ℚ} {n : ℕ} (hn : r'.den = n)
    (hcos : Real.cos (2 * r' * Real.pi) ≠ 0) :
    (1 + Complex.I * (Real.tan (2 * r' * Real.pi) : ℂ)) ^ n =
      (1 - Complex.I * (Real.tan (2 * r' * Real.pi) : ℂ)) ^ n := by
  set α : ℝ := 2 * (r' : ℝ) * Real.pi
  have hcosC : (Real.cos α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
  have h1 : 1 + Complex.I * (Real.tan α : ℂ) =
      Complex.exp ((α : ℂ) * Complex.I) / (Real.cos α : ℂ) := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.tan_eq_sin_div_cos,
      Complex.ofReal_div]
    field_simp [hcosC]
  have h2 : 1 - Complex.I * (Real.tan α : ℂ) =
      Complex.exp (-(α : ℂ) * Complex.I) / (Real.cos α : ℂ) := by
    rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    field_simp [hcosC]
    ring
  have hn_pos : (n : ℝ) ≠ 0 := by
    rw [← hn]
    exact Nat.cast_ne_zero.mpr r'.pos.ne'
  have hna : (n : ℝ) * α = (r'.num : ℝ) * (2 * Real.pi) := by
    have hr' : (r' : ℝ) = (r'.num : ℝ) / (n : ℝ) := by
      have hq : (r' : ℚ) = (r'.num : ℚ) / (r'.den : ℚ) := (Rat.num_div_den r').symm
      nth_rw 1 [hq]
      rw [hn]
      push_cast
      rfl
    dsimp [α]
    rw [hr']
    field_simp [hn_pos]
  have hnaC : (n : ℂ) * (α : ℂ) = (r'.num : ℂ) * (2 * Real.pi) := by
    exact_mod_cast hna
  have hexp1 : (Complex.exp ((α : ℂ) * Complex.I)) ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * ((α : ℂ) * Complex.I) = (r'.num : ℂ) * (2 * Real.pi * Complex.I) := by
      linear_combination Complex.I * hnaC
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have hexp2 : (Complex.exp (-(α : ℂ) * Complex.I)) ^ n = 1 := by
    rw [← Complex.exp_nat_mul]
    have harg : (n : ℂ) * (-(α : ℂ) * Complex.I) =
        ((-r'.num : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast
      linear_combination -Complex.I * hnaC
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  rw [h1, h2, div_pow, div_pow, hexp1, hexp2]

/-- The monic integer polynomial
$Q(X) = \sum_{j=0}^m (-1)^{m+j} \binom{2m+1}{2j+1} X^j \in \mathbb{Z}[X]$
(`main.tex`, lines 135–136). -/
noncomputable def oddBinomPoly (m : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (m + 1),
    Polynomial.monomial j ((-1 : ℤ) ^ (m + j) * ((2 * m + 1).choose (2 * j + 1) : ℤ))

/-- Coefficient formula for `oddBinomPoly`. -/
@[simp]
theorem oddBinomPoly_coeff (m j : ℕ) :
    (oddBinomPoly m).coeff j =
      if j ≤ m then (-1 : ℤ) ^ (m + j) * ((2 * m + 1).choose (2 * j + 1) : ℤ) else 0 := by
  rw [oddBinomPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]

/-- The degree of `oddBinomPoly m` is $m$. -/
theorem oddBinomPoly_natDegree (m : ℕ) : (oddBinomPoly m).natDegree = m := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro k hk
    rw [oddBinomPoly_coeff, ite_eq_right_iff]
    intro hle
    omega
  · apply Polynomial.le_natDegree_of_ne_zero
    rw [oddBinomPoly_coeff]
    simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
    rw [← two_mul, pow_mul]
    norm_num

/-- `oddBinomPoly m` is a monic polynomial in $\mathbb{Z}[X]$ (`main.tex`, line 135). -/
theorem oddBinomPoly_monic (m : ℕ) : (oddBinomPoly m).Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, oddBinomPoly_natDegree, oddBinomPoly_coeff]
  simp only [le_refl, ↓reduceIte, Nat.choose_self, Nat.cast_one, mul_one]
  rw [← two_mul, pow_mul]
  norm_num

/-- The constant coefficient of `oddBinomPoly m` is $(-1)^m (2m + 1)$ (`main.tex`, line 137). -/
theorem oddBinomPoly_coeff_zero (m : ℕ) :
    (oddBinomPoly m).coeff 0 = (-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ) := by
  rw [oddBinomPoly_coeff]
  simp [Nat.choose_one_right]

/-- Evaluation formula for `oddBinomPoly m` on $\mathbb{Z}$. -/
theorem oddBinomPoly_eval (m : ℕ) (x : ℤ) :
    (oddBinomPoly m).eval x =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m + j) * ((2 * m + 1).choose (2 * j + 1) : ℤ) * x ^ j := by
  rw [oddBinomPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]

private theorem sum_range_two_mul_succ {α : Type*} [AddCommMonoid α] (f : ℕ → α) (m : ℕ) :
    ∑ k ∈ Finset.range (2 * (m + 1)), f k =
      ∑ j ∈ Finset.range (m + 1), (f (2 * j) + f (2 * j + 1)) := by
  induction m with
  | zero =>
    simp [Finset.sum_range_succ]
  | succ m ih =>
    have h1 : 2 * (m + 1 + 1) = 2 * (m + 1) + 2 := by ring
    rw [h1, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ]
    ac_rfl

/-- If $(1 + i t)^{2m+1} = (1 - i t)^{2m+1}$ with $t \neq 0$ and $s \in \mathbb{Q}$ satisfies
$(s : \mathbb{R}) = t^2$, then $s$ is a root of `oddBinomPoly m` (`main.tex`, lines 133–136). -/
theorem aeval_oddBinomPoly_eq_zero {m : ℕ} {t : ℝ} (ht : t ≠ 0) {s : ℚ}
    (hs : (s : ℝ) = t ^ 2)
    (hpow : (1 + Complex.I * (t : ℂ)) ^ (2 * m + 1) =
      (1 - Complex.I * (t : ℂ)) ^ (2 * m + 1)) :
    Polynomial.aeval s (oddBinomPoly m) = 0 := by
  set z : ℂ := Complex.I * (t : ℂ)
  have hdiff : (1 + z) ^ (2 * m + 1) - (1 - z) ^ (2 * m + 1) = 0 := sub_eq_zero.mpr hpow
  have hsub1 : (1 - z) ^ (2 * m + 1) = (-z + 1) ^ (2 * m + 1) := by ring
  rw [add_comm (1 : ℂ) z, add_pow, hsub1, add_pow (-z) (1 : ℂ), ← Finset.sum_sub_distrib] at hdiff
  have hlen : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
  rw [hlen, sum_range_two_mul_succ] at hdiff
  have hz2 : z ^ 2 = -(t : ℂ) ^ 2 := by
    dsimp [z]
    rw [mul_pow, Complex.I_sq]
    ring
  have hterm : ∀ j : ℕ,
      (z ^ (2 * j) * (1 : ℂ) ^ (2 * m + 1 - 2 * j) * ((2 * m + 1).choose (2 * j) : ℂ) -
        (-z) ^ (2 * j) * (1 : ℂ) ^ (2 * m + 1 - 2 * j) * ((2 * m + 1).choose (2 * j) : ℂ)) +
      (z ^ (2 * j + 1) * (1 : ℂ) ^ (2 * m + 1 - (2 * j + 1)) *
        ((2 * m + 1).choose (2 * j + 1) : ℂ) -
        (-z) ^ (2 * j + 1) * (1 : ℂ) ^ (2 * m + 1 - (2 * j + 1)) *
        ((2 * m + 1).choose (2 * j + 1) : ℂ)) =
      2 * Complex.I * (t : ℂ) *
        ((-1 : ℂ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℂ) * ((s : ℂ)) ^ j) := by
    intro j
    have heven : (-z) ^ (2 * j) = z ^ (2 * j) := by
      rw [pow_mul, pow_mul, neg_sq]
    have hodd : (-z) ^ (2 * j + 1) = -z ^ (2 * j + 1) := by
      rw [pow_succ, heven]
      ring
    have hz_odd : z ^ (2 * j + 1) = Complex.I * (t : ℂ) * (-1 : ℂ) ^ j * ((s : ℂ)) ^ j := by
      rw [pow_succ, pow_mul, hz2]
      have hsC : (s : ℂ) = (t : ℂ) ^ 2 := by exact_mod_cast hs
      rw [hsC]
      have hneg : -(t : ℂ) ^ 2 = (-1 : ℂ) * (t : ℂ) ^ 2 := by ring
      rw [hneg, mul_pow]
      dsimp [z]
      ring
    rw [heven, hodd]
    simp only [one_pow, mul_one, sub_self, zero_add]
    linear_combination (2 * ((2 * m + 1).choose (2 * j + 1) : ℂ)) * hz_odd
  simp_rw [hterm, ← Finset.mul_sum] at hdiff
  have hfactor : 2 * Complex.I * (t : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) ?_
    exact Complex.ofReal_ne_zero.mpr ht
  have hsum0 : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℂ) * ((s : ℂ)) ^ j = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hfactor
  have hsum_m : ∑ j ∈ Finset.range (m + 1),
      (-1 : ℂ) ^ (m + j) * ((2 * m + 1).choose (2 * j + 1) : ℂ) * ((s : ℂ)) ^ j = 0 := by
    have hmul : (-1 : ℂ) ^ m * ∑ j ∈ Finset.range (m + 1),
        (-1 : ℂ) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℂ) * ((s : ℂ)) ^ j = 0 := by
      rw [hsum0, mul_zero]
    rw [Finset.mul_sum] at hmul
    convert hmul using 2 with j
    rw [pow_add]
    ring
  have haevalC : ((Polynomial.aeval s (oddBinomPoly m) : ℚ) : ℂ) = 0 := by
    simp only [oddBinomPoly, map_sum, Polynomial.aeval_monomial, algebraMap_int_eq, eq_intCast]
    push_cast
    exact hsum_m
  exact Rat.cast_eq_zero.mp haevalC

/-- Rational Root Theorem deduction (`main.tex`, line 137): if $r' \in \mathbb{Q}$ has
$r'.\mathrm{den} = 2m + 1$ ($m \ge 1$), $\cos(r'\pi) \neq 0$, and
$\tan^2(r'\pi) \in \mathbb{Q} \setminus \{0, 1\}$, then $\tan^2(2r'\pi)$ is an odd integer
dividing $(-1)^m (2m + 1)$. -/
theorem exists_odd_int_tan_two_mul_sq {r' : ℚ} {m : ℕ} (_hm : 1 ≤ m)
    (hden : r'.den = 2 * m + 1) (hcos : Real.cos (r' * Real.pi) ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan (r' * Real.pi) ^ 2 = (q : ℝ)) :
    ∃ s : ℤ, Odd s ∧ s ∣ (-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ) ∧
      Real.tan (2 * r' * Real.pi) ^ 2 = (s : ℝ) := by
  have harg : 2 * (r' * Real.pi) = 2 * r' * Real.pi := by ring
  obtain ⟨hcos2, s_rat, hs0, _, hs_eq⟩ := exists_rat_tan_two_mul_sq hcos hq
  rw [harg] at hcos2 hs_eq
  have ht0 : Real.tan (2 * r' * Real.pi) ≠ 0 := by
    intro ht
    apply hs0
    have hsR : (s_rat : ℝ) = 0 := by
      rw [← hs_eq, ht, sq, mul_zero]
    exact Rat.cast_eq_zero.mp hsR
  have hpow := one_add_I_tan_pow_eq_one_sub hden hcos2
  have hroot : Polynomial.aeval s_rat (oddBinomPoly m) = 0 :=
    aeval_oddBinomPoly_eq_zero ht0 hs_eq.symm hpow
  obtain ⟨s, hs_int, hs_dvd⟩ := exists_integer_of_is_root_of_monic (oddBinomPoly_monic m) hroot
  have hdvd : s ∣ (-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ) := by
    rwa [oddBinomPoly_coeff_zero] at hs_dvd
  have hodd_rhs : Odd ((-1 : ℤ) ^ m * ((2 * m + 1 : ℕ) : ℤ)) :=
    Odd.mul (Odd.pow (by norm_num)) ⟨m, by push_cast; ring⟩
  have hodd_s : Odd s := by
    rcases hdvd with ⟨c, hc⟩
    rw [hc] at hodd_rhs
    exact (Int.odd_mul.mp hodd_rhs).1
  refine ⟨s, hodd_s, hdvd, ?_⟩
  simp [hs_eq, hs_int]

/-- Quadratic equation `(E_u)` (`main.tex`, line 139): if $\cos(2r'\pi) \neq 0$,
$\tan^2(2r'\pi) = s \neq 1$, and $\tan^2(4r'\pi) = u$, then $u s^2 - 2(u + 2) s + u = 0$. -/
theorem quad_eq_of_double_sq {r' : ℚ} (hcos2 : Real.cos (2 * r' * Real.pi) ≠ 0)
    {s u : ℤ} (hs1 : s ≠ 1)
    (hs : Real.tan (2 * r' * Real.pi) ^ 2 = (s : ℝ))
    (hu : Real.tan (4 * r' * Real.pi) ^ 2 = (u : ℝ)) :
    u * s ^ 2 - 2 * (u + 2) * s + u = 0 := by
  have hs1R : (s : ℝ) ≠ 1 := by exact_mod_cast hs1
  have htan1 : Real.tan (2 * r' * Real.pi) ^ 2 ≠ 1 := by rw [hs]; exact hs1R
  have harg : 2 * (2 * (r' : ℝ) * Real.pi) = 4 * (r' : ℝ) * Real.pi := by ring
  have hrec := tan_two_mul_sq hcos2 htan1
  rw [harg, hu, hs] at hrec
  have hsub : 1 - (s : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hs1R)
  have hcross : 4 * (s : ℝ) = (u : ℝ) * (1 - (s : ℝ)) ^ 2 :=
    (div_eq_iff (pow_ne_zero 2 hsub)).mp hrec.symm
  have hreal : ((u * s ^ 2 - 2 * (u + 2) * s + u : ℤ) : ℝ) = 0 := by
    push_cast
    linarith
  exact Int.cast_eq_zero.mp hreal

/-- Radical expression `\eqref{eq_expression_of_s}` (`main.tex`, lines 140–143): when $u \ge 1$
and $s \ge 3$ satisfy $(E_u)$, we have $s = \frac{u + 2 + 2\sqrt{u + 1}}{u}$. -/
theorem tan_two_mul_sq_eq_sqrt_expr {s u : ℤ} (hu : 1 ≤ u) (hs : 3 ≤ s)
    (hquad : u * s ^ 2 - 2 * (u + 2) * s + u = 0) :
    (s : ℝ) = ((u : ℝ) + 2 + 2 * Real.sqrt ((u : ℝ) + 1)) / (u : ℝ) := by
  have huR : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
  have hsR : (3 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hu1_nonneg : 0 ≤ (u : ℝ) + 1 := by linarith
  have hquadR : (u : ℝ) * (s : ℝ) ^ 2 - 2 * ((u : ℝ) + 2) * (s : ℝ) + (u : ℝ) = 0 := by
    exact_mod_cast hquad
  have hsq : ((u : ℝ) * (s : ℝ) - ((u : ℝ) + 2)) ^ 2 =
      (2 * Real.sqrt ((u : ℝ) + 1)) ^ 2 := by
    have hsqrt : Real.sqrt ((u : ℝ) + 1) ^ 2 = (u : ℝ) + 1 := Real.sq_sqrt hu1_nonneg
    nlinarith [hquadR, hsqrt]
  have hnonneg_lhs : 0 ≤ (u : ℝ) * (s : ℝ) - ((u : ℝ) + 2) := by nlinarith
  have hnonneg_rhs : 0 ≤ 2 * Real.sqrt ((u : ℝ) + 1) := by positivity
  have hlin : (u : ℝ) * (s : ℝ) - ((u : ℝ) + 2) = 2 * Real.sqrt ((u : ℝ) + 1) := by
    have habs := congrArg Real.sqrt hsq
    rw [Real.sqrt_sq hnonneg_lhs, Real.sqrt_sq hnonneg_rhs] at habs
    exact habs
  field_simp [hu_pos.ne']
  linarith

/-- Main reduction for odd denominator (`main.tex`, lines 139–146): if $r' \in \mathbb{Q}$ has
$r'.\mathrm{den} = 2m + 1$ ($m \ge 1$), $\cos(r'\pi) \neq 0$, and
$\tan^2(r'\pi) \in \mathbb{Q} \setminus \{0, 1\}$, then $\tan^2(2r'\pi) = 3$, and consequently
$\tan^2(r'\pi) \in \{1/3, 3\}$. -/
theorem tan_sq_mem_third_three_of_odd_den {r' : ℚ} {m : ℕ} (hm : 1 ≤ m)
    (hden : r'.den = 2 * m + 1) (hcos : Real.cos (r' * Real.pi) ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan (r' * Real.pi) ^ 2 = (q : ℝ)) :
    Real.tan (r' * Real.pi) ^ 2 = 1 / 3 ∨ Real.tan (r' * Real.pi) ^ 2 = 3 := by
  obtain ⟨s, hs_odd, _, hs_eq⟩ := exists_odd_int_tan_two_mul_sq hm hden hcos hq
  have harg2 : 2 * (r' * Real.pi) = 2 * r' * Real.pi := by ring
  obtain ⟨hcos2, hq2⟩ := exists_rat_tan_two_mul_sq hcos hq
  rw [harg2] at hcos2 hq2
  have hs_ne0 : s ≠ 0 := by
    rcases hs_odd with ⟨a, ha⟩
    omega
  have hs_ne1 : s ≠ 1 := by
    intro hs1
    rcases hq2 with ⟨q2, _, hq2_1, htan2⟩
    rw [hs_eq, hs1, Int.cast_one] at htan2
    exact hq2_1 (by exact_mod_cast htan2.symm)
  have hs_pos : 0 < s := by
    have hs_nonneg : (0 : ℝ) ≤ (s : ℝ) := by
      rw [← hs_eq]
      exact sq_nonneg _
    have hs_ge0 : (0 : ℤ) ≤ s := by exact_mod_cast hs_nonneg
    omega
  have hs_ge3 : 3 ≤ s := by
    rcases hs_odd with ⟨a, ha⟩
    omega
  have hden2 : (2 * r').den = 2 * m + 1 := by
    have hnat : ((2 * (m : ℤ) + 1).natAbs) = 2 * m + 1 := by omega
    have hcop : Nat.Coprime (2 * r'.num).natAbs ((2 * (m : ℤ) + 1).natAbs) := by
      rw [hnat]
      have hred := r'.reduced
      rw [hden] at hred
      have hcop2 : Nat.Coprime 2 (2 * m + 1) := by
        rw [Nat.coprime_two_left]
        exact ⟨m, rfl⟩
      simpa [Int.natAbs_mul] using hcop2.mul_left hred
    have hr2_eq : (2 * r' : ℚ) = ((2 * r'.num : ℤ) : ℚ) / ((2 * (m : ℤ) + 1) : ℚ) := by
      have h0 : (r' : ℚ) = (r'.num : ℚ) / (r'.den : ℚ) := (Rat.num_div_den r').symm
      nth_rw 1 [h0]
      rw [hden]
      push_cast
      ring
    rw [hr2_eq]
    have hposZ : (0 : ℤ) < 2 * (m : ℤ) + 1 := by omega
    have hdenZ : (((2 * r'.num : ℤ) : ℚ) / (2 * (m : ℤ) + 1)).den = (2 * m + 1 : ℤ) := by
      have h := Rat.den_div_eq_of_coprime hposZ hcop
      push_cast at h ⊢
      exact h
    exact Int.ofNat_inj.mp hdenZ
  have hcast2 : ((2 * r' : ℚ) : ℝ) * Real.pi = 2 * (r' : ℝ) * Real.pi := by
    push_cast
    ring
  have hcos2' : Real.cos (((2 * r' : ℚ) : ℝ) * Real.pi) ≠ 0 := by
    rwa [hcast2]
  have hq2' : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧
      Real.tan (((2 * r' : ℚ) : ℝ) * Real.pi) ^ 2 = (q : ℝ) := by
    simpa [hcast2] using hq2
  obtain ⟨u, hu_odd, _, hu_eq⟩ := exists_odd_int_tan_two_mul_sq hm hden2 hcos2' hq2'
  have harg4 : 2 * ((2 * r' : ℚ) : ℝ) * Real.pi = 4 * (r' : ℝ) * Real.pi := by
    push_cast
    ring
  rw [harg4] at hu_eq
  have hu_ne0 : u ≠ 0 := by
    rcases hu_odd with ⟨a, ha⟩
    omega
  have hu_ge1 : 1 ≤ u := by
    have hu_nonneg : (0 : ℝ) ≤ (u : ℝ) := by
      rw [← hu_eq]
      exact sq_nonneg _
    have hu_ge0 : (0 : ℤ) ≤ u := by exact_mod_cast hu_nonneg
    omega
  have hquad := quad_eq_of_double_sq hcos2 hs_ne1 hs_eq hu_eq
  have hrad := tan_two_mul_sq_eq_sqrt_expr hu_ge1 hs_ge3 hquad
  let k_rat : ℚ := ((u * s - (u + 2) : ℤ) : ℚ) / 2
  have hk_real : (k_rat : ℝ) = Real.sqrt ((u : ℝ) + 1) := by
    dsimp [k_rat]
    push_cast
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast hu_ge1
    have hmul : (u : ℝ) * (s : ℝ) = (u : ℝ) + 2 + 2 * Real.sqrt ((u : ℝ) + 1) := by
      rw [hrad]
      field_simp [hu_pos.ne']
    linarith
  let polyK : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C (u + 1)
  have hmonicK : polyK.Monic := by
    dsimp [polyK]
    exact Polynomial.monic_X_pow_sub_C (u + 1) (by norm_num)
  have hrootK : Polynomial.aeval k_rat polyK = 0 := by
    have hrootR : ((Polynomial.aeval k_rat polyK : ℚ) : ℝ) = 0 := by
      dsimp [polyK]
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C, Rat.cast_sub,
        Rat.cast_pow]
      rw [hk_real, Real.sq_sqrt (by exact_mod_cast (show (0 : ℤ) ≤ u + 1 by omega))]
      simp
    exact Rat.cast_eq_zero.mp hrootR
  obtain ⟨k, hk_int, _⟩ := exists_integer_of_is_root_of_monic hmonicK hrootK
  have hk_sq : k ^ 2 = u + 1 := by
    have hk_sqR : ((k ^ 2 : ℤ) : ℝ) = ((u + 1 : ℤ) : ℝ) := by
      push_cast
      have hkR : (k : ℝ) = Real.sqrt ((u : ℝ) + 1) := by
        rw [← hk_real, hk_int, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]
      rw [hkR, Real.sq_sqrt (by exact_mod_cast (show (0 : ℤ) ≤ u + 1 by omega))]
    exact Int.cast_inj.mp hk_sqR
  have hk_nonneg : 0 ≤ k := by
    have hkR : (0 : ℝ) ≤ (k : ℝ) := by
      have : (k : ℝ) = Real.sqrt ((u : ℝ) + 1) := by
        rw [← hk_real, hk_int, algebraMap_int_eq, eq_intCast, Rat.cast_intCast]
      rw [this]
      exact Real.sqrt_nonneg _
    exact_mod_cast hkR
  have hk_ge2 : 2 ≤ k := by nlinarith
  have hs_eq3 : s = 3 := by
    have hrel : (k - 1) * (s - 1) = 2 := by
      have hu_eq_k : u = k ^ 2 - 1 := by linarith
      rw [hu_eq_k] at hquad
      have hfac : ((k - 1) * s - (k + 1)) * ((k + 1) * s - (k - 1)) = 0 := by
        linear_combination hquad
      have hpos2 : 0 < (k + 1) * s - (k - 1) := by nlinarith
      have hlin0 : (k - 1) * s - (k + 1) = 0 :=
        (mul_eq_zero.mp hfac).resolve_right hpos2.ne'
      linarith
    have hkm1_odd : Odd (k - 1) := by
      have hu_fac : u = (k - 1) * (k + 1) := by linarith
      rw [hu_fac] at hu_odd
      exact (Int.odd_mul.mp hu_odd).1
    have hkm1_pos : 1 ≤ k - 1 := by omega
    have hsm1_pos : 1 ≤ s - 1 := by omega
    have hkm1_le2 : k - 1 ≤ 2 := by nlinarith
    clear hk_sq hquad
    rcases hkm1_odd with ⟨c, hc⟩
    have hk2 : k = 2 := by omega
    rw [hk2] at hrel
    omega
  have htan2_eq3 : Real.tan (2 * (r' * Real.pi)) ^ 2 = 3 := by
    rw [harg2, hs_eq, hs_eq3]
    norm_num
  exact tan_sq_mem_third_three_of_two_mul hcos hq (Or.inr htan2_eq3)

end

end Papers.arxiv_2204_02168

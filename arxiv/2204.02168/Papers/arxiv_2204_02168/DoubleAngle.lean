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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.NumberTheory.Real.Irrational

/-!
# Double-Angle Identities and 2-Adic Denominator Reduction

Formalizes the double-angle tangent-squared recursion `\eqref{eq_double}`, the 2-adic reduction
to odd denominators, and the backward preimage step from Lionel Ponton, *"A direct proof of the
irrationality of $\tan^2(r \pi)$"* (`arXiv:2204.02168v1`).

## Main declarations

- `Papers.«arxiv-2204.02168».tan_two_mul_sq`: double-angle identity
  $\tan^2(2\theta) = \frac{4\tan^2\theta}{(1-\tan^2\theta)^2}$.
- `Papers.«arxiv-2204.02168».exists_rat_tan_two_pow_mul_sq`: invariance of rationality and
  $\notin \{0, 1\}$ under repeated angle doubling.
- `Papers.«arxiv-2204.02168».exists_two_pow_mul_odd_den`: 2-adic reduction to an odd denominator
  $2m + 1$ with $m \ge 1$.
- `Papers.«arxiv-2204.02168».tan_sq_mem_third_three_of_two_pow_mul`: backward preimage step
  propagating membership in $\{1/3, 3\}$ from $2^k \theta$ back to $\theta$.

## Source correspondence

- `main.tex`, lines 124–130 (equation (1)) and line 146.
-/

namespace Papers.arxiv_2204_02168

public section

/-- If $\cos \theta \neq 0$ and $\tan^2 \theta \neq 1$, then $\cos(2\theta) \neq 0$. -/
theorem cos_two_mul_ne_zero {θ : ℝ} (hcos : Real.cos θ ≠ 0) (htan : Real.tan θ ^ 2 ≠ 1) :
    Real.cos (2 * θ) ≠ 0 := by
  rw [Real.cos_two_mul]
  intro h
  apply htan
  rw [Real.tan_eq_sin_div_cos, div_pow]
  have hcos2 : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  rw [div_eq_one_iff_eq hcos2]
  linarith [Real.sin_sq_add_cos_sq θ]

/-- Equation `\eqref{eq_double}` (`main.tex`, lines 125–128):
$\tan^2(2\theta) = \frac{4\tan^2\theta}{(1 - \tan^2\theta)^2}$ whenever $\cos\theta \neq 0$ and
$\tan^2\theta \neq 1$. -/
theorem tan_two_mul_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0) (htan : Real.tan θ ^ 2 ≠ 1) :
    Real.tan (2 * θ) ^ 2 = 4 * Real.tan θ ^ 2 / (1 - Real.tan θ ^ 2) ^ 2 := by
  have hcos2 : Real.cos (2 * θ) ≠ 0 := cos_two_mul_ne_zero hcos htan
  have h2 : Real.tan (2 * θ) = 2 * Real.tan θ / (1 - Real.tan θ ^ 2) := by
    rw [Real.tan_eq_sin_div_cos, Real.sin_two_mul, Real.cos_two_mul, Real.tan_eq_sin_div_cos]
    have hcos_sq : Real.cos θ ^ 2 ≠ 0 := pow_ne_zero 2 hcos
    have hdenom : 2 * Real.cos θ ^ 2 - 1 ≠ 0 := by
      rw [← Real.cos_two_mul]
      exact hcos2
    have hsub : 1 - (Real.sin θ / Real.cos θ) ^ 2 =
        (2 * Real.cos θ ^ 2 - 1) / Real.cos θ ^ 2 := by
      rw [div_pow, one_sub_div hcos_sq]
      congr 1
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsub]
    field_simp [hcos, hcos_sq, hdenom]
  rw [h2, div_pow]
  ring

/-- Helper: if $q \in \mathbb{Q}$ and $q^2 = d$ in $\mathbb{R}$, then $\sqrt{d}$ is not
irrational. -/
private theorem not_irrational_sqrt_of_rat_sq {q : ℚ} {d : ℝ}
    (hsq : (q : ℝ) ^ 2 = d) : ¬ Irrational (Real.sqrt d) := by
  have habs : |(q : ℝ)| = Real.sqrt d := by
    rw [← hsq, Real.sqrt_sq_eq_abs]
  rw [← habs]
  by_cases hnonneg : 0 ≤ (q : ℝ)
  · rw [abs_of_nonneg hnonneg]
    exact fun h => h ⟨q, rfl⟩
  · rw [abs_of_neg (lt_of_not_ge hnonneg)]
    exact fun h => h ⟨-q, by push_cast; rfl⟩

/-- For any rational number $q \in \mathbb{Q}$, $\frac{4q}{(1-q)^2} \neq 1$, because the roots of
$\frac{4x}{(1-x)^2} = 1$ are $x = 3 \pm 2\sqrt{2} \notin \mathbb{Q}$ (`main.tex`, line 129). -/
theorem four_mul_div_one_sub_sq_ne_one_of_rat (q : ℚ) :
    4 * (q : ℝ) / (1 - (q : ℝ)) ^ 2 ≠ 1 := by
  intro heq
  by_cases hq1 : (q : ℝ) = 1
  · simp [hq1] at heq
  · have hsub : 1 - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1)
    have hquad : 4 * (q : ℝ) = (1 - (q : ℝ)) ^ 2 :=
      (div_eq_one_iff_eq (pow_ne_zero 2 hsub)).mp heq
    have hsq : (((q - 3) / 2 : ℚ) : ℝ) ^ 2 = 2 := by
      push_cast
      linarith
    have hrat : ¬ Irrational (Real.sqrt 2) := not_irrational_sqrt_of_rat_sq hsq
    exact hrat (Nat.Prime.irrational_sqrt Nat.prime_two)

/-- If $\cos\theta \neq 0$ and $\tan^2\theta \in \mathbb{Q} \setminus \{0, 1\}$, then
$\cos(2\theta) \neq 0$ and $\tan^2(2\theta) \in \mathbb{Q} \setminus \{0, 1\}$
(`main.tex`, lines 124–129). -/
theorem exists_rat_tan_two_mul_sq {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan θ ^ 2 = (q : ℝ)) :
    Real.cos (2 * θ) ≠ 0 ∧
      ∃ q' : ℚ, q' ≠ 0 ∧ q' ≠ 1 ∧ Real.tan (2 * θ) ^ 2 = (q' : ℝ) := by
  rcases hq with ⟨q, hq0, hq1, htan⟩
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  have htan1 : Real.tan θ ^ 2 ≠ 1 := by rw [htan]; exact hq1R
  refine ⟨cos_two_mul_ne_zero hcos htan1, 4 * q / (1 - q) ^ 2, ?_, ?_, ?_⟩
  · have hsub : (1 - q : ℚ) ≠ 0 := sub_ne_zero.mpr hq1.symm
    exact div_ne_zero (mul_ne_zero (by norm_num) hq0) (pow_ne_zero 2 hsub)
  · intro heq
    apply four_mul_div_one_sub_sq_ne_one_of_rat q
    exact_mod_cast heq
  · rw [tan_two_mul_sq hcos htan1, htan]
    push_cast
    ring

/-- Iterating `exists_rat_tan_two_mul_sq` $k$ times shows that $\cos(2^k\theta) \neq 0$ and
$\tan^2(2^k\theta) \in \mathbb{Q} \setminus \{0, 1\}$ for every $k \in \mathbb{N}$
(`main.tex`, line 129). -/
theorem exists_rat_tan_two_pow_mul_sq (k : ℕ) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan θ ^ 2 = (q : ℝ)) :
    Real.cos ((2 ^ k : ℕ) * θ) ≠ 0 ∧
      ∃ q' : ℚ, q' ≠ 0 ∧ q' ≠ 1 ∧ Real.tan ((2 ^ k : ℕ) * θ) ^ 2 = (q' : ℝ) := by
  induction k with
  | zero =>
    simpa using ⟨hcos, hq⟩
  | succ k ih =>
    have hmul : ((2 ^ (k + 1) : ℕ) : ℝ) * θ = 2 * (((2 ^ k : ℕ) : ℝ) * θ) := by
      push_cast
      ring
    rw [hmul]
    exact exists_rat_tan_two_mul_sq ih.1 ih.2

/-- For $r \in \mathbb{Q}$, $\cos(r\pi) = 0 \iff r.\mathrm{den} = 2$. -/
theorem cos_rat_mul_pi_eq_zero_iff (r : ℚ) :
    Real.cos (r * Real.pi) = 0 ↔ r.den = 2 := by
  rw [Real.cos_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hrat : (r : ℝ) = ((2 * k + 1 : ℤ) : ℝ) / 2 := by
      apply mul_right_cancel₀ hpi
      push_cast
      linarith
    have hq : r = ((2 * k + 1 : ℤ) : ℚ) / 2 := by exact_mod_cast hrat
    have hcop : Nat.Coprime (2 * k + 1).natAbs 2 := by
      rw [Nat.coprime_two_right]
      have hmod : (2 * k + 1).natAbs % 2 = 1 := by omega
      exact Nat.odd_iff.mpr hmod
    have hdenZ : (((2 * k + 1 : ℤ) : ℚ) / 2).den = (2 : ℤ) :=
      Rat.den_div_eq_of_coprime (by norm_num) hcop
    rw [hq]
    exact Nat.cast_inj.mp hdenZ
  · intro hden
    have hodd : Odd r.num := by
      have hcop := r.reduced
      rw [hden, Nat.coprime_two_right, Nat.odd_iff] at hcop
      exact Int.odd_iff.mpr (by omega)
    rcases hodd with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hr : (r : ℝ) = (r.num : ℝ) / 2 := by
      have hq : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      nth_rw 1 [hq]
      rw [hden]
      push_cast
      ring
    rw [hr, hk]
    push_cast
    ring

/-- If $r \in \mathbb{Q}$ has $r.\mathrm{den} = 1$, then $\tan^2(r\pi) = 0$. -/
theorem tan_rat_mul_pi_sq_eq_zero_of_den_eq_one {r : ℚ} (hden : r.den = 1) :
    Real.tan (r * Real.pi) ^ 2 = 0 := by
  have hr : (r : ℝ) = (r.num : ℝ) := by
    have hq : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
    nth_rw 1 [hq]
    rw [hden]
    simp
  rw [hr, Real.tan_int_mul_pi, sq, mul_zero]

/-- 2-adic denominator reduction (`main.tex`, line 129): if $r \in \mathbb{Q}$ satisfies
$r.\mathrm{den} \neq 2$ and $\tan^2(r\pi) \in \mathbb{Q} \setminus \{0, 1\}$, then there exist
$k \in \mathbb{N}$, $m \ge 1$, and $r' \in \mathbb{Q}$ such that $(r' : \mathbb{R}) = 2^k r$ and
$r'.\mathrm{den} = 2m + 1$. -/
theorem exists_two_pow_mul_odd_den {r : ℚ} (hr2 : r.den ≠ 2)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan (r * Real.pi) ^ 2 = (q : ℝ)) :
    ∃ (k m : ℕ) (r' : ℚ), 1 ≤ m ∧ r'.den = 2 * m + 1 ∧
      (r' : ℝ) = ((2 ^ k : ℕ) : ℝ) * (r : ℝ) := by
  have hcos : Real.cos (r * Real.pi) ≠ 0 := by
    rwa [ne_eq, cos_rat_mul_pi_eq_zero_iff]
  rcases Nat.exists_eq_two_pow_mul_odd r.pos.ne' with ⟨k, n, hn_odd, hden⟩
  have hn_eq : 2 * (n / 2) + 1 = n := Nat.two_mul_div_two_add_one_of_odd hn_odd
  have hcop : Nat.Coprime r.num.natAbs (n : ℤ).natAbs := by
    have hred := r.reduced
    rw [hden] at hred
    simpa [Int.natAbs_natCast] using hred.coprime_mul_left_right
  let r' : ℚ := (r.num : ℚ) / (n : ℤ)
  have hr'_den : r'.den = n := by
    have hn_pos : (0 : ℤ) < (n : ℤ) := Nat.cast_pos.mpr hn_odd.pos
    exact Int.ofNat_inj.mp (Rat.den_div_eq_of_coprime hn_pos hcop)
  have hr'_cast : (r' : ℝ) = ((2 ^ k : ℕ) : ℝ) * (r : ℝ) := by
    have hr0 : (r : ℝ) = (r.num : ℝ) / (r.den : ℝ) := by
      have hq0 : (r : ℚ) = (r.num : ℚ) / (r.den : ℚ) := (Rat.num_div_den r).symm
      nth_rw 1 [hq0]
      push_cast
      rfl
    have hr'0 : (r' : ℝ) = (r.num : ℝ) / (n : ℝ) := by
      dsimp [r']
      push_cast
      rfl
    rw [hr'0, hr0, hden]
    push_cast
    have h2k : ((2 : ℝ) ^ k) ≠ 0 := pow_ne_zero k (by norm_num)
    field_simp [h2k]
  refine ⟨k, n / 2, r', ?_, hr'_den.trans hn_eq.symm, hr'_cast⟩
  by_contra hm0
  have hn1 : n = 1 := by
    clear hden hr'_den hr'_cast r'
    omega
  have hden1 : r'.den = 1 := hr'_den.trans hn1
  have hzero : Real.tan (r' * Real.pi) ^ 2 = 0 :=
    tan_rat_mul_pi_sq_eq_zero_of_den_eq_one hden1
  have harg : (r' : ℝ) * Real.pi = ((2 ^ k : ℕ) : ℝ) * (r * Real.pi) := by
    rw [hr'_cast]
    ring
  rw [harg] at hzero
  obtain ⟨_, q', hq'0, _, htan'⟩ := exists_rat_tan_two_pow_mul_sq k hcos hq
  have hq'0R : (q' : ℝ) = 0 := htan'.symm.trans hzero
  exact hq'0 (Rat.cast_eq_zero.mp hq'0R)

/-- Backward preimage step (`main.tex`, line 146): if $\cos\theta \neq 0$,
$\tan^2\theta \in \mathbb{Q} \setminus \{0, 1\}$, and $\tan^2(2\theta) \in \{1/3, 3\}$, then
$\tan^2\theta \in \{1/3, 3\}$. -/
theorem tan_sq_mem_third_three_of_two_mul {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan θ ^ 2 = (q : ℝ))
    (h2 : Real.tan (2 * θ) ^ 2 = 1 / 3 ∨ Real.tan (2 * θ) ^ 2 = 3) :
    Real.tan θ ^ 2 = 1 / 3 ∨ Real.tan θ ^ 2 = 3 := by
  rcases hq with ⟨q, _, hq1, htan⟩
  have hq1R : (q : ℝ) ≠ 1 := by exact_mod_cast hq1
  have htan1 : Real.tan θ ^ 2 ≠ 1 := by rw [htan]; exact hq1R
  have hsub : 1 - (q : ℝ) ≠ 0 := sub_ne_zero.mpr (Ne.symm hq1R)
  have hrec : Real.tan (2 * θ) ^ 2 = 4 * (q : ℝ) / (1 - (q : ℝ)) ^ 2 := by
    rw [tan_two_mul_sq hcos htan1, htan]
  rcases h2 with hthird | hthree
  · exfalso
    rw [hrec] at hthird
    have hcross : 3 * (4 * (q : ℝ)) = (1 - (q : ℝ)) ^ 2 := by
      field_simp [hsub] at hthird
      linarith
    have hsq : (((q - 7) / 4 : ℚ) : ℝ) ^ 2 = 3 := by
      push_cast
      linarith
    have hrat : ¬ Irrational (Real.sqrt 3) := not_irrational_sqrt_of_rat_sq hsq
    exact hrat (Nat.Prime.irrational_sqrt Nat.prime_three)
  · rw [hrec] at hthree
    have hcross : 4 * (q : ℝ) = 3 * (1 - (q : ℝ)) ^ 2 :=
      (div_eq_iff (pow_ne_zero 2 hsub)).mp hthree
    have hfac : (3 * Real.tan θ ^ 2 - 1) * (Real.tan θ ^ 2 - 3) = 0 := by
      rw [htan]
      linarith
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left; linarith
    · right; linarith

/-- Iterating `tan_sq_mem_third_three_of_two_mul` $k$ times: if $\cos\theta \neq 0$,
$\tan^2\theta \in \mathbb{Q} \setminus \{0, 1\}$, and $\tan^2(2^k\theta) \in \{1/3, 3\}$, then
$\tan^2\theta \in \{1/3, 3\}$ (`main.tex`, line 146). -/
theorem tan_sq_mem_third_three_of_two_pow_mul (k : ℕ) {θ : ℝ} (hcos : Real.cos θ ≠ 0)
    (hq : ∃ q : ℚ, q ≠ 0 ∧ q ≠ 1 ∧ Real.tan θ ^ 2 = (q : ℝ))
    (hk : Real.tan ((2 ^ k : ℕ) * θ) ^ 2 = 1 / 3 ∨ Real.tan ((2 ^ k : ℕ) * θ) ^ 2 = 3) :
    Real.tan θ ^ 2 = 1 / 3 ∨ Real.tan θ ^ 2 = 3 := by
  induction k with
  | zero =>
    simpa using hk
  | succ k ih =>
    have hmul : ((2 ^ (k + 1) : ℕ) : ℝ) * θ = 2 * (((2 ^ k : ℕ) : ℝ) * θ) := by
      push_cast
      ring
    rw [hmul] at hk
    obtain ⟨hcos_k, hq_k⟩ := exists_rat_tan_two_pow_mul_sq k hcos hq
    exact ih (tan_sq_mem_third_three_of_two_mul hcos_k hq_k hk)

end

end Papers.arxiv_2204_02168

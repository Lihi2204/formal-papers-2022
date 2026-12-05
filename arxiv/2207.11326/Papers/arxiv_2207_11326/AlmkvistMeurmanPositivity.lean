module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ira M. Gessel, "On the Almkvist-Meurman
   theorem for Bernoulli polynomials", arXiv:2207.11326, https://arxiv.org/abs/2207.11326.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Convex.Deriv
import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import TauCeti.NumberTheory.ZetaValues

/-!
# Positivity and Sign Properties of Bernoulli Polynomials and Almkvist--Meurman Numbers

This module formalizes the Section 1 positivity and sign results of
`main.tex` under standard Lean axioms:

* Joint induction on $m \ge 1$ establishing that $(-1)^m B_{2m}(u)$ is strictly increasing on
  $[0, 1/2]$, $(-1)^m B_{2m-1}(u) > 0$ on $(0, 1/2)$, and $(-1)^{m+1} B_{2m+1}''(u) < 0$ on
  $(0, 1/2)$ via strict concavity of $(-1)^{m+1} B_{2m+1}(u)$ on $[0, 1/2]$.
* Sign properties of the shifted Bernoulli polynomials $\tilde{B}_n(u) = B_n(u) - B_n$:
  $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$ for odd $n > 1$ and $0 < u < 1/2$,
  $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$ for even $n > 0$ and $0 < u < 1$, and
  $\tilde{B}_n(u) \ge 0$ for all $u \in \mathbb{R}$ whenever $4 \mid n$.
* Positivity and nonnegativity of the Almkvist--Meurman numbers
  $M_n(h, k) = k^n (B_n(h/k) - B_n)$ for integers $h$ and $k > 0$.

## Main declarations

- `strictMonoOn_signed_bernoulliFun_even`, `monotoneOn_signed_bernoulliFun_even`:
  strict and weak monotonicity of $u \mapsto (-1)^m B_{2m}(u)$ on $[0, 1/2]$ for $m \ge 1$
- `signed_bernoulliFun_odd_pos`, `signed_bernoulliFun_odd_second_deriv_neg`,
  `strictConcaveOn_signed_bernoulliFun_odd`: positivity and strict concavity of signed odd-index
  Bernoulli polynomials on $[0, 1/2]$
- `shiftedBernoulliFun`, `shiftedBernoulliRat`, `shiftedBernoulliFun_ratCast`:
  real and rational shifted Bernoulli functions $\tilde{B}_n(u) = B_n(u) - B_n$
- `shiftedBernoulliFun_odd_pos`, `shiftedBernoulliFun_even_pos`,
  `shiftedBernoulliFun_four_dvd_nonneg`: sign and nonnegativity properties of $\tilde{B}_n(u)$
- `almkvistMeurman_bernoulli_odd_pos`, `almkvistMeurman_bernoulli_even_pos`,
  `almkvistMeurman_bernoulli_four_dvd_nonneg`: positivity and nonnegativity of $M_n(h, k)$
-/

@[expose] public section

namespace Papers.arxiv_2207_11326

/-! ### Monotonicity and Strict Concavity of Signed Bernoulli Polynomials -/

private theorem deriv_signed_bernoulliFun_even (m : ℕ) (u : ℝ) :
    deriv (fun x : ℝ ↦ (-1 : ℝ) ^ m * bernoulliFun (2 * m) x) u =
      ((2 * m : ℕ) : ℝ) * ((-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u) := by
  have hd : HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ m * bernoulliFun (2 * m) x)
      ((-1 : ℝ) ^ m * (((2 * m : ℕ) : ℝ) * bernoulliFun (2 * m - 1) u)) u :=
    (hasDerivAt_bernoulliFun (2 * m) u).const_mul ((-1 : ℝ) ^ m)
  rw [hd.deriv]
  ring

private theorem deriv2_bernoulliFun_two_mul_add_one (m : ℕ) (u : ℝ) :
    deriv (deriv (bernoulliFun (2 * m + 1))) u =
      ((2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * bernoulliFun (2 * m - 1) u) := by
  rw [deriv_bernoulliFun]
  have hd : HasDerivAt (fun x : ℝ ↦ ((2 * m + 1 : ℕ) : ℝ) * bernoulliFun (2 * m) x)
      (((2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * bernoulliFun (2 * m - 1) u)) u :=
    (hasDerivAt_bernoulliFun (2 * m) u).const_mul (((2 * m + 1 : ℕ) : ℝ))
  exact hd.deriv

private theorem deriv_iter_two_signed_bernoulliFun_odd (m : ℕ) (u : ℝ) :
    deriv^[2] (fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) x) u =
      (-1 : ℝ) ^ (m + 1) * deriv (deriv (bernoulliFun (2 * m + 1))) u := by
  change deriv (deriv (fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) x)) u = _
  have h1 : deriv (fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) x) =
      fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * deriv (bernoulliFun (2 * m + 1)) x := by
    ext x
    rw [((hasDerivAt_bernoulliFun (2 * m + 1) x).const_mul ((-1 : ℝ) ^ (m + 1))).deriv,
      (hasDerivAt_bernoulliFun (2 * m + 1) x).deriv]
  have hd1 : deriv (bernoulliFun (2 * m + 1)) =
      fun x : ℝ ↦ ((2 * m + 1 : ℕ) : ℝ) * bernoulliFun (2 * m) x := by
    rw [deriv_bernoulliFun]
    simp
  have hd : HasDerivAt
      (fun x : ℝ ↦ (-1 : ℝ) ^ (m + 1) * (((2 * m + 1 : ℕ) : ℝ) * bernoulliFun (2 * m) x))
      ((-1 : ℝ) ^ (m + 1) *
        (((2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * bernoulliFun (2 * m - 1) u))) u :=
    ((hasDerivAt_bernoulliFun (2 * m) u).const_mul (((2 * m + 1 : ℕ) : ℝ))).const_mul
      ((-1 : ℝ) ^ (m + 1))
  rw [h1, hd1, hd.deriv,
    ((hasDerivAt_bernoulliFun (2 * m) u).const_mul (((2 * m + 1 : ℕ) : ℝ))).deriv]

private theorem signed_bernoulliFun_odd_second_deriv_neg_of_prev {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      0 < (-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (-1 : ℝ) ^ (m + 1) * deriv (deriv (bernoulliFun (2 * m + 1))) u < 0 := by
  rw [deriv2_bernoulliFun_two_mul_add_one]
  have h1 : (0 : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by positivity
  have h2 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have h3 : 0 < (-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u := hprev hu
  have hprod :
      0 < ((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) *
        ((-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u) :=
    mul_pos (mul_pos h1 h2) h3
  have heq :
      (-1 : ℝ) ^ (m + 1) *
        (((2 * m + 1 : ℕ) : ℝ) * (((2 * m : ℕ) : ℝ) * bernoulliFun (2 * m - 1) u)) =
      -(((2 * m + 1 : ℕ) : ℝ) * ((2 * m : ℕ) : ℝ) *
        ((-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u)) := by
    rw [pow_succ]
    ring
  linarith

private theorem strictConcaveOn_signed_bernoulliFun_odd_of_prev {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      0 < (-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2))
      (fun u : ℝ ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) u) := by
  refine strictConcaveOn_of_deriv2_neg (convex_Icc (0 : ℝ) (1 / 2)) ?_ ?_
  · exact (continuous_const.mul (continuous_bernoulliFun (k := 2 * m + 1))).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [deriv_iter_two_signed_bernoulliFun_odd]
    exact signed_bernoulliFun_odd_second_deriv_neg_of_prev hm hprev hu

private theorem signed_bernoulliFun_odd_step {m : ℕ} (hm : 1 ≤ m)
    (hprev : ∀ {u : ℝ}, u ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      0 < (-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) u := by
  set p : ℝ → ℝ := fun x ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) x
  have hp_conc : StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) p :=
    strictConcaveOn_signed_bernoulliFun_odd_of_prev hm hprev
  have hp0 : p 0 = 0 := by
    dsimp [p]
    rw [bernoulliFun_eval_zero,
      bernoulli_eq_zero_of_odd (odd_two_mul_add_one m) (by omega : 1 < 2 * m + 1)]
    simp
  have hp_half : p (1 / 2) = 0 := by
    dsimp [p]
    have hhalf : (1 / 2 : ℝ) = (2 : ℝ)⁻¹ := one_div 2
    rw [hhalf, bernoulliFun_eval_half_eq_zero]
    simp
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hhalf_mem : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨by norm_num, le_rfl⟩
  have hne : (0 : ℝ) ≠ 1 / 2 := by norm_num
  have ha : 0 < 1 - 2 * u := by linarith [hu.2]
  have hb : 0 < 2 * u := by linarith [hu.1]
  have hab : (1 - 2 * u) + 2 * u = 1 := by ring
  have hconv := hp_conc.2 h0_mem hhalf_mem hne ha hb hab
  have harg : (1 - 2 * u) • (0 : ℝ) + (2 * u) • (1 / 2 : ℝ) = u := by
    simp only [smul_eq_mul]
    ring
  have hval : (1 - 2 * u) • p 0 + (2 * u) • p (1 / 2) = 0 := by
    rw [hp0, hp_half]
    simp
  rw [harg, hval] at hconv
  exact hconv

private theorem signed_bernoulliFun_odd_pos_aux (k : ℕ) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (-1 : ℝ) ^ (k + 1) * bernoulliFun (2 * k + 1) u := by
  induction k generalizing u with
  | zero =>
    simp only [zero_add, pow_one, mul_zero, bernoulliFun_one]
    linarith [hu.2]
  | succ k ih =>
    have hprev : ∀ {v : ℝ}, v ∈ Set.Ioo (0 : ℝ) (1 / 2) →
        0 < (-1 : ℝ) ^ (k + 1) * bernoulliFun (2 * (k + 1) - 1) v := by
      intro v hv
      have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hidx]
      exact ih hv
    exact signed_bernoulliFun_odd_step (by omega : 1 ≤ k + 1) hprev hu

/-- For every $m \ge 1$ and $u \in (0, 1/2)$, $(-1)^m B_{2m-1}(u) > 0$. -/
theorem signed_bernoulliFun_odd_pos {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    0 < (-1 : ℝ) ^ m * bernoulliFun (2 * m - 1) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hidx : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [hidx]
  exact signed_bernoulliFun_odd_pos_aux k hu

/-- For every $m \ge 1$, the signed even Bernoulli polynomial $u \mapsto (-1)^m B_{2m}(u)$ is
strictly increasing on $[0, 1/2]$. -/
theorem strictMonoOn_signed_bernoulliFun_even {m : ℕ} (hm : 1 ≤ m) :
    StrictMonoOn (fun u : ℝ ↦ (-1 : ℝ) ^ m * bernoulliFun (2 * m) u)
      (Set.Icc (0 : ℝ) (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc (0 : ℝ) (1 / 2)) ?_ ?_
  · exact (continuous_const.mul (continuous_bernoulliFun (k := 2 * m))).continuousOn
  · intro u hu
    rw [interior_Icc] at hu
    rw [deriv_signed_bernoulliFun_even]
    have h1 : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    exact mul_pos h1 (signed_bernoulliFun_odd_pos hm hu)

/-- For every $m \ge 1$, the signed even Bernoulli polynomial $u \mapsto (-1)^m B_{2m}(u)$ is
monotone increasing on $[0, 1/2]$. -/
theorem monotoneOn_signed_bernoulliFun_even {m : ℕ} (hm : 1 ≤ m) :
    MonotoneOn (fun u : ℝ ↦ (-1 : ℝ) ^ m * bernoulliFun (2 * m) u)
      (Set.Icc (0 : ℝ) (1 / 2)) :=
  (strictMonoOn_signed_bernoulliFun_even hm).monotoneOn

/-- For every $m \ge 1$ and $u \in (0, 1/2)$, $(-1)^{m+1} B_{2m+1}''(u) < 0$. -/
theorem signed_bernoulliFun_odd_second_deriv_neg {m : ℕ} (hm : 1 ≤ m) {u : ℝ}
    (hu : u ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    (-1 : ℝ) ^ (m + 1) * deriv (deriv (bernoulliFun (2 * m + 1))) u < 0 :=
  signed_bernoulliFun_odd_second_deriv_neg_of_prev hm
    (fun hv ↦ signed_bernoulliFun_odd_pos hm hv) hu

/-- For every $m \ge 1$, the signed odd Bernoulli polynomial $u \mapsto (-1)^{m+1} B_{2m+1}(u)$
is strictly concave on $[0, 1/2]$. -/
theorem strictConcaveOn_signed_bernoulliFun_odd {m : ℕ} (hm : 1 ≤ m) :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2))
      (fun u : ℝ ↦ (-1 : ℝ) ^ (m + 1) * bernoulliFun (2 * m + 1) u) :=
  strictConcaveOn_signed_bernoulliFun_odd_of_prev hm
    (fun hv ↦ signed_bernoulliFun_odd_pos hm hv)

/-! ### Shifted Bernoulli Polynomials $\tilde{B}_n(u) = B_n(u) - B_n$ -/

/-- The shifted real Bernoulli polynomial function $\tilde{B}_n(u) = B_n(u) - B_n$. -/
noncomputable def shiftedBernoulliFun (n : ℕ) (u : ℝ) : ℝ :=
  bernoulliFun n u - bernoulli n

theorem shiftedBernoulliFun_def :
    shiftedBernoulliFun = fun n u ↦ bernoulliFun n u - bernoulli n :=
  rfl

@[simp, grind =]
theorem shiftedBernoulliFun_apply (n : ℕ) (u : ℝ) :
    shiftedBernoulliFun n u = bernoulliFun n u - bernoulli n :=
  rfl

/-- The shifted rational Bernoulli polynomial evaluation
$\tilde{B}_n(u) = B_n(u) - B_n$ at $u \in \mathbb{Q}$. -/
noncomputable def shiftedBernoulliRat (n : ℕ) (u : ℚ) : ℚ :=
  (Polynomial.bernoulli n).eval u - bernoulli n

theorem shiftedBernoulliRat_def :
    shiftedBernoulliRat = fun n u ↦ (Polynomial.bernoulli n).eval u - bernoulli n :=
  rfl

@[simp, grind =]
theorem shiftedBernoulliRat_apply (n : ℕ) (u : ℚ) :
    shiftedBernoulliRat n u = (Polynomial.bernoulli n).eval u - bernoulli n :=
  rfl

/-- Evaluating `shiftedBernoulliFun` at a rational point agrees with `shiftedBernoulliRat`. -/
theorem shiftedBernoulliFun_ratCast (n : ℕ) (u : ℚ) :
    shiftedBernoulliFun n (u : ℝ) = (shiftedBernoulliRat n u : ℝ) := by
  simp only [shiftedBernoulliFun_apply, shiftedBernoulliRat_apply,
    TauCeti.bernoulliFun_ratCast, Rat.cast_sub]

theorem shiftedBernoulliFun_zero (u : ℝ) : shiftedBernoulliFun 0 u = 0 := by
  simp [shiftedBernoulliFun_apply]

theorem shiftedBernoulliFun_eval_zero (n : ℕ) : shiftedBernoulliFun n 0 = 0 := by
  simp [shiftedBernoulliFun_apply, bernoulliFun_eval_zero]

theorem shiftedBernoulliFun_of_odd {n : ℕ} (hodd : Odd n) (hn : 1 < n) (u : ℝ) :
    shiftedBernoulliFun n u = bernoulliFun n u := by
  simp [shiftedBernoulliFun_apply, bernoulli_eq_zero_of_odd hodd hn]

theorem shiftedBernoulliFun_eval_one_sub {n : ℕ} (hn : n ≠ 1) (u : ℝ) :
    shiftedBernoulliFun n (1 - u) = (-1 : ℝ) ^ n * shiftedBernoulliFun n u := by
  rcases Nat.even_or_odd n with heven | hodd
  · simp [shiftedBernoulliFun_apply, bernoulliFun_eval_one_sub, heven.neg_one_pow]
  · have hgt : 1 < n := by
      have hge : 1 ≤ n := Odd.pos hodd
      omega
    rw [shiftedBernoulliFun_of_odd hodd hgt, shiftedBernoulliFun_of_odd hodd hgt,
      bernoulliFun_eval_one_sub]

theorem shiftedBernoulliFun_eval_one_sub_of_even {n : ℕ} (heven : Even n) (u : ℝ) :
    shiftedBernoulliFun n (1 - u) = shiftedBernoulliFun n u := by
  simp [shiftedBernoulliFun_apply, bernoulliFun_eval_one_sub, heven.neg_one_pow]

theorem shiftedBernoulliFun_add_one (n : ℕ) (u : ℝ) :
    shiftedBernoulliFun n (u + 1) = shiftedBernoulliFun n u + (n : ℝ) * u ^ (n - 1) := by
  simp only [shiftedBernoulliFun_apply, bernoulliFun_add_one]
  ring

private theorem ceil_two_mul_div_two (m : ℕ) :
    Nat.ceil (((2 * m : ℕ) : ℚ) / 2) = m := by
  have h : (((2 * m : ℕ) : ℚ) / 2) = (m : ℚ) := by
    push_cast
    ring
  rw [h, Nat.ceil_natCast]

private theorem ceil_two_mul_sub_one_div_two {m : ℕ} (hm : 1 ≤ m) :
    Nat.ceil (((2 * m - 1 : ℕ) : ℚ) / 2) = m := by
  rw [Nat.ceil_eq_iff (by omega : m ≠ 0)]
  have hcast : ((2 * m - 1 : ℕ) : ℚ) = 2 * (m : ℚ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    ring
  have hsub : ((m - 1 : ℕ) : ℚ) = (m : ℚ) - 1 := by
    rw [Nat.cast_sub hm]
    simp
  rw [hcast, hsub]
  constructor <;> linarith

/-- For odd $n > 1$ and $0 < u < 1/2$, $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$. -/
theorem shiftedBernoulliFun_odd_pos {n : ℕ} (hodd : Odd n) (hn : 1 < n) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    0 < (-1 : ℝ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliFun n u := by
  obtain ⟨k, rfl⟩ := hodd
  have hk : 1 ≤ k := by omega
  set m : ℕ := k + 1
  have hm : 1 ≤ m := by omega
  have h2m : 2 * k + 1 = 2 * m - 1 := by omega
  rw [shiftedBernoulliFun_of_odd ⟨k, rfl⟩ hn, h2m, ceil_two_mul_sub_one_div_two hm]
  exact signed_bernoulliFun_odd_pos hm ⟨hu0, hu1⟩

/-- For even $n > 0$ and $0 < u < 1$, $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$. -/
theorem shiftedBernoulliFun_even_pos {n : ℕ} (heven : Even n) (hn : 0 < n) {u : ℝ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (-1 : ℝ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliFun n u := by
  obtain ⟨m, rfl⟩ := heven
  have hm : 1 ≤ m := by omega
  have h2m : m + m = 2 * m := by ring
  rw [h2m, ceil_two_mul_div_two]
  have hmono := strictMonoOn_signed_bernoulliFun_even hm
  have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  by_cases hu_half : u ≤ 1 / 2
  · have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hu0.le, hu_half⟩
    have hlt := hmono h0_mem hu_mem hu0
    dsimp only at hlt
    rw [bernoulliFun_eval_zero] at hlt
    have hmul :
        (-1 : ℝ) ^ m * shiftedBernoulliFun (2 * m) u =
          (-1 : ℝ) ^ m * bernoulliFun (2 * m) u - (-1 : ℝ) ^ m * (bernoulli (2 * m) : ℝ) := by
      simp [shiftedBernoulliFun_apply, mul_sub]
    linarith
  · push Not at hu_half
    have hv0 : 0 < 1 - u := by linarith
    have hv_half : 1 - u ≤ 1 / 2 := by linarith
    have hv_mem : 1 - u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨hv0.le, hv_half⟩
    have hlt := hmono h0_mem hv_mem hv0
    dsimp only at hlt
    rw [bernoulliFun_eval_zero] at hlt
    have hsymm :
        shiftedBernoulliFun (2 * m) u = shiftedBernoulliFun (2 * m) (1 - u) :=
      (shiftedBernoulliFun_eval_one_sub_of_even ⟨m, h2m.symm⟩ u).symm
    rw [hsymm]
    have hmul :
        (-1 : ℝ) ^ m * shiftedBernoulliFun (2 * m) (1 - u) =
          (-1 : ℝ) ^ m * bernoulliFun (2 * m) (1 - u) -
            (-1 : ℝ) ^ m * (bernoulli (2 * m) : ℝ) := by
      simp [shiftedBernoulliFun_apply, mul_sub]
    linarith

/-- For every even $n$ and $u \in [0, 1]$, $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) \ge 0$. -/
theorem shiftedBernoulliFun_even_nonneg {n : ℕ} (heven : Even n) {u : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    0 ≤ (-1 : ℝ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliFun n u := by
  rcases eq_or_lt_of_le hu0 with rfl | hu0'
  · rw [shiftedBernoulliFun_eval_zero, mul_zero]
  · rcases eq_or_lt_of_le hu1 with rfl | hu1'
    · have h1 : (1 : ℝ) = 1 - 0 := by ring
      rw [h1, shiftedBernoulliFun_eval_one_sub_of_even heven 0, shiftedBernoulliFun_eval_zero,
        mul_zero]
    · by_cases hn : n = 0
      · subst hn
        simp
      · exact (shiftedBernoulliFun_even_pos heven (Nat.pos_of_ne_zero hn) hu0' hu1').le

private theorem shiftedBernoulliFun_four_mul_add_natCast_nonneg (m : ℕ) {v : ℝ}
    (hv : 0 ≤ v) (k : ℕ) :
    shiftedBernoulliFun (4 * m) v ≤ shiftedBernoulliFun (4 * m) (v + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : v + ((k + 1 : ℕ) : ℝ) = (v + (k : ℝ)) + 1 := by
      push_cast
      ring
    rw [hstep, shiftedBernoulliFun_add_one]
    have hnonneg : 0 ≤ ((4 * m : ℕ) : ℝ) * (v + (k : ℝ)) ^ (4 * m - 1) := by
      positivity
    linarith

private theorem shiftedBernoulliFun_four_mul_nonneg_of_nonneg (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ shiftedBernoulliFun (4 * m) u := by
  have heven : Even (4 * m) := ⟨2 * m, by ring⟩
  have hceil : Nat.ceil (((4 * m : ℕ) : ℚ) / 2) = 2 * m := by
    have h4 : 4 * m = 2 * (2 * m) := by ring
    rw [h4, ceil_two_mul_div_two]
  have hunit : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 → 0 ≤ shiftedBernoulliFun (4 * m) v := by
    intro v hv0 hv1
    have h0 := shiftedBernoulliFun_even_nonneg heven hv0 hv1
    rw [hceil, pow_mul, neg_one_sq, one_pow, one_mul] at h0
    exact h0
  set k : ℕ := ⌊u⌋.toNat
  have hk_eq : (k : ℤ) = ⌊u⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hu)
  have hk_le : (k : ℝ) ≤ u := by
    have h := Int.floor_le u
    exact_mod_cast (hk_eq ▸ h)
  have hu_lt : u < (k : ℝ) + 1 := by
    have h := Int.lt_floor_add_one u
    exact_mod_cast (hk_eq ▸ h)
  set v : ℝ := u - (k : ℝ)
  have hv0 : 0 ≤ v := sub_nonneg.mpr hk_le
  have hv1 : v ≤ 1 := by linarith
  have hu_eq : u = v + (k : ℝ) := by
    dsimp [v]
    ring
  rw [hu_eq]
  exact (hunit hv0 hv1).trans (shiftedBernoulliFun_four_mul_add_natCast_nonneg m hv0 k)

/-- If $4 \mid n$, then $\tilde{B}_n(u) \ge 0$ for all $u \in \mathbb{R}$. -/
theorem shiftedBernoulliFun_four_dvd_nonneg {n : ℕ} (hn : 4 ∣ n) (u : ℝ) :
    0 ≤ shiftedBernoulliFun n u := by
  obtain ⟨m, rfl⟩ := hn
  by_cases hu : 0 ≤ u
  · exact shiftedBernoulliFun_four_mul_nonneg_of_nonneg m hu
  · push Not at hu
    have heven : Even (4 * m) := ⟨2 * m, by ring⟩
    rw [← shiftedBernoulliFun_eval_one_sub_of_even heven u]
    exact shiftedBernoulliFun_four_mul_nonneg_of_nonneg m (by linarith)

/-! ### Rational Shifted Bernoulli Polynomials and Almkvist--Meurman Numbers -/

/-- Rational version of `shiftedBernoulliFun_odd_pos`: for odd $n > 1$ and $u \in \mathbb{Q}$ with
$0 < u < 1/2$, $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$. -/
theorem shiftedBernoulliRat_odd_pos {n : ℕ} (hodd : Odd n) (hn : 1 < n) {u : ℚ}
    (hu0 : 0 < u) (hu1 : u < 1 / 2) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliRat n u := by
  have hu0' : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu0
  have hu1' : (u : ℝ) < 1 / 2 := by
    have h : (u : ℝ) < ((1 / 2 : ℚ) : ℝ) := Rat.cast_lt.mpr hu1
    norm_num at h
    exact h
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [← shiftedBernoulliFun_ratCast]
  exact shiftedBernoulliFun_odd_pos hodd hn hu0' hu1'

/-- Rational version of `shiftedBernoulliFun_even_pos`: for even $n > 0$ and $u \in \mathbb{Q}$ with
$0 < u < 1$, $(-1)^{\lceil n/2 \rceil} \tilde{B}_n(u) > 0$. -/
theorem shiftedBernoulliRat_even_pos {n : ℕ} (heven : Even n) (hn : 0 < n) {u : ℚ}
    (hu0 : 0 < u) (hu1 : u < 1) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliRat n u := by
  have hu0' : (0 : ℝ) < (u : ℝ) := Rat.cast_pos.mpr hu0
  have hu1' : (u : ℝ) < 1 := by
    have h : (u : ℝ) < ((1 : ℚ) : ℝ) := Rat.cast_lt.mpr hu1
    simpa using h
  rw [← Rat.cast_lt (K := ℝ)]
  push_cast
  rw [← shiftedBernoulliFun_ratCast]
  exact shiftedBernoulliFun_even_pos heven hn hu0' hu1'

/-- Rational version of `shiftedBernoulliFun_four_dvd_nonneg`: if $4 \mid n$, then
$\tilde{B}_n(u) \ge 0$ for all $u \in \mathbb{Q}$. -/
theorem shiftedBernoulliRat_four_dvd_nonneg {n : ℕ} (hn : 4 ∣ n) (u : ℚ) :
    0 ≤ shiftedBernoulliRat n u := by
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  rw [← shiftedBernoulliFun_ratCast]
  exact shiftedBernoulliFun_four_dvd_nonneg hn (u : ℝ)

/-- Positivity of $(-1)^{\lceil n/2 \rceil} M_n(h, k)$ for odd $n > 1$ and integers $h, k$ with
$k > 0$ and $0 < h < k/2$. -/
theorem almkvistMeurman_bernoulli_odd_pos {n : ℕ} {h k : ℤ} (hk : 0 < k)
    (hodd : Odd n) (hn : 1 < n) (hh0 : 0 < h) (hhk : (h : ℚ) < (k : ℚ) / 2) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) *
      ((k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  have hu0 : (0 : ℚ) < (h : ℚ) / (k : ℚ) := div_pos (Int.cast_pos.mpr hh0) hk_pos
  have hu1 : (h : ℚ) / (k : ℚ) < 1 / 2 := by
    rw [div_lt_div_iff₀ hk_pos (by norm_num : (0 : ℚ) < 2)]
    linarith
  have hshift := shiftedBernoulliRat_odd_pos hodd hn hu0 hu1
  have hfactor :
      (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) *
        ((k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n)) =
      (k : ℚ) ^ n *
        ((-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliRat n ((h : ℚ) / (k : ℚ))) := by
    simp only [shiftedBernoulliRat_apply]
    ring
  rw [hfactor]
  exact mul_pos (pow_pos hk_pos n) hshift

/-- Positivity of $(-1)^{\lceil n/2 \rceil} M_n(h, k)$ for even $n > 0$ and integers $h, k$ with
$k > 0$ and $0 < h < k$. -/
theorem almkvistMeurman_bernoulli_even_pos {n : ℕ} {h k : ℤ} (hk : 0 < k)
    (heven : Even n) (hn : 0 < n) (hh0 : 0 < h) (hhk : h < k) :
    0 < (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) *
      ((k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n)) := by
  have hk_pos : (0 : ℚ) < (k : ℚ) := Int.cast_pos.mpr hk
  have hu0 : (0 : ℚ) < (h : ℚ) / (k : ℚ) := div_pos (Int.cast_pos.mpr hh0) hk_pos
  have hu1 : (h : ℚ) / (k : ℚ) < 1 := by
    rw [div_lt_one hk_pos]
    exact Int.cast_lt.mpr hhk
  have hshift := shiftedBernoulliRat_even_pos heven hn hu0 hu1
  have hfactor :
      (-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) *
        ((k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n)) =
      (k : ℚ) ^ n *
        ((-1 : ℚ) ^ Nat.ceil ((n : ℚ) / 2) * shiftedBernoulliRat n ((h : ℚ) / (k : ℚ))) := by
    simp only [shiftedBernoulliRat_apply]
    ring
  rw [hfactor]
  exact mul_pos (pow_pos hk_pos n) hshift

/-- Nonnegativity of $M_n(h, k)$ for every $n$ divisible by $4$, every integer $k > 0$,
and every integer $h$. -/
theorem almkvistMeurman_bernoulli_four_dvd_nonneg {n : ℕ} {h k : ℤ} (hk : 0 < k)
    (hn : 4 ∣ n) :
    0 ≤ (k : ℚ) ^ n * ((Polynomial.bernoulli n).eval ((h : ℚ) / k) - bernoulli n) := by
  have hk_nonneg : (0 : ℚ) ≤ (k : ℚ) := by positivity
  exact mul_nonneg (pow_nonneg hk_nonneg n)
    (shiftedBernoulliRat_four_dvd_nonneg hn ((h : ℚ) / (k : ℚ)))

end Papers.arxiv_2207_11326

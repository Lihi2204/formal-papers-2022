module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pagdame Tiebekabe, Serge Adonsou, "On
   Pillai's problem involving two linear recurrent sequences : Padovan and Fibonacci",
   arXiv:2207.11331, https://arxiv.org/abs/2207.11331v1, DOI:
   https://doi.org/10.26637/mjm1003/003. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic

/-!
# Auxiliary Properties of the Padovan and Fibonacci Sequences

This module formalizes the recurrence definitions, Cardano root formulas, Binet representations,
minimal-polynomial identities, numerical enclosures, and exponential growth bounds for the Padovan
and Fibonacci sequences under standard Lean axioms, establishing the auxiliary results for
`arXiv:2207.11331v1`.

## Main declarations

* `Papers.arxiv_2207_11331.padovan`: the Padovan sequence $\mathcal{P}_k$ defined by
  $\mathcal{P}_0 = \mathcal{P}_1 = \mathcal{P}_2 = 1$ and
  $\mathcal{P}_{k+3} = \mathcal{P}_{k+1} + \mathcal{P}_k$.
* `Papers.arxiv_2207_11331.padovan_initial_values`,
  `Papers.arxiv_2207_11331.fib_initial_values`: explicit initial terms of $\mathcal{P}_k$ and
  $F_k$.
* `Papers.arxiv_2207_11331.padovan_strictMonoOn`,
  `Papers.arxiv_2207_11331.padovan_sub_ge_padovan_sub_five`,
  `Papers.arxiv_2207_11331.fib_strictMonoOn`,
  `Papers.arxiv_2207_11331.fib_sub_ge_fib_sub_two`: strict monotonicity and gap lower bounds for
  Padovan and Fibonacci differences.
* `Papers.arxiv_2207_11331.padovanR1`, `Papers.arxiv_2207_11331.padovanR2`,
  `Papers.arxiv_2207_11331.padovanAlpha`, `Papers.arxiv_2207_11331.padovanBeta`,
  `Papers.arxiv_2207_11331.padovanGamma`: Cardano radicals $r_1, r_2$ and characteristic roots
  $\alpha, \beta, \gamma = \overline{\beta}$ of $X^3 - X - 1$.
* `Papers.arxiv_2207_11331.padovanCoeffA`, `Papers.arxiv_2207_11331.padovanCoeffB`,
  `Papers.arxiv_2207_11331.padovanCoeffC`: Binet coefficients $a, b, c$ together with their
  Lagrange product formulas (`padovanCoeffA_lagrange`, `padovanCoeffB_lagrange`,
  `padovanCoeffC_lagrange`), cubic relation `padovanCoeffA_cubic`, and sextic relation
  `sqrt5_mul_padovanCoeffA_sextic`.
* `Papers.arxiv_2207_11331.padovan_binet`, `Papers.arxiv_2207_11331.fib_binet`: Binet formulas
  for $\mathcal{P}_k$ and $F_k$.
* `Papers.arxiv_2207_11331.padovanAlpha_bounds`,
  `Papers.arxiv_2207_11331.norm_padovanBeta_bounds`,
  `Papers.arxiv_2207_11331.padovanCoeffA_bounds`,
  `Papers.arxiv_2207_11331.norm_padovanCoeffB_bounds`: numerical enclosures for $\alpha$,
  $|\beta| = |\gamma| = \alpha^{-1/2}$, $a$, and $|b| = |c|$.
* `Papers.arxiv_2207_11331.padovan_exp_bounds`, `Papers.arxiv_2207_11331.fib_exp_bounds`:
  two-sided exponential bounds $\alpha^{k-2} \le \mathcal{P}_k \le \alpha^{k-1}$ ($k \ge 4$) and
  $\delta^{k-2} \le F_k \le \delta^{k-1}$ ($k \ge 1$).

## Source correspondence

* Section 1 (`ppsec1`, lines 93–108): `padovan`, `padovan_initial_values`, `fib_initial_values`,
  `padovan_pos`, `padovan_mono`, `padovan_strictMonoOn`, `padovan_add_five`,
  `padovan_sub_ge_padovan_sub_five`, `fib_strictMonoOn`, `fib_sub_ge_fib_sub_two`.
* Section 2.1 (`ppsec2`, lines 137–161) and Section 3.1 (lines 284, 349): `padovanR1`, `padovanR2`,
  `padovanR1_radicand_pos`, `padovanR2_radicand_pos`, `padovanAlpha`, `padovanBeta`, `padovanGamma`,
  `\eqref{ppeq:Binet_Padovan}` (`padovan_binet`), `\eqref{ppeq:Formula_a_b_c}` (`padovanCoeffA`,
  `padovanCoeffB`, `padovanCoeffC`, `padovanCoeffA_lagrange`, `padovanCoeffB_lagrange`,
  `padovanCoeffC_lagrange`, `padovanCoeffC_eq_conj`), `padovanCoeffA_cubic`,
  `sqrt5_mul_padovanCoeffA_sextic`.
* Section 2.1 (`ppsec2`, lines 162–186): `\eqref{ppeq:Numericle_alpha_beta_a_b}`
  (`padovanAlpha_bounds`, `norm_padovanBeta_eq_norm_padovanGamma`, `norm_padovanBeta_eq_rpow`,
  `norm_padovanBeta_bounds`, `padovanCoeffA_bounds`, `norm_padovanCoeffB_eq_norm_padovanCoeffC`,
  `norm_padovanCoeffB_bounds`), `\eqref{ppeq:estimate_Padovan}` (`padovan_pow_bounds`,
  `padovan_exp_bounds`), `\eqref{ppeq:Binet-Fibonacci}` (`fib_binet`), and
  `\eqref{ppeq:enca-Fibonacci}` (`fib_exp_bounds`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2207_11331

/-! ## 1. Padovan and Fibonacci Recurrence Properties -/

/-- The Padovan sequence $\mathcal{P}_k$, defined by $\mathcal{P}_0 = \mathcal{P}_1 =
\mathcal{P}_2 = 1$ and $\mathcal{P}_{k+3} = \mathcal{P}_{k+1} + \mathcal{P}_k$ for $k \ge 0$. -/
@[expose]
def padovan : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | 2 => 1
  | k + 3 => padovan (k + 1) + padovan k

/-- Explicit match characterization of `padovan`. -/
theorem padovan_def (k : ℕ) :
    padovan k =
      match k with
      | 0 => 1
      | 1 => 1
      | 2 => 1
      | m + 3 => padovan (m + 1) + padovan m := by
  rcases k with _ | _ | _ | m <;> rfl

@[simp, grind =]
theorem padovan_zero : padovan 0 = 1 := by rfl

@[simp, grind =]
theorem padovan_one : padovan 1 = 1 := by rfl

@[simp, grind =]
theorem padovan_two : padovan 2 = 1 := by rfl

@[simp, grind =]
theorem padovan_add_three (k : ℕ) : padovan (k + 3) = padovan (k + 1) + padovan k := by rfl

/-- The first 22 Padovan numbers $\mathcal{P}_0, \dots, \mathcal{P}_{21}$. -/
theorem padovan_initial_values :
    List.map padovan (List.range 22) =
      [1, 1, 1, 2, 2, 3, 4, 5, 7, 9, 12, 16, 21, 28, 37, 49, 65, 86, 114, 151, 200, 265] := by
  decide

/-- The first 17 Fibonacci numbers $F_0, \dots, F_{16}$. -/
theorem fib_initial_values :
    List.map Nat.fib (List.range 17) =
      [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987] := by
  decide

/-- Every Padovan number is strictly positive. -/
theorem padovan_pos (k : ℕ) : 0 < padovan k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 | 1 | 2 => decide
    | m + 3 =>
      have hm : 0 < padovan m := ih m (by omega)
      simp only [padovan_add_three]
      omega

/-- Five-step recurrence identity $\mathcal{P}_{k+5} = \mathcal{P}_{k+4} + \mathcal{P}_k$. -/
theorem padovan_add_five (k : ℕ) : padovan (k + 5) = padovan (k + 4) + padovan k := by
  calc
    padovan (k + 5) = padovan ((k + 2) + 3) := by ring_nf
    _ = padovan (k + 3) + padovan (k + 2) := padovan_add_three (k + 2)
    _ = (padovan (k + 1) + padovan k) + padovan (k + 2) := by rw [padovan_add_three]
    _ = (padovan (k + 2) + padovan (k + 1)) + padovan k := by omega
    _ = padovan ((k + 1) + 3) + padovan k := by rw [← padovan_add_three (k + 1)]
    _ = padovan (k + 4) + padovan k := by ring_nf

/-- The Padovan sequence is monotone nondecreasing on $\mathbb{N}$. -/
theorem padovan_mono : Monotone padovan := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  match k with
  | 0 | 1 | 2 | 3 => decide
  | m + 4 =>
    change padovan (m + 4) ≤ padovan (m + 5)
    have h5 := padovan_add_five m
    omega

/-- The Padovan sequence is strictly increasing for indices $k \ge 4$. -/
theorem padovan_strictMonoOn : StrictMonoOn padovan (Set.Ici 4) := by
  intro a ha b hb hab
  have hstep : ∀ k ≥ 4, padovan k < padovan (k + 1) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    change padovan (m + 4) < padovan (m + 5)
    have hm := padovan_pos m
    have h5 := padovan_add_five m
    omega
  induction b with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hstep a ha
    · exact lt_trans (ih (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha])) hlt)
        (hstep n (by linarith [Set.mem_Ici.mp ha]))

/-- For $m \ge 5$ and $m_1 < m$, the difference $\mathcal{P}_m - \mathcal{P}_{m_1}$ is at least
$\mathcal{P}_{m-5}$. -/
theorem padovan_sub_ge_padovan_sub_five {m m₁ : ℕ} (hm : 5 ≤ m) (hlt : m₁ < m) :
    padovan (m - 5) ≤ padovan m - padovan m₁ := by
  have hle : padovan m₁ ≤ padovan (m - 1) := padovan_mono (by omega)
  have h5 := padovan_add_five (m - 5)
  rw [show (m - 5) + 5 = m by omega, show (m - 5) + 4 = m - 1 by omega] at h5
  omega

/-- The Fibonacci sequence is strictly increasing for indices $k \ge 2$. -/
theorem fib_strictMonoOn : StrictMonoOn Nat.fib (Set.Ici 2) := by
  intro a ha b hb hab
  have hstep : ∀ k ≥ 2, Nat.fib k < Nat.fib (k + 1) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    change Nat.fib (m + 1) < Nat.fib (m + 2)
    have hm : 0 < Nat.fib m := Nat.fib_pos.mpr (by omega)
    have hrec : Nat.fib (m + 2) = Nat.fib m + Nat.fib (m + 1) := Nat.fib_add_two
    omega
  induction b with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | hlt
    · exact hstep a ha
    · exact lt_trans (ih (Set.mem_Ici.mpr (by linarith [Set.mem_Ici.mp ha])) hlt)
        (hstep n (by linarith [Set.mem_Ici.mp ha]))

/-- For $n \ge 2$ and $n_1 < n$, the difference $F_n - F_{n_1}$ is at least $F_{n-2}$. -/
theorem fib_sub_ge_fib_sub_two {n n₁ : ℕ} (hn : 2 ≤ n) (hlt : n₁ < n) :
    Nat.fib (n - 2) ≤ Nat.fib n - Nat.fib n₁ := by
  have hle : Nat.fib n₁ ≤ Nat.fib (n - 1) := Nat.fib_mono (by omega)
  have hrec : Nat.fib ((n - 2) + 2) = Nat.fib (n - 2) + Nat.fib ((n - 2) + 1) := Nat.fib_add_two
  rw [show (n - 2) + 2 = n by omega, show (n - 2) + 1 = n - 1 by omega] at hrec
  omega

/-! ## 2. Cardano Radicals and Characteristic Roots of the Padovan Sequence -/

/-- First Cardano radical $r_1 = \sqrt[3]{108 + 12\sqrt{69}}$ for $X^3 - X - 1 = 0$. -/
noncomputable def padovanR1 : ℝ :=
  (108 + 12 * Real.sqrt 69) ^ ((1 : ℝ) / 3)

/-- Second Cardano radical $r_2 = \sqrt[3]{108 - 12\sqrt{69}}$ for $X^3 - X - 1 = 0$. -/
noncomputable def padovanR2 : ℝ :=
  (108 - 12 * Real.sqrt 69) ^ ((1 : ℝ) / 3)

/-- Dominant real characteristic root $\alpha = (r_1 + r_2) / 6$ of $X^3 - X - 1 = 0$. -/
noncomputable def padovanAlpha : ℝ :=
  (padovanR1 + padovanR2) / 6

/-- Complex characteristic root $\beta = (-r_1 - r_2 + i\sqrt{3}(r_1 - r_2)) / 12$ of
$X^3 - X - 1 = 0$. -/
noncomputable def padovanBeta : ℂ :=
  (-(padovanR1 : ℂ) - padovanR2 + Complex.I * Real.sqrt 3 * (padovanR1 - padovanR2)) / 12

/-- Conjugate complex characteristic root $\gamma = \overline{\beta}$ of $X^3 - X - 1 = 0$. -/
noncomputable def padovanGamma : ℂ :=
  starRingEnd ℂ padovanBeta

theorem padovanR1_def : padovanR1 = (108 + 12 * Real.sqrt 69) ^ ((1 : ℝ) / 3) := by rfl

theorem padovanR2_def : padovanR2 = (108 - 12 * Real.sqrt 69) ^ ((1 : ℝ) / 3) := by rfl

theorem padovanAlpha_def : padovanAlpha = (padovanR1 + padovanR2) / 6 := by rfl

theorem padovanBeta_def :
    padovanBeta =
      (-(padovanR1 : ℂ) - padovanR2 + Complex.I * Real.sqrt 3 * (padovanR1 - padovanR2)) / 12 := by
  rfl

theorem padovanGamma_def : padovanGamma = starRingEnd ℂ padovanBeta := by rfl

/-- The radicand $108 + 12\sqrt{69}$ of $r_1$ is strictly positive. -/
theorem padovanR1_radicand_pos : 0 < 108 + 12 * Real.sqrt 69 := by positivity

/-- The radicand $108 - 12\sqrt{69}$ of $r_2$ is strictly positive. -/
theorem padovanR2_radicand_pos : 0 < 108 - 12 * Real.sqrt 69 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 69), Real.sqrt_nonneg 69]

/-- The Cardano radical $r_1$ is strictly positive. -/
theorem padovanR1_pos : 0 < padovanR1 := Real.rpow_pos_of_pos padovanR1_radicand_pos _

/-- The Cardano radical $r_2$ is strictly positive. -/
theorem padovanR2_pos : 0 < padovanR2 := Real.rpow_pos_of_pos padovanR2_radicand_pos _

/-- Strict ordering $r_2 < r_1$ between the two real Cardano radicals. -/
theorem padovanR2_lt_padovanR1 : padovanR2 < padovanR1 := by
  have hs : 0 < Real.sqrt 69 := Real.sqrt_pos.mpr (by norm_num)
  exact Real.rpow_lt_rpow padovanR2_radicand_pos.le (by linarith) (by norm_num)

/-- Cube identity $r_1^3 = 108 + 12\sqrt{69}$. -/
theorem padovanR1_pow_three : padovanR1 ^ 3 = 108 + 12 * Real.sqrt 69 := by
  rw [padovanR1_def, ← Real.rpow_natCast, ← Real.rpow_mul padovanR1_radicand_pos.le]; norm_num

/-- Cube identity $r_2^3 = 108 - 12\sqrt{69}$. -/
theorem padovanR2_pow_three : padovanR2 ^ 3 = 108 - 12 * Real.sqrt 69 := by
  rw [padovanR2_def, ← Real.rpow_natCast, ← Real.rpow_mul padovanR2_radicand_pos.le]; norm_num

/-- Product identity $r_1 r_2 = 12$ for the Cardano radicals. -/
theorem padovanR1_mul_padovanR2 : padovanR1 * padovanR2 = 12 := by
  have hsq : Real.sqrt 69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
  have hcube : (padovanR1 * padovanR2) ^ 3 = 1728 := by
    calc
      (padovanR1 * padovanR2) ^ 3 = padovanR1 ^ 3 * padovanR2 ^ 3 := by ring
      _ = (108 + 12 * Real.sqrt 69) * (108 - 12 * Real.sqrt 69) := by
        rw [padovanR1_pow_three, padovanR2_pow_three]
      _ = 1728 := by linear_combination -144 * hsq
  have hfac : (padovanR1 * padovanR2 - 12) * ((padovanR1 * padovanR2 + 6) ^ 2 + 108) = 0 := by
    linear_combination hcube
  nlinarith [sq_nonneg (padovanR1 * padovanR2 + 6)]

/-- The real Padovan root $\alpha$ is strictly positive. -/
theorem padovanAlpha_pos : 0 < padovanAlpha := by
  rw [padovanAlpha_def]; linarith [padovanR1_pos, padovanR2_pos]

/-- The real Padovan root $\alpha$ is nonzero. -/
theorem padovanAlpha_ne_zero : padovanAlpha ≠ 0 := padovanAlpha_pos.ne'

/-- Explicit formula for $\gamma = (-r_1 - r_2 - i\sqrt{3}(r_1 - r_2)) / 12$. -/
theorem padovanGamma_eq :
    padovanGamma =
      (-(padovanR1 : ℂ) - padovanR2 - Complex.I * Real.sqrt 3 * (padovanR1 - padovanR2)) / 12 := by
  simp only [padovanGamma_def, padovanBeta_def, map_div₀, map_add, map_sub, map_neg, map_mul,
    Complex.conj_ofReal, Complex.conj_I, map_ofNat]
  ring

/-- The real root $\alpha$ satisfies $\alpha^3 = \alpha + 1$. -/
theorem padovanAlpha_pow_three : padovanAlpha ^ 3 = padovanAlpha + 1 := by
  have hsum : padovanR1 ^ 3 + padovanR2 ^ 3 = 216 := by
    linarith [padovanR1_pow_three, padovanR2_pow_three]
  rw [padovanAlpha_def]
  linear_combination (1 / 216 : ℝ) * hsum + ((padovanR1 + padovanR2) / 72) * padovanR1_mul_padovanR2

/-- Characteristic equation $\alpha^3 - \alpha - 1 = 0$ for $\alpha$. -/
theorem padovanAlpha_char_eq : padovanAlpha ^ 3 - padovanAlpha - 1 = 0 := by
  linarith [padovanAlpha_pow_three]

/-- The complex root $\beta$ satisfies $\beta^3 = \beta + 1$. -/
theorem padovanBeta_pow_three : padovanBeta ^ 3 = padovanBeta + 1 := by
  have hsum : (padovanR1 : ℂ) ^ 3 + (padovanR2 : ℂ) ^ 3 = 216 := by
    exact_mod_cast (by linarith [padovanR1_pow_three, padovanR2_pow_three] :
      padovanR1 ^ 3 + padovanR2 ^ 3 = 216)
  have hprod : (padovanR1 : ℂ) * (padovanR2 : ℂ) = 12 := by exact_mod_cast padovanR1_mul_padovanR2
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have his : (Complex.I * Real.sqrt 3) ^ 2 = -3 := by rw [mul_pow, Complex.I_sq, hs3]; ring
  let ω₁ : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
  let ω₂ : ℂ := (-1 - Complex.I * Real.sqrt 3) / 2
  have hω₁ : ω₁ ^ 3 = 1 := by
    dsimp only [ω₁]; linear_combination ((Complex.I * Real.sqrt 3 - 3) / 8) * his
  have hω₂ : ω₂ ^ 3 = 1 := by
    dsimp only [ω₂]; linear_combination ((-Complex.I * Real.sqrt 3 - 3) / 8) * his
  have hω12 : ω₁ * ω₂ = 1 := by dsimp only [ω₁, ω₂]; linear_combination (-1 / 4 : ℂ) * his
  have hβ : padovanBeta = (ω₁ * padovanR1 + ω₂ * padovanR2) / 6 := by
    dsimp only [ω₁, ω₂, padovanBeta]; ring
  rw [hβ]
  linear_combination
    ((padovanR1 : ℂ) ^ 3 / 216) * hω₁ + ((padovanR2 : ℂ) ^ 3 / 216) * hω₂ + (1 / 216 : ℂ) * hsum +
    ((ω₁ * padovanR1 + ω₂ * padovanR2) * ((padovanR1 : ℂ) * padovanR2) / 72) * hω12 +
    ((ω₁ * padovanR1 + ω₂ * padovanR2) / 72) * hprod

/-- Characteristic equation $\beta^3 - \beta - 1 = 0$ for $\beta$. -/
theorem padovanBeta_char_eq : padovanBeta ^ 3 - padovanBeta - 1 = 0 := by
  linear_combination padovanBeta_pow_three

/-- The conjugate complex root $\gamma$ satisfies $\gamma^3 = \gamma + 1$. -/
theorem padovanGamma_pow_three : padovanGamma ^ 3 = padovanGamma + 1 := by
  simpa [padovanGamma_def] using congrArg (starRingEnd ℂ) padovanBeta_pow_three

/-- Characteristic equation $\gamma^3 - \gamma - 1 = 0$ for $\gamma$. -/
theorem padovanGamma_char_eq : padovanGamma ^ 3 - padovanGamma - 1 = 0 := by
  linear_combination padovanGamma_pow_three

private lemma padovanBeta_im_pos : 0 < padovanBeta.im := by
  have him : padovanBeta.im = Real.sqrt 3 * (padovanR1 - padovanR2) / 12 := by
    rw [padovanBeta_def]; simp [sub_eq_add_neg, add_div]
  rw [him]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hdiff : 0 < padovanR1 - padovanR2 := sub_pos.mpr padovanR2_lt_padovanR1
  positivity

/-- The roots $\alpha$ and $\beta$ of $X^3 - X - 1$ are distinct. -/
theorem padovanAlpha_ne_padovanBeta : (padovanAlpha : ℂ) ≠ padovanBeta := by
  intro h; have him := congrArg Complex.im h; simp only [Complex.ofReal_im] at him
  linarith [padovanBeta_im_pos]

/-- The roots $\alpha$ and $\gamma$ of $X^3 - X - 1$ are distinct. -/
theorem padovanAlpha_ne_padovanGamma : (padovanAlpha : ℂ) ≠ padovanGamma := by
  intro h; have him := congrArg Complex.im h
  simp only [padovanGamma_def, Complex.ofReal_im, Complex.conj_im] at him
  linarith [padovanBeta_im_pos]

/-- The complex conjugate roots $\beta$ and $\gamma$ of $X^3 - X - 1$ are distinct. -/
theorem padovanBeta_ne_padovanGamma : padovanBeta ≠ padovanGamma := by
  intro h; have him := congrArg Complex.im h; simp only [padovanGamma_def, Complex.conj_im] at him
  linarith [padovanBeta_im_pos]

/-- Vieta sum identity $\alpha + \beta + \gamma = 0$ for the roots of $X^3 - X - 1$. -/
theorem padovan_roots_sum : (padovanAlpha : ℂ) + padovanBeta + padovanGamma = 0 := by
  rw [padovanAlpha_def, padovanBeta_def, padovanGamma_eq]; push_cast; ring

/-- Vieta quadratic symmetric identity $\alpha\beta + \alpha\gamma + \beta\gamma = -1$. -/
theorem padovan_roots_esymm2 :
    (padovanAlpha : ℂ) * padovanBeta + padovanAlpha * padovanGamma +
      padovanBeta * padovanGamma = -1 := by
  have hprod : (padovanR1 : ℂ) * (padovanR2 : ℂ) = 12 := by
    exact_mod_cast padovanR1_mul_padovanR2
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [padovanAlpha_def, padovanBeta_def, padovanGamma_eq]
  push_cast
  linear_combination
    (-(padovanR1 - padovanR2 : ℂ) ^ 2 / 48) * hI +
    (-(padovanR1 - padovanR2 : ℂ) ^ 2 / 144 * Complex.I ^ 2) * hs3 + (-1 / 12 : ℂ) * hprod

/-- Vieta product identity $\alpha\beta\gamma = 1$ for the roots of $X^3 - X - 1$. -/
theorem padovan_roots_prod : (padovanAlpha : ℂ) * padovanBeta * padovanGamma = 1 := by
  have hsum : (padovanR1 : ℂ) ^ 3 + (padovanR2 : ℂ) ^ 3 = 216 := by
    exact_mod_cast (by linarith [padovanR1_pow_three, padovanR2_pow_three] :
      padovanR1 ^ 3 + padovanR2 ^ 3 = 216)
  have hs3 : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hI : Complex.I ^ 2 = -1 := Complex.I_sq
  rw [padovanAlpha_def, padovanBeta_def, padovanGamma_eq]
  push_cast
  linear_combination
    (-((padovanR1 : ℂ) + padovanR2) * (padovanR1 - padovanR2) ^ 2 / 288) * hI +
    (-((padovanR1 : ℂ) + padovanR2) * (padovanR1 - padovanR2) ^ 2 / 864 * Complex.I ^ 2) * hs3 +
    (1 / 216 : ℂ) * hsum

/-- Conjugate root product identity $\beta\gamma = \alpha^{-1}$. -/
theorem padovanBeta_mul_padovanGamma : padovanBeta * padovanGamma = (padovanAlpha : ℂ)⁻¹ := by
  have ha : (padovanAlpha : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr padovanAlpha_ne_zero
  apply mul_left_cancel₀ ha
  rw [mul_inv_cancel₀ ha, ← mul_assoc, padovan_roots_prod]

/-- Complete linear factorization of $X^3 - X - 1$ over $\mathbb{C}[X]$. -/
theorem padovan_charPoly_factor :
    (Polynomial.X - Polynomial.C (padovanAlpha : ℂ)) *
      (Polynomial.X - Polynomial.C padovanBeta) *
      (Polynomial.X - Polynomial.C padovanGamma) =
      Polynomial.X ^ 3 - Polynomial.X - 1 := by
  have h1 : Polynomial.C (padovanAlpha : ℂ) + Polynomial.C padovanBeta +
      Polynomial.C padovanGamma = 0 := by
    simpa [map_add] using congrArg Polynomial.C padovan_roots_sum
  have h2 : Polynomial.C (padovanAlpha : ℂ) * Polynomial.C padovanBeta +
      Polynomial.C (padovanAlpha : ℂ) * Polynomial.C padovanGamma +
      Polynomial.C padovanBeta * Polynomial.C padovanGamma = -1 := by
    simpa [map_add, map_mul] using congrArg Polynomial.C padovan_roots_esymm2
  have h3 : Polynomial.C (padovanAlpha : ℂ) * Polynomial.C padovanBeta *
      Polynomial.C padovanGamma = 1 := by
    simpa [map_mul] using congrArg Polynomial.C padovan_roots_prod
  linear_combination -Polynomial.X ^ 2 * h1 + Polynomial.X * h2 - h3

/-- Exact integer-power identity $\alpha^3 - 1 = \alpha$. -/
theorem padovanAlpha_cube_sub_one_eq : padovanAlpha ^ 3 - 1 = padovanAlpha := by
  linarith [padovanAlpha_pow_three]

/-- Exact integer-power identity $\alpha^2 - 1 = \alpha^{-1}$. -/
theorem padovanAlpha_sq_sub_one_eq : padovanAlpha ^ 2 - 1 = padovanAlpha ^ (-1 : ℤ) := by
  rw [zpow_neg_one]
  apply mul_right_cancel₀ padovanAlpha_ne_zero
  rw [inv_mul_cancel₀ padovanAlpha_ne_zero]
  linear_combination padovanAlpha_pow_three

/-- Exact integer-power identity $\alpha - 1 = \alpha^{-4}$. -/
theorem padovanAlpha_sub_one_eq : padovanAlpha - 1 = padovanAlpha ^ (-4 : ℤ) := by
  have h4 : padovanAlpha ^ 4 ≠ 0 := pow_ne_zero 4 padovanAlpha_ne_zero
  have hmul : (padovanAlpha - 1) * padovanAlpha ^ 4 = 1 := by
    linear_combination (padovanAlpha ^ 2 - padovanAlpha + 1) * padovanAlpha_pow_three
  have hz : padovanAlpha ^ (-4 : ℤ) = (padovanAlpha ^ 4)⁻¹ := by simp
  rw [hz]
  apply mul_right_cancel₀ h4
  rw [hmul, inv_mul_cancel₀ h4]

/-! ## 3. Binet Coefficients and Minimal Polynomial Identities -/

/-- Real Binet coefficient $a = (1 + \alpha) / (-\alpha^2 + 3\alpha + 1)$. -/
noncomputable def padovanCoeffA : ℝ :=
  (1 + padovanAlpha) / (-padovanAlpha ^ 2 + 3 * padovanAlpha + 1)

/-- Complex Binet coefficient $b = (1 + \beta) / (-\beta^2 + 3\beta + 1)$. -/
noncomputable def padovanCoeffB : ℂ :=
  (1 + padovanBeta) / (-padovanBeta ^ 2 + 3 * padovanBeta + 1)

/-- Conjugate complex Binet coefficient $c = (1 + \gamma) / (-\gamma^2 + 3\gamma + 1)$. -/
noncomputable def padovanCoeffC : ℂ :=
  (1 + padovanGamma) / (-padovanGamma ^ 2 + 3 * padovanGamma + 1)

theorem padovanCoeffA_def :
    padovanCoeffA = (1 + padovanAlpha) / (-padovanAlpha ^ 2 + 3 * padovanAlpha + 1) := by rfl

theorem padovanCoeffB_def :
    padovanCoeffB = (1 + padovanBeta) / (-padovanBeta ^ 2 + 3 * padovanBeta + 1) := by rfl

theorem padovanCoeffC_def :
    padovanCoeffC = (1 + padovanGamma) / (-padovanGamma ^ 2 + 3 * padovanGamma + 1) := by rfl

private lemma padovan_denom_ne_zero {r : ℂ} (hr : r ^ 3 = r + 1) :
    -r ^ 2 + 3 * r + 1 ≠ 0 := by
  intro hd
  have h23 : (-r ^ 2 + 3 * r + 1) * (7 * r ^ 2 + r + 3) + 7 * r * (r ^ 3 - r - 1) -
      20 * (r ^ 3 - r - 1) = 23 * (1 + r) := by ring
  have h0 : r ^ 3 - r - 1 = 0 := by linear_combination hr
  rw [hd, h0] at h23
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at h23
  have hr1 : r = -1 := by linear_combination -(1 / 23 : ℂ) * h23
  rw [hr1] at hr
  norm_num at hr

private lemma padovan_coeff_eq_quad {r : ℂ} (hr : r ^ 3 = r + 1) :
    (1 + r) / (-r ^ 2 + 3 * r + 1) = (7 * r ^ 2 + r + 3) / 23 := by
  have hd : -r ^ 2 + 3 * r + 1 ≠ 0 := padovan_denom_ne_zero hr
  rw [div_eq_div_iff hd (by norm_num)]
  linear_combination (7 * r - 20) * hr

private lemma padovan_coeff_lagrange {r s t : ℂ} (hr : r ^ 3 = r + 1)
    (hsum : r + s + t = 0) (hesymm : r * s + r * t + s * t = -1)
    (hrs : r ≠ s) (hrt : r ≠ t) :
    (1 + r) / (-r ^ 2 + 3 * r + 1) = (1 - s) * (1 - t) / ((r - s) * (r - t)) := by
  have hd : -r ^ 2 + 3 * r + 1 ≠ 0 := padovan_denom_ne_zero hr
  have hprod_ne : (r - s) * (r - t) ≠ 0 := mul_ne_zero (sub_ne_zero.mpr hrs) (sub_ne_zero.mpr hrt)
  have hst1 : s + t = -r := by linear_combination hsum
  have hst2 : s * t = r ^ 2 - 1 := by linear_combination hesymm - r * hsum
  have hnum : (1 - s) * (1 - t) = r * (1 + r) := by linear_combination -hst1 + hst2
  have hden : (r - s) * (r - t) = r * (-r ^ 2 + 3 * r + 1) := by
    linear_combination -r * hst1 + hst2 + hr
  rw [div_eq_div_iff hd hprod_ne, hnum, hden]
  ring

private lemma padovan_coeff_cubic {r : ℂ} (hr : r ^ 3 = r + 1) :
    23 * ((1 + r) / (-r ^ 2 + 3 * r + 1)) ^ 3 -
      23 * ((1 + r) / (-r ^ 2 + 3 * r + 1)) ^ 2 +
      6 * ((1 + r) / (-r ^ 2 + 3 * r + 1)) - 1 = 0 := by
  rw [padovan_coeff_eq_quad hr]
  linear_combination
    ((343 * r ^ 3 + 147 * r ^ 2 - 322 * r + 295) / 529) * hr

/-- Quadratic polynomial expression $a = (7\alpha^2 + \alpha + 3) / 23$ in $\mathbb{Q}(\alpha)$. -/
theorem padovanCoeffA_eq_quad :
    padovanCoeffA = (7 * padovanAlpha ^ 2 + padovanAlpha + 3) / 23 := by
  have hc : (padovanCoeffA : ℂ) = ((7 * padovanAlpha ^ 2 + padovanAlpha + 3) / 23 : ℝ) := by
    have hr : (padovanAlpha : ℂ) ^ 3 = padovanAlpha + 1 := by
      exact_mod_cast padovanAlpha_pow_three
    simpa [padovanCoeffA_def] using padovan_coeff_eq_quad hr
  exact Complex.ofReal_injective hc

/-- Quadratic polynomial expression $b = (7\beta^2 + \beta + 3) / 23$ in $\mathbb{Q}(\beta)$. -/
theorem padovanCoeffB_eq_quad :
    padovanCoeffB = (7 * padovanBeta ^ 2 + padovanBeta + 3) / 23 :=
  padovan_coeff_eq_quad padovanBeta_pow_three

/-- Quadratic polynomial expression $c = (7\gamma^2 + \gamma + 3) / 23$ in $\mathbb{Q}(\gamma)$. -/
theorem padovanCoeffC_eq_quad :
    padovanCoeffC = (7 * padovanGamma ^ 2 + padovanGamma + 3) / 23 :=
  padovan_coeff_eq_quad padovanGamma_pow_three

/-- Lagrange product representation $a = (1 - \beta)(1 - \gamma) / ((\alpha - \beta)(\alpha -
\gamma))$. -/
theorem padovanCoeffA_lagrange :
    (padovanCoeffA : ℂ) =
      (1 - padovanBeta) * (1 - padovanGamma) /
        ((padovanAlpha - padovanBeta) * (padovanAlpha - padovanGamma)) := by
  have hr : (padovanAlpha : ℂ) ^ 3 = padovanAlpha + 1 := by
    exact_mod_cast padovanAlpha_pow_three
  simpa [padovanCoeffA_def] using
    padovan_coeff_lagrange hr padovan_roots_sum padovan_roots_esymm2
      padovanAlpha_ne_padovanBeta padovanAlpha_ne_padovanGamma

/-- Lagrange product representation $b = (1 - \alpha)(1 - \gamma) / ((\beta - \alpha)(\beta -
\gamma))$. -/
theorem padovanCoeffB_lagrange :
    padovanCoeffB =
      (1 - padovanAlpha) * (1 - padovanGamma) /
        ((padovanBeta - padovanAlpha) * (padovanBeta - padovanGamma)) := by
  apply padovan_coeff_lagrange padovanBeta_pow_three
  · linear_combination padovan_roots_sum
  · linear_combination padovan_roots_esymm2
  · exact padovanAlpha_ne_padovanBeta.symm
  · exact padovanBeta_ne_padovanGamma

/-- Lagrange product representation $c = (1 - \alpha)(1 - \beta) / ((\gamma - \alpha)(\gamma -
\beta))$. -/
theorem padovanCoeffC_lagrange :
    padovanCoeffC =
      (1 - padovanAlpha) * (1 - padovanBeta) /
        ((padovanGamma - padovanAlpha) * (padovanGamma - padovanBeta)) := by
  apply padovan_coeff_lagrange padovanGamma_pow_three
  · linear_combination padovan_roots_sum
  · linear_combination padovan_roots_esymm2
  · exact padovanAlpha_ne_padovanGamma.symm
  · exact padovanBeta_ne_padovanGamma.symm

/-- Conjugation symmetry $c = \overline{b}$ for the complex Binet coefficients. -/
theorem padovanCoeffC_eq_conj : padovanCoeffC = starRingEnd ℂ padovanCoeffB := by
  simp [padovanCoeffC_def, padovanCoeffB_def, padovanGamma_def, map_ofNat]

/-- Cubic minimal-polynomial relation $23a^3 - 23a^2 + 6a - 1 = 0$ for $a$. -/
theorem padovanCoeffA_cubic :
    23 * padovanCoeffA ^ 3 - 23 * padovanCoeffA ^ 2 + 6 * padovanCoeffA - 1 = 0 := by
  have hc :
      ((23 * padovanCoeffA ^ 3 - 23 * padovanCoeffA ^ 2 + 6 * padovanCoeffA - 1 : ℝ) : ℂ) = 0 := by
    have hr : (padovanAlpha : ℂ) ^ 3 = padovanAlpha + 1 := by
      exact_mod_cast padovanAlpha_pow_three
    simpa [padovanCoeffA_def] using padovan_coeff_cubic hr
  exact_mod_cast hc

/-- Cubic relation $23b^3 - 23b^2 + 6b - 1 = 0$ for $b$. -/
theorem padovanCoeffB_cubic :
    23 * padovanCoeffB ^ 3 - 23 * padovanCoeffB ^ 2 + 6 * padovanCoeffB - 1 = 0 :=
  padovan_coeff_cubic padovanBeta_pow_three

/-- Cubic relation $23c^3 - 23c^2 + 6c - 1 = 0$ for $c$. -/
theorem padovanCoeffC_cubic :
    23 * padovanCoeffC ^ 3 - 23 * padovanCoeffC ^ 2 + 6 * padovanCoeffC - 1 = 0 :=
  padovan_coeff_cubic padovanGamma_pow_three

/-- Sextic minimal-polynomial relation $529(\sqrt{5}a)^6 - 1265(\sqrt{5}a)^4 - 250(\sqrt{5}a)^2 -
125 = 0$. -/
theorem sqrt5_mul_padovanCoeffA_sextic :
    529 * (Real.sqrt 5 * padovanCoeffA) ^ 6 -
      1265 * (Real.sqrt 5 * padovanCoeffA) ^ 4 -
      250 * (Real.sqrt 5 * padovanCoeffA) ^ 2 - 125 = 0 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hcub := padovanCoeffA_cubic
  linear_combination
    (529 * padovanCoeffA ^ 6 * (Real.sqrt 5 ^ 4 + 5 * Real.sqrt 5 ^ 2 + 25) -
      1265 * padovanCoeffA ^ 4 * (Real.sqrt 5 ^ 2 + 5) - 250 * padovanCoeffA ^ 2) * h5 +
    125 * (23 * padovanCoeffA ^ 3 + 23 * padovanCoeffA ^ 2 + 6 * padovanCoeffA + 1) * hcub

private lemma padovan_roots_sq_sum :
    (padovanAlpha : ℂ) ^ 2 + padovanBeta ^ 2 + padovanGamma ^ 2 = 2 := by
  linear_combination
    ((padovanAlpha : ℂ) + padovanBeta + padovanGamma) * padovan_roots_sum -
      2 * padovan_roots_esymm2

private lemma padovanCoeffB_ne_padovanCoeffC : padovanCoeffB ≠ padovanCoeffC := by
  intro h
  have hdiff : padovanCoeffB - padovanCoeffC =
      (padovanBeta - padovanGamma) * (1 - 7 * (padovanAlpha : ℂ)) / 23 := by
    rw [padovanCoeffB_eq_quad, padovanCoeffC_eq_quad]
    linear_combination (7 * (padovanBeta - padovanGamma) / 23) * padovan_roots_sum
  rw [sub_eq_zero.mpr h] at hdiff
  have hmul : (padovanBeta - padovanGamma) * (1 - 7 * (padovanAlpha : ℂ)) = 0 := by
    linear_combination -23 * hdiff
  rcases mul_eq_zero.mp hmul with hbg | ha
  · exact padovanBeta_ne_padovanGamma (sub_eq_zero.mp hbg)
  · have ha_re : 1 - 7 * padovanAlpha = 0 := by
      simpa using congrArg Complex.re ha
    have ha_val : padovanAlpha = 1 / 7 := by linarith
    have hc := padovanAlpha_pow_three
    rw [ha_val] at hc
    norm_num at hc

private lemma padovanCoeffB_im_ne_zero : padovanCoeffB.im ≠ 0 := by
  intro him
  apply padovanCoeffB_ne_padovanCoeffC
  rw [padovanCoeffC_eq_conj]
  exact Complex.ext (by simp) (by simp [him])

private lemma padovanCoeffA_ne_padovanCoeffB : (padovanCoeffA : ℂ) ≠ padovanCoeffB := by
  intro h
  exact padovanCoeffB_im_ne_zero (by simpa using (congrArg Complex.im h).symm)

private lemma padovanCoeffA_ne_padovanCoeffC : (padovanCoeffA : ℂ) ≠ padovanCoeffC := by
  intro h
  have him := congrArg Complex.im h
  simp only [padovanCoeffC_eq_conj, Complex.ofReal_im, Complex.conj_im] at him
  exact padovanCoeffB_im_ne_zero (by linarith)

/-- Sum identity $a + b + c = 1$ for the Padovan Binet coefficients. -/
theorem padovanCoeff_sum : (padovanCoeffA : ℂ) + padovanCoeffB + padovanCoeffC = 1 := by
  rw [padovanCoeffA_eq_quad, padovanCoeffB_eq_quad, padovanCoeffC_eq_quad]
  push_cast
  linear_combination (7 / 23 : ℂ) * padovan_roots_sq_sum + (1 / 23 : ℂ) * padovan_roots_sum

/-- Pairwise product sum identity $ab + ac + bc = 6 / 23$ for the Binet coefficients. -/
theorem padovanCoeff_esymm2 :
    (padovanCoeffA : ℂ) * padovanCoeffB + padovanCoeffA * padovanCoeffC +
      padovanCoeffB * padovanCoeffC = 6 / 23 := by
  have ha : 23 * (padovanCoeffA : ℂ) ^ 3 - 23 * (padovanCoeffA : ℂ) ^ 2 +
      6 * (padovanCoeffA : ℂ) - 1 = 0 := by exact_mod_cast padovanCoeffA_cubic
  have hdiff : ((padovanCoeffA : ℂ) - padovanCoeffB) *
      (23 * ((padovanCoeffA : ℂ) ^ 2 + padovanCoeffA * padovanCoeffB + padovanCoeffB ^ 2) -
        23 * (padovanCoeffA + padovanCoeffB) + 6) = 0 := by
    linear_combination ha - padovanCoeffB_cubic
  have hq := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr padovanCoeffA_ne_padovanCoeffB)
  linear_combination -(1 / 23 : ℂ) * hq + ((padovanCoeffA : ℂ) + padovanCoeffB) * padovanCoeff_sum

/-- Product identity $abc = 1 / 23$ for the Padovan Binet coefficients. -/
theorem padovanCoeff_prod :
    (padovanCoeffA : ℂ) * padovanCoeffB * padovanCoeffC = 1 / 23 := by
  have ha : 23 * (padovanCoeffA : ℂ) ^ 3 - 23 * (padovanCoeffA : ℂ) ^ 2 +
      6 * (padovanCoeffA : ℂ) - 1 = 0 := by exact_mod_cast padovanCoeffA_cubic
  linear_combination
    (1 / 23 : ℂ) * ha - (padovanCoeffA : ℂ) ^ 2 * padovanCoeff_sum +
    (padovanCoeffA : ℂ) * padovanCoeff_esymm2

/-- Factorization $23(X - a)(X - b)(X - c) = 23X^3 - 23X^2 + 6X - 1$ over $\mathbb{C}[X]$. -/
theorem padovanCoeff_cubic_factor :
    23 * (Polynomial.X - Polynomial.C (padovanCoeffA : ℂ)) *
      (Polynomial.X - Polynomial.C padovanCoeffB) *
      (Polynomial.X - Polynomial.C padovanCoeffC) =
      23 * Polynomial.X ^ 3 - 23 * Polynomial.X ^ 2 + 6 * Polynomial.X - 1 := by
  have h1 : Polynomial.C (padovanCoeffA : ℂ) + Polynomial.C padovanCoeffB +
      Polynomial.C padovanCoeffC = 1 := by
    simpa [map_add] using congrArg Polynomial.C padovanCoeff_sum
  have h2_c : 23 * ((padovanCoeffA : ℂ) * padovanCoeffB + padovanCoeffA * padovanCoeffC +
      padovanCoeffB * padovanCoeffC) = 6 := by linear_combination 23 * padovanCoeff_esymm2
  have h2 : 23 * (Polynomial.C (padovanCoeffA : ℂ) * Polynomial.C padovanCoeffB +
      Polynomial.C (padovanCoeffA : ℂ) * Polynomial.C padovanCoeffC +
      Polynomial.C padovanCoeffB * Polynomial.C padovanCoeffC) = 6 := by
    simpa [map_add, map_mul, map_ofNat] using congrArg Polynomial.C h2_c
  have h3_c : 23 * ((padovanCoeffA : ℂ) * padovanCoeffB * padovanCoeffC) = 1 := by
    linear_combination 23 * padovanCoeff_prod
  have h3 : 23 * (Polynomial.C (padovanCoeffA : ℂ) * Polynomial.C padovanCoeffB *
      Polynomial.C padovanCoeffC) = 1 := by
    simpa [map_mul, map_ofNat] using congrArg Polynomial.C h3_c
  linear_combination -23 * Polynomial.X ^ 2 * h1 + Polynomial.X * h2 - h3

/-! ## 4. Padovan and Fibonacci Binet Formulas, Numerical Enclosures, and Growth Bounds -/

/-- Binet's formula $\mathcal{P}_k = a\alpha^k + b\beta^k + c\gamma^k$ for all $k \ge 0$. -/
theorem padovan_binet (k : ℕ) :
    (padovan k : ℂ) =
      padovanCoeffA * (padovanAlpha : ℂ) ^ k +
        padovanCoeffB * padovanBeta ^ k +
        padovanCoeffC * padovanGamma ^ k := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have ha : (padovanAlpha : ℂ) ^ 3 = padovanAlpha + 1 := by
      exact_mod_cast padovanAlpha_pow_three
    match n with
    | 0 => simpa using padovanCoeff_sum.symm
    | 1 =>
      simp only [padovan_one, Nat.cast_one, pow_one]
      rw [padovanCoeffA_eq_quad, padovanCoeffB_eq_quad, padovanCoeffC_eq_quad]; push_cast
      linear_combination
        -(7 / 23 : ℂ) * ha - (7 / 23 : ℂ) * padovanBeta_pow_three -
        (7 / 23 : ℂ) * padovanGamma_pow_three - (1 / 23 : ℂ) * padovan_roots_sq_sum -
        (10 / 23 : ℂ) * padovan_roots_sum
    | 2 =>
      simp only [padovan_two, Nat.cast_one]
      rw [padovanCoeffA_eq_quad, padovanCoeffB_eq_quad, padovanCoeffC_eq_quad]; push_cast
      linear_combination
        -((7 * (padovanAlpha : ℂ) + 1) / 23) * ha -
        ((7 * padovanBeta + 1) / 23) * padovanBeta_pow_three -
        ((7 * padovanGamma + 1) / 23) * padovanGamma_pow_three -
        (10 / 23 : ℂ) * padovan_roots_sq_sum - (8 / 23 : ℂ) * padovan_roots_sum
    | m + 3 =>
      simp only [padovan_add_three, Nat.cast_add]
      rw [ih (m + 1) (by omega), ih m (by omega)]
      linear_combination
        -(padovanCoeffA : ℂ) * (padovanAlpha : ℂ) ^ m * ha -
        padovanCoeffB * padovanBeta ^ m * padovanBeta_pow_three -
        padovanCoeffC * padovanGamma ^ m * padovanGamma_pow_three

/-- Real-part Binet identity for $\mathcal{P}_k$. -/
theorem padovan_binet_real (k : ℕ) :
    (padovan k : ℝ) =
      padovanCoeffA * padovanAlpha ^ k +
        (padovanCoeffB * padovanBeta ^ k + padovanCoeffC * padovanGamma ^ k).re := by
  have h := congrArg Complex.re (padovan_binet k)
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re,
    Complex.natCast_re] at h ⊢
  linarith

/-- Triangle-inequality bound $|\mathcal{P}_k - a\alpha^k| \le |b||\beta|^k + |c||\gamma|^k$. -/
theorem padovan_sub_main_abs_le (k : ℕ) :
    |(padovan k : ℝ) - padovanCoeffA * padovanAlpha ^ k| ≤
      ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ k + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ k := by
  have hbin : (((padovan k : ℝ) - padovanCoeffA * padovanAlpha ^ k : ℝ) : ℂ) =
      padovanCoeffB * padovanBeta ^ k + padovanCoeffC * padovanGamma ^ k := by
    push_cast; linear_combination padovan_binet k
  calc
    |(padovan k : ℝ) - padovanCoeffA * padovanAlpha ^ k|
        = ‖(((padovan k : ℝ) - padovanCoeffA * padovanAlpha ^ k : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖padovanCoeffB * padovanBeta ^ k + padovanCoeffC * padovanGamma ^ k‖ := by rw [hbin]
    _ ≤ ‖padovanCoeffB * padovanBeta ^ k‖ + ‖padovanCoeffC * padovanGamma ^ k‖ := norm_add_le _ _
    _ = ‖padovanCoeffB‖ * ‖padovanBeta‖ ^ k + ‖padovanCoeffC‖ * ‖padovanGamma‖ ^ k := by
          simp [norm_pow]

/-- Tight rational enclosure $1.3247 < \alpha < 1.3248$. -/
theorem padovanAlpha_tight_bounds : 1.3247 < padovanAlpha ∧ padovanAlpha < 1.3248 := by
  have hpos := padovanAlpha_pos
  have hcub := padovanAlpha_pow_three
  constructor <;> nlinarith [sq_nonneg padovanAlpha]

/-- Numerical enclosure $1.32 < \alpha < 1.33$. -/
theorem padovanAlpha_bounds : 1.32 < padovanAlpha ∧ padovanAlpha < 1.33 :=
  ⟨by linarith [padovanAlpha_tight_bounds.1], by linarith [padovanAlpha_tight_bounds.2]⟩

/-- The dominant Padovan root satisfies $1 < \alpha$. -/
theorem one_lt_padovanAlpha : 1 < padovanAlpha := by linarith [padovanAlpha_bounds.1]

/-- Equal modulus $|\beta| = |\gamma|$ of the complex conjugate Padovan roots. -/
theorem norm_padovanBeta_eq_norm_padovanGamma : ‖padovanBeta‖ = ‖padovanGamma‖ := by
  rw [padovanGamma_def, Complex.norm_conj]

/-- Squared modulus identity $|\beta|^2 = \alpha^{-1}$. -/
theorem norm_padovanBeta_sq : ‖padovanBeta‖ ^ 2 = padovanAlpha⁻¹ := by
  have h := congrArg norm padovanBeta_mul_padovanGamma
  rw [norm_mul, ← norm_padovanBeta_eq_norm_padovanGamma, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg padovanAlpha_pos.le] at h
  linarith [h]

/-- Exact real-power identity $|\beta| = \alpha^{-1/2}$. -/
theorem norm_padovanBeta_eq_rpow : ‖padovanBeta‖ = padovanAlpha ^ (-(1 / 2 : ℝ)) := by
  have hrpow_pos : 0 < padovanAlpha ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos padovanAlpha_pos _
  have hrpow_sq : (padovanAlpha ^ (-(1 / 2 : ℝ))) ^ 2 = padovanAlpha⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul padovanAlpha_pos.le]
    norm_num
    exact Real.rpow_neg_one padovanAlpha
  have hsq : ‖padovanBeta‖ ^ 2 = (padovanAlpha ^ (-(1 / 2 : ℝ))) ^ 2 := by
    rw [norm_padovanBeta_sq, hrpow_sq]
  nlinarith [norm_nonneg padovanBeta, hrpow_pos]

/-- Numerical enclosure $0.86 < |\beta| < 0.87$. -/
theorem norm_padovanBeta_bounds : 0.86 < ‖padovanBeta‖ ∧ ‖padovanBeta‖ < 0.87 := by
  have hmul : ‖padovanBeta‖ ^ 2 * padovanAlpha = 1 := by
    rw [norm_padovanBeta_sq, inv_mul_cancel₀ padovanAlpha_ne_zero]
  have ha := padovanAlpha_tight_bounds
  have hnn : 0 ≤ ‖padovanBeta‖ := norm_nonneg padovanBeta
  constructor <;> nlinarith

/-- Tight rational enclosure $0.7221 < a < 0.7222$ for the leading Binet coefficient. -/
theorem padovanCoeffA_tight_bounds : 0.7221 < padovanCoeffA ∧ padovanCoeffA < 0.7222 := by
  have ha := padovanAlpha_tight_bounds
  rw [padovanCoeffA_eq_quad]
  constructor <;> nlinarith

/-- Numerical enclosure $0.72 < a < 0.73$ for the leading Binet coefficient. -/
theorem padovanCoeffA_bounds : 0.72 < padovanCoeffA ∧ padovanCoeffA < 0.73 :=
  ⟨by linarith [padovanCoeffA_tight_bounds.1], by linarith [padovanCoeffA_tight_bounds.2]⟩

/-- The leading Binet coefficient $a$ is strictly positive. -/
theorem padovanCoeffA_pos : 0 < padovanCoeffA := by linarith [padovanCoeffA_bounds.1]

/-- The leading Binet coefficient $a$ is nonzero. -/
theorem padovanCoeffA_ne_zero : padovanCoeffA ≠ 0 := padovanCoeffA_pos.ne'

/-- Equal modulus $|b| = |c|$ of the complex conjugate Binet coefficients. -/
theorem norm_padovanCoeffB_eq_norm_padovanCoeffC : ‖padovanCoeffB‖ = ‖padovanCoeffC‖ := by
  rw [padovanCoeffC_eq_conj, Complex.norm_conj]

/-- Product identity $bc = 1 / (23a)$ for the complex conjugate Binet coefficients. -/
theorem padovanCoeffB_mul_padovanCoeffC :
    padovanCoeffB * padovanCoeffC = 1 / (23 * (padovanCoeffA : ℂ)) := by
  have ha : (padovanCoeffA : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr padovanCoeffA_ne_zero
  rw [eq_div_iff (mul_ne_zero (by norm_num) ha)]
  linear_combination 23 * padovanCoeff_prod

/-- Squared modulus identity $|b|^2 = 1 / (23a)$. -/
theorem norm_padovanCoeffB_sq : ‖padovanCoeffB‖ ^ 2 = 1 / (23 * padovanCoeffA) := by
  have h := congrArg norm padovanCoeffB_mul_padovanCoeffC
  rw [norm_mul, ← norm_padovanCoeffB_eq_norm_padovanCoeffC, norm_div, norm_one, norm_mul,
    Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg padovanCoeffA_pos.le] at h
  linarith [h]

/-- Numerical enclosure $0.24 < |b| < 0.25$ for the complex Binet coefficients. -/
theorem norm_padovanCoeffB_bounds : 0.24 < ‖padovanCoeffB‖ ∧ ‖padovanCoeffB‖ < 0.25 := by
  have hmul : 23 * padovanCoeffA * ‖padovanCoeffB‖ ^ 2 = 1 := by
    rw [norm_padovanCoeffB_sq]; field_simp [padovanCoeffA_ne_zero]
  have ha := padovanCoeffA_tight_bounds
  have hnn : 0 ≤ ‖padovanCoeffB‖ := norm_nonneg padovanCoeffB
  constructor <;> nlinarith

/-- Two-sided natural-power bounds $\alpha^{k-2} \le \mathcal{P}_k \le \alpha^{k-1}$ for all
$k \ge 4$. -/
theorem padovan_pow_bounds {k : ℕ} (hk : 4 ≤ k) :
    padovanAlpha ^ (k - 2) ≤ (padovan k : ℝ) ∧ (padovan k : ℝ) ≤ padovanAlpha ^ (k - 1) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have ha := padovanAlpha_tight_bounds
    have hcub := padovanAlpha_pow_three
    match n with
    | 0 | 1 | 2 | 3 => omega
    | 4 => rw [show padovan 4 = 2 by decide]; norm_num; constructor <;> nlinarith
    | 5 => rw [show padovan 5 = 3 by decide]; norm_num; constructor <;> nlinarith
    | 6 => rw [show padovan 6 = 4 by decide]; norm_num; constructor <;> nlinarith
    | m + 7 =>
      obtain ⟨hl1, hu1⟩ := ih (m + 5) (by omega) (by omega)
      obtain ⟨hl0, hu0⟩ := ih (m + 4) (by omega) (by omega)
      have hrec : (padovan (m + 7) : ℝ) = padovan (m + 5) + padovan (m + 4) := by
        exact_mod_cast padovan_add_three (m + 4)
      have heq1 : padovanAlpha ^ (m + 5) = padovanAlpha ^ (m + 3) + padovanAlpha ^ (m + 2) := by
        linear_combination padovanAlpha ^ (m + 2) * hcub
      have heq2 : padovanAlpha ^ (m + 6) = padovanAlpha ^ (m + 4) + padovanAlpha ^ (m + 3) := by
        linear_combination padovanAlpha ^ (m + 3) * hcub
      rw [show m + 5 - 2 = m + 3 by omega] at hl1; rw [show m + 5 - 1 = m + 4 by omega] at hu1
      rw [show m + 4 - 2 = m + 2 by omega] at hl0; rw [show m + 4 - 1 = m + 3 by omega] at hu0
      rw [show m + 7 - 2 = m + 5 by omega, show m + 7 - 1 = m + 6 by omega, hrec]
      constructor <;> linarith

/-- Two-sided integer-power bounds $\alpha^{k-2} \le \mathcal{P}_k \le \alpha^{k-1}$ for all
$k \ge 4$. -/
theorem padovan_exp_bounds {k : ℕ} (hk : 4 ≤ k) :
    padovanAlpha ^ ((k : ℤ) - 2) ≤ (padovan k : ℝ) ∧
      (padovan k : ℝ) ≤ padovanAlpha ^ ((k : ℤ) - 1) := by
  have ⟨hl, hu⟩ := padovan_pow_bounds hk
  rw [show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega,
    show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega, zpow_natCast, zpow_natCast]
  exact ⟨hl, hu⟩

/-- Lower exponential bound $\alpha^{k-2} \le \mathcal{P}_k$ valid for every $k \in \mathbb{N}$. -/
theorem padovan_lower_exp_bound (k : ℕ) :
    padovanAlpha ^ ((k : ℤ) - 2) ≤ (padovan k : ℝ) := by
  rcases le_or_gt 4 k with hk | hk
  · exact (padovan_exp_bounds hk).1
  · have h1 := one_lt_padovanAlpha
    have hb := padovanAlpha_bounds
    interval_cases k
    · norm_num; exact inv_le_one_of_one_le₀ (by nlinarith)
    · norm_num; exact inv_le_one_of_one_le₀ h1.le
    · norm_num
    · rw [show padovan 3 = 2 by decide]; norm_num; linarith

/-- Binet's formula $F_k = (\delta^k - \eta^k) / \sqrt{5}$ for the Fibonacci sequence, where
$\delta = (1 + \sqrt{5}) / 2$ and $\eta = (1 - \sqrt{5}) / 2$. -/
theorem fib_binet (k : ℕ) :
    (Nat.fib k : ℝ) = (Real.goldenRatio ^ k - Real.goldenConj ^ k) / Real.sqrt 5 :=
  Real.coe_fib_eq k

/-- Two-sided integer-power bounds $\delta^{k-2} \le F_k \le \delta^{k-1}$ for all positive
integers $k \ge 1$. -/
theorem fib_exp_bounds {k : ℕ} (hk : 1 ≤ k) :
    Real.goldenRatio ^ ((k : ℤ) - 2) ≤ (Nat.fib k : ℝ) ∧
      (Nat.fib k : ℝ) ≤ Real.goldenRatio ^ ((k : ℤ) - 1) := by
  induction k using Nat.strong_induction_on with
  | ind n ih =>
    have h1 : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
    have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
    have hsq : Real.goldenRatio ^ 2 = Real.goldenRatio + 1 := Real.goldenRatio_sq
    match n with
    | 0 => omega
    | 1 =>
      rw [show ((1 : ℕ) : ℤ) - 2 = -1 by omega, show ((1 : ℕ) : ℤ) - 1 = 0 by omega,
        zpow_neg_one, zpow_zero, Nat.fib_one, Nat.cast_one]
      exact ⟨inv_le_one_of_one_le₀ h1.le, le_rfl⟩
    | 2 => norm_num; exact h1.le
    | m + 3 =>
      obtain ⟨hl1, hu1⟩ := ih (m + 2) (by omega) (by omega)
      obtain ⟨hl0, hu0⟩ := ih (m + 1) (by omega) (by omega)
      have hrec : (Nat.fib (m + 3) : ℝ) = Nat.fib (m + 1) + Nat.fib (m + 2) := by
        exact_mod_cast Nat.fib_add_two
      have heq1 : Real.goldenRatio ^ (((m + 3 : ℕ) : ℤ) - 2) =
          Real.goldenRatio ^ (((m + 2 : ℕ) : ℤ) - 2) +
            Real.goldenRatio ^ (((m + 1 : ℕ) : ℤ) - 2) := by
        rw [show ((m + 3 : ℕ) : ℤ) - 2 = ((m + 1 : ℕ) : ℤ) by omega,
          show ((m + 2 : ℕ) : ℤ) - 2 = (m : ℤ) by omega,
          show ((m + 1 : ℕ) : ℤ) - 2 = (m : ℤ) - 1 by omega,
          zpow_natCast, zpow_natCast, sub_eq_add_neg, zpow_add₀ hpos.ne', zpow_natCast,
          zpow_neg_one]
        apply mul_right_cancel₀ hpos.ne'
        rw [add_mul, mul_assoc, inv_mul_cancel₀ hpos.ne']
        linear_combination Real.goldenRatio ^ m * hsq
      have heq2 : Real.goldenRatio ^ (((m + 3 : ℕ) : ℤ) - 1) =
          Real.goldenRatio ^ (((m + 2 : ℕ) : ℤ) - 1) +
            Real.goldenRatio ^ (((m + 1 : ℕ) : ℤ) - 1) := by
        rw [show ((m + 3 : ℕ) : ℤ) - 1 = ((m + 2 : ℕ) : ℤ) by omega,
          show ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) by omega,
          show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega,
          zpow_natCast, zpow_natCast, zpow_natCast]
        linear_combination Real.goldenRatio ^ m * hsq
      rw [hrec, heq1, heq2]
      constructor <;> linarith

end Papers.arxiv_2207_11331

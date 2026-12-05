module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Applications of a class
   of transformations of complex sequences", arXiv:2212.13305, https://arxiv.org/abs/2212.13305.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_13305.FourThreeAnalytic
import Papers.arxiv_2212_13305.MishevTransform
import PaperLib.Analysis.SpecialFunctions.CentralBinom
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Ramanujan's Series for `2 / π` and Hypergeometric Examples

This module derives Ramanujan's series for `2 / π` (Theorem `\label{maintheorem}` and Equations
`\label{preciselysame}`) together with Examples 1 and 2 of Section 3
(including the exotic `₄F₃(-1) = 2 √2 / 3` evaluation) from John M. Campbell,
*"Applications of a class of transformations of complex sequences"* (`arXiv:2212.13305`).

All results are proved unconditionally under standard Lean axioms. Because Ramanujan's series
has terms of order `n^{-1/2}` and is only conditionally convergent, Theorem `\label{maintheorem}`
and Equation `\label{preciselysame}` are stated via convergence of partial sums (`Tendsto`),
whereas the exotic evaluation in Example 2 has convergence excess `13 / 4 > 1` and is proved in
both `HasSum` and `Hypergeometric.generalized` forms.

## Main declarations

* `Papers.arxiv_2212_13305.ascPochhammer_five_fourth_div_one_fourth`: Pochhammer ratio
  `(5 / 4)_n / (1 / 4)_n = 4n + 1`.
* `Papers.arxiv_2212_13305.generalizedCoeff_ramanujan_eq`: identification of the `n`-th term of
  `₄F₃[1/2, 1/2, 1/2, 5/4; 1/4, 1, 1; -1]` with `(-1 / 64)^n C(2n, n)^3 (4n + 1)`.
* `Papers.arxiv_2212_13305.preciselysame_real`,
  `Papers.arxiv_2212_13305.preciselysame_complex`: Equation `\label{preciselysame}`.
* `Papers.arxiv_2212_13305.theorem_maintheorem`: Theorem `\label{maintheorem}` / Equation
  `\label{mainRamanujan}` (`∑_{n=0}^∞ (-1/64)^n C(2n, n)^3 (4n + 1) = 2 / π`).
* `Papers.arxiv_2212_13305.example1_real`, `Papers.arxiv_2212_13305.example1_complex`,
  `Papers.arxiv_2212_13305.example1_nat`: Section 3, Example 1 (`b = 2`).
* `Papers.arxiv_2212_13305.example2_real`, `Papers.arxiv_2212_13305.example2_complex`,
  `Papers.arxiv_2212_13305.example2_nat`: Section 3, Example 2 (`b = 3 / 2`).
* `Papers.arxiv_2212_13305.example2_exotic_hasSum_complex`,
  `Papers.arxiv_2212_13305.example2_exotic_generalized_complex`,
  `Papers.arxiv_2212_13305.example2_exotic_hasSum`,
  `Papers.arxiv_2212_13305.example2_exotic_generalized`: the `a = 1 / 4, n = 1 / 4`
  exotic evaluation `₄F₃[-1/4, -1/4, 1/4, 9/8; 1/8, 3/2, 3/2; -1] = 2 √2 / 3`.

## Source correspondence

Formalizes `ComplexV8.tex` (`arXiv:2212.13305`):
* Section 1 and Section 2.
* Section 3, Example 1 (`x_ℓ = 1 / (ℓ! (ℓ + 1)!)`) and Example 2 (`x_ℓ = 1 / (ℓ! (ℓ + 1/2)!)`,
  including the exotic evaluation `2 √2 / 3`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2212_13305

open Filter Finset Topology

/-! ### 1. Pochhammer, Gamma, and Central-Binomial Bridge -/

private lemma ascPochhammer_eval_one_eq_factorial {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K k).eval (1 : K) = (k.factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ]
    push_cast
    ring

private lemma ascPochhammer_eval_two_eq_factorial {K : Type*} [CommRing K] (k : ℕ) :
    (ascPochhammer K k).eval (2 : K) = ((k + 1).factorial : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
    push_cast
    ring

private lemma ascPochhammer_eval_one_fourth_pos (n : ℕ) :
    0 < (ascPochhammer ℝ n).eval (1 / 4 : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval]
    positivity

private lemma ascPochhammer_ofReal (x : ℝ) (k : ℕ) :
    (((ascPochhammer ℝ k).eval x : ℝ) : ℂ) = (ascPochhammer ℂ k).eval (x : ℂ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, Complex.ofReal_mul, ih]
    push_cast
    rfl

private lemma generalizedCoeff_ofReal_four_three (a₀ a₁ a₂ a₃ b₀ b₁ b₂ z : ℝ) (k : ℕ) :
    Hypergeometric.generalizedCoeff
        ![(a₀ : ℂ), (a₁ : ℂ), (a₂ : ℂ), (a₃ : ℂ)]
        ![(b₀ : ℂ), (b₁ : ℂ), (b₂ : ℂ)] (z : ℂ) k =
      ((Hypergeometric.generalizedCoeff
        ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂] z k : ℝ) : ℂ) := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  push_cast
  simp only [ascPochhammer_ofReal]

private lemma gamma_three_halves_real :
    Real.Gamma (3 / 2 : ℝ) = Real.sqrt Real.pi / 2 := by
  rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
    Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

private lemma gamma_three_halves_complex :
    Complex.Gamma (3 / 2 : ℂ) = (Real.sqrt Real.pi : ℂ) / 2 := by
  rw [show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.Gamma_ofReal,
    gamma_three_halves_real]
  push_cast
  rfl

private lemma ascPochhammer_three_halves_mul_gamma (n : ℕ) :
    (ascPochhammer ℂ n).eval (3 / 2 : ℂ) * Complex.Gamma (3 / 2 : ℂ) =
      Complex.Gamma ((n : ℂ) + 3 / 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : (n : ℂ) + 3 / 2 ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      simp only [Complex.add_re, Complex.natCast_re, Complex.div_ofNat_re, Complex.re_ofNat,
        Complex.zero_re] at hre
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [ascPochhammer_succ_eval, mul_right_comm, ih,
      show (((n + 1 : ℕ) : ℂ) + 3 / 2) = ((n : ℂ) + 3 / 2) + 1 by push_cast; ring,
      Complex.Gamma_add_one _ hne]
    ring

/-- Rising-Pochhammer ratio `(5 / 4)_n / (1 / 4)_n = 4n + 1`. -/
theorem ascPochhammer_five_fourth_div_one_fourth (n : ℕ) :
    (ascPochhammer ℝ n).eval (5 / 4 : ℝ) / (ascPochhammer ℝ n).eval (1 / 4 : ℝ) =
      4 * (n : ℝ) + 1 := by
  have hmul : (ascPochhammer ℝ n).eval (5 / 4 : ℝ) =
      (4 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 4 : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]
      push_cast
      ring
  rw [hmul, mul_div_cancel_right₀ _ (ascPochhammer_eval_one_fourth_pos n).ne']

/-- Identification of the `n`-th coefficient of `₄F₃[1/2, 1/2, 1/2, 5/4; 1/4, 1, 1; -1]` with
Ramanujan's summand `(-1 / 64)^n C(2n, n)^3 (4n + 1)`. -/
theorem generalizedCoeff_ramanujan_eq (n : ℕ) :
    Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 1 / 2, 5 / 4] ![1 / 4, 1, 1] (-1 : ℝ) n =
      (-(1 / 64 : ℝ)) ^ n * ((Nat.choose (2 * n) n : ℝ) ^ 3) * (4 * (n : ℝ) + 1) := by
  have hcb : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n.factorial : ℝ) =
      (Nat.choose (2 * n) n : ℝ) / 4 ^ n := by
    rw [← Real.centralBinomHalf_eq_ascPochhammer_div_factorial, Real.centralBinomHalf_def,
      Nat.centralBinom_eq_two_mul_choose]
  have hrat : (ascPochhammer ℝ n).eval (5 / 4 : ℝ) / (ascPochhammer ℝ n).eval (1 / 4 : ℝ) =
      4 * (n : ℝ) + 1 := ascPochhammer_five_fourth_div_one_fourth n
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hp : (ascPochhammer ℝ n).eval (1 / 4 : ℝ) ≠ 0 :=
    (ascPochhammer_eval_one_fourth_pos n).ne'
  have hpow : (-(1 / 64 : ℝ)) ^ n = (-1 : ℝ) ^ n / (4 ^ n : ℝ) ^ 3 := by
    rw [show -(1 / 64 : ℝ) = (-1 : ℝ) / 4 ^ 3 by norm_num, div_pow, ← pow_mul, mul_comm 3 n,
      pow_mul]
  rw [Hypergeometric.generalizedCoeff_def, Fin.prod_univ_four, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
    ascPochhammer_eval_one_eq_factorial]
  have hsplit :
      (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) *
          (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (ascPochhammer ℝ n).eval (5 / 4 : ℝ) *
          (-1 : ℝ) ^ n /
        ((n.factorial : ℝ) * ((ascPochhammer ℝ n).eval (1 / 4 : ℝ) * (n.factorial : ℝ) *
          (n.factorial : ℝ))) =
      ((ascPochhammer ℝ n).eval (1 / 2 : ℝ) / (n.factorial : ℝ)) ^ 3 *
        ((ascPochhammer ℝ n).eval (5 / 4 : ℝ) / (ascPochhammer ℝ n).eval (1 / 4 : ℝ)) *
        (-1 : ℝ) ^ n := by
    field_simp [hfac, hp]
  rw [hsplit, hcb, hrat, hpow, div_pow]
  ring

private lemma generalizedCoeff_four_three_prod_eq {K : Type*} [Field K]
    (a₀ a₁ a₂ a₃ a₀' a₁' a₂' a₃' b₀ b₁ b₂ b₀' b₁' b₂' z : K) (k : ℕ)
    (hnum : (ascPochhammer K k).eval a₀ * (ascPochhammer K k).eval a₁ *
        (ascPochhammer K k).eval a₂ * (ascPochhammer K k).eval a₃ =
      (ascPochhammer K k).eval a₀' * (ascPochhammer K k).eval a₁' *
        (ascPochhammer K k).eval a₂' * (ascPochhammer K k).eval a₃')
    (hden : (ascPochhammer K k).eval b₀ * (ascPochhammer K k).eval b₁ *
        (ascPochhammer K k).eval b₂ =
      (ascPochhammer K k).eval b₀' * (ascPochhammer K k).eval b₁' *
        (ascPochhammer K k).eval b₂') :
    Hypergeometric.generalizedCoeff ![a₀, a₁, a₂, a₃] ![b₀, b₁, b₂] z k =
      Hypergeometric.generalizedCoeff ![a₀', a₁', a₂', a₃'] ![b₀', b₁', b₂'] z k := by
  rw [Hypergeometric.generalizedCoeff_def, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_four, Fin.prod_univ_four, Fin.prod_univ_three, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, hnum, hden]

private lemma generalizedCoeff_example1_eq {K : Type*} [Field K] (a n : K) (k : ℕ) :
    Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - 2 + 1] ![2, a / 2, 1 + a + n] (-1 : K) k =
      Hypergeometric.generalizedCoeff
        ![a, a - 1, -n, 1 + a / 2] ![2, a / 2, n + a + 1] (-1 : K) k :=
  generalizedCoeff_four_three_prod_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (-1 : K) k
    (by rw [show a - 2 + 1 = a - 1 by ring, show a / 2 + 1 = 1 + a / 2 by ring]; ring)
    (by rw [show 1 + a + n = n + a + 1 by ring])

private lemma generalizedCoeff_example2_eq {K : Type*} [Field K] [CharZero K] (a n : K)
    (k : ℕ) :
    Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - 3 / 2 + 1] ![3 / 2, a / 2, 1 + a + n] (-1 : K) k =
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - 1 / 2] ![3 / 2, a / 2, a + n + 1] (-1 : K) k :=
  generalizedCoeff_four_three_prod_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (-1 : K) k
    (by
      rw [show a - 3 / 2 + 1 = a - 1 / 2 by
        have h2 : (2 : K) ≠ 0 := two_ne_zero; field_simp; ring])
    (by rw [show 1 + a + n = a + n + 1 by ring])

/-! ### 2. Equation `\label{preciselysame}` and Theorem `\label{maintheorem}` -/

/-- **Equation `\label{preciselysame}` (real form)**: specializing Equation
`\label{generalizedZeilberger}` at `a = 1 / 2`, `n = -1 / 2` gives
`₄F₃[1/2, 1/2, 1/2, 5/4; 1/4, 1, 1; -1] = 2 / π`. -/
theorem preciselysame_real :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 1 / 2, 5 / 4] ![1 / 4, 1, 1] (-1 : ℝ) k)
      atTop (𝓝 (2 / Real.pi)) := by
  have ha2 : ∀ m : ℕ, (1 / 2 : ℝ) / 2 + (m : ℝ) ≠ 0 := fun m ↦ by positivity
  have han : ∀ m : ℕ, 1 + (1 / 2 : ℝ) + -(1 / 2 : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv : (0 : ℝ) < 2 - (1 / 2 : ℝ) + 2 * -(1 / 2 : ℝ) := by norm_num
  have h := generalizedZeilberger_real ha2 han hconv
  have hlim :
      Real.Gamma ((1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ)) /
        (Real.Gamma ((1 / 2 : ℝ) + 1) * Real.Gamma (1 + -(1 / 2 : ℝ))) = 2 / Real.pi := by
    rw [show (1 / 2 : ℝ) + 1 + -(1 / 2 : ℝ) = 1 by norm_num,
      show (1 / 2 : ℝ) + 1 = 3 / 2 by norm_num,
      show (1 : ℝ) + -(1 / 2 : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_one, gamma_three_halves_real, Real.Gamma_one_half_eq]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp [hpi]
    linarith
  rw [hlim] at h
  refine h.congr fun _ ↦ sum_congr rfl fun k _ ↦ ?_
  exact generalizedCoeff_four_three_prod_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (-1 : ℝ) k
    (by rw [show (1 : ℝ) + 1 / 2 / 2 = 5 / 4 by norm_num, neg_neg (1 / 2 : ℝ)])
    (by
      rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num,
        show -(1 / 2 : ℝ) + 1 / 2 + 1 = 1 by norm_num]
      ring)

/-- **Equation `\label{preciselysame}` (complex form)**:
`₄F₃[1/2, 1/2, 1/2, 5/4; 1/4, 1, 1; -1] = 2 / π` over `ℂ`. -/
theorem preciselysame_complex :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![1 / 2, 1 / 2, 1 / 2, 5 / 4] ![1 / 4, 1, 1] (-1 : ℂ) k)
      atTop (𝓝 (2 / (Real.pi : ℂ))) := by
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp preciselysame_real
  have hlim : (((2 / Real.pi : ℝ) : ℂ)) = 2 / (Real.pi : ℂ) := by push_cast; rfl
  rw [hlim] at h
  refine h.congr fun N ↦ ?_
  dsimp only [Function.comp]
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun k _ ↦ ?_
  have hc := generalizedCoeff_ofReal_four_three
    (1 / 2) (1 / 2) (1 / 2) (5 / 4) (1 / 4) 1 1 (-1) k
  rw [← hc]
  congr 1
  · ext i; fin_cases i <;> simp
  · ext j; fin_cases j <;> simp
  · norm_num

/-- **Theorem `\label{maintheorem}` / Equation `\label{mainRamanujan}`** (Ramanujan's series
for `2 / π`):
`∑_{n=0}^∞ (-1 / 64)^n C(2n, n)^3 (4n + 1) = 2 / π` in the sense of partial sums. -/
theorem theorem_maintheorem :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N,
      (-(1 / 64 : ℝ)) ^ n * ((Nat.choose (2 * n) n : ℝ) ^ 3) * (4 * (n : ℝ) + 1))
      atTop (𝓝 (2 / Real.pi)) :=
  preciselysame_real.congr fun _ ↦ sum_congr rfl fun n _ ↦ generalizedCoeff_ramanujan_eq n

/-! ### 3. Section 3, Example 1 (`b = 2`) -/

/-- **Example 1 (real form)**: setting `b = 2` (corresponding to `x_ℓ = 1 / (ℓ! (ℓ + 1)!)` in
Mishev's transform) in Theorem `\label{threereal}` yields
`₄F₃[a, a - 1, -n, 1 + a/2; 2, a/2, n + a + 1; -1] = Γ(a + 1 + n) / (Γ(a + 1) Γ(n + 2))`
for `0 < 4 - a + 2n`. -/
theorem example1_real {a n : ℝ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℝ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℝ) ≠ 0)
    (hconv : 0 < 4 - a + 2 * n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, a - 1, -n, 1 + a / 2] ![2, a / 2, n + a + 1] (-1 : ℝ) k)
      atTop
      (𝓝 (Real.Gamma (a + 1 + n) / (Real.Gamma (a + 1) * Real.Gamma (n + 2)))) := by
  have hb : ∀ m : ℕ, (2 : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by positivity
  have h := theorem_threereal_real hb ha2 han (by linarith)
  rw [Real.Gamma_two, mul_one, add_comm (2 : ℝ) n] at h
  exact h.congr fun _ ↦ sum_congr rfl fun k _ ↦ generalizedCoeff_example1_eq a n k

/-- **Example 1 (complex form)**: for complex `a, n` avoiding lower poles with
`0 < Re(4 - a + 2n)`,
`₄F₃[a, a - 1, -n, 1 + a/2; 2, a/2, n + a + 1; -1] = Γ(a + 1 + n) / (Γ(a + 1) Γ(n + 2))`. -/
theorem example1_complex {a n : ℂ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : 0 < (4 - a + 2 * n).re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, a - 1, -n, 1 + a / 2] ![2, a / 2, n + a + 1] (-1 : ℂ) k)
      atTop
      (𝓝 (Complex.Gamma (a + 1 + n) / (Complex.Gamma (a + 1) * Complex.Gamma (n + 2)))) := by
  have hb : ∀ m : ℕ, (2 : ℂ) + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hconv' : 0 < (2 * (2 : ℂ) - a + 2 * n).re := by
    have : (2 : ℂ) * 2 - a + 2 * n = 4 - a + 2 * n := by ring
    rwa [this]
  have h := theorem_threereal_complex hb ha2 han hconv'
  have hg2 : Complex.Gamma (2 : ℂ) = 1 := by
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.Gamma_ofReal, Real.Gamma_two]
    norm_num
  rw [hg2, mul_one, add_comm (2 : ℂ) n] at h
  exact h.congr fun _ ↦ sum_congr rfl fun k _ ↦ generalizedCoeff_example1_eq a n k

/-- **Example 1 (terminating `n : ℕ` form)**: for `a ∈ ℂ \ {0, -1, -2, ...}` and `n : ℕ`,
`₄F₃[a, a - 1, -n, 1 + a/2; 2, a/2, n + a + 1; -1] = (a + 1)_n / (n + 1)!`. -/
theorem example1_nat {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    Hypergeometric.generalized
        ![a, a - 1, -(n : ℂ), 1 + a / 2] ![2, a / 2, (n : ℂ) + a + 1] (-1 : ℂ) =
      (ascPochhammer ℂ n).eval (a + 1) / ((n + 1).factorial : ℂ) := by
  have hb : ∀ m : ℕ, (2 : ℂ) + (m : ℂ) ≠ 0 := fun m h0 ↦ by
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.re_ofNat, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have h := terminating_fourThree_eval_complex ha hb n
  have hperm :
      Hypergeometric.generalized
          ![a, a - 1, -(n : ℂ), 1 + a / 2] ![2, a / 2, (n : ℂ) + a + 1] (-1 : ℂ) =
        Hypergeometric.generalized
          ![a, -(n : ℂ), a / 2 + 1, a - 2 + 1] ![2, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) := by
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
    exact tsum_congr fun k ↦ (generalizedCoeff_example1_eq a (n : ℂ) k).symm
  rw [hperm, h, ascPochhammer_eval_two_eq_factorial]

/-! ### 4. Section 3, Example 2 (`b = 3 / 2`) and the Exotic `2 √2 / 3` Evaluation -/

/-- **Example 2 (real form)**: setting `b = 3 / 2` (corresponding to
`x_ℓ = 1 / (ℓ! (ℓ + 1/2)!)` in Mishev's transform) in Theorem `\label{threereal}` yields
`₄F₃[a, -n, a/2 + 1, a - 1/2; 3/2, a/2, a + n + 1; -1]
  = Γ(a + 1 + n) √π / (2 Γ(a + 1) Γ(n + 3/2))`
for `0 < 3 - a + 2n`. -/
theorem example2_real {a n : ℝ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℝ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℝ) ≠ 0)
    (hconv : 0 < 3 - a + 2 * n) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - 1 / 2] ![3 / 2, a / 2, a + n + 1] (-1 : ℝ) k)
      atTop
      (𝓝 (Real.Gamma (a + 1 + n) * Real.sqrt Real.pi /
        (2 * Real.Gamma (a + 1) * Real.Gamma (n + 3 / 2)))) := by
  have hb : ∀ m : ℕ, (3 / 2 : ℝ) + (m : ℝ) ≠ 0 := fun m ↦ by positivity
  have h := theorem_threereal_real hb ha2 han (by linarith)
  have hlim :
      Real.Gamma (a + 1 + n) * Real.Gamma (3 / 2 : ℝ) /
        (Real.Gamma (a + 1) * Real.Gamma (3 / 2 + n)) =
      Real.Gamma (a + 1 + n) * Real.sqrt Real.pi /
        (2 * Real.Gamma (a + 1) * Real.Gamma (n + 3 / 2)) := by
    rw [gamma_three_halves_real, add_comm (3 / 2 : ℝ) n]
    ring
  rw [hlim] at h
  exact h.congr fun _ ↦ sum_congr rfl fun k _ ↦ generalizedCoeff_example2_eq a n k

private lemma complex_add_nat_ne_zero_of_re_pos {z : ℂ} (hz : 0 < z.re) (m : ℕ) :
    z + (m : ℂ) ≠ 0 := fun h0 ↦ by
  have hre := congrArg Complex.re h0
  rw [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) m]

/-- **Example 2 (complex form)**: for complex `a, n` avoiding lower poles with
`0 < Re(3 - a + 2n)`,
`₄F₃[a, -n, a/2 + 1, a - 1/2; 3/2, a/2, a + n + 1; -1]
  = Γ(a + 1 + n) √π / (2 Γ(a + 1) Γ(n + 3/2))`. -/
theorem example2_complex {a n : ℂ}
    (ha2 : ∀ m : ℕ, a / 2 + (m : ℂ) ≠ 0) (han : ∀ m : ℕ, 1 + a + n + (m : ℂ) ≠ 0)
    (hconv : 0 < (3 - a + 2 * n).re) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ range N,
      Hypergeometric.generalizedCoeff
        ![a, -n, a / 2 + 1, a - 1 / 2] ![3 / 2, a / 2, a + n + 1] (-1 : ℂ) k)
      atTop
      (𝓝 (Complex.Gamma (a + 1 + n) * (Real.sqrt Real.pi : ℂ) /
        (2 * Complex.Gamma (a + 1) * Complex.Gamma (n + 3 / 2)))) := by
  have hb : ∀ m : ℕ, (3 / 2 : ℂ) + (m : ℂ) ≠ 0 :=
    complex_add_nat_ne_zero_of_re_pos (by norm_num)
  have hconv' : 0 < (2 * (3 / 2 : ℂ) - a + 2 * n).re := by
    have : 2 * (3 / 2 : ℂ) - a + 2 * n = 3 - a + 2 * n := by ring
    rwa [this]
  have h := theorem_threereal_complex hb ha2 han hconv'
  have hlim :
      Complex.Gamma (a + 1 + n) * Complex.Gamma (3 / 2 : ℂ) /
        (Complex.Gamma (a + 1) * Complex.Gamma (3 / 2 + n)) =
      Complex.Gamma (a + 1 + n) * (Real.sqrt Real.pi : ℂ) /
        (2 * Complex.Gamma (a + 1) * Complex.Gamma (n + 3 / 2)) := by
    rw [gamma_three_halves_complex, add_comm (3 / 2 : ℂ) n]
    ring
  rw [hlim] at h
  exact h.congr fun _ ↦ sum_congr rfl fun k _ ↦ generalizedCoeff_example2_eq a n k

/-- **Example 2 (terminating `n : ℕ` form)**: for `a ∈ ℂ \ {0, -1, -2, ...}` and `n : ℕ`,
`₄F₃[a, -n, a/2 + 1, a - 1/2; 3/2, a/2, a + n + 1; -1]
  = (a + 1)_n √π / (2 Γ(n + 3 / 2))`. -/
theorem example2_nat {a : ℂ} (ha : ∀ m : ℕ, a ≠ -(m : ℂ)) (n : ℕ) :
    Hypergeometric.generalized
        ![a, -(n : ℂ), a / 2 + 1, a - 1 / 2] ![3 / 2, a / 2, a + (n : ℂ) + 1] (-1 : ℂ) =
      (ascPochhammer ℂ n).eval (a + 1) * (Real.sqrt Real.pi : ℂ) /
        (2 * Complex.Gamma ((n : ℂ) + 3 / 2)) := by
  have hb : ∀ m : ℕ, (3 / 2 : ℂ) + (m : ℂ) ≠ 0 :=
    complex_add_nat_ne_zero_of_re_pos (by norm_num)
  have h := terminating_fourThree_eval_complex ha hb n
  have hperm :
      Hypergeometric.generalized
          ![a, -(n : ℂ), a / 2 + 1, a - 1 / 2] ![3 / 2, a / 2, a + (n : ℂ) + 1] (-1 : ℂ) =
        Hypergeometric.generalized
          ![a, -(n : ℂ), a / 2 + 1, a - 3 / 2 + 1]
          ![3 / 2, a / 2, 1 + a + (n : ℂ)] (-1 : ℂ) := by
    rw [Hypergeometric.generalized_def, Hypergeometric.generalized_def]
    exact tsum_congr fun k ↦ (generalizedCoeff_example2_eq a (n : ℂ) k).symm
  have hgn : Complex.Gamma ((n : ℂ) + 3 / 2) ≠ 0 := by
    rw [show (n : ℂ) + 3 / 2 = (((n : ℝ) + 3 / 2 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hpoch_ne : (ascPochhammer ℂ n).eval (3 / 2 : ℂ) ≠ 0 := by
    intro h0
    have := ascPochhammer_three_halves_mul_gamma n
    rw [h0, zero_mul] at this
    exact hgn this.symm
  have hrel := ascPochhammer_three_halves_mul_gamma n
  rw [gamma_three_halves_complex] at hrel
  have hsqrt_ne : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [hperm, h, ← hrel]
  field_simp [hpoch_ne, hsqrt_ne]

private lemma gamma_exotic_ratio_real :
    Real.Gamma (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) /
      (Real.Gamma (5 / 4 : ℝ) * Real.Gamma (7 / 4 : ℝ)) = 2 * Real.sqrt 2 / 3 := by
  have hrefl : Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ) = Real.sqrt 2 * Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4 : ℝ)
    rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num,
      show Real.pi * (1 / 4 : ℝ) = Real.pi / 4 by ring, Real.sin_pi_div_four] at h
    rw [h]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs2]
    linarith
  have hden : Real.Gamma (5 / 4 : ℝ) * Real.Gamma (7 / 4 : ℝ) =
      3 * Real.sqrt 2 * Real.pi / 16 := by
    rw [show (5 / 4 : ℝ) = (1 / 4 : ℝ) + 1 by norm_num,
      show (7 / 4 : ℝ) = (3 / 4 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 4 : ℝ) ≠ 0),
      Real.Gamma_add_one (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    calc (1 / 4 : ℝ) * Real.Gamma (1 / 4 : ℝ) * ((3 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ))
        = (3 / 16 : ℝ) * (Real.Gamma (1 / 4 : ℝ) * Real.Gamma (3 / 4 : ℝ)) := by ring
      _ = (3 / 16 : ℝ) * (Real.sqrt 2 * Real.pi) := by rw [hrefl]
      _ = 3 * Real.sqrt 2 * Real.pi / 16 := by ring
  have hnum : Real.Gamma (3 / 2 : ℝ) * Real.Gamma (3 / 2 : ℝ) = Real.pi / 4 := by
    rw [gamma_three_halves_real]
    have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
      Real.mul_self_sqrt Real.pi_pos.le
    calc Real.sqrt Real.pi / 2 * (Real.sqrt Real.pi / 2)
        = (Real.sqrt Real.pi * Real.sqrt Real.pi) / 4 := by ring
      _ = Real.pi / 4 := by rw [hsq]
  rw [hnum, hden]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [hpi, hs2]
  nlinarith

/-- **Example 2 exotic evaluation (complex `HasSum` form)**: setting `a = 1 / 4`, `n = 1 / 4`,
`b = 3 / 2` in Theorem `\label{threereal}` (`2b - a + 2n = 13 / 4 > 1`) gives the absolutely
convergent evaluation `₄F₃[-1/4, -1/4, 1/4, 9/8; 1/8, 3/2, 3/2; -1] = 2 √2 / 3` over `ℂ`. -/
theorem example2_exotic_hasSum_complex :
    HasSum (Hypergeometric.generalizedCoeff
        ![-(1 / 4 : ℂ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℂ))
      ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) := by
  have hb : ∀ m : ℕ, (3 / 2 : ℂ) + (m : ℂ) ≠ 0 :=
    complex_add_nat_ne_zero_of_re_pos (by norm_num)
  have ha2 : ∀ m : ℕ, (1 / 4 : ℂ) / 2 + (m : ℂ) ≠ 0 :=
    complex_add_nat_ne_zero_of_re_pos (by simp)
  have han : ∀ m : ℕ, 1 + (1 / 4 : ℂ) + (1 / 4 : ℂ) + (m : ℂ) ≠ 0 :=
    complex_add_nat_ne_zero_of_re_pos (by simp; norm_num)
  have hconv : (1 : ℝ) < (2 * (3 / 2 : ℂ) - (1 / 4 : ℂ) + 2 * (1 / 4 : ℂ)).re := by
    have : 2 * (3 / 2 : ℂ) - (1 / 4 : ℂ) + 2 * (1 / 4 : ℂ) = ((13 / 4 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
    norm_num
  have h := theorem_threereal_hasSum hb ha2 han hconv
  have hlim :
      Complex.Gamma ((1 / 4 : ℂ) + 1 + 1 / 4) * Complex.Gamma (3 / 2 : ℂ) /
        (Complex.Gamma ((1 / 4 : ℂ) + 1) * Complex.Gamma ((3 / 2 : ℂ) + 1 / 4)) =
      ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) := by
    rw [show (1 / 4 : ℂ) + 1 + 1 / 4 = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 4 : ℂ) + 1 = ((5 / 4 : ℝ) : ℂ) by push_cast; ring,
      show ((3 / 2 : ℝ) : ℂ) + 1 / 4 = ((7 / 4 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      ← gamma_exotic_ratio_real]
    push_cast
    rfl
  rw [hlim] at h
  refine h.congr_fun fun k ↦ ?_
  exact generalizedCoeff_four_three_prod_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ (-1 : ℂ) k
    (by
      rw [show (1 / 4 : ℂ) / 2 + 1 = 9 / 8 by norm_num,
        show (1 / 4 : ℂ) - 3 / 2 + 1 = -(1 / 4 : ℂ) by norm_num]
      ring)
    (by
      rw [show (1 / 4 : ℂ) / 2 = 1 / 8 by norm_num,
        show (1 : ℂ) + 1 / 4 + 1 / 4 = 3 / 2 by norm_num]
      ring)

/-- **Example 2 exotic evaluation (complex `Hypergeometric.generalized` form)**:
`₄F₃[-1/4, -1/4, 1/4, 9/8; 1/8, 3/2, 3/2; -1] = 2 √2 / 3` over `ℂ`. -/
theorem example2_exotic_generalized_complex :
    Hypergeometric.generalized
        ![-(1 / 4 : ℂ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℂ) =
      ((2 * Real.sqrt 2 / 3 : ℝ) : ℂ) := by
  rw [Hypergeometric.generalized_def]
  exact example2_exotic_hasSum_complex.tsum_eq

/-- **Example 2 exotic evaluation (real `HasSum` form)**: setting `a = 1 / 4`, `n = 1 / 4` in
Example 2 (`b = 3 / 2`, where `2b - a + 2n = 13 / 4 > 1`) gives the absolutely convergent
evaluation `₄F₃[-1/4, -1/4, 1/4, 9/8; 1/8, 3/2, 3/2; -1] = 2 √2 / 3`. -/
theorem example2_exotic_hasSum :
    HasSum (Hypergeometric.generalizedCoeff
        ![-(1 / 4 : ℝ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℝ))
      (2 * Real.sqrt 2 / 3) := by
  have h := Complex.hasSum_re example2_exotic_hasSum_complex
  rw [Complex.ofReal_re] at h
  refine h.congr_fun fun k ↦ ?_
  have hc := generalizedCoeff_ofReal_four_three
    (-(1 / 4)) (-(1 / 4)) (1 / 4) (9 / 8) (1 / 8) (3 / 2) (3 / 2) (-1) k
  have hcast :
      Hypergeometric.generalizedCoeff
          ![-(1 / 4 : ℂ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℂ) k =
        ((Hypergeometric.generalizedCoeff
          ![-(1 / 4 : ℝ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℝ) k : ℝ) : ℂ) := by
    rw [← hc]
    congr 1
    · ext i; fin_cases i <;> simp
    · ext j; fin_cases j <;> simp
    · norm_num
  rw [hcast, Complex.ofReal_re]

/-- **Example 2 exotic evaluation (real `Hypergeometric.generalized` form)**:
`₄F₃[-1/4, -1/4, 1/4, 9/8; 1/8, 3/2, 3/2; -1] = 2 √2 / 3`. -/
theorem example2_exotic_generalized :
    Hypergeometric.generalized
        ![-(1 / 4 : ℝ), -(1 / 4), 1 / 4, 9 / 8] ![1 / 8, 3 / 2, 3 / 2] (-1 : ℝ) =
      2 * Real.sqrt 2 / 3 := by
  rw [Hypergeometric.generalized_def]
  exact example2_exotic_hasSum.tsum_eq

end Papers.arxiv_2212_13305

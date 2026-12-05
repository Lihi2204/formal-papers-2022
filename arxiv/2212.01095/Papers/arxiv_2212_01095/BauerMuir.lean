module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henri Cohen, "Elementary Continued
   Fractions for Linear Combinations of Zeta and L Values", arXiv:2212.01095,
   https://arxiv.org/abs/2212.01095v1. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2212_01095.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.ComputeDegree

/-!
# Bauer–Muir Acceleration and Base Polygamma Continued Fractions

Bauer–Muir continued-fraction acceleration, continuant and convergent-difference identities,
convex-combination and vanishing-difference limit-transfer criteria, source discrepancy witnesses,
and elementary convergence proofs for the base trigamma $\psi'(z)$ and tetragamma $\psi''(z)$
continued fractions for all real $z > 1/2$, for Henri Cohen, *Elementary Continued Fractions for
Linear Combinations of Zeta and $L$ Values* (`arXiv:2212.01095v1`), formalized in Lean with
standard axioms.

## Main declarations

- `bauerMuirR`, `bauerMuirD`, `bauerMuirA`, `bauerMuirB`, `bauerMuirCF`: Bauer–Muir auxiliary
  quantities and accelerated continued fraction on `GenContFract K`, together with
  `bauerMuirCF_of_const_d` and `bauerMuirCF_eq_polyCF_of_const_d` for constant $d(n)$.
- `bauerMuirCF_nums`, `bauerMuirCF_dens`, `bauerMuirCF_nums_of_R_one_eq_one`,
  `bauerMuirCF_dens_of_R_one_eq_one`: exact scaled continuant identities
  $(P(n), Q(n)) = R(1)^{-1}\big((p(n + 1), q(n + 1)) + r(n + 1)(p(n), q(n))\big)$ for all $n \ge 0$.
- `bauerMuirCF_convs_sub_convs`, `convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero`,
  `convergesTo_bauerMuirCF_iff_of_det_tendsto_zero`, `ConvergesTo.bauerMuirCF_of_nonneg`:
  exact convergent-difference formula and limit-transfer theorems.
- `bauerMuir_d_typo_counterexample`, `bauerMuir_unscaled_continuants_counterexample`,
  `bauerMuir_limit_ne_counterexample`: concrete counterexample witnesses on `[[0, 1], [1, n^2]]`.
- `trigammaBaseCF`, `convergesTo_trigammaBaseCF`: convergence of
  `[[0, (2z - 1)(2n - 1)], [2, n^4]]` to $\psi'(z)$ (`Real.polygamma 1 z`) for all $z > 1/2$.
- `tetragammaBaseCF`, `convergesTo_tetragammaBaseCF`: convergence of
  `[[0, (2n - 1)(n^2 - n + 1 + 2z(z - 1))], [-2, -n^6]]` to $\psi''(z)$ (`Real.polygamma 2 z`)
  for all $z > 1/2$.

## Source correspondence

- `main.tex` lines 462–483 (Section 5, Bauer–Muir Acceleration and Proposition 5.1):
  `bauerMuirR`, `bauerMuirD`, `bauerMuirA`, `bauerMuirB`, `bauerMuirCF`, `bauerMuirCF_of_const_d`,
  `bauerMuirCF_nums`, `bauerMuirCF_dens`, `bauerMuirCF_convs_sub_convs`,
  `convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero`, `ConvergesTo.bauerMuirCF_of_nonneg`.
- `main.tex` lines 416–418 (Section 4, base $\psi'(z)$ continued fraction):
  `trigammaBaseCF`, `hasBidegreeAtMost_trigammaBaseCF`, `trigammaBaseCF_dens_pos`,
  `convergesTo_trigammaBaseCF`.
- `main.tex` lines 437–439 (Section 4, base $\psi''(z)$ continued fraction):
  `tetragammaBaseCF`, `hasBidegreeAtMost_tetragammaBaseCF`, `tetragammaBaseCF_dens_pos`,
  `convergesTo_tetragammaBaseCF`.

## Formalization Notes

- On `main.tex` line 465 (`arXiv:2212.01095v1`), the secondary expansion of
  $d(n) = r(n) R(n + 1) - b(n)$ prints $r(n)(a(n + 1) + b(n + 1)) - b(n)$ in place of
  $r(n)(a(n + 1) + r(n + 1)) - b(n)$ (`bauerMuir_d_typo_counterexample`).
- On `main.tex` line 480 (`arXiv:2212.01095v1`), Proposition 5.1 omits the overall scaling factor
  $R(1)^{-1}$ in $(P(n), Q(n)) = R(1)^{-1}\big((p(n + 1), q(n + 1)) + r(n + 1)(p(n), q(n))\big)$
  when $R(1) \neq 1$ (`bauerMuir_unscaled_continuants_counterexample`); the scaled formula holds
  for every $n \ge 0$ (`bauerMuirCF_nums`, `bauerMuirCF_dens`), and simplifies to the unscaled
  formula when $R(1) = 1$ (`bauerMuirCF_nums_of_R_one_eq_one`, `bauerMuirCF_dens_of_R_one_eq_one`).
- On `main.tex` lines 481–482 (`arXiv:2212.01095v1`), joint convergence of $p(n)/q(n)$ and
  $P(n)/Q(n)$ under $R(1) \neq 0$ and $\forall n \ge 1,\, d(n) \neq 0$ does not alone imply
  equality of their limits when $q(n + 1) + r(n + 1) q(n)$ has cancellation
  (`bauerMuir_limit_ne_counterexample`, where $p(n)/q(n) \to \log 2$ while
  $P(n)/Q(n) \to 1 + \log 2$). Equality holds whenever $P(n)/Q(n) - p(n)/q(n) \to 0$
  (`convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero`) and automatically whenever
  $q(n) > 0$ and $r(n + 1) \ge 0$ eventually (`ConvergesTo.bauerMuirCF_of_nonneg`).
-/

public section

open Filter Finset Polynomial
open scoped Topology

namespace Papers.arxiv_2212_01095

/-! ### 1. Bauer–Muir Acceleration and Continuant Identities -/

section BauerMuirField

variable {K : Type*} [Field K]

/-- Auxiliary Bauer–Muir sum $R(n) = a(n) + r(n)$. -/
def bauerMuirR (a r : ℕ → K) (n : ℕ) : K := a n + r n
/-- Definitional unfolding of `bauerMuirR`. -/
theorem bauerMuirR_def (a r : ℕ → K) (n : ℕ) : bauerMuirR a r n = a n + r n := by rfl

/-- Auxiliary Bauer–Muir quantity $d(n) = r(n) R(n + 1) - b(n)$. -/
def bauerMuirD (a b r : ℕ → K) (n : ℕ) : K := r n * bauerMuirR a r (n + 1) - b n
/-- Definitional unfolding of `bauerMuirD`. -/
theorem bauerMuirD_def (a b r : ℕ → K) (n : ℕ) :
    bauerMuirD a b r n = r n * bauerMuirR a r (n + 1) - b n := by rfl

/-- Partial-denominator sequence $A(n)$ of Bauer–Muir acceleration. -/
def bauerMuirA (a b r : ℕ → K) : ℕ → K
  | 0 => a 0 + b 0 / bauerMuirR a r 1
  | 1 => (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1
  | n + 2 =>
      bauerMuirR a r (n + 3) - r (n + 1) * (bauerMuirD a b r (n + 2) / bauerMuirD a b r (n + 1))
/-- Definitional unfolding of `bauerMuirA`. -/
theorem bauerMuirA_def (a b r : ℕ → K) (n : ℕ) :
    bauerMuirA a b r n =
      match n with
      | 0 => a 0 + b 0 / bauerMuirR a r 1
      | 1 => (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1
      | m + 2 =>
          bauerMuirR a r (m + 3) -
            r (m + 1) * (bauerMuirD a b r (m + 2) / bauerMuirD a b r (m + 1)) := by rfl
/-- Zeroth entry $A(0) = a(0) + b(0) / R(1)$ of `bauerMuirA`. -/
@[simp, grind =]
theorem bauerMuirA_zero (a b r : ℕ → K) :
    bauerMuirA a b r 0 = a 0 + b 0 / bauerMuirR a r 1 := by rfl
/-- First entry $A(1) = (a(1) R(2) + b(1)) / R(1)$ of `bauerMuirA`. -/
@[simp, grind =]
theorem bauerMuirA_one (a b r : ℕ → K) :
    bauerMuirA a b r 1 = (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1 := by rfl
/-- Entry $A(n + 2) = R(n + 3) - r(n + 1) (d(n + 2) / d(n + 1))$ of `bauerMuirA`. -/
@[simp, grind =]
theorem bauerMuirA_add_two (a b r : ℕ → K) (n : ℕ) :
    bauerMuirA a b r (n + 2) =
      bauerMuirR a r (n + 3) -
        r (n + 1) * (bauerMuirD a b r (n + 2) / bauerMuirD a b r (n + 1)) := by rfl

/-- Partial-numerator sequence $B(n)$ of Bauer–Muir acceleration. -/
def bauerMuirB (a b r : ℕ → K) : ℕ → K
  | 0 => b 0 * bauerMuirD a b r 1 / (bauerMuirR a r 1) ^ 2
  | n + 1 => b (n + 1) * (bauerMuirD a b r (n + 2) / bauerMuirD a b r (n + 1))
/-- Definitional unfolding of `bauerMuirB`. -/
theorem bauerMuirB_def (a b r : ℕ → K) (n : ℕ) :
    bauerMuirB a b r n =
      match n with
      | 0 => b 0 * bauerMuirD a b r 1 / (bauerMuirR a r 1) ^ 2
      | m + 1 => b (m + 1) * (bauerMuirD a b r (m + 2) / bauerMuirD a b r (m + 1)) := by rfl
/-- Zeroth entry $B(0) = b(0) d(1) / R(1)^2$ of `bauerMuirB`. -/
@[simp, grind =]
theorem bauerMuirB_zero (a b r : ℕ → K) :
    bauerMuirB a b r 0 = b 0 * bauerMuirD a b r 1 / (bauerMuirR a r 1) ^ 2 := by rfl
/-- Successor entry $B(n + 1) = b(n + 1) (d(n + 2) / d(n + 1))$ of `bauerMuirB`. -/
@[simp, grind =]
theorem bauerMuirB_succ (a b r : ℕ → K) (n : ℕ) :
    bauerMuirB a b r (n + 1) =
      b (n + 1) * (bauerMuirD a b r (n + 2) / bauerMuirD a b r (n + 1)) := by rfl

/-- Bauer–Muir accelerated continued fraction `cohenCF (bauerMuirA a b r) (bauerMuirB a b r)`. -/
def bauerMuirCF (a b r : ℕ → K) : GenContFract K :=
  cohenCF (bauerMuirA a b r) (bauerMuirB a b r)
/-- Definitional unfolding of `bauerMuirCF`. -/
theorem bauerMuirCF_def (a b r : ℕ → K) :
    bauerMuirCF a b r = cohenCF (bauerMuirA a b r) (bauerMuirB a b r) := by rfl

/-- When $d(n) = c \neq 0$ is constant for $n \ge 1$, `bauerMuirA a b r (n + 2)` simplifies to
$R(n + 3) - r(n + 1)$. -/
theorem bauerMuirA_add_two_of_const_d {a b r : ℕ → K} {c : K} (hc : c ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) (n : ℕ) :
    bauerMuirA a b r (n + 2) = bauerMuirR a r (n + 3) - r (n + 1) := by
  rw [bauerMuirA_add_two, hd (n + 2) (by omega), hd (n + 1) (by omega), div_self hc, mul_one]

/-- When $d(n) = c$ for $n \ge 1$, `bauerMuirB a b r 0` simplifies to $b(0) c / R(1)^2$. -/
theorem bauerMuirB_zero_of_const_d {a b r : ℕ → K} {c : K}
    (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) :
    bauerMuirB a b r 0 = b 0 * c / (bauerMuirR a r 1) ^ 2 := by
  rw [bauerMuirB_zero, hd 1 le_rfl]

/-- When $d(n) = c \neq 0$ is constant for $n \ge 1$, `bauerMuirB a b r (n + 1)` simplifies to
$b(n + 1)$. -/
theorem bauerMuirB_succ_of_const_d {a b r : ℕ → K} {c : K} (hc : c ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) (n : ℕ) :
    bauerMuirB a b r (n + 1) = b (n + 1) := by
  rw [bauerMuirB_succ, hd (n + 2) (by omega), hd (n + 1) (by omega), div_self hc, mul_one]

/-- Constant-$d(n)$ simplification of `bauerMuirCF a b r`: when $\forall n \ge 1,\, d(n) = c$ with
$c \neq 0$, all ratios $d(n + 1)/d(n)$ equal $1$, so $A(n + 2) = R(n + 3) - r(n + 1)$ and
$B(n + 1) = b(n + 1)$. -/
theorem bauerMuirCF_of_const_d {a b r : ℕ → K} {c : K} (hc : c ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) :
    bauerMuirCF a b r =
      seqCF (a 0 + b 0 / bauerMuirR a r 1)
        (fun n ↦ if n = 1 then (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1
          else bauerMuirR a r (n + 1) - r (n - 1))
        (b 0 * c / (bauerMuirR a r 1) ^ 2) b := by
  rw [bauerMuirCF_def, seqCF_def]
  refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | _ | m
    · rfl
    · simp
    · rw [bauerMuirA_add_two_of_const_d hc hd m]; simp
  · rcases n with _ | m
    · exact bauerMuirB_zero_of_const_d hd
    · simpa using bauerMuirB_succ_of_const_d hc hd m

/-- Criterion identifying `bauerMuirCF a b r` with `polyCF a₀' A' b₀' B'` when $d(n) = c \neq 0$
is constant for $n \ge 1$. -/
theorem bauerMuirCF_eq_polyCF_of_const_d {a b r : ℕ → K} {c : K} (hc : c ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n = c) {a₀' : K} {A' : Polynomial K} {b₀' : K}
    {B' : Polynomial K}
    (ha₀ : a 0 + b 0 / bauerMuirR a r 1 = a₀')
    (ha₁ : (a 1 * bauerMuirR a r 2 + b 1) / bauerMuirR a r 1 = A'.eval 1)
    (ha₂ : ∀ m : ℕ, bauerMuirR a r (m + 3) - r (m + 1) = A'.eval ((m + 2 : ℕ) : K))
    (hb₀ : b 0 * c / (bauerMuirR a r 1) ^ 2 = b₀')
    (hb₁ : ∀ m : ℕ, b (m + 1) = B'.eval ((m + 1 : ℕ) : K)) :
    bauerMuirCF a b r = polyCF a₀' A' b₀' B' := by
  rw [bauerMuirCF_of_const_d hc hd, polyCF_def, seqCF_def, seqCF_def]
  refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | _ | m
    · exact ha₀
    · simpa using ha₁
    · change (if m + 2 = 0 then _ else if m + 2 = 1 then _ else _) =
        (if m + 2 = 0 then _ else A'.eval ((m + 2 : ℕ) : K))
      split_ifs <;> first | omega | exact ha₂ m
  · rcases n with _ | m
    · exact hb₀
    · change (if m + 1 = 0 then _ else b (m + 1)) =
        (if m + 1 = 0 then _ else B'.eval ((m + 1 : ℕ) : K))
      split_ifs <;> first | omega | exact hb₁ m

private lemma bauerMuir_step_ident {a b r u : ℕ → K} (m : ℕ)
    (hu : ∀ k : ℕ, u (k + 2) = a (k + 2) * u (k + 1) + b (k + 1) * u k)
    (hR1 : bauerMuirR a r 1 ≠ 0) (hd1 : bauerMuirD a b r (m + 1) ≠ 0) :
    bauerMuirA a b r (m + 2) * ((u (m + 2) + r (m + 2) * u (m + 1)) / bauerMuirR a r 1) +
        bauerMuirB a b r (m + 1) * ((u (m + 1) + r (m + 1) * u m) / bauerMuirR a r 1) =
      (u (m + 3) + r (m + 3) * u (m + 2)) / bauerMuirR a r 1 := by
  rw [bauerMuirA_add_two, bauerMuirB_succ]
  have hu3 : u (m + 3) = a (m + 3) * u (m + 2) + b (m + 2) * u (m + 1) := hu (m + 1)
  field_simp [hR1, hd1]
  rw [bauerMuirD_def, bauerMuirD_def, bauerMuirR_def, bauerMuirR_def,
    show m + 1 + 1 = m + 2 by omega, show m + 2 + 1 = m + 3 by omega, hu3, hu m]
  ring

/-- Scaled Bauer–Muir numerator continuant identity for all $n \ge 0$:
$P(n) = (p(n + 1) + r(n + 1) p(n)) / R(1)$ if $R(1) \neq 0$ and $\forall k \ge 1,\, d(k) \neq 0$. -/
theorem bauerMuirCF_nums {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0) (n : ℕ) :
    (bauerMuirCF a b r).nums n =
      ((cohenCF a b).nums (n + 1) + r (n + 1) * (cohenCF a b).nums n) / bauerMuirR a r 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [bauerMuirCF_def, cohenCF_nums_zero, cohenCF_nums_zero, cohenCF_nums_one, bauerMuirA_zero]
      field_simp [hR1]; rw [bauerMuirR_def]; ring
    · rw [bauerMuirCF_def, cohenCF_nums_one, bauerMuirA_one, bauerMuirA_zero, bauerMuirB_zero,
        cohenCF_nums_add_two a b 0, cohenCF_nums_one, cohenCF_nums_zero]
      field_simp [hR1]; rw [bauerMuirD_def, bauerMuirR_def, bauerMuirR_def]; ring
    · rw [bauerMuirCF_def, cohenCF_nums_add_two, ← bauerMuirCF_def,
        ih (m + 1) (by omega), ih m (by omega)]
      exact bauerMuir_step_ident m (cohenCF_nums_add_two a b) hR1 (hd (m + 1) (by omega))

/-- Scaled Bauer–Muir denominator continuant identity for all $n \ge 0$:
$Q(n) = (q(n + 1) + r(n + 1) q(n)) / R(1)$ if $R(1) \neq 0$ and $\forall k \ge 1,\, d(k) \neq 0$. -/
theorem bauerMuirCF_dens {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0) (n : ℕ) :
    (bauerMuirCF a b r).dens n =
      ((cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n) / bauerMuirR a r 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [bauerMuirCF_def, cohenCF_dens_zero, cohenCF_dens_zero, cohenCF_dens_one]
      field_simp [hR1]; rw [bauerMuirR_def]
    · rw [bauerMuirCF_def, cohenCF_dens_one, bauerMuirA_one,
        cohenCF_dens_add_two a b 0, cohenCF_dens_one, cohenCF_dens_zero]
      field_simp [hR1]; rw [bauerMuirR_def]; ring
    · rw [bauerMuirCF_def, cohenCF_dens_add_two, ← bauerMuirCF_def,
        ih (m + 1) (by omega), ih m (by omega)]
      exact bauerMuir_step_ident m (cohenCF_dens_add_two a b) hR1 (hd (m + 1) (by omega))

/-- Unscaled Bauer–Muir numerator identity $P(n) = p(n + 1) + r(n + 1) p(n)$ in the normalized case
$R(1) = 1$. -/
theorem bauerMuirCF_nums_of_R_one_eq_one {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 = 1)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0) (n : ℕ) :
    (bauerMuirCF a b r).nums n =
      (cohenCF a b).nums (n + 1) + r (n + 1) * (cohenCF a b).nums n := by
  rw [bauerMuirCF_nums (by rw [hR1]; exact one_ne_zero) hd n, hR1, div_one]

/-- Unscaled Bauer–Muir denominator identity $Q(n) = q(n + 1) + r(n + 1) q(n)$ in the normalized
case $R(1) = 1$. -/
theorem bauerMuirCF_dens_of_R_one_eq_one {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 = 1)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0) (n : ℕ) :
    (bauerMuirCF a b r).dens n =
      (cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n := by
  rw [bauerMuirCF_dens (by rw [hR1]; exact one_ne_zero) hd n, hR1, div_one]

/-- Ratio formula $(p(n + 1) + r(n + 1) p(n)) / (q(n + 1) + r(n + 1) q(n))$ for the $n$-th
convergent of `bauerMuirCF a b r` (cancelling the factor $R(1)^{-1}$). -/
theorem bauerMuirCF_convs {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 ≠ 0)
    (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0) (n : ℕ) :
    (bauerMuirCF a b r).convs n =
      ((cohenCF a b).nums (n + 1) + r (n + 1) * (cohenCF a b).nums n) /
        ((cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n) := by
  rw [bauerMuirCF_def, cohenCF_convs, ← bauerMuirCF_def, bauerMuirCF_nums hR1 hd n,
    bauerMuirCF_dens hR1 hd n, div_div_div_cancel_right₀ hR1]

/-- Exact convergent-difference identity for Bauer–Muir acceleration:
$P(n)/Q(n) - p(n)/q(n) = (-1)^n (\prod_{i = 0}^n b(i)) / (R(1) q(n) Q(n))$. -/
theorem bauerMuirCF_convs_sub_convs {a b r : ℕ → K} (hR1 : bauerMuirR a r 1 ≠ 0)
    (hd : ∀ m ≥ 1, bauerMuirD a b r m ≠ 0) {n : ℕ}
    (hq : (cohenCF a b).dens n ≠ 0) (hQ : (bauerMuirCF a b r).dens n ≠ 0) :
    (bauerMuirCF a b r).convs n - (cohenCF a b).convs n =
      (-1) ^ n * (∏ i ∈ Finset.range (n + 1), b i) /
        (bauerMuirR a r 1 * (cohenCF a b).dens n * (bauerMuirCF a b r).dens n) := by
  have hdet := cohenCF_determinant a b n
  have hprod : (∏ i ∈ Finset.range (n + 1), -b i) =
      -((-1 : K) ^ n * ∏ i ∈ Finset.range (n + 1), b i) := by
    rw [Finset.prod_neg, Finset.card_range, pow_succ']; ring
  have hnum_det : (cohenCF a b).nums (n + 1) * (cohenCF a b).dens n -
      (cohenCF a b).dens (n + 1) * (cohenCF a b).nums n =
        (-1 : K) ^ n * ∏ i ∈ Finset.range (n + 1), b i := by linear_combination -hdet - hprod
  rw [bauerMuirCF_def, cohenCF_convs, ← bauerMuirCF_def, cohenCF_convs, div_sub_div _ _ hQ hq]
  have hcross : (bauerMuirCF a b r).nums n * (cohenCF a b).dens n -
      (bauerMuirCF a b r).dens n * (cohenCF a b).nums n =
        ((-1 : K) ^ n * ∏ i ∈ Finset.range (n + 1), b i) / bauerMuirR a r 1 := by
    rw [bauerMuirCF_nums hR1 hd n, bauerMuirCF_dens hR1 hd n, ← hnum_det]; field_simp [hR1]; ring
  rw [hcross, div_div]; ring

end BauerMuirField

/-- Limit-transfer equivalence between `bauerMuirCF a b r` and `cohenCF a b` whenever the
convergent difference `(bauerMuirCF a b r).convs n - (cohenCF a b).convs n` tends to `0`. -/
theorem convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] {a b r : ℕ → K} {L : K}
    (hsub : Tendsto (fun n ↦ (bauerMuirCF a b r).convs n - (cohenCF a b).convs n) atTop (nhds 0)) :
    ConvergesTo (bauerMuirCF a b r) L ↔ ConvergesTo (cohenCF a b) L := by
  simp only [convergesTo_iff]
  exact ⟨fun hBM ↦ by simpa using (hBM.sub hsub).congr fun _ ↦ by abel,
    fun hC ↦ by simpa using (hsub.add hC).congr fun _ ↦ by abel⟩

/-- Limit-transfer equivalence between `bauerMuirCF a b r` and `cohenCF a b` via the determinant
difference formula when denominators are eventually nonzero. -/
theorem convergesTo_bauerMuirCF_iff_of_det_tendsto_zero {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalAddGroup K] {a b r : ℕ → K} {L : K}
    (hR1 : bauerMuirR a r 1 ≠ 0) (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0)
    (hq : ∀ᶠ n in atTop, (cohenCF a b).dens n ≠ 0 ∧ (bauerMuirCF a b r).dens n ≠ 0)
    (hdet : Tendsto (fun n ↦ (-1) ^ n * (∏ i ∈ Finset.range (n + 1), b i) /
      (bauerMuirR a r 1 * (cohenCF a b).dens n * (bauerMuirCF a b r).dens n)) atTop (nhds 0)) :
    ConvergesTo (bauerMuirCF a b r) L ↔ ConvergesTo (cohenCF a b) L := by
  refine convergesTo_bauerMuirCF_iff_of_sub_tendsto_zero (hdet.congr' ?_)
  filter_upwards [hq] with n ⟨hqn, hQn⟩
  exact (bauerMuirCF_convs_sub_convs hR1 hd hqn hQn).symm

/-- Automatic convex-combination limit transfer for real Bauer–Muir acceleration: if $R(1) \neq 0$,
$\forall n \ge 1,\, d(n) \neq 0$, and eventually $q(n) > 0$ and $r(n + 1) \ge 0$, then convergence
of `cohenCF a b` to $L$ immediately implies convergence of `bauerMuirCF a b r` to $L$. -/
theorem ConvergesTo.bauerMuirCF_of_nonneg {a b r : ℕ → ℝ} {L : ℝ}
    (hconv : ConvergesTo (cohenCF a b) L)
    (hR1 : bauerMuirR a r 1 ≠ 0) (hd : ∀ n ≥ 1, bauerMuirD a b r n ≠ 0)
    (hq : ∀ᶠ n in atTop, 0 < (cohenCF a b).dens n ∧ 0 ≤ r (n + 1)) :
    ConvergesTo (bauerMuirCF a b r) L := by
  rw [convergesTo_iff] at hconv ⊢
  have hsub0 : Tendsto (fun n ↦ |(cohenCF a b).convs n - L|) atTop (nhds 0) := by
    simpa using tendsto_iff_norm_sub_tendsto_zero.mp hconv
  have hsub1 := hsub0.comp (tendsto_add_atTop_nat 1)
  have hmax : Tendsto (fun n ↦ max |(cohenCF a b).convs (n + 1) - L| |(cohenCF a b).convs n - L|)
      atTop (nhds 0) := by simpa using hsub1.max hsub0
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hmax)
  filter_upwards [hq, (tendsto_add_atTop_nat 1).eventually hq] with n ⟨hq0, hr1⟩ ⟨hq1, _⟩
  rw [Real.norm_eq_abs, bauerMuirCF_convs hR1 hd n]
  have hden_pos : 0 < (cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n := by nlinarith
  have hp0 : (cohenCF a b).nums n = (cohenCF a b).convs n * (cohenCF a b).dens n := by
    rw [cohenCF_convs, div_mul_cancel₀ _ hq0.ne']
  have hp1 : (cohenCF a b).nums (n + 1) =
      (cohenCF a b).convs (n + 1) * (cohenCF a b).dens (n + 1) := by
    rw [cohenCF_convs, div_mul_cancel₀ _ hq1.ne']
  have hcomb : ((cohenCF a b).nums (n + 1) + r (n + 1) * (cohenCF a b).nums n) /
        ((cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n) - L =
      (((cohenCF a b).convs (n + 1) - L) * (cohenCF a b).dens (n + 1) +
        ((cohenCF a b).convs n - L) * (r (n + 1) * (cohenCF a b).dens n)) /
        ((cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n) := by
    rw [hp0, hp1, div_sub' hden_pos.ne']; ring
  rw [hcomb, abs_div, abs_of_pos hden_pos, div_le_iff₀ hden_pos]
  set M := max |(cohenCF a b).convs (n + 1) - L| |(cohenCF a b).convs n - L|
  have hle1 : |(cohenCF a b).convs (n + 1) - L| ≤ M := le_max_left _ _
  have hle0 : |(cohenCF a b).convs n - L| ≤ M := le_max_right _ _
  have hrq : 0 ≤ r (n + 1) * (cohenCF a b).dens n := mul_nonneg hr1 hq0.le
  calc
    |((cohenCF a b).convs (n + 1) - L) * (cohenCF a b).dens (n + 1) +
        ((cohenCF a b).convs n - L) * (r (n + 1) * (cohenCF a b).dens n)|
      ≤ |((cohenCF a b).convs (n + 1) - L) * (cohenCF a b).dens (n + 1)| +
          |((cohenCF a b).convs n - L) * (r (n + 1) * (cohenCF a b).dens n)| := abs_add_le _ _
    _ = |(cohenCF a b).convs (n + 1) - L| * (cohenCF a b).dens (n + 1) +
          |(cohenCF a b).convs n - L| * (r (n + 1) * (cohenCF a b).dens n) := by
        rw [abs_mul, abs_mul, abs_of_pos hq1, abs_of_nonneg hrq]
    _ ≤ M * (cohenCF a b).dens (n + 1) + M * (r (n + 1) * (cohenCF a b).dens n) := by gcongr
    _ = M * ((cohenCF a b).dens (n + 1) + r (n + 1) * (cohenCF a b).dens n) := by ring

/-! ### 2. Source Statement Discrepancy Witnesses -/

private def ex1A : ℕ → ℝ | 0 => 0 | _ + 1 => 1
private def ex1B : ℕ → ℝ | 0 => 1 | n + 1 => ((n + 1 : ℕ) : ℝ) ^ 2

private lemma cohenCF_ex1_eq_polyCF : cohenCF ex1A ex1B = polyCF (0 : ℝ) 1 1 (X ^ 2) := by
  rw [polyCF_def, seqCF_def]
  refine cohenCF_congr (fun n ↦ ?_) (fun n ↦ ?_)
  · rcases n with _ | _ <;> simp [ex1A]
  · rcases n with _ | m <;> simp [ex1B]

private noncomputable def altHarmonicPartial (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (-1 : ℝ) ^ j / ((j + 1 : ℕ) : ℝ)

private lemma ex1_dens (n : ℕ) : (cohenCF ex1A ex1B).dens n = (n.factorial : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [cohenCF_dens_zero]
    · simp [ex1A]
    · rw [cohenCF_dens_add_two, ih (m + 1) (by omega), ih m (by omega)]
      simp only [ex1A, ex1B, Nat.factorial_succ]; push_cast; ring

private lemma ex1_nums (n : ℕ) :
    (cohenCF ex1A ex1B).nums n = (n.factorial : ℝ) * altHarmonicPartial n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · simp [cohenCF_nums_zero, ex1A, altHarmonicPartial]
    · simp [ex1A, ex1B, altHarmonicPartial]
    · rw [cohenCF_nums_add_two, ih (m + 1) (by omega), ih m (by omega)]
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      simp only [ex1A, ex1B, altHarmonicPartial, Finset.sum_range_succ, Nat.factorial_succ]
      push_cast; field_simp [hm1, hm2]; ring

private lemma convergesTo_ex1 : ConvergesTo (cohenCF ex1A ex1B) (Real.log 2) := by
  rw [convergesTo_iff]
  have halt := tendsto_alternating_sum_cohenZetaStar (le_rfl : 1 ≤ 1)
  rw [cohenZetaStar_one, Nat.sub_self, pow_zero, div_one] at halt
  have hsum : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, (-1 : ℝ) ^ (k - 1) / (k : ℝ) ^ 1) =
      altHarmonicPartial n := fun n ↦ by
    induction n with
    | zero => simp [altHarmonicPartial]
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1), ih]
      simp [altHarmonicPartial, Finset.sum_range_succ]
  refine halt.congr fun n ↦ (hsum n).trans ?_
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [cohenCF_convs, ex1_nums, ex1_dens, mul_div_cancel_left₀ _ hfac]

/-- Concrete witness on `[[0, 1], [1, n^2]]` with $r(n) = n$ showing that $d(1) = r(1) R(2) - b(1)$
equals $2$, whereas the secondary formula $r(1)(a(2) + b(2)) - b(1)$ evaluates to $4 \neq 2$. -/
theorem bauerMuir_d_typo_counterexample :
    ∃ a b r : ℕ → ℝ,
      cohenCF a b = polyCF 0 1 1 (X ^ 2) ∧ bauerMuirR a r 1 ≠ 0 ∧
      (∀ n ≥ 1, bauerMuirD a b r n ≠ 0) ∧ bauerMuirD a b r 1 = 2 ∧
      r 1 * (a 2 + b 2) - b 1 = 4 ∧ bauerMuirD a b r 1 ≠ r 1 * (a 2 + b 2) - b 1 := by
  refine ⟨ex1A, ex1B, fun n ↦ (n : ℝ), cohenCF_ex1_eq_polyCF,
    by norm_num [bauerMuirR_def, ex1A], ?_,
    by norm_num [bauerMuirD_def, bauerMuirR_def, ex1A, ex1B],
    by norm_num [ex1A, ex1B], by norm_num [bauerMuirD_def, bauerMuirR_def, ex1A, ex1B]⟩
  intro n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hval : bauerMuirD ex1A ex1B (fun k ↦ (k : ℝ)) (m + 1) = 2 * ((m + 1 : ℕ) : ℝ) := by
    simp only [bauerMuirD_def, bauerMuirR_def, ex1A, ex1B]; push_cast; ring
  rw [hval]; positivity

/-- Concrete witness on `[[0, 1], [1, n^2]]` with $r(n) = n$ ($R(1) = 2 \neq 0$,
$\forall n \ge 1,\, d(n) = 2n \neq 0$, both continued fractions converging to $\log 2$) showing
that at $n = 2 \ge 2$, $Q(2) = 6 \neq 12 = q(3) + r(3) q(2)$ because of the omitted factor
$R(1)^{-1} = 1/2$. -/
theorem bauerMuir_unscaled_continuants_counterexample :
    ∃ a b r : ℕ → ℝ,
      cohenCF a b = polyCF 0 1 1 (X ^ 2) ∧ bauerMuirR a r 1 = 2 ∧
      (∀ n ≥ 1, bauerMuirD a b r n ≠ 0) ∧ ConvergesTo (cohenCF a b) (Real.log 2) ∧
      ConvergesTo (bauerMuirCF a b r) (Real.log 2) ∧ (bauerMuirCF a b r).dens 2 = 6 ∧
      (cohenCF a b).dens 3 + r 3 * (cohenCF a b).dens 2 = 12 ∧
      (bauerMuirCF a b r).dens 2 ≠ (cohenCF a b).dens 3 + r 3 * (cohenCF a b).dens 2 := by
  let r : ℕ → ℝ := fun n ↦ (n : ℝ)
  have hR1 : bauerMuirR ex1A r 1 = 2 := by norm_num [bauerMuirR_def, ex1A, r]
  have hd : ∀ n ≥ 1, bauerMuirD ex1A ex1B r n ≠ 0 := by
    intro n hn; obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    have hval : bauerMuirD ex1A ex1B r (m + 1) = 2 * ((m + 1 : ℕ) : ℝ) := by
      simp only [bauerMuirD_def, bauerMuirR_def, ex1A, ex1B, r]; push_cast; ring
    rw [hval]; positivity
  have hBM : ConvergesTo (bauerMuirCF ex1A ex1B r) (Real.log 2) :=
    convergesTo_ex1.bauerMuirCF_of_nonneg (by rw [hR1]; norm_num) hd (Eventually.of_forall fun n ↦
      ⟨by rw [ex1_dens]; exact Nat.cast_pos.mpr (Nat.factorial_pos n), Nat.cast_nonneg (n + 1)⟩)
  have hq_unscaled : (cohenCF ex1A ex1B).dens 3 + r 3 * (cohenCF ex1A ex1B).dens 2 = 12 := by
    rw [ex1_dens 3, ex1_dens 2]; norm_num [r, Nat.factorial]
  have hQ2 : (bauerMuirCF ex1A ex1B r).dens 2 = 6 := by
    rw [bauerMuirCF_dens (by rw [hR1]; norm_num) hd 2, hq_unscaled, hR1]; norm_num
  exact ⟨ex1A, ex1B, r, cohenCF_ex1_eq_polyCF, hR1, hd, convergesTo_ex1, hBM, hQ2, hq_unscaled,
    by rw [hQ2, hq_unscaled]; norm_num⟩

/-- Concrete witness on `[[0, 1], [1, n^2]]` showing that under $R(1) = 2 \neq 0$,
$\forall n \ge 1,\, d(n) \neq 0$, and nonvanishing of all denominators $q(n)$ and $Q(n)$, both
`cohenCF a b` and `bauerMuirCF a b r` can converge while their limits differ by $1$:
`cohenCF a b` converges to $\log 2$, whereas `bauerMuirCF a b r` converges to $1 + \log 2$. -/
theorem bauerMuir_limit_ne_counterexample :
    ∃ a b r : ℕ → ℝ,
      cohenCF a b = polyCF 0 1 1 (X ^ 2) ∧ bauerMuirR a r 1 ≠ 0 ∧
      (∀ n ≥ 1, bauerMuirD a b r n ≠ 0) ∧
      (∀ n : ℕ, (cohenCF a b).dens n ≠ 0 ∧ (bauerMuirCF a b r).dens n ≠ 0) ∧
      ConvergesTo (cohenCF a b) (Real.log 2) ∧ ConvergesTo (bauerMuirCF a b r) (1 + Real.log 2) ∧
      ¬ ConvergesTo (bauerMuirCF a b r) (Real.log 2) := by
  let r : ℕ → ℝ := fun n ↦ if n = 0 then 0 else if n = 1 then 1 else -(n : ℝ) - (-1 : ℝ) ^ n
  have hr_ge2 : ∀ k : ℕ, r (k + 2) = -((k + 2 : ℕ) : ℝ) - (-1 : ℝ) ^ (k + 2) := fun k ↦ by simp [r]
  have hR1_eq : bauerMuirR ex1A r 1 = 2 := by norm_num [bauerMuirR_def, ex1A, r]
  have hR1 : bauerMuirR ex1A r 1 ≠ 0 := by rw [hR1_eq]; norm_num
  have hd : ∀ n ≥ 1, bauerMuirD ex1A ex1B r n ≠ 0 := fun n hn ↦ by
    rcases eq_or_lt_of_le hn with rfl | hn2
    · norm_num [bauerMuirD_def, bauerMuirR_def, ex1A, ex1B, r]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn2
      have hsq : ((-1 : ℝ) ^ (m + 2)) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; simp
      have hval : bauerMuirD ex1A ex1B r (2 + m) = -1 := by
        rw [show 2 + m = m + 2 by omega, bauerMuirD_def, bauerMuirR_def, hr_ge2 m,
          show m + 2 + 1 = (m + 1) + 2 by omega, hr_ge2 (m + 1),
          show (m + 1) + 2 = (m + 2) + 1 by omega, pow_succ (-1 : ℝ)]
        simp only [ex1A, ex1B]; push_cast; linear_combination -hsq
      rw [hval]; norm_num
  have hQ_formula : ∀ m : ℕ,
      (bauerMuirCF ex1A ex1B r).dens (m + 1) = (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) / 2 ∧
      (bauerMuirCF ex1A ex1B r).nums (m + 1) =
        (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) * (1 + altHarmonicPartial (m + 1)) / 2 :=
    fun m ↦ ⟨by
      rw [bauerMuirCF_dens hR1 hd (m + 1), hR1_eq, ex1_dens (m + 2), ex1_dens (m + 1), hr_ge2 m,
        Nat.factorial_succ, pow_succ (-1 : ℝ)]; push_cast; ring, by
      rw [bauerMuirCF_nums hR1 hd (m + 1), hR1_eq, ex1_nums (m + 2), ex1_nums (m + 1), hr_ge2 m,
        altHarmonicPartial, Finset.sum_range_succ, ← altHarmonicPartial, Nat.factorial_succ,
        pow_succ (-1 : ℝ)]
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [hm2]; ring⟩
  have hdens_ne : ∀ n : ℕ,
      (cohenCF ex1A ex1B).dens n ≠ 0 ∧ (bauerMuirCF ex1A ex1B r).dens n ≠ 0 := fun n ↦ by
    refine ⟨by rw [ex1_dens]; exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n), ?_⟩
    rcases n with _ | m
    · rw [bauerMuirCF_def, cohenCF_dens_zero]; exact one_ne_zero
    · rw [(hQ_formula m).1]
      exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) two_ne_zero
  have hBM : ConvergesTo (bauerMuirCF ex1A ex1B r) (1 + Real.log 2) := by
    have hS : Tendsto altHarmonicPartial atTop (nhds (Real.log 2)) :=
      (convergesTo_iff.mp convergesTo_ex1).congr fun n ↦ by
        rw [cohenCF_convs, ex1_nums, ex1_dens,
          mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]
    rw [convergesTo_iff]
    refine (tendsto_const_nhds.add hS).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [bauerMuirCF_def, cohenCF_convs, ← bauerMuirCF_def, (hQ_formula m).2, (hQ_formula m).1]
    have hfac : (-1 : ℝ) ^ (m + 1) * ((m + 1).factorial : ℝ) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    field_simp [hfac]
  exact ⟨ex1A, ex1B, r, cohenCF_ex1_eq_polyCF, hR1, hd, hdens_ne, convergesTo_ex1, hBM,
    fun hbad ↦ by linarith [hBM.unique hbad]⟩

/-! ### 3. Base Trigamma Continued Fraction for All $z > 1 / 2$ -/

/-- The base continued fraction `[[0, (2z - 1)(2n - 1)], [2, n^4]]` for the trigamma function
$\psi'(z)$ (`Real.polygamma 1 z`). -/
noncomputable def trigammaBaseCF (z : ℝ) : GenContFract ℝ :=
  polyCF 0 (C (2 * z - 1) * (2 * X - 1)) 2 (X ^ 4)
/-- Definitional unfolding of `trigammaBaseCF`. -/
theorem trigammaBaseCF_def (z : ℝ) :
    trigammaBaseCF z = polyCF 0 (C (2 * z - 1) * (2 * X - 1)) 2 (X ^ 4) := by rfl

/-- `trigammaBaseCF z` has polynomial bidegree at most `(1, 4)` (and hence `(2, 4)`). -/
theorem hasBidegreeAtMost_trigammaBaseCF (z : ℝ) :
    HasBidegreeAtMost (trigammaBaseCF z) 1 4 := by
  rw [trigammaBaseCF_def]
  refine hasBidegreeAtMost_polyCF 0 2 ?_ (by compute_degree!)
  exact natDegree_mul_le.trans (by simp only [natDegree_C, zero_add]; compute_degree!)

private noncomputable def trigammaU (z : ℝ) (n : ℕ) : ℝ :=
  (trigammaBaseCF z).dens n / ((n.factorial : ℝ) ^ 2)
private lemma trigammaU_zero (z : ℝ) : trigammaU z 0 = 1 := by
  simp [trigammaU, trigammaBaseCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero]
private lemma trigammaU_one (z : ℝ) : trigammaU z 1 = 2 * z - 1 := by
  simp [trigammaU, trigammaBaseCF_def]; ring

private lemma trigammaBaseCF_dens_eq_mul (z : ℝ) (n : ℕ) :
    (trigammaBaseCF z).dens n = ((n.factorial : ℝ) ^ 2) * trigammaU z n := by
  dsimp [trigammaU]
  rw [mul_div_cancel₀ _ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))]

private lemma trigammaU_rec (z : ℝ) (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) ^ 2 * trigammaU z (m + 2) =
      (2 * z - 1) * (2 * ((m + 2 : ℕ) : ℝ) - 1) * trigammaU z (m + 1) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * trigammaU z m := by
  have hq : (trigammaBaseCF z).dens (m + 2) =
      (2 * z - 1) * (2 * ((m + 2 : ℕ) : ℝ) - 1) * (trigammaBaseCF z).dens (m + 1) +
        ((m + 1 : ℕ) : ℝ) ^ 4 * (trigammaBaseCF z).dens m := by simp [trigammaBaseCF_def]
  rw [trigammaBaseCF_dens_eq_mul, trigammaBaseCF_dens_eq_mul, trigammaBaseCF_dens_eq_mul,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m] at hq
  push_cast at hq ⊢
  refine mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    (by positivity : ((m : ℝ) + 1) ^ 2 ≠ 0)) ?_
  linear_combination hq

private lemma trigammaU_pos {z : ℝ} (hz : 1 / 2 < z) (n : ℕ) : 0 < trigammaU z n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · rw [trigammaU_zero]; exact zero_lt_one
    · rw [trigammaU_one]; linarith
    · have hu1 := ih (m + 1) (by omega); have hu0 := ih m (by omega)
      have h2z : 0 < 2 * z - 1 := by linarith
      have hm2 : 0 < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have hrhs : 0 < ((m + 2 : ℕ) : ℝ) ^ 2 * trigammaU z (m + 2) := by
        rw [trigammaU_rec z m]; positivity
      exact pos_of_mul_pos_right hrhs (by positivity)

/-- For every real $z > 1 / 2$ and $n : \mathbb{N}$, `(trigammaBaseCF z).dens n > 0`. -/
theorem trigammaBaseCF_dens_pos {z : ℝ} (hz : 1 / 2 < z) (n : ℕ) :
    0 < (trigammaBaseCF z).dens n := by
  rw [trigammaBaseCF_dens_eq_mul]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 2) (trigammaU_pos hz n)

private noncomputable def trigammaP (z : ℝ) (k : ℕ) : ℝ :=
  ((k + 1 : ℕ) : ℝ) ^ 2 * trigammaU z (k + 1) * trigammaU z k
private lemma trigammaP_zero (z : ℝ) : trigammaP z 0 = 2 * z - 1 := by
  simp [trigammaP, trigammaU_zero, trigammaU_one]

private lemma trigammaP_succ_sub (z : ℝ) (k : ℕ) :
    trigammaP z (k + 1) - trigammaP z k =
      (2 * z - 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (trigammaU z (k + 1)) ^ 2 := by
  dsimp only [trigammaP]
  have hrec := trigammaU_rec z k
  rw [show 2 * ((k + 2 : ℕ) : ℝ) - 1 = 2 * ((k + 1 : ℕ) : ℝ) + 1 by push_cast; ring] at hrec
  linear_combination trigammaU z (k + 1) * hrec

private lemma strictMono_trigammaP {z : ℝ} (hz : 1 / 2 < z) : StrictMono (trigammaP z) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hdiff := trigammaP_succ_sub z k
  have hpos : 0 < (2 * z - 1) * (2 * ((k + 1 : ℕ) : ℝ) + 1) * (trigammaU z (k + 1)) ^ 2 :=
    mul_pos (mul_pos (by linarith) (by positivity)) (sq_pos_of_pos (trigammaU_pos hz (k + 1)))
  linarith

private lemma tendsto_trigammaP_atTop {z : ℝ} (hz : 1 / 2 < z) :
    Tendsto (trigammaP z) atTop atTop := by
  let D : ℕ → ℝ := fun k ↦ (2 * z - 1) * (2 * (k : ℝ) + 1) * (trigammaU z k) ^ 2
  have h2z : 0 < 2 * z - 1 := by linarith
  have hD_nonneg : ∀ k : ℕ, 0 ≤ D k := fun k ↦ by dsimp [D]; positivity
  have hsum_D : ∀ N : ℕ, (∑ k ∈ Finset.range (N + 1), D k) = trigammaP z N := fun N ↦ by
    induction N with
    | zero => simp [D, trigammaU_zero, trigammaP_zero]
    | succ N ih => rw [Finset.sum_range_succ, ih]; linarith [trigammaP_succ_sub z N]
  have hpair : ∀ k : ℕ, 2 * (2 * z - 1) ^ 2 * (1 / ((k : ℝ) + 1)) ≤ D k + D (k + 1) := fun k ↦ by
    have hk_pos : 0 < (k : ℝ) + 1 := by positivity
    have hP_ge : 2 * z - 1 ≤ trigammaP z k := by
      rw [← trigammaP_zero z]; exact (strictMono_trigammaP hz).monotone (Nat.zero_le k)
    have hsq : 2 * (trigammaU z k * trigammaU z (k + 1)) ≤
        (trigammaU z k) ^ 2 + (trigammaU z (k + 1)) ^ 2 := by
      nlinarith [sq_nonneg (trigammaU z k - trigammaU z (k + 1))]
    have hu_prod : trigammaU z k * trigammaU z (k + 1) = trigammaP z k / ((k : ℝ) + 1) ^ 2 := by
      dsimp [trigammaP]; push_cast; field_simp [hk_pos.ne']
    have hrat : 1 / ((k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2 := by
      rw [div_le_div_iff₀ hk_pos (pow_pos hk_pos 2)]; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    calc
      2 * (2 * z - 1) ^ 2 * (1 / ((k : ℝ) + 1))
        ≤ 2 * (2 * z - 1) * trigammaP z k * ((2 * (k : ℝ) + 1) / ((k : ℝ) + 1) ^ 2) := by
          nlinarith [mul_le_mul hP_ge hrat (by positivity) (by linarith)]
      _ = (2 * z - 1) * (2 * (k : ℝ) + 1) * (2 * (trigammaU z k * trigammaU z (k + 1))) := by
          rw [hu_prod]; ring
      _ ≤ (2 * z - 1) * (2 * (k : ℝ) + 1) *
            ((trigammaU z k) ^ 2 + (trigammaU z (k + 1)) ^ 2) := by gcongr
      _ ≤ D k + D (k + 1) := by dsimp [D]; push_cast; nlinarith [sq_nonneg (trigammaU z (k + 1))]
  have hP_lb : ∀ N : ℕ,
      (2 * z - 1) ^ 2 * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) ≤ trigammaP z N := fun N ↦ by
    have hsum_le : 2 * (2 * z - 1) ^ 2 * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) ≤
        2 * trigammaP z N := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun k _ ↦ hpair k).trans ?_
      rw [Finset.sum_add_distrib, ← hsum_D N]
      have h1 : (∑ k ∈ Finset.range N, D k) ≤ ∑ k ∈ Finset.range (N + 1), D k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          fun k _ _ ↦ hD_nonneg k
      have h2 : (∑ k ∈ Finset.range N, D (k + 1)) ≤ ∑ k ∈ Finset.range (N + 1), D k := by
        rw [Finset.sum_range_succ' D N]; linarith [hD_nonneg 0]
      linarith
    linarith
  exact tendsto_atTop_mono hP_lb
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (sq_pos_of_pos h2z))

private lemma trigammaBaseCF_convs_eq_alt_sum {z : ℝ} (hz : 1 / 2 < z) (N : ℕ) :
    (trigammaBaseCF z).convs N = ∑ k ∈ Finset.range N, (-1 : ℝ) ^ k * (2 / trigammaP z k) := by
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (C (2 * z - 1) * (2 * X - 1) : Polynomial ℝ).eval (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 2 else ((X : Polynomial ℝ) ^ 4).eval (n : ℝ)
  have hg : trigammaBaseCF z = cohenCF a b := by rw [trigammaBaseCF_def, polyCF_def, seqCF_def]
  have hprod : ∀ k : ℕ, (∏ i ∈ Finset.range (k + 1), b i) = 2 * ((k.factorial : ℝ) ^ 4) :=
    fun k ↦ by
      induction k with
      | zero => simp [b]
      | succ k ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        simp only [b, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eval_pow, eval_X]
        push_cast; ring
  rw [hg, cohenCF_convs_eq_add_sum_range]
  simp only [a, ↓reduceIte, zero_add]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hd0 : (cohenCF a b).dens k ≠ 0 := by rw [← hg]; exact (trigammaBaseCF_dens_pos hz k).ne'
  have hd1 : (cohenCF a b).dens (k + 1) ≠ 0 := by
    rw [← hg]; exact (trigammaBaseCF_dens_pos hz (k + 1)).ne'
  rw [cohenCF_convs_succ_sub_convs a b hd0 hd1, hprod k, ← hg,
    trigammaBaseCF_dens_eq_mul, trigammaBaseCF_dens_eq_mul, Nat.factorial_succ]
  have hf4 : ((k.factorial : ℝ) ^ 4) ≠ 0 :=
    pow_ne_zero 4 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
  have hPk : trigammaP z k ≠ 0 := by
    have hp0 : 0 < trigammaP z 0 := by rw [trigammaP_zero]; linarith
    exact (hp0.trans_le ((strictMono_trigammaP hz).monotone (Nat.zero_le k))).ne'
  dsimp [trigammaP]; push_cast; field_simp [hf4, hPk]

private lemma exists_convergesTo_trigammaBaseCF {z : ℝ} (hz : 1 / 2 < z) :
    ∃ L : ℝ, ConvergesTo (trigammaBaseCF z) L ∧ 0 ≤ L ∧ L ≤ 2 / (2 * z - 1) := by
  let f : ℕ → ℝ := fun k ↦ 2 / trigammaP z k
  have hP_pos : ∀ k : ℕ, 0 < trigammaP z k := fun k ↦ by
    have hp0 : 0 < trigammaP z 0 := by rw [trigammaP_zero]; linarith
    exact hp0.trans_le ((strictMono_trigammaP hz).monotone (Nat.zero_le k))
  have hf_anti : Antitone f := fun m n hmn ↦
    div_le_div_of_nonneg_left (by norm_num) (hP_pos m) ((strictMono_trigammaP hz).monotone hmn)
  have hf0 : Tendsto f atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_trigammaP_atTop hz)
  obtain ⟨L, hL⟩ := hf_anti.tendsto_alternating_series_of_tendsto_zero hf0
  have hlow := hf_anti.alternating_series_le_tendsto hL 0
  have hupp := hf_anti.tendsto_le_alternating_series hL 0
  simp only [mul_zero, Finset.range_zero, Finset.sum_empty, zero_add, Finset.range_one,
    Finset.sum_singleton, pow_zero, one_mul, f, trigammaP_zero] at hlow hupp
  exact ⟨L, convergesTo_iff.mpr (hL.congr fun N ↦ (trigammaBaseCF_convs_eq_alt_sum hz N).symm),
    hlow, hupp⟩

private lemma trigammaBaseCF_shift_limit {z L₀ L₁ : ℝ} (hz : 1 / 2 < z)
    (hL₀ : ConvergesTo (trigammaBaseCF z) L₀)
    (hL₁ : ConvergesTo (trigammaBaseCF (z + 1)) L₁) :
    L₀ = 1 / z ^ 2 + L₁ := by
  have hz_pos : 0 < z := by linarith
  let a : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else (C (2 * z - 1) * (2 * X - 1) : Polynomial ℝ).eval (n : ℝ)
  let b : ℕ → ℝ := fun n ↦ if n = 0 then 2 else ((X : Polynomial ℝ) ^ 4).eval (n : ℝ)
  let r : ℕ → ℝ := fun n ↦ (n : ℝ) ^ 2 - 2 * z * (n : ℝ) + 2 * z ^ 2
  have hg : trigammaBaseCF z = cohenCF a b := by rw [trigammaBaseCF_def, polyCF_def, seqCF_def]
  have hR1 : bauerMuirR a r 1 = 2 * z ^ 2 := by simp [bauerMuirR_def, a, r]; ring
  have hR1_ne : bauerMuirR a r 1 ≠ 0 := by rw [hR1]; positivity
  have hd_const : ∀ n ≥ 1, bauerMuirD a b r n = 4 * z ^ 4 := by
    intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, r, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one, eval_pow]
    push_cast; ring
  have hc_ne : 4 * z ^ 4 ≠ 0 := by positivity
  have hBM_eq : bauerMuirCF a b r =
      polyCF (1 / z ^ 2 + 0) (C (2 * (z + 1) - 1) * (2 * X - 1)) 2 (X ^ 4) := by
    refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd_const ?_ ?_ (fun m ↦ ?_) ?_ (fun m ↦ ?_)
    · rw [hR1]; simp only [a, b, ↓reduceIte]; field_simp [hz_pos.ne']; ring
    · rw [hR1]
      simp only [bauerMuirR_def, a, b, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
        eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one, eval_pow, Nat.cast_one,
        Nat.cast_ofNat]
      field_simp [hz_pos.ne']; ring
    · simp only [bauerMuirR_def, a, r, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte, eval_mul, eval_C, eval_sub, eval_ofNat, eval_X, eval_one]
      push_cast; ring
    · rw [hR1]; simp only [b, ↓reduceIte]; field_simp [hz_pos.ne']; ring
    · simp [b]
  have hBM_conv0 : ConvergesTo (bauerMuirCF a b r) L₀ := by
    refine (hg ▸ hL₀).bauerMuirCF_of_nonneg hR1_ne
      (fun n hn ↦ by rw [hd_const n hn]; exact hc_ne) ?_
    refine Eventually.of_forall fun n ↦ ⟨by rw [← hg]; exact trigammaBaseCF_dens_pos hz n, ?_⟩
    have hr_sq : r (n + 1) = (((n + 1 : ℕ) : ℝ) - z) ^ 2 + z ^ 2 := by dsimp [r]; ring
    rw [hr_sq]; positivity
  have hBM_conv1 : ConvergesTo (bauerMuirCF a b r) (1 / z ^ 2 + L₁) := by
    rw [hBM_eq]
    exact hL₁.polyCF_add (1 / z ^ 2) 0
      (Eventually.of_forall fun n ↦ (trigammaBaseCF_dens_pos (by linarith) n).ne')
  exact hBM_conv0.unique hBM_conv1

/-- For every real $z > 1 / 2$, `trigammaBaseCF z = [[0, (2z - 1)(2n - 1)], [2, n^4]]` converges
to the trigamma value $\psi'(z)$ (`Real.polygamma 1 z`). -/
theorem convergesTo_trigammaBaseCF {z : ℝ} (hz : 1 / 2 < z) :
    ConvergesTo (trigammaBaseCF z) (Real.polygamma 1 z) := by
  have hex : ∀ k : ℕ, ∃ L : ℝ,
      ConvergesTo (trigammaBaseCF (z + k)) L ∧ 0 ≤ L ∧ L ≤ 2 / (2 * (z + k) - 1) :=
    fun k ↦ exists_convergesTo_trigammaBaseCF (by linarith [Nat.cast_nonneg (α := ℝ) k])
  choose L hconv hL_nonneg hL_le using hex
  have hstep : ∀ k : ℕ, L k = 1 / (z + k) ^ 2 + L (k + 1) := fun k ↦ by
    have h1 : ConvergesTo (trigammaBaseCF (z + k + 1)) (L (k + 1)) := by
      simpa [Nat.cast_succ, add_assoc] using hconv (k + 1)
    exact trigammaBaseCF_shift_limit (by linarith [Nat.cast_nonneg (α := ℝ) k]) (hconv k) h1
  have hiter : ∀ K : ℕ, L 0 = (∑ k ∈ Finset.range K, 1 / (z + k) ^ 2) + L K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [ih, hstep K, Finset.sum_range_succ]; ring
  have hrem : Tendsto L atTop (nhds 0) := by
    refine squeeze_zero hL_nonneg hL_le ?_
    have hlin : Tendsto (fun k : ℕ ↦ 2 * (z + (k : ℝ)) - 1) atTop atTop := by
      have h1 : Tendsto (fun k : ℕ ↦ 2 * (k : ℝ) + (2 * z - 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds
      exact h1.congr fun k ↦ by ring
    exact tendsto_const_nhds.div_atTop hlin
  have hseries : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, 1 / (z + k) ^ 2) atTop
      (nhds (Real.polygamma 1 z)) := by
    have hs := (Real.hasSum_polygamma_of_pos (le_refl 1) (by linarith : 0 < z)).tendsto_sum_nat
    exact hs.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ by norm_num
  have hL0 : L 0 = Real.polygamma 1 z := by
    have hconst : Tendsto (fun _ : ℕ ↦ L 0) atTop (nhds (L 0)) := tendsto_const_nhds
    have hrhs : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, 1 / (z + k) ^ 2) + L K) atTop
        (nhds (Real.polygamma 1 z + 0)) := hseries.add hrem
    rw [add_zero] at hrhs
    exact tendsto_nhds_unique hconst (hrhs.congr fun K ↦ (hiter K).symm)
  simpa [hL0] using hconv 0

/-! ### 4. Base Tetragamma Continued Fraction for All $z > 1 / 2$ -/

/-- The base continued fraction `[[0, (2n - 1)(n^2 - n + 1 + 2z(z - 1))], [-2, -n^6]]` for the
tetragamma function $\psi''(z)$ (`Real.polygamma 2 z`). -/
noncomputable def tetragammaBaseCF (z : ℝ) : GenContFract ℝ :=
  polyCF 0 ((2 * X - 1) * (X ^ 2 - X + C (1 + 2 * z * (z - 1)))) (-2) (-X ^ 6)
/-- Definitional unfolding of `tetragammaBaseCF`. -/
theorem tetragammaBaseCF_def (z : ℝ) : tetragammaBaseCF z =
    polyCF 0 ((2 * X - 1) * (X ^ 2 - X + C (1 + 2 * z * (z - 1)))) (-2) (-X ^ 6) := by rfl

/-- `tetragammaBaseCF z` has polynomial bidegree at most `(3, 6)`. -/
theorem hasBidegreeAtMost_tetragammaBaseCF (z : ℝ) :
    HasBidegreeAtMost (tetragammaBaseCF z) 3 6 := by
  rw [tetragammaBaseCF_def]
  refine hasBidegreeAtMost_polyCF 0 (-2) ?_ (by rw [natDegree_neg, natDegree_X_pow])
  have h1 : (2 * X - 1 : Polynomial ℝ).natDegree ≤ 1 := by compute_degree!
  have h2 : (X ^ 2 - X + C (1 + 2 * z * (z - 1)) : Polynomial ℝ).natDegree ≤ 2 := by compute_degree!
  exact natDegree_mul_le.trans (by omega)

private noncomputable def tetragammaU (z : ℝ) (n : ℕ) : ℝ :=
  (tetragammaBaseCF z).dens n / ((n.factorial : ℝ) ^ 3)
private lemma tetragammaU_zero (z : ℝ) : tetragammaU z 0 = 1 := by
  simp [tetragammaU, tetragammaBaseCF_def, polyCF_def, seqCF_def, cohenCF_dens_zero]
private lemma tetragammaU_one (z : ℝ) : tetragammaU z 1 = 1 + 2 * z * (z - 1) := by
  simp [tetragammaU, tetragammaBaseCF_def]; ring
private lemma tetragammaBaseCF_dens_eq_mul (z : ℝ) (n : ℕ) :
    (tetragammaBaseCF z).dens n = ((n.factorial : ℝ) ^ 3) * tetragammaU z n := by
  dsimp [tetragammaU]
  rw [mul_div_cancel₀ _ (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)))]

private lemma tetragammaU_rec (z : ℝ) (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) ^ 3 * tetragammaU z (m + 2) =
      (2 * ((m + 2 : ℕ) : ℝ) - 1) *
          (((m + 2 : ℕ) : ℝ) ^ 2 - ((m + 2 : ℕ) : ℝ) + 1 + 2 * z * (z - 1)) *
          tetragammaU z (m + 1) -
        ((m + 1 : ℕ) : ℝ) ^ 3 * tetragammaU z m := by
  have hq : (tetragammaBaseCF z).dens (m + 2) =
      (2 * ((m + 2 : ℕ) : ℝ) - 1) *
          (((m + 2 : ℕ) : ℝ) ^ 2 - ((m + 2 : ℕ) : ℝ) + (1 + 2 * z * (z - 1))) *
          (tetragammaBaseCF z).dens (m + 1) +
        (-((m + 1 : ℕ) : ℝ) ^ 6) * (tetragammaBaseCF z).dens m := by simp [tetragammaBaseCF_def]
  rw [tetragammaBaseCF_dens_eq_mul, tetragammaBaseCF_dens_eq_mul, tetragammaBaseCF_dens_eq_mul,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m] at hq
  push_cast at hq ⊢
  refine mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero 3 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)))
    (by positivity : ((m : ℝ) + 1) ^ 3 ≠ 0)) ?_
  linear_combination hq

private lemma tetragammaU_ratio_lower_and_pos (z : ℝ) :
    ∀ k : ℕ, 0 < tetragammaU z k ∧
      (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) * tetragammaU z k ≤ tetragammaU z (k + 1) := by
  have hquad : 1 / 2 ≤ 1 + 2 * z * (z - 1) := by nlinarith [sq_nonneg (z - 1 / 2)]
  intro k
  induction k with
  | zero => rw [tetragammaU_zero, tetragammaU_one]; exact ⟨zero_lt_one, by norm_num; linarith⟩
  | succ m ih =>
    obtain ⟨hm0_pos, hm_ratio⟩ := ih
    have hm1_pos : 0 < tetragammaU z (m + 1) :=
      lt_of_lt_of_le (mul_pos (by positivity) hm0_pos) hm_ratio
    refine ⟨hm1_pos, ?_⟩
    set n : ℝ := ((m + 2 : ℕ) : ℝ)
    have hn_eq : ((m + 1 : ℕ) : ℝ) = n - 1 := by dsimp [n]; push_cast; ring
    have hn_succ : ((m + 3 : ℕ) : ℝ) = n + 1 := by dsimp [n]; push_cast; ring
    have hn_ge : 2 ≤ n := by dsimp [n]; exact_mod_cast Nat.le_add_left 2 m
    have hu_prev : (n - 1) * tetragammaU z m ≤ n * tetragammaU z (m + 1) := by
      have hm_r : (((m + 1 : ℕ) : ℝ) * tetragammaU z m) / n ≤ tetragammaU z (m + 1) := by
        simpa [n, mul_div_right_comm] using hm_ratio
      have h := (div_le_iff₀ (by positivity : 0 < n)).mp hm_r
      rw [← hn_eq]; linarith
    have hrec := tetragammaU_rec z m
    rw [hn_eq] at hrec
    change n ^ 3 * tetragammaU z (m + 2) = _ at hrec
    have hstep : n ^ 3 * tetragammaU z (m + 2) ≥
        ((2 * n - 1) * (n ^ 2 - n + 1 / 2) - n * (n - 1) ^ 2) * tetragammaU z (m + 1) := by
      have h1 : (2 * n - 1) * (n ^ 2 - n + 1 / 2) * tetragammaU z (m + 1) ≤
          (2 * n - 1) * (n ^ 2 - n + 1 + 2 * z * (z - 1)) * tetragammaU z (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          hm1_pos.le
      nlinarith [mul_le_mul_of_nonneg_left hu_prev (sq_nonneg (n - 1))]
    have hpoly : n ^ 4 ≤ (n + 1) * ((2 * n - 1) * (n ^ 2 - n + 1 / 2) - n * (n - 1) ^ 2) := by
      have hid : (n + 1) * ((2 * n - 1) * (n ^ 2 - n + 1 / 2) - n * (n - 1) ^ 2) - n ^ 4 =
          (n - 1) / 2 := by ring
      linarith
    rw [hn_succ]
    change (n / (n + 1)) * tetragammaU z (m + 1) ≤ tetragammaU z (m + 2)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < n + 1)]
    have hmul := mul_le_mul_of_nonneg_left hstep (by linarith : 0 ≤ n + 1)
    have hmul2 : n ^ 4 * tetragammaU z (m + 1) ≤ (n + 1) * (n ^ 3 * tetragammaU z (m + 2)) :=
      (mul_le_mul_of_nonneg_right hpoly hm1_pos.le).trans (by linarith)
    exact le_of_mul_le_mul_left (by linear_combination hmul2) (by positivity : 0 < n ^ 3)

private lemma tetragammaU_pos (z : ℝ) (n : ℕ) : 0 < tetragammaU z n :=
  (tetragammaU_ratio_lower_and_pos z n).1

/-- For every real $z$ and $n : \mathbb{N}$, `(tetragammaBaseCF z).dens n > 0`. -/
theorem tetragammaBaseCF_dens_pos (z : ℝ) (n : ℕ) : 0 < (tetragammaBaseCF z).dens n := by
  rw [tetragammaBaseCF_dens_eq_mul]
  exact mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.factorial_pos n)) 3) (tetragammaU_pos z n)

private lemma monotone_tetragammaU_of_one_le {w : ℝ} (hw : 1 ≤ w) : Monotone (tetragammaU w) := by
  have hcw : 0 ≤ 2 * w * (w - 1) := by nlinarith
  have hdiff : ∀ k : ℕ, 0 ≤ tetragammaU w (k + 1) - tetragammaU w k := fun k ↦ by
    induction k with
    | zero => rw [tetragammaU_one, tetragammaU_zero]; linarith
    | succ m ih =>
      have hrec := tetragammaU_rec w m
      set n : ℝ := ((m + 2 : ℕ) : ℝ)
      have hn_eq : ((m + 1 : ℕ) : ℝ) = n - 1 := by dsimp [n]; push_cast; ring
      have hn_ge : 2 ≤ n := by dsimp [n]; exact_mod_cast Nat.le_add_left 2 m
      have hn1_pos : 0 < n - 1 := by linarith
      rw [hn_eq] at hrec
      change n ^ 3 * tetragammaU w (m + 2) = _ at hrec
      have hid : n ^ 3 * (tetragammaU w (m + 2) - tetragammaU w (m + 1)) =
          (n - 1) ^ 3 * (tetragammaU w (m + 1) - tetragammaU w m) +
            2 * w * (w - 1) * (2 * n - 1) * tetragammaU w (m + 1) := by linear_combination hrec
      have hrhs : 0 ≤ n ^ 3 * (tetragammaU w (m + 2) - tetragammaU w (m + 1)) := by
        rw [hid]
        exact add_nonneg (mul_nonneg (by positivity) ih)
          (mul_nonneg (mul_nonneg hcw (by linarith)) (tetragammaU_pos w (m + 1)).le)
      exact nonneg_of_mul_nonneg_right hrhs (by positivity)
  exact monotone_nat_of_le_succ fun k ↦ sub_nonneg.mp (hdiff k)

private lemma tetragammaU_ge_succ_of_three_halves_le {w : ℝ} (hw : 3 / 2 ≤ w) :
    ∀ n : ℕ, (n : ℝ) + 1 ≤ tetragammaU w n := by
  have hquad : 5 / 2 ≤ 1 + 2 * w * (w - 1) := by nlinarith
  have hrat : ∀ k : ℕ,
      (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * tetragammaU w k ≤ tetragammaU w (k + 1) := by
    intro k
    induction k with
    | zero => rw [tetragammaU_zero, tetragammaU_one]; norm_num; linarith
    | succ m ih =>
      set n : ℝ := ((m + 2 : ℕ) : ℝ)
      have hn_eq : ((m + 1 : ℕ) : ℝ) = n - 1 := by dsimp [n]; push_cast; ring
      have hn_succ : ((m + 3 : ℕ) : ℝ) = n + 1 := by dsimp [n]; push_cast; ring
      have hn_ge : 2 ≤ n := by dsimp [n]; exact_mod_cast Nat.le_add_left 2 m
      have hn1_pos : 0 < n - 1 := by linarith
      have hu1_pos : 0 < tetragammaU w (m + 1) := tetragammaU_pos w (m + 1)
      have hu_prev : n * tetragammaU w m ≤ (n - 1) * tetragammaU w (m + 1) := by
        have hm_r : (((m + 2 : ℕ) : ℝ) * tetragammaU w m) / ((m + 1 : ℕ) : ℝ) ≤
            tetragammaU w (m + 1) := by rwa [div_mul_eq_mul_div] at ih
        have h := (div_le_iff₀ (by positivity : 0 < ((m + 1 : ℕ) : ℝ))).mp hm_r
        rw [hn_eq] at h; dsimp [n]; linarith
      have hrec := tetragammaU_rec w m
      rw [hn_eq] at hrec
      change n ^ 3 * tetragammaU w (m + 2) = _ at hrec
      have h1 : (2 * n - 1) * (n ^ 2 - n + 5 / 2) * tetragammaU w (m + 1) ≤
          (2 * n - 1) * (n ^ 2 - n + 1 + 2 * w * (w - 1)) * tetragammaU w (m + 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
          hu1_pos.le
      have h2 : n * (n - 1) ^ 3 * tetragammaU w m ≤ (n - 1) ^ 4 * tetragammaU w (m + 1) := by
        nlinarith [mul_le_mul_of_nonneg_left hu_prev (pow_nonneg hn1_pos.le 3)]
      have hpoly : n ^ 3 * (n + 1) ≤ n * (2 * n - 1) * (n ^ 2 - n + 5 / 2) - (n - 1) ^ 4 := by
        have hid : n * (2 * n - 1) * (n ^ 2 - n + 5 / 2) - (n - 1) ^ 4 - n ^ 3 * (n + 1) =
            3 * n / 2 - 1 := by ring
        linarith
      rw [hn_succ]
      change ((n + 1) / n) * tetragammaU w (m + 1) ≤ tetragammaU w (m + 2)
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < n)]
      have hmul : n ^ 4 * tetragammaU w (m + 2) ≥
          (n * (2 * n - 1) * (n ^ 2 - n + 5 / 2) - (n - 1) ^ 4) * tetragammaU w (m + 1) := by
        nlinarith [congrArg (n * ·) hrec, mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ n)]
      have hmul2 : n ^ 3 * (n + 1) * tetragammaU w (m + 1) ≤ n ^ 4 * tetragammaU w (m + 2) :=
        (mul_le_mul_of_nonneg_right hpoly hu1_pos.le).trans hmul
      exact le_of_mul_le_mul_left (by linear_combination hmul2) (by positivity : 0 < n ^ 3)
  intro n
  induction n with
  | zero => rw [tetragammaU_zero]; norm_num
  | succ k ih =>
    have hk_pos : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hge : (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((k : ℝ) + 1) ≤ tetragammaU w (k + 1) :=
      (mul_le_mul_of_nonneg_left ih (by positivity)).trans (hrat k)
    have hcast : (((k + 2 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ)) * ((k : ℝ) + 1) =
        ((k + 1 : ℕ) : ℝ) + 1 := by
      rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, div_mul_cancel₀ _ hk_pos.ne']
      push_cast; ring
    linarith

private lemma prod_tetragamma_b (n : ℕ) :
    (-1 : ℝ) ^ n *
        (∏ i ∈ Finset.range (n + 1),
          if i = 0 then (-2 : ℝ) else (-(X : Polynomial ℝ) ^ 6).eval (i : ℝ)) =
      -2 * ((n.factorial : ℝ) ^ 6) := by
  have hp : ∀ k : ℕ,
      (∏ i ∈ Finset.range (k + 1),
          if i = 0 then (-2 : ℝ) else (-(X : Polynomial ℝ) ^ 6).eval (i : ℝ)) =
        (-1 : ℝ) ^ (k + 1) * 2 * ((k.factorial : ℝ) ^ 6) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.prod_range_succ, ih, Nat.factorial_succ, pow_succ (-1 : ℝ)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, eval_neg, eval_pow,
        eval_X]; push_cast; ring
  rw [hp n, ← mul_assoc, ← mul_assoc, ← pow_add, show n + (n + 1) = 2 * n + 1 by omega,
    pow_add, pow_mul]; norm_num

private lemma tetragammaBaseCF_shift_sub_convs {z : ℝ} (hz : 0 < z) (n : ℕ) :
    (-2 / z ^ 3 + (tetragammaBaseCF (z + 1)).convs n) - (tetragammaBaseCF z).convs n =
      -2 / (z ^ 3 * tetragammaU z n * tetragammaU (z + 1) n) := by
  let Az : Polynomial ℝ := (2 * X - 1) * (X ^ 2 - X + C (1 + 2 * z * (z - 1)))
  let Az1 : Polynomial ℝ := (2 * X - 1) * (X ^ 2 - X + C (1 + 2 * (z + 1) * (z + 1 - 1)))
  let a : ℕ → ℝ := fun k ↦ if k = 0 then 0 else Az.eval (k : ℝ)
  let b : ℕ → ℝ := fun k ↦ if k = 0 then -2 else (-(X : Polynomial ℝ) ^ 6).eval (k : ℝ)
  let r : ℕ → ℝ := fun k ↦ -(k : ℝ) ^ 3 + 2 * z * (k : ℝ) ^ 2 - 2 * z ^ 2 * (k : ℝ) + z ^ 3
  have hg : tetragammaBaseCF z = cohenCF a b := by rw [tetragammaBaseCF_def, polyCF_def, seqCF_def]
  have hR1 : bauerMuirR a r 1 = z ^ 3 := by simp [bauerMuirR_def, a, Az, r]; ring
  have hR1_ne : bauerMuirR a r 1 ≠ 0 := by rw [hR1]; positivity
  have hd_const : ∀ k ≥ 1, bauerMuirD a b r k = z ^ 6 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    simp only [bauerMuirD_def, bauerMuirR_def, a, b, Az, r, Nat.add_eq_zero_iff, one_ne_zero,
      and_false, ↓reduceIte, eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one,
      eval_pow, eval_C, eval_neg]; push_cast; ring
  have hc_ne : z ^ 6 ≠ 0 := by positivity
  have hBM_eq : bauerMuirCF a b r = polyCF (-2 / z ^ 3 + 0) Az1 (-2) (-X ^ 6) := by
    refine bauerMuirCF_eq_polyCF_of_const_d hc_ne hd_const ?_ ?_ (fun m ↦ ?_) ?_ (fun m ↦ ?_)
    · rw [hR1]; simp [a, b]
    · rw [hR1]
      simp only [bauerMuirR_def, a, b, Az, Az1, r, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte,
        eval_mul, eval_sub, eval_add, eval_ofNat, eval_X, eval_one, eval_pow, eval_C, eval_neg,
        Nat.cast_one, Nat.cast_ofNat]
      field_simp [hz.ne']; ring
    · simp only [bauerMuirR_def, a, Az, Az1, r, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero,
        and_false, ↓reduceIte, eval_mul, eval_sub, eval_add, eval_ofNat, eval_X,
        eval_one, eval_pow, eval_C]; push_cast; ring
    · rw [hR1]; simp only [b, ↓reduceIte]; field_simp [hz.ne']
    · simp [b]
  have hQ_dens : (bauerMuirCF a b r).dens n = (tetragammaBaseCF (z + 1)).dens n := by
    rw [hBM_eq, polyCF_add_dens, ← tetragammaBaseCF_def]
  have hBM_conv : (bauerMuirCF a b r).convs n =
      -2 / z ^ 3 + (tetragammaBaseCF (z + 1)).convs n := by
    rw [hBM_eq, polyCF_add_convs (-2 / z ^ 3) 0 Az1 (-2) (-X ^ 6)
      (by rw [← tetragammaBaseCF_def]; exact (tetragammaBaseCF_dens_pos (z + 1) n).ne'),
      ← tetragammaBaseCF_def]
  have hq0 : (cohenCF a b).dens n ≠ 0 := by rw [← hg]; exact (tetragammaBaseCF_dens_pos z n).ne'
  have hQ0 : (bauerMuirCF a b r).dens n ≠ 0 := by
    rw [hQ_dens]; exact (tetragammaBaseCF_dens_pos (z + 1) n).ne'
  rw [← hBM_conv, hg, bauerMuirCF_convs_sub_convs hR1_ne
    (fun k hk ↦ by rw [hd_const k hk]; exact hc_ne) hq0 hQ0, prod_tetragamma_b n, hR1, hQ_dens,
    ← hg, tetragammaBaseCF_dens_eq_mul, tetragammaBaseCF_dens_eq_mul]
  have hf6 : ((n.factorial : ℝ) ^ 6) ≠ 0 :=
    pow_ne_zero 6 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  field_simp [hz.ne', hf6, (tetragammaU_pos z n).ne', (tetragammaU_pos (z + 1) n).ne']

private lemma exists_convergesTo_tetragammaBaseCF_of_one_le {w : ℝ} (hw : 1 ≤ w) :
    ∃ M : ℝ, ConvergesTo (tetragammaBaseCF w) M ∧
      |M| ≤ 2 * cohenZeta 3 / (1 + 2 * w * (w - 1)) := by
  let a : ℕ → ℝ := fun k ↦
    if k = 0 then 0
    else ((2 * X - 1) * (X ^ 2 - X + C (1 + 2 * w * (w - 1))) : Polynomial ℝ).eval (k : ℝ)
  let b : ℕ → ℝ := fun k ↦ if k = 0 then -2 else (-(X : Polynomial ℝ) ^ 6).eval (k : ℝ)
  have hg : tetragammaBaseCF w = cohenCF a b := by rw [tetragammaBaseCF_def, polyCF_def, seqCF_def]
  let t : ℕ → ℝ := fun k ↦
    2 / (((k + 1 : ℕ) : ℝ) ^ 3 * tetragammaU w (k + 1) * tetragammaU w k)
  have hcw_pos : 0 < 1 + 2 * w * (w - 1) := by nlinarith
  have hmono := monotone_tetragammaU_of_one_le hw
  have hu_ge_one : ∀ k : ℕ, 1 ≤ tetragammaU w k := fun k ↦ by
    rw [← tetragammaU_zero w]; exact hmono (Nat.zero_le k)
  have hu_succ_ge : ∀ k : ℕ, 1 + 2 * w * (w - 1) ≤ tetragammaU w (k + 1) := fun k ↦ by
    rw [← tetragammaU_one w]; exact hmono (Nat.succ_le_succ (Nat.zero_le k))
  have ht_nonneg : ∀ k : ℕ, 0 ≤ t k := fun k ↦ by
    dsimp [t]; have := tetragammaU_pos w k; have := tetragammaU_pos w (k + 1); positivity
  have ht_le : ∀ k : ℕ,
      t k ≤ (2 / (1 + 2 * w * (w - 1))) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3) := fun k ↦ by
    dsimp [t]
    have hden : ((k + 1 : ℕ) : ℝ) ^ 3 * (1 + 2 * w * (w - 1)) ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 * tetragammaU w (k + 1) * tetragammaU w k := by
      have h1 := mul_le_mul_of_nonneg_left (hu_succ_ge k)
        (by positivity : 0 ≤ ((k + 1 : ℕ) : ℝ) ^ 3)
      nlinarith [mul_le_mul h1 (hu_ge_one k) zero_le_one
        (mul_nonneg (by positivity) (tetragammaU_pos w (k + 1)).le)]
    refine (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden).trans_eq ?_
    have hk_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hcw_pos.ne', hk_ne]
  have hmaj : HasSum (fun k : ℕ ↦ (2 / (1 + 2 * w * (w - 1))) * (1 / ((k + 1 : ℕ) : ℝ) ^ 3))
      (2 * cohenZeta 3 / (1 + 2 * w * (w - 1))) := by
    simpa [mul_div_right_comm] using
      (hasSum_cohenZeta (by omega : 2 ≤ 3)).mul_left (2 / (1 + 2 * w * (w - 1)))
  have ht_sum : Summable t := Summable.of_nonneg_of_le ht_nonneg ht_le hmaj.summable
  have hS_le : (∑' k : ℕ, t k) ≤ 2 * cohenZeta 3 / (1 + 2 * w * (w - 1)) :=
    hasSum_le ht_le ht_sum.hasSum hmaj
  have hconvs : ∀ N : ℕ, (tetragammaBaseCF w).convs N = -∑ k ∈ Finset.range N, t k := fun N ↦ by
    rw [hg, cohenCF_convs_eq_add_sum_range]
    simp only [a, ↓reduceIte, zero_add, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd0 : (cohenCF a b).dens k ≠ 0 := by rw [← hg]; exact (tetragammaBaseCF_dens_pos w k).ne'
    have hd1 : (cohenCF a b).dens (k + 1) ≠ 0 := by
      rw [← hg]; exact (tetragammaBaseCF_dens_pos w (k + 1)).ne'
    rw [cohenCF_convs_succ_sub_convs a b hd0 hd1, prod_tetragamma_b k, ← hg,
      tetragammaBaseCF_dens_eq_mul, tetragammaBaseCF_dens_eq_mul, Nat.factorial_succ]
    have hf6 : ((k.factorial : ℝ) ^ 6) ≠ 0 :=
      pow_ne_zero 6 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
    dsimp [t]; push_cast
    field_simp [hf6, (tetragammaU_pos w k).ne', (tetragammaU_pos w (k + 1)).ne']
  refine ⟨-(∑' k : ℕ, t k),
    convergesTo_iff.mpr (ht_sum.hasSum.tendsto_sum_nat.neg.congr fun N ↦ (hconvs N).symm), ?_⟩
  rw [abs_neg, abs_of_nonneg (tsum_nonneg ht_nonneg)]; exact hS_le

private lemma convergesTo_tetragammaBaseCF_of_one_le {w : ℝ} (hw : 1 ≤ w) :
    ConvergesTo (tetragammaBaseCF w) (Real.polygamma 2 w) := by
  have hex : ∀ k : ℕ, ∃ M : ℝ,
      ConvergesTo (tetragammaBaseCF (w + k)) M ∧
        |M| ≤ 2 * cohenZeta 3 / (1 + 2 * (w + k) * (w + k - 1)) :=
    fun k ↦ exists_convergesTo_tetragammaBaseCF_of_one_le
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  choose M hconv hM_bound using hex
  have hstep : ∀ k : ℕ, M k = -2 / (w + k) ^ 3 + M (k + 1) := fun k ↦ by
    set u := w + (k : ℝ)
    have hu1 : 1 ≤ u := by dsimp [u]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hconv1 : ConvergesTo (tetragammaBaseCF (u + 1)) (M (k + 1)) := by
      simpa [u, Nat.cast_succ, add_assoc] using hconv (k + 1)
    have hdiff_zero : Tendsto
        (fun n : ℕ ↦ (-2 / u ^ 3 + (tetragammaBaseCF (u + 1)).convs n) -
          (tetragammaBaseCF u).convs n) atTop (nhds 0) := by
      have hprod_atTop : Tendsto (fun n : ℕ ↦ u ^ 3 * tetragammaU u n * tetragammaU (u + 1) n)
          atTop atTop := by
        refine tendsto_atTop_mono (f := fun n : ℕ ↦ u ^ 3 * ((n : ℝ) + 1)) (fun n ↦ ?_)
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by positivity : 0 < u ^ 3))
        have h_u0 : 1 ≤ tetragammaU u n := by
          rw [← tetragammaU_zero u]; exact monotone_tetragammaU_of_one_le hu1 (Nat.zero_le n)
        have h_u1 : (n : ℝ) + 1 ≤ tetragammaU (u + 1) n :=
          tetragammaU_ge_succ_of_three_halves_le (by linarith) n
        nlinarith [mul_le_mul (mul_le_mul_of_nonneg_left h_u0 (by positivity : 0 ≤ u ^ 3)) h_u1
          (by positivity) (by positivity)]
      exact (tendsto_const_nhds.div_atTop hprod_atTop).congr fun n ↦
        (tetragammaBaseCF_shift_sub_convs (by linarith : 0 < u) n).symm
    have hlim_lhs : Tendsto (fun n : ℕ ↦ -2 / u ^ 3 + (tetragammaBaseCF (u + 1)).convs n) atTop
        (nhds (-2 / u ^ 3 + M (k + 1))) :=
      tendsto_const_nhds.add (convergesTo_iff.mp hconv1)
    have hlim_u : Tendsto (tetragammaBaseCF u).convs atTop (nhds (-2 / u ^ 3 + M (k + 1))) := by
      simpa using (hlim_lhs.sub hdiff_zero).congr fun n ↦ by ring
    exact tendsto_nhds_unique (convergesTo_iff.mp (hconv k)) hlim_u
  have hiter : ∀ K : ℕ, M 0 = (∑ k ∈ Finset.range K, -2 / (w + k) ^ 3) + M K := fun K ↦ by
    induction K with
    | zero => simp
    | succ K ih => rw [ih, hstep K, Finset.sum_range_succ]; ring
  have hrem : Tendsto M atTop (nhds 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero
      (g := fun k : ℕ ↦ 2 * cohenZeta 3 / (1 + 2 * (w + (k : ℝ)) * (w + (k : ℝ) - 1)))
      (fun k ↦ norm_nonneg _) (fun k ↦ by rw [sub_zero, Real.norm_eq_abs]; exact hM_bound k) ?_
    refine tendsto_const_nhds.div_atTop (tendsto_atTop_mono (f := fun k : ℕ ↦ (k : ℝ) + 1)
      (fun k ↦ by nlinarith [Nat.cast_nonneg (α := ℝ) k, sq_nonneg (k : ℝ)])
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hseries : Tendsto (fun K : ℕ ↦ ∑ k ∈ Finset.range K, -2 / (w + k) ^ 3) atTop
      (nhds (Real.polygamma 2 w)) := by
    have hs := (Real.hasSum_polygamma_of_pos (by omega : 1 ≤ 2)
      (by linarith : 0 < w)).tendsto_sum_nat
    exact hs.congr fun K ↦ Finset.sum_congr rfl fun k _ ↦ by norm_num [Nat.factorial]
  have hM0 : M 0 = Real.polygamma 2 w := by
    have hrhs : Tendsto (fun K : ℕ ↦ (∑ k ∈ Finset.range K, -2 / (w + k) ^ 3) + M K) atTop
        (nhds (Real.polygamma 2 w + 0)) := hseries.add hrem
    rw [add_zero] at hrhs
    exact tendsto_nhds_unique tendsto_const_nhds (hrhs.congr fun K ↦ (hiter K).symm)
  simpa [hM0] using hconv 0

private noncomputable def tetragammaS (z : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) * tetragammaU z n

private lemma tendsto_mul_succ_tetragammaU_atTop {z : ℝ} (hz : 1 / 2 < z) :
    Tendsto (tetragammaS z) atTop atTop := by
  let ε : ℝ := z - 1 / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hquad_ε : 2 * z * (z - 1) = 2 * ε ^ 2 - 1 / 2 := by dsimp [ε]; ring
  have hs0 : tetragammaS z 0 = 1 := by simp [tetragammaS, tetragammaU_zero]
  have hs1 : tetragammaS z 1 = 1 + 4 * ε ^ 2 := by
    simp [tetragammaS, tetragammaU_one, hquad_ε]; ring
  have hs_rec : ∀ m : ℕ,
      ((m + 2 : ℕ) : ℝ) ^ 4 * (tetragammaS z (m + 2) - tetragammaS z (m + 1)) =
        ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ 2 *
            (tetragammaS z (m + 1) - tetragammaS z m) +
          (((m + 1 : ℕ) : ℝ) / 2 + 2 * ε ^ 2 * ((m + 3 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) *
            tetragammaS z (m + 1) := fun m ↦ by
    dsimp only [tetragammaS, ε]
    have hrec := tetragammaU_rec z m
    push_cast at hrec ⊢
    linear_combination (((m : ℝ) + 2) * ((m : ℝ) + 3)) * hrec
  have hs_mono_and_ge :
      ∀ k : ℕ, 1 ≤ tetragammaS z k ∧ 0 < tetragammaS z (k + 1) - tetragammaS z k := fun k ↦ by
    induction k with
    | zero => rw [hs0, hs1]; exact ⟨le_rfl, by nlinarith [sq_pos_of_pos hε]⟩
    | succ m ih =>
      obtain ⟨hm_ge, hm_diff⟩ := ih
      have hm1_ge : 1 ≤ tetragammaS z (m + 1) := by linarith
      have hm1_pos : 0 < tetragammaS z (m + 1) := by linarith
      refine ⟨hm1_ge, ?_⟩
      have hpos_rhs :
          0 < ((m + 2 : ℕ) : ℝ) ^ 4 * (tetragammaS z (m + 2) - tetragammaS z (m + 1)) := by
        rw [hs_rec m]
        have h2m : 0 < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
        have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
        positivity
      exact pos_of_mul_pos_right hpos_rhs (by positivity)
  let D : ℕ → ℝ := fun k ↦
    (((k + 1 : ℕ) : ℝ) ^ 3 / ((k + 2 : ℕ) : ℝ)) * (tetragammaS z (k + 1) - tetragammaS z k)
  have hD0 : D 0 = 2 * ε ^ 2 := by simp [D, hs0, hs1]; ring
  have hD_step : ∀ m : ℕ, D m + 2 * ε ^ 2 ≤ D (m + 1) := fun m ↦ by
    have hm2_pos : 0 < ((m + 2 : ℕ) : ℝ) := by positivity
    have hm3_pos : 0 < ((m + 3 : ℕ) : ℝ) := by positivity
    have hprod_pos : 0 < ((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ) := by positivity
    have hd_eq : D (m + 1) =
        ((m + 1 : ℕ) : ℝ) ^ 2 * (tetragammaS z (m + 1) - tetragammaS z m) +
          (((m + 1 : ℕ) : ℝ) / 2 + 2 * ε ^ 2 * ((m + 3 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) *
            tetragammaS z (m + 1) / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      change (((m + 2 : ℕ) : ℝ) ^ 3 / ((m + 3 : ℕ) : ℝ)) *
          (tetragammaS z (m + 2) - tetragammaS z (m + 1)) = _
      field_simp [hm2_pos.ne', hm3_pos.ne']
      rw [hs_rec m]; ring
    have hfirst : D m ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * (tetragammaS z (m + 1) - tetragammaS z m) := by
      dsimp only [D]
      have hle : ((m + 1 : ℕ) : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
      have hle_coef : ((m + 1 : ℕ) : ℝ) ^ 3 / ((m + 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
        rw [div_le_iff₀ hm2_pos]
        nlinarith [mul_le_mul_of_nonneg_left hle (sq_nonneg ((m + 1 : ℕ) : ℝ))]
      exact mul_le_mul_of_nonneg_right hle_coef (hs_mono_and_ge m).2.le
    have hsecond : 2 * ε ^ 2 ≤
        (((m + 1 : ℕ) : ℝ) / 2 + 2 * ε ^ 2 * ((m + 3 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1)) *
          tetragammaS z (m + 1) / (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) := by
      rw [le_div_iff₀ hprod_pos]
      have hs_m1 : 1 ≤ tetragammaS z (m + 1) := (hs_mono_and_ge (m + 1)).1
      have h2m_pos : 0 < 2 * ((m + 2 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have h2m_ge : ((m + 2 : ℕ) : ℝ) ≤ 2 * ((m + 2 : ℕ) : ℝ) - 1 := by
        have : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
        linarith
      have hnum_ge : 2 * ε ^ 2 * (((m + 2 : ℕ) : ℝ) * ((m + 3 : ℕ) : ℝ)) ≤
          ((m + 1 : ℕ) : ℝ) / 2 +
            2 * ε ^ 2 * ((m + 3 : ℕ) : ℝ) * (2 * ((m + 2 : ℕ) : ℝ) - 1) := by
        have hmul := mul_le_mul_of_nonneg_left h2m_ge
          (by positivity : 0 ≤ 2 * ε ^ 2 * ((m + 3 : ℕ) : ℝ))
        linarith [show 0 ≤ ((m + 1 : ℕ) : ℝ) / 2 by positivity]
      nlinarith [mul_le_mul hnum_ge hs_m1 zero_le_one (by positivity)]
    rw [hd_eq]; linarith
  have hD_lb : ∀ k : ℕ, 2 * ε ^ 2 * ((k + 1 : ℕ) : ℝ) ≤ D k := fun k ↦ by
    induction k with
    | zero => rw [hD0]; simp
    | succ m ih => have h := hD_step m; push_cast at ih ⊢; linarith
  have hs_diff_lb : ∀ k : ℕ,
      2 * ε ^ 2 * (1 / ((k : ℝ) + 1)) ≤ tetragammaS z (k + 1) - tetragammaS z k := fun k ↦ by
    have hk1 : 0 < ((k + 1 : ℕ) : ℝ) := by positivity
    have hk2 : 0 < ((k + 2 : ℕ) : ℝ) := by positivity
    have hd := hD_lb k
    dsimp only [D] at hd
    rw [div_mul_eq_mul_div, le_div_iff₀ hk2] at hd
    have hle : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have h1 : 2 * ε ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ 3 * (tetragammaS z (k + 1) - tetragammaS z k) := by
      nlinarith [mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 2 * ε ^ 2 * ((k + 1 : ℕ) : ℝ))]
    rw [show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; ring, mul_one_div, div_le_iff₀ hk1]
    exact le_of_mul_le_mul_left (by linear_combination h1) (sq_pos_of_pos hk1)
  have hs_sum : ∀ N : ℕ,
      2 * ε ^ 2 * (∑ k ∈ Finset.range N, (1 / ((k : ℝ) + 1))) ≤ tetragammaS z N := fun N ↦ by
    have htel : tetragammaS z N =
        1 + ∑ k ∈ Finset.range N, (tetragammaS z (k + 1) - tetragammaS z k) := by
      induction N with
      | zero => simp [hs0]
      | succ N ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; ring
    have hle := Finset.sum_le_sum (s := Finset.range N) fun k _ ↦ hs_diff_lb k
    rw [htel, Finset.mul_sum]; linarith
  exact tendsto_atTop_mono hs_sum
    (Real.tendsto_sum_range_one_div_nat_succ_atTop.const_mul_atTop (by positivity))

/-- For every real $z > 1 / 2$,
`tetragammaBaseCF z = [[0, (2n - 1)(n^2 - n + 1 + 2z(z - 1))], [-2, -n^6]]` converges to the
tetragamma value $\psi''(z)$ (`Real.polygamma 2 z`). -/
theorem convergesTo_tetragammaBaseCF {z : ℝ} (hz : 1 / 2 < z) :
    ConvergesTo (tetragammaBaseCF z) (Real.polygamma 2 z) := by
  have hz_pos : 0 < z := by linarith
  have hconv_z1 : ConvergesTo (tetragammaBaseCF (z + 1)) (Real.polygamma 2 (z + 1)) :=
    convergesTo_tetragammaBaseCF_of_one_le (by linarith)
  have hdiff_zero : Tendsto
      (fun n : ℕ ↦ (-2 / z ^ 3 + (tetragammaBaseCF (z + 1)).convs n) -
        (tetragammaBaseCF z).convs n) atTop (nhds 0) := by
    have hprod_atTop : Tendsto (fun n : ℕ ↦ z ^ 3 * tetragammaU z n * tetragammaU (z + 1) n)
        atTop atTop := by
      refine tendsto_atTop_mono (f := fun n : ℕ ↦ z ^ 3 * tetragammaS z n)
        (fun n ↦ ?_) ((tendsto_mul_succ_tetragammaU_atTop hz).const_mul_atTop (by positivity))
      have hu1 := tetragammaU_ge_succ_of_three_halves_le (by linarith : 3 / 2 ≤ z + 1) n
      dsimp only [tetragammaS]
      nlinarith [mul_le_mul_of_nonneg_left hu1
        (mul_nonneg (by positivity : 0 ≤ z ^ 3) (tetragammaU_pos z n).le)]
    exact (tendsto_const_nhds.div_atTop hprod_atTop).congr fun n ↦
      (tetragammaBaseCF_shift_sub_convs hz_pos n).symm
  have hlim_lhs : Tendsto (fun n : ℕ ↦ -2 / z ^ 3 + (tetragammaBaseCF (z + 1)).convs n) atTop
      (nhds (-2 / z ^ 3 + Real.polygamma 2 (z + 1))) :=
    tendsto_const_nhds.add (convergesTo_iff.mp hconv_z1)
  have hshift : -2 / z ^ 3 + Real.polygamma 2 (z + 1) = Real.polygamma 2 z := by
    have hrec := Real.polygamma_add_one_of_pos (by omega : 1 ≤ 2) hz_pos
    norm_num [Nat.factorial] at hrec; rw [hrec]; ring
  rw [convergesTo_iff, ← hshift]
  simpa using (hlim_lhs.sub hdiff_zero).congr fun n ↦ by ring

end Papers.arxiv_2212_01095

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrico Casadio Tarabusi, Massimo A.
   Picardello, "Spherical functions and spectrum of the Laplacian on semi-homogeneous trees",
   arXiv:2208.00910, https://arxiv.org/abs/2208.00910, DOI:
   https://doi.org/10.1007/s11118-025-10244-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.Complex.Sqrt

/-!
# Generalized Nearest-Neighbor Hitting Probabilities on Semi-Homogeneous Trees

Formalization of Section 6.1–6.2 (`SubS:generalized_Poisson_kernel_on_general_trees` and
`Asymptotics of the nearest-neighbor generalized hitting probabilities`) of Casadio Tarabusi and
Picardello (arXiv:2208.00910v1):
1. `gammaSqParam` ($\Gamma$), `discPoly` ($\mathcal{W}$) with three algebraic identities and
   quartic factorization via `bandInner` ($a$) and `bandOuter` ($b$), plus sign intervals.
2. Cut square root `cutRoot` ($\mathcal{R}$): $\mathcal{R}(\gamma)^2 = \mathcal{W}(\gamma)$,
   evenness, sign reversal on $(-a, a)$ for $q_+ \neq q_-$, and continuity off
   $[-b, -a] \cup [a, b]$.
3. Generalized hitting probabilities `genHitPlus`, `genHitMinus`, `genHitPlusTilde`,
   `genHitMinusTilde` ($F^\pm, \widetilde{F}^\pm$): oddness, coupled quadratic system, product
   identity, $\gamma = 1$ values, non-vanishing, $\gamma \to 0$ asymptotics, and band modulus.
4. Product functions `hitProdB` ($\mathfrak{B}$) and `hitProdBTilde` ($\widetilde{\mathfrak{B}}$):
   reciprocal identity, quadratic equation, $\mathfrak{B}(0)$, unit modulus on bands, and
   $\|\mathfrak{B}(\gamma)\| < 1$ off $[-b, -a] \cup [a, b]$.
5. Homogeneous inverse eigenvalue map `homEigenvalueMap` and `homInvEigenvalueMap`.

## Source correspondence

`ArxiV-Semihomogeneous_spectra_2022-12-18.tex` (Section 6.1–6.2):
`eq:definition_of_newGamma`, `eq:quartic_polynomial_Z`, `eq:endpoints_of_the_L2-spectrum_of_M1`,
`def:the_root_R`, `prop:change_of_sign_in_analytic_continuation_of_a_square_root`,
`eq:n.n._semihomogeneous_visit_probabilities_at_eigenvalue_gamma`,
`eq:n.n._semihomogeneous_visit_probabilities_at_eigenvalue_gamma-not_acceptable`,
`eq:recurrence_relation_for_semihomogeneous_visit_probability-0-for_all_eigenvalues`,
`prop:F_nonzero_eccetto_a_0`, `prop:what_happens_to_F^pm_for_gamma<>0`, `eq:F_per_Ftilde`,
`eq:|F(gamma)|=constant_in_the_spectrum`, `eq:definition_of_qFF`, `eq:F+(gamma)F-(gamma)`,
`eq:quadratica_equation_for_qFF`, `eq:B/qmean_in_terms_of_Fminus`,
`eq:|B(gamma)|=1_in_the_spectrum`, `eq:the_numerator_of_B(gamma)`, and
`cor:inverse_of_homogeneous_eigenvalue_map`.
-/

public section

open Filter Topology

namespace Papers.arxiv_2208_00910

/-! ### 1. Eigenvalue Square Parameter, Discriminant Polynomial, and Spectral Band Endpoints -/

section DiscriminantAndBands

/-- Geometric mean branching parameter $\mathfrak{q} = \sqrt{q_+ q_-}$. -/
noncomputable def qmean (qPlus qMinus : ℕ) : ℝ := Real.sqrt ((qPlus : ℝ) * qMinus)

/-- Definitional unfolding of `qmean`. -/
theorem qmean_def (qPlus qMinus : ℕ) :
    qmean qPlus qMinus = Real.sqrt ((qPlus : ℝ) * qMinus) := by rfl

/-- Nonnegativity of `qmean`. -/
theorem qmean_nonneg (qPlus qMinus : ℕ) : 0 ≤ qmean qPlus qMinus := Real.sqrt_nonneg _

/-- Strict positivity of `qmean` when `0 < qPlus` and `0 < qMinus`. -/
theorem qmean_pos {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    0 < qmean qPlus qMinus := Real.sqrt_pos.mpr (by positivity)

/-- Square of `qmean`. -/
theorem qmean_sq (qPlus qMinus : ℕ) :
    qmean qPlus qMinus ^ 2 = (qPlus : ℝ) * qMinus := Real.sq_sqrt (by positivity)

/-- Diagonal evaluation `qmean q q = q`. -/
theorem qmean_diag (q : ℕ) : qmean q q = q := by
  rw [qmean, ← sq, Real.sqrt_sq (Nat.cast_nonneg q)]

/-- Complex eigenvalue square parameter $\Gamma = (q_+ + 1)(q_- + 1)\gamma^2$. -/
def gammaSqParam (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * γ ^ 2

/-- Definitional unfolding of `gammaSqParam`. -/
theorem gammaSqParam_def (qPlus qMinus : ℕ) (γ : ℂ) :
    gammaSqParam qPlus qMinus γ = ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * γ ^ 2 := by rfl

/-- Real eigenvalue square parameter $\Gamma_{\mathbb{R}} = (q_+ + 1)(q_- + 1)\gamma^2$. -/
def gammaSqParamReal (qPlus qMinus : ℕ) (γ : ℝ) : ℝ :=
  ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * γ ^ 2

/-- Definitional unfolding of `gammaSqParamReal`. -/
theorem gammaSqParamReal_def (qPlus qMinus : ℕ) (γ : ℝ) :
    gammaSqParamReal qPlus qMinus γ = ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * γ ^ 2 := by rfl

/-- Compatibility of `gammaSqParam` and `gammaSqParamReal` on real arguments. -/
@[simp] theorem gammaSqParam_ofReal (qPlus qMinus : ℕ) (γ : ℝ) :
    gammaSqParam qPlus qMinus (γ : ℂ) = (gammaSqParamReal qPlus qMinus γ : ℂ) := by
  simp [gammaSqParam, gammaSqParamReal]

/-- Evenness of `gammaSqParam`. -/
@[simp] theorem gammaSqParam_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    gammaSqParam qPlus qMinus (-γ) = gammaSqParam qPlus qMinus γ := by simp [gammaSqParam]

/-- Evaluation of `gammaSqParam` at `0`. -/
@[simp] theorem gammaSqParam_zero (qPlus qMinus : ℕ) : gammaSqParam qPlus qMinus 0 = 0 := by
  simp [gammaSqParam]

/-- Evaluation of `gammaSqParamReal` at `0`. -/
@[simp] theorem gammaSqParamReal_zero (qPlus qMinus : ℕ) :
    gammaSqParamReal qPlus qMinus 0 = 0 := by simp [gammaSqParamReal]

/-- Nonnegativity of `gammaSqParamReal`. -/
theorem gammaSqParamReal_nonneg (qPlus qMinus : ℕ) (γ : ℝ) :
    0 ≤ gammaSqParamReal qPlus qMinus γ := by rw [gammaSqParamReal]; positivity

/-- Complex discriminant polynomial $\mathcal{W}(\gamma) = \Gamma^2 - 2(q_+ + q_-)\Gamma +
(q_+ - q_-)^2$. -/
def discPoly (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  gammaSqParam qPlus qMinus γ ^ 2 -
    2 * ((qPlus : ℂ) + (qMinus : ℂ)) * gammaSqParam qPlus qMinus γ +
    ((qPlus : ℂ) - (qMinus : ℂ)) ^ 2

/-- Definitional unfolding of `discPoly`. -/
theorem discPoly_def (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus γ =
      gammaSqParam qPlus qMinus γ ^ 2 -
        2 * ((qPlus : ℂ) + (qMinus : ℂ)) * gammaSqParam qPlus qMinus γ +
        ((qPlus : ℂ) - (qMinus : ℂ)) ^ 2 := by rfl

/-- Real discriminant polynomial $\mathcal{W}_{\mathbb{R}}(\gamma) = \Gamma^2 -
2(q_+ + q_-)\Gamma + (q_+ - q_-)^2$. -/
def discPolyReal (qPlus qMinus : ℕ) (γ : ℝ) : ℝ :=
  gammaSqParamReal qPlus qMinus γ ^ 2 -
    2 * ((qPlus : ℝ) + (qMinus : ℝ)) * gammaSqParamReal qPlus qMinus γ +
    ((qPlus : ℝ) - (qMinus : ℝ)) ^ 2

/-- Definitional unfolding of `discPolyReal`. -/
theorem discPolyReal_def (qPlus qMinus : ℕ) (γ : ℝ) :
    discPolyReal qPlus qMinus γ =
      gammaSqParamReal qPlus qMinus γ ^ 2 -
        2 * ((qPlus : ℝ) + (qMinus : ℝ)) * gammaSqParamReal qPlus qMinus γ +
        ((qPlus : ℝ) - (qMinus : ℝ)) ^ 2 := by rfl

/-- Compatibility of `discPoly` and `discPolyReal` on real arguments. -/
@[simp] theorem discPoly_ofReal (qPlus qMinus : ℕ) (γ : ℝ) :
    discPoly qPlus qMinus (γ : ℂ) = (discPolyReal qPlus qMinus γ : ℂ) := by
  simp [discPoly, discPolyReal]

/-- Evenness of `discPoly`. -/
@[simp] theorem discPoly_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus (-γ) = discPoly qPlus qMinus γ := by simp [discPoly]

/-- First algebraic identity: $\mathcal{W}(\gamma) = (\Gamma - (q_+ + q_-))^2 - 4 q_+ q_-$. -/
theorem discPoly_eq_sub_sum_sq (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) ^ 2 -
        4 * (qPlus : ℂ) * (qMinus : ℂ) := by rw [discPoly]; ring

/-- Second algebraic identity: $\mathcal{W}(\gamma) = (\Gamma + (q_+ - q_-))^2 - 4 q_+ \Gamma$. -/
theorem discPoly_eq_add_diff_sq (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ + ((qPlus : ℂ) - (qMinus : ℂ))) ^ 2 -
        4 * (qPlus : ℂ) * gammaSqParam qPlus qMinus γ := by rw [discPoly]; ring

/-- Third algebraic identity: $\mathcal{W}(\gamma) = (\Gamma - (q_+ - q_-))^2 - 4 q_- \Gamma$. -/
theorem discPoly_eq_sub_diff_sq (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ))) ^ 2 -
        4 * (qMinus : ℂ) * gammaSqParam qPlus qMinus γ := by rw [discPoly]; ring

/-- Real second algebraic identity: $\mathcal{W}_{\mathbb{R}}(\gamma) =
(\Gamma + (q_+ - q_-))^2 - 4 q_+ \Gamma$. -/
theorem discPolyReal_eq_add_diff_sq (qPlus qMinus : ℕ) (γ : ℝ) :
    discPolyReal qPlus qMinus γ =
      (gammaSqParamReal qPlus qMinus γ + ((qPlus : ℝ) - (qMinus : ℝ))) ^ 2 -
        4 * (qPlus : ℝ) * gammaSqParamReal qPlus qMinus γ := by rw [discPolyReal]; ring

/-- Real third algebraic identity: $\mathcal{W}_{\mathbb{R}}(\gamma) =
(\Gamma - (q_+ - q_-))^2 - 4 q_- \Gamma$. -/
theorem discPolyReal_eq_sub_diff_sq (qPlus qMinus : ℕ) (γ : ℝ) :
    discPolyReal qPlus qMinus γ =
      (gammaSqParamReal qPlus qMinus γ - ((qPlus : ℝ) - (qMinus : ℝ))) ^ 2 -
        4 * (qMinus : ℝ) * gammaSqParamReal qPlus qMinus γ := by rw [discPolyReal]; ring

/-- Inner spectral band endpoint $a = |\sqrt{q_+} - \sqrt{q_-}| / \sqrt{(q_+ + 1)(q_- + 1)}$. -/
noncomputable def bandInner (qPlus qMinus : ℕ) : ℝ :=
  |Real.sqrt qPlus - Real.sqrt qMinus| / Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

/-- Definitional unfolding of `bandInner`. -/
theorem bandInner_def (qPlus qMinus : ℕ) :
    bandInner qPlus qMinus =
      |Real.sqrt qPlus - Real.sqrt qMinus| /
        Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by rfl

/-- Outer spectral band endpoint $b = (\sqrt{q_+} + \sqrt{q_-}) / \sqrt{(q_+ + 1)(q_- + 1)}$. -/
noncomputable def bandOuter (qPlus qMinus : ℕ) : ℝ :=
  (Real.sqrt qPlus + Real.sqrt qMinus) / Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))

/-- Definitional unfolding of `bandOuter`. -/
theorem bandOuter_def (qPlus qMinus : ℕ) :
    bandOuter qPlus qMinus =
      (Real.sqrt qPlus + Real.sqrt qMinus) /
        Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by rfl

/-- Nonnegativity of `bandInner`. -/
theorem bandInner_nonneg (qPlus qMinus : ℕ) : 0 ≤ bandInner qPlus qMinus := by
  rw [bandInner]; positivity

/-- Nonnegativity of `bandOuter`. -/
theorem bandOuter_nonneg (qPlus qMinus : ℕ) : 0 ≤ bandOuter qPlus qMinus := by
  rw [bandOuter]; positivity

/-- Strict positivity of `bandInner` holds iff `qPlus ≠ qMinus`. -/
theorem bandInner_pos_iff (qPlus qMinus : ℕ) :
    0 < bandInner qPlus qMinus ↔ qPlus ≠ qMinus := by
  rw [bandInner, div_pos_iff_of_pos_right (Real.sqrt_pos.mpr (by positivity)),
    abs_pos, sub_ne_zero]
  exact (not_congr (Real.sqrt_inj (Nat.cast_nonneg _) (Nat.cast_nonneg _))).trans Nat.cast_inj.not

/-- In the homogeneous case `qPlus = qMinus`, `bandInner q q = 0`. -/
theorem bandInner_eq_zero_of_eq (q : ℕ) : bandInner q q = 0 := by simp [bandInner]

/-- Strict positivity of `bandOuter` when at least one degree is positive. -/
theorem bandOuter_pos {qPlus qMinus : ℕ} (h : 0 < qPlus ∨ 0 < qMinus) :
    0 < bandOuter qPlus qMinus := by
  rw [bandOuter]; refine div_pos ?_ (Real.sqrt_pos.mpr (by positivity))
  rcases h with hp | hm
  · exact add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_nonneg _)
  · exact add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr (by positivity))

/-- Ordering `bandInner ≤ bandOuter`. -/
theorem bandInner_le_bandOuter (qPlus qMinus : ℕ) :
    bandInner qPlus qMinus ≤ bandOuter qPlus qMinus := by
  rw [bandInner, bandOuter]; refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
  exact (abs_sub _ _).trans
    (by rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)])

/-- Square of `bandInner`. -/
theorem bandInner_sq (qPlus qMinus : ℕ) :
    bandInner qPlus qMinus ^ 2 =
      (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
  rw [bandInner, div_pow, sq_abs, Real.sq_sqrt (by positivity)]

/-- Square of `bandOuter`. -/
theorem bandOuter_sq (qPlus qMinus : ℕ) :
    bandOuter qPlus qMinus ^ 2 =
      (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 / (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) := by
  rw [bandOuter, div_pow, Real.sq_sqrt (by positivity)]

/-- For `1 < qPlus` and `1 < qMinus`, the outer spectral radius satisfies `bandOuter < 1`. -/
theorem bandOuter_lt_one {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    bandOuter qPlus qMinus < 1 := by
  have hsq : bandOuter qPlus qMinus ^ 2 < 1 ^ 2 := by
    rw [bandOuter_sq, one_pow, div_lt_one (by positivity)]
    have hq1 : (1 : ℝ) < qPlus := Nat.one_lt_cast.mpr hp
    have hq2 : (1 : ℝ) < qMinus := Nat.one_lt_cast.mpr hm
    have hsq1 := Real.sq_sqrt (Nat.cast_nonneg qPlus)
    have hsq2 := Real.sq_sqrt (Nat.cast_nonneg qMinus)
    have h1 : 1 < Real.sqrt qPlus := by nlinarith [Real.sqrt_nonneg qPlus]
    have h2 : 1 < Real.sqrt qMinus := by nlinarith [Real.sqrt_nonneg qMinus]
    nlinarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr h2),
      show (0 : ℝ) ≤ Real.sqrt qPlus * Real.sqrt qMinus by positivity]
  nlinarith [bandOuter_nonneg qPlus qMinus]

private lemma branchRootOne_add_branchRootTwo (qPlus qMinus : ℕ) :
    (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 + (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
      2 * ((qPlus : ℝ) + (qMinus : ℝ)) := by
  have h1 : Real.sqrt qPlus ^ 2 = qPlus := Real.sq_sqrt (Nat.cast_nonneg _)
  have h2 : Real.sqrt qMinus ^ 2 = qMinus := Real.sq_sqrt (Nat.cast_nonneg _)
  linear_combination 2 * h1 + 2 * h2

private lemma branchRootOne_mul_branchRootTwo (qPlus qMinus : ℕ) :
    (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 * (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
      ((qPlus : ℝ) - (qMinus : ℝ)) ^ 2 := by
  have h1 : Real.sqrt qPlus ^ 2 = qPlus := Real.sq_sqrt (Nat.cast_nonneg _)
  have h2 : Real.sqrt qMinus ^ 2 = qMinus := Real.sq_sqrt (Nat.cast_nonneg _)
  have hdiff : (Real.sqrt qPlus - Real.sqrt qMinus) * (Real.sqrt qPlus + Real.sqrt qMinus) =
      (qPlus : ℝ) - (qMinus : ℝ) := by linear_combination h1 - h2
  calc (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 * (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2
      = ((Real.sqrt qPlus - Real.sqrt qMinus) *
          (Real.sqrt qPlus + Real.sqrt qMinus)) ^ 2 := by ring
    _ = ((qPlus : ℝ) - (qMinus : ℝ)) ^ 2 := by rw [hdiff]

/-- Factorization of `discPoly` into $(\Gamma - u_1)(\Gamma - u_2)$ where
$u_1 = (\sqrt{q_+} - \sqrt{q_-})^2$ and $u_2 = (\sqrt{q_+} + \sqrt{q_-})^2$. -/
theorem discPoly_eq_sub_branchRoots (qPlus qMinus : ℕ) (γ : ℂ) :
    discPoly qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)) *
        (gammaSqParam qPlus qMinus γ - (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)) := by
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  have hsum : u₁ + u₂ = 2 * ((qPlus : ℂ) + (qMinus : ℂ)) := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (branchRootOne_add_branchRootTwo qPlus qMinus)
    simpa [u₁, u₂] using h
  have hprod : u₁ * u₂ = ((qPlus : ℂ) - (qMinus : ℂ)) ^ 2 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (branchRootOne_mul_branchRootTwo qPlus qMinus)
    simpa [u₁, u₂] using h
  rw [discPoly]; linear_combination gammaSqParam qPlus qMinus γ * hsum - hprod

/-- Real factorization of `discPolyReal` in terms of `bandInner` and `bandOuter`. -/
theorem discPolyReal_eq_mul (qPlus qMinus : ℕ) (γ : ℝ) :
    discPolyReal qPlus qMinus γ =
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) ^ 2 *
        (γ ^ 2 - bandInner qPlus qMinus ^ 2) * (γ ^ 2 - bandOuter qPlus qMinus ^ 2) := by
  have hsum := branchRootOne_add_branchRootTwo qPlus qMinus
  have hprod := branchRootOne_mul_branchRootTwo qPlus qMinus
  have hden : ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) ≠ 0 := by positivity
  rw [discPolyReal, gammaSqParamReal, bandInner_sq, bandOuter_sq]; field_simp
  linear_combination (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * γ ^ 2) * hsum - hprod

private lemma sub_sq_pos_of_lt {x y : ℝ} (hx : 0 ≤ x) (h : x < |y|) : 0 < y ^ 2 - x ^ 2 := by
  nlinarith [abs_nonneg y, sq_abs y]

private lemma sub_sq_neg_of_lt {x y : ℝ} (h : |y| < x) : y ^ 2 - x ^ 2 < 0 := by
  have hx : 0 ≤ x := (abs_nonneg y).trans h.le
  nlinarith [abs_nonneg y, sq_abs y]

/-- Positivity of `discPolyReal` outside $[-b, b]$. -/
theorem discPolyReal_pos_of_bandOuter_lt {qPlus qMinus : ℕ} {γ : ℝ}
    (h : bandOuter qPlus qMinus < |γ|) : 0 < discPolyReal qPlus qMinus γ := by
  rw [discPolyReal_eq_mul]
  exact mul_pos (mul_pos (by positivity) (sub_sq_pos_of_lt (bandInner_nonneg _ _)
    ((bandInner_le_bandOuter _ _).trans_lt h))) (sub_sq_pos_of_lt (bandOuter_nonneg _ _) h)

/-- Positivity of `discPolyReal` inside $(-a, a)$. -/
theorem discPolyReal_pos_of_lt_bandInner {qPlus qMinus : ℕ} {γ : ℝ}
    (h : |γ| < bandInner qPlus qMinus) : 0 < discPolyReal qPlus qMinus γ := by
  rw [discPolyReal_eq_mul]
  exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (sub_sq_neg_of_lt h))
    (sub_sq_neg_of_lt (h.trans_le (bandInner_le_bandOuter _ _)))

/-- Negativity of `discPolyReal` on the open spectral bands $(-b, -a) \cup (a, b)$. -/
theorem discPolyReal_neg_of_bandInner_lt_of_lt_bandOuter {qPlus qMinus : ℕ} {γ : ℝ}
    (ha : bandInner qPlus qMinus < |γ|) (hb : |γ| < bandOuter qPlus qMinus) :
    discPolyReal qPlus qMinus γ < 0 := by
  rw [discPolyReal_eq_mul]
  exact mul_neg_of_pos_of_neg
    (mul_pos (by positivity) (sub_sq_pos_of_lt (bandInner_nonneg _ _) ha)) (sub_sq_neg_of_lt hb)

/-- Nonpositivity of `discPolyReal` on the closed spectral bands $[-b, -a] \cup [a, b]$. -/
theorem discPolyReal_nonpos_of_mem_band {qPlus qMinus : ℕ} {γ : ℝ}
    (h : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    discPolyReal qPlus qMinus γ ≤ 0 := by
  rw [discPolyReal_eq_mul]
  have h1 : 0 ≤ γ ^ 2 - bandInner qPlus qMinus ^ 2 := by
    nlinarith [bandInner_nonneg qPlus qMinus, abs_nonneg γ, sq_abs γ, h.1]
  have h2 : γ ^ 2 - bandOuter qPlus qMinus ^ 2 ≤ 0 := by
    nlinarith [bandOuter_nonneg qPlus qMinus, abs_nonneg γ, sq_abs γ, h.2]
  exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) h1) h2

end DiscriminantAndBands

/-! ### 2. Cut Square Root `cutRoot` ($\mathcal{R}(\gamma)$) -/

section CutRoot

/-- The cut square root $\mathcal{R}(\gamma)$ of $\mathcal{W}(\gamma)$ with branch cuts on
$(-b, -a) \cup (a, b)$ and positive determination on $(b, \infty)$, defined via
$(\Gamma - u_2)\sqrt{(\Gamma - u_1)/(\Gamma - u_2)}$ where $u_1 = (\sqrt{q_+} - \sqrt{q_-})^2$
and $u_2 = (\sqrt{q_+} + \sqrt{q_-})^2$. -/
noncomputable def cutRoot (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  let Γ := gammaSqParam qPlus qMinus γ
  let u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  let u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  (Γ - u₂) * Complex.sqrt ((Γ - u₁) / (Γ - u₂))

/-- Definitional unfolding of `cutRoot`. -/
theorem cutRoot_def (qPlus qMinus : ℕ) (γ : ℂ) :
    cutRoot qPlus qMinus γ =
      let Γ := gammaSqParam qPlus qMinus γ
      let u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
      let u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
      (Γ - u₂) * Complex.sqrt ((Γ - u₁) / (Γ - u₂)) := by rfl

/-- Squaring `cutRoot` recovers the discriminant polynomial `discPoly` identically on `ℂ`. -/
theorem cutRoot_sq (qPlus qMinus : ℕ) (γ : ℂ) :
    cutRoot qPlus qMinus γ ^ 2 = discPoly qPlus qMinus γ := by
  rw [cutRoot, discPoly_eq_sub_branchRoots]
  set Γ := gammaSqParam qPlus qMinus γ
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  by_cases h : Γ - u₂ = 0
  · simp [h]
  · rw [mul_pow, Complex.sq_sqrt, sq, mul_assoc, mul_div_cancel₀ _ h, mul_comm]

/-- Evenness of `cutRoot` on `ℂ`: $\mathcal{R}(-\gamma) = \mathcal{R}(\gamma)$. -/
@[simp] theorem cutRoot_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    cutRoot qPlus qMinus (-γ) = cutRoot qPlus qMinus γ := by simp [cutRoot]

private lemma gammaSqParamReal_sub_u₁_eq (qPlus qMinus : ℕ) (γ : ℝ) :
    gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 =
      ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * (γ ^ 2 - bandInner qPlus qMinus ^ 2) := by
  rw [gammaSqParamReal, bandInner_sq]
  field_simp [show ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) ≠ 0 by positivity]

private lemma gammaSqParamReal_sub_u₂_eq (qPlus qMinus : ℕ) (γ : ℝ) :
    gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 =
      ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) * (γ ^ 2 - bandOuter qPlus qMinus ^ 2) := by
  rw [gammaSqParamReal, bandOuter_sq]
  field_simp [show ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1) ≠ 0 by positivity]

private lemma discPolyReal_eq_mul_branchDiffs (qPlus qMinus : ℕ) (γ : ℝ) :
    discPolyReal qPlus qMinus γ =
      (gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2) *
        (gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2) := by
  have hdisc := discPoly_eq_sub_branchRoots qPlus qMinus (γ : ℂ)
  rw [discPoly_ofReal, gammaSqParam_ofReal] at hdisc; exact_mod_cast hdisc

private lemma complex_sqrt_ofReal_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Complex.sqrt (x : ℂ) = (Real.sqrt x : ℂ) := by
  rw [Complex.sqrt_eq_real_add_ite]; simp [Complex.norm_real, Real.norm_of_nonneg hx]

/-- For real $|\gamma| > b$, $\mathcal{R}(\gamma) = \sqrt{\mathcal{W}_{\mathbb{R}}(\gamma)} > 0$.
-/
theorem cutRoot_of_bandOuter_lt {qPlus qMinus : ℕ} {γ : ℝ}
    (h : bandOuter qPlus qMinus < |γ|) :
    cutRoot qPlus qMinus (γ : ℂ) = (Real.sqrt (discPolyReal qPlus qMinus γ) : ℂ) := by
  have hu₁ : 0 < gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 := by
    rw [gammaSqParamReal_sub_u₁_eq]
    exact mul_pos (by positivity) (sub_sq_pos_of_lt (bandInner_nonneg _ _)
      ((bandInner_le_bandOuter _ _).trans_lt h))
  have hu₂ : 0 < gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 := by
    rw [gammaSqParamReal_sub_u₂_eq]
    exact mul_pos (by positivity) (sub_sq_pos_of_lt (bandOuter_nonneg _ _) h)
  rw [cutRoot, gammaSqParam_ofReal]; norm_cast
  rw [complex_sqrt_ofReal_nonneg (div_nonneg hu₁.le hu₂.le)]; norm_cast
  set d₁ := gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2
  set d₂ := gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2
  calc d₂ * Real.sqrt (d₁ / d₂)
      = Real.sqrt (d₂ ^ 2) * Real.sqrt (d₁ / d₂) := by rw [Real.sqrt_sq hu₂.le]
    _ = Real.sqrt (d₂ ^ 2 * (d₁ / d₂)) := (Real.sqrt_mul (sq_nonneg _) (d₁ / d₂)).symm
    _ = Real.sqrt (d₁ * d₂) := by congr 1; field_simp [hu₂.ne']
    _ = Real.sqrt (discPolyReal qPlus qMinus γ) := by rw [discPolyReal_eq_mul_branchDiffs]

/-- Sign reversal on the inner interval: for $q_+ \neq q_-$ and real $|\gamma| < a$,
$\mathcal{R}(\gamma) = -\sqrt{\mathcal{W}_{\mathbb{R}}(\gamma)} < 0$. -/
theorem cutRoot_of_lt_bandInner {qPlus qMinus : ℕ} (_hne : qPlus ≠ qMinus) {γ : ℝ}
    (h : |γ| < bandInner qPlus qMinus) :
    cutRoot qPlus qMinus (γ : ℂ) = -(Real.sqrt (discPolyReal qPlus qMinus γ) : ℂ) := by
  have hu₁ : gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 < 0 := by
    rw [gammaSqParamReal_sub_u₁_eq]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_sq_neg_of_lt h)
  have hu₂ : gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 < 0 := by
    rw [gammaSqParamReal_sub_u₂_eq]
    exact mul_neg_of_pos_of_neg (by positivity)
      (sub_sq_neg_of_lt (h.trans_le (bandInner_le_bandOuter _ _)))
  rw [cutRoot, gammaSqParam_ofReal]; norm_cast
  rw [complex_sqrt_ofReal_nonneg (div_nonneg_of_nonpos hu₁.le hu₂.le)]; norm_cast
  set d₁ := gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2
  set d₂ := gammaSqParamReal qPlus qMinus γ - (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2
  calc d₂ * Real.sqrt (d₁ / d₂)
      = -(Real.sqrt (d₂ ^ 2) * Real.sqrt (d₁ / d₂)) := by
          rw [Real.sqrt_sq_eq_abs, abs_of_neg hu₂]; ring
    _ = -Real.sqrt (d₂ ^ 2 * (d₁ / d₂)) := by rw [← Real.sqrt_mul (sq_nonneg _)]
    _ = -Real.sqrt (d₁ * d₂) := by congr 2; field_simp [hu₂.ne']
    _ = -Real.sqrt (discPolyReal qPlus qMinus γ) := by rw [discPolyReal_eq_mul_branchDiffs]

/-- Value of `cutRoot` at $\gamma = 0$: $\mathcal{R}(0) = -|q_+ - q_-|$. -/
theorem cutRoot_zero (qPlus qMinus : ℕ) :
    cutRoot qPlus qMinus 0 = -((|(qPlus : ℝ) - (qMinus : ℝ)| : ℝ) : ℂ) := by
  by_cases hne : qPlus = qMinus
  · subst hne; simp [cutRoot]
  · have h := cutRoot_of_lt_bandInner hne
      (by rw [abs_zero]; exact (bandInner_pos_iff qPlus qMinus).mpr hne)
    rw [Complex.ofReal_zero] at h
    have hd : discPolyReal qPlus qMinus 0 = ((qPlus : ℝ) - (qMinus : ℝ)) ^ 2 := by
      simp [discPolyReal]
    rw [h, hd, Real.sqrt_sq_eq_abs]

/-- On the closed spectral bands $[-b, -a] \cup [a, b]$, $\mathcal{R}(\gamma)$ is purely
imaginary (`re = 0`). -/
theorem cutRoot_re_eq_zero_of_mem_band {qPlus qMinus : ℕ} {γ : ℝ}
    (h : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    (cutRoot qPlus qMinus (γ : ℂ)).re = 0 := by
  have hsq : (cutRoot qPlus qMinus (γ : ℂ)) ^ 2 = (discPolyReal qPlus qMinus γ : ℂ) := by
    rw [cutRoot_sq, discPoly_ofReal]
  have hre_sq : (cutRoot qPlus qMinus (γ : ℂ)).re ^ 2 -
      (cutRoot qPlus qMinus (γ : ℂ)).im ^ 2 = discPolyReal qPlus qMinus γ := by
    have := congrArg Complex.re hsq; simpa [sq, Complex.mul_re] using this
  have him_eq : (cutRoot qPlus qMinus (γ : ℂ)).re *
      (cutRoot qPlus qMinus (γ : ℂ)).im = 0 := by
    have := congrArg Complex.im hsq
    simp only [sq, Complex.mul_im, Complex.ofReal_im] at this; linarith
  have hnonpos : discPolyReal qPlus qMinus γ ≤ 0 := discPolyReal_nonpos_of_mem_band h
  by_contra hr
  have him0 : (cutRoot qPlus qMinus (γ : ℂ)).im = 0 := (mul_eq_zero.mp him_eq).resolve_left hr
  have : 0 < (cutRoot qPlus qMinus (γ : ℂ)).re ^ 2 := sq_pos_of_ne_zero hr
  rw [him0] at hre_sq; linarith

private lemma mobius_mem_slitPlane_off_band (qPlus qMinus : ℕ) {γ : ℂ}
    (hγ : γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨ bandOuter qPlus qMinus < |γ.re|) :
    gammaSqParam qPlus qMinus γ - (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) ≠ 0 ∧
      (gammaSqParam qPlus qMinus γ - (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)) /
        (gammaSqParam qPlus qMinus γ -
          (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)) ∈ Complex.slitPlane := by
  set Γ := gammaSqParam qPlus qMinus γ
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set c : ℝ := ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)
  have hc : 0 < c := by positivity
  set r₁ : ℝ := (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2
  set r₂ : ℝ := (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2
  have hΓ_re : Γ.re = c * (γ.re ^ 2 - γ.im ^ 2) := by
    simp [Γ, gammaSqParam, sq, Complex.mul_re, c]
  have hΓ_im : Γ.im = 2 * c * γ.re * γ.im := by
    simp [Γ, gammaSqParam, sq, Complex.mul_im, c]; ring
  have hne : Γ - u₂ ≠ 0 := by
    intro heq
    have him_eq : Γ.im = 0 := by
      have := congrArg Complex.im heq
      simp only [Complex.sub_im, u₂, Complex.ofReal_im, Complex.zero_im, sub_zero] at this
      exact this
    by_cases him : γ.im ≠ 0
    · have hx0 : γ.re = 0 := by
        rw [hΓ_im] at him_eq
        rcases mul_eq_zero.mp him_eq with h1 | hy0
        · exact (mul_eq_zero.mp h1).resolve_left (by linarith)
        · exact absurd hy0 him
      have hre_eq : Γ.re = r₂ := by
        have := congrArg Complex.re heq
        simp only [Complex.sub_re, u₂, Complex.ofReal_re, Complex.zero_re, sub_eq_zero] at this
        exact this
      rw [hΓ_re, hx0] at hre_eq
      nlinarith [mul_pos hc (sq_pos_of_ne_zero him),
        sq_nonneg (Real.sqrt qPlus + Real.sqrt qMinus)]
    · push Not at him
      have hγ_real : γ = (γ.re : ℂ) := Complex.ext rfl him
      have hdisc0 : (discPolyReal qPlus qMinus γ.re : ℂ) = 0 := by
        rw [← discPoly_ofReal, ← hγ_real, discPoly_eq_sub_branchRoots]
        exact mul_eq_zero_of_right _ heq
      have hdisc_r : discPolyReal qPlus qMinus γ.re = 0 := by exact_mod_cast hdisc0
      rcases hγ with him' | hlt | hgt
      · exact absurd him him'
      · exact (discPolyReal_pos_of_lt_bandInner hlt).ne' hdisc_r
      · exact (discPolyReal_pos_of_bandOuter_lt hgt).ne' hdisc_r
  refine ⟨hne, ?_⟩
  by_cases hdeg : qPlus = 0 ∨ qMinus = 0
  · have hu : u₁ = u₂ := by rcases hdeg with rfl | rfl <;> simp [u₁, u₂]
    rw [hu, div_self hne]; exact Complex.one_mem_slitPlane
  · push Not at hdeg
    obtain ⟨hp0, hm0⟩ := hdeg
    have hr₁_lt_r₂ : r₁ < r₂ := by
      have h1 : 0 < Real.sqrt qPlus := Real.sqrt_pos.mpr (by positivity)
      have h2 : 0 < Real.sqrt qMinus := Real.sqrt_pos.mpr (by positivity)
      dsimp only [r₁, r₂]; nlinarith
    have hnsq : 0 < Complex.normSq (Γ - u₂) := Complex.normSq_pos.mpr hne
    rw [div_eq_mul_inv, Complex.inv_def, Complex.slitPlane, Set.mem_ofPred_eq]
    have him_div : ((Γ - u₁) * (starRingEnd ℂ (Γ - u₂) *
        (((Complex.normSq (Γ - u₂))⁻¹ : ℝ) : ℂ))).im =
        (-(r₂ - r₁) * Γ.im) / Complex.normSq (Γ - u₂) := by
      rw [← mul_assoc]
      simp only [u₁, u₂, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
    have hre_div : ((Γ - u₁) * (starRingEnd ℂ (Γ - u₂) *
        (((Complex.normSq (Γ - u₂))⁻¹ : ℝ) : ℂ))).re =
        ((Γ.re - r₁) * (Γ.re - r₂) + Γ.im ^ 2) / Complex.normSq (Γ - u₂) := by
      rw [← mul_assoc]
      simp only [u₁, u₂, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.sub_re,
        Complex.sub_im, Complex.conj_re, Complex.conj_im]; ring
    by_cases him : γ.im ≠ 0
    · by_cases hx0 : γ.re = 0
      · left; rw [hre_div]; refine div_pos ?_ hnsq; rw [hΓ_re, hx0]
        nlinarith [mul_pos hc (sq_pos_of_ne_zero him),
          sq_nonneg (Real.sqrt qPlus - Real.sqrt qMinus),
          sq_nonneg (Real.sqrt qPlus + Real.sqrt qMinus), sq_nonneg Γ.im]
      · right; rw [him_div]; refine div_ne_zero ?_ hnsq.ne'; rw [hΓ_im]
        exact mul_ne_zero (by linarith) (mul_ne_zero (mul_ne_zero (by linarith) hx0) him)
    · push Not at him
      rcases hγ with him' | hlt | hgt
      · exact absurd him him'
      · left; rw [hre_div]; refine div_pos ?_ hnsq
        have hlt2 : γ.re ^ 2 < bandInner qPlus qMinus ^ 2 := sub_lt_zero.mp (sub_sq_neg_of_lt hlt)
        rw [bandInner_sq] at hlt2; have hmul := (lt_div_iff₀ hc).mp hlt2
        have hre_lt : Γ.re < r₁ := by rw [hΓ_re, him]; dsimp only [r₁]; nlinarith
        nlinarith [sq_nonneg Γ.im]
      · left; rw [hre_div]; refine div_pos ?_ hnsq
        have hgt2 : bandOuter qPlus qMinus ^ 2 < γ.re ^ 2 :=
          sub_pos.mp (sub_sq_pos_of_lt (bandOuter_nonneg _ _) hgt)
        rw [bandOuter_sq] at hgt2; have hmul := (div_lt_iff₀ hc).mp hgt2
        have hre_gt : r₂ < Γ.re := by rw [hΓ_re, him]; dsimp only [r₂]; nlinarith
        nlinarith [sq_nonneg Γ.im]

/-- Continuity of `cutRoot` off the branch cuts $[-b, -a] \cup [a, b]$. -/
theorem continuousOn_cutRoot (qPlus qMinus : ℕ) :
    ContinuousOn (cutRoot qPlus qMinus)
      {γ : ℂ | γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨
        bandOuter qPlus qMinus < |γ.re|} := by
  intro γ hγ
  obtain ⟨hne, hslit⟩ := mobius_mem_slitPlane_off_band qPlus qMinus hγ
  have hΓ_cont : Continuous (gammaSqParam qPlus qMinus) := by unfold gammaSqParam; fun_prop
  set f : ℂ → ℂ := fun z ↦
    (gammaSqParam qPlus qMinus z - (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)) /
      (gammaSqParam qPlus qMinus z - (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ))
  have hf_cont : ContinuousAt f γ :=
    (hΓ_cont.continuousAt.sub continuousAt_const).div
      (hΓ_cont.continuousAt.sub continuousAt_const) hne
  have hsqrt_cont : ContinuousAt Complex.sqrt (f γ) :=
    @continuousAt_cpow_const _ (2⁻¹ : ℂ) hslit
  exact ((hΓ_cont.continuousAt.sub continuousAt_const).mul
    (hsqrt_cont.comp hf_cont)).continuousWithinAt

end CutRoot

/-! ### 3. Nearest-Neighbor Generalized Hitting Probabilities $F^\pm, \widetilde{F}^\pm$ -/

section GeneralizedHittingProbabilities

/-- Nearest-neighbor generalized hitting probability $F^+(\gamma)$ from an even vertex. -/
noncomputable def genHitPlus (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
    (2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ)

/-- Definitional unfolding of `genHitPlus`. -/
theorem genHitPlus_def (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitPlus qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
        (2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ) := by rfl

/-- Nearest-neighbor generalized hitting probability $F^-(\gamma)$ from an odd vertex. -/
noncomputable def genHitMinus (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ + ((qPlus : ℂ) - (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
    (2 * (qPlus : ℂ) * ((qMinus : ℂ) + 1) * γ)

/-- Definitional unfolding of `genHitMinus`. -/
theorem genHitMinus_def (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinus qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ + ((qPlus : ℂ) - (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
        (2 * (qPlus : ℂ) * ((qMinus : ℂ) + 1) * γ) := by rfl

/-- Non-acceptable determination $\widetilde{F}^+(\gamma)$ from an even vertex. -/
noncomputable def genHitPlusTilde (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
    (2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ)

/-- Definitional unfolding of `genHitPlusTilde`. -/
theorem genHitPlusTilde_def (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitPlusTilde qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
        (2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * γ) := by rfl

/-- Non-acceptable determination $\widetilde{F}^-(\gamma)$ from an odd vertex. -/
noncomputable def genHitMinusTilde (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ + ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
    (2 * (qPlus : ℂ) * ((qMinus : ℂ) + 1) * γ)

/-- Definitional unfolding of `genHitMinusTilde`. -/
theorem genHitMinusTilde_def (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinusTilde qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ + ((qPlus : ℂ) - (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
        (2 * (qPlus : ℂ) * ((qMinus : ℂ) + 1) * γ) := by rfl

/-- Oddness of $F^+(\gamma)$. -/
@[simp] theorem genHitPlus_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitPlus qPlus qMinus (-γ) = -genHitPlus qPlus qMinus γ := by
  simp [genHitPlus, mul_neg, div_neg]

/-- Oddness of $F^-(\gamma)$. -/
@[simp] theorem genHitMinus_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinus qPlus qMinus (-γ) = -genHitMinus qPlus qMinus γ := by
  simp [genHitMinus, mul_neg, div_neg]

/-- Oddness of $\widetilde{F}^+(\gamma)$. -/
@[simp] theorem genHitPlusTilde_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitPlusTilde qPlus qMinus (-γ) = -genHitPlusTilde qPlus qMinus γ := by
  simp [genHitPlusTilde, mul_neg, div_neg]

/-- Oddness of $\widetilde{F}^-(\gamma)$. -/
@[simp] theorem genHitMinusTilde_neg (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinusTilde qPlus qMinus (-γ) = -genHitMinusTilde qPlus qMinus γ := by
  simp [genHitMinusTilde, mul_neg, div_neg]

private lemma genHitPlus_mul_genHitMinus_aux {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
        (2 * (qPlus : ℂ) * (qMinus : ℂ)) := by
  have hsq := cutRoot_sq qPlus qMinus γ; rw [discPoly] at hsq
  rw [genHitPlus, genHitMinus]
  field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne',
    show (qPlus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qPlus,
    show (qMinus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qMinus, hγ]
  have hΓ : gammaSqParam qPlus qMinus γ = ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * γ ^ 2 := rfl
  linear_combination
    hsq + 2 * (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) -
      cutRoot qPlus qMinus γ) * hΓ

/-- First coupled quadratic recurrence $\gamma F^+(\gamma) = (1 + q_+ F^+(\gamma)F^-(\gamma)) /
(q_+ + 1)$. -/
theorem genHitPlus_quadratic_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    γ * genHitPlus qPlus qMinus γ =
      (1 + (qPlus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) /
        ((qPlus : ℂ) + 1) := by
  rw [mul_assoc, genHitPlus_mul_genHitMinus_aux hp hm hγ, genHitPlus]
  field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne',
    show (qPlus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qPlus, hγ]; ring

/-- Second coupled quadratic recurrence $\gamma F^-(\gamma) = (1 + q_- F^+(\gamma)F^-(\gamma)) /
(q_- + 1)$. -/
theorem genHitMinus_quadratic_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    γ * genHitMinus qPlus qMinus γ =
      (1 + (qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ) /
        ((qMinus : ℂ) + 1) := by
  rw [mul_assoc, genHitPlus_mul_genHitMinus_aux hp hm hγ, genHitMinus]
  field_simp [Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne',
    show (qMinus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qMinus, hγ]; ring

/-- Product identity $F^+(\gamma)\widetilde{F}^+(\gamma) = (q_- + 1)/(q_-(q_+ + 1))$. -/
theorem genHitPlus_mul_tilde {qPlus qMinus : ℕ} (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitPlus qPlus qMinus γ * genHitPlusTilde qPlus qMinus γ =
      ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) := by
  have hsq := cutRoot_sq qPlus qMinus γ; have hdisc := discPoly_eq_sub_diff_sq qPlus qMinus γ
  have hΓ : gammaSqParam qPlus qMinus γ = ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * γ ^ 2 := rfl
  rw [genHitPlus, genHitPlusTilde]
  field_simp [Nat.cast_ne_zero.mpr hm.ne',
    show (qPlus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qPlus, hγ]
  linear_combination -hsq - hdisc + 4 * (qMinus : ℂ) * hΓ

/-- Product identity $F^-(\gamma)\widetilde{F}^-(\gamma) = (q_+ + 1)/(q_+(q_- + 1))$. -/
theorem genHitMinus_mul_tilde {qPlus qMinus : ℕ} (hp : 0 < qPlus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitMinus qPlus qMinus γ * genHitMinusTilde qPlus qMinus γ =
      ((qPlus : ℂ) + 1) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1)) := by
  have hsq := cutRoot_sq qPlus qMinus γ; have hdisc := discPoly_eq_add_diff_sq qPlus qMinus γ
  have hΓ : gammaSqParam qPlus qMinus γ = ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * γ ^ 2 := rfl
  rw [genHitMinus, genHitMinusTilde]
  field_simp [Nat.cast_ne_zero.mpr hp.ne',
    show (qMinus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qMinus, hγ]
  linear_combination -hsq - hdisc + 4 * (qPlus : ℂ) * hΓ

/-- Non-vanishing of $F^+(\gamma)$ for $\gamma \neq 0$. -/
theorem genHitPlus_ne_zero {qPlus qMinus : ℕ} (hm : 0 < qMinus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitPlus qPlus qMinus γ ≠ 0 := by
  intro hzero; have hprod := genHitPlus_mul_tilde (qPlus := qPlus) hm hγ
  rw [hzero, zero_mul] at hprod
  exact div_ne_zero (by exact_mod_cast Nat.succ_ne_zero qMinus)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (by exact_mod_cast Nat.succ_ne_zero qPlus))
    hprod.symm

/-- Non-vanishing of $F^-(\gamma)$ for $\gamma \neq 0$. -/
theorem genHitMinus_ne_zero {qPlus qMinus : ℕ} (hp : 0 < qPlus) {γ : ℂ} (hγ : γ ≠ 0) :
    genHitMinus qPlus qMinus γ ≠ 0 := by
  intro hzero; have hprod := genHitMinus_mul_tilde (qMinus := qMinus) hp hγ
  rw [hzero, zero_mul] at hprod
  exact div_ne_zero (by exact_mod_cast Nat.succ_ne_zero qPlus)
    (mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne') (by exact_mod_cast Nat.succ_ne_zero qMinus))
    hprod.symm

private lemma cutRoot_one_eq {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    cutRoot qPlus qMinus 1 = (((qPlus : ℝ) * (qMinus : ℝ) - 1 : ℝ) : ℂ) := by
  have h := cutRoot_of_bandOuter_lt (by rw [abs_one]; exact bandOuter_lt_one hp hm)
  rw [Complex.ofReal_one] at h; rw [h]; congr 1
  rw [show discPolyReal qPlus qMinus 1 = ((qPlus : ℝ) * (qMinus : ℝ) - 1) ^ 2 by
        rw [discPolyReal, gammaSqParamReal]; ring,
    Real.sqrt_sq (by nlinarith [show (1 : ℝ) ≤ qPlus from Nat.one_le_cast.mpr hp.le,
      show (1 : ℝ) ≤ qMinus from Nat.one_le_cast.mpr hm.le])]

/-- Specialization at $\gamma = 1$: $F^+(1) = (q_- + 1)/(q_-(q_+ + 1))$. -/
theorem genHitPlus_one {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    genHitPlus qPlus qMinus 1 = ((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) := by
  rw [genHitPlus, cutRoot_one_eq hp hm, gammaSqParam]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : qMinus ≠ 0),
    show (qPlus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qPlus]; ring

/-- Specialization at $\gamma = 1$: $F^-(1) = (q_+ + 1)/(q_+(q_- + 1))$. -/
theorem genHitMinus_one {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    genHitMinus qPlus qMinus 1 = ((qPlus : ℂ) + 1) / ((qPlus : ℂ) * ((qMinus : ℂ) + 1)) := by
  rw [genHitMinus, cutRoot_one_eq hp hm, gammaSqParam]; push_cast
  field_simp [Nat.cast_ne_zero.mpr (by omega : qPlus ≠ 0),
    show (qMinus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qMinus]; ring

/-- Transience bound $0 < \mathrm{Re}(F^+(1)) < 1$ for $q_+, q_- > 1$. -/
theorem genHitPlus_one_re_lt_one {qPlus qMinus : ℕ} (hp : 1 < qPlus) (hm : 1 < qMinus) :
    0 < (genHitPlus qPlus qMinus 1).re ∧ (genHitPlus qPlus qMinus 1).re < 1 := by
  rw [genHitPlus_one hp hm, show (((qMinus : ℂ) + 1) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))) =
      ((((qMinus : ℝ) + 1) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1)) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]
  have hq1 : (1 : ℝ) < qPlus := Nat.one_lt_cast.mpr hp
  have hq2 : (1 : ℝ) < qMinus := Nat.one_lt_cast.mpr hm
  exact ⟨div_pos (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by nlinarith)⟩

/-- Homogeneous specialization $F^+(1) = F^-(1) = 1/q$ for $q_+ = q_- = q > 1$. -/
theorem genHitPlus_diag_one {q : ℕ} (hq : 1 < q) : genHitPlus q q 1 = 1 / (q : ℂ) := by
  rw [genHitPlus_one hq hq]
  field_simp [show (q : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero q]

/-- Pole residue at $\gamma = 0$ when $q_+ < q_-$:
$\lim_{\gamma \to 0} \gamma F^+(\gamma) = (q_- - q_+)/(q_-(q_+ + 1))$. -/
theorem tendsto_mul_genHitPlus_zero_of_lt {qPlus qMinus : ℕ} (hm : 0 < qMinus)
    (hlt : qPlus < qMinus) :
    Tendsto (fun γ : ℝ ↦ (γ : ℂ) * genHitPlus qPlus qMinus (γ : ℂ))
      (𝓝[≠] 0) (𝓝 (((qMinus : ℂ) - (qPlus : ℂ)) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)))) := by
  have hne : qPlus ≠ qMinus := hlt.ne
  have ha_pos : 0 < bandInner qPlus qMinus := (bandInner_pos_iff qPlus qMinus).mpr hne
  have hm0 : (qMinus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hp1 : (qPlus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qPlus
  have hev : ∀ᶠ γ : ℝ in 𝓝[≠] 0,
      (γ : ℂ) * genHitPlus qPlus qMinus (γ : ℂ) =
        (((gammaSqParamReal qPlus qMinus γ - ((qPlus : ℝ) - (qMinus : ℝ)) +
            Real.sqrt (discPolyReal qPlus qMinus γ)) /
          (2 * (qMinus : ℝ) * ((qPlus : ℝ) + 1)) : ℝ) : ℂ) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 ha_pos),
      self_mem_nhdsWithin] with γ hball hγ0
    rw [Real.dist_eq, sub_zero] at hball
    rw [genHitPlus, cutRoot_of_lt_bandInner hne hball, gammaSqParam_ofReal]
    push_cast; field_simp [hm0, hp1, Complex.ofReal_ne_zero.mpr hγ0]; ring
  rw [tendsto_congr' hev]
  have hcont : ContinuousAt (fun γ : ℝ ↦
      (((gammaSqParamReal qPlus qMinus γ - ((qPlus : ℝ) - (qMinus : ℝ)) +
          Real.sqrt (discPolyReal qPlus qMinus γ)) /
        (2 * (qMinus : ℝ) * ((qPlus : ℝ) + 1)) : ℝ) : ℂ)) 0 := by
    simp only [gammaSqParamReal, discPolyReal]; fun_prop
  have hlim : (((gammaSqParamReal qPlus qMinus 0 - ((qPlus : ℝ) - (qMinus : ℝ)) +
        Real.sqrt (discPolyReal qPlus qMinus 0)) /
      (2 * (qMinus : ℝ) * ((qPlus : ℝ) + 1)) : ℝ) : ℂ) =
      ((qMinus : ℂ) - (qPlus : ℂ)) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1)) := by
    have hdisc0 : discPolyReal qPlus qMinus 0 = ((qMinus : ℝ) - (qPlus : ℝ)) ^ 2 := by
      simp [discPolyReal]; ring
    rw [gammaSqParamReal_zero, hdisc0, Real.sqrt_sq (sub_nonneg.mpr (Nat.cast_le.mpr hlt.le))]
    push_cast; field_simp [hm0, hp1]; ring
  rw [← hlim]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Divergence of $\|F^+(\gamma)\|$ as $\gamma \to 0$ when $q_+ < q_-$. -/
theorem tendsto_norm_genHitPlus_zero_of_lt {qPlus qMinus : ℕ} (hm : 0 < qMinus)
    (hlt : qPlus < qMinus) :
    Tendsto (fun γ : ℝ ↦ ‖genHitPlus qPlus qMinus (γ : ℂ)‖) (𝓝[≠] 0) atTop := by
  have hres := tendsto_mul_genHitPlus_zero_of_lt hm hlt
  have hdiff_ne : (qMinus : ℂ) - (qPlus : ℂ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast hlt.ne')
  have hc_pos : 0 < ‖((qMinus : ℂ) - (qPlus : ℂ)) / ((qMinus : ℂ) * ((qPlus : ℂ) + 1))‖ :=
    norm_pos_iff.mpr (div_ne_zero hdiff_ne
      (mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (by exact_mod_cast Nat.succ_ne_zero qPlus)))
  have hinv : Tendsto (fun γ : ℝ ↦ |γ|⁻¹) (𝓝[≠] 0) atTop :=
    Tendsto.inv_tendsto_nhdsGT_zero tendsto_abs_nhdsNE_zero
  have hmul : Tendsto (fun γ : ℝ ↦
      ‖(γ : ℂ) * genHitPlus qPlus qMinus (γ : ℂ)‖ * |γ|⁻¹) (𝓝[≠] 0) atTop :=
    Filter.Tendsto.pos_mul_atTop hc_pos hres.norm hinv
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with γ hγ0
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm |γ|, mul_assoc,
    mul_inv_cancel₀ (abs_ne_zero.mpr hγ0), mul_one]

/-- Linear vanishing of $F^-(\gamma)$ as $\gamma \to 0$ when $q_+ < q_-$:
$\lim_{\gamma \to 0} F^-(\gamma)/\gamma = -(q_+ + 1)/(q_- - q_+)$. -/
theorem tendsto_genHitMinus_div_zero_of_lt {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hlt : qPlus < qMinus) :
    Tendsto (fun γ : ℝ ↦ genHitMinus qPlus qMinus (γ : ℂ) / (γ : ℂ))
      (𝓝[≠] 0) (𝓝 (-(((qPlus : ℂ) + 1) / ((qMinus : ℂ) - (qPlus : ℂ))))) := by
  have hne : qPlus ≠ qMinus := hlt.ne
  have ha_pos : 0 < bandInner qPlus qMinus := (bandInner_pos_iff qPlus qMinus).mpr hne
  have hp0 : (qPlus : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hm1 : (qMinus : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero qMinus
  have hdiff_pos : 0 < (qMinus : ℝ) - (qPlus : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have hdiff_ne : (qMinus : ℂ) - (qPlus : ℂ) ≠ 0 := by exact_mod_cast hdiff_pos.ne'
  have hev : ∀ᶠ γ : ℝ in 𝓝[≠] 0,
      genHitMinus qPlus qMinus (γ : ℂ) / (γ : ℂ) =
        (((-2 * ((qPlus : ℝ) + 1)) /
          (Real.sqrt (discPolyReal qPlus qMinus γ) +
            ((qMinus : ℝ) - (qPlus : ℝ)) - gammaSqParamReal qPlus qMinus γ) : ℝ) : ℂ) := by
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds 0 ha_pos),
      self_mem_nhdsWithin] with γ hball hγ0
    rw [Real.dist_eq, sub_zero] at hball
    have hcut := cutRoot_of_lt_bandInner hne hball
    have hdisc_pos : 0 < discPolyReal qPlus qMinus γ := discPolyReal_pos_of_lt_bandInner hball
    have hden_pos : 0 < Real.sqrt (discPolyReal qPlus qMinus γ) +
        ((qMinus : ℝ) - (qPlus : ℝ)) - gammaSqParamReal qPlus qMinus γ := by
      have hsq : γ ^ 2 < bandInner qPlus qMinus ^ 2 := by
        nlinarith [bandInner_nonneg qPlus qMinus, abs_nonneg γ, sq_abs γ]
      rw [bandInner_sq] at hsq
      have hmul :=
        (lt_div_iff₀ (by positivity : (0 : ℝ) < ((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1))).mp hsq
      have h1 := Real.sq_sqrt (Nat.cast_nonneg qPlus)
      have h2 := Real.sq_sqrt (Nat.cast_nonneg qMinus)
      have hΓ_lt : gammaSqParamReal qPlus qMinus γ < (qMinus : ℝ) - (qPlus : ℝ) := by
        rw [gammaSqParamReal]; nlinarith [show (0 : ℝ) < qPlus from Nat.cast_pos.mpr hp,
          show (0 : ℝ) ≤ Real.sqrt qPlus * Real.sqrt qMinus by positivity]
      linarith [Real.sqrt_pos.mpr hdisc_pos]
    have hden_ne : (Real.sqrt (discPolyReal qPlus qMinus γ) : ℂ) +
        ((qMinus : ℂ) - (qPlus : ℂ)) - (gammaSqParamReal qPlus qMinus γ : ℂ) ≠ 0 := by
      exact_mod_cast hden_pos.ne'
    have hsq_c : (Real.sqrt (discPolyReal qPlus qMinus γ) : ℂ) ^ 2 =
        (discPolyReal qPlus qMinus γ : ℂ) := by norm_cast; exact Real.sq_sqrt hdisc_pos.le
    have hdisc_c := discPoly_eq_add_diff_sq qPlus qMinus (γ : ℂ)
    rw [discPoly_ofReal, gammaSqParam_ofReal] at hdisc_c
    rw [genHitMinus, hcut, gammaSqParam_ofReal]; push_cast
    field_simp [hp0, hm1, Complex.ofReal_ne_zero.mpr hγ0, hden_ne]
    have hΓr : (gammaSqParamReal qPlus qMinus γ : ℂ) =
        ((qPlus : ℂ) + 1) * ((qMinus : ℂ) + 1) * (γ : ℂ) ^ 2 := by simp [gammaSqParamReal]
    ring_nf; rw [hsq_c, hdisc_c, hΓr]; ring
  rw [tendsto_congr' hev]
  have hdisc0 : discPolyReal qPlus qMinus 0 = ((qMinus : ℝ) - (qPlus : ℝ)) ^ 2 := by
    simp [discPolyReal]; ring
  have hden0 : Real.sqrt (discPolyReal qPlus qMinus 0) +
      ((qMinus : ℝ) - (qPlus : ℝ)) - gammaSqParamReal qPlus qMinus 0 ≠ 0 := by
    rw [gammaSqParamReal_zero, hdisc0, Real.sqrt_sq hdiff_pos.le]; linarith
  have hcont : ContinuousAt (fun γ : ℝ ↦
      (((-2 * ((qPlus : ℝ) + 1)) /
        (Real.sqrt (discPolyReal qPlus qMinus γ) +
          ((qMinus : ℝ) - (qPlus : ℝ)) - gammaSqParamReal qPlus qMinus γ) : ℝ) : ℂ)) 0 := by
    refine Complex.continuous_ofReal.continuousAt.comp
      (ContinuousAt.div continuousAt_const ?_ hden0)
    simp only [discPolyReal, gammaSqParamReal]; fun_prop
  have hlim : (((-2 * ((qPlus : ℝ) + 1)) /
      (Real.sqrt (discPolyReal qPlus qMinus 0) +
        ((qMinus : ℝ) - (qPlus : ℝ)) - gammaSqParamReal qPlus qMinus 0) : ℝ) : ℂ) =
      -(((qPlus : ℂ) + 1) / ((qMinus : ℂ) - (qPlus : ℂ))) := by
    rw [gammaSqParamReal_zero, hdisc0, Real.sqrt_sq hdiff_pos.le]
    push_cast; field_simp [hdiff_ne]; ring
  rw [← hlim]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Vanishing of $F^-(\gamma)$ at $\gamma = 0$ when $q_+ < q_-$. -/
theorem tendsto_genHitMinus_zero_of_lt {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    (hlt : qPlus < qMinus) :
    Tendsto (fun γ : ℝ ↦ genHitMinus qPlus qMinus (γ : ℂ)) (𝓝 0) (𝓝 0) := by
  have hmul : Tendsto (fun γ : ℝ ↦ (γ : ℂ) * (genHitMinus qPlus qMinus (γ : ℂ) / (γ : ℂ)))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).mul
      (tendsto_genHitMinus_div_zero_of_lt hp hlt)
  have heq : Tendsto (fun γ : ℝ ↦ genHitMinus qPlus qMinus (γ : ℂ)) (𝓝[≠] 0) (𝓝 0) :=
    hmul.congr' (by filter_upwards [self_mem_nhdsWithin] with γ hγ0
                    exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hγ0))
  rw [Metric.tendsto_nhds] at heq ⊢
  intro ε hε; filter_upwards [eventually_nhdsWithin_iff.mp (heq ε hε)] with γ hγ
  by_cases hγ0 : γ = 0
  · subst hγ0; simpa [genHitMinus] using hε
  · exact hγ hγ0

private lemma cutRoot_im_sq_of_mem_band {qPlus qMinus : ℕ} {γ : ℝ}
    (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    (cutRoot qPlus qMinus (γ : ℂ)).im ^ 2 = -discPolyReal qPlus qMinus γ := by
  have hre0 := cutRoot_re_eq_zero_of_mem_band hγ
  have hsq : (cutRoot qPlus qMinus (γ : ℂ)) ^ 2 = (discPolyReal qPlus qMinus γ : ℂ) := by
    rw [cutRoot_sq, discPoly_ofReal]
  have := congrArg Complex.re hsq
  simp only [sq, Complex.mul_re, hre0, zero_mul, zero_sub, Complex.ofReal_re] at this; linarith

/-- Constant modulus of $F^+(\gamma)$ on the spectral bands $[-b, -a] \cup [a, b]$. -/
theorem norm_genHitPlus_of_mem_band {qPlus qMinus : ℕ} (hm : 0 < qMinus)
    {γ : ℝ} (hγ0 : γ ≠ 0)
    (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    ‖genHitPlus qPlus qMinus (γ : ℂ)‖ =
      Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qMinus * ((qPlus : ℝ) + 1)) := by
  have hre0 := cutRoot_re_eq_zero_of_mem_band hγ; have him_sq := cutRoot_im_sq_of_mem_band hγ
  have hnum_nsq : Complex.normSq
      (gammaSqParam qPlus qMinus (γ : ℂ) - ((qPlus : ℂ) - (qMinus : ℂ)) -
        cutRoot qPlus qMinus (γ : ℂ)) = 4 * (qMinus : ℝ) * gammaSqParamReal qPlus qMinus γ := by
    rw [Complex.normSq_apply, gammaSqParam_ofReal]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.natCast_re, hre0, sub_zero,
      Complex.sub_im, Complex.ofReal_im, Complex.natCast_im, zero_sub, mul_neg, neg_mul, neg_neg]
    rw [← sq, ← sq, him_sq, discPolyReal_eq_sub_diff_sq]; ring
  have hden_eq : (2 * (qMinus : ℂ) * ((qPlus : ℂ) + 1) * (γ : ℂ)) =
      ((2 * (qMinus : ℝ) * ((qPlus : ℝ) + 1) * γ : ℝ) : ℂ) := by push_cast; rfl
  have hnsq : Complex.normSq (genHitPlus qPlus qMinus (γ : ℂ)) =
      (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) / ((qMinus : ℝ) * ((qPlus : ℝ) + 1) ^ 2) := by
    rw [genHitPlus, Complex.normSq_div, hnum_nsq, hden_eq, Complex.normSq_ofReal,
      gammaSqParamReal]
    field_simp [Nat.cast_ne_zero.mpr hm.ne', show (qPlus : ℝ) + 1 ≠ 0 by positivity, hγ0]; ring
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, hnsq,
    Real.sqrt_div (by positivity), Real.sqrt_mul (Nat.cast_nonneg _),
    Real.sqrt_sq (by positivity), mul_comm]

private lemma genHitMinus_eq_swap (qPlus qMinus : ℕ) (γ : ℂ) :
    genHitMinus qPlus qMinus γ = genHitPlus qMinus qPlus γ := by
  have hΓ : gammaSqParam qMinus qPlus γ = gammaSqParam qPlus qMinus γ := by
    rw [gammaSqParam, gammaSqParam]; ring
  have hu₁ : (((Real.sqrt qMinus - Real.sqrt qPlus) ^ 2 : ℝ) : ℂ) =
      (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) := by congr 1; ring
  have hu₂ : (((Real.sqrt qMinus + Real.sqrt qPlus) ^ 2 : ℝ) : ℂ) =
      (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ) := by congr 1; ring
  have hcut : cutRoot qMinus qPlus γ = cutRoot qPlus qMinus γ := by
    simp only [cutRoot, hΓ, hu₁, hu₂]
  rw [genHitMinus, genHitPlus, hcut, hΓ]; ring

/-- Constant modulus of $F^-(\gamma)$ on the spectral bands $[-b, -a] \cup [a, b]$. -/
theorem norm_genHitMinus_of_mem_band {qPlus qMinus : ℕ} (hp : 0 < qPlus)
    {γ : ℝ} (hγ0 : γ ≠ 0)
    (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    ‖genHitMinus qPlus qMinus (γ : ℂ)‖ =
      Real.sqrt (((qPlus : ℝ) + 1) * ((qMinus : ℝ) + 1)) /
        (Real.sqrt qPlus * ((qMinus : ℝ) + 1)) := by
  have ha : bandInner qMinus qPlus = bandInner qPlus qMinus := by
    simp only [bandInner, abs_sub_comm, mul_comm]
  have hb : bandOuter qMinus qPlus = bandOuter qPlus qMinus := by
    simp only [bandOuter, add_comm, mul_comm]
  rw [genHitMinus_eq_swap, norm_genHitPlus_of_mem_band hp hγ0 (ha ▸ hb ▸ hγ), mul_comm]

end GeneralizedHittingProbabilities

/-! ### 4. Product Functions `hitProdB` ($\mathfrak{B}$) and `hitProdBTilde` -/

section ProductFunctionB

/-- The product function $\mathfrak{B}(\gamma) = \mathfrak{q} F^+(\gamma) F^-(\gamma) =
(\Gamma - (q_+ + q_-) - \mathcal{R}(\gamma))/(2\mathfrak{q})$ with removable singularity at
$\gamma = 0$ resolved. -/
noncomputable def hitProdB (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
    (2 * (qmean qPlus qMinus : ℂ))

/-- The reciprocal product function $\widetilde{\mathfrak{B}}(\gamma) =
\mathfrak{q} \widetilde{F}^+(\gamma) \widetilde{F}^-(\gamma) =
(\Gamma - (q_+ + q_-) + \mathcal{R}(\gamma))/(2\mathfrak{q})$. -/
noncomputable def hitProdBTilde (qPlus qMinus : ℕ) (γ : ℂ) : ℂ :=
  (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
    (2 * (qmean qPlus qMinus : ℂ))

/-- Definitional unfolding of `hitProdB` (`eq:F+(gamma)F-(gamma)`). -/
theorem hitProdB_eq (qPlus qMinus : ℕ) (γ : ℂ) :
    hitProdB qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) /
        (2 * (qmean qPlus qMinus : ℂ)) := by rfl

/-- Definitional unfolding of `hitProdBTilde` (`eq:F+(gamma)F-(gamma)`). -/
theorem hitProdBTilde_eq (qPlus qMinus : ℕ) (γ : ℂ) :
    hitProdBTilde qPlus qMinus γ =
      (gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) + cutRoot qPlus qMinus γ) /
        (2 * (qmean qPlus qMinus : ℂ)) := by rfl

private lemma qmean_ne_zero_c {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    (qmean qPlus qMinus : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (qmean_pos hp hm).ne'

private lemma qmean_sq_c (qPlus qMinus : ℕ) :
    (qmean qPlus qMinus : ℂ) ^ 2 = (qPlus : ℂ) * (qMinus : ℂ) := by
  exact_mod_cast qmean_sq qPlus qMinus

/-- Connection $\mathfrak{B}(\gamma) = \mathfrak{q} F^+(\gamma) F^-(\gamma)$ for $\gamma \neq 0$.
-/
theorem hitProdB_eq_qmean_mul_genHit {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    hitProdB qPlus qMinus γ =
      (qmean qPlus qMinus : ℂ) * genHitPlus qPlus qMinus γ * genHitMinus qPlus qMinus γ := by
  have hqmsq := qmean_sq_c qPlus qMinus
  rw [mul_assoc, genHitPlus_mul_genHitMinus_aux hp hm hγ, hitProdB_eq]
  field_simp [qmean_ne_zero_c hp hm, Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne']
  linear_combination
    -(gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) * hqmsq

/-- Reciprocal identity $\mathfrak{B}(\gamma) \widetilde{\mathfrak{B}}(\gamma) = 1$. -/
theorem hitProdB_mul_tilde {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) (γ : ℂ) :
    hitProdB qPlus qMinus γ * hitProdBTilde qPlus qMinus γ = 1 := by
  have hqmsq := qmean_sq_c qPlus qMinus
  have hsq := cutRoot_sq qPlus qMinus γ; have hdisc := discPoly_eq_sub_sum_sq qPlus qMinus γ
  rw [hitProdB_eq, hitProdBTilde]; field_simp [qmean_ne_zero_c hp hm]
  linear_combination -hsq - hdisc - 4 * hqmsq

/-- Quadratic equation $\mathfrak{B}(\gamma)^2 = \frac{\Gamma - (q_+ + q_-)}{\mathfrak{q}}
\mathfrak{B}(\gamma) - 1$. -/
theorem hitProdB_sq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) (γ : ℂ) :
    hitProdB qPlus qMinus γ ^ 2 =
      ((gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ))) /
          (qmean qPlus qMinus : ℂ)) * hitProdB qPlus qMinus γ - 1 := by
  have hqmsq := qmean_sq_c qPlus qMinus
  have hsq := cutRoot_sq qPlus qMinus γ; have hdisc := discPoly_eq_sub_sum_sq qPlus qMinus γ
  rw [hitProdB_eq]; field_simp [qmean_ne_zero_c hp hm]; linear_combination hsq + hdisc + 4 * hqmsq

/-- Expression of $\mathfrak{B}(\gamma)/\mathfrak{q}$ in terms of $F^+(\gamma)$
(`eq:B/qmean_in_terms_of_Fminus`). -/
theorem hitProdB_div_qmean_eq_plus {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ) =
      (((qPlus : ℂ) + 1) * γ * genHitPlus qPlus qMinus γ - 1) / (qPlus : ℂ) := by
  have hqmsq := qmean_sq_c qPlus qMinus
  rw [hitProdB_eq, genHitPlus]
  field_simp [qmean_ne_zero_c hp hm, Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne',
    show (qPlus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qPlus, hγ]
  linear_combination
    -(gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) * hqmsq

/-- Expression of $\mathfrak{B}(\gamma)/\mathfrak{q}$ in terms of $F^-(\gamma)$
(`eq:B/qmean_in_terms_of_Fminus`). -/
theorem hitProdB_div_qmean_eq_minus {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ ≠ 0) :
    hitProdB qPlus qMinus γ / (qmean qPlus qMinus : ℂ) =
      (((qMinus : ℂ) + 1) * γ * genHitMinus qPlus qMinus γ - 1) / (qMinus : ℂ) := by
  have hqmsq := qmean_sq_c qPlus qMinus
  rw [hitProdB_eq, genHitMinus]
  field_simp [qmean_ne_zero_c hp hm, Nat.cast_ne_zero.mpr hp.ne', Nat.cast_ne_zero.mpr hm.ne',
    show (qMinus : ℂ) + 1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero qMinus, hγ]
  linear_combination
    -(gammaSqParam qPlus qMinus γ - ((qPlus : ℂ) + (qMinus : ℂ)) - cutRoot qPlus qMinus γ) * hqmsq

/-- Unit modulus of $\mathfrak{B}(\gamma)$ on the spectral bands $[-b, -a] \cup [a, b]$. -/
theorem norm_hitProdB_eq_one_of_mem_band {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℝ} (hγ : |γ| ∈ Set.Icc (bandInner qPlus qMinus) (bandOuter qPlus qMinus)) :
    ‖hitProdB qPlus qMinus (γ : ℂ)‖ = 1 := by
  have hre0 := cutRoot_re_eq_zero_of_mem_band hγ
  have hstar : starRingEnd ℂ (hitProdB qPlus qMinus (γ : ℂ)) =
      hitProdBTilde qPlus qMinus (γ : ℂ) := by
    rw [hitProdB_eq, hitProdBTilde, gammaSqParam_ofReal,
      show (gammaSqParamReal qPlus qMinus γ : ℂ) - ((qPlus : ℂ) + (qMinus : ℂ)) =
        (((gammaSqParamReal qPlus qMinus γ - ((qPlus : ℝ) + (qMinus : ℝ)) : ℝ)) : ℂ) by
          push_cast; rfl,
      show 2 * (qmean qPlus qMinus : ℂ) = ((2 * qmean qPlus qMinus : ℝ) : ℂ) by push_cast; rfl,
      map_div₀, map_sub, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1; apply Complex.ext <;> simp [hre0]
  have hmul := hitProdB_mul_tilde hp hm (γ : ℂ); rw [← hstar] at hmul
  have hnsq : (Complex.normSq (hitProdB qPlus qMinus (γ : ℂ)) : ℂ) = 1 := by
    rw [Complex.normSq_eq_conj_mul_self, mul_comm, hmul]
  rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    show Complex.normSq (hitProdB qPlus qMinus (γ : ℂ)) = 1 by exact_mod_cast hnsq, Real.sqrt_one]

/-- Value of $\mathfrak{B}(0)$ (`eq:the_numerator_of_B(gamma)`):
$\mathfrak{B}(0) = -\min\{q_+, q_-\} / \mathfrak{q}$. -/
theorem hitProdB_zero_eq {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus) :
    hitProdB qPlus qMinus 0 = -(((min qPlus qMinus : ℕ) : ℝ) / qmean qPlus qMinus : ℝ) := by
  rw [hitProdB_eq, gammaSqParam_zero, cutRoot_zero,
    show (0 - ((qPlus : ℂ) + (qMinus : ℂ)) - -((|(qPlus : ℝ) - (qMinus : ℝ)| : ℝ) : ℂ)) /
      (2 * (qmean qPlus qMinus : ℂ)) =
      (((-((qPlus : ℝ) + (qMinus : ℝ)) + |(qPlus : ℝ) - (qMinus : ℝ)|) /
        (2 * qmean qPlus qMinus) : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_neg]
  congr 1; field_simp [(qmean_pos hp hm).ne']
  rcases le_total qPlus qMinus with hle | hge
  · rw [show ((min qPlus qMinus : ℕ) : ℝ) = qPlus by rw [min_eq_left hle],
      (abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hle))).trans (neg_sub _ _)]; ring
  · rw [show ((min qPlus qMinus : ℕ) : ℝ) = qMinus by rw [min_eq_right hge],
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hge))]; ring

/-- Strict contraction $\|\mathfrak{B}(\gamma)\| < 1$ everywhere off $[-b, -a] \cup [a, b]$. -/
theorem norm_hitProdB_lt_one_off_band {qPlus qMinus : ℕ} (hp : 0 < qPlus) (hm : 0 < qMinus)
    {γ : ℂ} (hγ : γ.im ≠ 0 ∨ |γ.re| < bandInner qPlus qMinus ∨
      bandOuter qPlus qMinus < |γ.re|) :
    ‖hitProdB qPlus qMinus γ‖ < 1 := by
  obtain ⟨hne, hslit⟩ := mobius_mem_slitPlane_off_band qPlus qMinus hγ
  set Γ := gammaSqParam qPlus qMinus γ
  set u₁ : ℂ := (((Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set u₂ : ℂ := (((Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 : ℝ) : ℂ)
  set w : ℂ := Complex.sqrt ((Γ - u₁) / (Γ - u₂))
  have hw_re : 0 < w.re := (Complex.sqrt_re_pos_iff _).mpr hslit
  have hw_add_ne : w + 1 ≠ 0 := by
    intro h0; have := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at this; linarith
  have hsum_u : u₁ + u₂ = 2 * ((qPlus : ℂ) + (qMinus : ℂ)) := by
    simpa [u₁, u₂] using congrArg Complex.ofReal (branchRootOne_add_branchRootTwo qPlus qMinus)
  have hdiff_u : u₂ - u₁ = 4 * (qmean qPlus qMinus : ℂ) := by
    have hreal : (Real.sqrt qPlus + Real.sqrt qMinus) ^ 2 -
        (Real.sqrt qPlus - Real.sqrt qMinus) ^ 2 = 4 * qmean qPlus qMinus := by
      rw [qmean, Real.sqrt_mul (Nat.cast_nonneg _)]; ring
    simpa [u₁, u₂] using congrArg Complex.ofReal hreal
  have hcayley : hitProdB qPlus qMinus γ = (w - 1) / (w + 1) := by
    rw [hitProdB_eq, cutRoot]
    change (Γ - ((qPlus : ℂ) + (qMinus : ℂ)) - (Γ - u₂) * w) / (2 * (qmean qPlus qMinus : ℂ)) =
      (w - 1) / (w + 1)
    rw [div_eq_div_iff (mul_ne_zero two_ne_zero (qmean_ne_zero_c hp hm)) hw_add_ne]
    have hmul_w : (Γ - u₂) * w ^ 2 = Γ - u₁ := by rw [Complex.sq_sqrt, mul_div_cancel₀ _ hne]
    linear_combination -hmul_w + ((w + 1) / 2) * hsum_u + ((w - 1) / 2) * hdiff_u
  rw [hcayley, norm_div, div_lt_one (norm_pos_iff.mpr hw_add_ne)]
  have hnsq_lt : Complex.normSq (w - 1) < Complex.normSq (w + 1) := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.one_re, Complex.sub_im,
      Complex.one_im, sub_zero, Complex.add_re, Complex.add_im, add_zero]; linarith
  nlinarith [norm_nonneg (w - 1), norm_nonneg (w + 1),
    Complex.normSq_eq_norm_sq (w - 1), Complex.normSq_eq_norm_sq (w + 1)]

end ProductFunctionB

/-! ### 5. Homogeneous Eigenvalue Map and Inverse Eigenvalue Map -/

section HomogeneousInverseEigenvalueMap

/-- Homogeneous eigenvalue map $\gamma(z) = (q^z + q^{1-z})/(q + 1)$. -/
noncomputable def homEigenvalueMap (q : ℕ) (z : ℂ) : ℂ :=
  ((q : ℂ) ^ z + (q : ℂ) ^ (1 - z)) / ((q : ℂ) + 1)

/-- Definitional unfolding of `homEigenvalueMap`. -/
theorem homEigenvalueMap_def (q : ℕ) (z : ℂ) :
    homEigenvalueMap q z = ((q : ℂ) ^ z + (q : ℂ) ^ (1 - z)) / ((q : ℂ) + 1) := by rfl

/-- Real transience-compatible homogeneous inverse eigenvalue map
$z(\gamma) = \log_q(((q+1)\gamma + \sqrt{(q+1)^2\gamma^2 - 4q})/2)$ for $\gamma \ge b$. -/
noncomputable def homInvEigenvalueMapReal (q : ℕ) (γ : ℝ) : ℝ :=
  Real.log ((((q : ℝ) + 1) * γ + Real.sqrt (((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q)) / 2) / Real.log q

/-- Definitional unfolding of `homInvEigenvalueMapReal`. -/
theorem homInvEigenvalueMapReal_def (q : ℕ) (γ : ℝ) :
    homInvEigenvalueMapReal q γ =
      Real.log ((((q : ℝ) + 1) * γ + Real.sqrt (((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q)) / 2) /
        Real.log q := by rfl

/-- Complex homogeneous inverse eigenvalue map $z(\gamma) = \log_q(q \widetilde{F}(\gamma))$
compatible with transience. -/
noncomputable def homInvEigenvalueMap (q : ℕ) (γ : ℂ) : ℂ :=
  Complex.log ((q : ℂ) * genHitPlusTilde q q γ) / Real.log q

/-- Definitional unfolding of `homInvEigenvalueMap`. -/
theorem homInvEigenvalueMap_def (q : ℕ) (γ : ℂ) :
    homInvEigenvalueMap q γ =
      Complex.log ((q : ℂ) * genHitPlusTilde q q γ) / Real.log q := by rfl

/-- Reflection symmetry $\gamma(1 - z) = \gamma(z)$. -/
theorem homEigenvalueMap_one_sub (q : ℕ) (z : ℂ) :
    homEigenvalueMap q (1 - z) = homEigenvalueMap q z := by simp [homEigenvalueMap, add_comm]

/-- Exponential-power relation $q^{-z(\gamma)} = F(\gamma)$ for the homogeneous inverse eigenvalue
map (`cor:inverse_of_homogeneous_eigenvalue_map`). -/
theorem cpow_neg_homInvEigenvalueMap_eq {q : ℕ} (hq : 1 < q) {γ : ℂ} (hγ : γ ≠ 0) :
    (q : ℂ) ^ (-homInvEigenvalueMap q γ) = genHitPlus q q γ := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq0 : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq_pos.ne'
  have hlog_ne : (Real.log q : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.log_pos (Nat.one_lt_cast.mpr hq)).ne'
  have hprod := genHitPlus_mul_tilde (qPlus := q) (by omega : 0 < q) hγ
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have htilde_ne : genHitPlusTilde q q γ ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hprod
    exact div_ne_zero hq1 (mul_ne_zero hq0 hq1) hprod.symm
  rw [homInvEigenvalueMap, Complex.cpow_def_of_ne_zero hq0, ← Complex.ofReal_natCast,
    ← Complex.ofReal_log hq_pos.le, Complex.ofReal_natCast, mul_neg, mul_div_cancel₀ _ hlog_ne,
    Complex.exp_neg, Complex.exp_log (mul_ne_zero hq0 htilde_ne)]
  field_simp [hq0, hq1] at hprod ⊢; exact hprod.symm

/-- Right-inverse property $\gamma(z(\gamma)) = \gamma$ for all $\gamma \neq 0$ in the homogeneous
case (`cor:inverse_of_homogeneous_eigenvalue_map`). -/
theorem homEigenvalueMap_homInvEigenvalueMap {q : ℕ} (hq : 1 < q) {γ : ℂ} (hγ : γ ≠ 0) :
    homEigenvalueMap q (homInvEigenvalueMap q γ) = γ := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hq1 : (q : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero q
  have hneg := cpow_neg_homInvEigenvalueMap_eq hq hγ
  have hpos : (q : ℂ) ^ homInvEigenvalueMap q γ = (genHitPlus q q γ)⁻¹ := by
    rw [← hneg, Complex.cpow_neg, inv_inv]
  have h1sub : (q : ℂ) ^ (1 - homInvEigenvalueMap q γ) = (q : ℂ) * genHitPlus q q γ := by
    rw [sub_eq_add_neg, Complex.cpow_add _ _ hq0, Complex.cpow_one, hneg]
  have hquad := genHitPlus_quadratic_eq (by omega : 0 < q) (by omega : 0 < q) hγ
  rw [show genHitMinus q q γ = genHitPlus q q γ by simp [genHitMinus, genHitPlus]] at hquad
  rw [homEigenvalueMap, hpos, h1sub]
  field_simp [hq1, genHitPlus_ne_zero (by omega : 0 < q) hγ] at hquad ⊢
  linear_combination -hquad

/-- Real transience-compatible inverse eigenvalue map solves $\gamma(z(\gamma)) = \gamma$ for
$\gamma \ge 2\sqrt{q}/(q+1)$
(`eq:the_choice_of_inverse_homogeneous_eigenvalue_map_compatible_with_transience`). -/
theorem homEigenvalueMap_homInvEigenvalueMapReal {q : ℕ} (hq : 1 < q) {γ : ℝ}
    (hγ : bandOuter q q ≤ γ) :
    homEigenvalueMap q (homInvEigenvalueMapReal q γ : ℂ) = (γ : ℂ) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hq)).ne'
  have hb_pos : 0 < bandOuter q q := bandOuter_pos (Or.inl (by omega))
  have hγ_pos : 0 < γ := hb_pos.trans_le hγ
  have hrad_nonneg : 0 ≤ ((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q := by
    have hsq : bandOuter q q ^ 2 ≤ γ ^ 2 := by nlinarith
    rw [bandOuter_sq] at hsq; have hmul := (div_le_iff₀ (by positivity)).mp hsq
    nlinarith [Real.sq_sqrt hq_pos.le]
  set s : ℝ := Real.sqrt (((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q)
  have hs_sq : s ^ 2 = ((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q := Real.sq_sqrt hrad_nonneg
  have harg_pos : 0 < (((q : ℝ) + 1) * γ + s) / 2 := by
    linarith [Real.sqrt_nonneg (((q : ℝ) + 1) ^ 2 * γ ^ 2 - 4 * q),
      mul_pos (by linarith : (0 : ℝ) < (q : ℝ) + 1) hγ_pos]
  have hrpow_pos : (q : ℝ) ^ homInvEigenvalueMapReal q γ = (((q : ℝ) + 1) * γ + s) / 2 := by
    rw [homInvEigenvalueMapReal, Real.rpow_def_of_pos hq_pos, mul_div_cancel₀ _ hlog_ne,
      Real.exp_log harg_pos]
  have hrpow_1sub : (q : ℝ) ^ (1 - homInvEigenvalueMapReal q γ) =
      (q : ℝ) / ((((q : ℝ) + 1) * γ + s) / 2) := by
    rw [Real.rpow_sub hq_pos, Real.rpow_one, hrpow_pos]
  have hreal_eq : ((q : ℝ) ^ homInvEigenvalueMapReal q γ +
      (q : ℝ) ^ (1 - homInvEigenvalueMapReal q γ)) / ((q : ℝ) + 1) = γ := by
    rw [hrpow_pos, hrpow_1sub]
    field_simp [show ((q : ℝ) + 1) * γ + s ≠ 0 by linarith, show (q : ℝ) + 1 ≠ 0 by positivity]
    ring_nf; rw [hs_sq]; ring
  rw [homEigenvalueMap,
    show ((q : ℂ) ^ (homInvEigenvalueMapReal q γ : ℂ)) =
      (((q : ℝ) ^ homInvEigenvalueMapReal q γ : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hq_pos.le],
    show ((q : ℂ) ^ (1 - (homInvEigenvalueMapReal q γ : ℂ))) =
      (((q : ℝ) ^ (1 - homInvEigenvalueMapReal q γ) : ℝ) : ℂ) by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_sub,
          ← Complex.ofReal_cpow hq_pos.le]]
  exact_mod_cast hreal_eq

/-- At $\gamma = 1$, the transience-compatible homogeneous inverse eigenvalue map evaluates to
$z(1) = 1$, selecting $F(1) = q^{-1}$ rather than the recurrent root $q^0 = 1$. -/
theorem homInvEigenvalueMapReal_one {q : ℕ} (hq : 1 < q) :
    homInvEigenvalueMapReal q 1 = 1 := by
  have hlog_ne : Real.log q ≠ 0 := (Real.log_pos (Nat.one_lt_cast.mpr hq)).ne'
  rw [homInvEigenvalueMapReal, show ((q : ℝ) + 1) ^ 2 * 1 ^ 2 - 4 * q = ((q : ℝ) - 1) ^ 2 by ring,
    Real.sqrt_sq (by have : (1 : ℝ) < q := Nat.one_lt_cast.mpr hq; linarith),
    show (((q : ℝ) + 1) * 1 + ((q : ℝ) - 1)) / 2 = q by ring, div_self hlog_ne]

end HomogeneousInverseEigenvalueMap

end Papers.arxiv_2208_00910

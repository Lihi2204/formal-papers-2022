module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaowei Yang, Xinqiao Liu, Haoyu Wei,
   "Concentration inequalities of MLE and robust MLE", arXiv:2210.09398,
   https://arxiv.org/abs/2210.09398. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.SubGamma
public import PaperLib.Probability.EmpiricalProcess.ExpPowerOrlicz
public import PaperLib.Probability.LogSobolev.Entropy
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Core Definitions for Concentration Inequalities of MLE and Robust MLE

Formalizes the foundational definitions of Yang, Liu, and Wei (`arXiv:2210.09398`, Sections 1–2):
Orlicz norms $\|\cdot\|_{\theta_1}$ and $\|\cdot\|_{\theta_2}$, sub-Gaussian, sub-exponential, and
sub-Gamma moment-generating function predicates, tilted expectations, log-moment entropy,
coordinate replacement differences $D_{f, Z_k}(z)$, maximum likelihood estimators under score
regularity, and Catoni's log-truncated $Z$-estimator.

## Main declarations

* `Papers.«arxiv-2210.09398».orliczTheta1Norm`, `Papers.«arxiv-2210.09398».HasFiniteTheta1Norm`,
  `Papers.«arxiv-2210.09398».orliczTheta2Norm`, `Papers.«arxiv-2210.09398».HasFiniteTheta2Norm`:
  Buldygin–Kozachenko $\theta_1$ and $\theta_2$ Orlicz norms and moment bounds.
* `Papers.«arxiv-2210.09398».IsSubGaussianMGF`, `Papers.«arxiv-2210.09398».IsSubExponentialMGF`,
  `Papers.«arxiv-2210.09398».IsSubGammaMGF`: sub-Gaussian, sub-exponential, and sub-Gamma
  classifications and bridges to `ProbabilityTheory.HasSubgaussianMGF` and
  `ProbabilityTheory.HasTwoSidedSubGammaMGF`.
* `Papers.«arxiv-2210.09398».tiltedExpectation`, `Papers.«arxiv-2210.09398».logMomentEntropy`,
  `Papers.«arxiv-2210.09398».coordReplacementDiff`: exponential tilting, log-moment entropy
  $S(Y)$, and centered coordinate replacement differences $D_{f, Z_k}(z)$.
* `Papers.«arxiv-2210.09398».empNegLogLik`, `Papers.«arxiv-2210.09398».IsMleEstimator`,
  `Papers.«arxiv-2210.09398».HasRegularScore`, `Papers.«arxiv-2210.09398».fisherInfoAt`,
  `Papers.«arxiv-2210.09398».scoreSkewnessAt`: empirical negative log-likelihood, MLE optimality,
  Hessian/Lipschitz score regularity, Fisher information, and third-order score skewness.
* `Papers.«arxiv-2210.09398».catoniInfluence`, `Papers.«arxiv-2210.09398».catoniScoreAvg`,
  `Papers.«arxiv-2210.09398».IsCatoniZEstimator`: Catoni's log-truncated influence function and
  robust $Z$-estimator.

## Source correspondence

* `main.tex` Section 1 (`\label{eq:MLE}`, Notations L105–107),
  Section 2.1 (`\label{eq:condition}`, `\label{eq:identy}`, sub-Gamma definition L151–152),
  Section 2.2 (`\label{eq1}`, `\label{eq:CANTONZ}`), and Section 3 (`\label{eq:identy2}`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Nat Pointwise

namespace Papers.arxiv_2210_09398

/-! ### 1. Buldygin–Kozachenko $\theta_1$ and $\theta_2$ Orlicz Norms -/

section OrliczNorms

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Indexed term $((E|X|^{k+1}) / (k+1)!)^{1/(k+1)}$ entering $\|X\|_{\theta_1}$. -/
noncomputable def theta1Term (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) : ℝ :=
  ((∫ ω, |X ω| ^ (k + 1) ∂μ) / ((k + 1).factorial : ℝ)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))

/-- Unfolding lemma for `theta1Term`. -/
lemma theta1Term_def (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    theta1Term X μ k =
      ((∫ ω, |X ω| ^ (k + 1) ∂μ) / ((k + 1).factorial : ℝ)) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
  rfl

/-- Nonnegativity of `theta1Term`. -/
lemma theta1Term_nonneg (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    0 ≤ theta1Term X μ k := by
  rw [theta1Term_def]
  exact Real.rpow_nonneg
    (div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)) _

/-- Sub-exponential Orlicz norm $\|X\|_{\theta_1} = \sup_{k \ge 1} (E|X|^k / k!)^{1/k}$
(Buldygin–Kozachenko 2000, p. 6; `arXiv:2210.09398` Section 1). -/
noncomputable def orliczTheta1Norm (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sSup (Set.range (theta1Term X μ))

/-- Unfolding lemma for `orliczTheta1Norm`. -/
lemma orliczTheta1Norm_def (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta1Norm X μ = sSup (Set.range (theta1Term X μ)) := rfl

/-- Finiteness and moment integrability predicate for $\|X\|_{\theta_1}$. -/
def HasFiniteTheta1Norm (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ k : ℕ, Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ) ∧
    BddAbove (Set.range (theta1Term X μ))

/-- Unfolding characterization of `HasFiniteTheta1Norm`. -/
@[simp, grind =]
lemma hasFiniteTheta1Norm_iff (X : Ω → ℝ) (μ : Measure Ω) :
    HasFiniteTheta1Norm X μ ↔
      (∀ k : ℕ, Integrable (fun ω ↦ |X ω| ^ (k + 1)) μ) ∧
        BddAbove (Set.range (theta1Term X μ)) := Iff.rfl

/-- Nonnegativity of `orliczTheta1Norm`. -/
theorem orliczTheta1Norm_nonneg (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ orliczTheta1Norm X μ := by
  by_cases h : BddAbove (Set.range (theta1Term X μ))
  · exact le_csSup_of_le h ⟨0, rfl⟩ (theta1Term_nonneg X μ 0)
  · rw [orliczTheta1Norm_def, Real.sSup_of_not_bddAbove h]

/-- Every $(k + 1)$-st absolute moment is bounded by $(k + 1)! \|X\|_{\theta_1}^{k + 1}$. -/
theorem integral_abs_pow_succ_le_theta1 {X : Ω → ℝ} {μ : Measure Ω}
    (hX : HasFiniteTheta1Norm X μ) (k : ℕ) :
    ∫ ω, |X ω| ^ (k + 1) ∂μ ≤ ((k + 1).factorial : ℝ) * orliczTheta1Norm X μ ^ (k + 1) := by
  have hterm : theta1Term X μ k ≤ orliczTheta1Norm X μ :=
    le_csSup hX.2 ⟨k, rfl⟩
  have hnonneg : 0 ≤ (∫ ω, |X ω| ^ (k + 1) ∂μ) / ((k + 1).factorial : ℝ) :=
    div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)
  have hpow := pow_le_pow_left₀ (theta1Term_nonneg X μ k) hterm (k + 1)
  rw [theta1Term_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg] at hpow
  have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  rw [one_div_mul_cancel hkpos, Real.rpow_one] at hpow
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))
  exact (div_le_iff₀ hfac_pos).mp hpow |>.trans_eq (mul_comm _ _)

/-- Negation invariance of `orliczTheta1Norm`. -/
@[simp]
theorem orliczTheta1Norm_neg (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta1Norm (-X) μ = orliczTheta1Norm X μ := by
  have heq : theta1Term (-X) μ = theta1Term X μ := funext fun k ↦ by
    simp [theta1Term_def]
  rw [orliczTheta1Norm_def, orliczTheta1Norm_def, heq]

/-- Scalar homogeneity of `orliczTheta1Norm`. -/
theorem orliczTheta1Norm_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta1Norm (fun ω ↦ c * X ω) μ = |c| * orliczTheta1Norm X μ := by
  have hterm : ∀ k : ℕ, theta1Term (fun ω ↦ c * X ω) μ k = |c| * theta1Term X μ k := by
    intro k
    rw [theta1Term_def, theta1Term_def]
    have hint : ∫ ω, |c * X ω| ^ (k + 1) ∂μ = |c| ^ (k + 1) * ∫ ω, |X ω| ^ (k + 1) ∂μ := by
      simp_rw [abs_mul, mul_pow, integral_const_mul]
    rw [hint, mul_div_assoc, Real.mul_rpow (pow_nonneg (abs_nonneg c) _)
      (div_nonneg (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _) (Nat.cast_nonneg _)),
      ← Real.rpow_natCast |c|, ← Real.rpow_mul (abs_nonneg c)]
    have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]
  rw [orliczTheta1Norm_def, orliczTheta1Norm_def]
  have hrange : Set.range (theta1Term (fun ω ↦ c * X ω) μ) =
      |c| • Set.range (theta1Term X μ) := by
    ext y
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, hterm]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨theta1Term X μ k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange, Real.sSup_smul_of_nonneg (abs_nonneg c) (Set.range (theta1Term X μ)), smul_eq_mul]

/-- Exact factorial-double-factorial identity $(2m)! = 2^m m! (2m - 1)!!$ for $m \ge 1$. -/
theorem two_mul_factorial_eq_pow_mul_doubleFactorial {m : ℕ} (hm : 1 ≤ m) :
    (2 * m).factorial = 2 ^ m * m.factorial * (2 * m - 1)‼ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
  have h2 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
  rw [h2, h1, Nat.factorial_eq_mul_doubleFactorial, ← h1, Nat.doubleFactorial_two_mul]

/-- Indexed term $(E[X^{2(k+1)}] / (2k + 1)!!)^{1/(2(k+1))}$ entering $\|X\|_{\theta_2}$. -/
noncomputable def theta2Term (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) : ℝ :=
  ((∫ ω, X ω ^ (2 * (k + 1)) ∂μ) / (((2 * (k + 1) - 1)‼ : ℕ) : ℝ)) ^
    ((1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ))

/-- Unfolding lemma for `theta2Term`. -/
lemma theta2Term_def (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    theta2Term X μ k =
      ((∫ ω, X ω ^ (2 * (k + 1)) ∂μ) / (((2 * (k + 1) - 1)‼ : ℕ) : ℝ)) ^
        ((1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ)) := rfl

/-- Equivalent factorial expression for `theta2Term` (`arXiv:2210.09398` Proof of Cor. 4). -/
theorem theta2Term_eq_factorial (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    theta2Term X μ k =
      ((2 ^ (k + 1) * ((k + 1).factorial : ℝ) / ((2 * (k + 1)).factorial : ℝ)) *
        ∫ ω, X ω ^ (2 * (k + 1)) ∂μ) ^ ((1 : ℝ) / ((2 * (k + 1) : ℕ) : ℝ)) := by
  rw [theta2Term_def]
  congr 1
  have hfac : (((2 * (k + 1)).factorial : ℝ)) =
      2 ^ (k + 1) * ((k + 1).factorial : ℝ) * (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast two_mul_factorial_eq_pow_mul_doubleFactorial (Nat.succ_pos k)
  have hpos1 : (0 : ℝ) < 2 ^ (k + 1) * ((k + 1).factorial : ℝ) := by positivity
  have hpos2 : (0 : ℝ) < (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  rw [hfac]
  field_simp

/-- Nonnegativity of `theta2Term`. -/
lemma theta2Term_nonneg (X : Ω → ℝ) (μ : Measure Ω) (k : ℕ) :
    0 ≤ theta2Term X μ k := by
  rw [theta2Term_def]
  exact Real.rpow_nonneg
    (div_nonneg (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _) (Nat.cast_nonneg _)) _

/-- Sub-Gaussian Orlicz norm $\|X\|_{\theta_2} = \sup_{k \ge 1} (E[X^{2k}] / (2k-1)!!)^{1/(2k)}$
(Buldygin–Kozachenko 2000, p. 23; `arXiv:2210.09398` Section 1). -/
noncomputable def orliczTheta2Norm (X : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  sSup (Set.range (theta2Term X μ))

/-- Unfolding lemma for `orliczTheta2Norm`. -/
lemma orliczTheta2Norm_def (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta2Norm X μ = sSup (Set.range (theta2Term X μ)) := rfl

/-- Finiteness and even-moment integrability predicate for $\|X\|_{\theta_2}$. -/
def HasFiniteTheta2Norm (X : Ω → ℝ) (μ : Measure Ω) : Prop :=
  (∀ k : ℕ, Integrable (fun ω ↦ X ω ^ (2 * (k + 1))) μ) ∧
    BddAbove (Set.range (theta2Term X μ))

/-- Unfolding characterization of `HasFiniteTheta2Norm`. -/
@[simp, grind =]
lemma hasFiniteTheta2Norm_iff (X : Ω → ℝ) (μ : Measure Ω) :
    HasFiniteTheta2Norm X μ ↔
      (∀ k : ℕ, Integrable (fun ω ↦ X ω ^ (2 * (k + 1))) μ) ∧
        BddAbove (Set.range (theta2Term X μ)) := Iff.rfl

/-- Nonnegativity of `orliczTheta2Norm`. -/
theorem orliczTheta2Norm_nonneg (X : Ω → ℝ) (μ : Measure Ω) :
    0 ≤ orliczTheta2Norm X μ := by
  by_cases h : BddAbove (Set.range (theta2Term X μ))
  · exact le_csSup_of_le h ⟨0, rfl⟩ (theta2Term_nonneg X μ 0)
  · rw [orliczTheta2Norm_def, Real.sSup_of_not_bddAbove h]

/-- Even-moment upper bound
$E[X^{2(k+1)}] \le \frac{(2(k+1))!}{2^{k+1}(k+1)!} \|X\|_{\theta_2}^{2(k+1)}$. -/
theorem integral_pow_two_mul_succ_le_theta2 {X : Ω → ℝ} {μ : Measure Ω}
    (hX : HasFiniteTheta2Norm X μ) (k : ℕ) :
    ∫ ω, X ω ^ (2 * (k + 1)) ∂μ ≤
      (((2 * (k + 1)).factorial : ℝ) / (2 ^ (k + 1) * ((k + 1).factorial : ℝ))) *
        orliczTheta2Norm X μ ^ (2 * (k + 1)) := by
  have hterm : theta2Term X μ k ≤ orliczTheta2Norm X μ := le_csSup hX.2 ⟨k, rfl⟩
  have hnonneg : 0 ≤ (∫ ω, X ω ^ (2 * (k + 1)) ∂μ) / (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) :=
    div_nonneg (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _) (Nat.cast_nonneg _)
  have hpow := pow_le_pow_left₀ (theta2Term_nonneg X μ k) hterm (2 * (k + 1))
  rw [theta2Term_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg] at hpow
  have hkpos : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [one_div_mul_cancel hkpos, Real.rpow_one] at hpow
  have hdf_pos : (0 : ℝ) < (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.doubleFactorial_pos _)
  have hle : ∫ ω, X ω ^ (2 * (k + 1)) ∂μ ≤
      (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) * orliczTheta2Norm X μ ^ (2 * (k + 1)) :=
    (div_le_iff₀ hdf_pos).mp hpow |>.trans_eq (mul_comm _ _)
  have hfac : (((2 * (k + 1)).factorial : ℝ)) =
      2 ^ (k + 1) * ((k + 1).factorial : ℝ) * (((2 * (k + 1) - 1)‼ : ℕ) : ℝ) := by
    exact_mod_cast two_mul_factorial_eq_pow_mul_doubleFactorial (Nat.succ_pos k)
  have hpos1 : (0 : ℝ) < 2 ^ (k + 1) * ((k + 1).factorial : ℝ) := by positivity
  rw [hfac, mul_div_cancel_left₀ _ hpos1.ne']
  exact hle

/-- Negation invariance of `orliczTheta2Norm`. -/
@[simp]
theorem orliczTheta2Norm_neg (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta2Norm (-X) μ = orliczTheta2Norm X μ := by
  have heq : theta2Term (-X) μ = theta2Term X μ := funext fun k ↦ by
    simp only [theta2Term_def, Pi.neg_apply]
    congr 2
    refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    exact (even_two_mul (k + 1)).neg_pow (X ω)
  rw [orliczTheta2Norm_def, orliczTheta2Norm_def, heq]

/-- Scalar homogeneity of `orliczTheta2Norm`. -/
theorem orliczTheta2Norm_const_mul (c : ℝ) (X : Ω → ℝ) (μ : Measure Ω) :
    orliczTheta2Norm (fun ω ↦ c * X ω) μ = |c| * orliczTheta2Norm X μ := by
  have hterm : ∀ k : ℕ, theta2Term (fun ω ↦ c * X ω) μ k = |c| * theta2Term X μ k := by
    intro k
    rw [theta2Term_def, theta2Term_def]
    have hint : ∫ ω, (c * X ω) ^ (2 * (k + 1)) ∂μ =
        |c| ^ (2 * (k + 1)) * ∫ ω, X ω ^ (2 * (k + 1)) ∂μ := by
      have hpow_c : ∀ ω, (c * X ω) ^ (2 * (k + 1)) =
          |c| ^ (2 * (k + 1)) * X ω ^ (2 * (k + 1)) := fun ω ↦ by
        rw [mul_pow, ← abs_pow c (2 * (k + 1)),
          abs_of_nonneg (Even.pow_nonneg (even_two_mul (k + 1)) c)]
      simp_rw [hpow_c, integral_const_mul]
    rw [hint, mul_div_assoc, Real.mul_rpow (pow_nonneg (abs_nonneg c) _)
      (div_nonneg (integral_nonneg fun _ ↦ Even.pow_nonneg (even_two_mul _) _) (Nat.cast_nonneg _)),
      ← Real.rpow_natCast |c|, ← Real.rpow_mul (abs_nonneg c)]
    have hkpos : ((2 * (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_one_div_cancel hkpos, Real.rpow_one]
  rw [orliczTheta2Norm_def, orliczTheta2Norm_def]
  have hrange : Set.range (theta2Term (fun ω ↦ c * X ω) μ) =
      |c| • Set.range (theta2Term X μ) := by
    ext y
    simp only [Set.mem_range, Set.mem_smul_set, smul_eq_mul, hterm]
    constructor
    · rintro ⟨k, rfl⟩; exact ⟨theta2Term X μ k, ⟨k, rfl⟩, rfl⟩
    · rintro ⟨r, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  rw [hrange, Real.sSup_smul_of_nonneg (abs_nonneg c) (Set.range (theta2Term X μ)), smul_eq_mul]

end OrliczNorms

/-! ### 2. Sub-Gaussian, Sub-Exponential, and Sub-Gamma Classifications -/

section TailClasses

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Centered sub-Gaussian classification $X \sim \mathrm{subG}(\sigma^2)$ (`arXiv:2210.09398`
Section 1): $E[X] = 0$ and $E[e^{sX}] \le e^{s^2 \sigma^2 / 2}$ for all $s \in \mathbb{R}$. -/
def IsSubGaussianMGF (X : Ω → ℝ) (sigmaSq : ℝ) (μ : Measure Ω) : Prop :=
  0 ≤ sigmaSq ∧ ∫ ω, X ω ∂μ = 0 ∧ ProbabilityTheory.HasSubgaussianMGF X (Real.toNNReal sigmaSq) μ

/-- Unfolding characterization of `IsSubGaussianMGF`. -/
@[simp, grind =]
lemma isSubGaussianMGF_iff (X : Ω → ℝ) (sigmaSq : ℝ) (μ : Measure Ω) :
    IsSubGaussianMGF X sigmaSq μ ↔
      0 ≤ sigmaSq ∧ ∫ ω, X ω ∂μ = 0 ∧
        ProbabilityTheory.HasSubgaussianMGF X (Real.toNNReal sigmaSq) μ := Iff.rfl

/-- Centered sub-exponential classification $X \sim \mathrm{subE}(\lambda, \alpha)$
(`arXiv:2210.09398` Section 1): $\lambda, \alpha > 0$, $E[X] = 0$, and
$E[e^{sX}] \le e^{s^2 \lambda^2 / 2}$ for all $|s| < \alpha^{-1}$. -/
def IsSubExponentialMGF (X : Ω → ℝ) (lam alpha : ℝ) (μ : Measure Ω) : Prop :=
  0 < lam ∧ 0 < alpha ∧ ∫ ω, X ω ∂μ = 0 ∧
    (∀ s : ℝ, |s| < alpha⁻¹ → Integrable (fun ω ↦ Real.exp (s * X ω)) μ) ∧
    ∀ s : ℝ, |s| < alpha⁻¹ → mgf X μ s ≤ Real.exp (s ^ 2 * lam ^ 2 / 2)

/-- Unfolding characterization of `IsSubExponentialMGF`. -/
@[simp, grind =]
lemma isSubExponentialMGF_iff (X : Ω → ℝ) (lam alpha : ℝ) (μ : Measure Ω) :
    IsSubExponentialMGF X lam alpha μ ↔
      0 < lam ∧ 0 < alpha ∧ ∫ ω, X ω ∂μ = 0 ∧
        (∀ s : ℝ, |s| < alpha⁻¹ → Integrable (fun ω ↦ Real.exp (s * X ω)) μ) ∧
        ∀ s : ℝ, |s| < alpha⁻¹ → mgf X μ s ≤ Real.exp (s ^ 2 * lam ^ 2 / 2) := Iff.rfl

/-- Centered sub-Gamma classification $X \sim \mathrm{sub\Gamma}(\eta, M)$ (`arXiv:2210.09398`
Section 2.1, L151–152): $\eta, M > 0$, $E[X] = 0$, and
$\log(E[e^{sX}]) \le \frac{\eta s^2}{2(1 - M|s|)}$ for all $0 < |s| < M^{-1}$. -/
def IsSubGammaMGF (X : Ω → ℝ) (eta M : ℝ) (μ : Measure Ω) : Prop :=
  0 < eta ∧ 0 < M ∧ ∫ ω, X ω ∂μ = 0 ∧
    (∀ s : ℝ, |s| < M⁻¹ → Integrable (fun ω ↦ Real.exp (s * X ω)) μ) ∧
    ∀ s : ℝ, 0 < |s| → |s| < M⁻¹ →
      Real.log (mgf X μ s) ≤ eta * s ^ 2 / (2 * (1 - M * |s|))

/-- Unfolding characterization of `IsSubGammaMGF`. -/
@[simp, grind =]
lemma isSubGammaMGF_iff (X : Ω → ℝ) (eta M : ℝ) (μ : Measure Ω) :
    IsSubGammaMGF X eta M μ ↔
      0 < eta ∧ 0 < M ∧ ∫ ω, X ω ∂μ = 0 ∧
        (∀ s : ℝ, |s| < M⁻¹ → Integrable (fun ω ↦ Real.exp (s * X ω)) μ) ∧
        ∀ s : ℝ, 0 < |s| → |s| < M⁻¹ →
          Real.log (mgf X μ s) ≤ eta * s ^ 2 / (2 * (1 - M * |s|)) := Iff.rfl

/-- Bridge from `ProbabilityTheory.HasTwoSidedSubGammaMGF` (with positive parameters) to the
paper's `IsSubGammaMGF` predicate. -/
theorem isSubGammaMGF_of_hasTwoSidedSubGammaMGF {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {v c : ℝ≥0} (hv : 0 < v) (hc : 0 < c)
    (h : ProbabilityTheory.HasTwoSidedSubGammaMGF X v c μ) :
    IsSubGammaMGF X (v : ℝ) (c : ℝ) μ := by
  have hmean : ∫ ω, X ω ∂μ = 0 := h.integral_eq_zero
  have hc_pos : (0 : ℝ) < (c : ℝ) := hc
  refine ⟨hv, hc, hmean, fun s hs ↦ ?_, fun s _ hs ↦ ?_⟩
  · exact h.integrable_exp_mul (by rwa [mul_comm, ← lt_div_iff₀ hc_pos, one_div])
  · have hcs : (c : ℝ) * |s| < 1 := by rwa [mul_comm, ← lt_div_iff₀ hc_pos, one_div]
    rcases le_total 0 s with hs0 | hs0
    · rw [abs_of_nonneg hs0] at hcs ⊢
      exact h.right.cgf_le hs0 hcs
    · have h1 := h.neg_right.cgf_le (neg_nonneg.mpr hs0) (by rwa [abs_of_nonpos hs0] at hcs)
      have hmgf : mgf (-X) μ (-s) = mgf X μ s := by
        simp only [mgf, Pi.neg_apply, neg_mul_neg]
      change Real.log (mgf (-X) μ (-s)) ≤ (v : ℝ) * (-s) ^ 2 / (2 * (1 - (c : ℝ) * (-s))) at h1
      rw [abs_of_nonpos hs0]
      simpa only [hmgf, neg_sq] using h1

end TailClasses

/-! ### 3. Exponential Tilting, Log-Moment Entropy, and Coordinate Differences -/

section EntropyAndDifferences

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Exponentially tilted expectation $\mathrm{E}_Y[Z] = \mathrm{E}[Z e^Y] / \mathrm{E}[e^Y]$
(`arXiv:2210.09398` Section 3, L301). -/
noncomputable def tiltedExpectation (Y Z : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  (∫ ω, Z ω * Real.exp (Y ω) ∂μ) / (∫ ω, Real.exp (Y ω) ∂μ)

/-- Unfolding lemma for `tiltedExpectation`. -/
lemma tiltedExpectation_def (Y Z : Ω → ℝ) (μ : Measure Ω) :
    tiltedExpectation Y Z μ =
      (∫ ω, Z ω * Real.exp (Y ω) ∂μ) / (∫ ω, Real.exp (Y ω) ∂μ) := rfl

/-- Log-moment entropy $S(Y) = \mathrm{E}_Y[Y] - \log \mathrm{E}[e^Y]$ (`arXiv:2210.09398`
Section 3, L302). -/
noncomputable def logMomentEntropy (Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  tiltedExpectation Y Y μ - Real.log (∫ ω, Real.exp (Y ω) ∂μ)

/-- Unfolding lemma for `logMomentEntropy`. -/
lemma logMomentEntropy_def (Y : Ω → ℝ) (μ : Measure Ω) :
    logMomentEntropy Y μ =
      tiltedExpectation Y Y μ - Real.log (∫ ω, Real.exp (Y ω) ∂μ) := rfl

/-- Centered coordinate replacement difference
$D_{f, Z_k}(z)(y) = f(S_y^k z) - \mathrm{E}[f(S_{Z_k'}^k z)]$ (`arXiv:2210.09398` eq.
`\label{eq:identy}`). -/
noncomputable def coordReplacementDiff {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    (f : (∀ i, 𝒳 i) → ℝ) (k : ι) (z : ∀ i, 𝒳 i) (y : 𝒳 k) : ℝ :=
  f (Function.update z k y) - ∫ w, f (Function.update z k w) ∂(μ k)

/-- Unfolding lemma for `coordReplacementDiff`. -/
lemma coordReplacementDiff_def {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    (f : (∀ i, 𝒳 i) → ℝ) (k : ι) (z : ∀ i, 𝒳 i) :
    coordReplacementDiff μ f k z =
      fun y ↦ f (Function.update z k y) - ∫ w, f (Function.update z k w) ∂(μ k) := rfl

/-- Pointwise evaluation of `coordReplacementDiff`. -/
@[simp, grind =]
lemma coordReplacementDiff_apply {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    (f : (∀ i, 𝒳 i) → ℝ) (k : ι) (z : ∀ i, 𝒳 i) (y : 𝒳 k) :
    coordReplacementDiff μ f k z y =
      f (Function.update z k y) - ∫ w, f (Function.update z k w) ∂(μ k) := rfl

/-- Coordinate replacement difference is centered under `μ k` whenever the slice is integrable. -/
theorem integral_coordReplacementDiff_eq_zero {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, 𝒳 i) → ℝ} (k : ι) (z : ∀ i, 𝒳 i)
    (hint : Integrable (fun w ↦ f (Function.update z k w)) (μ k)) :
    ∫ y, coordReplacementDiff μ f k z y ∂(μ k) = 0 := by
  simp_rw [coordReplacementDiff_apply]
  rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, smul_eq_mul, one_mul,
    sub_self]

/-- Coordinate replacement difference of `-f` is `-coordReplacementDiff μ f k z`. -/
theorem coordReplacementDiff_neg {ι : Type*} [DecidableEq ι] {𝒳 : ι → Type*}
    [∀ i, MeasurableSpace (𝒳 i)] (μ : ∀ i, Measure (𝒳 i))
    (f : (∀ i, 𝒳 i) → ℝ) (k : ι) (z : ∀ i, 𝒳 i) (y : 𝒳 k) :
    coordReplacementDiff μ (-f) k z y = -coordReplacementDiff μ f k z y := by
  simp only [coordReplacementDiff_apply, Pi.neg_apply, integral_neg]
  ring

end EntropyAndDifferences

/-! ### 4. MLE, Score Regularity, Fisher Information, and Catoni Z-Estimator -/

section Estimators

/-- Empirical negative log-likelihood $l_n(x, \theta) = \frac{1}{n} \sum_{i=1}^n l(x_i, \theta)$
(`arXiv:2210.09398` eq. `\label{eq:MLE}`). -/
noncomputable def empNegLogLik {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, l (x i) θ

/-- Unfolding lemma for `empNegLogLik`. -/
lemma empNegLogLik_def {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (x : Fin n → 𝒳) (θ : ℝ) :
    empNegLogLik l n x θ = (1 / (n : ℝ)) * ∑ i : Fin n, l (x i) θ := rfl

/-- Maximum likelihood estimator predicate: $f(x) \in \Theta$ minimizes
$\theta \mapsto l_n(x, \theta)$ over $\Theta$ (`arXiv:2210.09398` eq. `\label{eq:MLE}`). -/
def IsMleEstimator {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (Θ : Set ℝ) (n : ℕ)
    (f : (Fin n → 𝒳) → ℝ) : Prop :=
  ∀ x : Fin n → 𝒳, f x ∈ Θ ∧ IsMinOn (empNegLogLik l n x) Θ (f x)

/-- Unfolding characterization of `IsMleEstimator`. -/
@[simp, grind =]
lemma isMleEstimator_iff {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (Θ : Set ℝ) (n : ℕ)
    (f : (Fin n → 𝒳) → ℝ) :
    IsMleEstimator l Θ n f ↔ ∀ x : Fin n → 𝒳, f x ∈ Θ ∧ IsMinOn (empNegLogLik l n x) Θ (f x) :=
  Iff.rfl

/-- Strong convexity and score-Lipschitz regularity conditions `(C.1)` and `(C.2)`
(`arXiv:2210.09398` eq. `\label{eq:condition}`). -/
def HasRegularScore {𝒳 : Type*} [PseudoMetricSpace 𝒳] (l : 𝒳 → ℝ → ℝ) (Θ : Set ℝ)
    (cH cl : ℝ) : Prop :=
  0 < cH ∧ 0 < cl ∧
    (∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ) ∧
    (∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (l x)) θ) ∧
    (∀ x : 𝒳, ∀ θ ∈ Θ, cH ≤ deriv (deriv (l x)) θ) ∧
    ∀ x y : 𝒳, ∀ θ ∈ Θ, |deriv (l x) θ - deriv (l y) θ| ≤ cl * dist x y

/-- Unfolding characterization of `HasRegularScore`. -/
@[simp, grind =]
lemma hasRegularScore_iff {𝒳 : Type*} [PseudoMetricSpace 𝒳] (l : 𝒳 → ℝ → ℝ) (Θ : Set ℝ)
    (cH cl : ℝ) :
    HasRegularScore l Θ cH cl ↔
      0 < cH ∧ 0 < cl ∧
        (∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (l x) θ) ∧
        (∀ x : 𝒳, ∀ θ : ℝ, DifferentiableAt ℝ (deriv (l x)) θ) ∧
        (∀ x : 𝒳, ∀ θ ∈ Θ, cH ≤ deriv (deriv (l x)) θ) ∧
        ∀ x y : 𝒳, ∀ θ ∈ Θ, |deriv (l x) θ - deriv (l y) θ| ≤ cl * dist x y :=
  Iff.rfl

/-- Fisher information $I(\theta) = \mathrm{E}[\ddot{l}(X, \theta)]$ (`arXiv:2210.09398`
Section 1, L107). -/
noncomputable def fisherInfoAt {Ω 𝒳 : Type*} [MeasurableSpace Ω] (l : 𝒳 → ℝ → ℝ)
    (X : Ω → 𝒳) (P : Measure Ω) (θ : ℝ) : ℝ :=
  ∫ ω, deriv (deriv (l (X ω))) θ ∂P

/-- Unfolding lemma for `fisherInfoAt`. -/
lemma fisherInfoAt_def {Ω 𝒳 : Type*} [MeasurableSpace Ω] (l : 𝒳 → ℝ → ℝ)
    (X : Ω → 𝒳) (P : Measure Ω) (θ : ℝ) :
    fisherInfoAt l X P θ = ∫ ω, deriv (deriv (l (X ω))) θ ∂P := rfl

/-- Third-order score skewness
$\kappa(X, \theta^*) = 2\mathrm{E}[\dot{l}(X,\theta^*)\ddot{l}(X,\theta^*)]
- \mathrm{E}[\dddot{l}(X,\theta^*)]$ (`arXiv:2210.09398` Corollary 2, L202). -/
noncomputable def scoreSkewnessAt {Ω 𝒳 : Type*} [MeasurableSpace Ω] (l : 𝒳 → ℝ → ℝ)
    (X : Ω → 𝒳) (P : Measure Ω) (θ : ℝ) : ℝ :=
  2 * (∫ ω, deriv (l (X ω)) θ * deriv (deriv (l (X ω))) θ ∂P) -
    ∫ ω, deriv (deriv (deriv (l (X ω)))) θ ∂P

/-- Unfolding lemma for `scoreSkewnessAt`. -/
lemma scoreSkewnessAt_def {Ω 𝒳 : Type*} [MeasurableSpace Ω] (l : 𝒳 → ℝ → ℝ)
    (X : Ω → 𝒳) (P : Measure Ω) (θ : ℝ) :
    scoreSkewnessAt l X P θ =
      2 * (∫ ω, deriv (l (X ω)) θ * deriv (deriv (l (X ω))) θ ∂P) -
        ∫ ω, deriv (deriv (deriv (l (X ω)))) θ ∂P := rfl

/-- Catoni's log-truncated influence function $\psi(x) = \mathrm{sign}(x) \log(1 + |x| + |x|^2 / 2)$
(`arXiv:2210.09398` eq. `\label{eq1}`). -/
noncomputable def catoniInfluence (x : ℝ) : ℝ :=
  if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2)

/-- Unfolding lemma for `catoniInfluence`. -/
lemma catoniInfluence_def (x : ℝ) :
    catoniInfluence x =
      if 0 ≤ x then Real.log (1 + x + x ^ 2 / 2) else -Real.log (1 - x + x ^ 2 / 2) := rfl

/-- Catoni's estimating function $\widehat{Z}_\beta(\theta) = \frac{1}{n\beta}
\sum_{i=1}^n \psi(\beta \dot{l}(X_i, \theta))$ (`arXiv:2210.09398` Section 2.2, L214). -/
noncomputable def catoniScoreAvg {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (β : ℝ)
    (x : Fin n → 𝒳) (θ : ℝ) : ℝ :=
  (1 / ((n : ℝ) * β)) * ∑ i : Fin n, catoniInfluence (β * deriv (l (x i)) θ)

/-- Unfolding lemma for `catoniScoreAvg`. -/
lemma catoniScoreAvg_def {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (β : ℝ)
    (x : Fin n → 𝒳) (θ : ℝ) :
    catoniScoreAvg l n β x θ =
      (1 / ((n : ℝ) * β)) * ∑ i : Fin n, catoniInfluence (β * deriv (l (x i)) θ) := rfl

/-- Log-truncated $Z$-estimator predicate: $\widehat{Z}_\beta(f(x)) = 0$
(`arXiv:2210.09398` eq. `\label{eq:CANTONZ}`). -/
def IsCatoniZEstimator {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (β : ℝ)
    (f : (Fin n → 𝒳) → ℝ) : Prop :=
  ∀ x : Fin n → 𝒳, catoniScoreAvg l n β x (f x) = 0

/-- Unfolding characterization of `IsCatoniZEstimator`. -/
@[simp, grind =]
lemma isCatoniZEstimator_iff {𝒳 : Type*} (l : 𝒳 → ℝ → ℝ) (n : ℕ) (β : ℝ)
    (f : (Fin n → 𝒳) → ℝ) :
    IsCatoniZEstimator l n β f ↔ ∀ x : Fin n → 𝒳, catoniScoreAvg l n β x (f x) = 0 := Iff.rfl

end Estimators

end Papers.arxiv_2210_09398

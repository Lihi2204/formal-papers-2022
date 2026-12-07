module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_10405.MatrixTestDefs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Symmetric Distributions, Fourth-Moment Analysis, and Odd/Even Test Functions

This module formalizes Section 3.1 (lines 332–350) of Andrey Sarantsev, *"IID Time Series
Testing"* (`arXiv:2203.10405v2`):

1. **Erratum Analysis for Literal Assumption 3** (`\label{asmp:moment-4}`, `testing.tex:340`):
   * `ae_eq_zero_of_hasZeroFourthMomentRV` and `variance_eq_zero_of_hasZeroFourthMomentRV`:
     the literal display equation $\mathbb{E}[X^4] = 0$ forces $X = 0$ almost surely and
     $\mathrm{Var}(X) = 0$.
   * `not_hasZeroFourthMomentRV_of_variance_pos` and
     `gaussianReal_std_counterexample_literal_assumption3`: any random variable with positive
     variance—in particular the standard Gaussian law $\mathcal{N}(0, 1)$ used in Section 4—
     satisfies the prose condition $\mathbb{E}[X^4] < \infty$ (`HasFiniteFourthMomentRV`) and
     symmetry (`IsSymmetricDist`), while refuting literal $\mathbb{E}[X^4] = 0$
     (`HasZeroFourthMomentRV`).
2. **Symmetric Random Variables and Odd/Even Test Functions** (`\label{asmp:symmetry}`,
   `testing.tex:334-350`):
   * `IsSymmetricDist.integral_odd_eq_zero`: if $Y \stackrel{d}{=} -Y$ and $g : \mathbb{R} \to
     \mathbb{R}$ is measurable and odd, then $\mathbb{E}[g(Y)] = 0$.
   * `IsSymmetricDist.cov_odd_even_eq_zero`: if $Y \stackrel{d}{=} -Y$, $f_1$ is measurable and
     odd, $f_2$ is measurable and even, and $f_1(Y), f_2(Y) \in L^2(P)$, then
     $\mathrm{Cov}(f_1(Y), f_2(Y)) = 0$.
3. **Remark 2** (`\label{rmk:simple-case}`, `testing.tex:344-347`):
   * `simpleTestFunctions`: the pair $f_1(x) = x$ and $f_2(x) = |x|$.
   * `hasFiniteFourthMoments_simpleTestFunctions`,
     `integral_mul_abs_eq_zero_of_isSymmetricDist`,
     `theoreticalCov_simpleTestFunctions_eq_zero`,
     `theoreticalCorr_simpleTestFunctions_eq_zero`,
     `theoreticalCorrMatrix_simpleTestFunctions_eq_one`, and
     `limitingCorrMatrix_simpleTestFunctions_eq_one`.
4. **Bounded Odd/Even and Trigonometric Test Functions** (`testing.tex:349-350`):
   * `pairTestFunctions` and `trigTestFunctions` ($f_1(x) = \sin(ax)$, $f_2(x) = \cos(ax)$).
   * Verification that under Assumption 2 (`IsSymmetricDist`) alone—without Assumption 3—any
     bounded measurable odd/even pair (and in particular `trigTestFunctions a`) satisfies
     Assumption 1 (`HasFiniteFourthMoments`) and has zero theoretical covariance and correlation.
5. **Concrete Infinite-Product IID Gaussian Witness**:
   * `stdGaussianIIDMeasure` and `stdGaussianIIDProcess`: an explicit infinite-product i.i.d.
     standard Gaussian sequence on $\mathbb{N} \to \mathbb{R}$ jointly satisfying all standing
     hypotheses of the paper.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real
open scoped ENNReal Kronecker NNReal Topology

namespace Papers.arxiv_2203_10405

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### 1. Erratum Analysis for Literal Assumption 3 (`\label{asmp:moment-4}`) -/

private lemma norm_pow_four_eq (x : ℝ) : ‖x‖ ^ 4 = x ^ 4 := by
  rw [Real.norm_eq_abs]
  calc
    |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
    _ = (x ^ 2) ^ 2 := by rw [sq_abs]
    _ = x ^ 4 := by ring

private lemma pow_four_nonneg (x : ℝ) : 0 ≤ x ^ 4 := by
  have h : x ^ 4 = (x ^ 2) ^ 2 := by ring
  rw [h]
  exact sq_nonneg (x ^ 2)

/-- **Erratum (`\label{asmp:moment-4}`, `testing.tex:340`)**: the literal display equation
$\mathbb{E}[Y^4] = 0$ (`HasZeroFourthMomentRV Y P`) forces $Y = 0$ almost everywhere under $P$. -/
theorem ae_eq_zero_of_hasZeroFourthMomentRV {Y : Ω → ℝ} {P : Measure Ω}
    (h : HasZeroFourthMomentRV Y P) :
    Y =ᵐ[P] 0 := by
  rw [hasZeroFourthMomentRV_iff] at h
  rcases h with ⟨hL4, hint0⟩
  have hint_norm : Integrable (fun ω ↦ ‖Y ω‖ ^ 4) P :=
    hL4.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hint : Integrable (fun ω ↦ (Y ω) ^ 4) P := by
    simpa only [norm_pow_four_eq] using hint_norm
  have hnonneg : 0 ≤ᵐ[P] fun ω ↦ (Y ω) ^ 4 :=
    Filter.Eventually.of_forall fun ω ↦ pow_four_nonneg (Y ω)
  have hpow_zero : (fun ω ↦ (Y ω) ^ 4) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp hint0
  filter_upwards [hpow_zero] with ω hω
  by_contra hne
  exact pow_ne_zero 4 hne hω

/-- **Erratum (`\label{asmp:moment-4}`, `testing.tex:340`)**: the literal display equation
$\mathbb{E}[Y^4] = 0$ forces $\mathrm{Var}(Y) = 0$, which degenerates the denominators in the
test statistics of Section 3. -/
theorem variance_eq_zero_of_hasZeroFourthMomentRV {Y : Ω → ℝ} {P : Measure Ω}
    (h : HasZeroFourthMomentRV Y P) :
    Var[Y; P] = 0 := by
  rw [variance_congr (ae_eq_zero_of_hasZeroFourthMomentRV h), variance_zero]

/-- Any random variable with strictly positive variance refutes the literal display formula
$\mathbb{E}[Y^4] = 0$ (`HasZeroFourthMomentRV Y P`). -/
theorem not_hasZeroFourthMomentRV_of_variance_pos {Y : Ω → ℝ} {P : Measure Ω}
    (hvar : 0 < Var[Y; P]) :
    ¬ HasZeroFourthMomentRV Y P := by
  intro hzero
  have h0 : Var[Y; P] = 0 := variance_eq_zero_of_hasZeroFourthMomentRV hzero
  linarith

/-- Symmetric distribution of the identity map under any centered Gaussian measure
$\mathcal{N}(0, v)$. -/
theorem isSymmetricDist_id_gaussianReal (v : ℝ≥0) :
    IsSymmetricDist id (gaussianReal 0 v) := by
  rw [isSymmetricDist_iff]
  refine ⟨measurable_id.aemeasurable, measurable_id.neg.aemeasurable, ?_⟩
  change (gaussianReal 0 v).map id = (gaussianReal 0 v).map (fun x : ℝ ↦ -x)
  rw [Measure.map_id, gaussianReal_map_neg, neg_zero]

/-- Finite fourth moment (`HasFiniteFourthMomentRV`) of the identity map under any Gaussian
measure $\mathcal{N}(\mu, v)$. -/
theorem hasFiniteFourthMomentRV_id_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    HasFiniteFourthMomentRV id (gaussianReal μ v) := by
  rw [hasFiniteFourthMomentRV_iff]
  exact memLp_id_gaussianReal' 4 (by norm_num)

/-- **Erratum Counterexample (`\label{asmp:moment-4}`, `testing.tex:340`, `396-398`)**:
under the standard Gaussian distribution $\mathcal{N}(0, 1)$ on $\mathbb{R}$ (explicitly used in
Section 4), the identity random variable satisfies all intended standing assumptions—probability
measure, symmetry $X \stackrel{d}{=} -X$ (Assumption 2), finite fourth moment
$\mathbb{E}[X^4] < \infty$ (repaired Assumption 3), and unit variance $\mathrm{Var}(X) = 1$—while
refuting the literal display equation $\mathbb{E}[X^4] = 0$. -/
theorem gaussianReal_std_counterexample_literal_assumption3 :
    IsProbabilityMeasure (gaussianReal 0 1) ∧
      IsSymmetricDist id (gaussianReal 0 1) ∧
      HasFiniteFourthMomentRV id (gaussianReal 0 1) ∧
      Var[id; gaussianReal 0 1] = 1 ∧
      ¬ HasZeroFourthMomentRV id (gaussianReal 0 1) := by
  have hvar : Var[id; gaussianReal 0 1] = 1 := by
    simp
  refine ⟨inferInstance, isSymmetricDist_id_gaussianReal 1,
    hasFiniteFourthMomentRV_id_gaussianReal 0 1, hvar, ?_⟩
  apply not_hasZeroFourthMomentRV_of_variance_pos
  linarith

/-! ### 2. Symmetric Random Variables and Odd/Even Test Functions (`\label{asmp:symmetry}`) -/

theorem IsSymmetricDist.identDistrib {Y : Ω → ℝ} {P : Measure Ω} (h : IsSymmetricDist Y P) :
    IdentDistrib Y (-Y) P P := by
  rwa [← isSymmetricDist_iff]

theorem IsSymmetricDist.aemeasurable {Y : Ω → ℝ} {P : Measure Ω} (h : IsSymmetricDist Y P) :
    AEMeasurable Y P := by
  exact h.identDistrib.aemeasurable_fst

theorem IsSymmetricDist.comp {Y : Ω → ℝ} {P : Measure Ω} (h : IsSymmetricDist Y P)
    {g : ℝ → ℝ} (hg : Measurable g) :
    IdentDistrib (fun ω ↦ g (Y ω)) (fun ω ↦ g (-Y ω)) P P := by
  exact h.identDistrib.comp hg

/-- If $Y$ has a symmetric distribution ($Y \stackrel{d}{=} -Y$, Assumption 2) and
$g : \mathbb{R} \to \mathbb{R}$ is measurable and odd, then $\mathbb{E}[g(Y)] = 0$. -/
theorem IsSymmetricDist.integral_odd_eq_zero {Y : Ω → ℝ} {P : Measure Ω}
    (hY : IsSymmetricDist Y P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    (hg_odd : ∀ x : ℝ, g (-x) = -g x) :
    ∫ ω, g (Y ω) ∂P = 0 := by
  have hid : IdentDistrib (fun ω ↦ g (Y ω)) (fun ω ↦ g (-Y ω)) P P :=
    hY.comp hg_meas
  have heq : ∫ ω, g (Y ω) ∂P = ∫ ω, g (-Y ω) ∂P := hid.integral_eq
  have hneg : (∫ ω, g (-Y ω) ∂P) = -∫ ω, g (Y ω) ∂P := by
    calc
      (∫ ω, g (-Y ω) ∂P) = ∫ ω, -g (Y ω) ∂P := by
        congr 1; ext ω; exact hg_odd (Y ω)
      _ = -∫ ω, g (Y ω) ∂P := integral_neg (fun ω ↦ g (Y ω))
  linarith

/-- If $Y$ has a symmetric distribution ($Y \stackrel{d}{=} -Y$, Assumption 2), $f_1$ is
measurable and odd, $f_2$ is measurable and even, and $f_1(Y), f_2(Y) \in L^2(P)$, then
$\mathrm{Cov}(f_1(Y), f_2(Y)) = 0$. -/
theorem IsSymmetricDist.cov_odd_even_eq_zero {Y : Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : IsSymmetricDist Y P) {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_L2 : MemLp (fun ω ↦ f₁ (Y ω)) 2 P) (hf₂_L2 : MemLp (fun ω ↦ f₂ (Y ω)) 2 P)
    (hf₁_odd : ∀ x : ℝ, f₁ (-x) = -f₁ x) (hf₂_even : ∀ x : ℝ, f₂ (-x) = f₂ x) :
    cov[fun ω ↦ f₁ (Y ω), fun ω ↦ f₂ (Y ω); P] = 0 := by
  rw [covariance_eq_sub hf₁_L2 hf₂_L2]
  have hmean₁ : ∫ ω, f₁ (Y ω) ∂P = 0 := hY.integral_odd_eq_zero hf₁_meas hf₁_odd
  have hprod_odd : ∀ x : ℝ, f₁ (-x) * f₂ (-x) = -(f₁ x * f₂ x) := fun x ↦ by
    rw [hf₁_odd x, hf₂_even x, neg_mul]
  have hprod : ∫ ω, (fun ω' ↦ f₁ (Y ω') * f₂ (Y ω')) ω ∂P = 0 :=
    hY.integral_odd_eq_zero (hf₁_meas.mul hf₂_meas) hprod_odd
  change (∫ ω, f₁ (Y ω) * f₂ (Y ω) ∂P) -
    (∫ ω, f₁ (Y ω) ∂P) * (∫ ω, f₂ (Y ω) ∂P) = 0
  rw [hprod, hmean₁, zero_mul, sub_zero]

/-! ### 3. Remark 2 (`\label{rmk:simple-case}`): $f_1(x) = x$ and $f_2(x) = |x|$ -/

/-- A two-element family of test functions $(f_1, f_2)$ indexed by `Fin 2`. -/
def pairTestFunctions (f₁ f₂ : ℝ → ℝ) : Fin 2 → ℝ → ℝ :=
  ![f₁, f₂]

lemma pairTestFunctions_def (f₁ f₂ : ℝ → ℝ) :
    pairTestFunctions f₁ f₂ = ![f₁, f₂] := by rfl

@[simp]
lemma pairTestFunctions_zero (f₁ f₂ : ℝ → ℝ) :
    pairTestFunctions f₁ f₂ 0 = f₁ := by rfl

@[simp]
lemma pairTestFunctions_one (f₁ f₂ : ℝ → ℝ) :
    pairTestFunctions f₁ f₂ 1 = f₂ := by rfl

/-- The two test functions of Remark 2 (`\label{rmk:simple-case}`, `testing.tex:344-347`):
$f_1(x) = x$ and $f_2(x) = |x|$. -/
def simpleTestFunctions : Fin 2 → ℝ → ℝ :=
  ![(fun x : ℝ ↦ x), (fun x : ℝ ↦ |x|)]

lemma simpleTestFunctions_def :
    simpleTestFunctions = ![(fun x : ℝ ↦ x), (fun x : ℝ ↦ |x|)] := by rfl

@[simp]
lemma simpleTestFunctions_zero (x : ℝ) :
    simpleTestFunctions 0 x = x := by rfl

@[simp]
lemma simpleTestFunctions_one (x : ℝ) :
    simpleTestFunctions 1 x = |x| := by rfl

@[simp]
lemma simpleTestFunctions_zero_fn :
    simpleTestFunctions 0 = fun x : ℝ ↦ x := by
  ext x; rfl

@[simp]
lemma simpleTestFunctions_one_fn :
    simpleTestFunctions 1 = fun x : ℝ ↦ |x| := by
  ext x; rfl

/-- **Remark 2 (Assumption 1 verification)** (`\label{rmk:simple-case}`, `testing.tex:344-347`):
under Assumption 3 (`HasFiniteFourthMomentRV (X 0) P`), the pair $f_1(x) = x$, $f_2(x) = |x|$
satisfies Assumption 1 (`HasFiniteFourthMoments X P simpleTestFunctions`). -/
theorem hasFiniteFourthMoments_simpleTestFunctions {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hmom : HasFiniteFourthMomentRV (X 0) P) :
    HasFiniteFourthMoments X P simpleTestFunctions := by
  rw [hasFiniteFourthMomentRV_iff] at hmom
  rw [hasFiniteFourthMoments_iff]
  intro i
  fin_cases i
  · change Measurable (simpleTestFunctions 0) ∧
      MemLp (fun ω ↦ simpleTestFunctions 0 (X 0 ω)) 4 P
    simp only [simpleTestFunctions_zero_fn, simpleTestFunctions_zero]
    exact ⟨measurable_id, hmom⟩
  · change Measurable (simpleTestFunctions 1) ∧
      MemLp (fun ω ↦ simpleTestFunctions 1 (X 0 ω)) 4 P
    simp only [simpleTestFunctions_one_fn, simpleTestFunctions_one]
    refine ⟨continuous_abs.measurable, ?_⟩
    simpa only [← Real.norm_eq_abs] using hmom.norm

/-- **Remark 2 ($\mathbb{E}[X|X|] = 0$)** (`\label{rmk:simple-case}`, `testing.tex:346`):
if $X_0$ has a symmetric distribution (`IsSymmetricDist (X 0) P`), then
$\mathbb{E}[X_0 |X_0|] = 0$. -/
theorem integral_mul_abs_eq_zero_of_isSymmetricDist {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hsym : IsSymmetricDist (X 0) P) :
    ∫ ω, X 0 ω * |X 0 ω| ∂P = 0 := by
  have hmeas : Measurable (fun x : ℝ ↦ x * |x|) :=
    measurable_id.mul continuous_abs.measurable
  have hodd : ∀ x : ℝ, (-x) * |-x| = -(x * |x|) := fun x ↦ by
    rw [abs_neg, neg_mul]
  exact hsym.integral_odd_eq_zero hmeas hodd

/-- **Remark 2 (zero covariance)** (`\label{rmk:simple-case}`, `testing.tex:346-347`):
under Assumptions 2 (`IsSymmetricDist (X 0) P`) and 3 (`HasFiniteFourthMomentRV (X 0) P`),
$Q(f_1, f_2) = Q(f_2, f_1) = 0$ for $f_1(x) = x$ and $f_2(x) = |x|$. -/
theorem theoreticalCov_simpleTestFunctions_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P)
    (hmom : HasFiniteFourthMomentRV (X 0) P) {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCov X P (simpleTestFunctions i) (simpleTestFunctions j) = 0 := by
  have hL4 : HasFiniteFourthMoments X P simpleTestFunctions :=
    hasFiniteFourthMoments_simpleTestFunctions hmom
  have hL2_0 : MemLp (fun ω ↦ simpleTestFunctions 0 (X 0 ω)) 2 P :=
    (hL4.memLp_four 0).mono_exponent (by norm_num)
  have hL2_1 : MemLp (fun ω ↦ simpleTestFunctions 1 (X 0 ω)) 2 P :=
    (hL4.memLp_four 1).mono_exponent (by norm_num)
  have hcov01 : theoreticalCov X P (simpleTestFunctions 0) (simpleTestFunctions 1) = 0 := by
    rw [theoreticalCov_def]
    exact hsym.cov_odd_even_eq_zero (hL4.measurable 0) (hL4.measurable 1) hL2_0 hL2_1
      (fun x ↦ by simp) (fun x ↦ by simp)
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hcov01
  · rw [theoreticalCov_comm]
    exact hcov01
  · exact (hij rfl).elim

/-- **Remark 2 (zero correlation)** (`\label{rmk:simple-case}`, `testing.tex:346-347`):
under Assumptions 2 and 3, $C(f_1, f_2) = C(f_2, f_1) = 0$ for $f_1(x) = x$ and $f_2(x) = |x|$. -/
theorem theoreticalCorr_simpleTestFunctions_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P)
    (hmom : HasFiniteFourthMomentRV (X 0) P) {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCorr X P (simpleTestFunctions i) (simpleTestFunctions j) = 0 := by
  rw [theoreticalCorr_def, theoreticalCov_simpleTestFunctions_eq_zero hsym hmom hij, zero_div]

/-- Helper: if a family of test functions has unit self-correlations and zero off-diagonal
correlations, its theoretical correlation matrix $\mathcal{C}$ is the identity matrix $I_m$. -/
theorem theoreticalCorrMatrix_eq_one_of_uncorrelated {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX0 : AEMeasurable (X 0) P) (hmeas : ∀ i : Fin m, Measurable (f i))
    (hvar : ∀ i : Fin m, 0 < theoreticalVar X P (f i))
    (hcorr : ∀ i j : Fin m, i ≠ j → theoreticalCorr X P (f i) (f j) = 0) :
    theoreticalCorrMatrix X P f = 1 := by
  ext i j
  rw [theoreticalCorrMatrix_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact theoreticalCorr_self_of_pos ((hmeas i).comp_aemeasurable hX0) (hvar i)
  · exact hcorr i j hij

/-- Helper: if $\mathcal{C} = I_m$, then the limiting correlation matrix
$\mathbf{C} = \mathcal{C} \otimes \mathcal{C}$ is the identity matrix $I_{m^2}$. -/
theorem limitingCorrMatrix_eq_one_of_theoreticalCorrMatrix_eq_one
    {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hC : theoreticalCorrMatrix X P f = 1) :
    limitingCorrMatrix X P f = 1 := by
  ext p q
  rw [limitingCorrMatrix_apply, Matrix.one_apply]
  have h1 : theoreticalCorr X P (f p.1) (f q.1) = (1 : Matrix (Fin m) (Fin m) ℝ) p.1 q.1 := by
    rw [← theoreticalCorrMatrix_apply, hC]
  have h2 : theoreticalCorr X P (f p.2) (f q.2) = (1 : Matrix (Fin m) (Fin m) ℝ) p.2 q.2 := by
    rw [← theoreticalCorrMatrix_apply, hC]
  rw [h1, h2, Matrix.one_apply, Matrix.one_apply]
  by_cases hp1 : p.1 = q.1 <;> by_cases hp2 : p.2 = q.2 <;> simp [Prod.ext_iff, hp1, hp2]

/-- **Remark 2 ($\mathcal{C} = I_2$)** (`\label{rmk:simple-case}`, `testing.tex:344-347`):
under Assumptions 2 and 3 and positive variance of $X_0$ and $|X_0|$, the theoretical correlation
matrix of `simpleTestFunctions` is the identity matrix. -/
theorem theoreticalCorrMatrix_simpleTestFunctions_eq_one {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P)
    (hmom : HasFiniteFourthMomentRV (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (simpleTestFunctions i)) :
    theoreticalCorrMatrix X P simpleTestFunctions = 1 := by
  have hL4 : HasFiniteFourthMoments X P simpleTestFunctions :=
    hasFiniteFourthMoments_simpleTestFunctions hmom
  refine theoreticalCorrMatrix_eq_one_of_uncorrelated hsym.aemeasurable
    hL4.measurable hvar ?_
  intro i j hij
  exact theoreticalCorr_simpleTestFunctions_eq_zero hsym hmom hij

/-- **Remark 2 ($\mathbf{C} = I_4$)** (`\label{rmk:simple-case}`, `testing.tex:344-347`):
under Assumptions 2 and 3 and positive variance of $X_0$ and $|X_0|$, the $4 \times 4$ limiting
correlation matrix $\mathbf{C}$ of `simpleTestFunctions` is the identity matrix. -/
theorem limitingCorrMatrix_simpleTestFunctions_eq_one {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P)
    (hmom : HasFiniteFourthMomentRV (X 0) P)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (simpleTestFunctions i)) :
    limitingCorrMatrix X P simpleTestFunctions = 1 := by
  exact limitingCorrMatrix_eq_one_of_theoreticalCorrMatrix_eq_one
    (theoreticalCorrMatrix_simpleTestFunctions_eq_one hsym hmom hvar)

/-! ### 4. Bounded Odd/Even and Trigonometric Test Functions (`testing.tex:349-350`) -/

/-- Any bounded measurable function composed with an a.e.-measurable random variable on a finite
measure space belongs to $L^p(P)$ for every $p$. -/
theorem memLp_comp_of_bounded {Y : Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) {g : ℝ → ℝ} (hg_meas : Measurable g)
    {C : ℝ} (hg_bdd : ∀ x : ℝ, |g x| ≤ C) (p : ℝ≥0∞) :
    MemLp (fun ω ↦ g (Y ω)) p P := by
  refine memLp_of_bounded (a := -C) (b := C) ?_
    (hg_meas.comp_aemeasurable hY).aestronglyMeasurable p
  exact Filter.Eventually.of_forall fun ω ↦ abs_le.mp (hg_bdd (Y ω))

/-- Any pair of bounded measurable functions $(f_1, f_2)$ satisfies Assumption 1
(`HasFiniteFourthMoments`) without any moment assumption on $X_0$ (`testing.tex:349-350`). -/
theorem hasFiniteFourthMoments_pairTestFunctions_of_bounded {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] (hX0 : AEMeasurable (X 0) P) {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    {C₁ C₂ : ℝ} (hf₁_bdd : ∀ x : ℝ, |f₁ x| ≤ C₁) (hf₂_bdd : ∀ x : ℝ, |f₂ x| ≤ C₂) :
    HasFiniteFourthMoments X P (pairTestFunctions f₁ f₂) := by
  rw [hasFiniteFourthMoments_iff]
  intro i
  fin_cases i
  · exact ⟨hf₁_meas, memLp_comp_of_bounded hX0 hf₁_meas hf₁_bdd 4⟩
  · exact ⟨hf₂_meas, memLp_comp_of_bounded hX0 hf₂_meas hf₂_bdd 4⟩

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) alone, any bounded measurable odd function $f_1$
and bounded measurable even function $f_2$ have zero theoretical covariance
(`testing.tex:349-350`). -/
theorem theoreticalCov_pairTestFunctions_of_bounded_odd_even {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    {C₁ C₂ : ℝ} (hf₁_bdd : ∀ x : ℝ, |f₁ x| ≤ C₁) (hf₂_bdd : ∀ x : ℝ, |f₂ x| ≤ C₂)
    (hf₁_odd : ∀ x : ℝ, f₁ (-x) = -f₁ x) (hf₂_even : ∀ x : ℝ, f₂ (-x) = f₂ x)
    {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCov X P (pairTestFunctions f₁ f₂ i) (pairTestFunctions f₁ f₂ j) = 0 := by
  have hX0 : AEMeasurable (X 0) P := hsym.aemeasurable
  have hL2_1 : MemLp (fun ω ↦ f₁ (X 0 ω)) 2 P :=
    memLp_comp_of_bounded hX0 hf₁_meas hf₁_bdd 2
  have hL2_2 : MemLp (fun ω ↦ f₂ (X 0 ω)) 2 P :=
    memLp_comp_of_bounded hX0 hf₂_meas hf₂_bdd 2
  have hcov01 : theoreticalCov X P f₁ f₂ = 0 := by
    rw [theoreticalCov_def]
    exact hsym.cov_odd_even_eq_zero hf₁_meas hf₂_meas hL2_1 hL2_2 hf₁_odd hf₂_even
  fin_cases i <;> fin_cases j
  · exact (hij rfl).elim
  · exact hcov01
  · change theoreticalCov X P (pairTestFunctions f₁ f₂ 1) (pairTestFunctions f₁ f₂ 0) = 0
    rw [pairTestFunctions_one, pairTestFunctions_zero, theoreticalCov_comm]
    exact hcov01
  · exact (hij rfl).elim

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) alone, any bounded measurable odd function $f_1$
and bounded measurable even function $f_2$ have zero theoretical correlation
(`testing.tex:349-350`). -/
theorem theoreticalCorr_pairTestFunctions_of_bounded_odd_even {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) {f₁ f₂ : ℝ → ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    {C₁ C₂ : ℝ} (hf₁_bdd : ∀ x : ℝ, |f₁ x| ≤ C₁) (hf₂_bdd : ∀ x : ℝ, |f₂ x| ≤ C₂)
    (hf₁_odd : ∀ x : ℝ, f₁ (-x) = -f₁ x) (hf₂_even : ∀ x : ℝ, f₂ (-x) = f₂ x)
    {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCorr X P (pairTestFunctions f₁ f₂ i) (pairTestFunctions f₁ f₂ j) = 0 := by
  rw [theoreticalCorr_def,
    theoreticalCov_pairTestFunctions_of_bounded_odd_even hsym hf₁_meas hf₂_meas
      hf₁_bdd hf₂_bdd hf₁_odd hf₂_even hij,
    zero_div]

/-- The bounded trigonometric test functions $f_1(x) = \sin(ax)$ and $f_2(x) = \cos(ax)$
introduced in Section 3.1 (`testing.tex:349-350`) for heavy-tailed symmetric distributions. -/
noncomputable def trigTestFunctions (a : ℝ) : Fin 2 → ℝ → ℝ :=
  ![(fun x : ℝ ↦ Real.sin (a * x)), (fun x : ℝ ↦ Real.cos (a * x))]

lemma trigTestFunctions_def (a : ℝ) :
    trigTestFunctions a =
      ![(fun x : ℝ ↦ Real.sin (a * x)), (fun x : ℝ ↦ Real.cos (a * x))] := by rfl

@[simp]
lemma trigTestFunctions_zero (a x : ℝ) :
    trigTestFunctions a 0 x = Real.sin (a * x) := by rfl

@[simp]
lemma trigTestFunctions_one (a x : ℝ) :
    trigTestFunctions a 1 x = Real.cos (a * x) := by rfl

lemma trigTestFunctions_eq_pairTestFunctions (a : ℝ) :
    trigTestFunctions a =
      pairTestFunctions (fun x : ℝ ↦ Real.sin (a * x)) (fun x : ℝ ↦ Real.cos (a * x)) := by rfl

/-- The trigonometric test functions $f_1(x) = \sin(ax)$ and $f_2(x) = \cos(ax)$ satisfy
Assumption 1 (`HasFiniteFourthMoments`) for any a.e.-measurable $X_0$, without requiring finite
fourth moment of $X_0$ (`testing.tex:349-350`). -/
theorem hasFiniteFourthMoments_trigTestFunctions {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hX0 : AEMeasurable (X 0) P) (a : ℝ) :
    HasFiniteFourthMoments X P (trigTestFunctions a) := by
  rw [trigTestFunctions_eq_pairTestFunctions]
  have hmeas_sin : Measurable (fun x : ℝ ↦ Real.sin (a * x)) :=
    Real.continuous_sin.measurable.comp (measurable_const_mul a)
  have hmeas_cos : Measurable (fun x : ℝ ↦ Real.cos (a * x)) :=
    Real.continuous_cos.measurable.comp (measurable_const_mul a)
  exact hasFiniteFourthMoments_pairTestFunctions_of_bounded hX0 hmeas_sin hmeas_cos
    (fun x ↦ Real.abs_sin_le_one (a * x))
    (fun x ↦ Real.abs_cos_le_one (a * x))

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) alone, the trigonometric test functions
$f_1(x) = \sin(ax)$ and $f_2(x) = \cos(ax)$ have zero theoretical covariance
(`testing.tex:349-350`). -/
theorem theoreticalCov_trigTestFunctions_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) (a : ℝ)
    {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCov X P (trigTestFunctions a i) (trigTestFunctions a j) = 0 := by
  rw [trigTestFunctions_eq_pairTestFunctions]
  have hmeas_sin : Measurable (fun x : ℝ ↦ Real.sin (a * x)) :=
    Real.continuous_sin.measurable.comp (measurable_const_mul a)
  have hmeas_cos : Measurable (fun x : ℝ ↦ Real.cos (a * x)) :=
    Real.continuous_cos.measurable.comp (measurable_const_mul a)
  have hodd_sin : ∀ x : ℝ, Real.sin (a * -x) = -Real.sin (a * x) := fun x ↦ by
    rw [mul_neg, Real.sin_neg]
  have heven_cos : ∀ x : ℝ, Real.cos (a * -x) = Real.cos (a * x) := fun x ↦ by
    rw [mul_neg, Real.cos_neg]
  exact theoreticalCov_pairTestFunctions_of_bounded_odd_even hsym hmeas_sin hmeas_cos
    (fun x ↦ Real.abs_sin_le_one (a * x))
    (fun x ↦ Real.abs_cos_le_one (a * x))
    hodd_sin heven_cos hij

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) alone, the trigonometric test functions
$f_1(x) = \sin(ax)$ and $f_2(x) = \cos(ax)$ have zero theoretical correlation
(`testing.tex:349-350`). -/
theorem theoreticalCorr_trigTestFunctions_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) (a : ℝ)
    {i j : Fin 2} (hij : i ≠ j) :
    theoreticalCorr X P (trigTestFunctions a i) (trigTestFunctions a j) = 0 := by
  rw [theoreticalCorr_def, theoreticalCov_trigTestFunctions_eq_zero hsym a hij, zero_div]

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) and positive variance of $\sin(a X_0)$ and
$\cos(a X_0)$, the theoretical correlation matrix $\mathcal{C}$ of `trigTestFunctions a` is the
identity matrix $I_2$. -/
theorem theoreticalCorrMatrix_trigTestFunctions_eq_one {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) (a : ℝ)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (trigTestFunctions a i)) :
    theoreticalCorrMatrix X P (trigTestFunctions a) = 1 := by
  have hL4 : HasFiniteFourthMoments X P (trigTestFunctions a) :=
    hasFiniteFourthMoments_trigTestFunctions hsym.aemeasurable a
  refine theoreticalCorrMatrix_eq_one_of_uncorrelated hsym.aemeasurable
    hL4.measurable hvar ?_
  intro i j hij
  exact theoreticalCorr_trigTestFunctions_eq_zero hsym a hij

/-- Under Assumption 2 (`IsSymmetricDist (X 0) P`) and positive variance of $\sin(a X_0)$ and
$\cos(a X_0)$, the limiting correlation matrix $\mathbf{C}$ of `trigTestFunctions a` is the
identity matrix $I_4$. -/
theorem limitingCorrMatrix_trigTestFunctions_eq_one {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsProbabilityMeasure P] (hsym : IsSymmetricDist (X 0) P) (a : ℝ)
    (hvar : ∀ i : Fin 2, 0 < theoreticalVar X P (trigTestFunctions a i)) :
    limitingCorrMatrix X P (trigTestFunctions a) = 1 := by
  exact limitingCorrMatrix_eq_one_of_theoreticalCorrMatrix_eq_one
    (theoreticalCorrMatrix_trigTestFunctions_eq_one hsym a hvar)

/-! ### 5. Concrete Infinite-Product IID Gaussian Witness (`testing.tex:107`, `334-347`, `396`) -/

/-- The infinite-product probability measure $\bigotimes_{n \in \mathbb{N}} \mathcal{N}(0, 1)$
on the sequence space $\mathbb{N} \to \mathbb{R}$. -/
noncomputable def stdGaussianIIDMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)

lemma stdGaussianIIDMeasure_def :
    stdGaussianIIDMeasure = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) := by rfl

instance instIsProbabilityMeasureStdGaussianIIDMeasure :
    IsProbabilityMeasure stdGaussianIIDMeasure := by
  rw [stdGaussianIIDMeasure_def]
  infer_instance

/-- The canonical coordinate process $X_n(\omega) = \omega(n)$ on $\mathbb{N} \to \mathbb{R}$. -/
def stdGaussianIIDProcess (n : ℕ) (ω : ℕ → ℝ) : ℝ :=
  ω n

lemma stdGaussianIIDProcess_def (n : ℕ) :
    stdGaussianIIDProcess n = fun ω : ℕ → ℝ ↦ ω n := by rfl

@[simp]
lemma stdGaussianIIDProcess_apply (n : ℕ) (ω : ℕ → ℝ) :
    stdGaussianIIDProcess n ω = ω n := by rfl

lemma measurable_stdGaussianIIDProcess (n : ℕ) :
    Measurable (stdGaussianIIDProcess n) := by
  rw [stdGaussianIIDProcess_def]
  exact measurable_pi_apply n

lemma map_stdGaussianIIDProcess (n : ℕ) :
    stdGaussianIIDMeasure.map (stdGaussianIIDProcess n) = gaussianReal 0 1 := by
  rw [stdGaussianIIDMeasure_def, stdGaussianIIDProcess_def]
  exact Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) n

lemma identDistrib_stdGaussianIIDProcess_id (n : ℕ) :
    IdentDistrib (stdGaussianIIDProcess n) id stdGaussianIIDMeasure (gaussianReal 0 1) := by
  refine ⟨(measurable_stdGaussianIIDProcess n).aemeasurable, measurable_id.aemeasurable, ?_⟩
  rw [map_stdGaussianIIDProcess n, Measure.map_id]

/-- The coordinate process `stdGaussianIIDProcess` under `stdGaussianIIDMeasure` is an i.i.d.
time series (`IsIIDTimeSeries`). -/
theorem isIIDTimeSeries_stdGaussianIIDProcess :
    IsIIDTimeSeries stdGaussianIIDProcess stdGaussianIIDMeasure := by
  rw [isIIDTimeSeries_iff]
  refine ⟨?_, fun n ↦ ?_⟩
  · have hproc : stdGaussianIIDProcess = fun i (ω : ℕ → ℝ) ↦ id (ω i) := by
      ext i ω; rfl
    rw [stdGaussianIIDMeasure_def, hproc]
    exact iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1)
      (X := fun _ : ℕ ↦ (id : ℝ → ℝ)) (fun _ ↦ measurable_id)
  · refine ⟨(measurable_stdGaussianIIDProcess n).aemeasurable,
      (measurable_stdGaussianIIDProcess 0).aemeasurable, ?_⟩
    rw [map_stdGaussianIIDProcess n, map_stdGaussianIIDProcess 0]

/-- `stdGaussianIIDProcess 0` has a symmetric distribution under `stdGaussianIIDMeasure`
(Assumption 2). -/
theorem isSymmetricDist_stdGaussianIIDProcess_zero :
    IsSymmetricDist (stdGaussianIIDProcess 0) stdGaussianIIDMeasure := by
  rw [isSymmetricDist_iff]
  have hid := identDistrib_stdGaussianIIDProcess_id 0
  have hsym := (isSymmetricDist_id_gaussianReal 1).identDistrib
  exact hid.trans (hsym.trans (hid.symm.comp measurable_neg))

/-- `stdGaussianIIDProcess 0` has finite fourth moment under `stdGaussianIIDMeasure`
(repaired Assumption 3). -/
theorem hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero :
    HasFiniteFourthMomentRV (stdGaussianIIDProcess 0) stdGaussianIIDMeasure := by
  rw [hasFiniteFourthMomentRV_iff]
  have h1 : MemLp id 4 (gaussianReal 0 1) := by
    rw [← hasFiniteFourthMomentRV_iff]
    exact hasFiniteFourthMomentRV_id_gaussianReal 0 1
  exact (identDistrib_stdGaussianIIDProcess_id 0).memLp_iff.mpr h1

/-- The concrete infinite-product i.i.d. Gaussian model jointly satisfies `[Nontrivial (ℕ → ℝ)]`,
`IsProbabilityMeasure`, `IsIIDTimeSeries`, `IsSymmetricDist`, `HasFiniteFourthMomentRV`,
`HasFiniteFourthMoments` for both `simpleTestFunctions` and `trigTestFunctions`, positive unit
variance, zero off-diagonal theoretical correlation, and refutation of the literal display typo
`HasZeroFourthMomentRV`. -/
theorem stdGaussianIID_joint_satisfiability (a : ℝ) :
    IsIIDTimeSeries stdGaussianIIDProcess stdGaussianIIDMeasure ∧
      IsSymmetricDist (stdGaussianIIDProcess 0) stdGaussianIIDMeasure ∧
      HasFiniteFourthMomentRV (stdGaussianIIDProcess 0) stdGaussianIIDMeasure ∧
      HasFiniteFourthMoments stdGaussianIIDProcess stdGaussianIIDMeasure simpleTestFunctions ∧
      HasFiniteFourthMoments stdGaussianIIDProcess stdGaussianIIDMeasure (trigTestFunctions a) ∧
      theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions 0) = 1 ∧
      theoreticalCorr stdGaussianIIDProcess stdGaussianIIDMeasure
        (simpleTestFunctions 0) (simpleTestFunctions 1) = 0 ∧
      theoreticalCorr stdGaussianIIDProcess stdGaussianIIDMeasure
        (trigTestFunctions a 0) (trigTestFunctions a 1) = 0 ∧
      ¬ HasZeroFourthMomentRV (stdGaussianIIDProcess 0) stdGaussianIIDMeasure := by
  have hsym := isSymmetricDist_stdGaussianIIDProcess_zero
  have hmom := hasFiniteFourthMomentRV_stdGaussianIIDProcess_zero
  have hvar0 : Var[stdGaussianIIDProcess 0; stdGaussianIIDMeasure] = 1 := by
    rw [(identDistrib_stdGaussianIIDProcess_id 0).variance_eq]
    simp
  have hvar :
      theoreticalVar stdGaussianIIDProcess stdGaussianIIDMeasure (simpleTestFunctions 0) = 1 := by
    rw [theoreticalVar_def, simpleTestFunctions_zero_fn]
    exact hvar0
  refine ⟨isIIDTimeSeries_stdGaussianIIDProcess, hsym, hmom,
    hasFiniteFourthMoments_simpleTestFunctions hmom,
    hasFiniteFourthMoments_trigTestFunctions (measurable_stdGaussianIIDProcess 0).aemeasurable a,
    hvar,
    theoreticalCorr_simpleTestFunctions_eq_zero hsym hmom (by decide),
    theoreticalCorr_trigTestFunctions_eq_zero hsym a (by decide), ?_⟩
  apply not_hasZeroFourthMomentRV_of_variance_pos
  linarith

end Papers.arxiv_2203_10405

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Sarantsev, "IID Time Series
   Testing", arXiv:2203.10405, https://arxiv.org/abs/2203.10405. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Variance

/-!
# Moment, Covariance, and Cumulant Definitions for IID Time Series Testing (`arXiv:2203.10405v1`)

This module formalizes the scalar theoretical and empirical moment, autocovariance,
cross-covariance, cross-correlation, and fourth-cumulant definitions of Andrey Sarantsev,
*"IID Time Series Testing"* (`arXiv:2203.10405v1`):

1. **Null Hypothesis and Moment / Covariance Functionals** (Section 2, lines 107–140):
   * `IsIIDTimeSeries`: the null hypothesis that $X_0, X_1, X_2, \ldots$ are mutually independent
     and identically distributed.
   * `theoreticalMean` ($m(f) := \mathbb{E}[f(X)]$), `theoreticalVar`
     ($Q(f) := \mathrm{Var}(f(X))$), `theoreticalStdDev` ($s(f) := [Q(f)]^{1/2}$),
     `fourthMoment` ($\mathcal{K}(f) := \mathbb{E}[f^4(X)]$), `theoreticalCov`
     ($Q(f, g) := \mathrm{Cov}(f(X), g(X))$), and `theoreticalCorr`
     ($C(f, g) := Q(f, g) / (s(f) s(g))$), eq. (4) (`\label{eq:cov-corr}`).
   * `HasFiniteFourthMoments`: Assumption 1 (`\label{asmp:main}`), requiring measurable test
     functions $f_1, \ldots, f_m : \mathbb{R} \to \mathbb{R}$ with $f_i(X) \in L^4(P)$.
2. **Distributional Assumptions and Fourth Cumulants** (Section 3, lines 334–342; Appendix,
   lines 512–524):
   * `IsSymmetricDist` (Assumption 2 `\label{asmp:symmetry}`), `HasFiniteFourthMomentRV` and
     `HasZeroFourthMomentRV` (Assumption 3 `\label{asmp:moment-4}`).
   * `centeredRV` ($X' := X - \mathbb{E}[X]$), `fourCumulant` (Definition 1 `\label{defn:cum}`),
     and `CanArrangeIntoIndepBivariate` (Lemma 9 `\label{lemma:cumulant}`).
3. **Empirical Auto- and Cross-Covariances / Correlations** (Section 2, lines 115–136):
   * `empiricalMean` ($\hat{m}(f)$), `empiricalVar` ($\hat{s}^2(f)$), `empiricalStdDev`
     ($\hat{s}(f)$), `empiricalAutocov` ($\hat{\gamma}_k(f)$), `empiricalAutocorr`
     ($\hat{\rho}_k(f)$), `empiricalCrossCov` ($\hat{\gamma}_k(f, g)$), and `empiricalCrossCorr`
     ($\hat{\rho}_k(f, g)$), eq. (5) (`\label{eq:corr}`).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2203_10405

/-! ### 1. Null Hypothesis, Theoretical Moments, Assumptions, and Fourth Cumulants -/

section Theoretical

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **Null Hypothesis** (`testing.tex:107`): the sequence of real random variables
$X_0, X_1, X_2, \ldots$ is mutually independent and identically distributed under $P$. -/
def IsIIDTimeSeries (X : ℕ → Ω → ℝ) (P : Measure Ω) : Prop :=
  iIndepFun X P ∧ ∀ n : ℕ, IdentDistrib (X n) (X 0) P P

lemma isIIDTimeSeries_def (X : ℕ → Ω → ℝ) (P : Measure Ω) :
    IsIIDTimeSeries X P = (iIndepFun X P ∧ ∀ n : ℕ, IdentDistrib (X n) (X 0) P P) := by rfl

@[simp]
lemma isIIDTimeSeries_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} :
    IsIIDTimeSeries X P ↔ iIndepFun X P ∧ ∀ n : ℕ, IdentDistrib (X n) (X 0) P P := by rfl

lemma IsIIDTimeSeries.iIndepFun {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsIIDTimeSeries X P) :
    iIndepFun X P := by exact h.1

lemma IsIIDTimeSeries.identDistrib {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsIIDTimeSeries X P)
    (n : ℕ) : IdentDistrib (X n) (X 0) P P := by exact h.2 n

lemma IsIIDTimeSeries.identDistrib_pair {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsIIDTimeSeries X P)
    (n m : ℕ) : IdentDistrib (X n) (X m) P P :=
  (h.identDistrib n).trans (h.identDistrib m).symm

lemma IsIIDTimeSeries.aemeasurable {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsIIDTimeSeries X P)
    (n : ℕ) : AEMeasurable (X n) P :=
  (h.identDistrib n).aemeasurable_fst

lemma IsIIDTimeSeries.indepFun {X : ℕ → Ω → ℝ} {P : Measure Ω} (h : IsIIDTimeSeries X P)
    {i j : ℕ} (hij : i ≠ j) : IndepFun (X i) (X j) P :=
  h.iIndepFun.indepFun hij

/-- Theoretical mean $m(f) := \mathbb{E}[f(X)]$ (`testing.tex:113`). -/
noncomputable def theoreticalMean (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) : ℝ :=
  ∫ ω, f (X 0 ω) ∂P

lemma theoreticalMean_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalMean X P f = ∫ ω, f (X 0 ω) ∂P := by rfl

@[simp]
lemma theoreticalMean_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalMean X P f = ∫ ω, f (X 0 ω) ∂P := by rfl

/-- Theoretical variance $Q(f) := \mathrm{Var}(f(X))$ (`testing.tex:113`). -/
noncomputable def theoreticalVar (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) : ℝ :=
  Var[fun ω ↦ f (X 0 ω); P]

lemma theoreticalVar_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalVar X P f = Var[fun ω ↦ f (X 0 ω); P] := by rfl

@[simp]
lemma theoreticalVar_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalVar X P f = Var[fun ω ↦ f (X 0 ω); P] := by rfl

lemma theoreticalVar_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    0 ≤ theoreticalVar X P f := by exact variance_nonneg _ P

/-- Theoretical standard deviation $s(f) := [Q(f)]^{1/2}$ (`testing.tex:113`). -/
noncomputable def theoreticalStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) : ℝ :=
  √(theoreticalVar X P f)

lemma theoreticalStdDev_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalStdDev X P f = √(theoreticalVar X P f) := by rfl

@[simp]
lemma theoreticalStdDev_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    theoreticalStdDev X P f = √(Var[fun ω ↦ f (X 0 ω); P]) := by rfl

lemma theoreticalStdDev_nonneg (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    0 ≤ theoreticalStdDev X P f := by exact Real.sqrt_nonneg _

lemma sq_theoreticalStdDev (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    (theoreticalStdDev X P f) ^ 2 = theoreticalVar X P f :=
  Real.sq_sqrt (theoreticalVar_nonneg X P f)

/-- Fourth moment $\mathcal{K}(f) := \mathbb{E}[f^4(X)]$ (`testing.tex:113`). -/
noncomputable def fourthMoment (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) : ℝ :=
  ∫ ω, (f (X 0 ω)) ^ 4 ∂P

lemma fourthMoment_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    fourthMoment X P f = ∫ ω, (f (X 0 ω)) ^ 4 ∂P := by rfl

@[simp]
lemma fourthMoment_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f : ℝ → ℝ) :
    fourthMoment X P f = ∫ ω, (f (X 0 ω)) ^ 4 ∂P := by rfl

/-- Theoretical covariance $Q(f, g) := \mathrm{Cov}(f(X), g(X))$, eq. (4) (`\label{eq:cov-corr}`,
`testing.tex:128`). -/
noncomputable def theoreticalCov (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) : ℝ :=
  cov[fun ω ↦ f (X 0 ω), fun ω ↦ g (X 0 ω); P]

lemma theoreticalCov_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCov X P f g = cov[fun ω ↦ f (X 0 ω), fun ω ↦ g (X 0 ω); P] := by rfl

@[simp]
lemma theoreticalCov_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCov X P f g = cov[fun ω ↦ f (X 0 ω), fun ω ↦ g (X 0 ω); P] := by rfl

lemma theoreticalCov_comm (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCov X P f g = theoreticalCov X P g f := by exact covariance_comm _ _

lemma theoreticalCov_self {X : ℕ → Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ}
    (hf : AEMeasurable (fun ω ↦ f (X 0 ω)) P) :
    theoreticalCov X P f f = theoreticalVar X P f := by exact covariance_self hf

/-- Theoretical correlation $C(f, g) := \frac{Q(f, g)}{s(f) s(g)}$, eq. (4) (`\label{eq:cov-corr}`,
`testing.tex:128`). -/
noncomputable def theoreticalCorr (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) : ℝ :=
  theoreticalCov X P f g / (theoreticalStdDev X P f * theoreticalStdDev X P g)

lemma theoreticalCorr_def (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCorr X P f g =
      theoreticalCov X P f g / (theoreticalStdDev X P f * theoreticalStdDev X P g) := by rfl

@[simp]
lemma theoreticalCorr_apply (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCorr X P f g =
      theoreticalCov X P f g / (theoreticalStdDev X P f * theoreticalStdDev X P g) := by rfl

lemma theoreticalCorr_comm (X : ℕ → Ω → ℝ) (P : Measure Ω) (f g : ℝ → ℝ) :
    theoreticalCorr X P f g = theoreticalCorr X P g f := by
  simp only [theoreticalCorr_def, theoreticalCov_comm X P f g, mul_comm (theoreticalStdDev X P f)]

lemma theoreticalCorr_self_of_pos {X : ℕ → Ω → ℝ} {P : Measure Ω} {f : ℝ → ℝ}
    (hfm : AEMeasurable (fun ω ↦ f (X 0 ω)) P) (hf : 0 < theoreticalVar X P f) :
    theoreticalCorr X P f f = 1 := by
  have hs : theoreticalStdDev X P f * theoreticalStdDev X P f = theoreticalVar X P f := by
    rw [← sq, sq_theoreticalStdDev]
  rw [theoreticalCorr_def, theoreticalCov_self hfm, hs, div_self hf.ne']

/-- **Assumption 1** (`\label{asmp:main}`, `testing.tex:137-140`): the test functions
$f_1, \ldots, f_m : \mathbb{R} \to \mathbb{R}$ are measurable and satisfy
$\mathcal{K}(f_i) = \mathbb{E}[f_i^4(X)] < \infty$, i.e. $f_i(X_0) \in L^4(P)$. -/
def HasFiniteFourthMoments (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) : Prop :=
  ∀ i : Fin m, Measurable (f i) ∧ MemLp (fun ω ↦ f i (X 0 ω)) 4 P

lemma hasFiniteFourthMoments_def (X : ℕ → Ω → ℝ) (P : Measure Ω) {m : ℕ}
    (f : Fin m → ℝ → ℝ) :
    HasFiniteFourthMoments X P f =
      (∀ i : Fin m, Measurable (f i) ∧ MemLp (fun ω ↦ f i (X 0 ω)) 4 P) := by rfl

@[simp]
lemma hasFiniteFourthMoments_iff {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ}
    {f : Fin m → ℝ → ℝ} :
    HasFiniteFourthMoments X P f ↔
      ∀ i : Fin m, Measurable (f i) ∧ MemLp (fun ω ↦ f i (X 0 ω)) 4 P := by rfl

omit [MeasurableSpace Ω] in
lemma HasFiniteFourthMoments.measurable {X : ℕ → Ω → ℝ} {_ : MeasurableSpace Ω}
    {P : Measure Ω} {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hf : HasFiniteFourthMoments X P f) (i : Fin m) :
    Measurable (f i) := by exact (hf i).1

lemma HasFiniteFourthMoments.memLp_four {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hf : HasFiniteFourthMoments X P f) (i : Fin m) :
    MemLp (fun ω ↦ f i (X 0 ω)) 4 P := by exact (hf i).2

lemma HasFiniteFourthMoments.identDistrib_comp {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) (n : ℕ) :
    IdentDistrib (fun ω ↦ f i (X n ω)) (fun ω ↦ f i (X 0 ω)) P P :=
  (hX.identDistrib n).comp (hf.measurable i)

lemma HasFiniteFourthMoments.memLp_four_time {X : ℕ → Ω → ℝ} {P : Measure Ω} {m : ℕ}
    {f : Fin m → ℝ → ℝ} (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f)
    (i : Fin m) (n : ℕ) :
    MemLp (fun ω ↦ f i (X n ω)) 4 P :=
  (hf.identDistrib_comp hX i n).memLp_iff.mpr (hf.memLp_four i)

lemma HasFiniteFourthMoments.memLp_two_time {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (i : Fin m) (n : ℕ) :
    MemLp (fun ω ↦ f i (X n ω)) 2 P :=
  (hf.memLp_four_time hX i n).mono_exponent (by norm_num)

lemma HasFiniteFourthMoments.integrable_time {X : ℕ → Ω → ℝ} {P : Measure Ω}
    [IsFiniteMeasure P] {m : ℕ} {f : Fin m → ℝ → ℝ}
    (hX : IsIIDTimeSeries X P) (hf : HasFiniteFourthMoments X P f) (i : Fin m) (n : ℕ) :
    Integrable (fun ω ↦ f i (X n ω)) P :=
  (hf.memLp_two_time hX i n).integrable one_le_two

/-- **Assumption 2** (`\label{asmp:symmetry}`, `testing.tex:334-336`): the distribution of $Y$ is
symmetric, $Y \stackrel{d}{=} -Y$. -/
def IsSymmetricDist (Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  IdentDistrib Y (-Y) P P

lemma isSymmetricDist_def (Y : Ω → ℝ) (P : Measure Ω) :
    IsSymmetricDist Y P = IdentDistrib Y (-Y) P P := by rfl

@[simp]
lemma isSymmetricDist_iff {Y : Ω → ℝ} {P : Measure Ω} :
    IsSymmetricDist Y P ↔ IdentDistrib Y (-Y) P P := by rfl

/-- **Assumption 3 (repaired prose meaning)** (`\label{asmp:moment-4}`, `testing.tex:340-342`):
the distribution of $Y$ has finite fourth moment ($\mathbb{E}[Y^4] < \infty$, i.e. $Y \in L^4(P)$).
See `README.md#formalization-notes` for the display typo $\mathbb{E}[X^4] = 0$. -/
def HasFiniteFourthMomentRV (Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  MemLp Y 4 P

lemma hasFiniteFourthMomentRV_def (Y : Ω → ℝ) (P : Measure Ω) :
    HasFiniteFourthMomentRV Y P = MemLp Y 4 P := by rfl

@[simp]
lemma hasFiniteFourthMomentRV_iff {Y : Ω → ℝ} {P : Measure Ω} :
    HasFiniteFourthMomentRV Y P ↔ MemLp Y 4 P := by rfl

/-- **Assumption 3 (literal display formula)** (`\label{asmp:moment-4}`, `testing.tex:340`):
the literal display equation $\mathbb{E}[Y^4] = 0$, which forces $Y = 0$ a.e. -/
def HasZeroFourthMomentRV (Y : Ω → ℝ) (P : Measure Ω) : Prop :=
  MemLp Y 4 P ∧ ∫ ω, (Y ω) ^ 4 ∂P = 0

lemma hasZeroFourthMomentRV_def (Y : Ω → ℝ) (P : Measure Ω) :
    HasZeroFourthMomentRV Y P = (MemLp Y 4 P ∧ ∫ ω, (Y ω) ^ 4 ∂P = 0) := by rfl

@[simp]
lemma hasZeroFourthMomentRV_iff {Y : Ω → ℝ} {P : Measure Ω} :
    HasZeroFourthMomentRV Y P ↔ MemLp Y 4 P ∧ ∫ ω, (Y ω) ^ 4 ∂P = 0 := by rfl

/-- Centered version $Y' := Y - \mathbb{E}[Y]$ of a real random variable $Y$ (`testing.tex:517`). -/
noncomputable def centeredRV (Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) : ℝ :=
  Y ω - ∫ ω', Y ω' ∂P

lemma centeredRV_def (Y : Ω → ℝ) (P : Measure Ω) :
    centeredRV Y P = fun ω ↦ Y ω - ∫ ω', Y ω' ∂P := by rfl

@[simp]
lemma centeredRV_apply (Y : Ω → ℝ) (P : Measure Ω) (ω : Ω) :
    centeredRV Y P ω = Y ω - ∫ ω', Y ω' ∂P := by rfl

/-- **Definition 1** (`\label{defn:cum}`, `testing.tex:512-519`): the fourth cumulant of four
random variables $X, Y, Z, W$:
$$\mathbb{E}[X'Y'Z'W'] - \mathbb{E}[X'Y']\mathbb{E}[Z'W']
  - \mathbb{E}[X'W']\mathbb{E}[Y'Z'] - \mathbb{E}[X'Z']\mathbb{E}[Y'W']$$
where $X', Y', Z', W'$ are the centered versions of $X, Y, Z, W$. -/
noncomputable def fourCumulant (X Y Z W : Ω → ℝ) (P : Measure Ω) : ℝ :=
  let X' := centeredRV X P
  let Y' := centeredRV Y P
  let Z' := centeredRV Z P
  let W' := centeredRV W P
  (∫ ω, X' ω * Y' ω * Z' ω * W' ω ∂P) -
    (∫ ω, X' ω * Y' ω ∂P) * (∫ ω, Z' ω * W' ω ∂P) -
    (∫ ω, X' ω * W' ω ∂P) * (∫ ω, Y' ω * Z' ω ∂P) -
    (∫ ω, X' ω * Z' ω ∂P) * (∫ ω, Y' ω * W' ω ∂P)

lemma fourCumulant_def (X Y Z W : Ω → ℝ) (P : Measure Ω) :
    fourCumulant X Y Z W P =
      (∫ ω, centeredRV X P ω * centeredRV Y P ω * centeredRV Z P ω * centeredRV W P ω ∂P) -
        (∫ ω, centeredRV X P ω * centeredRV Y P ω ∂P) *
          (∫ ω, centeredRV Z P ω * centeredRV W P ω ∂P) -
        (∫ ω, centeredRV X P ω * centeredRV W P ω ∂P) *
          (∫ ω, centeredRV Y P ω * centeredRV Z P ω ∂P) -
        (∫ ω, centeredRV X P ω * centeredRV Z P ω ∂P) *
          (∫ ω, centeredRV Y P ω * centeredRV W P ω ∂P) := by rfl

/-- Four random variables $V_0, V_1, V_2, V_3$ can be arranged into two independent bivariate
random vectors if there exists a permutation $\rho$ of $\{0, 1, 2, 3\}$ such that
$(V_{\rho(0)}, V_{\rho(1)})$ and $(V_{\rho(2)}, V_{\rho(3)})$ are independent
(`testing.tex:521-543`). -/
def CanArrangeIntoIndepBivariate (V : Fin 4 → Ω → ℝ) (P : Measure Ω) : Prop :=
  ∃ ρ : Equiv.Perm (Fin 4),
    IndepFun (fun ω ↦ (V (ρ 0) ω, V (ρ 1) ω)) (fun ω ↦ (V (ρ 2) ω, V (ρ 3) ω)) P

lemma canArrangeIntoIndepBivariate_def (V : Fin 4 → Ω → ℝ) (P : Measure Ω) :
    CanArrangeIntoIndepBivariate V P =
      (∃ ρ : Equiv.Perm (Fin 4),
        IndepFun (fun ω ↦ (V (ρ 0) ω, V (ρ 1) ω)) (fun ω ↦ (V (ρ 2) ω, V (ρ 3) ω)) P) := by rfl

@[simp]
lemma canArrangeIntoIndepBivariate_iff {V : Fin 4 → Ω → ℝ} {P : Measure Ω} :
    CanArrangeIntoIndepBivariate V P ↔
      ∃ ρ : Equiv.Perm (Fin 4),
        IndepFun (fun ω ↦ (V (ρ 0) ω, V (ρ 1) ω)) (fun ω ↦ (V (ρ 2) ω, V (ρ 3) ω)) P := by rfl

end Theoretical

/-! ### 2. Empirical Moments, Autocovariances, and Cross-Covariances / Correlations -/

section Empirical

variable {Ω : Type*}

/-- Empirical mean $\hat{m}(f) := \frac{1}{N} \sum_{k=1}^N f(X_k)$ (`testing.tex:117`). -/
noncomputable def empiricalMean (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω)

lemma empiricalMean_def (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) :
    empiricalMean X f N = fun ω ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω) := by rfl

@[simp]
lemma empiricalMean_apply (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalMean X f N ω = (N : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 N, f (X k ω) := by rfl

/-- Empirical variance $\hat{s}^2(f) := \frac{1}{N} \sum_{i=1}^N (f(X_i) - \hat{m}(f))^2$
(`testing.tex:119`). -/
noncomputable def empiricalVar (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, (f (X i ω) - empiricalMean X f N ω) ^ 2

lemma empiricalVar_def (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) :
    empiricalVar X f N =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, (f (X i ω) - empiricalMean X f N ω) ^ 2 := by rfl

@[simp]
lemma empiricalVar_apply (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalVar X f N ω =
      (N : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 N, (f (X i ω) - empiricalMean X f N ω) ^ 2 := by rfl

lemma empiricalVar_nonneg (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ empiricalVar X f N ω :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Empirical standard deviation $\hat{s}(f) := [\hat{s}^2(f)]^{1/2}$ (`testing.tex:119`). -/
noncomputable def empiricalStdDev (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  √(empiricalVar X f N ω)

lemma empiricalStdDev_def (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) :
    empiricalStdDev X f N = fun ω ↦ √(empiricalVar X f N ω) := by rfl

@[simp]
lemma empiricalStdDev_apply (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalStdDev X f N ω = √(empiricalVar X f N ω) := by rfl

lemma empiricalStdDev_nonneg (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    0 ≤ empiricalStdDev X f N ω := by exact Real.sqrt_nonneg _

lemma sq_empiricalStdDev (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    (empiricalStdDev X f N ω) ^ 2 = empiricalVar X f N ω :=
  Real.sq_sqrt (empiricalVar_nonneg X f N ω)

/-- Empirical autocovariance at lag $k$,
$\hat{\gamma}_k(f) := \frac{1}{N-k}\sum_{i=1}^{N-k}(f(X_i)-\hat{m}(f))(f(X_{i+k})-\hat{m}(f))$
(`testing.tex:123`). -/
noncomputable def empiricalAutocov (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  ((N : ℝ) - (k : ℝ))⁻¹ *
    ∑ i ∈ Finset.Icc 1 (N - k),
      (f (X i ω) - empiricalMean X f N ω) * (f (X (i + k) ω) - empiricalMean X f N ω)

lemma empiricalAutocov_def (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) :
    empiricalAutocov X f N k = fun ω ↦
      ((N : ℝ) - (k : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc 1 (N - k),
          (f (X i ω) - empiricalMean X f N ω) *
            (f (X (i + k) ω) - empiricalMean X f N ω) := by rfl

@[simp]
lemma empiricalAutocov_apply (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalAutocov X f N k ω =
      ((N : ℝ) - (k : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc 1 (N - k),
          (f (X i ω) - empiricalMean X f N ω) *
            (f (X (i + k) ω) - empiricalMean X f N ω) := by rfl

/-- Empirical autocorrelation at lag $k$,
$\hat{\rho}_k(f) := \frac{\hat{\gamma}_k(f)}{\hat{s}^2(f)}$ (`testing.tex:123`). -/
noncomputable def empiricalAutocorr (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  empiricalAutocov X f N k ω / empiricalVar X f N ω

lemma empiricalAutocorr_def (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) :
    empiricalAutocorr X f N k =
      fun ω ↦ empiricalAutocov X f N k ω / empiricalVar X f N ω := by rfl

@[simp]
lemma empiricalAutocorr_apply (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalAutocorr X f N k ω = empiricalAutocov X f N k ω / empiricalVar X f N ω := by rfl

/-- Empirical cross-covariance at lag $k$,
$\hat{\gamma}_k(f, g) := \frac{1}{N-k}\sum_{i=1}^{N-k}(f(X_i)-\hat{m}(f))(g(X_{i+k})-\hat{m}(g))$,
eq. (5) (`\label{eq:corr}`, `testing.tex:133`). -/
noncomputable def empiricalCrossCov (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  ((N : ℝ) - (k : ℝ))⁻¹ *
    ∑ i ∈ Finset.Icc 1 (N - k),
      (f (X i ω) - empiricalMean X f N ω) * (g (X (i + k) ω) - empiricalMean X g N ω)

lemma empiricalCrossCov_def (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) :
    empiricalCrossCov X f g N k = fun ω ↦
      ((N : ℝ) - (k : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc 1 (N - k),
          (f (X i ω) - empiricalMean X f N ω) *
            (g (X (i + k) ω) - empiricalMean X g N ω) := by rfl

@[simp]
lemma empiricalCrossCov_apply (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCrossCov X f g N k ω =
      ((N : ℝ) - (k : ℝ))⁻¹ *
        ∑ i ∈ Finset.Icc 1 (N - k),
          (f (X i ω) - empiricalMean X f N ω) *
            (g (X (i + k) ω) - empiricalMean X g N ω) := by rfl

/-- Empirical cross-correlation at lag $k$,
$\hat{\rho}_k(f, g) := \frac{\hat{\gamma}_k(f, g)}{\hat{s}(f)\hat{s}(g)}$, eq. (5)
(`\label{eq:corr}`, `testing.tex:133`). -/
noncomputable def empiricalCrossCorr (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) (ω : Ω) : ℝ :=
  empiricalCrossCov X f g N k ω / (empiricalStdDev X f N ω * empiricalStdDev X g N ω)

lemma empiricalCrossCorr_def (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) :
    empiricalCrossCorr X f g N k =
      fun ω ↦ empiricalCrossCov X f g N k ω /
        (empiricalStdDev X f N ω * empiricalStdDev X g N ω) := by rfl

@[simp]
lemma empiricalCrossCorr_apply (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCrossCorr X f g N k ω =
      empiricalCrossCov X f g N k ω / (empiricalStdDev X f N ω * empiricalStdDev X g N ω) := by rfl

lemma empiricalCrossCov_self (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCrossCov X f f N k ω = empiricalAutocov X f N k ω := by rfl

lemma empiricalCrossCorr_self (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N k : ℕ) (ω : Ω) :
    empiricalCrossCorr X f f N k ω = empiricalAutocorr X f N k ω := by
  simp only [empiricalCrossCorr_def, empiricalAutocorr_def, empiricalCrossCov_self, ← sq,
    sq_empiricalStdDev]

lemma empiricalCrossCov_zero_self (X : ℕ → Ω → ℝ) (f : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalCrossCov X f f N 0 ω = empiricalVar X f N ω := by
  simp [sq]

lemma empiricalCrossCov_zero_comm (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalCrossCov X f g N 0 ω = empiricalCrossCov X g f N 0 ω := by
  simp only [empiricalCrossCov_def, Nat.cast_zero, sub_zero, add_zero]
  congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

lemma empiricalCrossCorr_zero_comm (X : ℕ → Ω → ℝ) (f g : ℝ → ℝ) (N : ℕ) (ω : Ω) :
    empiricalCrossCorr X f g N 0 ω = empiricalCrossCorr X g f N 0 ω := by
  simp only [empiricalCrossCorr_def, empiricalCrossCov_zero_comm X f g N ω,
    mul_comm (empiricalStdDev X f N ω)]

end Empirical

end Papers.arxiv_2203_10405

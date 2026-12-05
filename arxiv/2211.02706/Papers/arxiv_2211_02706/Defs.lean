module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Champagnat, Denis Villemonais,
   "Quasi-limiting estimates for periodic absorbed Markov chains", arXiv:2211.02706,
   https://arxiv.org/abs/2211.02706. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.TotalVariation.Defs
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Probability.Process.Filtration
public import TauCeti.MeasureTheory.Integral.Bind
public import TauCeti.MeasureTheory.MeasurableSpace.Option
public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain
public import TauCeti.Probability.Process.PathLaw.Filtration

/-!
# Periodic Absorbed Markov Chains: Core Definitions and Semigroup API

This module formalizes the foundational setting of Nicolas Champagnat and Denis Villemonais,
*Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`), Sections 1–6:

1. **Sub-Markov transition kernels and semigroups (`IsSubMarkovKernel`, `semigrpOp`, `measureAct`,
   `measureSemigrpPair`)**:
   Given a measurable space `E` and a one-step sub-Markov transition kernel `P : Kernel E E`
   (`∀ x, P x Set.univ ≤ 1`), the `n`-step sub-Markov transition kernel is the kernel power
   `P ^ n : Kernel E E`, acting on functions `f : E → ℝ` via
   `semigrpOp P n f x = ∫ y, f y ∂(P ^ n) x` and on measures `μ : Measure E` on the left via
   `measureAct P n μ = μ.bind ⇑(P ^ n)` and
   `measureSemigrpPair P n μ f = ∫ x, semigrpOp P n f x ∂μ`.
2. **Canonical absorbed Markov chain on `E ∪ {∂} = Option E` (`extMeasure`, `extKernel`,
   `PathSpace`, `coordX`, `tauPartial`, `probX`, `probMeasure`)**:
   Adjoining an absorbing cemetery state `∂ = none` produces a genuine Markov kernel
   `extKernel P : Kernel (Option E) (Option E)` and its canonical trajectory measures
   `probX P hP x` and `probMeasure P hP μ` on `PathSpace E = ℕ → Option E` via
   `TauCeti.Probability.markovChainLaw`, with absorption time
   `tauPartial ω = ⨅ n ∈ {k : ℕ | ω k = none}, (n : ℕ∞)`.
3. **Periodic state-space partition (`IsPeriodicSubMarkov`, `\eqref{eq:periodic}`)**:
   A disjoint measurable partition `E = ⋃ i : Fin t, A i` (`t ≥ 1`) is `t`-periodic for `P` if for
   every `x ∈ A i`, `P x` is supported on `A ((i + 1) % t)`. Then `Q_k = P_{k t}` (`qStepOp`)
   defines a sub-Markov semigroup on `A 0`, and multi-step transitions `(P ^ k) x` from `x ∈ A i`
   are concentrated on `A ((i + k) % t)`.
4. **Quasi-stationary distributions (`IsQSD`, `IsQSDOnA0`), aperiodic `Q`-assumption
   (`HasAperiodicQEstimate`, `\eqref{eq:lemme-note}`), function class `\mathcal{B}_V` (`memBV`),
   rescaled eigenfunctions `η_k` (`etaStep`), positive locus `E'` (`posEtaSet`), and quasi-ergodic
   measure `ν_QE` (`quasiErgodicMeasure`)**.

## Main declarations

* `Papers.«arxiv-2211.02706».IsSubMarkovKernel`
* `Papers.«arxiv-2211.02706».semigrpOp`
* `Papers.«arxiv-2211.02706».measureAct`
* `Papers.«arxiv-2211.02706».measureSemigrpPair`
* `Papers.«arxiv-2211.02706».qStepOp`
* `Papers.«arxiv-2211.02706».extMeasure`
* `Papers.«arxiv-2211.02706».extKernel`
* `Papers.«arxiv-2211.02706».PathSpace`
* `Papers.«arxiv-2211.02706».tauPartial`
* `Papers.«arxiv-2211.02706».probX`
* `Papers.«arxiv-2211.02706».probMeasure`
* `Papers.«arxiv-2211.02706».IsPeriodicSubMarkov`
* `Papers.«arxiv-2211.02706».IsQSD`
* `Papers.«arxiv-2211.02706».IsQSDOnA0`
* `Papers.«arxiv-2211.02706».HasAperiodicQEstimate`
* `Papers.«arxiv-2211.02706».memBV`
* `Papers.«arxiv-2211.02706».etaStep`
* `Papers.«arxiv-2211.02706».posEtaSet`
* `Papers.«arxiv-2211.02706».quasiErgodicMeasure`
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Part 1: Sub-Markov Transition Kernels and Semigroup Operators -/

/-- A transition kernel `P : Kernel E E` is **sub-Markovian** if every point mass `P x` has total
mass at most `1`. -/
def IsSubMarkovKernel (P : Kernel E E) : Prop :=
  ∀ x : E, P x Set.univ ≤ 1

/-- Definitional equality for `IsSubMarkovKernel`. -/
theorem isSubMarkovKernel_def (P : Kernel E E) :
    IsSubMarkovKernel P = ∀ x : E, P x Set.univ ≤ 1 := by
  rfl

/-- Unfolding equivalence for `IsSubMarkovKernel`. -/
@[simp, grind =]
theorem isSubMarkovKernel_iff (P : Kernel E E) :
    IsSubMarkovKernel P ↔ ∀ x : E, P x Set.univ ≤ 1 := by
  rfl

/-- Every sub-Markov kernel is a finite kernel with uniform bound `1`. -/
theorem IsSubMarkovKernel.isFiniteKernel {P : Kernel E E} (hP : IsSubMarkovKernel P) :
    IsFiniteKernel P :=
  ⟨⟨1, ENNReal.one_lt_top, fun x ↦ hP x⟩⟩

/-- For a sub-Markov kernel `P`, every point measure `P x` is a finite measure. -/
theorem IsSubMarkovKernel.isFiniteMeasure_apply {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (x : E) : IsFiniteMeasure (P x) :=
  ⟨(hP x).trans_lt ENNReal.one_lt_top⟩

/-- For a sub-Markov kernel `P`, `(P x).real Set.univ ≤ 1`. -/
theorem IsSubMarkovKernel.real_univ_le_one {P : Kernel E E} (hP : IsSubMarkovKernel P) (x : E) :
    (P x).real Set.univ ≤ 1 := by
  rw [measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hP x)

/-- For a sub-Markov kernel `P`, `(P x).real s ≤ 1` for every set `s`. -/
theorem IsSubMarkovKernel.real_le_one {P : Kernel E E} (hP : IsSubMarkovKernel P) (x : E)
    (s : Set E) : (P x).real s ≤ 1 := by
  have : IsFiniteMeasure (P x) := hP.isFiniteMeasure_apply x
  exact (measureReal_mono (Set.subset_univ s)).trans (hP.real_univ_le_one x)

/-- Composition of two sub-Markov kernels is sub-Markovian. -/
theorem IsSubMarkovKernel.comp {P Q : Kernel E E} (hP : IsSubMarkovKernel P)
    (hQ : IsSubMarkovKernel Q) : IsSubMarkovKernel (P ∘ₖ Q) := by
  intro x
  rw [Kernel.comp_apply' _ _ _ MeasurableSet.univ]
  calc
    ∫⁻ y, P y Set.univ ∂Q x ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂Q x :=
      lintegral_mono fun y ↦ hP y
    _ = Q x Set.univ := by simp
    _ ≤ 1 := hQ x

/-- Every natural power `P ^ n` of a sub-Markov kernel `P` is sub-Markovian. -/
theorem IsSubMarkovKernel.pow {P : Kernel E E} (hP : IsSubMarkovKernel P) (n : ℕ) :
    IsSubMarkovKernel (P ^ n) := by
  induction n with
  | zero =>
    intro x
    rw [pow_zero, Kernel.one_def, Kernel.id_apply, Measure.dirac_apply' x MeasurableSet.univ]
    simp
  | succ n ih =>
    rw [pow_add, pow_one]
    exact ih.comp hP

/-- The `n`-step sub-Markov transition operator `P_n f(x) = ∫ y, f y ∂(P ^ n) x` on real-valued
functions `f : E → ℝ` (Section 1, p. 2). -/
noncomputable def semigrpOp (P : Kernel E E) (n : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(P ^ n) x

/-- Definitional equality for `semigrpOp`. -/
theorem semigrpOp_def (P : Kernel E E) (n : ℕ) (f : E → ℝ) (x : E) :
    semigrpOp P n f x = ∫ y, f y ∂(P ^ n) x := by
  rfl

/-- At `n = 0`, `P_0 f(x) = f(x)` for measurable `f : E → ℝ`. -/
theorem semigrpOp_zero (P : Kernel E E) {f : E → ℝ} (hf : Measurable f) (x : E) :
    semigrpOp P 0 f x = f x := by
  rw [semigrpOp_def, pow_zero, Kernel.one_def, Kernel.id_apply,
    integral_dirac' f x hf.stronglyMeasurable]

/-- At `n = 1`, `P_1 f(x) = ∫ y, f y ∂P x`. -/
@[simp, grind =]
theorem semigrpOp_one (P : Kernel E E) (f : E → ℝ) (x : E) :
    semigrpOp P 1 f x = ∫ y, f y ∂P x := by
  simp [semigrpOp]

/-- The operator `P_n` applied to the zero function is zero. -/
@[simp, grind =]
theorem semigrpOp_zero_fun (P : Kernel E E) (n : ℕ) (x : E) :
    semigrpOp P n (fun _ ↦ (0 : ℝ)) x = 0 := by
  simp [semigrpOp]

/-- The operator `P_n` applied to the constant function `1` equals `((P ^ n) x).real Set.univ`. -/
@[simp, grind =]
theorem semigrpOp_const_one (P : Kernel E E) (n : ℕ) (x : E) :
    semigrpOp P n (fun _ ↦ (1 : ℝ)) x = ((P ^ n) x).real Set.univ := by
  simp [semigrpOp]

/-- The operator `P_n` applied to an indicator `s.indicator 1` of a measurable set `s` equals
`((P ^ n) x).real s`. -/
theorem semigrpOp_indicator_one (P : Kernel E E) (n : ℕ) {s : Set E} (hs : MeasurableSet s)
    (x : E) :
    semigrpOp P n (s.indicator (fun _ ↦ (1 : ℝ))) x = ((P ^ n) x).real s := by
  rw [semigrpOp, integral_indicator hs]
  simp

/-- Scalar multiplication law `P_n (c • f)(x) = c * P_n f(x)`. -/
theorem semigrpOp_const_mul (P : Kernel E E) (n : ℕ) (c : ℝ) (f : E → ℝ) (x : E) :
    semigrpOp P n (fun y ↦ c * f y) x = c * semigrpOp P n f x :=
  integral_const_mul c f

/-- Negation law `P_n (-f)(x) = -P_n f(x)`. -/
@[simp]
theorem semigrpOp_neg (P : Kernel E E) (n : ℕ) (f : E → ℝ) (x : E) :
    semigrpOp P n (fun y ↦ -f y) x = -semigrpOp P n f x :=
  integral_neg f

/-- Addition law `P_n (f + g)(x) = P_n f(x) + P_n g(x)` for integrable functions. -/
theorem semigrpOp_add {P : Kernel E E} {n : ℕ} {f g : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ n) x)) (hg : Integrable g ((P ^ n) x)) :
    semigrpOp P n (fun y ↦ f y + g y) x = semigrpOp P n f x + semigrpOp P n g x :=
  integral_add hf hg

/-- Subtraction law `P_n (f - g)(x) = P_n f(x) - P_n g(x)` for integrable functions. -/
theorem semigrpOp_sub {P : Kernel E E} {n : ℕ} {f g : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ n) x)) (hg : Integrable g ((P ^ n) x)) :
    semigrpOp P n (fun y ↦ f y - g y) x = semigrpOp P n f x - semigrpOp P n g x :=
  integral_sub hf hg

/-- Congruence for `semigrpOp` under `(P ^ n) x`-almost everywhere equality. -/
theorem semigrpOp_congr_ae {P : Kernel E E} {n : ℕ} {f g : E → ℝ} {x : E}
    (hfg : f =ᵐ[(P ^ n) x] g) :
    semigrpOp P n f x = semigrpOp P n g x :=
  integral_congr_ae hfg

/-- Nonnegativity of `P_n f(x)` when `0 ≤ f`. -/
theorem semigrpOp_nonneg {P : Kernel E E} (n : ℕ) {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (x : E) :
    0 ≤ semigrpOp P n f x :=
  integral_nonneg hf

/-- Monotonicity of `P_n` for integrable functions: if `f ≤ g` then `P_n f(x) ≤ P_n g(x)`. -/
theorem semigrpOp_mono {P : Kernel E E} {n : ℕ} {f g : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ n) x)) (hg : Integrable g ((P ^ n) x)) (hfg : ∀ y, f y ≤ g y) :
    semigrpOp P n f x ≤ semigrpOp P n g x :=
  integral_mono hf hg hfg

/-- Pointwise triangle inequality `|P_n f(x)| ≤ P_n (|f|)(x)`. -/
theorem abs_semigrpOp_le (P : Kernel E E) (n : ℕ) (f : E → ℝ) (x : E) :
    |semigrpOp P n f x| ≤ semigrpOp P n (fun y ↦ |f y|) x := by
  simpa [semigrpOp] using norm_integral_le_integral_norm f

/-- For a sub-Markov kernel `P`, `0 ≤ P_n 1_E(x) ≤ 1`. -/
theorem IsSubMarkovKernel.semigrpOp_const_one_le_one {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (n : ℕ) (x : E) : semigrpOp P n (fun _ ↦ (1 : ℝ)) x ≤ 1 := by
  rw [semigrpOp_const_one]
  exact (hP.pow n).real_univ_le_one x

/-- Every bounded measurable function is integrable with respect to `(P ^ n) x` for a sub-Markov
kernel `P`. -/
theorem IsSubMarkovKernel.integrable_of_bdd {P : Kernel E E} (hP : IsSubMarkovKernel P) (n : ℕ)
    (x : E) {f : E → ℝ} (hf_meas : Measurable f) {M : ℝ} (hf_bdd : ∀ y, |f y| ≤ M) :
    Integrable f ((P ^ n) x) := by
  have : IsFiniteMeasure ((P ^ n) x) := (hP.pow n).isFiniteMeasure_apply x
  exact Integrable.of_bound hf_meas.aestronglyMeasurable M (Eventually.of_forall hf_bdd)

/-- **Measurability of `semigrpOp P n f`** whenever `f` is measurable. -/
theorem measurable_semigrpOp (P : Kernel E E) (n : ℕ) {f : E → ℝ}
    (hf : Measurable f) : Measurable (semigrpOp P n f) :=
  (hf.stronglyMeasurable.integral_kernel (κ := P ^ n)).measurable

/-- **Semigroup composition law** `P_{m + n} f(x) = P_m (P_n f)(x)` for a kernel `P` and a function
`f` integrable under `(P ^ (m + n)) x`. -/
theorem semigrpOp_add_steps {P : Kernel E E} (m n : ℕ) {f : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ (m + n)) x)) :
    semigrpOp P (m + n) f x = semigrpOp P m (semigrpOp P n f) x := by
  have hpow : (P ^ (m + n) : Kernel E E) = (P ^ n) ∘ₖ (P ^ m) := by
    rw [Nat.add_comm m n, pow_add]
    rfl
  have hf' : Integrable f (((P ^ n) ∘ₖ (P ^ m)) x) := hpow ▸ hf
  simpa only [semigrpOp, hpow] using Kernel.integral_comp (η := P ^ n) (κ := P ^ m) (a := x) hf'

/-- When `f` is integrable under `(P ^ (m + n)) x`, `P_n f` is integrable under `(P ^ m) x`. -/
theorem integrable_semigrpOp_of_add {P : Kernel E E} (m n : ℕ) {f : E → ℝ} {x : E}
    (hf : Integrable f ((P ^ (m + n)) x)) :
    Integrable (semigrpOp P n f) ((P ^ m) x) := by
  have hpow : (P ^ (m + n) : Kernel E E) = (P ^ n) ∘ₖ (P ^ m) := by
    rw [Nat.add_comm m n, pow_add]
    rfl
  have hf' : Integrable f (((P ^ n) ∘ₖ (P ^ m)) x) := hpow ▸ hf
  exact hf'.integral_comp

/-- The left-action `\mu P_n = \mu.bind ⇑(P ^ n)` of the `n`-step sub-Markov kernel on a measure
`\mu : Measure E` (Section 1, p. 2). -/
noncomputable def measureAct (P : Kernel E E) (n : ℕ) (μ : Measure E) : Measure E :=
  μ.bind ⇑(P ^ n)

/-- Definitional equality for `measureAct`. -/
theorem measureAct_def (P : Kernel E E) (n : ℕ) (μ : Measure E) :
    measureAct P n μ = μ.bind ⇑(P ^ n) := by
  rfl

/-- Equivalent kernel-composition formulation of `measureAct`. -/
theorem measureAct_eq_comp (P : Kernel E E) (n : ℕ) (μ : Measure E) :
    measureAct P n μ = ⇑(P ^ n) ∘ₘ μ := by
  rfl

/-- At `n = 0`, `\mu P_0 = \mu`. -/
@[simp, grind =]
theorem measureAct_zero (P : Kernel E E) (μ : Measure E) :
    measureAct P 0 μ = μ := by
  rw [measureAct_eq_comp, pow_zero, Kernel.one_def, Measure.id_comp]

/-- Semigroup law for the left-action on measures: `(\mu P_m) P_n = \mu P_{m + n}`. -/
theorem measureAct_add (P : Kernel E E) (m n : ℕ) (μ : Measure E) :
    measureAct P n (measureAct P m μ) = measureAct P (m + n) μ := by
  have hpow : (P ^ (m + n) : Kernel E E) = (P ^ n) ∘ₖ (P ^ m) := by
    rw [Nat.add_comm m n, pow_add]
    rfl
  rw [measureAct_eq_comp, measureAct_eq_comp, measureAct_eq_comp, hpow, Measure.comp_assoc]

/-- Evaluation of `measureAct P n μ` on a measurable set `s`. -/
theorem measureAct_apply (P : Kernel E E) (n : ℕ) (μ : Measure E) {s : Set E}
    (hs : MeasurableSet s) :
    measureAct P n μ s = ∫⁻ x, (P ^ n) x s ∂μ :=
  Measure.bind_apply hs (P ^ n).measurable.aemeasurable

/-- Left-action of `P_n` distributes over measure addition. -/
theorem measureAct_add_measure (P : Kernel E E) (n : ℕ) (μ ν : Measure E) :
    measureAct P n (μ + ν) = measureAct P n μ + measureAct P n ν := by
  ext s hs
  rw [measureAct_apply P n (μ + ν) hs, add_apply, measureAct_apply P n μ hs,
    measureAct_apply P n ν hs, lintegral_add_measure]

/-- Left-action of `P_n` commutes with scalar multiplication of measures. -/
theorem measureAct_smul (P : Kernel E E) (n : ℕ) (c : ℝ≥0∞) (μ : Measure E) :
    measureAct P n (c • μ) = c • measureAct P n μ := by
  rw [measureAct_eq_comp, measureAct_eq_comp, Measure.comp_smul]

/-- The measure-function pairing `\mu P_n f = \int_E P_n f(x) \, \mu(dx)` (Section 1, p. 2). -/
noncomputable def measureSemigrpPair (P : Kernel E E) (n : ℕ) (μ : Measure E) (f : E → ℝ) : ℝ :=
  ∫ x, semigrpOp P n f x ∂μ

/-- Definitional equality for `measureSemigrpPair`. -/
theorem measureSemigrpPair_def (P : Kernel E E) (n : ℕ) (μ : Measure E) (f : E → ℝ) :
    measureSemigrpPair P n μ f = ∫ x, semigrpOp P n f x ∂μ := by
  rfl

/-- At `n = 0`, `\mu P_0 f = \int_E f(x) \, \mu(dx)` for measurable `f : E → ℝ`. -/
theorem measureSemigrpPair_zero (P : Kernel E E) (μ : Measure E) {f : E → ℝ} (hf : Measurable f) :
    measureSemigrpPair P 0 μ f = ∫ x, f x ∂μ := by
  simp_rw [measureSemigrpPair_def, semigrpOp_zero P hf]

/-- Scalar multiplication in the measure argument of `measureSemigrpPair`. -/
theorem measureSemigrpPair_smul_measure (P : Kernel E E) (n : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (μ : Measure E) (f : E → ℝ) :
    measureSemigrpPair P n (ENNReal.ofReal c • μ) f = c * measureSemigrpPair P n μ f := by
  rw [measureSemigrpPair_def, measureSemigrpPair_def, integral_smul_measure,
    ENNReal.toReal_ofReal hc, smul_eq_mul]

/-- When `f` is integrable with respect to `\mu P_n = \mu.bind ⇑(P ^ n)`, `\mu P_n f` equals the
integral `\int y, f(y) \, d(\mu P_n)(y)`. -/
theorem measureSemigrpPair_eq_integral_measureAct {P : Kernel E E} (n : ℕ) (μ : Measure E)
    {f : E → ℝ} (hf : Integrable f (measureAct P n μ)) :
    measureSemigrpPair P n μ f = ∫ y, f y ∂measureAct P n μ := by
  rw [measureSemigrpPair_def, measureAct_def]
  exact (Measure.integral_bind (P ^ n).measurable.aemeasurable hf).symm

/-- For any sub-Markov kernel `P`, measure `\mu`, and measurable set `s`, `\mu P_n 1_s` equals
`(measureAct P n μ).real s`. -/
theorem IsSubMarkovKernel.measureSemigrpPair_indicator_one {P : Kernel E E}
    (hP : IsSubMarkovKernel P) (n : ℕ) (μ : Measure E) {s : Set E} (hs : MeasurableSet s) :
    measureSemigrpPair P n μ (s.indicator (fun _ ↦ (1 : ℝ))) = (measureAct P n μ).real s := by
  rw [measureSemigrpPair_def, measureAct_def]
  have hcongr : (fun x ↦ semigrpOp P n (s.indicator (fun _ ↦ (1 : ℝ))) x) =
      fun x ↦ ((P ^ n) x).real s := by
    ext x
    exact semigrpOp_indicator_one P n hs x
  rw [hcongr]
  have hfin : ∀ᵐ x ∂μ, (P ^ n) x s ≠ ⊤ :=
    Eventually.of_forall fun x ↦
      (((measure_mono (Set.subset_univ s)).trans ((hP.pow n) x)).trans_lt
        ENNReal.one_lt_top).ne
  exact (Measure.bind_apply_real (P ^ n).measurable.aemeasurable hs hfin).symm

/-- For any sub-Markov kernel `P` and measure `\mu`,
`\mu P_n 1_E = (measureAct P n μ).real Set.univ`. -/
theorem IsSubMarkovKernel.measureSemigrpPair_const_one {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (n : ℕ) (μ : Measure E) :
    measureSemigrpPair P n μ (fun _ ↦ (1 : ℝ)) = (measureAct P n μ).real Set.univ := by
  simpa using hP.measureSemigrpPair_indicator_one n μ MeasurableSet.univ

/-- The `t`-step sub-Markov semigroup operator `Q_k f(x) = P_{k t} f(x)` (Section 2, p. 3). -/
noncomputable def qStepOp (P : Kernel E E) (t k : ℕ) (f : E → ℝ) (x : E) : ℝ :=
  semigrpOp P (k * t) f x

/-- Definitional equality for `qStepOp`. -/
theorem qStepOp_def (P : Kernel E E) (t k : ℕ) (f : E → ℝ) (x : E) :
    qStepOp P t k f x = semigrpOp P (k * t) f x := by
  rfl

/-- At `k = 0`, `Q_0 f(x) = f(x)` for measurable `f : E → ℝ`. -/
theorem qStepOp_zero (P : Kernel E E) (t : ℕ) {f : E → ℝ} (hf : Measurable f) (x : E) :
    qStepOp P t 0 f x = f x := by
  rw [qStepOp_def, Nat.zero_mul, semigrpOp_zero P hf x]

/-- At `k = 1`, `Q_1 f(x) = P_t f(x)`. -/
@[simp, grind =]
theorem qStepOp_one (P : Kernel E E) (t : ℕ) (f : E → ℝ) (x : E) :
    qStepOp P t 1 f x = semigrpOp P t f x := by
  simp [qStepOp]

/-! ### Part 2: Canonical Absorbed Markov Chain on `E ∪ {∂} = Option E` -/

/-- Canonical probability extension of a sub-probability measure `μ : Measure E` to
`Option E = E ∪ {∂}` (where `none` represents the absorbing cemetery state `∂ ∉ E`):
`extMeasure μ = μ.map some + (1 - μ Set.univ) • Measure.dirac none`. -/
noncomputable def extMeasure (μ : Measure E) : Measure (Option E) :=
  μ.map Option.some + (1 - μ Set.univ) • Measure.dirac none

/-- Definitional equality for `extMeasure`. -/
theorem extMeasure_def (μ : Measure E) :
    extMeasure μ = μ.map Option.some + (1 - μ Set.univ) • Measure.dirac none := by
  rfl

/-- When `μ Set.univ ≤ 1`, `extMeasure μ` is a probability measure on `Option E`. -/
theorem isProbabilityMeasure_extMeasure {μ : Measure E} (hμ : μ Set.univ ≤ 1) :
    IsProbabilityMeasure (extMeasure μ) := by
  constructor
  rw [extMeasure_def, add_apply, smul_apply,
    Measure.map_apply Option.measurable_some MeasurableSet.univ,
    Measure.dirac_apply' none MeasurableSet.univ]
  simp only [Set.preimage_univ, Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul,
    mul_one]
  exact add_tsub_cancel_of_le hμ

/-- Integrating a function `g : Option E → ℝ` that vanishes at `none` against `extMeasure μ`
reduces to integrating `x ↦ g (some x)` against `μ`. -/
theorem integral_extMeasure_of_none_eq_zero (μ : Measure E) {g : Option E → ℝ}
    (hg_meas : Measurable g) (hg0 : g none = 0) :
    ∫ z, g z ∂extMeasure μ = ∫ x, g (some x) ∂μ := by
  have hcongr : g =ᵐ[(1 - μ Set.univ) • Measure.dirac none] fun _ ↦ (0 : ℝ) := by
    change ∀ᵐ a ∂((1 - μ Set.univ) • Measure.dirac none), g a = 0
    rw [ae_iff]
    have hsub : {a : Option E | ¬g a = 0} ⊆ ({none} : Set (Option E))ᶜ := by
      intro a ha hnone
      rw [Set.mem_singleton_iff.mp hnone] at ha
      exact ha hg0
    refine measure_mono_null hsub ?_
    rw [smul_apply, Measure.dirac_apply' none Option.measurableSet_none.compl]
    simp
  by_cases hInt : Integrable (fun x ↦ g (some x)) μ
  · have hInt1 : Integrable g (μ.map Option.some) :=
      (integrable_map_measure hg_meas.aestronglyMeasurable
        Option.measurable_some.aemeasurable).mpr hInt
    have hInt2 : Integrable g ((1 - μ Set.univ) • Measure.dirac none) :=
      (integrable_zero _ _ _).congr hcongr.symm
    rw [extMeasure_def, integral_add_measure hInt1 hInt2,
      integral_map Option.measurable_some.aemeasurable hg_meas.aestronglyMeasurable,
      integral_congr_ae hcongr, integral_zero, add_zero]
  · have hNotInt : ¬ Integrable g (extMeasure μ) := by
      intro h
      rw [extMeasure_def] at h
      exact hInt ((integrable_map_measure hg_meas.aestronglyMeasurable
        Option.measurable_some.aemeasurable).mp h.left_of_add_measure)
    rw [integral_undef hNotInt, integral_undef hInt]

/-- The canonical Markov transition kernel on `Option E = E ∪ {∂}` associated to a sub-Markov
kernel `P : Kernel E E`, with `none` (`∂`) as an absorbing state. -/
noncomputable def extKernel (P : Kernel E E) : Kernel (Option E) (Option E) where
  toFun
    | some x => extMeasure (P x)
    | none => Measure.dirac none
  measurable' := by
    rw [Measure.measurable_measure]
    intro s hs
    rw [Option.measurable_iff]
    have hm1 : Measurable fun x : E ↦ (P x).map Option.some s := by
      simp_rw [Measure.map_apply Option.measurable_some hs]
      exact P.measurable_coe (Option.measurable_some hs)
    have hm2 : Measurable fun x : E ↦ (1 - P x Set.univ) * Measure.dirac none s :=
      (measurable_const.sub (P.measurable_coe MeasurableSet.univ)).mul measurable_const
    have hadd : Measurable fun x : E ↦
        (P x).map Option.some s + (1 - P x Set.univ) * Measure.dirac none s :=
      hm1.add hm2
    simpa [extMeasure_def] using hadd

/-- Evaluation of `extKernel P` at `some x : Option E`. -/
@[simp, grind =]
theorem extKernel_apply_some (P : Kernel E E) (x : E) :
    extKernel P (some x) = extMeasure (P x) := by
  rfl

/-- Evaluation of `extKernel P` at the absorbing cemetery state `none` (`∂`). -/
@[simp, grind =]
theorem extKernel_apply_none (P : Kernel E E) :
    extKernel P none = Measure.dirac none := by
  rfl

/-- When `P` is sub-Markovian, `extKernel P` is a genuine Markov kernel on `Option E`. -/
theorem IsSubMarkovKernel.isMarkovKernel_extKernel {P : Kernel E E} (hP : IsSubMarkovKernel P) :
    IsMarkovKernel (extKernel P) := by
  constructor
  intro z
  cases z with
  | none =>
    rw [extKernel_apply_none]
    exact Measure.dirac.isProbabilityMeasure
  | some x =>
    rw [extKernel_apply_some]
    exact isProbabilityMeasure_extMeasure (hP x)

/-- Canonical trajectory space `Ω = ℕ → Option E` for an absorbed Markov chain in `E ∪ {∂}`. -/
abbrev PathSpace (E : Type*) : Type _ :=
  ℕ → Option E

/-- Coordinate process `X_n(ω) = ω n` on `PathSpace E`. -/
def coordX (n : ℕ) (ω : PathSpace E) : Option E :=
  ω n

omit [MeasurableSpace E] in
/-- Definitional equality for `coordX`. -/
@[simp, grind =]
theorem coordX_apply (n : ℕ) (ω : PathSpace E) :
    coordX n ω = ω n := by
  rfl

/-- The absorption time `τ_∂(ω) = inf {t ∈ ℕ : X_t(ω) = ∂}` valued in `ℕ∞` (Section 1, p. 2). -/
noncomputable def tauPartial (ω : PathSpace E) : ℕ∞ :=
  ⨅ t ∈ {k : ℕ | ω k = none}, (t : ℕ∞)

omit [MeasurableSpace E] in
/-- Definitional equality for `tauPartial`. -/
theorem tauPartial_def (ω : PathSpace E) :
    tauPartial ω = ⨅ t ∈ {k : ℕ | ω k = none}, (t : ℕ∞) := by
  rfl

omit [MeasurableSpace E] in
private theorem nat_cast_lt_enat_iff (n : ℕ) (z : ℕ∞) :
    (n : ℕ∞) < z ↔ ((n + 1 : ℕ) : ℕ∞) ≤ z := by
  cases z with
  | top =>
    simp
  | coe m =>
    exact (WithTop.coe_lt_coe.trans Nat.lt_iff_add_one_le).trans WithTop.coe_le_coe.symm

omit [MeasurableSpace E] in
/-- A trajectory `ω` has not yet hit `∂ = none` at time `n` (`n < τ_∂(ω)`) if and only if
`ω k ≠ none` for all `k ≤ n`. -/
@[simp, grind =]
theorem lt_tauPartial_iff (ω : PathSpace E) (n : ℕ) :
    (n : ℕ∞) < tauPartial ω ↔ ∀ k ≤ n, ω k ≠ none := by
  rw [tauPartial_def, nat_cast_lt_enat_iff, le_iInf₂_iff]
  constructor
  · intro h k hkn hnone
    have hle : n + 1 ≤ k := WithTop.coe_le_coe.mp (h k hnone)
    omega
  · intro h k hnone
    have hne : ¬ k ≤ n := fun hkn ↦ h k hkn hnone
    exact WithTop.coe_le_coe.mpr (by omega)

omit [MeasurableSpace E] in
/-- A trajectory `ω` satisfies `(n : ℕ∞) ≤ tauPartial ω` if and only if `ω k ≠ none` for all
`k < n`. -/
theorem le_tauPartial_iff (ω : PathSpace E) (n : ℕ) :
    (n : ℕ∞) ≤ tauPartial ω ↔ ∀ k < n, ω k ≠ none := by
  rw [tauPartial_def, le_iInf₂_iff]
  constructor
  · intro h k hkn hnone
    have hle : n ≤ k := WithTop.coe_le_coe.mp (h k hnone)
    omega
  · intro h k hnone
    have hne : ¬ k < n := fun hkn ↦ h k hkn hnone
    exact WithTop.coe_le_coe.mpr (by omega)

/-- The event `{ω | (n : ℕ∞) < tauPartial ω}` is measurable with respect to `Filtration.piLE n`. -/
theorem measurableSet_lt_tauPartial_piLE (n : ℕ) :
    MeasurableSet[Filtration.piLE (X := fun _ : ℕ ↦ Option E) n]
      {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} := by
  have hEq : {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} =
      ⋂ k : Fin (n + 1), {ω : PathSpace E | ω k.1 ≠ none} := by
    ext ω
    simp only [mem_ofPred_eq, lt_tauPartial_iff, Set.mem_iInter, Fin.forall_iff, Nat.lt_succ_iff]
  rw [hEq]
  refine MeasurableSet.iInter fun k ↦ ?_
  have hadapt : @Measurable (PathSpace E) (Option E) (Filtration.piLE k.1) _ (fun ω ↦ ω k.1) :=
    Filtration.adapted_piLE (X := fun _ : ℕ ↦ Option E) k.1
  have hmono : Filtration.piLE (X := fun _ : ℕ ↦ Option E) k.1 ≤
      Filtration.piLE (X := fun _ : ℕ ↦ Option E) n :=
    (Filtration.piLE (X := fun _ : ℕ ↦ Option E)).mono (Nat.lt_succ_iff.mp k.2)
  exact hmono _ (hadapt Option.measurableSet_none.compl)

/-- The event `{ω | (n : ℕ∞) < tauPartial ω}` is measurable in `PathSpace E`. -/
theorem measurableSet_lt_tauPartial (n : ℕ) :
    MeasurableSet {ω : PathSpace E | (n : ℕ∞) < tauPartial ω} :=
  Filtration.piLE.le n _ (measurableSet_lt_tauPartial_piLE n)

/-- The canonical path law `\mathbb{P}_x` of the absorbed Markov chain starting at
`x ∈ E ∪ {∂} = Option E` (Section 1, p. 2). -/
noncomputable def probX (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : Option E) :
    Measure (PathSpace E) :=
  @markovChainLaw (Option E) _ (Measure.dirac x) (extKernel P) hP.isMarkovKernel_extKernel

/-- Definitional equality for `probX`. -/
theorem probX_def (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : Option E) :
    probX P hP x =
      @markovChainLaw (Option E) _ (Measure.dirac x) (extKernel P)
        hP.isMarkovKernel_extKernel := by
  rfl

/-- The canonical path law `\mathbb{P}_μ` of the absorbed Markov chain with initial measure
`μ : Measure E` (Section 1, p. 2). -/
noncomputable def probMeasure (P : Kernel E E) (hP : IsSubMarkovKernel P) (μ : Measure E) :
    Measure (PathSpace E) :=
  @markovChainLaw (Option E) _ (μ.map Option.some) (extKernel P) hP.isMarkovKernel_extKernel

/-- Definitional equality for `probMeasure`. -/
theorem probMeasure_def (P : Kernel E E) (hP : IsSubMarkovKernel P) (μ : Measure E) :
    probMeasure P hP μ =
      @markovChainLaw (Option E) _ (μ.map Option.some) (extKernel P)
        hP.isMarkovKernel_extKernel := by
  rfl

/-- At a Dirac measure `μ = Measure.dirac x`, `probMeasure P hP (Measure.dirac x)` coincides with
`probX P hP (some x)`. -/
@[simp, grind =]
theorem probMeasure_dirac (P : Kernel E E) (hP : IsSubMarkovKernel P) (x : E) :
    probMeasure P hP (Measure.dirac x) = probX P hP (some x) := by
  rw [probMeasure_def, probX_def, Measure.map_dirac' Option.measurable_some x]

/-! ### Part 3: Periodic Partition, QSDs, and Aperiodic `Q`-Assumption -/

/-- Standing `t`-periodicity assumption `\eqref{eq:periodic}` (Section 2, p. 3): `P` is a sub-Markov
kernel on `E`, `t ≥ 1`, `A : Fin t → Set E` is a pairwise disjoint measurable partition of `E`, and
for every `x ∈ A i`, `P x` is concentrated on `A ((i + 1) % t)`. -/
structure IsPeriodicSubMarkov (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) : Prop where
  /-- `P` is a sub-Markov kernel on `E`. -/
  subMarkov : IsSubMarkovKernel P
  /-- The period `t` is positive (`t ≥ 1`). -/
  period_pos : 0 < t
  /-- Every cyclic class `A i` is a measurable subset of `E`. -/
  measurableSet_part : ∀ i : Fin t, MeasurableSet (A i)
  /-- The cyclic classes `A 0, ..., A (t - 1)` are pairwise disjoint. -/
  pairwise_disjoint : Pairwise (fun i j : Fin t ↦ Disjoint (A i) (A j))
  /-- The cyclic classes `A 0, ..., A (t - 1)` cover `E`. -/
  iUnion_eq_univ : (⋃ i : Fin t, A i) = Set.univ
  /-- Cyclic one-step transition rule `\eqref{eq:periodic}`. -/
  step_periodic : ∀ (i j : Fin t), ∀ x ∈ A i,
    P x (A j) = if j.1 = (i.1 + 1) % t then P x Set.univ else 0

/-- Given `hP : IsPeriodicSubMarkov P t A` and `m : ℕ`, the cyclic index `⟨m % t, _⟩ : Fin t`. -/
@[expose]
def cyclicIndex {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (m : ℕ) : Fin t :=
  ⟨m % t, Nat.mod_lt m hP.period_pos⟩

/-- The value of `cyclicIndex hP m` is `m % t`. -/
@[simp, grind =]
theorem val_cyclicIndex {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (m : ℕ) :
    (cyclicIndex hP m).1 = m % t := by
  rfl

/-- For `i : Fin t`, `cyclicIndex hP i.1 = i`. -/
@[simp, grind =]
theorem cyclicIndex_coe {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    (hP : IsPeriodicSubMarkov P t A) (i : Fin t) :
    cyclicIndex hP i.1 = i := by
  ext
  exact Nat.mod_eq_of_lt i.2

/-- A probability measure `ν : Measure E` is a **quasi-stationary distribution (QSD)** for `P`
with absorption rate `θ > 0` if `\nu P_n = θ^n \nu` for all `n ∈ ℕ` (Section 1, p. 2). -/
structure IsQSD (P : Kernel E E) (ν : Measure E) (θ : ℝ) : Prop where
  /-- `ν` is a probability measure on `E`. -/
  isProb : IsProbabilityMeasure ν
  /-- The absorption rate `θ` is strictly positive. -/
  rate_pos : 0 < θ
  /-- Eigenmeasure evolution `\nu P_n = θ^n \nu` for all `n ∈ ℕ`. -/
  measureAct_eq : ∀ n : ℕ, measureAct P n ν = ENNReal.ofReal (θ ^ n) • ν

/-- A probability measure `ν : Measure E` supported on `A_0` (extended by `0` to `E \ A_0`) is a
**quasi-stationary distribution (QSD) for `(Q_k)_{k ∈ ℕ} = (P_{k t})_{k ∈ ℕ}` on `A_0`** with
absorption rate `θ > 0` if `ν(E \ A_0) = 0` and `\nu Q_k = θ^k \nu` for all `k ∈ ℕ`
(Section 2, Proposition 2.1, p. 3). -/
structure IsQSDOnA0 (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (ν : Measure E) (θ : ℝ) :
    Prop where
  /-- The period `t` is positive. -/
  period_pos : 0 < t
  /-- `ν` is a probability measure on `E`. -/
  isProb : IsProbabilityMeasure ν
  /-- `ν` is concentrated on `A_0` (extended by `0` to `E \ A_0`). -/
  support_A0 : ν (A ⟨0, period_pos⟩)ᶜ = 0
  /-- The absorption rate `θ` for `Q` is strictly positive. -/
  rate_pos : 0 < θ
  /-- Eigenmeasure evolution `\nu Q_k = \nu P_{k t} = θ^k \nu` for all `k ∈ ℕ`. -/
  measureAct_mul_eq : ∀ k : ℕ, measureAct P (k * t) ν = ENNReal.ofReal (θ ^ k) • ν

/-- The function space `\mathcal{B}_V` of measurable functions `f : E → ℝ` integrable along the
iterates of `P` and satisfying `|P_i(f 1_{A_i})(x)| ≤ V(x)` for all `i ∈ {0, ..., t - 1}` and all
`x ∈ A_0` (Section 3, p. 4). -/
def memBV (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ) (f : E → ℝ) : Prop :=
  ∃ ht : 0 < t,
    Measurable f ∧
    (∀ m : ℕ, ∀ x : E, Integrable f ((P ^ m) x)) ∧
    ∀ i : Fin t, ∀ x ∈ A ⟨0, ht⟩,
      |semigrpOp P i.1 ((A i).indicator f) x| ≤ V x

/-- Definitional equality for `memBV`. -/
theorem memBV_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ) (f : E → ℝ) :
    memBV P t A V f =
      (∃ ht : 0 < t,
        Measurable f ∧
        (∀ m : ℕ, ∀ x : E, Integrable f ((P ^ m) x)) ∧
        ∀ i : Fin t, ∀ x ∈ A ⟨0, ht⟩,
          |semigrpOp P i.1 ((A i).indicator f) x| ≤ V x) := by
  rfl

/-- Unfolding equivalence for `memBV`. -/
@[simp, grind =]
theorem memBV_iff (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ) (f : E → ℝ) :
    memBV P t A V f ↔
      ∃ ht : 0 < t,
        Measurable f ∧
        (∀ m : ℕ, ∀ x : E, Integrable f ((P ^ m) x)) ∧
        ∀ i : Fin t, ∀ x ∈ A ⟨0, ht⟩,
          |semigrpOp P i.1 ((A i).indicator f) x| ≤ V x := by
  rfl

/-- Standing assumption `\eqref{eq:lemme-note}` on the `t`-step semigroup `Q_k = P_{k t}` on `A_0`
(Section 2, p. 4). -/
structure HasAperiodicQEstimate (P : Kernel E E) (t : ℕ) (A : Fin t → Set E)
    (V η : E → ℝ) (ν : Measure E) (θ₀ C_Q α etaRatioBound : ℝ) : Prop where
  /-- `P` is a `t`-periodic sub-Markov kernel with cyclic partition `A`. -/
  periodic : IsPeriodicSubMarkov P t A
  /-- `V` is measurable on `E`. -/
  measurable_V : Measurable V
  /-- `V(x) ≥ 1` for all `x ∈ A_0`. -/
  one_le_V : ∀ x ∈ A ⟨0, periodic.period_pos⟩, 1 ≤ V x
  /-- `V` is extended by `0` outside `A_0`. -/
  V_eq_zero_outside : ∀ x ∉ A ⟨0, periodic.period_pos⟩, V x = 0
  /-- `V` is integrable under every multi-step kernel measure `(P ^ m) x`. -/
  integrable_V_pow : ∀ m : ℕ, ∀ x : E, Integrable V ((P ^ m) x)
  /-- `0 < θ₀`. -/
  theta0_pos : 0 < θ₀
  /-- `θ₀ ≤ 1`. -/
  theta0_le_one : θ₀ ≤ 1
  /-- `0 ≤ C_Q`. -/
  C_Q_nonneg : 0 ≤ C_Q
  /-- `0 < α`. -/
  alpha_pos : 0 < α
  /-- `α < 1`. -/
  alpha_lt_one : α < 1
  /-- `η` is measurable on `E`. -/
  measurable_eta : Measurable η
  /-- `η` is nonnegative on `E`. -/
  eta_nonneg : ∀ x : E, 0 ≤ η x
  /-- `η` is extended by `0` outside `A_0`. -/
  eta_eq_zero_outside : ∀ x ∉ A ⟨0, periodic.period_pos⟩, η x = 0
  /-- `η` is not identically zero on `A_0`. -/
  exists_eta_pos : ∃ x ∈ A ⟨0, periodic.period_pos⟩, 0 < η x
  /-- `0 ≤ etaRatioBound` (representing `‖η / V‖_∞` on `A_0`). -/
  etaRatioBound_nonneg : 0 ≤ etaRatioBound
  /-- `η(x) ≤ etaRatioBound * V(x)` for all `x ∈ A_0` (`η / V` is bounded by `etaRatioBound`). -/
  eta_le_mul_V : ∀ x ∈ A ⟨0, periodic.period_pos⟩, η x ≤ etaRatioBound * V x
  /-- `ν` is a probability measure on `E`. -/
  isProb_nu : IsProbabilityMeasure ν
  /-- `ν` is supported on `A_0` (extended by `0` to `E \ A_0`). -/
  nu_support_A0 : ν (A ⟨0, periodic.period_pos⟩)ᶜ = 0
  /-- `ν(V) < +∞`. -/
  integrable_V_nu : Integrable V ν
  /-- `ν(η) > 0`. -/
  nu_eta_pos : 0 < ∫ x, η x ∂ν
  /-- Exponential convergence estimate `\eqref{eq:lemme-note}` for `Q_k = P_{k t}` on `A_0`. -/
  q_estimate : ∀ (f : E → ℝ), Measurable f →
    (∀ x ∈ A ⟨0, periodic.period_pos⟩, |f x| ≤ V x) →
    ∀ (k : ℕ), ∀ x ∈ A ⟨0, periodic.period_pos⟩,
      |(θ₀ ^ (k * t))⁻¹ * qStepOp P t k f x - η x * ∫ y, f y ∂ν| ≤ C_Q * α ^ k * V x

/-- The constant `C'_Q = C_Q * θ₀^{-2t} * (‖η / V‖_∞ * ν(V) + C_Q * α)^2` from Theorem 3.1. -/
noncomputable def cPrimeQ (t : ℕ) (V : E → ℝ) (ν : Measure E)
    (θ₀ C_Q α etaRatioBound : ℝ) : ℝ :=
  C_Q * (θ₀ ^ (2 * t))⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) ^ 2

/-- Definitional equality for `cPrimeQ`. -/
theorem cPrimeQ_def (t : ℕ) (V : E → ℝ) (ν : Measure E) (θ₀ C_Q α etaRatioBound : ℝ) :
    cPrimeQ t V ν θ₀ C_Q α etaRatioBound =
      C_Q * (θ₀ ^ (2 * t))⁻¹ * (etaRatioBound * (∫ y, V y ∂ν) + C_Q * α) ^ 2 := by
  rfl

/-- The rescaled function `\eta_k(x) = \theta_0^{-k} P_k \eta(x)` for `k ∈ ℕ` (Section 5, p. 8). -/
noncomputable def etaStep (P : Kernel E E) (θ₀ : ℝ) (η : E → ℝ) (k : ℕ) (x : E) : ℝ :=
  (θ₀ ^ k)⁻¹ * semigrpOp P k η x

/-- Definitional equality for `etaStep`. -/
theorem etaStep_def (P : Kernel E E) (θ₀ : ℝ) (η : E → ℝ) (k : ℕ) (x : E) :
    etaStep P θ₀ η k x = (θ₀ ^ k)⁻¹ * semigrpOp P k η x := by
  rfl

/-- At `k = 0`, `\eta_0(x) = \eta(x)` for measurable `\eta : E → ℝ`. -/
theorem etaStep_zero (P : Kernel E E) (θ₀ : ℝ) {η : E → ℝ} (hη : Measurable η) (x : E) :
    etaStep P θ₀ η 0 x = η x := by
  rw [etaStep_def, pow_zero, inv_one, one_mul, semigrpOp_zero P hη x]

/-- The positive survival locus `E' = \bigcup_{i = 0}^{t - 1} \{x ∈ A_i : P_{t - i} \eta(x) > 0\}`
for the `Q`-process (Section 5, p. 7, line 681). -/
def posEtaSet (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (η : E → ℝ) : Set E :=
  ⋃ i : Fin t, {x ∈ A i | 0 < semigrpOp P (t - i.1) η x}

/-- Definitional equality for `posEtaSet`. -/
theorem posEtaSet_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (η : E → ℝ) :
    posEtaSet P t A η = ⋃ i : Fin t, {x ∈ A i | 0 < semigrpOp P (t - i.1) η x} := by
  rfl

/-- Membership in `posEtaSet P t A η`. -/
@[simp, grind =]
theorem mem_posEtaSet_iff (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (η : E → ℝ) (x : E) :
    x ∈ posEtaSet P t A η ↔ ∃ i : Fin t, x ∈ A i ∧ 0 < semigrpOp P (t - i.1) η x := by
  simp [posEtaSet]

/-- The `i`-th periodic component measure
`\pi_i = \theta_0^{-t} (\nu P_i).withDensity(P_{t - i} \eta)` (Sections 5–6). -/
noncomputable def periodicComponentMeasure (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) (i : ℕ) : Measure E :=
  ENNReal.ofReal (θ₀ ^ t)⁻¹ •
    (measureAct P i ν).withDensity (fun x ↦ ENNReal.ofReal (semigrpOp P (t - i) η x))

/-- Definitional equality for `periodicComponentMeasure`. -/
theorem periodicComponentMeasure_def (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) (i : ℕ) :
    periodicComponentMeasure P t θ₀ ν η i =
      ENNReal.ofReal (θ₀ ^ t)⁻¹ •
        (measureAct P i ν).withDensity (fun x ↦ ENNReal.ofReal (semigrpOp P (t - i) η x)) := by
  rfl

/-- The quasi-ergodic distribution `\nu_{\text{QE}} = \frac{\theta_0^{-t}}{t} \sum_{k = 0}^{t - 1}
\nu P_k(\cdot \, P_{t - k} \eta)` (Section 6, Remark 5, p. 9, line 827). -/
noncomputable def quasiErgodicMeasure (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) : Measure E :=
  ENNReal.ofReal (t : ℝ)⁻¹ • ∑ k ∈ Finset.range t, periodicComponentMeasure P t θ₀ ν η k

/-- Definitional equality for `quasiErgodicMeasure`. -/
theorem quasiErgodicMeasure_def (P : Kernel E E) (t : ℕ) (θ₀ : ℝ) (ν : Measure E)
    (η : E → ℝ) :
    quasiErgodicMeasure P t θ₀ ν η =
      ENNReal.ofReal (t : ℝ)⁻¹ • ∑ k ∈ Finset.range t, periodicComponentMeasure P t θ₀ ν η k := by
  rfl

end Papers.arxiv_2211_02706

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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2211_02706.Defs
public import Papers.arxiv_2211_02706.QuasiStationary
public import Papers.arxiv_2211_02706.PeriodicSemigroup

/-!
# Spectral Properties of Periodic Absorbed Markov Chains (Section 4)

This module formalizes Section 4 (*Spectral properties of periodic Markov chains under
`\eqref{eq:lemme-note}`*, lines 604–675) of Nicolas Champagnat and Denis Villemonais,
*Quasi-limiting estimates for periodic absorbed Markov chains* (`arXiv:2211.02706`):

1. **Complex semigroup action, function class `\hat{\mathcal{B}}_V`, and extended semigroup
   `\hat{P}_j` (`complexSemigrpOp`, `complexMeasurePair`, `memHatBV`, `hatSemigrpOp`)**:
   Complex extension of `P_n` and `\nu P_n` by real and imaginary parts, definition of
   `\hat{\mathcal{B}}_V` on `Option E = E ∪ {∂}`, definition of `\hat{P}_j`, identity
   `\eqref{eq:calcul-trou-spectre}` (`hatSemigrpOp_some`, `hatSemigrpOp_none`), multi-step
   eigenfunction identities, and the complex form of Theorem 3.1 (`thm_eta_periodic_complex`).
2. **Corollary 4.1 (`\label{cor:periodic-spectral-gap}`, lines 618–675)**:
   - **Part 1 (`cor_periodic_spectral_gap_part1`)**: If `h(∂) ≠ 0` and
     `\mathbb{P}_x(\tau_∂ < ∞) = 1` for all `x ∈ E`, then `\theta_0 < 1`, `\theta = 1`, and `h` is
     constant on `E ∪ {∂}`.
   - **Part 2 (`cor_periodic_spectral_gap_part2`, `cor_periodic_spectral_gap_part2_of_real_nonneg`,
     `cor_periodic_spectral_gap_part2_counterexample`)**: If `h(∂) = 0` and `\nu P_i h ≠ 0` for some
     `i ∈ {0, ..., t - 1}`, then `\theta^t = \theta_0^t` (`|\theta| = \theta_0`), `\nu(h) ≠ 0`, and
     `h|_E = \nu(h) \sum_{i=0}^{t-1} \theta^{-i} P_i \eta` (which specializes to `\theta = \theta_0`
     and `\eqref{eq:thm-spectre}` when `\theta ∈ [0, ∞)`), together with a concrete `2`-periodic
     counterexample on `Fin 2` with `\theta = -1 = -\theta_0` when `\theta` is not restricted to
     `[0, ∞)`.
   - **Part 3 (`cor_periodic_spectral_gap_part3`)**: If `h(∂) = 0`, `h` is non-zero, and
     `\nu P_i h = 0` for all `i ∈ {0, ..., t - 1}`, then `|\theta| \le \theta_0 \alpha^{1 / t}`.
-/

public section

namespace Papers.arxiv_2211_02706

open Filter MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

variable {E : Type*} [MeasurableSpace E]

/-! ### Part 1: Complex Semigroup Operators, `\hat{\mathcal{B}}_V`, and `\hat{P}_j` -/

/-- The `n`-step sub-Markov transition operator `P_n` extended by linearity to complex-valued
functions `h : E → ℂ` via real and imaginary parts (Section 4, p. 7, lines 609–614). -/
noncomputable def complexSemigrpOp (P : Kernel E E) (n : ℕ) (h : E → ℂ) (x : E) : ℂ :=
  (semigrpOp P n (fun y ↦ (h y).re) x : ℂ) +
    Complex.I * (semigrpOp P n (fun y ↦ (h y).im) x : ℂ)

/-- Definitional equality for `complexSemigrpOp`. -/
theorem complexSemigrpOp_def (P : Kernel E E) (n : ℕ) (h : E → ℂ) (x : E) :
    complexSemigrpOp P n h x =
      (semigrpOp P n (fun y ↦ (h y).re) x : ℂ) +
        Complex.I * (semigrpOp P n (fun y ↦ (h y).im) x : ℂ) := by
  rfl

/-- Real part of `complexSemigrpOp P n h x`. -/
@[simp, grind =]
theorem complexSemigrpOp_re (P : Kernel E E) (n : ℕ) (h : E → ℂ) (x : E) :
    (complexSemigrpOp P n h x).re = semigrpOp P n (fun y ↦ (h y).re) x := by
  simp [complexSemigrpOp]

/-- Imaginary part of `complexSemigrpOp P n h x`. -/
@[simp, grind =]
theorem complexSemigrpOp_im (P : Kernel E E) (n : ℕ) (h : E → ℂ) (x : E) :
    (complexSemigrpOp P n h x).im = semigrpOp P n (fun y ↦ (h y).im) x := by
  simp [complexSemigrpOp]

/-- At `n = 0`, `complexSemigrpOp P 0 h x = h x` when the real and imaginary parts of `h` are
measurable. -/
theorem complexSemigrpOp_zero (P : Kernel E E) {h : E → ℂ}
    (hre : Measurable fun y ↦ (h y).re) (him : Measurable fun y ↦ (h y).im) (x : E) :
    complexSemigrpOp P 0 h x = h x := by
  apply Complex.ext
  · simp [semigrpOp_zero P hre x]
  · simp [semigrpOp_zero P him x]

/-- Real-valued functions cast to `ℂ` commute with `complexSemigrpOp`. -/
theorem complexSemigrpOp_ofReal (P : Kernel E E) (n : ℕ) (f : E → ℝ) (x : E) :
    complexSemigrpOp P n (fun y ↦ (f y : ℂ)) x = (semigrpOp P n f x : ℂ) := by
  apply Complex.ext <;> simp

/-- Addition law for `complexSemigrpOp` on functions with integrable real and imaginary parts. -/
theorem complexSemigrpOp_add {P : Kernel E E} {n : ℕ} {f g : E → ℂ} {x : E}
    (hfre : Integrable (fun y ↦ (f y).re) ((P ^ n) x))
    (hfim : Integrable (fun y ↦ (f y).im) ((P ^ n) x))
    (hgre : Integrable (fun y ↦ (g y).re) ((P ^ n) x))
    (hgim : Integrable (fun y ↦ (g y).im) ((P ^ n) x)) :
    complexSemigrpOp P n (fun y ↦ f y + g y) x =
      complexSemigrpOp P n f x + complexSemigrpOp P n g x := by
  apply Complex.ext
  · simpa using semigrpOp_add hfre hgre
  · simpa using semigrpOp_add hfim hgim

/-- Complex scalar multiplication law for `complexSemigrpOp`. -/
theorem complexSemigrpOp_const_mul {P : Kernel E E} {n : ℕ} (c : ℂ) {h : E → ℂ} {x : E}
    (hre : Integrable (fun y ↦ (h y).re) ((P ^ n) x))
    (him : Integrable (fun y ↦ (h y).im) ((P ^ n) x)) :
    complexSemigrpOp P n (fun y ↦ c * h y) x = c * complexSemigrpOp P n h x := by
  apply Complex.ext
  · simp only [complexSemigrpOp_re, complexSemigrpOp_im, Complex.mul_re]
    rw [semigrpOp_sub (hre.const_mul c.re) (him.const_mul c.im),
      semigrpOp_const_mul, semigrpOp_const_mul]
  · simp only [complexSemigrpOp_re, complexSemigrpOp_im, Complex.mul_im]
    rw [semigrpOp_add (him.const_mul c.re) (hre.const_mul c.im),
      semigrpOp_const_mul, semigrpOp_const_mul]

/-- Semigroup composition law `P_{m + n} h(x) = P_m (P_n h)(x)` for complex-valued functions. -/
theorem complexSemigrpOp_add_steps {P : Kernel E E} (m n : ℕ) {h : E → ℂ} {x : E}
    (hre : Integrable (fun y ↦ (h y).re) ((P ^ (m + n)) x))
    (him : Integrable (fun y ↦ (h y).im) ((P ^ (m + n)) x)) :
    complexSemigrpOp P (m + n) h x = complexSemigrpOp P m (complexSemigrpOp P n h) x := by
  apply Complex.ext
  · simpa using semigrpOp_add_steps m n hre
  · simpa using semigrpOp_add_steps m n him

/-- The complex measure-function pairing `\mu P_n h = \text{Re}(\mu P_n h) + i \text{Im}(\mu P_n h)`
for `h : E → ℂ` (Section 4, p. 7). -/
noncomputable def complexMeasurePair (P : Kernel E E) (n : ℕ) (μ : Measure E) (h : E → ℂ) : ℂ :=
  (measureSemigrpPair P n μ (fun y ↦ (h y).re) : ℂ) +
    Complex.I * (measureSemigrpPair P n μ (fun y ↦ (h y).im) : ℂ)

/-- Definitional equality for `complexMeasurePair`. -/
theorem complexMeasurePair_def (P : Kernel E E) (n : ℕ) (μ : Measure E) (h : E → ℂ) :
    complexMeasurePair P n μ h =
      (measureSemigrpPair P n μ (fun y ↦ (h y).re) : ℂ) +
        Complex.I * (measureSemigrpPair P n μ (fun y ↦ (h y).im) : ℂ) := by
  rfl

/-- Real part of `complexMeasurePair P n μ h`. -/
@[simp, grind =]
theorem complexMeasurePair_re (P : Kernel E E) (n : ℕ) (μ : Measure E) (h : E → ℂ) :
    (complexMeasurePair P n μ h).re = measureSemigrpPair P n μ (fun y ↦ (h y).re) := by
  simp [complexMeasurePair]

/-- Imaginary part of `complexMeasurePair P n μ h`. -/
@[simp, grind =]
theorem complexMeasurePair_im (P : Kernel E E) (n : ℕ) (μ : Measure E) (h : E → ℂ) :
    (complexMeasurePair P n μ h).im = measureSemigrpPair P n μ (fun y ↦ (h y).im) := by
  simp [complexMeasurePair]

/-- At `n = 0`, `complexMeasurePair P 0 μ h` is the complex integral `\mu(h)` when the real and
imaginary parts of `h` are measurable. -/
theorem complexMeasurePair_zero (P : Kernel E E) (μ : Measure E) {h : E → ℂ}
    (hre : Measurable fun y ↦ (h y).re) (him : Measurable fun y ↦ (h y).im) :
    complexMeasurePair P 0 μ h =
      ((∫ y, (h y).re ∂μ : ℝ) : ℂ) + Complex.I * ((∫ y, (h y).im ∂μ : ℝ) : ℂ) := by
  rw [complexMeasurePair_def, measureSemigrpPair_zero P μ hre, measureSemigrpPair_zero P μ him]

/-- Under `IsPeriodicSubMarkov P t A`, if `μ` is supported on `A_0`, then for every `i : Fin t`,
`\mu P_i h = \mu P_i (h 1_{A_i})` (Section 4, Corollary 4.1(2), line 624). -/
theorem IsPeriodicSubMarkov.complexMeasurePair_eq_indicator {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} (hP : IsPeriodicSubMarkov P t A) (i : Fin t) {μ : Measure E}
    (hμ : μ (A ⟨0, hP.period_pos⟩)ᶜ = 0) (h : E → ℂ) :
    complexMeasurePair P i.1 μ h = complexMeasurePair P i.1 μ ((A i).indicator h) := by
  let i₀ : Fin t := ⟨0, hP.period_pos⟩
  have hidx : cyclicIndex hP (i₀.1 + i.1) = i := by
    rw [Nat.zero_add, cyclicIndex_coe]
  have hre_ind : (fun y ↦ ((A i).indicator h y).re) = (A i).indicator (fun y ↦ (h y).re) := by
    ext y; by_cases hy : y ∈ A i <;> simp [hy]
  have him_ind : (fun y ↦ ((A i).indicator h y).im) = (A i).indicator (fun y ↦ (h y).im) := by
    ext y; by_cases hy : y ∈ A i <;> simp [hy]
  apply Complex.ext
  · simp only [complexMeasurePair_re, hre_ind]
    simpa [hidx] using
      hP.measureSemigrpPair_eq_indicator_cyclicIndex i.1 i₀ hμ (fun y ↦ (h y).re)
  · simp only [complexMeasurePair_im, him_ind]
    simpa [hidx] using
      hP.measureSemigrpPair_eq_indicator_cyclicIndex i.1 i₀ hμ (fun y ↦ (h y).im)

/-- The complex function space `\hat{\mathcal{B}}_V` of functions `h : Option E → ℂ` (where
`Option E = E ∪ {∂}`) such that `∃ a > 0`, `\text{Re}(a h|_E) ∈ \mathcal{B}_V` and
`\text{Im}(a h|_E) ∈ \mathcal{B}_V` (`note_periodic_2022_10_21.tex`, lines 611–613). -/
def memHatBV (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ)
    (h : Option E → ℂ) : Prop :=
  ∃ a : ℝ, 0 < a ∧
    memBV P t A V (fun x ↦ a * (h (some x)).re) ∧
    memBV P t A V (fun x ↦ a * (h (some x)).im)

/-- Definitional equality for `memHatBV`. -/
theorem memHatBV_def (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ)
    (h : Option E → ℂ) :
    memHatBV P t A V h =
      (∃ a : ℝ, 0 < a ∧
        memBV P t A V (fun x ↦ a * (h (some x)).re) ∧
        memBV P t A V (fun x ↦ a * (h (some x)).im)) := by
  rfl

/-- Unfolding equivalence for `memHatBV`. -/
@[simp, grind =]
theorem memHatBV_iff (P : Kernel E E) (t : ℕ) (A : Fin t → Set E) (V : E → ℝ)
    (h : Option E → ℂ) :
    memHatBV P t A V h ↔
      ∃ a : ℝ, 0 < a ∧
        memBV P t A V (fun x ↦ a * (h (some x)).re) ∧
        memBV P t A V (fun x ↦ a * (h (some x)).im) := by
  rfl

/-- If `h ∈ \hat{\mathcal{B}}_V`, then the real part `x ↦ (h (some x)).re` is measurable on `E`. -/
theorem memHatBV.measurable_re {P : Kernel E E} {t : ℕ} {A : Fin t → Set E} {V : E → ℝ}
    {h : Option E → ℂ} (hh : memHatBV P t A V h) :
    Measurable fun x : E ↦ (h (some x)).re := by
  rcases (memHatBV_iff P t A V h).mp hh with ⟨a, ha, hre, _⟩
  rcases (memBV_iff P t A V _).mp hre with ⟨_, hmeas, _, _⟩
  have hcongr : (fun x : E ↦ (h (some x)).re) = fun x : E ↦ a⁻¹ * (a * (h (some x)).re) := by
    ext x; exact (inv_mul_cancel_left₀ ha.ne' _).symm
  rw [hcongr]
  exact measurable_const.mul hmeas

/-- If `h ∈ \hat{\mathcal{B}}_V`, then the imaginary part `x ↦ (h (some x)).im` is measurable on
`E`. -/
theorem memHatBV.measurable_im {P : Kernel E E} {t : ℕ} {A : Fin t → Set E} {V : E → ℝ}
    {h : Option E → ℂ} (hh : memHatBV P t A V h) :
    Measurable fun x : E ↦ (h (some x)).im := by
  rcases (memHatBV_iff P t A V h).mp hh with ⟨a, ha, _, him⟩
  rcases (memBV_iff P t A V _).mp him with ⟨_, hmeas, _, _⟩
  have hcongr : (fun x : E ↦ (h (some x)).im) = fun x : E ↦ a⁻¹ * (a * (h (some x)).im) := by
    ext x; exact (inv_mul_cancel_left₀ ha.ne' _).symm
  rw [hcongr]
  exact measurable_const.mul hmeas

/-- If `h ∈ \hat{\mathcal{B}}_V`, then `x ↦ (h (some x)).re` is integrable under `(P ^ m) x` for
all `m ∈ ℕ` and `x ∈ E`. -/
theorem memHatBV.integrable_re {P : Kernel E E} {t : ℕ} {A : Fin t → Set E} {V : E → ℝ}
    {h : Option E → ℂ} (hh : memHatBV P t A V h) (m : ℕ) (x : E) :
    Integrable (fun y : E ↦ (h (some y)).re) ((P ^ m) x) := by
  rcases (memHatBV_iff P t A V h).mp hh with ⟨a, ha, hre, _⟩
  rcases (memBV_iff P t A V _).mp hre with ⟨_, _, hint, _⟩
  have hcongr : (fun y : E ↦ (h (some y)).re) = fun y : E ↦ a⁻¹ * (a * (h (some y)).re) := by
    ext y; exact (inv_mul_cancel_left₀ ha.ne' _).symm
  rw [hcongr]
  exact (hint m x).const_mul a⁻¹

/-- If `h ∈ \hat{\mathcal{B}}_V`, then `x ↦ (h (some x)).im` is integrable under `(P ^ m) x` for
all `m ∈ ℕ` and `x ∈ E`. -/
theorem memHatBV.integrable_im {P : Kernel E E} {t : ℕ} {A : Fin t → Set E} {V : E → ℝ}
    {h : Option E → ℂ} (hh : memHatBV P t A V h) (m : ℕ) (x : E) :
    Integrable (fun y : E ↦ (h (some y)).im) ((P ^ m) x) := by
  rcases (memHatBV_iff P t A V h).mp hh with ⟨a, ha, _, him⟩
  rcases (memBV_iff P t A V _).mp him with ⟨_, _, hint, _⟩
  have hcongr : (fun y : E ↦ (h (some y)).im) = fun y : E ↦ a⁻¹ * (a * (h (some y)).im) := by
    ext y; exact (inv_mul_cancel_left₀ ha.ne' _).symm
  rw [hcongr]
  exact (hint m x).const_mul a⁻¹

/-- The extended transition operator `\hat{P}_j` acting on functions `h : Option E → ℂ` on
`E ∪ {∂} = Option E` (`\eqref{eq:calcul-trou-spectre}`, lines 609 & 640–643). -/
noncomputable def hatSemigrpOp (P : Kernel E E) (j : ℕ) (h : Option E → ℂ) :
    Option E → ℂ
  | some x =>
    complexSemigrpOp P j (fun y ↦ h (some y)) x +
      h none * (1 - (semigrpOp P j (fun _ ↦ (1 : ℝ)) x : ℂ))
  | none => h none

/-- Formula `\eqref{eq:calcul-trou-spectre}` (`note_periodic_2022_10_21.tex`, line 641): for all
`x ∈ E`, `\hat{P}_j f(x) = P_j(f|_E)(x) + f(∂)(1 - P_j 1_E(x))`. -/
@[simp, grind =]
theorem hatSemigrpOp_some (P : Kernel E E) (j : ℕ) (h : Option E → ℂ) (x : E) :
    hatSemigrpOp P j h (some x) =
      complexSemigrpOp P j (fun y ↦ h (some y)) x +
        h none * (1 - (semigrpOp P j (fun _ ↦ (1 : ℝ)) x : ℂ)) := by
  rfl

/-- At the absorbing cemetery state `∂ = none`, `\hat{P}_j f(∂) = f(∂)` (line 643). -/
@[simp, grind =]
theorem hatSemigrpOp_none (P : Kernel E E) (j : ℕ) (h : Option E → ℂ) :
    hatSemigrpOp P j h none = h none := by
  rfl

/-- At `j = 0`, `\hat{P}_0 h = h` for every `h ∈ \hat{\mathcal{B}}_V`. -/
theorem hatSemigrpOp_zero {P : Kernel E E} {t : ℕ} {A : Fin t → Set E} {V : E → ℝ}
    {h : Option E → ℂ} (hh : memHatBV P t A V h) (z : Option E) :
    hatSemigrpOp P 0 h z = h z := by
  cases z with
  | none => rfl
  | some x =>
    rw [hatSemigrpOp_some, complexSemigrpOp_zero P hh.measurable_re hh.measurable_im x,
      semigrpOp_zero P measurable_const x]
    simp

/-- If `h ∈ \hat{\mathcal{B}}_V` is an eigenfunction of `\hat{P}_1` with eigenvalue `\theta` and
`h(∂) ≠ 0`, then `\theta = 1` and `h(x) = \hat{P}_j h(x) = P_j(h|_E)(x) + h(∂)(1 - P_j 1_E(x))` for
all `j ∈ ℕ` and `x ∈ E` (`note_periodic_2022_10_21.tex`, lines 645–649). -/
theorem eigenfunction_hatSemigrpOp_of_none_ne_zero {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V : E → ℝ} (hP : IsSubMarkovKernel P)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none ≠ 0) :
    θ = 1 ∧ ∀ (j : ℕ) (x : E),
      h (some x) =
        complexSemigrpOp P j (fun y ↦ h (some y)) x +
          h none * (1 - (semigrpOp P j (fun _ ↦ (1 : ℝ)) x : ℂ)) := by
  have hθ : θ = 1 := by
    have h0 := heig none
    rw [hatSemigrpOp_none] at h0
    exact mul_right_cancel₀ hnone (h0.symm.trans (one_mul (h none)).symm)
  refine ⟨hθ, fun j ↦ ?_⟩
  induction j with
  | zero =>
    intro x
    simpa [hatSemigrpOp_some] using (hatSemigrpOp_zero hh (some x)).symm
  | succ j ih =>
    intro x
    have h1 := heig (some x)
    rw [hθ, one_mul, hatSemigrpOp_some] at h1
    have hcongr : (fun y : E ↦ h (some y)) =
        fun y : E ↦
          complexSemigrpOp P j (fun w ↦ h (some w)) y +
            h none * ((1 - semigrpOp P j (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ) := by
      ext y
      simpa using ih y
    have hInt1_add : Integrable (fun _ : E ↦ (1 : ℝ)) ((P ^ (1 + j)) x) :=
      hP.integrable_of_bdd (1 + j) x measurable_const (M := 1) (fun _ ↦ by simp)
    have hInt1_j : Integrable (semigrpOp P j (fun _ ↦ (1 : ℝ))) ((P ^ 1) x) :=
      integrable_semigrpOp_of_add 1 j hInt1_add
    have hInt1_1 : Integrable (fun _ : E ↦ (1 : ℝ)) ((P ^ 1) x) :=
      hP.integrable_of_bdd 1 x measurable_const (M := 1) (fun _ ↦ by simp)
    have hInt_re_j : Integrable (fun y ↦ (complexSemigrpOp P j (fun w ↦ h (some w)) y).re)
        ((P ^ 1) x) := by
      simp only [complexSemigrpOp_re]
      exact integrable_semigrpOp_of_add 1 j (hh.integrable_re (1 + j) x)
    have hInt_im_j : Integrable (fun y ↦ (complexSemigrpOp P j (fun w ↦ h (some w)) y).im)
        ((P ^ 1) x) := by
      simp only [complexSemigrpOp_im]
      exact integrable_semigrpOp_of_add 1 j (hh.integrable_im (1 + j) x)
    let g₂ : E → ℂ := fun y ↦ ((1 - semigrpOp P j (fun _ ↦ (1 : ℝ)) y : ℝ) : ℂ)
    have hg₂_re : Integrable (fun y ↦ (g₂ y).re) ((P ^ 1) x) :=
      hInt1_1.sub hInt1_j
    have hg₂_im : Integrable (fun y ↦ (g₂ y).im) ((P ^ 1) x) :=
      integrable_zero _ _ _
    have hmul_re : Integrable (fun y ↦ (h none * g₂ y).re) ((P ^ 1) x) := by
      simp only [Complex.mul_re]
      exact (hg₂_re.const_mul (h none).re).sub (hg₂_im.const_mul (h none).im)
    have hmul_im : Integrable (fun y ↦ (h none * g₂ y).im) ((P ^ 1) x) := by
      simp only [Complex.mul_im]
      exact (hg₂_im.const_mul (h none).re).add (hg₂_re.const_mul (h none).im)
    have hstep_c :
        complexSemigrpOp P 1 (fun y ↦ h (some y)) x =
          complexSemigrpOp P (j + 1) (fun w ↦ h (some w)) x +
            h none *
              ((semigrpOp P 1 (fun _ ↦ (1 : ℝ)) x : ℂ) -
                (semigrpOp P (j + 1) (fun _ ↦ (1 : ℝ)) x : ℂ)) := by
      conv_lhs => rw [hcongr]
      rw [complexSemigrpOp_add hInt_re_j hInt_im_j hmul_re hmul_im,
        ← complexSemigrpOp_add_steps 1 j (hh.integrable_re (1 + j) x) (hh.integrable_im (1 + j) x),
        complexSemigrpOp_const_mul (h none) hg₂_re hg₂_im]
      have hg₂_op : complexSemigrpOp P 1 g₂ x =
          (semigrpOp P 1 (fun _ ↦ (1 : ℝ)) x : ℂ) -
            (semigrpOp P (1 + j) (fun _ ↦ (1 : ℝ)) x : ℂ) := by
        dsimp [g₂]
        rw [complexSemigrpOp_ofReal, semigrpOp_sub hInt1_1 hInt1_j,
          ← semigrpOp_add_steps 1 j hInt1_add, Complex.ofReal_sub]
      rw [hg₂_op, Nat.add_comm 1 j]
    rw [← h1, hstep_c]
    ring

/-- If `h ∈ \hat{\mathcal{B}}_V` is an eigenfunction of `\hat{P}_1` with eigenvalue `\theta` and
`h(∂) = 0`, then `P_j(h|_E)(x) = \theta^j h(x)` for all `j ∈ ℕ` and `x ∈ E`
(`note_periodic_2022_10_21.tex`, line 656). -/
theorem eigenfunction_complexSemigrpOp_of_none_eq_zero {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V : E → ℝ} {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none = 0)
    (j : ℕ) (x : E) :
    complexSemigrpOp P j (fun y ↦ h (some y)) x = θ ^ j * h (some x) := by
  induction j generalizing x with
  | zero =>
    rw [complexSemigrpOp_zero P hh.measurable_re hh.measurable_im x, pow_zero, one_mul]
  | succ j ih =>
    have h1 : ∀ y : E, complexSemigrpOp P 1 (fun w ↦ h (some w)) y = θ * h (some y) := fun y ↦ by
      have hy := heig (some y)
      simpa [hatSemigrpOp_some, hnone] using hy
    conv_lhs => rw [Nat.add_comm j 1]
    rw [complexSemigrpOp_add_steps 1 j (hh.integrable_re (1 + j) x) (hh.integrable_im (1 + j) x)]
    have hcongr : complexSemigrpOp P j (fun y ↦ h (some y)) = fun y ↦ θ ^ j * h (some y) :=
      funext ih
    rw [hcongr, complexSemigrpOp_const_mul (θ ^ j) (hh.integrable_re 1 x) (hh.integrable_im 1 x),
      h1 x, pow_succ]
    ring

/-- **Complex form of Theorem 3.1** (`\label{thm:eta-periodic}`, `\eqref{eq:main-eta-periodic}`):
if `a > 0` scales the real and imaginary parts of `h|_E` into `\mathcal{B}_V`, then for all
`n ≥ 1`, `j, k ∈ {0, ..., t - 1}`, and `x ∈ A_k`,
`‖\theta_0^{-(n t + j)} P_{n t + j}(h|_E)(x) -
  \theta_0^{-(t + j)} P_{t - k} \eta(x) \, \nu P_{k + j}(h|_E)‖
  ≤ 2 a^{-1} C'_Q \alpha^{n - 1} P_{t - k} V(x)`. -/
theorem thm_eta_periodic_complex {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {h : Option E → ℂ} {a : ℝ} (ha : 0 < a)
    (hre : memBV P t A V (fun x ↦ a * (h (some x)).re))
    (him : memBV P t A V (fun x ↦ a * (h (some x)).im))
    {n : ℕ} (hn : 1 ≤ n) (j k : Fin t) {x : E} (hx : x ∈ A k) :
    ‖((θ₀ : ℂ) ^ (n * t + j.1))⁻¹ *
        complexSemigrpOp P (n * t + j.1) (fun y ↦ h (some y)) x -
      ((θ₀ : ℂ) ^ (t + j.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
        complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y))‖ ≤
      2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
        semigrpOp P (t - k.1) V x := by
  let fre : E → ℝ := fun y ↦ (h (some y)).re
  let fim : E → ℝ := fun y ↦ (h (some y)).im
  have hpair_mul : ∀ (m : ℕ) (f : E → ℝ),
      measureSemigrpPair P m ν (fun y ↦ a * f y) = a * measureSemigrpPair P m ν f := fun m f ↦ by
    simp_rw [measureSemigrpPair_def, semigrpOp_const_mul, integral_const_mul]
  let Dre : ℝ :=
    (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) fre x -
      (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν fre
  let Dim : ℝ :=
    (θ₀ ^ (n * t + j.1))⁻¹ * semigrpOp P (n * t + j.1) fim x -
      (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x * measureSemigrpPair P (k.1 + j.1) ν fim
  have hDre : |Dre| ≤
      a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x := by
    have h1 := thm_eta_periodic_sharp hQ hre hn j k hx
    rw [semigrpOp_const_mul, hpair_mul] at h1
    have hId : (θ₀ ^ (n * t + j.1))⁻¹ * (a * semigrpOp P (n * t + j.1) fre x) -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
          (a * measureSemigrpPair P (k.1 + j.1) ν fre) = a * Dre := by
      dsimp [Dre]; ring
    rw [hId, abs_mul, abs_of_pos ha] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
    rw [inv_mul_cancel_left₀ ha.ne'] at hmul
    linarith
  have hDim : |Dim| ≤
      a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) * semigrpOp P (t - k.1) V x := by
    have h1 := thm_eta_periodic_sharp hQ him hn j k hx
    rw [semigrpOp_const_mul, hpair_mul] at h1
    have hId : (θ₀ ^ (n * t + j.1))⁻¹ * (a * semigrpOp P (n * t + j.1) fim x) -
        (θ₀ ^ (t + j.1))⁻¹ * semigrpOp P (t - k.1) η x *
          (a * measureSemigrpPair P (k.1 + j.1) ν fim) = a * Dim := by
      dsimp [Dim]; ring
    rw [hId, abs_mul, abs_of_pos ha] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr ha.le)
    rw [inv_mul_cancel_left₀ ha.ne'] at hmul
    linarith
  have hdecomp :
      ((θ₀ : ℂ) ^ (n * t + j.1))⁻¹ *
          complexSemigrpOp P (n * t + j.1) (fun y ↦ h (some y)) x -
        ((θ₀ : ℂ) ^ (t + j.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
          complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y)) =
        (Dre : ℂ) + Complex.I * (Dim : ℂ) := by
    rw [complexSemigrpOp_def, complexMeasurePair_def]
    dsimp [Dre, Dim, fre, fim]
    push_cast
    ring
  rw [hdecomp]
  calc
    ‖(Dre : ℂ) + Complex.I * (Dim : ℂ)‖ ≤ ‖(Dre : ℂ)‖ + ‖Complex.I * (Dim : ℂ)‖ :=
      norm_add_le _ _
    _ = |Dre| + |Dim| := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (n - 1) *
          semigrpOp P (t - k.1) V x := by
      linarith

/-! ### Part 2: Corollary 4.1 (`\label{cor:periodic-spectral-gap}`) -/

omit [MeasurableSpace E] in
private theorem tendsto_mul_const_atTop_nat {t : ℕ} (ht : 0 < t) :
    Tendsto (fun n : ℕ ↦ n * t) atTop atTop :=
  tendsto_atTop_mono (fun n ↦ Nat.le_mul_of_pos_right n ht) tendsto_id

/-- For a sub-Markov kernel `P` and `x ∈ E`, `probX P hP (some x)` is a probability measure on
`PathSpace E`. -/
theorem IsSubMarkovKernel.isProbabilityMeasure_probX {P : Kernel E E}
    (hP : IsSubMarkovKernel P) (z : Option E) :
    IsProbabilityMeasure (probX P hP z) := by
  have : IsMarkovKernel (extKernel P) := hP.isMarkovKernel_extKernel
  rw [probX_def]
  infer_instance

/-- Under `probX P hP (some x)`, the survival probability at time `n` equals `((P ^ n) x) Set.univ`
and its real value equals `semigrpOp P n (fun _ ↦ (1 : ℝ)) x`. -/
theorem probX_lt_tauPartial_toReal {P : Kernel E E} (hP : IsSubMarkovKernel P)
    (x : E) (n : ℕ) :
    (probX P hP (some x) {ω : PathSpace E | (n : ℕ∞) < tauPartial ω}).toReal =
      semigrpOp P n (fun _ ↦ (1 : ℝ)) x := by
  rw [← probMeasure_dirac P hP x, probMeasure_lt_tauPartial hP (Measure.dirac x) n,
    measureAct_apply P n (Measure.dirac x) MeasurableSet.univ,
    lintegral_dirac' _ ((P ^ n).measurable_coe MeasurableSet.univ),
    semigrpOp_const_one, measureReal_def]

/-- Almost-sure absorption `\mathbb{P}_x(\tau_∂ < ∞) = 1` implies
`\lim_{n → ∞} P_n 1_E(x) = 0` (`note_periodic_2022_10_21.tex`, lines 650–651). -/
theorem tendsto_semigrpOp_const_one_of_probX_tauPartial_lt_top {P : Kernel E E}
    (hP : IsSubMarkovKernel P) {x : E}
    (habs : probX P hP (some x) {ω : PathSpace E | tauPartial ω < ⊤} = 1) :
    Tendsto (fun n : ℕ ↦ semigrpOp P n (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0) := by
  have : IsProbabilityMeasure (probX P hP (some x)) := hP.isProbabilityMeasure_probX (some x)
  let S : ℕ → Set (PathSpace E) := fun n ↦ {ω : PathSpace E | (n : ℕ∞) < tauPartial ω}
  have hS_meas : ∀ n : ℕ, MeasurableSet (S n) := measurableSet_lt_tauPartial
  have hS_anti : Antitone S := fun m n hmn ω hω ↦
    (WithTop.coe_le_coe.mpr hmn).trans_lt hω
  have hInter : (⋂ n : ℕ, S n) = {ω : PathSpace E | tauPartial ω < ⊤}ᶜ := by
    ext ω
    simp only [S, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt, top_le_iff]
    refine ⟨fun h ↦ ?_, fun h n ↦ h ▸ WithTop.coe_lt_top n⟩
    cases hτ : tauPartial ω with
    | top => rfl
    | coe m => exact (lt_irrefl (m : ℕ∞) (hτ ▸ h m)).elim
  have hmeas_inter : probX P hP (some x) (⋂ n : ℕ, S n) = 0 := by
    have hInter_meas : MeasurableSet (⋂ n : ℕ, S n) := MeasurableSet.iInter hS_meas
    have hlt_meas : MeasurableSet {ω : PathSpace E | tauPartial ω < ⊤} := by
      rw [← compl_compl {ω : PathSpace E | tauPartial ω < ⊤}, ← hInter]
      exact hInter_meas.compl
    rw [hInter, measure_compl hlt_meas (measure_ne_top _ _), measure_univ, habs, tsub_self]
  have htend_ennreal : Tendsto (fun n : ℕ ↦ probX P hP (some x) (S n)) atTop (𝓝 0) := by
    rw [← hmeas_inter]
    exact tendsto_measure_iInter_atTop (fun n ↦ (hS_meas n).nullMeasurableSet) hS_anti
      ⟨0, measure_ne_top _ _⟩
  have htend_real :
      Tendsto (fun n : ℕ ↦ (probX P hP (some x) (S n)).toReal) atTop (𝓝 (0 : ℝ≥0∞).toReal) :=
    (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp htend_ennreal
  simp_rw [S, probX_lt_tauPartial_toReal hP x] at htend_real
  simpa using htend_real

/-- If `\lim_{n → ∞} P_n 1_E(x) = 0` for all `x ∈ E`, then `\theta_0 < 1`
(`note_periodic_2022_10_21.tex`, line 650). -/
theorem HasAperiodicQEstimate.theta0_lt_one_of_tendsto_semigrpOp_const_one {P : Kernel E E}
    {t : ℕ} {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    (htend : ∀ x : E, Tendsto (fun n : ℕ ↦ semigrpOp P n (fun _ ↦ (1 : ℝ)) x) atTop (𝓝 0)) :
    θ₀ < 1 := by
  have : IsProbabilityMeasure ν := hQ.isProb_nu
  rcases hQ.exists_eta_pos with ⟨x₀, hx₀, hηpos⟩
  by_contra hnot
  have hθ1 : θ₀ = 1 := le_antisymm hQ.theta0_le_one (le_of_not_gt hnot)
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  have heta_t : (θ₀ ^ (t + i₀.1))⁻¹ * semigrpOp P (t - i₀.1) η x₀ *
      measureSemigrpPair P (i₀.1 + i₀.1) ν (fun _ ↦ (1 : ℝ)) = η x₀ := by
    change (θ₀ ^ (t + 0))⁻¹ * semigrpOp P (t - 0) η x₀ *
      measureSemigrpPair P (0 + 0) ν (fun _ ↦ (1 : ℝ)) = η x₀
    rw [Nat.add_zero, Nat.sub_zero, ← qStepOp_one, hQ.qStepOp_one_eta x₀,
      measureSemigrpPair_zero P ν measurable_const, hθ1]
    simp
  have hbound : ∀ k : ℕ,
      |semigrpOp P ((k + 1) * t) (fun _ ↦ (1 : ℝ)) x₀ - η x₀| ≤
        (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P t V x₀) * α ^ k := fun k ↦ by
    have h1 := thm_eta_periodic_sharp hQ hQ.memBV_const_one (Nat.succ_le_succ (Nat.zero_le k))
      i₀ i₀ hx₀
    rw [heta_t] at h1
    change |(θ₀ ^ ((k + 1) * t + 0))⁻¹ * semigrpOp P ((k + 1) * t + 0) (fun _ ↦ (1 : ℝ)) x₀ -
      η x₀| ≤
      cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (k + 1 - 1) * semigrpOp P (t - 0) V x₀ at h1
    have hpow1 : (θ₀ ^ ((k + 1) * t + 0))⁻¹ = 1 := by
      rw [hθ1, one_pow, inv_one]
    rw [hpow1, one_mul, Nat.add_zero, Nat.add_sub_cancel, Nat.sub_zero] at h1
    linarith
  have hsub_tend :
      Tendsto (fun k : ℕ ↦ semigrpOp P ((k + 1) * t) (fun _ ↦ (1 : ℝ)) x₀) atTop (𝓝 0) := by
    have hmul_atTop : Tendsto (fun k : ℕ ↦ (k + 1) * t) atTop atTop :=
      (tendsto_mul_const_atTop_nat hQ.periodic.period_pos).comp (tendsto_add_atTop_nat 1)
    exact (htend x₀).comp hmul_atTop
  have hdiff_tend :
      Tendsto (fun k : ℕ ↦ |semigrpOp P ((k + 1) * t) (fun _ ↦ (1 : ℝ)) x₀ - η x₀|)
        atTop (𝓝 |0 - η x₀|) :=
    (hsub_tend.sub tendsto_const_nhds).abs
  have hrhs_tend :
      Tendsto (fun k : ℕ ↦ (cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P t V x₀) * α ^ k)
        atTop (𝓝 ((cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P t V x₀) * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le hQ.alpha_lt_one).const_mul _
  rw [mul_zero] at hrhs_tend
  have hle : |0 - η x₀| ≤ 0 :=
    le_of_tendsto_of_tendsto hdiff_tend hrhs_tend (Eventually.of_forall hbound)
  rw [zero_sub, abs_neg, abs_of_pos hηpos] at hle
  linarith

/-- If `\mathbb{P}_x(\tau_∂ < ∞) = 1` for all `x ∈ E`, then `\theta_0 < 1`
(`note_periodic_2022_10_21.tex`, line 650). -/
theorem HasAperiodicQEstimate.theta0_lt_one_of_probX_tauPartial_lt_top {P : Kernel E E}
    {t : ℕ} {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    (habs : ∀ x : E, probX P hQ.periodic.subMarkov (some x) {ω | tauPartial ω < ⊤} = 1) :
    θ₀ < 1 :=
  hQ.theta0_lt_one_of_tendsto_semigrpOp_const_one fun x ↦
    tendsto_semigrpOp_const_one_of_probX_tauPartial_lt_top hQ.periodic.subMarkov (habs x)

/-- If `\theta_0 < 1` and `h ∈ \hat{\mathcal{B}}_V`, then for every `j : Fin t` and `x ∈ E`,
`\lim_{n → ∞} P_{n t + j}(h|_E)(x) = 0` (`note_periodic_2022_10_21.tex`, lines 650–651). -/
theorem HasAperiodicQEstimate.tendsto_complexSemigrpOp_of_theta0_lt_one {P : Kernel E E}
    {t : ℕ} {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound) (hθ : θ₀ < 1)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) (j : Fin t) (x : E) :
    Tendsto (fun n : ℕ ↦ complexSemigrpOp P (n * t + j.1) (fun y ↦ h (some y)) x) atTop (𝓝 0) := by
  rcases hh with ⟨a, ha, hre, him⟩
  rcases hQ.periodic.exists_mem x with ⟨k, hx⟩
  let L : ℂ :=
    ((θ₀ : ℂ) ^ (t + j.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
      complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y))
  let C : ℝ := 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - k.1) V x
  have hC_nonneg : 0 ≤ C := by
    dsimp [C]
    exact mul_nonneg
      (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr ha.le)) hQ.cPrimeQ_nonneg)
      (semigrpOp_nonneg _ hQ.V_nonneg x)
  have hθt_pos : 0 < θ₀ ^ t := pow_pos hQ.theta0_pos t
  have hθt_lt : θ₀ ^ t < 1 := pow_lt_one₀ hQ.theta0_pos.le hθ hQ.periodic.period_pos.ne'
  have hbound : ∀ m : ℕ,
      ‖complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x‖ ≤
        (θ₀ ^ j.1 * (‖L‖ + C)) * (θ₀ ^ t) ^ (m + 1) := fun m ↦ by
    have hest := thm_eta_periodic_complex hQ ha hre him
      (Nat.succ_le_succ (Nat.zero_le m)) j k hx
    have hα_le : α ^ (m + 1 - 1) ≤ 1 := pow_le_one₀ hQ.alpha_pos.le hQ.alpha_lt_one.le
    have hest' :
        ‖((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ *
            complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x - L‖ ≤ C := by
      calc
        ‖((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ *
            complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x - L‖ ≤
            2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (m + 1 - 1) *
              semigrpOp P (t - k.1) V x := hest
        _ ≤ 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * 1 *
              semigrpOp P (t - k.1) V x := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hα_le
              (mul_nonneg (mul_nonneg zero_le_two (inv_nonneg.mpr ha.le)) hQ.cPrimeQ_nonneg))
            (semigrpOp_nonneg _ hQ.V_nonneg x)
        _ = C := by dsimp [C]; ring
    have htri :
        ‖((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ *
            complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x‖ ≤ ‖L‖ + C := by
      have h1 := norm_add_le
        (((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ *
          complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x - L) L
      rw [sub_add_cancel] at h1
      linarith
    have hθ_pos : 0 < θ₀ ^ ((m + 1) * t + j.1) := pow_pos hQ.theta0_pos _
    have hnorm_lhs :
        ‖((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ *
            complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x‖ =
          (θ₀ ^ ((m + 1) * t + j.1))⁻¹ *
            ‖complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x‖ := by
      rw [norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_of_nonneg hQ.theta0_pos.le]
    rw [hnorm_lhs] at htri
    have hmul := mul_le_mul_of_nonneg_left htri hθ_pos.le
    rw [← mul_assoc, mul_inv_cancel₀ hθ_pos.ne', one_mul] at hmul
    have hpow_eq : θ₀ ^ ((m + 1) * t + j.1) * (‖L‖ + C) =
        (θ₀ ^ j.1 * (‖L‖ + C)) * (θ₀ ^ t) ^ (m + 1) := by
      rw [pow_add, Nat.mul_comm (m + 1) t, pow_mul]
      ring
    linarith
  have htend_succ :
      Tendsto (fun m : ℕ ↦ complexSemigrpOp P ((m + 1) * t + j.1) (fun y ↦ h (some y)) x)
        atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbound ?_
    have hpow0 : Tendsto (fun m : ℕ ↦ (θ₀ ^ t) ^ (m + 1)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hθt_pos.le hθt_lt).comp (tendsto_add_atTop_nat 1)
    simpa using hpow0.const_mul (θ₀ ^ j.1 * (‖L‖ + C))
  exact (tendsto_add_atTop_iff_nat 1).mp htend_succ

/-- **Corollary 4.1, Part 1** (`\label{cor:periodic-spectral-gap}`, lines 623 & 645–652):
Under the assumptions of Theorem 3.1, if `h ∈ \hat{\mathcal{B}}_V` satisfies
`\hat{P}_1 h = \theta h` with `h(∂) ≠ 0` and `\mathbb{P}_x(\tau_∂ < ∞) = 1` for all `x ∈ E`, then
`\theta = 1` and `h` is constant (`h(z) = h(∂)` for all `z ∈ E ∪ {∂}`). -/
theorem cor_periodic_spectral_gap_part1 {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none ≠ 0)
    (habs : ∀ x : E, probX P hQ.periodic.subMarkov (some x) {ω | tauPartial ω < ⊤} = 1) :
    θ = 1 ∧ ∀ z : Option E, h z = h none := by
  rcases eigenfunction_hatSemigrpOp_of_none_ne_zero hQ.periodic.subMarkov hh heig hnone with
    ⟨hθ, hiter⟩
  have hθ0_lt : θ₀ < 1 := hQ.theta0_lt_one_of_probX_tauPartial_lt_top habs
  refine ⟨hθ, fun z ↦ ?_⟩
  cases z with
  | none => rfl
  | some x =>
    let j₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
    have htend_h :
        Tendsto (fun n : ℕ ↦ complexSemigrpOp P (n * t) (fun y ↦ h (some y)) x) atTop (𝓝 0) := by
      simpa [j₀] using hQ.tendsto_complexSemigrpOp_of_theta0_lt_one hθ0_lt hh j₀ x
    have htend_one :
        Tendsto (fun n : ℕ ↦ (semigrpOp P (n * t) (fun _ ↦ (1 : ℝ)) x : ℂ)) atTop (𝓝 0) := by
      have hmul_atTop : Tendsto (fun n : ℕ ↦ n * t) atTop atTop :=
        tendsto_mul_const_atTop_nat hQ.periodic.period_pos
      have hreal := (tendsto_semigrpOp_const_one_of_probX_tauPartial_lt_top
        hQ.periodic.subMarkov (habs x)).comp hmul_atTop
      exact (Complex.continuous_ofReal.tendsto 0).comp hreal
    have htend_rhs :
        Tendsto
          (fun n : ℕ ↦
            complexSemigrpOp P (n * t) (fun y ↦ h (some y)) x +
              h none * (1 - (semigrpOp P (n * t) (fun _ ↦ (1 : ℝ)) x : ℂ)))
          atTop (𝓝 (0 + h none * (1 - 0))) :=
      htend_h.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub htend_one))
    rw [sub_zero, mul_one, zero_add] at htend_rhs
    have htend_lhs :
        Tendsto
          (fun n : ℕ ↦
            complexSemigrpOp P (n * t) (fun y ↦ h (some y)) x +
              h none * (1 - (semigrpOp P (n * t) (fun _ ↦ (1 : ℝ)) x : ℂ)))
          atTop (𝓝 (h (some x))) := by
      simp_rw [← hiter _ x]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique htend_lhs htend_rhs

/-- **Corollary 4.1, Part 2 (sharp complex repair)** (`\label{cor:periodic-spectral-gap}`,
`\eqref{eq:thm-spectre}`, lines 624–630 & 654–667):
Under the assumptions of Theorem 3.1, if `h ∈ \hat{\mathcal{B}}_V` satisfies
`\hat{P}_1 h = \theta h` with `h(∂) = 0` and there exists `i ∈ {0, ..., t - 1}` such that
`\nu P_i(h|_E) ≠ 0`, then:
1. `\theta^t = \theta_0^t`, `‖\theta‖ = \theta_0`, and `\theta ≠ 0`,
2. `\nu(h|_E) = \nu P_0(h|_E) ≠ 0`, and
3. for all `x ∈ E`, `h(x) = \nu(h|_E) \sum_{i = 0}^{t - 1} \theta^{-i} P_i \eta(x)`. -/
theorem cor_periodic_spectral_gap_part2 {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none = 0)
    (hpair : ∃ i : Fin t, complexMeasurePair P i.1 ν (fun y ↦ h (some y)) ≠ 0) :
    (θ ^ t = (θ₀ : ℂ) ^ t ∧ ‖θ‖ = θ₀ ∧ θ ≠ 0) ∧
      complexMeasurePair P 0 ν (fun y ↦ h (some y)) ≠ 0 ∧
      ∀ x : E,
        h (some x) =
          complexMeasurePair P 0 ν (fun y ↦ h (some y)) *
            ∑ i : Fin t, (θ ^ i.1)⁻¹ * (semigrpOp P i.1 η x : ℂ) := by
  have heig_m : ∀ (m : ℕ) (x : E),
      complexSemigrpOp P m (fun y ↦ h (some y)) x = θ ^ m * h (some x) :=
    eigenfunction_complexSemigrpOp_of_none_eq_zero hh heig hnone
  rcases hh with ⟨a, ha, hre, him⟩
  let i₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  have hθ0_ne : (θ₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hQ.theta0_pos.ne'
  have hθ0_t_ne : (θ₀ : ℂ) ^ t ≠ 0 := pow_ne_zero t hθ0_ne
  -- Convergence of rescaled eigenfunction iterates for all j, k : Fin t and x ∈ A k
  have htend_all : ∀ (j k : Fin t) {x : E}, x ∈ A k →
      Tendsto
        (fun n : ℕ ↦ ((θ₀ : ℂ) ^ (n * t + j.1))⁻¹ * (θ ^ (n * t + j.1) * h (some x)))
        atTop
        (𝓝 (((θ₀ : ℂ) ^ (t + j.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
          complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y)))) := by
    intro j k x hx
    let L : ℂ :=
      ((θ₀ : ℂ) ^ (t + j.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
        complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y))
    let C : ℝ := 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - k.1) V x
    have htend_succ :
        Tendsto
          (fun m : ℕ ↦
            ((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ * (θ ^ ((m + 1) * t + j.1) * h (some x)) - L)
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero (g := fun m : ℕ ↦ C * α ^ m) (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) ?_
      · have hest := thm_eta_periodic_complex hQ ha hre him
          (n := m + 1) (Nat.le_add_left 1 m) j k hx
        rw [heig_m ((m + 1) * t + j.1) x, Nat.add_sub_cancel] at hest
        calc
          ‖((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ * (θ ^ ((m + 1) * t + j.1) * h (some x)) - L‖ ≤
              2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ m *
                semigrpOp P (t - k.1) V x := hest
          _ = C * α ^ m := by dsimp [C]; ring
      · simpa using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hQ.alpha_pos.le hQ.alpha_lt_one).const_mul C
    have htend_shift :
        Tendsto
          (fun m : ℕ ↦
            ((θ₀ : ℂ) ^ ((m + 1) * t + j.1))⁻¹ * (θ ^ ((m + 1) * t + j.1) * h (some x)))
          atTop (𝓝 L) := by
      simpa using htend_succ.add (tendsto_const_nhds (x := L))
    exact (tendsto_add_atTop_iff_nat 1).mp htend_shift
  -- Step 1: Prove θ ^ t = (θ₀ : ℂ) ^ t using i from hpair and x₀ ∈ A 0 with η x₀ > 0
  rcases hpair with ⟨i, hi_ne⟩
  rcases hQ.exists_eta_pos with ⟨x₀, hx₀, hηpos⟩
  have hθ_pow_eq : θ ^ t = (θ₀ : ℂ) ^ t := by
    let u : ℕ → ℂ := fun n ↦ ((θ₀ : ℂ) ^ (n * t + i.1))⁻¹ * (θ ^ (n * t + i.1) * h (some x₀))
    let L₀ : ℂ :=
      ((θ₀ : ℂ) ^ (t + i.1))⁻¹ * (semigrpOp P (t - i₀.1) η x₀ : ℂ) *
        complexMeasurePair P (i₀.1 + i.1) ν (fun y ↦ h (some y))
    have hu_tend : Tendsto u atTop (𝓝 L₀) := htend_all i i₀ hx₀
    have hL₀_eq : L₀ = ((θ₀ : ℂ) ^ i.1)⁻¹ * (η x₀ : ℂ) *
        complexMeasurePair P i.1 ν (fun y ↦ h (some y)) := by
      change ((θ₀ : ℂ) ^ (t + i.1))⁻¹ * (semigrpOp P (t - 0) η x₀ : ℂ) *
        complexMeasurePair P (0 + i.1) ν (fun y ↦ h (some y)) =
        ((θ₀ : ℂ) ^ i.1)⁻¹ * (η x₀ : ℂ) *
          complexMeasurePair P i.1 ν (fun y ↦ h (some y))
      rw [Nat.sub_zero, Nat.zero_add, ← qStepOp_one, hQ.qStepOp_one_eta x₀,
        pow_add, mul_inv, Complex.ofReal_mul, Complex.ofReal_pow]
      calc
        ((θ₀ : ℂ) ^ t)⁻¹ * ((θ₀ : ℂ) ^ i.1)⁻¹ * ((θ₀ : ℂ) ^ t * (η x₀ : ℂ)) *
            complexMeasurePair P i.1 ν (fun y ↦ h (some y)) =
          (((θ₀ : ℂ) ^ t)⁻¹ * (θ₀ : ℂ) ^ t) * ((θ₀ : ℂ) ^ i.1)⁻¹ * (η x₀ : ℂ) *
            complexMeasurePair P i.1 ν (fun y ↦ h (some y)) := by ring
        _ = ((θ₀ : ℂ) ^ i.1)⁻¹ * (η x₀ : ℂ) *
            complexMeasurePair P i.1 ν (fun y ↦ h (some y)) := by
          rw [inv_mul_cancel₀ hθ0_t_ne, one_mul]
    have hL₀_ne : L₀ ≠ 0 := by
      rw [hL₀_eq]
      exact mul_ne_zero
        (mul_ne_zero (inv_ne_zero (pow_ne_zero i.1 hθ0_ne))
          (Complex.ofReal_ne_zero.mpr hηpos.ne'))
        hi_ne
    let r : ℂ := ((θ₀ : ℂ) ^ t)⁻¹ * θ ^ t
    have hu_succ : ∀ n : ℕ, u (n + 1) = r * u n := fun n ↦ by
      dsimp [u, r]
      have hadd : (n + 1) * t + i.1 = t + (n * t + i.1) := by ring
      rw [hadd, pow_add, pow_add, mul_inv]
      ring
    have hu_tend1 : Tendsto (fun n : ℕ ↦ u (n + 1)) atTop (𝓝 L₀) :=
      hu_tend.comp (tendsto_add_atTop_nat 1)
    have hu_tend2 : Tendsto (fun n : ℕ ↦ u (n + 1)) atTop (𝓝 (r * L₀)) := by
      simp_rw [hu_succ]
      exact hu_tend.const_mul r
    have hrL : r * L₀ = 1 * L₀ := by
      rw [one_mul]
      exact tendsto_nhds_unique hu_tend2 hu_tend1
    have hr1 : r = 1 := mul_right_cancel₀ hL₀_ne hrL
    dsimp [r] at hr1
    calc
      θ ^ t = (θ₀ : ℂ) ^ t * (((θ₀ : ℂ) ^ t)⁻¹ * θ ^ t) := by
        rw [← mul_assoc, mul_inv_cancel₀ hθ0_t_ne, one_mul]
      _ = (θ₀ : ℂ) ^ t := by rw [hr1, mul_one]
  -- Deduce ‖θ‖ = θ₀ and θ ≠ 0
  have hθ_norm : ‖θ‖ = θ₀ := by
    have hpow_norm : ‖θ‖ ^ t = θ₀ ^ t := by
      calc
        ‖θ‖ ^ t = ‖θ ^ t‖ := (norm_pow θ t).symm
        _ = ‖(θ₀ : ℂ) ^ t‖ := by rw [hθ_pow_eq]
        _ = θ₀ ^ t := by
          rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hQ.theta0_pos.le]
    have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.periodic.period_pos.ne'
    calc
      ‖θ‖ = (‖θ‖ ^ t) ^ ((t : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg θ),
          mul_inv_cancel₀ ht_ne, Real.rpow_one]
      _ = (θ₀ ^ t) ^ ((t : ℝ)⁻¹) := by rw [hpow_norm]
      _ = θ₀ := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.theta0_pos.le,
          mul_inv_cancel₀ ht_ne, Real.rpow_one]
  have hθ_ne : θ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hθ_norm
    exact hQ.theta0_pos.ne hθ_norm
  -- Step 2: Using θ ^ t = (θ₀ : ℂ) ^ t, the sequence in htend_all is constant in n
  have h_ident : ∀ (j k : Fin t) {x : E}, x ∈ A k →
      θ ^ j.1 * h (some x) =
        (θ ^ t)⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
          complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y)) := by
    intro j k x hx
    have hconst : ∀ n : ℕ,
        ((θ₀ : ℂ) ^ (n * t + j.1))⁻¹ * (θ ^ (n * t + j.1) * h (some x)) =
          ((θ₀ : ℂ) ^ j.1)⁻¹ * (θ ^ j.1 * h (some x)) := fun n ↦ by
      rw [pow_add, pow_add, Nat.mul_comm n t, pow_mul, pow_mul, hθ_pow_eq, mul_inv]
      have hnt_ne : ((θ₀ : ℂ) ^ t) ^ n ≠ 0 := pow_ne_zero n hθ0_t_ne
      calc
        (((θ₀ : ℂ) ^ t) ^ n)⁻¹ * ((θ₀ : ℂ) ^ j.1)⁻¹ *
            (((θ₀ : ℂ) ^ t) ^ n * θ ^ j.1 * h (some x)) =
          ((((θ₀ : ℂ) ^ t) ^ n)⁻¹ * ((θ₀ : ℂ) ^ t) ^ n) *
            (((θ₀ : ℂ) ^ j.1)⁻¹ * (θ ^ j.1 * h (some x))) := by ring
        _ = ((θ₀ : ℂ) ^ j.1)⁻¹ * (θ ^ j.1 * h (some x)) := by
          rw [inv_mul_cancel₀ hnt_ne, one_mul]
    have ht1 :
        Tendsto
          (fun n : ℕ ↦ ((θ₀ : ℂ) ^ (n * t + j.1))⁻¹ * (θ ^ (n * t + j.1) * h (some x)))
          atTop (𝓝 (((θ₀ : ℂ) ^ j.1)⁻¹ * (θ ^ j.1 * h (some x)))) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    have hEq := tendsto_nhds_unique ht1 (htend_all j k hx)
    rw [pow_add, mul_inv, ← hθ_pow_eq] at hEq
    have hθ0_j_ne : ((θ₀ : ℂ) ^ j.1)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero j.1 hθ0_ne)
    refine mul_left_cancel₀ hθ0_j_ne ?_
    calc
      ((θ₀ : ℂ) ^ j.1)⁻¹ * (θ ^ j.1 * h (some x)) =
          (θ ^ t)⁻¹ * ((θ₀ : ℂ) ^ j.1)⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
            complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y)) := hEq
      _ = ((θ₀ : ℂ) ^ j.1)⁻¹ *
            ((θ ^ t)⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
              complexMeasurePair P (k.1 + j.1) ν (fun y ↦ h (some y))) := by ring
  -- Step 3: Evaluate h_ident at k = i₀ and x = x₀ to relate ν P_j h to ν P_0 h
  have hpair_rel : ∀ j : Fin t,
      complexMeasurePair P j.1 ν (fun y ↦ h (some y)) =
        θ ^ j.1 * complexMeasurePair P 0 ν (fun y ↦ h (some y)) := fun j ↦ by
    have hj := h_ident j i₀ hx₀
    have h0 := h_ident i₀ i₀ hx₀
    change θ ^ j.1 * h (some x₀) =
      (θ ^ t)⁻¹ * (semigrpOp P (t - 0) η x₀ : ℂ) *
        complexMeasurePair P (0 + j.1) ν (fun y ↦ h (some y)) at hj
    change θ ^ 0 * h (some x₀) =
      (θ ^ t)⁻¹ * (semigrpOp P (t - 0) η x₀ : ℂ) *
        complexMeasurePair P (0 + 0) ν (fun y ↦ h (some y)) at h0
    rw [Nat.sub_zero, Nat.zero_add, ← qStepOp_one, hQ.qStepOp_one_eta x₀,
      Complex.ofReal_mul, Complex.ofReal_pow, ← hθ_pow_eq,
      inv_mul_cancel_left₀ (pow_ne_zero t hθ_ne)] at hj h0
    rw [pow_zero, one_mul] at h0
    rw [h0] at hj
    have hη_ne : (η x₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hηpos.ne'
    refine mul_left_cancel₀ hη_ne ?_
    calc
      (η x₀ : ℂ) * complexMeasurePair P j.1 ν (fun y ↦ h (some y)) =
          θ ^ j.1 * ((η x₀ : ℂ) * complexMeasurePair P 0 ν (fun y ↦ h (some y))) := hj.symm
      _ = (η x₀ : ℂ) * (θ ^ j.1 * complexMeasurePair P 0 ν (fun y ↦ h (some y))) := by ring
  have hpair0_ne : complexMeasurePair P 0 ν (fun y ↦ h (some y)) ≠ 0 := by
    intro h0
    have hi0 := hpair_rel i
    rw [h0, mul_zero] at hi0
    exact hi_ne hi0
  -- Step 4: Deduce the eigenfunction formula for all x ∈ E
  refine ⟨⟨hθ_pow_eq, hθ_norm, hθ_ne⟩, hpair0_ne, fun x ↦ ?_⟩
  rcases hQ.periodic.exists_mem x with ⟨k, hx⟩
  have hxk := h_ident i₀ k hx
  change θ ^ 0 * h (some x) =
    (θ ^ t)⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
      complexMeasurePair P (k.1 + 0) ν (fun y ↦ h (some y)) at hxk
  rw [pow_zero, one_mul, Nat.add_zero, hpair_rel k] at hxk
  by_cases hk0 : k.1 = 0
  · have hk_eq : k = i₀ := Fin.ext hk0
    subst hk_eq
    have hsum :
        (∑ r : Fin t, (θ ^ r.1)⁻¹ * (semigrpOp P r.1 η x : ℂ)) = (η x : ℂ) := by
      rw [Finset.sum_eq_single i₀]
      · change (θ ^ 0)⁻¹ * (semigrpOp P 0 η x : ℂ) = (η x : ℂ)
        rw [pow_zero, inv_one, one_mul, semigrpOp_zero P hQ.measurable_eta x]
      · intro r _ hr
        have hne_mod : i₀.1 ≠ (i₀.1 + r.1) % t := by
          change 0 ≠ (0 + r.1) % t
          rw [Nat.zero_add, Nat.mod_eq_of_lt r.2]
          exact fun h ↦ hr (Fin.ext h.symm)
        rw [hQ.periodic.semigrpOp_eq_zero_of_support r.1 i₀ i₀ hx hQ.eta_eq_zero_outside hne_mod]
        simp
      · intro hnot; exact (hnot (Finset.mem_univ i₀)).elim
    rw [hsum]
    change h (some x) =
      (θ ^ t)⁻¹ * (semigrpOp P (t - 0) η x : ℂ) *
        (θ ^ 0 * complexMeasurePair P 0 ν (fun y ↦ h (some y))) at hxk
    rw [Nat.sub_zero, pow_zero, one_mul, ← qStepOp_one, hQ.qStepOp_one_eta x,
      Complex.ofReal_mul, Complex.ofReal_pow, ← hθ_pow_eq,
      inv_mul_cancel_left₀ (pow_ne_zero t hθ_ne), mul_comm] at hxk
    exact hxk
  · have htk_lt : t - k.1 < t := by
      have := k.2
      omega
    let r₀ : Fin t := ⟨t - k.1, htk_lt⟩
    have hsum :
        (∑ r : Fin t, (θ ^ r.1)⁻¹ * (semigrpOp P r.1 η x : ℂ)) =
          (θ ^ (t - k.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) := by
      rw [Finset.sum_eq_single r₀]
      · intro r _ hr
        have hne_mod : i₀.1 ≠ (k.1 + r.1) % t := by
          change 0 ≠ (k.1 + r.1) % t
          intro hEq
          have hr_ne : r.1 ≠ t - k.1 := fun h ↦ hr (Fin.ext h)
          have := k.2; have := r.2
          by_cases hkr : k.1 + r.1 < t
          · have h1 := Nat.mod_eq_of_lt hkr
            omega
          · have h1 : (k.1 + r.1) % t = k.1 + r.1 - t := by
              rw [Nat.mod_eq_sub_mod (not_lt.mp hkr)]
              exact Nat.mod_eq_of_lt (by omega)
            omega
        rw [hQ.periodic.semigrpOp_eq_zero_of_support r.1 k i₀ hx hQ.eta_eq_zero_outside hne_mod]
        simp
      · intro hnot; exact (hnot (Finset.mem_univ r₀)).elim
    rw [hsum, hxk]
    have hpow_split : (θ ^ t)⁻¹ * θ ^ k.1 = (θ ^ (t - k.1))⁻¹ := by
      have htk_add : t - k.1 + k.1 = t := Nat.sub_add_cancel (le_of_lt k.2)
      have hpow_t : θ ^ t = θ ^ (t - k.1) * θ ^ k.1 := by
        rw [← pow_add, htk_add]
      rw [hpow_t, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero k.1 hθ_ne), mul_one]
    calc
      (θ ^ t)⁻¹ * (semigrpOp P (t - k.1) η x : ℂ) *
          (θ ^ k.1 * complexMeasurePair P 0 ν (fun y ↦ h (some y))) =
        complexMeasurePair P 0 ν (fun y ↦ h (some y)) *
          (((θ ^ t)⁻¹ * θ ^ k.1) * (semigrpOp P (t - k.1) η x : ℂ)) := by ring
      _ = complexMeasurePair P 0 ν (fun y ↦ h (some y)) *
          ((θ ^ (t - k.1))⁻¹ * (semigrpOp P (t - k.1) η x : ℂ)) := by
        rw [hpow_split]

/-- **Corollary 4.1, Part 2 (real nonnegative eigenvalue specialization)**
(`\label{cor:periodic-spectral-gap}`, `\eqref{eq:thm-spectre}`, lines 624–630):
If in addition `\theta` is real and nonnegative (`\theta.im = 0 ∧ 0 ≤ \theta.re`), then
`\theta = \theta_0` and `h(x) = \nu(h|_E) \sum_{i = 0}^{t - 1} \theta_0^{-i} P_i \eta(x)` for all
`x ∈ E`. -/
theorem cor_periodic_spectral_gap_part2_of_real_nonneg {P : Kernel E E} {t : ℕ}
    {A : Fin t → Set E} {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none = 0)
    (hpair : ∃ i : Fin t, complexMeasurePair P i.1 ν (fun y ↦ h (some y)) ≠ 0)
    (hθ_im : θ.im = 0) (hθ_re : 0 ≤ θ.re) :
    θ = (θ₀ : ℂ) ∧
      complexMeasurePair P 0 ν (fun y ↦ h (some y)) ≠ 0 ∧
      ∀ x : E,
        h (some x) =
          complexMeasurePair P 0 ν (fun y ↦ h (some y)) *
            ∑ i : Fin t, ((θ₀ : ℂ) ^ i.1)⁻¹ * (semigrpOp P i.1 η x : ℂ) := by
  rcases cor_periodic_spectral_gap_part2 hQ hh heig hnone hpair with
    ⟨⟨_, hnorm, _⟩, hpair0, hform⟩
  have hθ_eq_re : (θ.re : ℂ) = θ := Complex.ext rfl hθ_im.symm
  have hθ : θ = (θ₀ : ℂ) := by
    rw [← hθ_eq_re]
    congr 1
    calc
      θ.re = ‖(θ.re : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_of_nonneg hθ_re]
      _ = ‖θ‖ := by rw [hθ_eq_re]
      _ = θ₀ := hnorm
  refine ⟨hθ, hpair0, fun x ↦ ?_⟩
  simpa [hθ] using hform x

/-! ### Part 3: Concrete `2`-Periodic Counterexample on `Fin 2` for Unrepaired Part 2 -/

/-- Deterministic `2`-periodic transition kernel `0 ↦ 1 ↦ 0` on `Fin 2`. -/
noncomputable def twoCycleKernel : Kernel (Fin 2) (Fin 2) :=
  Kernel.deterministic (fun x : Fin 2 ↦ x + 1) (measurable_of_finite _)

/-- Cyclic partition `A_0 = {0}`, `A_1 = {1}` of `Fin 2`. -/
def twoCyclePart (i : Fin 2) : Set (Fin 2) :=
  {i}

/-- Indicator function `1_{A_0}` on `Fin 2` serving as both `V` and `\eta` on `Fin 2`. -/
def twoCycleEta (x : Fin 2) : ℝ :=
  if x = 0 then 1 else 0

/-- Alternating eigenfunction `h(∂) = 0`, `h(0) = 1`, `h(1) = -1` on `Option (Fin 2)`. -/
def twoCycleEigenfun : Option (Fin 2) → ℂ
  | none => 0
  | some x => if x = 0 then 1 else -1

private theorem twoCycleKernel_apply (x : Fin 2) :
    twoCycleKernel x = Measure.dirac (x + 1) := by
  rfl

private theorem twoCycleKernel_pow_two_mul_zero (k : ℕ) :
    ((twoCycleKernel ^ (k * 2)) (0 : Fin 2)) = Measure.dirac (0 : Fin 2) := by
  induction k with
  | zero =>
    rw [Nat.zero_mul, pow_zero, Kernel.one_def, Kernel.id_apply]
  | succ k ih =>
    have hstep1 : ((twoCycleKernel ^ (k * 2 + 1)) (0 : Fin 2)) = Measure.dirac (1 : Fin 2) := by
      have hpow1 : (twoCycleKernel ^ (k * 2 + 1) : Kernel (Fin 2) (Fin 2)) =
          twoCycleKernel ∘ₖ (twoCycleKernel ^ (k * 2)) := by
        rw [Nat.add_comm (k * 2) 1, pow_add, pow_one]; rfl
      ext s hs
      rw [hpow1, Kernel.comp_apply' _ _ _ hs, ih,
        lintegral_dirac' _ (twoCycleKernel.measurable_coe hs)]
      rfl
    have hstep2 : ((twoCycleKernel ^ ((k + 1) * 2)) (0 : Fin 2)) = Measure.dirac (0 : Fin 2) := by
      have hpow2 : (twoCycleKernel ^ ((k + 1) * 2) : Kernel (Fin 2) (Fin 2)) =
          twoCycleKernel ∘ₖ (twoCycleKernel ^ (k * 2 + 1)) := by
        have hEq : (k + 1) * 2 = 1 + (k * 2 + 1) := by ring
        rw [hEq, pow_add, pow_one]; rfl
      ext s hs
      rw [hpow2, Kernel.comp_apply' _ _ _ hs, hstep1,
        lintegral_dirac' _ (twoCycleKernel.measurable_coe hs)]
      rfl
    exact hstep2

private theorem isSubMarkovKernel_twoCycleKernel :
    IsSubMarkovKernel twoCycleKernel := by
  rw [isSubMarkovKernel_iff]
  intro x
  rw [twoCycleKernel_apply, Measure.dirac_apply' _ MeasurableSet.univ]
  simp

/-- The `2`-periodic deterministic cycle `twoCycleKernel` on `Fin 2` satisfies
`HasAperiodicQEstimate` with `t = 2`, `\theta_0 = 1`, `C_Q = 0`, `\alpha = 1 / 2`, and
`\nu = \delta_0`. -/
theorem hasAperiodicQEstimate_twoCycle :
    HasAperiodicQEstimate twoCycleKernel 2 twoCyclePart twoCycleEta twoCycleEta
      (Measure.dirac (0 : Fin 2)) 1 0 (1 / 2) 1 where
  periodic := {
    subMarkov := isSubMarkovKernel_twoCycleKernel
    period_pos := by decide
    measurableSet_part := fun _ ↦ MeasurableSet.of_discrete
    pairwise_disjoint := fun i j hij ↦ Set.disjoint_singleton.mpr hij
    iUnion_eq_univ := by
      ext x
      fin_cases x <;> simp [twoCyclePart]
    step_periodic := fun i j x hx ↦ by
      rw [twoCyclePart, Set.mem_singleton_iff] at hx
      rw [hx, twoCycleKernel_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Measure.dirac_apply' _ MeasurableSet.univ]
      fin_cases i <;> fin_cases j <;> simp [twoCyclePart]
  }
  measurable_V := measurable_of_finite _
  one_le_V := fun x hx ↦ by
    change x ∈ ({(0 : Fin 2)} : Set (Fin 2)) at hx
    rw [Set.mem_singleton_iff] at hx
    simp [twoCycleEta, hx]
  V_eq_zero_outside := fun x hx ↦ by
    change x ∉ ({(0 : Fin 2)} : Set (Fin 2)) at hx
    rw [Set.mem_singleton_iff] at hx
    simp [twoCycleEta, hx]
  integrable_V_pow := fun m x ↦
    isSubMarkovKernel_twoCycleKernel.integrable_of_bdd m x (measurable_of_finite _) (M := 1)
      fun y ↦ by fin_cases y <;> simp [twoCycleEta]
  theta0_pos := zero_lt_one
  theta0_le_one := le_rfl
  C_Q_nonneg := le_rfl
  alpha_pos := by norm_num
  alpha_lt_one := by norm_num
  measurable_eta := measurable_of_finite _
  eta_nonneg := fun x ↦ by fin_cases x <;> simp [twoCycleEta]
  eta_eq_zero_outside := fun x hx ↦ by
    change x ∉ ({(0 : Fin 2)} : Set (Fin 2)) at hx
    rw [Set.mem_singleton_iff] at hx
    simp [twoCycleEta, hx]
  exists_eta_pos := ⟨0, rfl, by simp [twoCycleEta]⟩
  etaRatioBound_nonneg := zero_le_one
  eta_le_mul_V := fun x _ ↦ by simp
  isProb_nu := Measure.dirac.isProbabilityMeasure
  nu_support_A0 := by
    rw [Measure.dirac_apply' _ MeasurableSet.of_discrete]
    simp [twoCyclePart]
  integrable_V_nu := by
    have : IsProbabilityMeasure (Measure.dirac (0 : Fin 2)) := Measure.dirac.isProbabilityMeasure
    exact Integrable.of_bound (measurable_of_finite _).aestronglyMeasurable 1
      (Eventually.of_forall fun y ↦ by fin_cases y <;> simp [twoCycleEta])
  nu_eta_pos := by
    rw [integral_dirac' _ _ (measurable_of_finite _).stronglyMeasurable]
    simp [twoCycleEta]
  q_estimate := fun f hf _ k x hx ↦ by
    change x ∈ ({(0 : Fin 2)} : Set (Fin 2)) at hx
    rw [Set.mem_singleton_iff] at hx
    subst hx
    rw [qStepOp_def, semigrpOp_def, twoCycleKernel_pow_two_mul_zero k,
      integral_dirac' f 0 hf.stronglyMeasurable]
    simp [twoCycleEta]

/-- **Counterexample to unrepaired Corollary 4.1(2)** (`note_periodic_2022_10_21.tex`, lines
624–630): on `E = Fin 2` with period `t = 2` and `\theta_0 = 1`, the function `twoCycleEigenfun`
belongs to `\hat{\mathcal{B}}_V`, satisfies `\hat{P}_1 h = \theta h` with `\theta = -1`,
`h(∂) = 0`, and `\nu P_0(h|_E) = 1 ≠ 0`, yet `\theta = -1 ≠ 1 = \theta_0`. -/
theorem cor_periodic_spectral_gap_part2_counterexample :
    memHatBV twoCycleKernel 2 twoCyclePart twoCycleEta twoCycleEigenfun ∧
      (∀ z : Option (Fin 2),
        hatSemigrpOp twoCycleKernel 1 twoCycleEigenfun z = (-1 : ℂ) * twoCycleEigenfun z) ∧
      twoCycleEigenfun none = 0 ∧
      complexMeasurePair twoCycleKernel 0 (Measure.dirac (0 : Fin 2))
        (fun y ↦ twoCycleEigenfun (some y)) = 1 ∧
      (-1 : ℂ) ≠ ((1 : ℝ) : ℂ) := by
  have hQ := hasAperiodicQEstimate_twoCycle
  refine ⟨?_, ?_, rfl, ?_, by norm_num⟩
  · refine ⟨1, zero_lt_one, ?_, ?_⟩
    · refine hQ.memBV_of_abs_le_one (measurable_of_finite _) fun x ↦ ?_
      fin_cases x <;> simp [twoCycleEigenfun]
    · refine hQ.memBV_of_abs_le_one (measurable_of_finite _) fun x ↦ ?_
      fin_cases x <;> simp [twoCycleEigenfun]
  · intro z
    cases z with
    | none => simp [twoCycleEigenfun]
    | some x =>
      rw [hatSemigrpOp_some]
      have hnone0 : twoCycleEigenfun none = 0 := rfl
      rw [hnone0, zero_mul, add_zero, complexSemigrpOp_def, semigrpOp_one, semigrpOp_one,
        twoCycleKernel_apply,
        integral_dirac' _ _ (measurable_of_finite _).stronglyMeasurable,
        integral_dirac' _ _ (measurable_of_finite _).stronglyMeasurable]
      fin_cases x <;> simp [twoCycleEigenfun]
  · rw [complexMeasurePair_zero twoCycleKernel (Measure.dirac (0 : Fin 2))
      (measurable_of_finite _) (measurable_of_finite _),
      integral_dirac' _ _ (measurable_of_finite _).stronglyMeasurable,
      integral_dirac' _ _ (measurable_of_finite _).stronglyMeasurable]
    simp [twoCycleEigenfun]

/-! ### Part 4: Corollary 4.1, Part 3 (`\label{cor:periodic-spectral-gap}`) -/

/-- **Corollary 4.1, Part 3** (`\label{cor:periodic-spectral-gap}`, lines 631–633 & 668–674):
Under the assumptions of Theorem 3.1, if `h ∈ \hat{\mathcal{B}}_V` satisfies
`\hat{P}_1 h = \theta h` with `h(∂) = 0`, `h` is not identically zero (`∃ z, h z ≠ 0`), and
`\nu P_i(h|_E) = 0` for all `i ∈ {0, ..., t - 1}`, then `‖\theta‖^t ≤ \theta_0^t \alpha` and
`‖\theta‖ ≤ \theta_0 \alpha^{1 / t}`. -/
theorem cor_periodic_spectral_gap_part3 {P : Kernel E E} {t : ℕ} {A : Fin t → Set E}
    {V η : E → ℝ} {ν : Measure E} {θ₀ C_Q α etaRatioBound : ℝ}
    (hQ : HasAperiodicQEstimate P t A V η ν θ₀ C_Q α etaRatioBound)
    {h : Option E → ℂ} (hh : memHatBV P t A V h) {θ : ℂ}
    (heig : ∀ z : Option E, hatSemigrpOp P 1 h z = θ * h z) (hnone : h none = 0)
    (hne : ∃ z : Option E, h z ≠ 0)
    (hpair : ∀ i : Fin t, complexMeasurePair P i.1 ν (fun y ↦ h (some y)) = 0) :
    ‖θ‖ ^ t ≤ θ₀ ^ t * α ∧ ‖θ‖ ≤ θ₀ * α ^ ((t : ℝ)⁻¹) := by
  have heig_m : ∀ (m : ℕ) (x : E),
      complexSemigrpOp P m (fun y ↦ h (some y)) x = θ ^ m * h (some x) :=
    eigenfunction_complexSemigrpOp_of_none_eq_zero hh heig hnone
  obtain ⟨x, hx_ne⟩ : ∃ x : E, h (some x) ≠ 0 := by
    rcases hne with ⟨none | x, hz⟩
    · exact (hz hnone).elim
    · exact ⟨x, hz⟩
  rcases hh with ⟨a, ha, hre, him⟩
  rcases hQ.periodic.exists_mem x with ⟨k, hx⟩
  let j₀ : Fin t := ⟨0, hQ.periodic.period_pos⟩
  have hθt_pos : 0 < θ₀ ^ t := pow_pos hQ.theta0_pos t
  have hden_pos : 0 < θ₀ ^ t * α := mul_pos hθt_pos hQ.alpha_pos
  have hnorm_hx_pos : 0 < ‖h (some x)‖ := norm_pos_iff.mpr hx_ne
  let C₀ : ℝ := 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - k.1) V x
  let q : ℝ := ‖θ‖ ^ t / (θ₀ ^ t * α)
  have hq_bound : ∀ m : ℕ, q ^ (m + 1) ≤ C₀ / (α * ‖h (some x)‖) := fun m ↦ by
    have hest := thm_eta_periodic_complex hQ ha hre him
      (Nat.succ_le_succ (Nat.zero_le m)) j₀ k hx
    have hpair_zero : complexMeasurePair P (k.1 + j₀.1) ν (fun y ↦ h (some y)) = 0 := by
      simpa [j₀] using hpair k
    rw [hpair_zero, mul_zero, sub_zero, heig_m ((m + 1) * t + j₀.1) x] at hest
    change ‖((θ₀ : ℂ) ^ ((m + 1) * t + 0))⁻¹ * (θ ^ ((m + 1) * t + 0) * h (some x))‖ ≤
      2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ (m + 1 - 1) *
        semigrpOp P (t - k.1) V x at hest
    rw [Nat.add_zero, Nat.add_sub_cancel, norm_mul, norm_mul, norm_inv, norm_pow, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hQ.theta0_pos.le,
      Nat.mul_comm (m + 1) t, pow_mul, pow_mul] at hest
    have hα_pow_pos : 0 < α ^ (m + 1) := pow_pos hQ.alpha_pos (m + 1)
    have hlhs_eq :
        ((θ₀ ^ t) ^ (m + 1))⁻¹ * ((‖θ‖ ^ t) ^ (m + 1) * ‖h (some x)‖) =
          q ^ (m + 1) * (α ^ (m + 1) * ‖h (some x)‖) := by
      dsimp [q]
      rw [div_pow, mul_pow, div_eq_mul_inv, mul_inv]
      calc
        ((θ₀ ^ t) ^ (m + 1))⁻¹ * ((‖θ‖ ^ t) ^ (m + 1) * ‖h (some x)‖) =
          (‖θ‖ ^ t) ^ (m + 1) * ((θ₀ ^ t) ^ (m + 1))⁻¹ *
            ((α ^ (m + 1))⁻¹ * α ^ (m + 1)) * ‖h (some x)‖ := by
          rw [inv_mul_cancel₀ hα_pow_pos.ne', mul_one]; ring
        _ = (‖θ‖ ^ t) ^ (m + 1) * (((θ₀ ^ t) ^ (m + 1))⁻¹ * (α ^ (m + 1))⁻¹) *
            (α ^ (m + 1) * ‖h (some x)‖) := by ring
    have hrhs_eq :
        2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ m * semigrpOp P (t - k.1) V x =
          (C₀ / (α * ‖h (some x)‖)) * (α ^ (m + 1) * ‖h (some x)‖) := by
      dsimp [C₀]
      rw [pow_succ, div_eq_mul_inv, mul_inv]
      calc
        2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * α ^ m * semigrpOp P (t - k.1) V x =
          2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - k.1) V x * α ^ m *
            (α⁻¹ * α) * (‖h (some x)‖⁻¹ * ‖h (some x)‖) := by
          rw [inv_mul_cancel₀ hQ.alpha_pos.ne', inv_mul_cancel₀ hnorm_hx_pos.ne',
            mul_one, mul_one]
          ring
        _ = 2 * a⁻¹ * cPrimeQ t V ν θ₀ C_Q α etaRatioBound * semigrpOp P (t - k.1) V x *
            (α⁻¹ * ‖h (some x)‖⁻¹) * (α ^ m * α * ‖h (some x)‖) := by ring
    rw [hlhs_eq, hrhs_eq] at hest
    exact le_of_mul_le_mul_right hest (mul_pos hα_pow_pos hnorm_hx_pos)
  have hq_le_one : q ≤ 1 := by
    by_contra hgt
    have h1lt : 1 < q := lt_of_not_ge hgt
    have htend_top : Tendsto (fun m : ℕ ↦ q ^ (m + 1)) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt h1lt).comp (tendsto_add_atTop_nat 1)
    rcases (htend_top.eventually_gt_atTop (C₀ / (α * ‖h (some x)‖))).exists with ⟨m, hm⟩
    exact not_le_of_gt hm (hq_bound m)
  have hpow_le : ‖θ‖ ^ t ≤ θ₀ ^ t * α := (div_le_one hden_pos).mp hq_le_one
  refine ⟨hpow_le, ?_⟩
  have ht_ne : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hQ.periodic.period_pos.ne'
  calc
    ‖θ‖ = (‖θ‖ ^ t) ^ ((t : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg θ),
        mul_inv_cancel₀ ht_ne, Real.rpow_one]
    _ ≤ (θ₀ ^ t * α) ^ ((t : ℝ)⁻¹) :=
      Real.rpow_le_rpow (pow_nonneg (norm_nonneg θ) t) hpow_le
        (inv_nonneg.mpr (Nat.cast_nonneg t))
    _ = (θ₀ ^ t) ^ ((t : ℝ)⁻¹) * α ^ ((t : ℝ)⁻¹) :=
      Real.mul_rpow hθt_pos.le hQ.alpha_pos.le
    _ = θ₀ * α ^ ((t : ℝ)⁻¹) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hQ.theta0_pos.le,
        mul_inv_cancel₀ ht_ne, Real.rpow_one]

end Papers.arxiv_2211_02706

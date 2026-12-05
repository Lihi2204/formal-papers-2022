module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitchell Black, Ehsan Arabi, Dimitra
   Panagou, "Fixed-Time Parameter Adaptation for Safe Control Synthesis", arXiv:2204.10453 (v2),
   https://arxiv.org/abs/2204.10453. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Finite- and Fixed-Time Stability, Bi-Power Integral Bounds, and Perturbation Estimates

This module formalizes, under standard Lean axioms, the autonomous finite-time and fixed-time
stability definitions, Polyakov and Parsegov–Polyakov–Shcherbakov bi-power differential comparison
and Lyapunov theorems, Garg–Panagou perturbed bi-power integral bounds and sublevel-entry theorems,
and the Euclidean bi-power perturbation product inequality from Mitchell Black, Ehsan Arabi, and
Dimitra Panagou, *"Fixed-Time Parameter Adaptation for Safe Control Synthesis"*,
`arXiv:2204.10453v2`. See `Papers/arxiv_2204_10453/README.md` for detailed formalization notes.

## Main declarations

1. **Finite- and fixed-time stability predicates**: `IsSettlingTimeFunction`,
   `IsGloballyFiniteTimeStable`, `IsFixedTimeStable`, `IsFixedTimeStableWithBound`.
2. **Scalar bi-power differential comparison & Lyapunov fixed-time stability**:
   `polyakovTimeBound`, `parsegovTimeBound`, `parsegovTimeBound_lt_polyakovTimeBound_symm`,
   `antitoneOn_of_pos_hasDerivWithinAt_nonpos`, `eq_zero_of_bipower_hasDerivWithinAt`,
   `fxts_of_lyapunov_conditions`, `isFixedTimeStable_of_lyapunov_conditions`,
   `le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt`, `fxts_of_symm_lyapunov_conditions`,
   `symm_bipower_swapped_constants_counterexample`.
3. **Perturbed bi-power integral bounds & unit-sublevel entry**: `robustFxtsIntegral`,
   `robustFxtsK1`, `robustFxtsK2`, `robustFxtsIntegral_le_of_abs_lt`,
   `robustFxtsIntegral_le_of_nonpos`, `robustFxts_discriminant_neg_witness`,
   `robustFxtsIntegral_le_of_ge`, `le_one_of_perturbed_bipower_lt`,
   `le_one_of_perturbed_bipower_ge`, `perturbed_bipower_ge_not_invariant_of_le_one`.
4. **Euclidean bi-power perturbation product inequality**: `perturbationProduct`,
   `perturbationProduct_ge`, `perturbationProduct_ge_fin2_witness`.

## Source correspondence

- `root_colorless.tex` (`arXiv:2204.10453v2`), Section 2:
  - Definition 2 (Eq. (6); finite-time stability predicate retained from `v1`):
    `IsSettlingTimeFunction`, `IsGloballyFiniteTimeStable`, `IsFixedTimeStable`,
    `IsFixedTimeStableWithBound`.
  - Theorem 1 (Eqs. (7)–(8)): `polyakovTimeBound`, `eq_zero_of_bipower_hasDerivWithinAt`,
    `fxts_of_lyapunov_conditions`, `isFixedTimeStable_of_lyapunov_conditions`.
- Section 3 (Theorem 2, Eq. (12); Corollary 1, Eqs. (17)–(19)): `parsegovTimeBound`,
  `le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt`, `fxts_of_symm_lyapunov_conditions`,
  `symm_bipower_swapped_constants_counterexample`.
- Section 4:
  - Lemma 2 (Euclidean perturbation product inequality; proof omitted in `v2`, appeared in `v1`
    Appendix A): `perturbationProduct`, `perturbationProduct_ge`,
    `perturbationProduct_ge_fin2_witness`.
  - Theorem 3 (Eqs. (21)–(27)) and the Garg–Panagou perturbed bi-power integral bounds (stated as
    Lemma 2 in `v1`, cited via Garg & Panagou 2021 in `v2`): `robustFxtsIntegral`, `robustFxtsK1`,
    `robustFxtsK2`, `robustFxtsIntegral_le_of_abs_lt`, `robustFxtsIntegral_le_of_nonpos`,
    `robustFxts_discriminant_neg_witness`, `robustFxtsIntegral_le_of_ge`,
    `le_one_of_perturbed_bipower_lt`, `le_one_of_perturbed_bipower_ge`,
    `perturbed_bipower_ge_not_invariant_of_le_one`.
-/

@[expose] public section

open Filter intervalIntegral MeasureTheory Metric Real Set
open scoped Topology

namespace Papers.arxiv_2204_10453

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

/-! ## 1. Finite- and Fixed-Time Stability Predicates -/

/-- Settling-time function `T` for $\dot{x} = f(x)$ on $\mathbb{R}^n$: `0 ≤ T x₀` and every global
forward trajectory starting at `x₀` vanishes identically for `t ≥ T x₀`. -/
def IsSettlingTimeFunction {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x₀, 0 ≤ T x₀ ∧ ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0

/-- Definitional equality for `IsSettlingTimeFunction`. -/
theorem isSettlingTimeFunction_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsSettlingTimeFunction f T = (∀ x₀, 0 ≤ T x₀ ∧
      ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0) := rfl

@[simp, grind =]
theorem isSettlingTimeFunction_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsSettlingTimeFunction f T ↔ ∀ x₀, 0 ≤ T x₀ ∧
      ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0 := Iff.rfl

/-- Global finite-time stability of `0` for $\dot{x} = f(x)$ on $\mathbb{R}^n$ with settling-time
function `T`: Lyapunov stability at `0` plus `IsSettlingTimeFunction f T`. -/
def IsGloballyFiniteTimeStable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (T : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ODE.IsLyapunovStableOn f Set.univ 0 ∧ IsSettlingTimeFunction f T

/-- Definitional equality for `IsGloballyFiniteTimeStable`. -/
theorem isGloballyFiniteTimeStable_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (T : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsGloballyFiniteTimeStable f T =
      (ODE.IsLyapunovStableOn f Set.univ 0 ∧ IsSettlingTimeFunction f T) := rfl

@[simp, grind =]
theorem isGloballyFiniteTimeStable_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {T : EuclideanSpace ℝ (Fin n) → ℝ} :
    IsGloballyFiniteTimeStable f T ↔ ODE.IsLyapunovStableOn f Set.univ 0 ∧
      (∀ x₀, 0 ≤ T x₀ ∧
        ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0) := by
  rw [isGloballyFiniteTimeStable_def, isSettlingTimeFunction_iff]

/-- Fixed-time stability of `0` for $\dot{x} = f(x)$ on $\mathbb{R}^n$: global finite-time
stability with a settling-time function uniformly bounded above by some `Tb > 0`. -/
def IsFixedTimeStable {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ T, IsGloballyFiniteTimeStable f T ∧ ∃ Tb > 0, ∀ x₀, T x₀ ≤ Tb

/-- Definitional equality for `IsFixedTimeStable`. -/
theorem isFixedTimeStable_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsFixedTimeStable f = (∃ T, IsGloballyFiniteTimeStable f T ∧ ∃ Tb > 0, ∀ x₀, T x₀ ≤ Tb) := rfl

@[simp, grind =]
theorem isFixedTimeStable_iff {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsFixedTimeStable f ↔
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, (ODE.IsLyapunovStableOn f Set.univ 0 ∧
        ∀ x₀, 0 ≤ T x₀ ∧
          ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0) ∧
        ∃ Tb > 0, ∀ x₀, T x₀ ≤ Tb := by
  simp only [isFixedTimeStable_def, isGloballyFiniteTimeStable_iff]

/-- Fixed-time stability of `0` for $\dot{x} = f(x)$ on $\mathbb{R}^n$ with explicit positive
uniform settling-time bound `Tb > 0`. -/
def IsFixedTimeStableWithBound {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Tb : ℝ) : Prop :=
  0 < Tb ∧ ∃ T, IsGloballyFiniteTimeStable f T ∧ ∀ x₀, T x₀ ≤ Tb

/-- Definitional equality for `IsFixedTimeStableWithBound`. -/
theorem isFixedTimeStableWithBound_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Tb : ℝ) :
    IsFixedTimeStableWithBound f Tb =
      (0 < Tb ∧ ∃ T, IsGloballyFiniteTimeStable f T ∧ ∀ x₀, T x₀ ≤ Tb) := rfl

@[simp, grind =]
theorem isFixedTimeStableWithBound_iff {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Tb : ℝ} :
    IsFixedTimeStableWithBound f Tb ↔ 0 < Tb ∧
      ∃ T : EuclideanSpace ℝ (Fin n) → ℝ, (ODE.IsLyapunovStableOn f Set.univ 0 ∧
        ∀ x₀, 0 ≤ T x₀ ∧
          ∀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → ∀ t, T x₀ ≤ t → x t = 0) ∧
        ∀ x₀, T x₀ ≤ Tb := by
  simp only [isFixedTimeStableWithBound_def, isGloballyFiniteTimeStable_iff]

namespace IsSettlingTimeFunction
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T T' : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Pointwise nonnegativity of a settling-time function. -/
theorem nonneg (hT : IsSettlingTimeFunction f T) (x₀ : EuclideanSpace ℝ (Fin n)) : 0 ≤ T x₀ :=
  (hT x₀).1

/-- Every global forward trajectory vanishes at and after `T x₀`. -/
theorem eq_zero (hT : IsSettlingTimeFunction f T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) {t : ℝ}
    (ht : T x₀ ≤ t) : x t = 0 := (hT x₀).2 x hx t ht

/-- Pointwise dominating functions remain valid settling-time functions. -/
theorem mono (hT : IsSettlingTimeFunction f T) (hle : ∀ x₀, T x₀ ≤ T' x₀) :
    IsSettlingTimeFunction f T' :=
  fun x₀ ↦ ⟨(hT.nonneg x₀).trans (hle x₀), fun _ hx _ ht ↦ hT.eq_zero hx ((hle x₀).trans ht)⟩

/-- Every global forward trajectory converges to `0` as `t → +∞`. -/
theorem tendsto_zero (hT : IsSettlingTimeFunction f T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) :
    Tendsto x atTop (𝓝 0) :=
  tendsto_const_nhds.congr' <| by
    filter_upwards [eventually_ge_atTop (T x₀)] with t ht; exact (hT.eq_zero hx ht).symm

/-- Any global forward trajectory forces the origin to be an equilibrium (`f 0 = 0`). -/
theorem apply_zero_eq_zero (hT : IsSettlingTimeFunction f T) {x₀ : EuclideanSpace ℝ (Fin n)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} (hx : ODE.IsGlobalForwardODESol f Set.univ x₀ x) :
    f 0 = 0 := by
  have ht_pos : 0 < T x₀ + 1 := by linarith [hT.nonneg x₀]
  have hd_ode : HasDerivAt x (f 0) (T x₀ + 1) := by
    simpa only [hT.eq_zero hx (by linarith : T x₀ ≤ T x₀ + 1)] using hx.hasDerivAt ht_pos
  have hd_zero : HasDerivAt x 0 (T x₀ + 1) :=
    (hasDerivAt_const (T x₀ + 1) (0 : EuclideanSpace ℝ (Fin n))).congr_of_eventuallyEq <| by
      filter_upwards [Ioi_mem_nhds (by linarith : T x₀ < T x₀ + 1)] with s hs
      exact hT.eq_zero hx hs.le
  exact hd_ode.unique hd_zero
end IsSettlingTimeFunction

namespace IsGloballyFiniteTimeStable
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {T T' : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Lyapunov stability component of global finite-time stability. -/
theorem isLyapunovStableOn (h : IsGloballyFiniteTimeStable f T) :
    ODE.IsLyapunovStableOn f Set.univ 0 := h.1

/-- Settling-time component of global finite-time stability. -/
theorem isSettlingTimeFunction (h : IsGloballyFiniteTimeStable f T) :
    IsSettlingTimeFunction f T := h.2

/-- Enlarging the settling-time map preserves `IsGloballyFiniteTimeStable`. -/
theorem mono (h : IsGloballyFiniteTimeStable f T) (hle : ∀ x₀, T x₀ ≤ T' x₀) :
    IsGloballyFiniteTimeStable f T' := ⟨h.1, h.2.mono hle⟩

/-- Global finite-time stability implies asymptotic stability of `0` on `Set.univ`. -/
theorem isAsympStableOn (h : IsGloballyFiniteTimeStable f T) : ODE.IsAsympStableOn f Set.univ 0 :=
  ⟨h.1, 1, zero_lt_one, fun _ _ _ _ hx ↦ h.2.tendsto_zero hx⟩
end IsGloballyFiniteTimeStable

namespace IsFixedTimeStableWithBound
variable {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Tb Tb' : ℝ}

/-- Positivity of the uniform settling-time bound `Tb`. -/
theorem pos (h : IsFixedTimeStableWithBound f Tb) : 0 < Tb := h.1

/-- Forgetting the explicit bound yields `IsFixedTimeStable f`. -/
theorem isFixedTimeStable (h : IsFixedTimeStableWithBound f Tb) : IsFixedTimeStable f :=
  let ⟨hTb, T, hFTS, hle⟩ := h; ⟨T, hFTS, Tb, hTb, hle⟩

/-- Enlarging the uniform upper bound preserves `IsFixedTimeStableWithBound`. -/
theorem mono (h : IsFixedTimeStableWithBound f Tb) (hle : Tb ≤ Tb') :
    IsFixedTimeStableWithBound f Tb' :=
  let ⟨hTb, T, hFTS, hbound⟩ := h; ⟨hTb.trans_le hle, T, hFTS, fun x₀ ↦ (hbound x₀).trans hle⟩

/-- Under `IsFixedTimeStableWithBound f Tb`, `fun _ ↦ Tb` is a global finite-time settling map. -/
theorem isGloballyFiniteTimeStable_const (h : IsFixedTimeStableWithBound f Tb) :
    IsGloballyFiniteTimeStable f (fun _ ↦ Tb) :=
  let ⟨_, _, hFTS, hbound⟩ := h; hFTS.mono hbound
end IsFixedTimeStableWithBound

/-! ## 2. Scalar Bi-Power Differential Inequality Comparison & Lyapunov Fixed-Time Stability -/

/-- Polyakov's bi-power fixed-time settling bound `1 / (c₁ * (γ₁ - 1)) + 1 / (c₂ * (1 - γ₂))`. -/
noncomputable def polyakovTimeBound (c₁ c₂ γ₁ γ₂ : ℝ) : ℝ :=
  1 / (c₁ * (γ₁ - 1)) + 1 / (c₂ * (1 - γ₂))

/-- Definitional equality for `polyakovTimeBound`. -/
theorem polyakovTimeBound_def (c₁ c₂ γ₁ γ₂ : ℝ) :
    polyakovTimeBound c₁ c₂ γ₁ γ₂ = 1 / (c₁ * (γ₁ - 1)) + 1 / (c₂ * (1 - γ₂)) := rfl

/-- Positivity of `polyakovTimeBound` for `0 < c₁`, `0 < c₂`, `1 < γ₁`, and `γ₂ < 1`. -/
theorem polyakovTimeBound_pos {c₁ c₂ γ₁ γ₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : 1 < γ₁) (hγ₂ : γ₂ < 1) :
    0 < polyakovTimeBound c₁ c₂ γ₁ γ₂ := by
  rw [polyakovTimeBound_def]
  have h1 : 0 < γ₁ - 1 := sub_pos.mpr hγ₁
  have h2 : 0 < 1 - γ₂ := sub_pos.mpr hγ₂
  positivity

/-- At symmetric exponents `1 + 1 / μ` and `1 - 1 / μ`, `polyakovTimeBound` is `μ / c₁ + μ / c₂`. -/
theorem polyakovTimeBound_symm {c₁ c₂ μ : ℝ} (hμ : μ ≠ 0) :
    polyakovTimeBound c₁ c₂ (1 + 1 / μ) (1 - 1 / μ) = μ / c₁ + μ / c₂ := by
  rw [polyakovTimeBound_def, show (1 + 1 / μ) - 1 = 1 / μ by ring,
    show 1 - (1 - 1 / μ) = 1 / μ by ring]; field_simp [hμ]

/-- Parsegov–Polyakov–Shcherbakov symmetric bi-power settling-time bound
`μ * π / (2 * √(c₁ * c₂))`. -/
noncomputable def parsegovTimeBound (c₁ c₂ μ : ℝ) : ℝ := μ * Real.pi / (2 * √(c₁ * c₂))

/-- Definitional equality for `parsegovTimeBound`. -/
theorem parsegovTimeBound_def (c₁ c₂ μ : ℝ) :
    parsegovTimeBound c₁ c₂ μ = μ * Real.pi / (2 * √(c₁ * c₂)) := rfl

/-- Positivity of `parsegovTimeBound` for `0 < c₁`, `0 < c₂`, and `0 < μ`. -/
theorem parsegovTimeBound_pos {c₁ c₂ μ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) :
    0 < parsegovTimeBound c₁ c₂ μ := by
  rw [parsegovTimeBound_def]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  positivity

/-- For `0 < c₁`, `0 < c₂`, `0 < μ`, `parsegovTimeBound` strictly improves `polyakovTimeBound` at
symmetric exponents `1 + 1 / μ` and `1 - 1 / μ`. -/
theorem parsegovTimeBound_lt_polyakovTimeBound_symm {c₁ c₂ μ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 0 < μ) :
    parsegovTimeBound c₁ c₂ μ < polyakovTimeBound c₁ c₂ (1 + 1 / μ) (1 - 1 / μ) := by
  rw [polyakovTimeBound_symm hμ.ne', parsegovTimeBound_def]
  have hsq : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  have hamgm : 2 * √(c₁ * c₂) ≤ c₁ + c₂ := by
    have hmul : √(c₁ * c₂) = √c₁ * √c₂ := Real.sqrt_mul hc₁.le c₂
    nlinarith [sq_nonneg (√c₁ - √c₂), Real.sq_sqrt hc₁.le, Real.sq_sqrt hc₂.le]
  have hrec : 2 * √(c₁ * c₂) / (c₁ * c₂) ≤ 1 / c₁ + 1 / c₂ := by
    rw [div_le_iff₀ (mul_pos hc₁ hc₂)]
    have : (1 / c₁ + 1 / c₂) * (c₁ * c₂) = c₁ + c₂ := by field_simp; ring
    linarith
  have hbound : 2 * μ * (2 * √(c₁ * c₂) / (c₁ * c₂)) ≤ 2 * μ * (1 / c₁ + 1 / c₂) :=
    mul_le_mul_of_nonneg_left hrec (by positivity)
  have hleft : 2 * μ * (2 * √(c₁ * c₂) / (c₁ * c₂)) * √(c₁ * c₂) = 4 * μ := by
    have hsq_sq : √(c₁ * c₂) ^ 2 = c₁ * c₂ := Real.sq_sqrt (mul_pos hc₁ hc₂).le
    field_simp [hsq.ne']; nlinarith [hsq_sq]
  have hright : 2 * μ * (1 / c₁ + 1 / c₂) * √(c₁ * c₂) = (μ / c₁ + μ / c₂) * (2 * √(c₁ * c₂)) := by
    ring
  have hle : 4 * μ ≤ (μ / c₁ + μ / c₂) * (2 * √(c₁ * c₂)) := by
    linarith [mul_le_mul_of_nonneg_right hbound hsq.le]
  rw [div_lt_iff₀ (mul_pos zero_lt_two hsq)]; nlinarith [Real.pi_lt_four]

private lemma lowerRightDini_le_of_hasDerivWithinAt_Ici {φ : ℝ → ℝ} {d t c : ℝ}
    (hd : HasDerivWithinAt φ d (Ici t) t) (hle : d ≤ c) :
    Real.lowerRightDini φ t ≤ (c : EReal) := by
  rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp (hd.mono Ioi_subset_Ici_self)).2]
  exact EReal.coe_le_coe_iff.mpr hle

private lemma le_add_mul_of_hasDerivWithinAt_le {Φ : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hcont : ContinuousOn Φ (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, ∃ d, HasDerivWithinAt Φ d (Ici t) t ∧ d ≤ -c) :
    Φ b + c * (b - a) ≤ Φ a := by
  have hanti : AntitoneOn (fun t ↦ Φ t + (c * t + 0)) (Icc a b) := by
    refine Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Icc a b)
      (hcont.add ((continuousOn_const.mul continuousOn_id).add continuousOn_const))
      (Set.Countable.insert a (countable_singleton b)) fun t ht ↦ ?_
    obtain ⟨d, hd, hdle⟩ := hderiv t ⟨lt_of_le_of_ne ht.1.1 fun h ↦ ht.2 (Or.inl h.symm),
      lt_of_le_of_ne ht.1.2 fun h ↦ ht.2 (Or.inr h)⟩
    rw [Real.lowerRightDini_add_linear]
    have hzero : (-c : EReal) + (c : EReal) = 0 := by
      rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero]
    exact (add_le_add_left (lowerRightDini_le_of_hasDerivWithinAt_Ici hd hdle) (c : EReal)).trans_eq
      hzero
  have hcmp := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  dsimp only at hcmp; linarith

/-- If `V : ℝ → ℝ` is continuous and nonnegative on `[a, ∞)` and admits a nonpositive right
derivative at every `t ≥ a` where `0 < V t`, then `V` is antitone on `[a, ∞)`. -/
theorem antitoneOn_of_pos_hasDerivWithinAt_nonpos {V : ℝ → ℝ} {a : ℝ}
    (hcont : ContinuousOn V (Ici a)) (hnonneg : ∀ t ∈ Ici a, 0 ≤ V t)
    (hderiv : ∀ t ∈ Ici a, 0 < V t → ∃ d, HasDerivWithinAt V d (Ici t) t ∧ d ≤ 0) :
    AntitoneOn V (Ici a) := by
  intro t₁ ht₁ t₂ ht₂ hle
  by_contra hlt; push Not at hlt
  let S : Set ℝ := {s ∈ Icc t₁ t₂ | V s ≤ V t₁}
  have hV_Icc : ContinuousOn V (Icc t₁ t₂) := hcont.mono fun _ (hs : _ ∈ Icc t₁ t₂) ↦ ht₁.trans hs.1
  have hS_closed : IsClosed S := hV_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_bdd : BddAbove S := ⟨t₂, fun _ hs ↦ hs.1.2⟩
  let tstar : ℝ := sSup S
  have htstar_mem : tstar ∈ S := hS_closed.csSup_mem ⟨t₁, left_mem_Icc.mpr hle, le_rfl⟩ hS_bdd
  have htstar_lt : tstar < t₂ :=
    lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by linarith [h ▸ htstar_mem.2]
  have hpos_after : ∀ s ∈ Ioo tstar t₂, 0 < V s := fun s hs ↦ by
    have hs_not : s ∉ S := fun hmem ↦ not_le_of_gt hs.1 (le_csSup hS_bdd hmem)
    exact (hnonneg t₁ ht₁).trans_lt <| lt_of_not_ge fun hle' ↦
      hs_not ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2.le⟩, hle'⟩
  have hcmp := le_add_mul_of_hasDerivWithinAt_le (c := 0) htstar_lt.le
    (hcont.mono fun _ (hs : _ ∈ Icc tstar t₂) ↦ ht₁.trans (htstar_mem.1.1.trans hs.1))
    fun s hs ↦ by
      obtain ⟨d, hd, hdle⟩ := hderiv s (ht₁.trans (htstar_mem.1.1.trans hs.1.le)) (hpos_after s hs)
      exact ⟨d, hd, by linarith⟩
  linarith [htstar_mem.2]

/-- **Scalar bi-power fixed-time comparison**: if `0 < c₁`, `0 < c₂`, `1 < γ₁`, `γ₂ < 1`
(generalizing `0 < γ₂ < 1`), and a continuous nonnegative function `V : ℝ → ℝ` on `[0, ∞)`
satisfies `d ≤ -c₁ * V t ^ γ₁ - c₂ * V t ^ γ₂` whenever `0 < V t`, then `V` is antitone on
`[0, ∞)` and vanishes identically for all `t ≥ polyakovTimeBound c₁ c₂ γ₁ γ₂`. -/
theorem eq_zero_of_bipower_hasDerivWithinAt {c₁ c₂ γ₁ γ₂ : ℝ} {V : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : 1 < γ₁) (hγ₂ : γ₂ < 1)
    (hcont : ContinuousOn V (Ici 0)) (hnonneg : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hderiv : ∀ t, 0 ≤ t → 0 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧ d ≤ -c₁ * V t ^ γ₁ - c₂ * V t ^ γ₂) :
    AntitoneOn V (Ici 0) ∧ ∀ t, polyakovTimeBound c₁ c₂ γ₁ γ₂ ≤ t → V t = 0 := by
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_pos_hasDerivWithinAt_nonpos hcont (fun t ht ↦ hnonneg t ht) fun t ht hpos ↦ by
      obtain ⟨d, hd, hdle⟩ := hderiv t ht hpos
      have h1 : 0 ≤ c₁ * V t ^ γ₁ := by positivity
      have h2 : 0 ≤ c₂ * V t ^ γ₂ := by positivity
      exact ⟨d, hd, by linarith⟩
  refine ⟨hanti, ?_⟩
  let t₁ : ℝ := 1 / (c₁ * (γ₁ - 1))
  let t₂ : ℝ := 1 / (c₂ * (1 - γ₂))
  have ht₁_pos : 0 < t₁ := by have : 0 < γ₁ - 1 := sub_pos.mpr hγ₁; positivity
  have ht₂_pos : 0 < t₂ := by have : 0 < 1 - γ₂ := sub_pos.mpr hγ₂; positivity
  have ht₁₂_pos : 0 < t₁ + t₂ := add_pos ht₁_pos ht₂_pos
  have hVt₁ : V t₁ ≤ 1 := by
    by_contra hgt1; push Not at hgt1
    have hVs_gt1 : ∀ s ∈ Icc 0 t₁, 1 < V s := fun s hs ↦ hgt1.trans_le (hanti hs.1 ht₁_pos.le hs.2)
    let Φ₁ : ℝ → ℝ := fun s ↦ (1 - V s ^ (1 - γ₁)) / (γ₁ - 1)
    have hΦ₁_cont : ContinuousOn Φ₁ (Icc 0 t₁) := ContinuousOn.div_const
      (continuousOn_const.sub <| (hcont.mono Icc_subset_Ici_self).rpow_const
        fun s hs ↦ Or.inl (zero_lt_one.trans (hVs_gt1 s hs)).ne') _
    have hcmp := le_add_mul_of_hasDerivWithinAt_le ht₁_pos.le hΦ₁_cont fun s hs ↦ by
      have hVp : 0 < V s := zero_lt_one.trans (hVs_gt1 s (Ioo_subset_Icc_self hs))
      obtain ⟨d, hd, hdle⟩ := hderiv s hs.1.le hVp
      have hg : HasDerivAt (fun v : ℝ ↦ (1 - v ^ (1 - γ₁)) / (γ₁ - 1)) (V s ^ (-γ₁)) (V s) := by
        convert ((Real.hasDerivAt_rpow_const (p := 1 - γ₁)
          (Or.inl hVp.ne')).const_sub 1).div_const (γ₁ - 1) using 1
        rw [show 1 - γ₁ - 1 = -γ₁ by ring]; field_simp [(sub_pos.mpr hγ₁).ne']; ring
      refine ⟨V s ^ (-γ₁) * d, hg.comp_hasDerivWithinAt s hd, ?_⟩
      have hdle1 : d ≤ -c₁ * V s ^ γ₁ := by
        have h2 : 0 ≤ c₂ * V s ^ γ₂ := by positivity
        linarith
      refine (mul_le_mul_of_nonneg_left hdle1 (Real.rpow_pos_of_pos hVp (-γ₁)).le).trans_eq ?_
      rw [mul_comm (-c₁), ← mul_assoc, ← Real.rpow_add hVp, neg_add_cancel, Real.rpow_zero, one_mul]
    have hΦ₁_t₁_pos : 0 < Φ₁ t₁ := div_pos (sub_pos.mpr <|
      (Real.rpow_lt_rpow_of_neg zero_lt_one hgt1 (by linarith)).trans_eq (Real.one_rpow _))
      (sub_pos.mpr hγ₁)
    have hΦ₁_0_lt : Φ₁ 0 < 1 / (γ₁ - 1) := by
      have hV0_pos : 0 < V 0 := zero_lt_one.trans (hVs_gt1 0 (left_mem_Icc.mpr ht₁_pos.le))
      exact (div_lt_div_iff_of_pos_right (sub_pos.mpr hγ₁)).mpr
        (by linarith [Real.rpow_pos_of_pos hV0_pos (1 - γ₁)])
    have hct₁ : c₁ * (t₁ - 0) = 1 / (γ₁ - 1) := by
      dsimp only [t₁]; rw [sub_zero]; field_simp [hc₁.ne', (sub_pos.mpr hγ₁).ne']
    linarith
  have hV_tb : V (t₁ + t₂) = 0 := by
    by_contra hne0
    have hpos_tb : 0 < V (t₁ + t₂) := lt_of_le_of_ne (hnonneg (t₁ + t₂) ht₁₂_pos.le) (Ne.symm hne0)
    have hVs_pos : ∀ s ∈ Icc t₁ (t₁ + t₂), 0 < V s :=
      fun s hs ↦ hpos_tb.trans_le (hanti (ht₁_pos.le.trans hs.1) ht₁₂_pos.le hs.2)
    let Φ₂ : ℝ → ℝ := fun s ↦ V s ^ (1 - γ₂) / (1 - γ₂)
    have hΦ₂_cont : ContinuousOn Φ₂ (Icc t₁ (t₁ + t₂)) := ContinuousOn.div_const
      ((hcont.mono fun _ (hs : _ ∈ Icc t₁ (t₁ + t₂)) ↦ ht₁_pos.le.trans hs.1).rpow_const
        fun s hs ↦ Or.inl (hVs_pos s hs).ne') _
    have hcmp := le_add_mul_of_hasDerivWithinAt_le (by linarith : t₁ ≤ t₁ + t₂) hΦ₂_cont
      fun s hs ↦ by
        have hVp : 0 < V s := hVs_pos s (Ioo_subset_Icc_self hs)
        obtain ⟨d, hd, hdle⟩ := hderiv s (ht₁_pos.le.trans hs.1.le) hVp
        have hg : HasDerivAt (fun v : ℝ ↦ v ^ (1 - γ₂) / (1 - γ₂)) (V s ^ (-γ₂)) (V s) := by
          convert (Real.hasDerivAt_rpow_const (p := 1 - γ₂)
            (Or.inl hVp.ne')).div_const (1 - γ₂) using 1
          rw [show 1 - γ₂ - 1 = -γ₂ by ring]; field_simp [(sub_pos.mpr hγ₂).ne']
        refine ⟨V s ^ (-γ₂) * d, hg.comp_hasDerivWithinAt s hd, ?_⟩
        have hdle2 : d ≤ -c₂ * V s ^ γ₂ := by
          have h1 : 0 ≤ c₁ * V s ^ γ₁ := by positivity
          linarith
        refine (mul_le_mul_of_nonneg_left hdle2 (Real.rpow_pos_of_pos hVp (-γ₂)).le).trans_eq ?_
        rw [mul_comm (-c₂), ← mul_assoc, ← Real.rpow_add hVp, neg_add_cancel, Real.rpow_zero,
          one_mul]
    have hΦ₂_tb_pos : 0 < Φ₂ (t₁ + t₂) :=
      div_pos (Real.rpow_pos_of_pos hpos_tb _) (sub_pos.mpr hγ₂)
    have hΦ₂_t₁_le : Φ₂ t₁ ≤ 1 / (1 - γ₂) := by
      have h1my2 : 0 < 1 - γ₂ := sub_pos.mpr hγ₂
      exact (div_le_div_iff_of_pos_right h1my2).mpr
        ((Real.rpow_le_rpow (hnonneg t₁ ht₁_pos.le) hVt₁ h1my2.le).trans_eq (Real.one_rpow _))
    have hct₂ : c₂ * (t₁ + t₂ - t₁) = 1 / (1 - γ₂) := by
      dsimp only [t₂]; rw [add_sub_cancel_left]; field_simp [hc₂.ne', (sub_pos.mpr hγ₂).ne']
    linarith
  intro t ht
  have ht_ge : t₁ + t₂ ≤ t := by simpa only [polyakovTimeBound_def, t₁, t₂] using ht
  have ht0 : 0 ≤ t := ht₁₂_pos.le.trans ht_ge
  exact le_antisymm ((hanti ht₁₂_pos.le ht0 ht_ge).trans_eq hV_tb) (hnonneg t ht0)

private lemma isLyapunovStableOn_of_radiallyUnbounded_antitone {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hanti : ∀ x₀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x → AntitoneOn (V ∘ x) (Ici 0)) :
    ODE.IsLyapunovStableOn f Set.univ 0 := by
  intro ε hε
  have hbdd_sub : Bornology.IsBounded {z : EuclideanSpace ℝ (Fin n) | V z ≤ 1} := by
    rw [Bornology.isBounded_def]
    exact Filter.mem_of_superset (hrad (Ioi_mem_atTop (1 : ℝ)))
      fun z (hz : 1 < V z) hle ↦ not_lt_of_ge hle hz
  let K : Set (EuclideanSpace ℝ (Fin n)) := {z | V z ≤ 1} ∩ {z | ε ≤ ‖z‖}
  have hK_compact : IsCompact K := Metric.isCompact_of_isClosed_isBounded
    ((isClosed_le hV continuous_const).inter (isClosed_le continuous_const continuous_norm))
    (hbdd_sub.subset inter_subset_left)
  by_cases hK_ne : K.Nonempty
  · obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := hK_compact.exists_isMinOn hK_ne hV.continuousOn
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
      have hnorm : ε ≤ ‖(0 : EuclideanSpace ℝ (Fin n))‖ := h0 ▸ hz₀_mem.2
      simp only [norm_zero] at hnorm; linarith
    let m : ℝ := min 1 (V z₀)
    have hm_pos : 0 < m := lt_min zero_lt_one (hV_pos z₀ hz₀_ne)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      hV.continuousAt.preimage_mem_nhds (by rw [hV0]; exact Iio_mem_nhds hm_pos)
    refine ⟨δ, hδ, fun x₀ _ hdist x hx t ht ↦ ?_⟩
    have hle : V (x t) ≤ V x₀ := by
      simpa only [Function.comp_def, hx.apply_zero] using hanti x₀ x hx le_rfl ht ht
    have hVt_lt : V (x t) < m := hle.trans_lt (hball hdist)
    rw [dist_zero_right]; by_contra hge; push Not at hge
    have hmin_le : V z₀ ≤ V (x t) := hz₀_min ⟨(hVt_lt.trans_le (min_le_left _ _)).le, hge⟩
    linarith [hVt_lt.trans_le (min_le_right 1 (V z₀))]
  · obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp <|
      hV.continuousAt.preimage_mem_nhds (by rw [hV0]; exact Iio_mem_nhds zero_lt_one)
    refine ⟨δ, hδ, fun x₀ _ hdist x hx t ht ↦ ?_⟩
    have hle : V (x t) ≤ V x₀ := by
      simpa only [Function.comp_def, hx.apply_zero] using hanti x₀ x hx le_rfl ht ht
    have hVt_le : V (x t) ≤ 1 := (hle.trans_lt (hball hdist)).le
    rw [dist_zero_right]; by_contra hge; push Not at hge
    exact hK_ne ⟨x t, hVt_le, hge⟩

private lemma fxts_of_antitone_and_zero_time {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {Tb : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop) (hTb_pos : 0 < Tb)
    (htraj : ∀ x₀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x →
      AntitoneOn (V ∘ x) (Ici 0) ∧ ∀ t, Tb ≤ t → V (x t) = 0) :
    IsFixedTimeStableWithBound f Tb := by
  have hlyap : ODE.IsLyapunovStableOn f Set.univ 0 :=
    isLyapunovStableOn_of_radiallyUnbounded_antitone hV hV0 hV_pos hrad
      fun x₀ x hx ↦ (htraj x₀ x hx).1
  refine ⟨hTb_pos, fun _ ↦ Tb, ⟨hlyap, fun x₀ ↦ ⟨hTb_pos.le, fun x hx t ht ↦ ?_⟩⟩, fun _ ↦ le_rfl⟩
  by_contra hne; exact (hV_pos (x t) hne).ne' ((htraj x₀ x hx).2 t ht)

/-- **Lyapunov fixed-time stability theorem**: if `V : EuclideanSpace ℝ (Fin n) → ℝ` is continuous,
positive definite (`V 0 = 0` and `0 < V x` for `x ≠ 0`), and radially unbounded, and along every
global forward solution `x` of $\dot{x} = f(x)$ on $\mathbb{R}^n$ at `t ≥ 0` with `x t ≠ 0` there
exists a right derivative `d` of `V ∘ x` satisfying `d ≤ -c₁ * V (x t) ^ γ₁ - c₂ * V (x t) ^ γ₂`
(`0 < c₁`, `0 < c₂`, `1 < γ₁`, `γ₂ < 1`, generalizing `0 < γ₂ < 1`), then the origin is fixed-time
stable with uniform settling bound `polyakovTimeBound c₁ c₂ γ₁ γ₂`. -/
theorem fxts_of_lyapunov_conditions {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ γ₁ γ₂ : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : 1 < γ₁) (hγ₂ : γ₂ < 1)
    (hderiv : ∀ x₀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x →
      ∀ t, 0 ≤ t → x t ≠ 0 →
        ∃ d, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
          d ≤ -c₁ * V (x t) ^ γ₁ - c₂ * V (x t) ^ γ₂) :
    IsFixedTimeStableWithBound f (polyakovTimeBound c₁ c₂ γ₁ γ₂) :=
  fxts_of_antitone_and_zero_time hV hV0 hV_pos hrad (polyakovTimeBound_pos hc₁ hc₂ hγ₁ hγ₂)
    fun x₀ x hx ↦ eq_zero_of_bipower_hasDerivWithinAt hc₁ hc₂ hγ₁ hγ₂
      (hV.comp_continuousOn hx.continuousOn)
      (fun t _ ↦ if hz : x t = 0 then by simp [hz, hV0] else (hV_pos (x t) hz).le)
      fun t ht hVp ↦ hderiv x₀ x hx t ht fun h0 ↦ by simp [h0, hV0] at hVp

/-- Existential fixed-time stability corollary of `fxts_of_lyapunov_conditions`. -/
theorem isFixedTimeStable_of_lyapunov_conditions {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ γ₁ γ₂ : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hγ₁ : 1 < γ₁) (hγ₂ : γ₂ < 1)
    (hderiv : ∀ x₀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x →
      ∀ t, 0 ≤ t → x t ≠ 0 →
        ∃ d, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
          d ≤ -c₁ * V (x t) ^ γ₁ - c₂ * V (x t) ^ γ₂) :
    IsFixedTimeStable f :=
  (fxts_of_lyapunov_conditions hV hV0 hV_pos hrad hc₁ hc₂ hγ₁ hγ₂ hderiv).isFixedTimeStable

/-- **Symmetric-exponent arctan decay & Parsegov–Polyakov–Shcherbakov bound**: for `1 < μ`,
`0 < c₁`, `0 < c₂`, if `V : ℝ → ℝ` is continuous and nonnegative on `[0, ∞)` and satisfies
`d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ)` whenever `0 < V t`, then `V` is antitone on
`[0, ∞)`, satisfies the clamped tangent upper envelope for every `Vbar ≥ V 0` and `t ≥ 0`, and
vanishes identically for all `t ≥ parsegovTimeBound c₁ c₂ μ`. -/
theorem le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt {c₁ c₂ μ : ℝ} {V : ℝ → ℝ}
    (hμ : 1 < μ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hcont : ContinuousOn V (Ici 0)) (hnonneg : ∀ t, 0 ≤ t → 0 ≤ V t)
    (hderiv : ∀ t, 0 ≤ t → 0 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ)) :
    AntitoneOn V (Ici 0) ∧
      (∀ Vbar, V 0 ≤ Vbar → ∀ t, 0 ≤ t →
        V t ≤ (√(c₂ / c₁) * Real.tan
          (max (Real.arctan (√(c₁ / c₂) * Vbar ^ (1 / μ)) - √(c₁ * c₂) / μ * t) 0)) ^ μ) ∧
      (∀ t, parsegovTimeBound c₁ c₂ μ ≤ t → V t = 0) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hanti : AntitoneOn V (Ici 0) :=
    antitoneOn_of_pos_hasDerivWithinAt_nonpos hcont (fun t ht ↦ hnonneg t ht) fun t ht hpos ↦ by
      obtain ⟨d, hd, hdle⟩ := hderiv t ht hpos
      have h1 : 0 ≤ c₁ * V t ^ (1 + 1 / μ) := by positivity
      have h2 : 0 ≤ c₂ * V t ^ (1 - 1 / μ) := by positivity
      exact ⟨d, hd, by linarith⟩
  have harctan_decay : ∀ t, 0 ≤ t → 0 < V t →
      Real.arctan (√(c₁ / c₂) * V t ^ (1 / μ)) + √(c₁ * c₂) / μ * t ≤
        Real.arctan (√(c₁ / c₂) * V 0 ^ (1 / μ)) := by
    intro t ht hVt
    have hVs_pos : ∀ s ∈ Icc 0 t, 0 < V s := fun s hs ↦ hVt.trans_le (hanti hs.1 ht hs.2)
    let r : ℝ := √(c₁ / c₂)
    let Φ : ℝ → ℝ := fun s ↦ Real.arctan (r * V s ^ (1 / μ))
    have hΦ_cont : ContinuousOn Φ (Icc 0 t) := Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.mul <| (hcont.mono Icc_subset_Ici_self).rpow_const
        fun s hs ↦ Or.inl (hVs_pos s hs).ne')
    have hcmp := le_add_mul_of_hasDerivWithinAt_le (c := √(c₁ * c₂) / μ) ht hΦ_cont fun s hs ↦ by
      have hVp : 0 < V s := hVs_pos s (Ioo_subset_Icc_self hs)
      obtain ⟨d, hd, hdle⟩ := hderiv s hs.1.le hVp
      let v : ℝ := V s
      let g' : ℝ := 1 / (1 + (r * v ^ (1 / μ)) ^ 2) * (r * ((1 / μ) * v ^ (1 / μ - 1)))
      have hg : HasDerivAt (fun w : ℝ ↦ Real.arctan (r * w ^ (1 / μ))) g' v :=
        ((Real.hasDerivAt_rpow_const (p := 1 / μ) (Or.inl hVp.ne')).const_mul r).arctan
      refine ⟨g' * d, hg.comp_hasDerivWithinAt s hd, ?_⟩
      refine (mul_le_mul_of_nonneg_left hdle (by dsimp only [g', r]; positivity)).trans_eq ?_
      have hv1 : v ^ (1 / μ - 1) * v ^ (1 + 1 / μ) = (v ^ (1 / μ)) ^ 2 := by
        rw [← Real.rpow_add hVp, ← Real.rpow_natCast, ← Real.rpow_mul hVp.le]; congr 1; ring
      have hv2 : v ^ (1 / μ - 1) * v ^ (1 - 1 / μ) = 1 := by
        rw [← Real.rpow_add hVp, show (1 / μ - 1) + (1 - 1 / μ) = 0 by ring, Real.rpow_zero]
      have hrsq : r ^ 2 = c₁ / c₂ := Real.sq_sqrt (div_nonneg hc₁.le hc₂.le)
      have hrc₂ : r * c₂ = √(c₁ * c₂) := eq_of_sq_eq_of_nonneg
        (by dsimp only [r]; positivity) (Real.sqrt_nonneg _) <| by
          rw [mul_pow, hrsq, Real.sq_sqrt (mul_pos hc₁ hc₂).le]; field_simp [hc₂.ne']
      have hden_pos : 0 < 1 + (r * v ^ (1 / μ)) ^ 2 := by positivity
      have hpoly : v ^ (1 / μ - 1) * (c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ)) =
          c₂ * (1 + (r * v ^ (1 / μ)) ^ 2) := by
        rw [mul_add, ← mul_assoc, mul_comm (v ^ (1 / μ - 1)) c₁, mul_assoc, hv1,
          ← mul_assoc, mul_comm (v ^ (1 / μ - 1)) c₂, mul_assoc, hv2, mul_one,
          show (r * v ^ (1 / μ)) ^ 2 = r ^ 2 * (v ^ (1 / μ)) ^ 2 by ring, hrsq]
        field_simp [hc₂.ne']; ring
      calc
        g' * (-c₁ * v ^ (1 + 1 / μ) - c₂ * v ^ (1 - 1 / μ)) =
            -(1 / (1 + (r * v ^ (1 / μ)) ^ 2)) * (r / μ) *
              (v ^ (1 / μ - 1) * (c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ))) := by
          dsimp only [g']; ring
        _ = -(1 / (1 + (r * v ^ (1 / μ)) ^ 2)) * (r / μ) *
              (c₂ * (1 + (r * v ^ (1 / μ)) ^ 2)) := by rw [hpoly]
        _ = -(√(c₁ * c₂) / μ) := by rw [← hrc₂]; field_simp [hden_pos.ne', hμ_pos.ne']
    simpa only [Φ, r, sub_zero] using hcmp
  refine ⟨hanti, ?_, ?_⟩
  · intro Vbar hVbar t ht
    let A : ℝ := max (Real.arctan (√(c₁ / c₂) * Vbar ^ (1 / μ)) - √(c₁ * c₂) / μ * t) 0
    have hA_nonneg : 0 ≤ A := le_max_right _ _
    have hA_lt : A < Real.pi / 2 := max_lt
      (by have : 0 ≤ √(c₁ * c₂) / μ * t := by positivity
          linarith [Real.arctan_lt_pi_div_two (√(c₁ / c₂) * Vbar ^ (1 / μ))])
      Real.pi_div_two_pos
    have htan_nonneg : 0 ≤ Real.tan A :=
      Real.tan_nonneg_of_nonneg_of_le_pi_div_two hA_nonneg hA_lt.le
    rcases eq_or_lt_of_le (hnonneg t ht) with hVt0 | hVt_pos
    · rw [← hVt0]; positivity
    · have harctan_le0 : Real.arctan (√(c₁ / c₂) * V 0 ^ (1 / μ)) ≤
          Real.arctan (√(c₁ / c₂) * Vbar ^ (1 / μ)) :=
        Real.arctan_mono (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (hnonneg 0 le_rfl) hVbar (by positivity)) (Real.sqrt_nonneg _))
      have harg_le : Real.arctan (√(c₁ / c₂) * V t ^ (1 / μ)) ≤ A :=
        le_trans (by linarith [harctan_decay t ht hVt_pos]) (le_max_left _ _)
      have htan_le : √(c₁ / c₂) * V t ^ (1 / μ) ≤ Real.tan A := by
        simpa only [Real.tan_arctan] using Real.strictMonoOn_tan.monotoneOn
          ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
          ⟨by linarith [Real.pi_div_two_pos], hA_lt⟩ harg_le
      have hprod_sqrt : √(c₂ / c₁) * √(c₁ / c₂) = 1 := by
        rw [← Real.sqrt_mul (div_nonneg hc₂.le hc₁.le),
          div_mul_div_cancel₀ hc₁.ne', div_self hc₂.ne', Real.sqrt_one]
      have hv_pow_le : V t ^ (1 / μ) ≤ √(c₂ / c₁) * Real.tan A :=
        (le_of_eq (by rw [← mul_assoc, hprod_sqrt, one_mul] :
          V t ^ (1 / μ) = √(c₂ / c₁) * (√(c₁ / c₂) * V t ^ (1 / μ)))).trans
          (mul_le_mul_of_nonneg_left htan_le (Real.sqrt_nonneg _))
      exact (le_of_eq (by rw [← Real.rpow_mul hVt_pos.le, one_div_mul_cancel hμ_pos.ne',
        Real.rpow_one])).trans (Real.rpow_le_rpow (by positivity) hv_pow_le hμ_pos.le)
  · intro t ht
    have ht0 : 0 ≤ t := (parsegovTimeBound_pos hc₁ hc₂ hμ_pos).le.trans ht
    by_contra hne
    have hVt_pos : 0 < V t := lt_of_le_of_ne (hnonneg t ht0) (Ne.symm hne)
    have hdec := harctan_decay t ht0 hVt_pos
    have harctan_pos : 0 < Real.arctan (√(c₁ / c₂) * V t ^ (1 / μ)) := Real.arctan_pos.mpr
      (mul_pos (Real.sqrt_pos.mpr (div_pos hc₁ hc₂)) (Real.rpow_pos_of_pos hVt_pos _))
    have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
    have hshift_eq : Real.pi / 2 = √(c₁ * c₂) / μ * parsegovTimeBound c₁ c₂ μ := by
      rw [parsegovTimeBound_def]; field_simp [hμ_pos.ne', hsq_pos.ne']
    have hshift_ge : Real.pi / 2 ≤ √(c₁ * c₂) / μ * t :=
      hshift_eq.le.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    linarith [Real.arctan_lt_pi_div_two (√(c₁ / c₂) * V 0 ^ (1 / μ))]

/-- **Symmetric-exponent Lyapunov fixed-time stability theorem**: under the hypotheses of
`fxts_of_lyapunov_conditions` with symmetric exponents `1 + 1 / μ` and `1 - 1 / μ` (`1 < μ`), the
origin is fixed-time stable with tighter uniform settling bound `parsegovTimeBound c₁ c₂ μ`. -/
theorem fxts_of_symm_lyapunov_conditions {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {V : EuclideanSpace ℝ (Fin n) → ℝ} {c₁ c₂ μ : ℝ}
    (hV : Continuous V) (hV0 : V 0 = 0) (hV_pos : ∀ x ≠ 0, 0 < V x)
    (hrad : Tendsto V (Bornology.cobounded (EuclideanSpace ℝ (Fin n))) atTop)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hμ : 1 < μ)
    (hderiv : ∀ x₀ x, ODE.IsGlobalForwardODESol f Set.univ x₀ x →
      ∀ t, 0 ≤ t → x t ≠ 0 →
        ∃ d, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
          d ≤ -c₁ * V (x t) ^ (1 + 1 / μ) - c₂ * V (x t) ^ (1 - 1 / μ)) :
    IsFixedTimeStableWithBound f (parsegovTimeBound c₁ c₂ μ) :=
  fxts_of_antitone_and_zero_time hV hV0 hV_pos hrad
    (parsegovTimeBound_pos hc₁ hc₂ (zero_lt_one.trans hμ)) fun x₀ x hx ↦
      let h := le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt hμ hc₁ hc₂
        (hV.comp_continuousOn hx.continuousOn)
        (fun t _ ↦ if hz : x t = 0 then by simp [hz, hV0] else (hV_pos (x t) hz).le)
        fun t ht hVp ↦ hderiv x₀ x hx t ht fun h0 ↦ by simp [h0, hV0] at hVp
      ⟨h.1, h.2.2⟩

/-- Counterexample showing that swapping `c₁` and `c₂` inside the symmetric bi-power tangent
envelope (`c₁ = 4, c₂ = 1, μ = 2, V 0 = 1`) violates the upper bound on `V`: the exact trajectory
`V t = ((1 / 2) * Real.tan (max (Real.arctan 2 - t) 0)) ^ 2` satisfies all hypotheses of
`le_tan_and_eq_zero_of_symm_bipower_hasDerivWithinAt`, yet at `t₀ = Real.arctan (1 / 2) > 0` the
swapped expression vanishes while `0 < V t₀`. -/
theorem symm_bipower_swapped_constants_counterexample :
    ∃ V : ℝ → ℝ, ContinuousOn V (Ici 0) ∧ (∀ t, 0 ≤ t → 0 ≤ V t) ∧ V 0 = 1 ∧
      (∀ t, 0 ≤ t → 0 < V t →
        ∃ d, HasDerivWithinAt V d (Ici t) t ∧
          d ≤ -(4 : ℝ) * V t ^ (1 + 1 / (2 : ℝ)) - 1 * V t ^ (1 - 1 / (2 : ℝ))) ∧
      ∃ t₀ > (0 : ℝ),
        (√((4 : ℝ) / 1) * Real.tan (max (Real.arctan (√((1 : ℝ) / 4) * (1 : ℝ) ^ (1 / (2 : ℝ))) -
          √((4 : ℝ) * 1) / 2 * t₀) 0)) ^ (2 : ℝ) < V t₀ := by
  let a : ℝ := Real.arctan 2
  let V : ℝ → ℝ := fun t ↦ ((1 / 2 : ℝ) * Real.tan (max (a - t) 0)) ^ 2
  have ha_pos : 0 < a := Real.arctan_pos.mpr zero_lt_two
  have ha_lt : a < Real.pi / 2 := Real.arctan_lt_pi_div_two 2
  have hcont : ContinuousOn V (Ici 0) := by
    refine (continuousOn_const.mul ?_).pow 2
    refine Real.continuousOn_tan.comp
      ((continuousOn_const.sub continuousOn_id).sup continuousOn_const) fun t (ht : 0 ≤ t) ↦ ?_
    exact (Real.cos_pos_of_mem_Ioo ⟨by linarith [le_max_right (a - t) 0, Real.pi_div_two_pos],
      max_lt (by linarith) Real.pi_div_two_pos⟩).ne'
  have hV0 : V 0 = 1 := by
    dsimp only [V, a]; rw [sub_zero, max_eq_left ha_pos.le, Real.tan_arctan]; norm_num
  refine ⟨V, hcont, fun _ _ ↦ sq_nonneg _, hV0, ?_, Real.arctan (1 / 2),
    Real.arctan_pos.mpr (by norm_num), ?_⟩
  · intro t _ hVp
    have hlt_a : t < a := by
      by_contra hge; push Not at hge
      simp only [V, max_eq_right (by linarith : a - t ≤ 0), Real.tan_zero, mul_zero, ne_eq,
        OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, lt_self_iff_false] at hVp
    let θ : ℝ := a - t
    have hθ_pos : 0 < θ := sub_pos.mpr hlt_a
    have hθ_lt : θ < Real.pi / 2 := by dsimp only [θ]; linarith
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_div_two_pos], hθ_lt⟩
    have htan_pos : 0 < Real.tan θ := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt
    let d : ℝ := -((1 / 2 : ℝ) * Real.tan θ * (1 + Real.tan θ ^ 2))
    have hd_at : HasDerivAt (fun s ↦ ((1 / 2 : ℝ) * Real.tan (a - s)) ^ 2) d t := by
      have htan : HasDerivAt (fun s ↦ Real.tan (a - s)) (1 / Real.cos θ ^ 2 * (-1)) t :=
        HasDerivAt.comp t (Real.hasDerivAt_tan hcos_pos.ne')
          (by simpa using (hasDerivAt_id t).const_sub a)
      convert (htan.const_mul (1 / 2 : ℝ)).pow 2 using 1
      dsimp only [d]
      have htan_cos : 1 + Real.tan θ ^ 2 = 1 / Real.cos θ ^ 2 := by
        rw [Real.tan_eq_sin_div_cos, div_pow]; field_simp [hcos_pos.ne']
        linarith [Real.sin_sq_add_cos_sq θ]
      rw [htan_cos, Nat.cast_ofNat, pow_one]; ring
    have hev : V =ᶠ[𝓝 t] fun s ↦ ((1 / 2 : ℝ) * Real.tan (a - s)) ^ 2 := by
      filter_upwards [Iio_mem_nhds hlt_a] with s hs
      dsimp only [V]; rw [max_eq_left (sub_pos.mpr hs).le]
    refine ⟨d, (hd_at.congr_of_eventuallyEq hev).hasDerivWithinAt, ?_⟩
    have hVt_eq : V t = ((1 / 2 : ℝ) * Real.tan θ) ^ 2 := by
      dsimp only [V, θ]; rw [max_eq_left hθ_pos.le]
    have hsqrt_V : V t ^ (1 / (2 : ℝ)) = (1 / 2 : ℝ) * Real.tan θ := by
      rw [hVt_eq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
    have h32_V : V t ^ (1 + 1 / (2 : ℝ)) = ((1 / 2 : ℝ) * Real.tan θ) ^ 3 := by
      rw [show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) * (3 : ℕ) by norm_num,
        Real.rpow_mul (sq_nonneg _), Real.rpow_natCast, hsqrt_V]
    rw [h32_V, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hsqrt_V]; dsimp only [d]; linarith
  · have hsqrt4 : √(4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hhalf : √((1 : ℝ) / 4) * (1 : ℝ) ^ (1 / (2 : ℝ)) = 1 / 2 := by
      rw [Real.one_rpow, mul_one, Real.sqrt_div zero_le_one, Real.sqrt_one, hsqrt4]
    have hrate : √((4 : ℝ) * 1) / 2 = 1 := by rw [mul_one, hsqrt4]; norm_num
    rw [hhalf, hrate, one_mul, sub_self, max_self, Real.tan_zero, mul_zero,
      Real.zero_rpow two_ne_zero]
    have hθ_pos : 0 < a - Real.arctan (1 / 2) :=
      sub_pos.mpr (Real.arctan_lt_arctan_iff.mpr (by norm_num))
    have hθ_lt : a - Real.arctan (1 / 2) < Real.pi / 2 := by
      linarith [Real.arctan_pos.mpr (by norm_num : (0 : ℝ) < 1 / 2)]
    dsimp only [V]; rw [max_eq_left hθ_pos.le]
    have htan_pos := Real.tan_pos_of_pos_of_lt_pi_div_two hθ_pos hθ_lt; positivity

/-! ## 3. Perturbed Bi-Power Integral Bounds & Sublevel Entry -/

/-- Perturbed bi-power integral
`∫ V in V₀..1, (-c₁ * V ^ (1 + 1 / μ) - c₂ * V ^ (1 - 1 / μ) + c₃ * V)⁻¹`. -/
noncomputable def robustFxtsIntegral (c₁ c₂ c₃ μ V₀ : ℝ) : ℝ :=
  ∫ V in V₀..(1 : ℝ), (-c₁ * V ^ (1 + 1 / μ) - c₂ * V ^ (1 - 1 / μ) + c₃ * V)⁻¹

/-- Definitional equality for `robustFxtsIntegral`. -/
theorem robustFxtsIntegral_def (c₁ c₂ c₃ μ V₀ : ℝ) :
    robustFxtsIntegral c₁ c₂ c₃ μ V₀ =
      ∫ V in V₀..(1 : ℝ), (-c₁ * V ^ (1 + 1 / μ) - c₂ * V ^ (1 - 1 / μ) + c₃ * V)⁻¹ := rfl

/-- Auxiliary parameter `k₁ = √((4 * c₁ * c₂ - c₃ ^ 2) / (4 * c₁ ^ 2))`. -/
noncomputable def robustFxtsK1 (c₁ c₂ c₃ : ℝ) : ℝ := √((4 * c₁ * c₂ - c₃ ^ 2) / (4 * c₁ ^ 2))

/-- Definitional equality for `robustFxtsK1`. -/
theorem robustFxtsK1_def (c₁ c₂ c₃ : ℝ) :
    robustFxtsK1 c₁ c₂ c₃ = √((4 * c₁ * c₂ - c₃ ^ 2) / (4 * c₁ ^ 2)) := rfl

/-- Auxiliary parameter `k₂ = (2 * c₁ - c₃) / √(4 * c₁ * c₂ - c₃ ^ 2)`. -/
noncomputable def robustFxtsK2 (c₁ c₂ c₃ : ℝ) : ℝ := (2 * c₁ - c₃) / √(4 * c₁ * c₂ - c₃ ^ 2)

/-- Definitional equality for `robustFxtsK2`. -/
theorem robustFxtsK2_def (c₁ c₂ c₃ : ℝ) :
    robustFxtsK2 c₁ c₂ c₃ = (2 * c₁ - c₃) / √(4 * c₁ * c₂ - c₃ ^ 2) := rfl

/-- Positivity of `robustFxtsK1 c₁ c₂ c₃` for `0 < c₁`, `0 < c₂`, and `|c₃| < 2 * √(c₁ * c₂)`. -/
theorem robustFxtsK1_pos {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₃ : |c₃| < 2 * √(c₁ * c₂)) : 0 < robustFxtsK1 c₁ c₂ c₃ := by
  rw [robustFxtsK1_def]
  have hsq : c₃ ^ 2 < (2 * √(c₁ * c₂)) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hc₃ (abs_nonneg c₃) two_ne_zero
  have hdisc : 0 < 4 * c₁ * c₂ - c₃ ^ 2 := by
    have h4 : (2 * √(c₁ * c₂)) ^ 2 = 4 * c₁ * c₂ := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hc₁ hc₂).le]; ring
    linarith
  exact Real.sqrt_pos.mpr (by positivity)

private lemma robustFxtsIntegral_eq_pos_orient (c₁ c₂ c₃ μ V₀ : ℝ) :
    robustFxtsIntegral c₁ c₂ c₃ μ V₀ =
      ∫ V in (1 : ℝ)..V₀, (c₁ * V ^ (1 + 1 / μ) + c₂ * V ^ (1 - 1 / μ) - c₃ * V)⁻¹ := by
  rw [robustFxtsIntegral_def, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun V _ ↦ ?_
  rw [← inv_neg]; congr 1; ring

private lemma bipower_perturbed_factor {c₁ c₂ c₃ μ v : ℝ} (hv : 0 < v) :
    c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v =
      v ^ (1 - 1 / μ) * (c₁ * (v ^ (1 / μ)) ^ 2 + c₂ - c₃ * v ^ (1 / μ)) := by
  have h1 : v ^ (1 - 1 / μ) * (v ^ (1 / μ)) ^ 2 = v ^ (1 + 1 / μ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hv.le, ← Real.rpow_add hv]; congr 1; ring
  have h2 : v ^ (1 - 1 / μ) * v ^ (1 / μ) = v := by
    rw [← Real.rpow_add hv, show (1 - 1 / μ) + 1 / μ = 1 by ring, Real.rpow_one]
  calc
    c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v =
        c₁ * (v ^ (1 - 1 / μ) * (v ^ (1 / μ)) ^ 2) + c₂ * v ^ (1 - 1 / μ) -
          c₃ * (v ^ (1 - 1 / μ) * v ^ (1 / μ)) := by rw [h1, h2]
    _ = v ^ (1 - 1 / μ) * (c₁ * (v ^ (1 / μ)) ^ 2 + c₂ - c₃ * v ^ (1 / μ)) := by ring

private lemma continuousOn_bipower_perturbed (c₁ c₂ c₃ μ b : ℝ) :
    ContinuousOn (fun w : ℝ ↦ c₁ * w ^ (1 + 1 / μ) + c₂ * w ^ (1 - 1 / μ) - c₃ * w) (Icc 1 b) :=
  ((continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hw : _ ∈ Icc 1 b) ↦
      Or.inl (zero_lt_one.trans_le hw.1).ne')).add
    (continuousOn_const.mul (continuousOn_id.rpow_const fun _ (hw : _ ∈ Icc 1 b) ↦
      Or.inl (zero_lt_one.trans_le hw.1).ne'))).sub (continuousOn_const.mul continuousOn_id)

private lemma hasDerivAt_perturbed_arctan_primitive {c₁ c₂ c₃ μ v : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : |c₃| < 2 * √(c₁ * c₂)) (hμ : 0 < μ) (hv : 0 < v) :
    0 < c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v ∧
      HasDerivAt (fun w : ℝ ↦ μ / (c₁ * robustFxtsK1 c₁ c₂ c₃) *
        Real.arctan ((w ^ (1 / μ) - c₃ / (2 * c₁)) / robustFxtsK1 c₁ c₂ c₃))
        ((c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v)⁻¹) v := by
  let k₁ : ℝ := robustFxtsK1 c₁ c₂ c₃
  have hk₁_pos : 0 < k₁ := robustFxtsK1_pos hc₁ hc₂ hc₃
  have hdisc_pos : 0 < 4 * c₁ * c₂ - c₃ ^ 2 := by
    have hsq : c₃ ^ 2 < (2 * √(c₁ * c₂)) ^ 2 := by
      rw [← sq_abs]; exact pow_lt_pow_left₀ hc₃ (abs_nonneg c₃) two_ne_zero
    have h4 : (2 * √(c₁ * c₂)) ^ 2 = 4 * c₁ * c₂ := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hc₁ hc₂).le]; ring
    linarith
  have hk₁_sq : k₁ ^ 2 = (4 * c₁ * c₂ - c₃ ^ 2) / (4 * c₁ ^ 2) := Real.sq_sqrt (by positivity)
  let u : ℝ := v ^ (1 / μ)
  have hquad : c₁ * u ^ 2 + c₂ - c₃ * u = c₁ * k₁ ^ 2 * (1 + ((u - c₃ / (2 * c₁)) / k₁) ^ 2) := by
    have h1 : k₁ ^ 2 * (1 + ((u - c₃ / (2 * c₁)) / k₁) ^ 2) = k₁ ^ 2 + (u - c₃ / (2 * c₁)) ^ 2 := by
      field_simp [hk₁_pos.ne']
    rw [mul_assoc, h1, hk₁_sq]; field_simp [hc₁.ne']; ring
  have hv_pos_rpow : 0 < v ^ (1 - 1 / μ) := Real.rpow_pos_of_pos hv _
  have hden_pos : 0 < c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v := by
    rw [bipower_perturbed_factor hv, hquad]; positivity
  refine ⟨hden_pos, ?_⟩
  have hrp : HasDerivAt (fun w : ℝ ↦ (w ^ (1 / μ) - c₃ / (2 * c₁)) / k₁)
      (((1 / μ) * v ^ (1 / μ - 1)) / k₁) v :=
    ((Real.hasDerivAt_rpow_const (p := 1 / μ) (Or.inl hv.ne')).sub_const _).div_const k₁
  convert hrp.arctan.const_mul (μ / (c₁ * k₁)) using 1
  have hv_eq : v ^ (1 / μ - 1) = (v ^ (1 - 1 / μ))⁻¹ := by
    rw [show 1 / μ - 1 = -(1 - 1 / μ) by ring, Real.rpow_neg hv.le]
  rw [bipower_perturbed_factor hv, hquad, hv_eq]
  have hpos_one_add : 0 < 1 + ((u - c₃ / (2 * c₁)) / k₁) ^ 2 := by positivity
  dsimp only [u]; field_simp [hc₁.ne', hk₁_pos.ne', hμ.ne', hpos_one_add.ne', hv_pos_rpow.ne']

private lemma robustFxts_k2_eq {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) :
    (1 - c₃ / (2 * c₁)) / robustFxtsK1 c₁ c₂ c₃ = robustFxtsK2 c₁ c₂ c₃ := by
  rw [robustFxtsK1_def, robustFxtsK2_def, Real.sqrt_div' _ (by positivity),
    show (4 : ℝ) * c₁ ^ 2 = (2 * c₁) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  by_cases h0 : √(4 * c₁ * c₂ - c₃ ^ 2) = 0
  · simp [h0]
  · field_simp [hc₁.ne', h0]

/-- **Small-perturbation bi-power integral bound**: for `0 < c₁`, `0 < c₂`,
`|c₃| < 2 * √(c₁ * c₂)`, `1 < μ`, and `1 < V₀`, `robustFxtsIntegral c₁ c₂ c₃ μ V₀` is bounded
above by `μ / (c₁ * robustFxtsK1 c₁ c₂ c₃) * (π / 2 - arctan (robustFxtsK2 c₁ c₂ c₃))`. -/
theorem robustFxtsIntegral_le_of_abs_lt {c₁ c₂ c₃ μ V₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : |c₃| < 2 * √(c₁ * c₂))
    (hμ : 1 < μ) (hV₀ : 1 < V₀) :
    robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤
      μ / (c₁ * robustFxtsK1 c₁ c₂ c₃) *
        (Real.pi / 2 - Real.arctan (robustFxtsK2 c₁ c₂ c₃)) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  let k₁ : ℝ := robustFxtsK1 c₁ c₂ c₃
  have hk₁_pos : 0 < k₁ := robustFxtsK1_pos hc₁ hc₂ hc₃
  let Ψ₁ : ℝ → ℝ := fun w ↦ μ / (c₁ * k₁) * Real.arctan ((w ^ (1 / μ) - c₃ / (2 * c₁)) / k₁)
  let g : ℝ → ℝ := fun w ↦ (c₁ * w ^ (1 + 1 / μ) + c₂ * w ^ (1 - 1 / μ) - c₃ * w)⁻¹
  have huIcc : Set.uIcc (1 : ℝ) V₀ = Icc 1 V₀ := Set.uIcc_of_le hV₀.le
  have hderiv_on : ∀ w ∈ Set.uIcc (1 : ℝ) V₀, HasDerivAt Ψ₁ (g w) w := by
    rw [huIcc]; exact fun w hw ↦
      (hasDerivAt_perturbed_arctan_primitive hc₁ hc₂ hc₃ hμ_pos (zero_lt_one.trans_le hw.1)).2
  have hg_cont : ContinuousOn g (Set.uIcc (1 : ℝ) V₀) := by
    rw [huIcc]; exact (continuousOn_bipower_perturbed c₁ c₂ c₃ μ V₀).inv₀ fun w hw ↦
      (hasDerivAt_perturbed_arctan_primitive hc₁ hc₂ hc₃ hμ_pos (zero_lt_one.trans_le hw.1)).1.ne'
  rw [robustFxtsIntegral_eq_pos_orient,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_on hg_cont.intervalIntegrable]
  dsimp only [Ψ₁, k₁]
  rw [Real.one_rpow, robustFxts_k2_eq hc₁, ← mul_sub]
  exact mul_le_mul_of_nonneg_left
    (by linarith [Real.arctan_lt_pi_div_two ((V₀ ^ (1 / μ) - c₃ / (2 * c₁)) / k₁)]) (by positivity)

/-- **Nonpositive-perturbation bi-power integral bound**: for `0 < c₁`, `0 < c₂`, `c₃ ≤ 0`,
`1 < μ`, and `1 < V₀`,
`robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤ μ / √(c₁ * c₂) * (π / 2 - arctan √(c₁ / c₂))`. -/
theorem robustFxtsIntegral_le_of_nonpos {c₁ c₂ c₃ μ V₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : c₃ ≤ 0) (hμ : 1 < μ) (hV₀ : 1 < V₀) :
    robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤
      μ / √(c₁ * c₂) * (Real.pi / 2 - Real.arctan √(c₁ / c₂)) := by
  have hle0 : robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤ robustFxtsIntegral c₁ c₂ 0 μ V₀ := by
    rw [robustFxtsIntegral_eq_pos_orient, robustFxtsIntegral_eq_pos_orient]
    have hcont_fn : ∀ c : ℝ, c ≤ 0 →
        ContinuousOn (fun V : ℝ ↦ (c₁ * V ^ (1 + 1 / μ) + c₂ * V ^ (1 - 1 / μ) - c * V)⁻¹)
          (Set.uIcc 1 V₀) := fun c hc ↦ by
      rw [Set.uIcc_of_le hV₀.le]
      refine (continuousOn_bipower_perturbed c₁ c₂ c μ V₀).inv₀ fun V hV ↦ ?_
      have hVp : 0 < V := zero_lt_one.trans_le hV.1
      have h1 : 0 < c₁ * V ^ (1 + 1 / μ) := by positivity
      have h2 : 0 < c₂ * V ^ (1 - 1 / μ) := by positivity
      linarith [mul_nonneg (neg_nonneg.mpr hc) hVp.le]
    refine intervalIntegral.integral_mono_on hV₀.le (hcont_fn c₃ hc₃).intervalIntegrable
      (hcont_fn 0 le_rfl).intervalIntegrable fun V hV ↦ ?_
    have hVp : 0 < V := zero_lt_one.trans_le hV.1
    have hbase_pos : 0 < c₁ * V ^ (1 + 1 / μ) + c₂ * V ^ (1 - 1 / μ) - 0 * V := by
      have : 0 < c₁ * V ^ (1 + 1 / μ) := by positivity
      have : 0 < c₂ * V ^ (1 - 1 / μ) := by positivity
      linarith
    exact inv_anti₀ hbase_pos (by nlinarith)
  have h0_abs : |(0 : ℝ)| < 2 * √(c₁ * c₂) := by
    rw [abs_zero]; exact mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂))
  have hb0 := robustFxtsIntegral_le_of_abs_lt hc₁ hc₂ h0_abs hμ hV₀
  have hk₁0 : c₁ * robustFxtsK1 c₁ c₂ 0 = √(c₁ * c₂) :=
    eq_of_sq_eq_of_nonneg (mul_nonneg hc₁.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _) <| by
      rw [robustFxtsK1_def, mul_pow, Real.sq_sqrt (div_nonneg (by linarith [mul_pos hc₁ hc₂])
        (by positivity)), Real.sq_sqrt (mul_pos hc₁ hc₂).le]; field_simp [hc₁.ne']; ring
  have hk₂0 : robustFxtsK2 c₁ c₂ 0 = √(c₁ / c₂) := by
    rw [robustFxtsK2_def]
    refine eq_of_sq_eq_of_nonneg (div_nonneg (by linarith) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _) ?_
    rw [div_pow, Real.sq_sqrt (by linarith [mul_pos hc₁ hc₂]),
      Real.sq_sqrt (div_nonneg hc₁.le hc₂.le)]
    field_simp [hc₁.ne', hc₂.ne']; ring
  rw [hk₁0, hk₂0] at hb0; exact hle0.trans hb0

/-- Negative-discriminant witness at `c₁ = 1, c₂ = 1, c₃ = -3`: `c₃ < 2 * √(c₁ * c₂)` holds while
`4 * c₁ * c₂ - c₃ ^ 2 < 0` and `0 < robustFxtsIntegral 1 1 (-3) 2 4`. -/
theorem robustFxts_discriminant_neg_witness :
    (-3 : ℝ) < 2 * √((1 : ℝ) * 1) ∧
      4 * (1 : ℝ) * 1 - (-3 : ℝ) ^ 2 < 0 ∧
      0 < robustFxtsIntegral 1 1 (-3) 2 4 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [robustFxtsIntegral_eq_pos_orient]
  let g : ℝ → ℝ := fun V ↦ (1 * V ^ (1 + 1 / (2 : ℝ)) + 1 * V ^ (1 - 1 / (2 : ℝ)) - (-3) * V)⁻¹
  have hg_cont : ContinuousOn g (Set.uIcc 1 4) := by
    rw [Set.uIcc_of_le (by norm_num : (1 : ℝ) ≤ 4)]
    refine (continuousOn_bipower_perturbed 1 1 (-3) 2 4).inv₀ fun V hV ↦ ?_
    have hVp : 0 < V := zero_lt_one.trans_le hV.1
    linarith [Real.rpow_pos_of_pos hVp (1 + 1 / (2 : ℝ)),
      Real.rpow_pos_of_pos hVp (1 - 1 / (2 : ℝ))]
  have hlow : ∫ _ in (1 : ℝ)..4, (32 : ℝ)⁻¹ ≤ ∫ V in (1 : ℝ)..4, g V := by
    refine intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      hg_cont.intervalIntegrable fun V hV ↦ ?_
    have hVp : 0 < V := zero_lt_one.trans_le hV.1
    have hp1 : V ^ (1 + 1 / (2 : ℝ)) ≤ 16 := (Real.rpow_le_rpow hVp.le hV.2 (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : 1 + 1 / (2 : ℝ) ≤ 2)).trans
        (by norm_num))
    have hp2 : V ^ (1 - 1 / (2 : ℝ)) ≤ 4 := (Real.rpow_le_rpow hVp.le hV.2 (by norm_num)).trans
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num : 1 - 1 / (2 : ℝ) ≤ 1)).trans
        (by norm_num))
    have hden_le : 1 * V ^ (1 + 1 / (2 : ℝ)) + 1 * V ^ (1 - 1 / (2 : ℝ)) - (-3) * V ≤ 32 := by
      linarith [hV.2]
    exact inv_anti₀ (by linarith [Real.rpow_pos_of_pos hVp (1 + 1 / (2 : ℝ)),
      Real.rpow_pos_of_pos hVp (1 - 1 / (2 : ℝ))]) hden_le
  have hcst : ∫ _ in (1 : ℝ)..4, (32 : ℝ)⁻¹ = 3 / 32 := by
    rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
  change 0 < ∫ V in (1 : ℝ)..4, g V; linarith

private lemma large_perturbation_roots_props {c₁ c₂ c₃ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 2 * √(c₁ * c₂) ≤ c₃) :
    let Δ := c₃ ^ 2 - 4 * c₁ * c₂
    let rminus := (c₃ - √Δ) / (2 * c₁)
    let rplus := (c₃ + √Δ) / (2 * c₁)
    0 ≤ Δ ∧ 0 < rminus ∧ rminus ≤ rplus ∧
      rminus + rplus = c₃ / c₁ ∧ rminus * rplus = c₂ / c₁ ∧
      c₁ * √(rplus / rminus) * rminus = √(c₁ * c₂) := by
  intro Δ rminus rplus
  have hc₃_pos : 0 < c₃ := (mul_pos zero_lt_two (Real.sqrt_pos.mpr (mul_pos hc₁ hc₂))).trans_le hc₃
  have hΔ_nonneg : 0 ≤ Δ := by
    have h4 : 4 * c₁ * c₂ = (2 * √(c₁ * c₂)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_pos hc₁ hc₂).le]; ring
    dsimp only [Δ]; nlinarith [pow_le_pow_left₀ (by positivity) hc₃ 2]
  have hsqrt_lt : √Δ < c₃ := by
    rw [← Real.sqrt_sq hc₃_pos.le]
    exact Real.sqrt_lt_sqrt hΔ_nonneg (by dsimp only [Δ]; nlinarith [mul_pos hc₁ hc₂])
  have hrminus_pos : 0 < rminus := div_pos (sub_pos.mpr hsqrt_lt) (by positivity)
  have hr_le : rminus ≤ rplus :=
    (div_le_div_iff_of_pos_right (by positivity)).mpr (by linarith [Real.sqrt_nonneg Δ])
  have hsum : rminus + rplus = c₃ / c₁ := by dsimp only [rminus, rplus]; field_simp [hc₁.ne']; ring
  have hprod : rminus * rplus = c₂ / c₁ := by
    dsimp only [rminus, rplus]
    have hdiff : (c₃ - √Δ) * (c₃ + √Δ) = 4 * c₁ * c₂ := by
      rw [show (c₃ - √Δ) * (c₃ + √Δ) = c₃ ^ 2 - (√Δ) ^ 2 by ring, Real.sq_sqrt hΔ_nonneg]
      dsimp only [Δ]; ring
    rw [div_mul_div_comm, hdiff, show 2 * c₁ * (2 * c₁) = 4 * c₁ ^ 2 by ring]
    field_simp [hc₁.ne']
  have hscale : c₁ * √(rplus / rminus) * rminus = √(c₁ * c₂) :=
    eq_of_sq_eq_of_nonneg (by positivity) (Real.sqrt_nonneg _) <| by
      have hrp_nonneg : 0 ≤ rplus / rminus := div_nonneg (hrminus_pos.le.trans hr_le) hrminus_pos.le
      rw [mul_pow, mul_pow, Real.sq_sqrt hrp_nonneg, Real.sq_sqrt (mul_pos hc₁ hc₂).le]
      rw [show c₁ ^ 2 * (rplus / rminus) * rminus ^ 2 = c₁ ^ 2 * (rplus / rminus * rminus ^ 2)
        by ring, show rplus / rminus * rminus ^ 2 = rminus * rplus by field_simp [hrminus_pos.ne'],
        hprod]
      field_simp [hc₁.ne']
  exact ⟨hΔ_nonneg, hrminus_pos, hr_le, hsum, hprod, hscale⟩

private lemma large_perturbation_quad_lower {c₁ c₂ c₃ μ v : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 2 * √(c₁ * c₂) ≤ c₃) (hμ : 0 < μ) (hv : 0 < v)
    (hu_lt : v ^ (1 / μ) < (c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)) :
    let rminus := (c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
    let rplus := (c₃ + √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
    let ρ := rplus / rminus
    0 < v ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - v ^ (1 / μ)) ^ 2) ∧
      v ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - v ^ (1 / μ)) ^ 2) ≤
        c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v ∧
      HasDerivAt (fun w : ℝ ↦ μ / (c₁ * √ρ * (rminus - w ^ (1 / μ))))
        ((v ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - v ^ (1 / μ)) ^ 2))⁻¹) v := by
  obtain ⟨_, hrminus_pos, hr_le, hsum, hprod, _⟩ := large_perturbation_roots_props hc₁ hc₂ hc₃
  let rminus : ℝ := (c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let rplus : ℝ := (c₃ + √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let ρ : ℝ := rplus / rminus
  let u : ℝ := v ^ (1 / μ)
  have hρ_ge1 : 1 ≤ ρ := (one_le_div hrminus_pos).mpr hr_le
  have hsqrtρ_ge1 : 1 ≤ √ρ := Real.one_le_sqrt.mpr hρ_ge1
  have hsqrtρ_pos : 0 < √ρ := zero_lt_one.trans_le hsqrtρ_ge1
  have hdiff_pos : 0 < rminus - u := sub_pos.mpr hu_lt
  have hv_rpow_pos : 0 < v ^ (1 - 1 / μ) := Real.rpow_pos_of_pos hv _
  have hfactor_ineq : √ρ * (rminus - u) ≤ rplus - u := by
    have hrplus_eq : rplus = (√ρ) ^ 2 * rminus := by
      rw [Real.sq_sqrt (zero_le_one.trans hρ_ge1)]
      exact (div_mul_cancel₀ rplus hrminus_pos.ne').symm
    have hdiff_id : (rplus - u) - √ρ * (rminus - u) = (√ρ - 1) * (√ρ * rminus + u) := by
      rw [hrplus_eq]; ring
    have hu_pos : 0 < u := Real.rpow_pos_of_pos hv _
    linarith [mul_nonneg (sub_nonneg.mpr hsqrtρ_ge1) (by positivity : 0 ≤ √ρ * rminus + u)]
  have hvieta : c₁ * u ^ 2 + c₂ - c₃ * u = c₁ * (rminus - u) * (rplus - u) := by
    rw [show c₃ = c₁ * (rminus + rplus) by rw [hsum]; field_simp [hc₁.ne'],
      show c₂ = c₁ * (rminus * rplus) by rw [hprod]; field_simp [hc₁.ne']]; ring
  have hineq : v ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - u) ^ 2) ≤
      c₁ * v ^ (1 + 1 / μ) + c₂ * v ^ (1 - 1 / μ) - c₃ * v := by
    rw [bipower_perturbed_factor hv, hvieta]
    exact mul_le_mul_of_nonneg_left
      (by nlinarith [mul_le_mul_of_nonneg_left hfactor_ineq (mul_pos hc₁ hdiff_pos).le])
      hv_rpow_pos.le
  have hderiv : HasDerivAt (fun w : ℝ ↦ μ / (c₁ * √ρ * (rminus - w ^ (1 / μ))))
      ((v ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - u) ^ 2))⁻¹) v := by
    have hsub : HasDerivAt (fun w : ℝ ↦ rminus - w ^ (1 / μ)) (-((1 / μ) * v ^ (1 / μ - 1))) v := by
      simpa using (Real.hasDerivAt_rpow_const (p := 1 / μ) (Or.inl hv.ne')).const_sub rminus
    convert (hasDerivAt_const v μ).div (hsub.const_mul (c₁ * √ρ)) (by positivity) using 1
    rw [show v ^ (1 / μ - 1) = (v ^ (1 - 1 / μ))⁻¹ by
      rw [show 1 / μ - 1 = -(1 - 1 / μ) by ring, Real.rpow_neg hv.le]]
    dsimp only [u]
    field_simp [hc₁.ne', hsqrtρ_pos.ne', hdiff_pos.ne', hμ.ne', hv_rpow_pos.ne']; ring
  exact ⟨by positivity, hineq, hderiv⟩

/-- **Large-perturbation bi-power integral bound**: for `0 < c₁`, `0 < c₂`,
`2 * √(c₁ * c₂) ≤ c₃`, `1 < μ`, `0 < k < 1`, `1 < V₀`, and
`V₀ ^ (1 / μ) ≤ k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))`,
`robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤ μ * k / ((1 - k) * √(c₁ * c₂))`. -/
theorem robustFxtsIntegral_le_of_ge {c₁ c₂ c₃ μ k V₀ : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 2 * √(c₁ * c₂) ≤ c₃)
    (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1) (hV₀ : 1 < V₀)
    (hsub : V₀ ^ (1 / μ) ≤ k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) :
    robustFxtsIntegral c₁ c₂ c₃ μ V₀ ≤ μ * k / ((1 - k) * √(c₁ * c₂)) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  obtain ⟨_, hrminus_pos, hr_le, _, _, hscale⟩ := large_perturbation_roots_props hc₁ hc₂ hc₃
  let rminus : ℝ := (c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let rplus : ℝ := (c₃ + √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let ρ : ℝ := rplus / rminus
  have hsqrtρ_pos : 0 < √ρ := Real.sqrt_pos.mpr (div_pos (hrminus_pos.trans_le hr_le) hrminus_pos)
  have hu_lt_on : ∀ v ∈ Icc (1 : ℝ) V₀, v ^ (1 / μ) < rminus := fun v hv ↦
    (Real.rpow_le_rpow (zero_lt_one.trans_le hv.1).le hv.2 (by positivity)).trans_lt
      (hsub.trans_lt ((mul_lt_mul_of_pos_right hk₁ hrminus_pos).trans_eq (one_mul _)))
  let Ψ₂ : ℝ → ℝ := fun w ↦ μ / (c₁ * √ρ * (rminus - w ^ (1 / μ)))
  let g_orig : ℝ → ℝ := fun w ↦ (c₁ * w ^ (1 + 1 / μ) + c₂ * w ^ (1 - 1 / μ) - c₃ * w)⁻¹
  let g_maj : ℝ → ℝ := fun w ↦ (w ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - w ^ (1 / μ)) ^ 2))⁻¹
  have huIcc : Set.uIcc (1 : ℝ) V₀ = Icc 1 V₀ := Set.uIcc_of_le hV₀.le
  have hg_orig_cont : ContinuousOn g_orig (Set.uIcc 1 V₀) := by
    rw [huIcc]; refine (continuousOn_bipower_perturbed c₁ c₂ c₃ μ V₀).inv₀ fun v hv ↦ ?_
    obtain ⟨hpos, hle, _⟩ := large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
      (zero_lt_one.trans_le hv.1) (hu_lt_on v hv)
    exact (hpos.trans_le hle).ne'
  have hg_maj_cont : ContinuousOn g_maj (Set.uIcc 1 V₀) := by
    rw [huIcc]; refine ContinuousOn.inv₀ ?_ fun v hv ↦
      (large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
        (zero_lt_one.trans_le hv.1) (hu_lt_on v hv)).1.ne'
    exact (continuousOn_id.rpow_const fun _ (hw : _ ∈ Icc 1 V₀) ↦
        Or.inl (zero_lt_one.trans_le hw.1).ne').mul
      (continuousOn_const.mul ((continuousOn_const.sub (continuousOn_id.rpow_const
        fun _ (hw : _ ∈ Icc 1 V₀) ↦ Or.inl (zero_lt_one.trans_le hw.1).ne')).pow 2))
  have hmono_int : ∫ V in (1 : ℝ)..V₀, g_orig V ≤ ∫ V in (1 : ℝ)..V₀, g_maj V :=
    intervalIntegral.integral_mono_on hV₀.le hg_orig_cont.intervalIntegrable
      hg_maj_cont.intervalIntegrable fun v hv ↦ by
        obtain ⟨hpos, hle, _⟩ := large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
          (zero_lt_one.trans_le hv.1) (hu_lt_on v hv)
        exact inv_anti₀ hpos hle
  have hftc : ∫ V in (1 : ℝ)..V₀, g_maj V = Ψ₂ V₀ - Ψ₂ 1 := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt ?_ hg_maj_cont.intervalIntegrable
    rw [huIcc]; exact fun v hv ↦ (large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
      (zero_lt_one.trans_le hv.1) (hu_lt_on v hv)).2.2
  rw [robustFxtsIntegral_eq_pos_orient]; refine hmono_int.trans (hftc.trans_le ?_)
  have hrminus_gt1 : 1 < rminus := by
    simpa only [Real.one_rpow] using hu_lt_on 1 (left_mem_Icc.mpr hV₀.le)
  have h1mk_pos : 0 < 1 - k := sub_pos.mpr hk₁
  have hterm1 : Ψ₂ V₀ ≤ μ / (c₁ * √ρ * ((1 - k) * rminus)) := div_le_div_of_nonneg_left hμ_pos.le
    (by positivity) (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hterm2 : μ / (c₁ * √ρ * rminus) ≤ Ψ₂ 1 := by
    dsimp only [Ψ₂]; rw [Real.one_rpow]
    have hrm1_pos : 0 < rminus - 1 := sub_pos.mpr hrminus_gt1
    exact div_le_div_of_nonneg_left hμ_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdiff_bound : μ / (c₁ * √ρ * ((1 - k) * rminus)) - μ / (c₁ * √ρ * rminus) =
      μ * k / ((1 - k) * √(c₁ * c₂)) := by
    have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
    rw [show c₁ * √ρ * ((1 - k) * rminus) = (1 - k) * (c₁ * √ρ * rminus) by ring, hscale]
    field_simp [h1mk_pos.ne', hsq_pos.ne']; linarith [hk₀]
  linarith

private lemma antitoneOn_max_sub_one_of_gt_one {V : ℝ → ℝ} (hcont : ContinuousOn V (Ici 0))
    (hderiv : ∀ t, 0 ≤ t → 1 < V t → ∃ d, HasDerivWithinAt V d (Ici t) t ∧ d ≤ 0) :
    AntitoneOn (fun t ↦ max (V t - 1) 0) (Ici 0) := by
  refine antitoneOn_of_pos_hasDerivWithinAt_nonpos
    ((hcont.sub continuousOn_const).sup continuousOn_const)
    (fun _ _ ↦ le_max_right _ _) fun t ht hpos ↦ ?_
  have hgt1 : 1 < V t := by
    by_contra hle1; push Not at hle1; linarith [max_eq_right (by linarith : V t - 1 ≤ 0)]
  obtain ⟨d, hd, hdle⟩ := hderiv t ht hgt1
  have hev : (fun s ↦ max (V s - 1) 0) =ᶠ[𝓝[Ici t] t] fun s ↦ V s - 1 := by
    filter_upwards [((hcont t ht).mono (Ici_subset_Ici.mpr ht)).eventually (Ioi_mem_nhds hgt1)]
      with s hs
    exact max_eq_left (sub_pos.mpr hs).le
  exact ⟨d, (hd.sub_const 1).congr_of_eventuallyEq hev (max_eq_left (sub_pos.mpr hgt1).le), hdle⟩

/-- **Small-perturbation scalar fixed-time sublevel entry**: if `0 < c₁`, `0 < c₂`,
`|c₃| < 2 * √(c₁ * c₂)`, `1 < μ`, `V : ℝ → ℝ` is continuous on `[0, ∞)`, and on `{1 < V}` its right
derivative satisfies `d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) + c₃ * V t`, then
`V t ≤ max (V 0) 1` for all `t ≥ 0` and `V t ≤ 1` for all
`t ≥ μ / (c₁ * robustFxtsK1 c₁ c₂ c₃) * (π / 2 - arctan (robustFxtsK2 c₁ c₂ c₃))`. -/
theorem le_one_of_perturbed_bipower_lt {c₁ c₂ c₃ μ : ℝ} {V : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : |c₃| < 2 * √(c₁ * c₂)) (hμ : 1 < μ)
    (hcont : ContinuousOn V (Ici 0))
    (hderiv : ∀ t, 0 ≤ t → 1 < V t →
      ∃ d, HasDerivWithinAt V d (Ici t) t ∧
        d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) + c₃ * V t) :
    (∀ t, 0 ≤ t → V t ≤ max (V 0) 1) ∧
      (∀ t, μ / (c₁ * robustFxtsK1 c₁ c₂ c₃) *
        (Real.pi / 2 - Real.arctan (robustFxtsK2 c₁ c₂ c₃)) ≤ t → V t ≤ 1) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  have hanti_exc : AntitoneOn (fun t ↦ max (V t - 1) 0) (Ici 0) :=
    antitoneOn_max_sub_one_of_gt_one hcont fun t ht hgt1 ↦ by
      obtain ⟨d, hd, hdle⟩ := hderiv t ht hgt1
      exact ⟨d, hd, by linarith [(hasDerivAt_perturbed_arctan_primitive hc₁ hc₂ hc₃ hμ_pos
        (zero_lt_one.trans hgt1)).1]⟩
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hcmp := hanti_exc le_rfl ht ht; dsimp only at hcmp
    rcases le_total (V 0) 1 with h0 | h0
    · rw [max_eq_right (by linarith : V 0 - 1 ≤ 0)] at hcmp
      exact (by linarith [le_max_left (V t - 1) 0] : V t ≤ 1).trans (le_max_right _ _)
    · rw [max_eq_left (by linarith : 0 ≤ V 0 - 1)] at hcmp
      exact (by linarith [le_max_left (V t - 1) 0] : V t ≤ V 0).trans (le_max_left _ _)
  · let k₁ : ℝ := robustFxtsK1 c₁ c₂ c₃
    have hk₁_pos : 0 < k₁ := robustFxtsK1_pos hc₁ hc₂ hc₃
    have ht0 : 0 ≤ t :=
      (mul_pos (by positivity : 0 < μ / (c₁ * k₁))
        (sub_pos.mpr (Real.arctan_lt_pi_div_two _))).le.trans ht
    by_contra hgt1; push Not at hgt1
    have hVs_gt1 : ∀ s ∈ Icc 0 t, 1 < V s := fun s hs ↦ by
      have hcmp := hanti_exc hs.1 ht0 hs.2; dsimp only at hcmp
      by_contra hle1; push Not at hle1
      linarith [max_eq_right (by linarith : V s - 1 ≤ 0), le_max_left (V t - 1) 0]
    let Ψ₁ : ℝ → ℝ := fun w ↦ μ / (c₁ * k₁) * Real.arctan ((w ^ (1 / μ) - c₃ / (2 * c₁)) / k₁)
    have hcomp_cont : ContinuousOn (Ψ₁ ∘ V) (Icc 0 t) :=
      continuousOn_const.mul <| Real.continuous_arctan.comp_continuousOn <|
        ContinuousOn.div_const (ContinuousOn.sub ((hcont.mono Icc_subset_Ici_self).rpow_const
          fun s hs ↦ Or.inl (zero_lt_one.trans (hVs_gt1 s hs)).ne') continuousOn_const) _
    have hcmp := le_add_mul_of_hasDerivWithinAt_le (c := 1) ht0 hcomp_cont fun s hs ↦ by
      have hVs1 : 1 < V s := hVs_gt1 s (Ioo_subset_Icc_self hs)
      obtain ⟨d, hd, hdle⟩ := hderiv s hs.1.le hVs1
      obtain ⟨hden_pos, hΨ_deriv⟩ :=
        hasDerivAt_perturbed_arctan_primitive hc₁ hc₂ hc₃ hμ_pos (zero_lt_one.trans hVs1)
      refine ⟨(c₁ * V s ^ (1 + 1 / μ) + c₂ * V s ^ (1 - 1 / μ) - c₃ * V s)⁻¹ * d,
        hΨ_deriv.comp_hasDerivWithinAt s hd, ?_⟩
      refine (mul_le_mul_of_nonneg_left hdle (inv_pos.mpr hden_pos).le).trans_eq ?_
      rw [show -c₁ * V s ^ (1 + 1 / μ) - c₂ * V s ^ (1 - 1 / μ) + c₃ * V s =
        -(c₁ * V s ^ (1 + 1 / μ) + c₂ * V s ^ (1 - 1 / μ) - c₃ * V s) by ring,
        mul_neg, inv_mul_cancel₀ hden_pos.ne']
    have hΨ_gt1 : Ψ₁ 1 < Ψ₁ (V t) := mul_lt_mul_of_pos_left (Real.arctan_lt_arctan_iff.mpr <|
      (div_lt_div_iff_of_pos_right hk₁_pos).mpr <| sub_lt_sub_right
        (by simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hgt1 (by positivity)) _)
      (by positivity)
    have hΨ1_eq : Ψ₁ 1 = μ / (c₁ * k₁) * Real.arctan (robustFxtsK2 c₁ c₂ c₃) := by
      dsimp only [Ψ₁]; rw [Real.one_rpow, robustFxts_k2_eq hc₁]
    have hΨ0_lt : Ψ₁ (V 0) < μ / (c₁ * k₁) * (Real.pi / 2) :=
      mul_lt_mul_of_pos_left (Real.arctan_lt_pi_div_two _) (by positivity)
    simp only [Function.comp_def, one_mul, sub_zero] at hcmp
    linarith [mul_sub (μ / (c₁ * k₁)) (Real.pi / 2) (Real.arctan (robustFxtsK2 c₁ c₂ c₃))]

/-- **Large-perturbation scalar fixed-time sublevel entry**: if `0 < c₁`, `0 < c₂`,
`2 * √(c₁ * c₂) ≤ c₃`, `1 < μ`, `0 < k < 1`,
`1 < k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))`, `V : ℝ → ℝ` is continuous on `[0, ∞)` with
`V 0 ≤ (k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) ^ μ`, and on `{1 < V ≤ V₁*}` the right
derivative satisfies `d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) + c₃ * V t`, then
`V t` remains in `{V ≤ V₁*}` for all `t ≥ 0` and satisfies `V t ≤ 1` for all
`t ≥ μ * k / ((1 - k) * √(c₁ * c₂))`. -/
theorem le_one_of_perturbed_bipower_ge {c₁ c₂ c₃ μ k : ℝ} {V : ℝ → ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 2 * √(c₁ * c₂) ≤ c₃)
    (hμ : 1 < μ) (hk₀ : 0 < k) (hk₁ : k < 1)
    (hr : 1 < k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)))
    (hcont : ContinuousOn V (Ici 0))
    (hV₀ : V 0 ≤ (k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) ^ μ)
    (hderiv : ∀ t, 0 ≤ t → 1 < V t →
      V t ≤ (k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) ^ μ →
        ∃ d, HasDerivWithinAt V d (Ici t) t ∧
          d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) + c₃ * V t) :
    (∀ t, 0 ≤ t → V t ≤ (k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) ^ μ) ∧
      (∀ t, μ * k / ((1 - k) * √(c₁ * c₂)) ≤ t → V t ≤ 1) := by
  have hμ_pos : 0 < μ := zero_lt_one.trans hμ
  obtain ⟨_, hrminus_pos, hr_le, _, _, hscale⟩ := large_perturbation_roots_props hc₁ hc₂ hc₃
  let rminus : ℝ := (c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let rplus : ℝ := (c₃ + √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁)
  let ρ : ℝ := rplus / rminus
  let Vstar : ℝ := (k * rminus) ^ μ
  have hVstar_gt1 : 1 < Vstar := by
    simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hr hμ_pos
  have hu_of_le_Vstar : ∀ v : ℝ, 0 < v → v ≤ Vstar → v ^ (1 / μ) < rminus := fun v hv hv_le ↦
    (Real.rpow_le_rpow hv.le hv_le (by positivity)).trans_lt <| by
      rw [show Vstar ^ (1 / μ) = k * rminus by
        dsimp only [Vstar]
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hμ_pos.ne', Real.rpow_one]]
      exact (mul_lt_mul_of_pos_right hk₁ hrminus_pos).trans_eq (one_mul _)
  have hstay : ∀ t, 0 ≤ t → V t ≤ Vstar := by
    intro T hT; by_contra hgt; push Not at hgt
    let S : Set ℝ := {s ∈ Icc 0 T | V s ≤ Vstar}
    have hS_closed : IsClosed S :=
      (hcont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
    let tstar : ℝ := sSup S
    have htstar_mem : tstar ∈ S :=
      hS_closed.csSup_mem ⟨0, left_mem_Icc.mpr hT, hV₀⟩ ⟨T, fun _ hs ↦ hs.1.2⟩
    have htstar_lt : tstar < T :=
      lt_of_le_of_ne htstar_mem.1.2 fun h ↦ by linarith [h ▸ htstar_mem.2]
    have hafter : ∀ s ∈ Ioc tstar T, Vstar < V s := fun s hs ↦ by
      by_contra hle; push Not at hle
      exact not_le_of_gt hs.1
        (le_csSup ⟨T, fun _ h ↦ h.1.2⟩ ⟨⟨htstar_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩)
    have htstar_ge : Vstar ≤ V tstar := by
      have hne_nb : (𝓝[>] tstar).NeBot := inferInstance
      have hcont_gt : ContinuousWithinAt V (Ioi tstar) tstar :=
        (hcont tstar htstar_mem.1.1).mono fun _ (hs : _ ∈ Ioi tstar) ↦ htstar_mem.1.1.trans hs.le
      exact ge_of_tendsto hcont_gt <| by
        filter_upwards [Ioc_mem_nhdsGT htstar_lt] with s hs; exact (hafter s hs).le
    have htstar_eq : V tstar = Vstar := le_antisymm htstar_mem.2 htstar_ge
    obtain ⟨d, hd, hdle⟩ := hderiv tstar htstar_mem.1.1 (htstar_eq.symm ▸ hVstar_gt1) htstar_mem.2
    obtain ⟨hlow_pos, hlow_le, _⟩ := large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
      (zero_lt_one.trans (htstar_eq.symm ▸ hVstar_gt1))
      (hu_of_le_Vstar (V tstar) (zero_lt_one.trans (htstar_eq.symm ▸ hVstar_gt1)) htstar_mem.2)
    have hlow_pos' : 0 < V tstar ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V tstar ^ (1 / μ)) ^ 2) :=
      hlow_pos
    have hlow_le' : V tstar ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V tstar ^ (1 / μ)) ^ 2) ≤
        c₁ * V tstar ^ (1 + 1 / μ) + c₂ * V tstar ^ (1 - 1 / μ) - c₃ * V tstar := hlow_le
    have hsl : Tendsto (slope V tstar) (𝓝[>] tstar) (𝓝 d) := by
      have hd_gt := hd.mono Ioi_subset_Ici_self
      rwa [hasDerivWithinAt_iff_tendsto_slope,
        sdiff_eq_left.mpr (disjoint_singleton_right.mpr (lt_irrefl tstar))] at hd_gt
    have hd_neg : d < 0 := by linarith
    obtain ⟨s, hs_Ioc, hsl_neg⟩ := (Filter.Eventually.and (Ioc_mem_nhdsGT htstar_lt)
      (hsl.eventually (Iio_mem_nhds hd_neg))).exists
    rw [slope_def_field] at hsl_neg
    linarith [div_pos (by linarith [hafter s hs_Ioc] : 0 < V s - V tstar) (sub_pos.mpr hs_Ioc.1)]
  have hanti_exc : AntitoneOn (fun t ↦ max (V t - 1) 0) (Ici 0) :=
    antitoneOn_max_sub_one_of_gt_one hcont fun t ht hgt1 ↦ by
      obtain ⟨d, hd, hdle⟩ := hderiv t ht hgt1 (hstay t ht)
      obtain ⟨hlow_pos, hlow_le, _⟩ := large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
        (zero_lt_one.trans hgt1) (hu_of_le_Vstar (V t) (zero_lt_one.trans hgt1) (hstay t ht))
      have hlow_pos' : 0 < V t ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V t ^ (1 / μ)) ^ 2) :=
        hlow_pos
      have hlow_le' : V t ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V t ^ (1 / μ)) ^ 2) ≤
          c₁ * V t ^ (1 + 1 / μ) + c₂ * V t ^ (1 - 1 / μ) - c₃ * V t := hlow_le
      exact ⟨d, hd, by linarith⟩
  refine ⟨hstay, fun t ht ↦ ?_⟩
  have h1mk_pos : 0 < 1 - k := sub_pos.mpr hk₁
  have hsq_pos : 0 < √(c₁ * c₂) := Real.sqrt_pos.mpr (mul_pos hc₁ hc₂)
  have ht0 : 0 ≤ t := (by positivity : 0 ≤ μ * k / ((1 - k) * √(c₁ * c₂))).trans ht
  by_contra hgt1; push Not at hgt1
  have hVs_gt1 : ∀ s ∈ Icc 0 t, 1 < V s := fun s hs ↦ by
    have hcmp := hanti_exc hs.1 ht0 hs.2; dsimp only at hcmp
    by_contra hle1; push Not at hle1
    linarith [max_eq_right (by linarith : V s - 1 ≤ 0), le_max_left (V t - 1) 0]
  have hsqrtρ_pos : 0 < √ρ :=
    Real.sqrt_pos.mpr (div_pos (hrminus_pos.trans_le hr_le) hrminus_pos)
  let Ψ₂ : ℝ → ℝ := fun w ↦ μ / (c₁ * √ρ * (rminus - w ^ (1 / μ)))
  have hcomp_cont : ContinuousOn (Ψ₂ ∘ V) (Icc 0 t) :=
    continuousOn_const.div (continuousOn_const.mul (continuousOn_const.sub <|
      (hcont.mono Icc_subset_Ici_self).rpow_const
        fun s hs ↦ Or.inl (zero_lt_one.trans (hVs_gt1 s hs)).ne')) fun s hs ↦
      mul_ne_zero (mul_pos hc₁ hsqrtρ_pos).ne'
        (sub_pos.mpr (hu_of_le_Vstar (V s) (zero_lt_one.trans (hVs_gt1 s hs)) (hstay s hs.1))).ne'
  have hcmp := le_add_mul_of_hasDerivWithinAt_le (c := 1) ht0 hcomp_cont fun s hs ↦ by
    have hVs1 : 1 < V s := hVs_gt1 s (Ioo_subset_Icc_self hs)
    obtain ⟨d, hd, hdle⟩ := hderiv s hs.1.le hVs1 (hstay s hs.1.le)
    obtain ⟨hlow_pos, hlow_le, hΨ_deriv⟩ := large_perturbation_quad_lower hc₁ hc₂ hc₃ hμ_pos
      (zero_lt_one.trans hVs1) (hu_of_le_Vstar (V s) (zero_lt_one.trans hVs1) (hstay s hs.1.le))
    refine ⟨(V s ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V s ^ (1 / μ)) ^ 2))⁻¹ * d,
      hΨ_deriv.comp_hasDerivWithinAt s hd, ?_⟩
    have hlow_le' : V s ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V s ^ (1 / μ)) ^ 2) ≤
        c₁ * V s ^ (1 + 1 / μ) + c₂ * V s ^ (1 - 1 / μ) - c₃ * V s := hlow_le
    have hlow_pos' : 0 < V s ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V s ^ (1 / μ)) ^ 2) := hlow_pos
    refine (mul_le_mul_of_nonneg_left (by linarith :
      d ≤ -(V s ^ (1 - 1 / μ) * (c₁ * √ρ * (rminus - V s ^ (1 / μ)) ^ 2)))
      (inv_pos.mpr hlow_pos').le).trans_eq ?_
    rw [mul_neg, inv_mul_cancel₀ hlow_pos'.ne']
  have hV0_pow_le : V 0 ^ (1 / μ) ≤ k * rminus :=
    (Real.rpow_le_rpow (zero_lt_one.trans (hVs_gt1 0 (left_mem_Icc.mpr ht0))).le hV₀
      (by positivity)).trans_eq <| by
        change ((k * rminus) ^ μ) ^ (1 / μ) = k * rminus
        rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hμ_pos.ne', Real.rpow_one]
  have hΨ_gt1 : μ / (c₁ * √ρ * rminus) < Ψ₂ (V t) := by
    have hVt_pow_gt1 : 1 < V t ^ (1 / μ) := by
      simpa only [Real.one_rpow] using Real.rpow_lt_rpow zero_le_one hgt1 (by positivity)
    have hrm_vt_pos : 0 < rminus - V t ^ (1 / μ) :=
      sub_pos.mpr (hu_of_le_Vstar (V t) (zero_lt_one.trans hgt1) (hstay t ht0))
    exact div_lt_div_of_pos_left hμ_pos (by positivity)
      (mul_lt_mul_of_pos_left (by linarith) (by positivity))
  have hΨ0_le : Ψ₂ (V 0) ≤ μ / (c₁ * √ρ * ((1 - k) * rminus)) :=
    div_le_div_of_nonneg_left hμ_pos.le (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hdiff_eq : μ / (c₁ * √ρ * ((1 - k) * rminus)) - μ / (c₁ * √ρ * rminus) =
      μ * k / ((1 - k) * √(c₁ * c₂)) := by
    rw [show c₁ * √ρ * ((1 - k) * rminus) = (1 - k) * (c₁ * √ρ * rminus) by ring, hscale]
    field_simp [h1mk_pos.ne', hsq_pos.ne']; ring
  simp only [Function.comp_def, one_mul, sub_zero] at hcmp; linarith

/-- Sharpness witness for `le_one_of_perturbed_bipower_ge`: at `c₁ = 1, c₂ = 1, c₃ = 2, μ = 2,
k = 1 / 2`, `2 * √(c₁ * c₂) ≤ c₃` while `Vstar = 1 / 4 ≤ 1`, and `V t = 1 / 4 + t` satisfies the
differential inequality vacuously on `{1 < V ≤ 1 / 4}` yet exceeds `1` at `t = 2`. -/
theorem perturbed_bipower_ge_not_invariant_of_le_one :
    let c₁ : ℝ := 1
    let c₂ : ℝ := 1
    let c₃ : ℝ := 2
    let μ : ℝ := 2
    let k : ℝ := 1 / 2
    let Vstar : ℝ := (k * ((c₃ - √(c₃ ^ 2 - 4 * c₁ * c₂)) / (2 * c₁))) ^ μ
    let V : ℝ → ℝ := fun t ↦ 1 / 4 + t
    2 * √(c₁ * c₂) ≤ c₃ ∧ Vstar = 1 / 4 ∧ ContinuousOn V (Ici 0) ∧ V 0 ≤ Vstar ∧
      (∀ t, 0 ≤ t → 1 < V t → V t ≤ Vstar →
        ∃ d, HasDerivWithinAt V d (Ici t) t ∧
          d ≤ -c₁ * V t ^ (1 + 1 / μ) - c₂ * V t ^ (1 - 1 / μ) + c₃ * V t) ∧
      1 < V (μ * k / ((1 - k) * √(c₁ * c₂))) := by
  refine ⟨by norm_num, by norm_num, continuousOn_const.add continuousOn_id, by norm_num,
    fun t _ hgt1 hle ↦ ?_, by norm_num⟩
  linarith [show (1 / 2 * ((2 - √((2 : ℝ) ^ 2 - 4 * 1 * 1)) / (2 * 1))) ^ (2 : ℝ) = 1 / 4 by
    norm_num]

/-! ## 4. Euclidean Bi-Power Perturbation Product Lower Bound -/

/-- Bi-power vector perturbation product
`⟪x, y⟫_ℝ * (a * ‖x + y‖ ^ (2 / m) + b / ‖x + y‖ ^ (2 / m))`. -/
noncomputable def perturbationProduct {n : ℕ} (a b m : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ x y * (a * ‖x + y‖ ^ (2 / m) + b / ‖x + y‖ ^ (2 / m))

/-- Definitional equality for `perturbationProduct`. -/
theorem perturbationProduct_def {n : ℕ} (a b m : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    perturbationProduct a b m x y =
      inner ℝ x y * (a * ‖x + y‖ ^ (2 / m) + b / ‖x + y‖ ^ (2 / m)) := rfl

@[simp, grind =]
theorem perturbationProduct_zero_left {n : ℕ} (a b m : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    perturbationProduct a b m 0 y = 0 := by simp [perturbationProduct_def]

@[simp, grind =]
theorem perturbationProduct_zero_right {n : ℕ} (a b m : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    perturbationProduct a b m x 0 = 0 := by simp [perturbationProduct_def]

private lemma mul_rpow_self {x p : ℝ} (hx : 0 < x) : x * x ^ p = x ^ (1 + p) := by
  rw [Real.rpow_add hx 1 p, Real.rpow_one]

/-- **Euclidean bi-power perturbation lower bound**: for `0 < a`, `0 < b`, `2 < m`, `0 < By`,
`‖y‖ ≤ By`, and `2 * By < ‖x‖` in `EuclideanSpace ℝ (Fin n)`, `perturbationProduct a b m x y` is
bounded below by `-By * (a * ‖x‖ ^ (1 + 2 / m) + 2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m))`. -/
theorem perturbationProduct_ge {n : ℕ} {a b m By : ℝ} {x y : EuclideanSpace ℝ (Fin n)}
    (ha : 0 < a) (hb : 0 < b) (hm : 2 < m) (hBy : 0 < By) (hy : ‖y‖ ≤ By) (hx : 2 * By < ‖x‖) :
    -By * (a * ‖x‖ ^ (1 + 2 / m) + 2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m)) ≤
      perturbationProduct a b m x y := by
  rw [perturbationProduct_def, mul_add]
  have hm_pos : 0 < m := by linarith
  have h2m_pos : 0 < 2 / m := div_pos zero_lt_two hm_pos
  have h2m_lt1 : 2 / m < 1 := (div_lt_one hm_pos).mpr hm
  have hx_pos : 0 < ‖x‖ := by linarith
  have hxy_gt : ‖x‖ / 2 < ‖x + y‖ := by
    have htri : ‖x‖ ≤ ‖x + y‖ + ‖y‖ := by
      simpa only [add_sub_cancel_right] using norm_sub_le (x + y) y
    linarith
  have hxy_pos : 0 < ‖x + y‖ := (half_pos hx_pos).trans hxy_gt
  have hcs : -inner ℝ x y ≤ By * ‖x‖ := by
    have h1 : -inner ℝ x y ≤ ‖x‖ * ‖y‖ := by linarith [(abs_le.mp (abs_real_inner_le_norm x y)).1]
    linarith [mul_le_mul_of_nonneg_left hy hx_pos.le]
  have hb_term : -By * (2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m)) ≤
      inner ℝ x y * (b / ‖x + y‖ ^ (2 / m)) := by
    rcases le_or_gt 0 (inner ℝ x y) with hinn | hinn
    · have : 0 ≤ By * (2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m)) := by positivity
      have : 0 ≤ inner ℝ x y * (b / ‖x + y‖ ^ (2 / m)) := by positivity
      linarith
    · have hdiv_le : b / ‖x + y‖ ^ (2 / m) ≤ b / (‖x‖ / 2) ^ (2 / m) :=
        div_le_div_of_nonneg_left hb.le (Real.rpow_pos_of_pos (half_pos hx_pos) _)
          (Real.rpow_le_rpow (half_pos hx_pos).le hxy_gt.le h2m_pos.le)
      have hmul := mul_le_mul hcs hdiv_le (by positivity) (by positivity)
      have hrhs : By * ‖x‖ * (b / (‖x‖ / 2) ^ (2 / m)) =
          By * (2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m)) := by
        rw [Real.div_rpow hx_pos.le zero_le_two, div_div_eq_mul_div, div_eq_mul_inv,
          ← Real.rpow_neg hx_pos.le]
        calc
          By * ‖x‖ * (b * 2 ^ (2 / m) * ‖x‖ ^ (-(2 / m))) =
              By * (2 ^ (2 / m) * b * (‖x‖ * ‖x‖ ^ (-(2 / m)))) := by ring
          _ = By * (2 ^ (2 / m) * b * ‖x‖ ^ (1 - 2 / m)) := by
            rw [mul_rpow_self hx_pos, sub_eq_add_neg]
      linarith
  have ha_term : -By * (a * ‖x‖ ^ (1 + 2 / m)) ≤ inner ℝ x y * (a * ‖x + y‖ ^ (2 / m)) := by
    suffices hcore : -By * ‖x‖ ^ (1 + 2 / m) ≤ inner ℝ x y * ‖x + y‖ ^ (2 / m) by
      linarith [mul_le_mul_of_nonneg_left hcore ha.le]
    rcases le_or_gt 0 (inner ℝ x y) with hinn | hinn
    · have : 0 ≤ By * ‖x‖ ^ (1 + 2 / m) := by positivity
      have : 0 ≤ inner ℝ x y * ‖x + y‖ ^ (2 / m) := by positivity
      linarith
    · rcases le_or_gt (2 * inner ℝ x y + ‖y‖ ^ 2) 0 with hquad | hquad
      · have hnorm_le : ‖x + y‖ ≤ ‖x‖ := by
          have habs := sq_le_sq.mp (by linarith [norm_add_sq_real x y] : ‖x + y‖ ^ 2 ≤ ‖x‖ ^ 2)
          rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hx_pos.le] at habs
        have hmul := mul_le_mul hcs (Real.rpow_le_rpow hxy_pos.le hnorm_le h2m_pos.le)
          (by positivity) (by positivity)
        linarith [show By * ‖x‖ * ‖x‖ ^ (2 / m) = By * ‖x‖ ^ (1 + 2 / m) by
          rw [mul_assoc, mul_rpow_self hx_pos]]
      · have hBy_sq_lt : By * By < (‖x‖ / 2) * By := mul_lt_mul_of_pos_right (by linarith) hBy
        have hinn_bound : -inner ℝ x y ≤ ‖x‖ / 4 * By := by nlinarith [norm_nonneg y]
        have h2pow_lt : (2 : ℝ) ^ (2 / m) ≤ 4 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two h2m_lt1.le).trans (by norm_num)
        have hpow_bound : ‖x + y‖ ^ (2 / m) ≤ 4 * ‖x‖ ^ (2 / m) :=
          ((Real.rpow_le_rpow hxy_pos.le (by linarith [norm_add_le x y]) h2m_pos.le).trans_eq
            (Real.mul_rpow zero_le_two hx_pos.le)).trans
              (mul_le_mul_of_nonneg_right h2pow_lt (by positivity))
        have hmul := mul_le_mul hinn_bound hpow_bound (by positivity) (by positivity)
        linarith [show ‖x‖ / 4 * By * (4 * ‖x‖ ^ (2 / m)) = By * ‖x‖ ^ (1 + 2 / m) by
          rw [show ‖x‖ / 4 * By * (4 * ‖x‖ ^ (2 / m)) = By * (‖x‖ * ‖x‖ ^ (2 / m)) by ring,
            mul_rpow_self hx_pos]]
  linarith

/-- Non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` instantiating `perturbationProduct_ge` on
`x = ![3, 0]` and `y = ![-1 / 2, √3 / 2]` (`‖y‖ = 1 ≤ 1`, `2 * 1 < 3 = ‖x‖`). -/
theorem perturbationProduct_ge_fin2_witness :
    ∃ x y : EuclideanSpace ℝ (Fin 2),
      ‖y‖ = 1 ∧ 2 * (1 : ℝ) < ‖x‖ ∧ inner ℝ x y < 0 ∧
        -(1 : ℝ) * (1 * ‖x‖ ^ (1 + 2 / (4 : ℝ)) + 2 ^ (2 / (4 : ℝ)) * 1 * ‖x‖ ^ (1 - 2 / (4 : ℝ))) ≤
          perturbationProduct 1 1 4 x y := by
  let x : EuclideanSpace ℝ (Fin 2) := !₂[3, 0]
  let y : EuclideanSpace ℝ (Fin 2) := !₂[-1 / 2, √3 / 2]
  have hy_norm : ‖y‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, y, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    have hsum : (-1 / 2 : ℝ) ^ 2 + (√3 / 2) ^ 2 = 1 ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    simpa only [← hsum] using Real.sqrt_sq zero_le_one
  have hx_norm : ‖x‖ = 3 := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, x, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    rw [show (3 : ℝ) ^ 2 + 0 ^ 2 = 3 ^ 2 by ring, Real.sqrt_sq (by norm_num)]
  have hinn : inner ℝ x y < 0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, Fin.sum_univ_two, x, y, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]; norm_num
  exact ⟨x, y, hy_norm, by linarith, hinn, perturbationProduct_ge zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one hy_norm.le (by linarith)⟩

end Papers.arxiv_2204_10453

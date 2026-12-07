module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fangyao Zhu, Juntao Huang, Yang Yang,
   "Bound-preserving discontinuous Galerkin methods with modified Patankar time integrations for
   chemical reacting flows", arXiv:2211.05600, https://arxiv.org/abs/2211.05600. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2211_05600.CoupledScheme

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Numerical Benchmark Models and Analytical Verifications (Section 4)

Formalization of the ODE and reactive Euler test systems in Section 4 of Zhu, Huang, and Yang
(`arXiv:2211.05600v1`):
* **Example 4.1** (`ex1System`, `ex1ExactC1`, `ex1ExactC2`,
  `ex1_mpms2_and_mpms3_local_error_nonvacuous`): linear two-species reversible
  production–destruction ODE `dc₁/dt = c₂ - a c₁`, `dc₂/dt = a c₁ - c₂`, its exact analytical
  solution, mass conservation `c₁(t) + c₂(t) = c₁⁰ + c₂⁰`, strict positivity for all `t ≥ 0`, and
  non-vacuity instantiation of the MPMS2/MPMS3 local truncation and one-step local error theorems.
* **Example 4.2** (`ex2System`, `ex2Convection`, `ex2InitState`): nonlinear three-species
  production–destruction system with convection terms `(F₁, F₂, F₃) = (c₁c₂c₃, c₃/c₂, c₂²c₃²)` and
  unit background rates `p_{ij} = d_{ij} = 1`.
* **Example 4.3** (`ex3OmegaPos`, `ex3OmegaNeg`, `ex3System`, `ex3System_rhs`, `ex3Kf`, `ex3Kb`,
  `ex3_benchmark_balanced`, `ex3LeftState`, `ex3RightState`, `ex3GeneralGamma`,
  `ex3LeftGeneralState`, `ex3RightGeneralState`, `ex3GeneralInitialStates_valid`):
  one-dimensional three-species reactive Euler production–destruction decomposition
  `2 M₁ ω = ω₊ - ω₋`, Arrhenius rate laws, general-EOS adiabatic index
  `γ = 1 + p / (T ∑ ρ_s e_s'(T))` (`paper.tex:694`), and initial-state admissibility.
* **Examples 4.4 & 4.5** (`twoSpeciesReactiveSystem`, `twoSpeciesReactiveSystem_isNonEndothermic`,
  `twoSpeciesStateOfPrimitive`, `ex4InnerState`, `ex4OuterState`, `ex4States_valid`,
  `ex5LeftState`, `ex5RightState`, `ex5RightStatePrinted5Tuple`,
  `ex5RightState_typo_neg_pressure`): two-species conservative reformulation `(ρ Y, ρ Z, m, n, E)`
  of the 2D reactive Euler equations (`Eq. (4.1)`) and verification of the detonation diffraction
  initial states.

## Source correspondence

* `paper.tex` (`Example 4.1`–`Example 4.5`, `Eq. (4.1)`): lines 574–764.

## Formalization Notes

* In `paper.tex` (`Example 4.3`, lines 667–696), the three-species 1D reactive Euler benchmark
  uses a general composition- and temperature-dependent equation of state with adiabatic index
  `γ = 1 + p / (T ∑_{s=1}^3 ρ_s e_s'(T))` (`paper.tex:694`), without printing closed-form
  formulas for `e_s(T)`. `ex3GeneralGamma`, `ex3LeftGeneralState`, `ex3RightGeneralState`, and
  `ex3GeneralInitialStates_valid` formalize this general EOS directly in terms of `e_s(T)` and
  `e_s'(T)`, while `ex3LeftState` and `ex3RightState` specialize the initial total energy to the
  constant-`γ` caloric formula `p / (γ - 1) + ∑ i, c_i q_i` (with `p_L = 1000, p_R = 1`).
* In `paper.tex` (`Example 4.5`, line 762), the right initial state
  `(ρ, u, v, E, Y)` is printed with 6 entries `(1, 0, 0, 5, 5, 1)` instead of 5 entries; dropping
  the duplicated `5` gives `(1, 0, 0, 5, 1)` (`ex5RightStatePrinted5Tuple`), which has negative
  pressure `p = -9` (`ex5RightState_typo_neg_pressure`), whereas the 5-component state
  `(1, 0, 0, 55, 1)` (`ex5RightState`, having `p = 1 > 0` for `γ = 1.2, q = 50, Y = 1`) is
  verified below.
-/

public section

namespace Papers.arxiv_2211_05600

open scoped BigOperators Topology
open Filter Asymptotics

/-! ### Example 4.1: Linear Two-Species Production–Destruction ODE -/

/-- Production–destruction system for Example 4.1 (`dc₁/dt = c₂ - a c₁`, `dc₂/dt = a c₁ - c₂`). -/
def ex1System (a : ℝ) : ProdDestrSystem (Fin 2) where
  p c i j := if i = 0 ∧ j = 1 then c 1 else if i = 1 ∧ j = 0 then a * c 0 else 0
  d c i j := if i = 1 ∧ j = 0 then c 1 else if i = 0 ∧ j = 1 then a * c 0 else 0

lemma ex1System_def (a : ℝ) :
    ex1System a =
      { p := fun c i j ↦ if i = 0 ∧ j = 1 then c 1 else if i = 1 ∧ j = 0 then a * c 0 else 0
        d := fun c i j ↦ if i = 1 ∧ j = 0 then c 1 else if i = 0 ∧ j = 1 then a * c 0 else 0 } := by
  rfl

lemma ex1System_isBalanced {a : ℝ} (ha : 0 ≤ a) : (ex1System a).IsBalanced := by
  rw [ProdDestrSystem.isBalanced_def]
  intro c hc i j
  fin_cases i <;> fin_cases j <;> dsimp [ex1System]
  · simp
  · refine ⟨hc 1, rfl⟩
  · refine ⟨mul_nonneg ha (hc 0), rfl⟩
  · simp

lemma ex1System_rhs (a : ℝ) (c : Fin 2 → ℝ) :
    (ex1System a).rhs c 0 = c 1 - a * c 0 ∧
    (ex1System a).rhs c 1 = a * c 0 - c 1 := by
  simp [ex1System, sub_eq_add_neg]

/-- Exact first-species solution `c₁(t) = (1 + b exp(-(a + 1) t)) c₁^∞` of Example 4.1. -/
noncomputable def ex1ExactC1 (a c₁₀ c₂₀ t : ℝ) : ℝ :=
  let c₁Inf := (c₁₀ + c₂₀) / (a + 1)
  let b := c₁₀ / c₁Inf - 1
  (1 + b * Real.exp (-(a + 1) * t)) * c₁Inf

lemma ex1ExactC1_def (a c₁₀ c₂₀ t : ℝ) :
    ex1ExactC1 a c₁₀ c₂₀ t =
      let c₁Inf := (c₁₀ + c₂₀) / (a + 1)
      let b := c₁₀ / c₁Inf - 1
      (1 + b * Real.exp (-(a + 1) * t)) * c₁Inf := by rfl

/-- Exact second-species solution `c₂(t) = c₁⁰ + c₂⁰ - c₁(t)` of Example 4.1. -/
noncomputable def ex1ExactC2 (a c₁₀ c₂₀ t : ℝ) : ℝ :=
  c₁₀ + c₂₀ - ex1ExactC1 a c₁₀ c₂₀ t

lemma ex1ExactC2_def (a c₁₀ c₂₀ t : ℝ) :
    ex1ExactC2 a c₁₀ c₂₀ t = c₁₀ + c₂₀ - ex1ExactC1 a c₁₀ c₂₀ t := by rfl

/-- Exact total mass conservation `c₁(t) + c₂(t) = c₁⁰ + c₂⁰` in Example 4.1. -/
theorem ex1Exact_sum (a c₁₀ c₂₀ t : ℝ) :
    ex1ExactC1 a c₁₀ c₂₀ t + ex1ExactC2 a c₁₀ c₂₀ t = c₁₀ + c₂₀ := by
  dsimp [ex1ExactC2]
  ring

/-- Initial value verification `c₁(0) = c₁⁰` and `c₂(0) = c₂⁰` in Example 4.1. -/
theorem ex1Exact_initial {a c₁₀ c₂₀ : ℝ} (ha : a + 1 ≠ 0) (hsum : c₁₀ + c₂₀ ≠ 0) :
    ex1ExactC1 a c₁₀ c₂₀ 0 = c₁₀ ∧ ex1ExactC2 a c₁₀ c₂₀ 0 = c₂₀ := by
  have hcInf : (c₁₀ + c₂₀) / (a + 1) ≠ 0 := div_ne_zero hsum ha
  have h1 : ex1ExactC1 a c₁₀ c₂₀ 0 = c₁₀ := by
    dsimp [ex1ExactC1]
    simp only [mul_zero, Real.exp_zero, mul_one]
    field_simp [hcInf]
    ring
  refine ⟨h1, ?_⟩
  dsimp [ex1ExactC2]
  rw [h1]
  ring

/-- Exact ODE satisfaction `dc₁/dt = c₂ - a c₁` and `dc₂/dt = a c₁ - c₂` in Example 4.1. -/
theorem ex1Exact_ode {a c₁₀ c₂₀ : ℝ} (ha : a + 1 ≠ 0) (hsum : c₁₀ + c₂₀ ≠ 0) (t : ℝ) :
    HasDerivAt (ex1ExactC1 a c₁₀ c₂₀) (ex1ExactC2 a c₁₀ c₂₀ t - a * ex1ExactC1 a c₁₀ c₂₀ t) t ∧
    HasDerivAt (ex1ExactC2 a c₁₀ c₂₀) (a * ex1ExactC1 a c₁₀ c₂₀ t - ex1ExactC2 a c₁₀ c₂₀ t) t := by
  set c₁Inf := (c₁₀ + c₂₀) / (a + 1)
  set b := c₁₀ / c₁Inf - 1
  have hlin : HasDerivAt (fun s : ℝ ↦ -(a + 1) * s) (-(a + 1)) t := by
    simpa using (hasDerivAt_id t).const_mul (-(a + 1))
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-(a + 1) * s))
      (Real.exp (-(a + 1) * t) * (-(a + 1))) t :=
    (Real.hasDerivAt_exp _).comp t hlin
  have hd1 : HasDerivAt (ex1ExactC1 a c₁₀ c₂₀)
      ((b * (Real.exp (-(a + 1) * t) * (-(a + 1)))) * c₁Inf) t :=
    ((hexp.const_mul b).const_add 1).mul_const c₁Inf
  have halg : (b * (Real.exp (-(a + 1) * t) * (-(a + 1)))) * c₁Inf =
      ex1ExactC2 a c₁₀ c₂₀ t - a * ex1ExactC1 a c₁₀ c₂₀ t := by
    dsimp [ex1ExactC2, ex1ExactC1, b, c₁Inf]
    field_simp [ha, hsum]
    ring
  rw [halg] at hd1
  refine ⟨hd1, ?_⟩
  have hd2 : HasDerivAt (ex1ExactC2 a c₁₀ c₂₀)
      (-(ex1ExactC2 a c₁₀ c₂₀ t - a * ex1ExactC1 a c₁₀ c₂₀ t)) t :=
    hd1.const_sub (c₁₀ + c₂₀)
  convert hd2 using 1
  ring

/-- Global strict positivity `c₁(t) > 0` and `c₂(t) > 0` for all `t ≥ 0` in Example 4.1. -/
theorem ex1Exact_pos {a c₁₀ c₂₀ t : ℝ} (ha : 0 < a) (hc₁ : 0 < c₁₀) (hc₂ : 0 < c₂₀) (ht : 0 ≤ t) :
    0 < ex1ExactC1 a c₁₀ c₂₀ t ∧ 0 < ex1ExactC2 a c₁₀ c₂₀ t := by
  have ha1 : 0 < a + 1 := by linarith
  have hsum : 0 < c₁₀ + c₂₀ := add_pos hc₁ hc₂
  set c₁Inf := (c₁₀ + c₂₀) / (a + 1)
  have hcInf_pos : 0 < c₁Inf := div_pos hsum ha1
  set e := Real.exp (-(a + 1) * t)
  have he_pos : 0 < e := Real.exp_pos _
  have he_le : e ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have h1_eq : ex1ExactC1 a c₁₀ c₂₀ t = e * c₁₀ + (1 - e) * c₁Inf := by
    dsimp [ex1ExactC1]
    change (1 + (c₁₀ / ((c₁₀ + c₂₀) / (a + 1)) - 1) * e) * ((c₁₀ + c₂₀) / (a + 1)) =
      e * c₁₀ + (1 - e) * ((c₁₀ + c₂₀) / (a + 1))
    field_simp [ha1.ne']
    ring
  have h2_eq : ex1ExactC2 a c₁₀ c₂₀ t = e * c₂₀ + (1 - e) * (a * c₁Inf) := by
    dsimp [ex1ExactC2]
    rw [h1_eq]
    change c₁₀ + c₂₀ - (e * c₁₀ + (1 - e) * ((c₁₀ + c₂₀) / (a + 1))) =
      e * c₂₀ + (1 - e) * (a * ((c₁₀ + c₂₀) / (a + 1)))
    field_simp [ha1.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [h1_eq]
    nlinarith [mul_pos he_pos hc₁, mul_nonneg (sub_nonneg.mpr he_le) hcInf_pos.le]
  · rw [h2_eq]
    nlinarith [mul_pos he_pos hc₂, mul_nonneg (sub_nonneg.mpr he_le) (mul_pos ha hcInf_pos).le]

/-- Benchmark initial values `c₁⁰ = 4.5, c₂⁰ = 3.2, a = 2.7` of Example 4.1 (`paper.tex:592`). -/
theorem ex1_benchmark_valid :
    (ex1System (27 / 10 : ℝ)).IsBalanced ∧
    0 < ex1ExactC1 (27 / 10 : ℝ) (45 / 10 : ℝ) (32 / 10 : ℝ) 1 ∧
    0 < ex1ExactC2 (27 / 10 : ℝ) (45 / 10 : ℝ) (32 / 10 : ℝ) 1 := by
  refine ⟨ex1System_isBalanced (by norm_num), ?_⟩
  exact ex1Exact_pos (by norm_num) (by norm_num) (by norm_num) zero_le_one

/-- Concrete non-vacuity witness for the MPMS2 and MPMS3 local truncation and one-step local
error estimates (`mpms2Sigma_isBigO`, `mpms2_local_truncation_order`,
`mpms2Step_local_error_isBigO`, `mpms3Sigma_isBigO`, `mpms3_local_truncation_order`,
`mpms3Step_local_error_isBigO`) along the exact analytical solution of Example 4.1
(`a = 27/10`, `c₁⁰ = 45/10`, `c₂⁰ = 32/10`, `t_* = 1`, `paper.tex:576-593`). -/
theorem ex1_mpms2_and_mpms3_local_error_nonvacuous :
    let a : ℝ := 27 / 10
    let c₁₀ : ℝ := 45 / 10
    let c₂₀ : ℝ := 32 / 10
    let tStar : ℝ := 1
    let c : Fin 2 → ℝ → ℝ := ![ex1ExactC1 a c₁₀ c₂₀, ex1ExactC2 a c₁₀ c₂₀]
    (∀ i : Fin 2, ContDiff ℝ 5 (c i)) ∧
    (∀ i : Fin 2, 0 < c i tStar) ∧
    (∀ (i : Fin 2) (t : ℝ), deriv (c i) t = (ex1System a).rhs (fun j ↦ c j t) i) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦ mpms2Sigma 1 1
        (fun j ↦ c j (tStar - 3 * dt))
        (fun j ↦ c j (tStar - 2 * dt))
        (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 2)) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦
        let cPrev2 := fun j ↦ c j (tStar - 3 * dt)
        let cPrev1 := fun j ↦ c j (tStar - 2 * dt)
        let cCurr := fun j ↦ c j (tStar - dt)
        let σ := mpms2Sigma 1 1 cPrev2 cPrev1 cCurr
        c i tStar - ((1 / 4 : ℝ) * cPrev2 i + (3 / 4 : ℝ) * cCurr i +
          (3 / 2 : ℝ) * dt * (∑ j, (ex1System a).p cCurr i j * (c j tStar / σ j) -
            ∑ j, (ex1System a).d cCurr i j * (c i tStar / σ i)))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 3)) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦ mpms2Step (ex1System a) dt 1 1
        (fun j ↦ c j (tStar - 3 * dt))
        (fun j ↦ c j (tStar - 2 * dt))
        (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 3)) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦ mpms3Sigma 2 0 (-2)
        (fun j ↦ c j (tStar - 4 * dt))
        (fun j ↦ c j (tStar - 3 * dt))
        (fun j ↦ c j (tStar - 2 * dt))
        (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝 (0 : ℝ)] (fun dt : ℝ ↦ dt ^ 3)) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦
        let cPrev3 := fun j ↦ c j (tStar - 4 * dt)
        let cPrev2 := fun j ↦ c j (tStar - 3 * dt)
        let cPrev1 := fun j ↦ c j (tStar - 2 * dt)
        let cCurr := fun j ↦ c j (tStar - dt)
        let σ := mpms3Sigma 2 0 (-2) cPrev3 cPrev2 cPrev1 cCurr
        c i tStar - ((11 / 27 : ℝ) * cPrev3 i + (16 / 27 : ℝ) * cCurr i +
          dt * (∑ j, ((4 / 9 : ℝ) * (ex1System a).p cPrev3 i j +
              (16 / 9 : ℝ) * (ex1System a).p cCurr i j) * (c j tStar / σ j) -
            ∑ j, ((4 / 9 : ℝ) * (ex1System a).d cPrev3 i j +
              (16 / 9 : ℝ) * (ex1System a).d cCurr i j) * (c i tStar / σ i)))) =O[𝓝 (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 4)) ∧
    (∀ i : Fin 2,
      (fun dt : ℝ ↦ mpms3Step (ex1System a) dt 2 0 (-2)
        (fun j ↦ c j (tStar - 4 * dt))
        (fun j ↦ c j (tStar - 3 * dt))
        (fun j ↦ c j (tStar - 2 * dt))
        (fun j ↦ c j (tStar - dt)) i - c i tStar) =O[𝓝[≥] (0 : ℝ)]
        (fun dt : ℝ ↦ dt ^ 4)) := by
  dsimp only
  set a : ℝ := 27 / 10
  set c₁₀ : ℝ := 45 / 10
  set c₂₀ : ℝ := 32 / 10
  set tStar : ℝ := 1
  let c : Fin 2 → ℝ → ℝ := ![ex1ExactC1 a c₁₀ c₂₀, ex1ExactC2 a c₁₀ c₂₀]
  have hcd1 : ContDiff ℝ 5 (ex1ExactC1 a c₁₀ c₂₀) := by
    have hexp : ContDiff ℝ 5 (fun t : ℝ ↦ Real.exp (-(a + 1) * t)) :=
      (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
    exact (contDiff_const.add (contDiff_const.mul hexp)).mul contDiff_const
  have hcd2 : ContDiff ℝ 5 (ex1ExactC2 a c₁₀ c₂₀) := contDiff_const.sub hcd1
  have hc : ∀ i : Fin 2, ContDiff ℝ 5 (c i) := fun i ↦ by
    fin_cases i
    · exact hcd1
    · exact hcd2
  have hc4 : ∀ i : Fin 2, ContDiff ℝ 4 (c i) := fun i ↦ (hc i).of_le (by norm_num)
  have hc2 : ∀ i : Fin 2, ContDiff ℝ 2 (c i) := fun i ↦ (hc i).of_le (by norm_num)
  have hpos : ∀ i : Fin 2, 0 < c i tStar := by
    obtain ⟨_, hp1, hp2⟩ := ex1_benchmark_valid
    intro i
    fin_cases i
    · exact hp1
    · exact hp2
  have hode : ∀ (i : Fin 2) (t : ℝ), deriv (c i) t = (ex1System a).rhs (fun j ↦ c j t) i := by
    intro i t
    obtain ⟨hd1, hd2⟩ :=
      ex1Exact_ode (a := a) (c₁₀ := c₁₀) (c₂₀ := c₂₀) (by norm_num [a]) (by norm_num [c₁₀, c₂₀]) t
    obtain ⟨hr1, hr2⟩ := ex1System_rhs a (fun j ↦ c j t)
    fin_cases i
    · change deriv (ex1ExactC1 a c₁₀ c₂₀) t = (ex1System a).rhs (fun j ↦ c j t) 0
      rw [hd1.deriv, hr1]
      rfl
    · change deriv (ex1ExactC2 a c₁₀ c₂₀) t = (ex1System a).rhs (fun j ↦ c j t) 1
      rw [hd2.deriv, hr2]
      rfl
  have hp_cont : ∀ i j : Fin 2,
      Continuous fun dt : ℝ ↦ (ex1System a).p (fun k ↦ c k (tStar - dt)) i j := by
    intro i j
    have hc1_cont : Continuous fun dt : ℝ ↦ c 1 (tStar - dt) :=
      (hc 1).continuous.comp (continuous_const.sub continuous_id)
    have hc0_cont : Continuous fun dt : ℝ ↦ c 0 (tStar - dt) :=
      (hc 0).continuous.comp (continuous_const.sub continuous_id)
    fin_cases i <;> fin_cases j <;> dsimp [ex1System]
    · exact continuous_const
    · exact hc1_cont
    · exact continuous_const.mul hc0_cont
    · exact continuous_const
  have hp4_cont : ∀ i j : Fin 2,
      Continuous fun dt : ℝ ↦ (ex1System a).p (fun k ↦ c k (tStar - 4 * dt)) i j := by
    intro i j
    have hc1_cont : Continuous fun dt : ℝ ↦ c 1 (tStar - 4 * dt) :=
      (hc 1).continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hc0_cont : Continuous fun dt : ℝ ↦ c 0 (tStar - 4 * dt) :=
      (hc 0).continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
    fin_cases i <;> fin_cases j <;> dsimp [ex1System]
    · exact continuous_const
    · exact hc1_cont
    · exact continuous_const.mul hc0_cont
    · exact continuous_const
  have hd_cont : ∀ i j : Fin 2,
      Continuous fun dt : ℝ ↦ (ex1System a).d (fun k ↦ c k (tStar - dt)) i j := by
    intro i j
    have hc1_cont : Continuous fun dt : ℝ ↦ c 1 (tStar - dt) :=
      (hc 1).continuous.comp (continuous_const.sub continuous_id)
    have hc0_cont : Continuous fun dt : ℝ ↦ c 0 (tStar - dt) :=
      (hc 0).continuous.comp (continuous_const.sub continuous_id)
    fin_cases i <;> fin_cases j <;> dsimp [ex1System]
    · exact continuous_const
    · exact continuous_const.mul hc0_cont
    · exact hc1_cont
    · exact continuous_const
  have hd4_cont : ∀ i j : Fin 2,
      Continuous fun dt : ℝ ↦ (ex1System a).d (fun k ↦ c k (tStar - 4 * dt)) i j := by
    intro i j
    have hc1_cont : Continuous fun dt : ℝ ↦ c 1 (tStar - 4 * dt) :=
      (hc 1).continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
    have hc0_cont : Continuous fun dt : ℝ ↦ c 0 (tStar - 4 * dt) :=
      (hc 0).continuous.comp (continuous_const.sub (continuous_const.mul continuous_id))
    fin_cases i <;> fin_cases j <;> dsimp [ex1System]
    · exact continuous_const
    · exact continuous_const.mul hc0_cont
    · exact hc1_cont
    · exact continuous_const
  have hbal : (ex1System a).IsBalanced := ex1System_isBalanced (by norm_num [a])
  have hsr2 : (1 : ℝ) + 2 * 1 - 3 = 0 := by norm_num
  have hr3 : (0 : ℝ) = -3 * 2 + 6 := by norm_num
  have hp3 : (-2 : ℝ) = 3 * 2 - 8 := by norm_num
  refine ⟨hc, hpos, hode, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun i ↦ mpms2Sigma_isBigO hc2 hpos hsr2 i
  · exact fun i ↦ mpms2_local_truncation_order (ex1System a) hc4 hpos hode hp_cont hd_cont hsr2 i
  · exact fun i ↦
      mpms2Step_local_error_isBigO hbal hc4 hpos hode hp_cont hd_cont hsr2 i
  · exact fun i ↦ mpms3Sigma_isBigO (fun j ↦ (hc j).of_le (by norm_num)) hpos hr3 hp3 i
  · exact fun i ↦
      mpms3_local_truncation_order (ex1System a) hc hpos hode hp_cont hp4_cont hd_cont hd4_cont
        hr3 hp3 i
  · exact fun i ↦
      mpms3Step_local_error_isBigO hbal hc hpos hode hp_cont hp4_cont hd_cont hd4_cont hr3 hp3 i

/-! ### Example 4.2: Nonlinear Three-Species System with Convection Terms -/

/-- Production–destruction decomposition of Example 4.2 (`paper.tex:625-627`):
`p₂₁ = d₁₂ = c₁ c₂ / (c₁ + 1)`, `p₃₂ = d₂₃ = a c₂`, `p₁₂ = d₂₁ = p₂₃ = d₃₂ = 0`, and
`p_{ij} = d_{ij} = 1` for the remaining pairs `{i, j}`. -/
noncomputable def ex2System (a : ℝ) : ProdDestrSystem (Fin 3) where
  p c i j :=
    if i = 1 ∧ j = 0 then c 0 * c 1 / (c 0 + 1)
    else if i = 0 ∧ j = 1 then 0
    else if i = 2 ∧ j = 1 then a * c 1
    else if i = 1 ∧ j = 2 then 0
    else 1
  d c i j :=
    if i = 0 ∧ j = 1 then c 0 * c 1 / (c 0 + 1)
    else if i = 1 ∧ j = 0 then 0
    else if i = 1 ∧ j = 2 then a * c 1
    else if i = 2 ∧ j = 1 then 0
    else 1

lemma ex2System_def (a : ℝ) :
    ex2System a =
      { p := fun c i j ↦
          if i = 1 ∧ j = 0 then c 0 * c 1 / (c 0 + 1)
          else if i = 0 ∧ j = 1 then 0
          else if i = 2 ∧ j = 1 then a * c 1
          else if i = 1 ∧ j = 2 then 0
          else 1
        d := fun c i j ↦
          if i = 0 ∧ j = 1 then c 0 * c 1 / (c 0 + 1)
          else if i = 1 ∧ j = 0 then 0
          else if i = 1 ∧ j = 2 then a * c 1
          else if i = 2 ∧ j = 1 then 0
          else 1 } := by rfl

lemma ex2System_isBalanced {a : ℝ} (ha : 0 ≤ a) : (ex2System a).IsBalanced := by
  rw [ProdDestrSystem.isBalanced_def]
  intro c hc i j
  fin_cases i <;> fin_cases j <;> dsimp [ex2System]
  · simp
  · simp
  · simp
  · refine ⟨div_nonneg (mul_nonneg (hc 0) (hc 1)) (by linarith [hc 0]), rfl⟩
  · simp
  · simp
  · simp
  · refine ⟨mul_nonneg ha (hc 1), rfl⟩
  · simp

/-- The unit background rates `p_{ij} = d_{ij} = 1` cancel identically in `P_i(c) - D_i(c)`,
recovering the exact nonlinear reaction source `(-c₁c₂/(c₁+1), c₁c₂/(c₁+1) - a c₂, a c₂)`. -/
theorem ex2System_rhs (a : ℝ) (c : Fin 3 → ℝ) :
    (ex2System a).rhs c 0 = -(c 0 * c 1 / (c 0 + 1)) ∧
    (ex2System a).rhs c 1 = c 0 * c 1 / (c 0 + 1) - a * c 1 ∧
    (ex2System a).rhs c 2 = a * c 1 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [Fin.sum_univ_three, ex2System]
  · simp [Fin.sum_univ_three, ex2System]; ring
  · simp [Fin.sum_univ_three, ex2System]

/-- Nonlinear convection term `(F₁(c), F₂(c), F₃(c)) = (c₁ c₂ c₃, c₃ / c₂, c₂² c₃²)` of
Example 4.2 (`paper.tex:630`). -/
noncomputable def ex2Convection (c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![c 0 * c 1 * c 2, c 2 / c 1, c 1 * c 1 * (c 2 ^ 2)]

lemma ex2Convection_def (c : Fin 3 → ℝ) :
    ex2Convection c = ![c 0 * c 1 * c 2, c 2 / c 1, c 1 * c 1 * (c 2 ^ 2)] := by rfl

/-- Initial condition `(c₁⁰, c₂⁰, c₃⁰) = (9.98, 0.01, 0.01)` of Example 4.2 (`paper.tex:628`). -/
noncomputable def ex2InitState : Fin 3 → ℝ :=
  ![998 / 100, 1 / 100, 1 / 100]

lemma ex2InitState_def : ex2InitState = ![998 / 100, 1 / 100, 1 / 100] := by rfl

theorem ex2InitState_pos_and_sum :
    (∀ i : Fin 3, 0 < ex2InitState i) ∧ ∑ i : Fin 3, ex2InitState i = 10 := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i <;> norm_num [ex2InitState]
  · simp [Fin.sum_univ_three, ex2InitState]; norm_num

/-! ### Example 4.3: 1D Three-Species Euler Reaction Decomposition and Initial States -/

/-- Forward reaction rate `ω₊` splitting `2 M₁ ω = ω₊ - ω₋` in Example 4.3 (`paper.tex:688`). -/
noncomputable def ex3OmegaPos (M₁ M₂ M₃ kf : ℝ) (ρ : Fin 3 → ℝ) : ℝ :=
  2 * M₁ * kf * (ρ 1 / M₂) * (ρ 0 / M₁ + ρ 1 / M₂ + ρ 2 / M₃)

lemma ex3OmegaPos_def (M₁ M₂ M₃ kf : ℝ) (ρ : Fin 3 → ℝ) :
    ex3OmegaPos M₁ M₂ M₃ kf ρ =
      2 * M₁ * kf * (ρ 1 / M₂) * (ρ 0 / M₁ + ρ 1 / M₂ + ρ 2 / M₃) := by rfl

/-- Backward reaction rate `ω₋` splitting `2 M₁ ω = ω₊ - ω₋` in Example 4.3 (`paper.tex:688`). -/
noncomputable def ex3OmegaNeg (M₁ M₂ M₃ kb : ℝ) (ρ : Fin 3 → ℝ) : ℝ :=
  2 * M₁ * kb * (ρ 0 / M₁) ^ 2 * (ρ 0 / M₁ + ρ 1 / M₂ + ρ 2 / M₃)

lemma ex3OmegaNeg_def (M₁ M₂ M₃ kb : ℝ) (ρ : Fin 3 → ℝ) :
    ex3OmegaNeg M₁ M₂ M₃ kb ρ =
      2 * M₁ * kb * (ρ 0 / M₁) ^ 2 * (ρ 0 / M₁ + ρ 1 / M₂ + ρ 2 / M₃) := by rfl

/-- Production–destruction decomposition (`p₂₁ = d₁₂ = ω₋`, `p₁₂ = d₂₁ = ω₊`) for the 1D
three-species reactive Euler system in Example 4.3 (`paper.tex:691-692`). -/
noncomputable def ex3System (M₁ M₂ M₃ kf kb : ℝ) : ProdDestrSystem (Fin 3) where
  p ρ i j :=
    if i = 1 ∧ j = 0 then ex3OmegaNeg M₁ M₂ M₃ kb ρ
    else if i = 0 ∧ j = 1 then ex3OmegaPos M₁ M₂ M₃ kf ρ
    else 0
  d ρ i j :=
    if i = 0 ∧ j = 1 then ex3OmegaNeg M₁ M₂ M₃ kb ρ
    else if i = 1 ∧ j = 0 then ex3OmegaPos M₁ M₂ M₃ kf ρ
    else 0

lemma ex3System_def (M₁ M₂ M₃ kf kb : ℝ) :
    ex3System M₁ M₂ M₃ kf kb =
      { p := fun ρ i j ↦
          if i = 1 ∧ j = 0 then ex3OmegaNeg M₁ M₂ M₃ kb ρ
          else if i = 0 ∧ j = 1 then ex3OmegaPos M₁ M₂ M₃ kf ρ
          else 0
        d := fun ρ i j ↦
          if i = 0 ∧ j = 1 then ex3OmegaNeg M₁ M₂ M₃ kb ρ
          else if i = 1 ∧ j = 0 then ex3OmegaPos M₁ M₂ M₃ kf ρ
          else 0 } := by rfl

theorem ex3System_isBalanced {M₁ M₂ M₃ kf kb : ℝ}
    (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) (hM₃ : 0 < M₃) (hkf : 0 ≤ kf) (hkb : 0 ≤ kb) :
    (ex3System M₁ M₂ M₃ kf kb).IsBalanced := by
  rw [ProdDestrSystem.isBalanced_def]
  intro ρ hρ i j
  have hsum : 0 ≤ ρ 0 / M₁ + ρ 1 / M₂ + ρ 2 / M₃ :=
    add_nonneg (add_nonneg (div_nonneg (hρ 0) hM₁.le) (div_nonneg (hρ 1) hM₂.le))
      (div_nonneg (hρ 2) hM₃.le)
  fin_cases i <;> fin_cases j <;> dsimp [ex3System]
  · simp
  · refine ⟨?_, rfl⟩
    dsimp [ex3OmegaPos]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hkf) (div_nonneg (hρ 1) hM₂.le)) hsum
  · simp
  · refine ⟨?_, rfl⟩
    dsimp [ex3OmegaNeg]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hkb) (sq_nonneg _)) hsum
  · simp
  · simp
  · simp
  · simp
  · simp

/-- Exact reaction source evaluation `(ex3System ...).rhs ρ = (ω₊ - ω₋, -(ω₊ - ω₋), 0)`
matching `S(U) = (2 M₁ ω, -M₂ ω, 0, 0, 0)^T` when `2 * M₁ = M₂` (`paper.tex:673, 684`). -/
theorem ex3System_rhs (M₁ M₂ M₃ kf kb : ℝ) (ρ : Fin 3 → ℝ) :
    (ex3System M₁ M₂ M₃ kf kb).rhs ρ 0 =
      ex3OmegaPos M₁ M₂ M₃ kf ρ - ex3OmegaNeg M₁ M₂ M₃ kb ρ ∧
    (ex3System M₁ M₂ M₃ kf kb).rhs ρ 1 =
      -(ex3OmegaPos M₁ M₂ M₃ kf ρ - ex3OmegaNeg M₁ M₂ M₃ kb ρ) ∧
    (ex3System M₁ M₂ M₃ kf kb).rhs ρ 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ex3System]
  · simp [ex3System]
  · simp [ex3System]

/-- Forward Arrhenius reaction rate `k_f(T) = C T^{-2} exp(-E₀ / T)` in Example 4.3
(`paper.tex:677`). -/
noncomputable def ex3Kf (C E₀ T : ℝ) : ℝ :=
  C * T ^ (-2 : ℤ) * Real.exp (-E₀ / T)

lemma ex3Kf_def (C E₀ T : ℝ) :
    ex3Kf C E₀ T = C * T ^ (-2 : ℤ) * Real.exp (-E₀ / T) := by rfl

/-- Backward Arrhenius reaction rate `k_b(T) = k_f(T) / exp(b₁ + b₂ log z + b₃ z + b₄ z² + b₅ z³)`
with `z = 10000 / T` in Example 4.3 (`paper.tex:680`). -/
noncomputable def ex3Kb (C E₀ b₁ b₂ b₃ b₄ b₅ T : ℝ) : ℝ :=
  ex3Kf C E₀ T /
    Real.exp (b₁ + b₂ * Real.log (10000 / T) + b₃ * (10000 / T) +
      b₄ * (10000 / T) ^ 2 + b₅ * (10000 / T) ^ 3)

lemma ex3Kb_def (C E₀ b₁ b₂ b₃ b₄ b₅ T : ℝ) :
    ex3Kb C E₀ b₁ b₂ b₃ b₄ b₅ T =
      ex3Kf C E₀ T /
        Real.exp (b₁ + b₂ * Real.log (10000 / T) + b₃ * (10000 / T) +
          b₄ * (10000 / T) ^ 2 + b₅ * (10000 / T) ^ 3) := by rfl

/-- Molar mass `M₁ = 0.016` of Example 4.3 (`paper.tex:682`). -/
noncomputable def ex3M1 : ℝ := 16 / 1000

lemma ex3M1_def : ex3M1 = 16 / 1000 := by rfl

/-- Molar mass `M₂ = 0.032` of Example 4.3 (`paper.tex:682`). -/
noncomputable def ex3M2 : ℝ := 32 / 1000

lemma ex3M2_def : ex3M2 = 32 / 1000 := by rfl

/-- Molar mass `M₃ = 0.028` of Example 4.3 (`paper.tex:682`). -/
noncomputable def ex3M3 : ℝ := 28 / 1000

lemma ex3M3_def : ex3M3 = 28 / 1000 := by rfl

/-- Pre-exponential factor `C₀ = 2.9 × 10¹⁷` of Example 4.3 (`paper.tex:682`). -/
def ex3C0 : ℝ := 29 * 10 ^ 16

lemma ex3C0_def : ex3C0 = 29 * 10 ^ 16 := by rfl

/-- Activation temperature `E₀ = 59750` of Example 4.3 (`paper.tex:682`). -/
def ex3E0 : ℝ := 59750

lemma ex3E0_def : ex3E0 = 59750 := by rfl

/-- Verification that the Example 4.3 benchmark parameters satisfy `2 M₁ = M₂` and produce
nonnegative Arrhenius rates `k_f(T), k_b(T) ≥ 0` and a balanced production–destruction system for
every positive temperature `T > 0` (including the printed coefficients
`b₁ = 2.855, b₂ = 0.988, b₃ = -6.181, b₄ = -0.023, b₅ = -0.001`, `paper.tex:682`). -/
theorem ex3_benchmark_balanced :
    2 * ex3M1 = ex3M2 ∧
    ∀ (b₁ b₂ b₃ b₄ b₅ T : ℝ), 0 < T →
      0 ≤ ex3Kf ex3C0 ex3E0 T ∧
      0 ≤ ex3Kb ex3C0 ex3E0 b₁ b₂ b₃ b₄ b₅ T ∧
      (ex3System ex3M1 ex3M2 ex3M3
        (ex3Kf ex3C0 ex3E0 T) (ex3Kb ex3C0 ex3E0 b₁ b₂ b₃ b₄ b₅ T)).IsBalanced := by
  refine ⟨by norm_num [ex3M1, ex3M2], fun b₁ b₂ b₃ b₄ b₅ T hT ↦ ?_⟩
  have hkf : 0 ≤ ex3Kf ex3C0 ex3E0 T := by
    dsimp [ex3Kf, ex3C0]
    exact mul_nonneg (mul_nonneg (by norm_num) (zpow_nonneg hT.le _)) (Real.exp_pos _).le
  have hkb : 0 ≤ ex3Kb ex3C0 ex3E0 b₁ b₂ b₃ b₄ b₅ T :=
    div_nonneg hkf (Real.exp_pos _).le
  refine ⟨hkf, hkb, ex3System_isBalanced
    (by norm_num [ex3M1]) (by norm_num [ex3M2]) (by norm_num [ex3M3]) hkf hkb⟩

/-- Left initial state of Example 4.3 (`paper.tex:694`) specialized to the constant-`γ` caloric
formula `E = p / (γ - 1) + ∑ i, c_i q_i` with `u = 0, p = 1000` (see `ex3LeftGeneralState` for
the general EOS `e_s(T)`). -/
noncomputable def ex3LeftState (γ : ℝ) (q : Fin 3 → ℝ) : ReactiveEulerState 3 :=
  let ρ₁ : ℝ := 5251896311257204 / 10 ^ 20
  let ρ₂ : ℝ := 3748071704863518 / 10 ^ 20
  let ρ₃ : ℝ := 2962489471973072 / 10 ^ 19
  let ρ : ℝ := ρ₁ + ρ₂ + ρ₃
  let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
  { rho := ρ
    momX := 0
    momY := 0
    energy := 1000 / (γ - 1) + ∑ i : Fin 3, c i * q i
    species := c
    sum_species := by simp [Fin.sum_univ_three, ρ, c] }

lemma ex3LeftState_def (γ : ℝ) (q : Fin 3 → ℝ) :
    ex3LeftState γ q =
      let ρ₁ : ℝ := 5251896311257204 / 10 ^ 20
      let ρ₂ : ℝ := 3748071704863518 / 10 ^ 20
      let ρ₃ : ℝ := 2962489471973072 / 10 ^ 19
      let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
      { rho := ρ₁ + ρ₂ + ρ₃
        momX := 0
        momY := 0
        energy := 1000 / (γ - 1) + ∑ i : Fin 3, c i * q i
        species := c
        sum_species := by simp [Fin.sum_univ_three, c] } := by rfl

/-- Right initial state of Example 4.3 (`paper.tex:694`) specialized to the constant-`γ` caloric
formula `E = p / (γ - 1) + ∑ i, c_i q_i` with `u = 0, p = 1` (see `ex3RightGeneralState` for
the general EOS `e_s(T)`). -/
noncomputable def ex3RightState (γ : ℝ) (q : Fin 3 → ℝ) : ReactiveEulerState 3 :=
  let ρ₁ : ℝ := 8341661837019181 / 10 ^ 23
  let ρ₂ : ℝ := 9455418692098664 / 10 ^ 26
  let ρ₃ : ℝ := 2748909430004963 / 10 ^ 22
  let ρ : ℝ := ρ₁ + ρ₂ + ρ₃
  let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
  { rho := ρ
    momX := 0
    momY := 0
    energy := 1 / (γ - 1) + ∑ i : Fin 3, c i * q i
    species := c
    sum_species := by simp [Fin.sum_univ_three, ρ, c] }

lemma ex3RightState_def (γ : ℝ) (q : Fin 3 → ℝ) :
    ex3RightState γ q =
      let ρ₁ : ℝ := 8341661837019181 / 10 ^ 23
      let ρ₂ : ℝ := 9455418692098664 / 10 ^ 26
      let ρ₃ : ℝ := 2748909430004963 / 10 ^ 22
      let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
      { rho := ρ₁ + ρ₂ + ρ₃
        momX := 0
        momY := 0
        energy := 1 / (γ - 1) + ∑ i : Fin 3, c i * q i
        species := c
        sum_species := by simp [Fin.sum_univ_three, c] } := by rfl

/-- Admissibility of the constant-`γ` caloric specialization of the Example 4.3 initial states. -/
theorem ex3InitialStates_inAdmissibleSet {γ : ℝ} (hγ : 1 < γ) (q : Fin 3 → ℝ) :
    InAdmissibleSet γ q (ex3LeftState γ q) ∧ InAdmissibleSet γ q (ex3RightState γ q) := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [inAdmissibleSet_iff, inAdmissibleSet_iff]
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · dsimp [ex3LeftState]; norm_num
  · rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    dsimp only [ex3LeftState]
    field_simp [hγ1]
    norm_num
  · intro i; fin_cases i <;> norm_num [ex3LeftState]
  · dsimp [ex3RightState]; norm_num
  · rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    dsimp only [ex3RightState]
    field_simp [hγ1]
    norm_num
  · intro i; fin_cases i <;> norm_num [ex3RightState]

/-- General-EOS adiabatic index `γ = 1 + p / (T ∑_{s=1}^3 ρ_s e_s'(T))` from Example 4.3
(`paper.tex:694`). -/
noncomputable def ex3GeneralGamma (p T : ℝ) (ρ : Fin 3 → ℝ) (e' : Fin 3 → ℝ → ℝ) : ℝ :=
  1 + p / (T * ∑ s : Fin 3, ρ s * e' s T)

lemma ex3GeneralGamma_def (p T : ℝ) (ρ : Fin 3 → ℝ) (e' : Fin 3 → ℝ → ℝ) :
    ex3GeneralGamma p T ρ e' = 1 + p / (T * ∑ s : Fin 3, ρ s * e' s T) := by rfl

/-- Strict inequality `1 < ex3GeneralGamma p T ρ e'` whenever `0 < p`, `0 < T`, `0 < ρ s`, and
`0 < e' s T`. -/
theorem ex3GeneralGamma_gt_one {p T : ℝ} (hp : 0 < p) (hT : 0 < T) {ρ : Fin 3 → ℝ}
    (hρ : ∀ s, 0 < ρ s) {e' : Fin 3 → ℝ → ℝ} (he' : ∀ s, 0 < e' s T) :
    1 < ex3GeneralGamma p T ρ e' := by
  rw [ex3GeneralGamma, lt_add_iff_pos_right]
  have hsum : 0 < ∑ s : Fin 3, ρ s * e' s T :=
    Finset.sum_pos (fun s _ ↦ mul_pos (hρ s) (he' s)) Finset.univ_nonempty
  exact div_pos hp (mul_pos hT hsum)

/-- General-EOS left initial state of Example 4.3 (`paper.tex:694`) with zero velocity and
species internal energies `e_s(T)`. -/
noncomputable def ex3LeftGeneralState (T : ℝ) (e : Fin 3 → ℝ → ℝ) (q : Fin 3 → ℝ) :
    ReactiveEulerState 3 :=
  let ρ₁ : ℝ := 5251896311257204 / 10 ^ 20
  let ρ₂ : ℝ := 3748071704863518 / 10 ^ 20
  let ρ₃ : ℝ := 2962489471973072 / 10 ^ 19
  let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
  { rho := ρ₁ + ρ₂ + ρ₃
    momX := 0
    momY := 0
    energy := ∑ i : Fin 3, c i * e i T + ∑ i : Fin 3, c i * q i
    species := c
    sum_species := by simp [Fin.sum_univ_three, c] }

lemma ex3LeftGeneralState_def (T : ℝ) (e : Fin 3 → ℝ → ℝ) (q : Fin 3 → ℝ) :
    ex3LeftGeneralState T e q =
      let ρ₁ : ℝ := 5251896311257204 / 10 ^ 20
      let ρ₂ : ℝ := 3748071704863518 / 10 ^ 20
      let ρ₃ : ℝ := 2962489471973072 / 10 ^ 19
      let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
      { rho := ρ₁ + ρ₂ + ρ₃
        momX := 0
        momY := 0
        energy := ∑ i : Fin 3, c i * e i T + ∑ i : Fin 3, c i * q i
        species := c
        sum_species := by simp [Fin.sum_univ_three, c] } := by rfl

/-- General-EOS right initial state of Example 4.3 (`paper.tex:694`) with zero velocity and
species internal energies `e_s(T)`. -/
noncomputable def ex3RightGeneralState (T : ℝ) (e : Fin 3 → ℝ → ℝ) (q : Fin 3 → ℝ) :
    ReactiveEulerState 3 :=
  let ρ₁ : ℝ := 8341661837019181 / 10 ^ 23
  let ρ₂ : ℝ := 9455418692098664 / 10 ^ 26
  let ρ₃ : ℝ := 2748909430004963 / 10 ^ 22
  let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
  { rho := ρ₁ + ρ₂ + ρ₃
    momX := 0
    momY := 0
    energy := ∑ i : Fin 3, c i * e i T + ∑ i : Fin 3, c i * q i
    species := c
    sum_species := by simp [Fin.sum_univ_three, c] }

lemma ex3RightGeneralState_def (T : ℝ) (e : Fin 3 → ℝ → ℝ) (q : Fin 3 → ℝ) :
    ex3RightGeneralState T e q =
      let ρ₁ : ℝ := 8341661837019181 / 10 ^ 23
      let ρ₂ : ℝ := 9455418692098664 / 10 ^ 26
      let ρ₃ : ℝ := 2748909430004963 / 10 ^ 22
      let c : Fin 3 → ℝ := ![ρ₁, ρ₂, ρ₃]
      { rho := ρ₁ + ρ₂ + ρ₃
        momX := 0
        momY := 0
        energy := ∑ i : Fin 3, c i * e i T + ∑ i : Fin 3, c i * q i
        species := c
        sum_species := by simp [Fin.sum_univ_three, c] } := by rfl

/-- Admissibility and general-EOS adiabatic-index verification for the Example 4.3 initial states
(`p_L = 1000`, `p_R = 1`, `paper.tex:694`) for arbitrary positive `e_s(T)` and `e_s'(T)` at
positive temperatures `T_L, T_R > 0`, together with exact pressure recovery in the calorically
perfect regime `e_s(T) = C_{v,s} T`. -/
theorem ex3GeneralInitialStates_valid {T_L T_R : ℝ} (hTL : 0 < T_L) (hTR : 0 < T_R)
    {e e' : Fin 3 → ℝ → ℝ}
    (heL : ∀ s, 0 < e s T_L) (he'L : ∀ s, 0 < e' s T_L)
    (heR : ∀ s, 0 < e s T_R) (he'R : ∀ s, 0 < e' s T_R)
    (q : Fin 3 → ℝ) :
    InAdmissibleSetOf (fun c ↦ ex3GeneralGamma 1000 T_L c e') q
      (ex3LeftGeneralState T_L e q) ∧
    InAdmissibleSetOf (fun c ↦ ex3GeneralGamma 1 T_R c e') q
      (ex3RightGeneralState T_R e q) ∧
    (∀ (C_v : Fin 3 → ℝ), (∀ s, e s T_L = C_v s * T_L ∧ e' s T_L = C_v s) →
      (ex3LeftGeneralState T_L e q).pressureOf (fun c ↦ ex3GeneralGamma 1000 T_L c e') q =
        1000) ∧
    (∀ (C_v : Fin 3 → ℝ), (∀ s, e s T_R = C_v s * T_R ∧ e' s T_R = C_v s) →
      (ex3RightGeneralState T_R e q).pressureOf (fun c ↦ ex3GeneralGamma 1 T_R c e') q = 1) := by
  have hL_rho : 0 < (ex3LeftGeneralState T_L e q).rho := by dsimp [ex3LeftGeneralState]; norm_num
  have hL_sp : ∀ i, 0 < (ex3LeftGeneralState T_L e q).species i := fun i ↦ by
    fin_cases i <;> norm_num [ex3LeftGeneralState]
  have hR_rho : 0 < (ex3RightGeneralState T_R e q).rho := by dsimp [ex3RightGeneralState]; norm_num
  have hR_sp : ∀ i, 0 < (ex3RightGeneralState T_R e q).species i := fun i ↦ by
    fin_cases i <;> norm_num [ex3RightGeneralState]
  have hL_ie : (ex3LeftGeneralState T_L e q).internalEnergy q =
      ∑ i : Fin 3, (ex3LeftGeneralState T_L e q).species i * e i T_L := by
    rw [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def]
    dsimp [ex3LeftGeneralState]; ring
  have hR_ie : (ex3RightGeneralState T_R e q).internalEnergy q =
      ∑ i : Fin 3, (ex3RightGeneralState T_R e q).species i * e i T_R := by
    rw [ReactiveEulerState.internalEnergy_def, ReactiveEulerState.kineticEnergy_def]
    dsimp [ex3RightGeneralState]; ring
  have hγL : 1 < ex3GeneralGamma 1000 T_L (ex3LeftGeneralState T_L e q).species e' :=
    ex3GeneralGamma_gt_one (by norm_num) hTL hL_sp he'L
  have hγR : 1 < ex3GeneralGamma 1 T_R (ex3RightGeneralState T_R e q).species e' :=
    ex3GeneralGamma_gt_one (by norm_num) hTR hR_sp he'R
  rw [inAdmissibleSetOf_iff, inAdmissibleSetOf_iff]
  refine ⟨⟨hL_rho, ?_, hL_sp⟩, ⟨hR_rho, ?_, hR_sp⟩, ?_, ?_⟩
  · rw [ReactiveEulerState.pressureOf_def, hL_ie]
    exact mul_pos (sub_pos.mpr hγL)
      (Finset.sum_pos (fun i _ ↦ mul_pos (hL_sp i) (heL i)) Finset.univ_nonempty)
  · rw [ReactiveEulerState.pressureOf_def, hR_ie]
    exact mul_pos (sub_pos.mpr hγR)
      (Finset.sum_pos (fun i _ ↦ mul_pos (hR_sp i) (heR i)) Finset.univ_nonempty)
  · intro C_v hCv
    rw [ReactiveEulerState.pressureOf_def, hL_ie, ex3GeneralGamma, add_sub_cancel_left]
    have hsum_pos : 0 < ∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * C_v s := by
      have heq : ∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * C_v s =
          ∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * e' s T_L :=
        Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).2]
      rw [heq]
      exact Finset.sum_pos (fun s _ ↦ mul_pos (hL_sp s) (he'L s)) Finset.univ_nonempty
    have h1 : (∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * e s T_L) =
        T_L * ∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * C_v s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).1]; ring
    have h2 : (∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * e' s T_L) =
        ∑ s : Fin 3, (ex3LeftGeneralState T_L e q).species s * C_v s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).2]
    rw [h1, h2]
    field_simp [hTL.ne', hsum_pos.ne']
  · intro C_v hCv
    rw [ReactiveEulerState.pressureOf_def, hR_ie, ex3GeneralGamma, add_sub_cancel_left]
    have hsum_pos : 0 < ∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * C_v s := by
      have heq : ∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * C_v s =
          ∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * e' s T_R :=
        Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).2]
      rw [heq]
      exact Finset.sum_pos (fun s _ ↦ mul_pos (hR_sp s) (he'R s)) Finset.univ_nonempty
    have h1 : (∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * e s T_R) =
        T_R * ∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * C_v s := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).1]; ring
    have h2 : (∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * e' s T_R) =
        ∑ s : Fin 3, (ex3RightGeneralState T_R e q).species s * C_v s :=
      Finset.sum_congr rfl fun s _ ↦ by rw [(hCv s).2]
    rw [h1, h2]
    field_simp [hTR.ne', hsum_pos.ne']

/-! ### Examples 4.4 and 4.5: 2D Reactive Euler Two-Species Conservative System -/

/-- Two-species conservative production–destruction system `(c₁, c₂) = (ρ Y, ρ Z)` equivalent
to the 2D reactive Euler source `(0, 0, 0, 0, ω)` with `ω = -K̃ ρ Y exp(-T̃ / T)`
(`paper.tex:735, 745-752`): `p₂₁ = d₁₂ = K̃ c₁ exp(-T̃ / T)` and `0` elsewhere. -/
noncomputable def twoSpeciesReactiveSystem (K_tilde T_tilde T : ℝ) : ProdDestrSystem (Fin 2) where
  p c i j := if i = 1 ∧ j = 0 then K_tilde * c 0 * Real.exp (-T_tilde / T) else 0
  d c i j := if i = 0 ∧ j = 1 then K_tilde * c 0 * Real.exp (-T_tilde / T) else 0

lemma twoSpeciesReactiveSystem_def (K_tilde T_tilde T : ℝ) :
    twoSpeciesReactiveSystem K_tilde T_tilde T =
      { p := fun c i j ↦
          if i = 1 ∧ j = 0 then K_tilde * c 0 * Real.exp (-T_tilde / T) else 0
        d := fun c i j ↦
          if i = 0 ∧ j = 1 then K_tilde * c 0 * Real.exp (-T_tilde / T) else 0 } := by
  rfl

theorem twoSpeciesReactiveSystem_isBalanced {K_tilde T_tilde T : ℝ} (hK : 0 ≤ K_tilde) :
    (twoSpeciesReactiveSystem K_tilde T_tilde T).IsBalanced := by
  rw [ProdDestrSystem.isBalanced_def]
  intro c hc i j
  fin_cases i <;> fin_cases j <;> dsimp [twoSpeciesReactiveSystem]
  · simp
  · simp
  · refine ⟨mul_nonneg (mul_nonneg hK (hc 0)) (Real.exp_pos _).le, rfl⟩
  · simp

theorem twoSpeciesReactiveSystem_rhs (K_tilde T_tilde T : ℝ) (c : Fin 2 → ℝ) :
    (twoSpeciesReactiveSystem K_tilde T_tilde T).rhs c 0 =
      -(K_tilde * c 0 * Real.exp (-T_tilde / T)) ∧
    (twoSpeciesReactiveSystem K_tilde T_tilde T).rhs c 1 =
      K_tilde * c 0 * Real.exp (-T_tilde / T) := by
  simp [twoSpeciesReactiveSystem, sub_eq_add_neg]

/-- Exothermic heat release (`q ≥ 0`) makes `twoSpeciesReactiveSystem` non-endothermic with
respect to `![q, 0]` whenever `K̃ ≥ 0`. -/
theorem twoSpeciesReactiveSystem_isNonEndothermic {K_tilde q : ℝ}
    (hK : 0 ≤ K_tilde) (hq : 0 ≤ q) (T_tilde T : ℝ) :
    (twoSpeciesReactiveSystem K_tilde T_tilde T).IsNonEndothermic ![q, 0] := by
  rw [ProdDestrSystem.isNonEndothermic_def]
  intro c hc i j
  fin_cases i <;> fin_cases j <;> dsimp [twoSpeciesReactiveSystem]
  · simp
  · simp
  · simp only [Fin.isValue, zero_sub, mul_neg, Left.neg_nonpos_iff]
    exact mul_nonneg (mul_nonneg (mul_nonneg hK (hc 0)) (Real.exp_pos _).le) hq
  · simp

/-- Construct the 2-species conservative state `(ρ, ρ u, ρ v, E, ![ρ Y, ρ (1 - Y)])` from
primitive variables `(ρ, u, v, p, Y)` using `E = 1/2 ρ (u² + v²) + p/(γ - 1) + ρ q Y`
(`paper.tex:739`). -/
noncomputable def twoSpeciesStateOfPrimitive (γ q ρ u v p Y : ℝ) : ReactiveEulerState 2 where
  rho := ρ
  momX := ρ * u
  momY := ρ * v
  energy := (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p / (γ - 1) + ρ * q * Y
  species := ![ρ * Y, ρ * (1 - Y)]
  sum_species := by simp [Fin.sum_univ_two]; ring

lemma twoSpeciesStateOfPrimitive_def (γ q ρ u v p Y : ℝ) :
    twoSpeciesStateOfPrimitive γ q ρ u v p Y =
      { rho := ρ
        momX := ρ * u
        momY := ρ * v
        energy := (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p / (γ - 1) + ρ * q * Y
        species := ![ρ * Y, ρ * (1 - Y)]
        sum_species := by simp [Fin.sum_univ_two]; ring } := by rfl

/-- Recovering the exact pressure `p` from `twoSpeciesStateOfPrimitive` (`q_vec = ![q, 0]`). -/
theorem twoSpeciesStateOfPrimitive_pressure {γ : ℝ} (hγ : 1 < γ) (q ρ u v p Y : ℝ) :
    (twoSpeciesStateOfPrimitive γ q ρ u v p Y).pressure γ ![q, 0] = p := by
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
    ReactiveEulerState.kineticEnergy_def]
  simp only [twoSpeciesStateOfPrimitive, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
  field_simp [hγ1]
  ring

/-- Admissibility in `G` of `twoSpeciesStateOfPrimitive` whenever `1 < γ`, `0 < ρ`, `0 < p`,
`0 < Y`, and `Y < 1`. -/
theorem twoSpeciesStateOfPrimitive_inAdmissibleSet {γ : ℝ} (hγ : 1 < γ) {q ρ u v p Y : ℝ}
    (hρ : 0 < ρ) (hp : 0 < p) (hY0 : 0 < Y) (hY1 : Y < 1) :
    InAdmissibleSet γ ![q, 0] (twoSpeciesStateOfPrimitive γ q ρ u v p Y) := by
  rw [inAdmissibleSet_iff]
  refine ⟨hρ, ?_, ?_⟩
  · rw [twoSpeciesStateOfPrimitive_pressure hγ]
    exact hp
  · intro i
    fin_cases i
    · simpa [twoSpeciesStateOfPrimitive] using mul_pos hρ hY0
    · simpa [twoSpeciesStateOfPrimitive] using mul_pos hρ (sub_pos.mpr hY1)

/-- Example 4.4 inner state `(ρ, u, v, p, Y) = (1, 0, 0, 80, 0)` (`paper.tex:755`). -/
noncomputable def ex4InnerState (γ q : ℝ) : ReactiveEulerState 2 :=
  twoSpeciesStateOfPrimitive γ q 1 0 0 80 0

lemma ex4InnerState_def (γ q : ℝ) :
    ex4InnerState γ q = twoSpeciesStateOfPrimitive γ q 1 0 0 80 0 := by rfl

/-- Example 4.4 outer state `(ρ, u, v, p, Y) = (1, 0, 0, 10⁻⁹, 1)` (`paper.tex:756`). -/
noncomputable def ex4OuterState (γ q : ℝ) : ReactiveEulerState 2 :=
  twoSpeciesStateOfPrimitive γ q 1 0 0 (1 / 10 ^ 9) 1

lemma ex4OuterState_def (γ q : ℝ) :
    ex4OuterState γ q = twoSpeciesStateOfPrimitive γ q 1 0 0 (1 / 10 ^ 9) 1 := by rfl

/-- Verification of the Example 4.4 inner (`Y = 0`) and outer (`Y = 1`) initial states
(`paper.tex:755-756`): for `1 < γ`, both have `ρ = 1 > 0`, exact pressures `80 > 0` and
`10⁻⁹ > 0`, and nonnegative species partial densities `cᵢ ≥ 0`. -/
theorem ex4States_valid {γ : ℝ} (hγ : 1 < γ) (q : ℝ) :
    (ex4InnerState γ q).rho = 1 ∧
    0 < (ex4InnerState γ q).rho ∧
    (ex4InnerState γ q).pressure γ ![q, 0] = 80 ∧
    0 < (ex4InnerState γ q).pressure γ ![q, 0] ∧
    (∀ i : Fin 2, 0 ≤ (ex4InnerState γ q).species i) ∧
    (ex4OuterState γ q).rho = 1 ∧
    0 < (ex4OuterState γ q).rho ∧
    (ex4OuterState γ q).pressure γ ![q, 0] = 1 / 10 ^ 9 ∧
    0 < (ex4OuterState γ q).pressure γ ![q, 0] ∧
    (∀ i : Fin 2, 0 ≤ (ex4OuterState γ q).species i) := by
  refine ⟨rfl, by norm_num [ex4InnerState, twoSpeciesStateOfPrimitive],
    twoSpeciesStateOfPrimitive_pressure hγ q 1 0 0 80 0, ?_, fun i ↦ ?_,
    rfl, by norm_num [ex4OuterState, twoSpeciesStateOfPrimitive],
    twoSpeciesStateOfPrimitive_pressure hγ q 1 0 0 (1 / 10 ^ 9) 1, ?_, fun i ↦ ?_⟩
  · dsimp only [ex4InnerState]
    rw [twoSpeciesStateOfPrimitive_pressure hγ]
    norm_num
  · fin_cases i <;> norm_num [ex4InnerState, twoSpeciesStateOfPrimitive]
  · dsimp only [ex4OuterState]
    rw [twoSpeciesStateOfPrimitive_pressure hγ]
    norm_num
  · fin_cases i <;> norm_num [ex4OuterState, twoSpeciesStateOfPrimitive]

/-- Example 4.5 left detonation state `(ρ, u, v, E, Y) = (11, 6.18, 0, 970, 1)` with
`γ = 1.2, q = 50` (`paper.tex:762`). -/
noncomputable def ex5LeftState : ReactiveEulerState 2 where
  rho := 11
  momX := 11 * (618 / 100)
  momY := 0
  energy := 970
  species := ![11, 0]
  sum_species := by simp [Fin.sum_univ_two]

lemma ex5LeftState_def :
    ex5LeftState =
      { rho := 11
        momX := 11 * (618 / 100)
        momY := 0
        energy := 970
        species := ![11, 0]
        sum_species := by simp [Fin.sum_univ_two] } := by rfl

/-- Example 4.5 right ambient state `(ρ, u, v, E, Y) = (1, 0, 0, 55, 1)` (`p = 1` for
`γ = 1.2, q = 50, Y = 1`, `paper.tex:762`). -/
noncomputable def ex5RightState : ReactiveEulerState 2 where
  rho := 1
  momX := 0
  momY := 0
  energy := 55
  species := ![1, 0]
  sum_species := by simp [Fin.sum_univ_two]

lemma ex5RightState_def :
    ex5RightState =
      { rho := 1
        momX := 0
        momY := 0
        energy := 55
        species := ![1, 0]
        sum_species := by simp [Fin.sum_univ_two] } := by rfl

/-- Example 4.5 printed 5-tuple `(ρ, u, v, E, Y) = (1, 0, 0, 5, 1)` obtained by dropping the
duplicated `5` in `(1, 0, 0, 5, 5, 1)` (`paper.tex:762`), which yields negative pressure
`p = -9` for `γ = 1.2, q = 50`. -/
noncomputable def ex5RightStatePrinted5Tuple : ReactiveEulerState 2 where
  rho := 1
  momX := 0
  momY := 0
  energy := 5
  species := ![1, 0]
  sum_species := by simp [Fin.sum_univ_two]

lemma ex5RightStatePrinted5Tuple_def :
    ex5RightStatePrinted5Tuple =
      { rho := 1
        momX := 0
        momY := 0
        energy := 5
        species := ![1, 0]
        sum_species := by simp [Fin.sum_univ_two] } := by rfl

/-- Verification of positive density and positive pressure for the Example 4.5 left and right
states (`γ = 1.2`, `q = ![50, 0]`). -/
theorem ex5_states_pos_density_and_pressure :
    0 < ex5LeftState.rho ∧
    0 < ex5LeftState.pressure (12 / 10 : ℝ) ![50, 0] ∧
    0 < ex5RightState.rho ∧
    0 < ex5RightState.pressure (12 / 10 : ℝ) ![50, 0] := by
  refine ⟨by norm_num [ex5LeftState], ?_, by norm_num [ex5RightState], ?_⟩
  · rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [ex5LeftState, Fin.sum_univ_two]
    norm_num
  · rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [ex5RightState, Fin.sum_univ_two]
    norm_num

/-- Dropping the duplicated `5` from the printed 6-tuple `(1, 0, 0, 5, 5, 1)` in Example 4.5
(`paper.tex:762`) gives `(ρ, u, v, E, Y) = (1, 0, 0, 5, 1)` with pressure `p = -9 < 0` (leaving
the admissible set `G`), whereas `E = 55` gives `p = 1`. -/
theorem ex5RightState_typo_neg_pressure :
    ex5RightStatePrinted5Tuple.pressure (12 / 10 : ℝ) ![50, 0] = -9 ∧
    ex5RightStatePrinted5Tuple.pressure (12 / 10 : ℝ) ![50, 0] < 0 ∧
    ¬ InAdmissibleSet (12 / 10 : ℝ) ![50, 0] ex5RightStatePrinted5Tuple ∧
    ex5RightState.pressure (12 / 10 : ℝ) ![50, 0] = 1 := by
  have hp_typo : ex5RightStatePrinted5Tuple.pressure (12 / 10 : ℝ) ![50, 0] = -9 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [ex5RightStatePrinted5Tuple, Fin.sum_univ_two]
    norm_num
  have hp_fix : ex5RightState.pressure (12 / 10 : ℝ) ![50, 0] = 1 := by
    rw [ReactiveEulerState.pressure_def, ReactiveEulerState.internalEnergy_def,
      ReactiveEulerState.kineticEnergy_def]
    simp [ex5RightState, Fin.sum_univ_two]
    norm_num
  exact ⟨hp_typo, by linarith, fun hadm ↦ by linarith [hadm.pressure_pos], hp_fix⟩

end Papers.arxiv_2211_05600

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Formalization of "Convergence rate of the (1+1)-evolution strategy on locally strongly
convex functions with lipschitz continuous gradient" (arXiv:2209.12467, CC BY 4.0) by
Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma, and Youhei Akimoto.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daiki Morinaga, Kazuto Fukuchi, Jun Sakuma,
   Youhei Akimoto, "Convergence rate of the (1+1)-evolution strategy on locally strongly convex
   functions with lipschitz continuous gradient", arXiv:2209.12467 (v4),
   https://arxiv.org/abs/2209.12467, DOI: https://doi.org/10.1109/TEVC.2023.3266955. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Process.Filtration
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Core Definitions for the (1+1)-ES Convergence Rate Analysis

Formalizes the foundational definitions, algorithmic dynamics, problem classes, and assumptions
from Section II of Morinaga, Fukuchi, Sakuma, and Akimoto (`arXiv:2209.12467v4`).

## Main declarations
- `ESParams`, `ESParams.pTarget`: hyperparameters `αUp > 1`, `0 < αDown < 1` and target success
  probability `p_target = log(1/αDown) / log(αUp/αDown)`.
- `ESState`, `esSigma`, `esStateZero`, `esStep`, `esNext`, `esPath`, `esChain`, `esFiltration`:
  state space `Θ = ℝ^d × ℝ`, one-step update `𝒢(θ, z; f)`, Markov chain of the (1+1)-ES,
  and its natural filtration `{ℱ_t}`.
- `logDistRate`, `IsConvergenceRate`, `IsUpperConvergenceRate`, `IsLowerConvergenceRate`:
  almost-sure asymptotic logarithmic convergence rates.
- `IsStronglyConvexOn`, `IsLipschitzSmoothOn`, `SatisfiesAsm1`: strong convexity, Lipschitz
  smoothness, and Assumption 1.
- `stdNormalCdf`, `stdNormalInvCdf`, `quadRem`, `gradProj`, `meanQ`, `varQ`, `vStd`, `meanQNeg`,
  `supVStd`, `kappaInf`, `SatisfiesAsm2`, `classS`: the first-order Taylor remainder `𝒬_z(θ)`,
  its Gaussian statistics, Assumption 2, and the class `𝒮_{d, L, U}`.
- `classT`, `classP` (and `classTUnrepaired`): the transformed local function classes
  `𝒯^γ(f)` and `𝒫_{d, L, U}^γ`.

## Source correspondence (`template.tex`, `arXiv:2209.12467v4`)
- Algorithm 1 (`algo`), Definition 1 (`def:algorithm`), Eq. (`eq:p_target-def`)
- Definition 2 (`def:convergence`)
- Definition 3 (`def:problem`), Strong convexity (L494–500), Lipschitz smoothness (L501–507)
- Assumption 1 (`asm:L_U_2diff`), Assumption 2 (`asm:tr_cond`, `eq:q-def`, `eq:tr_cond`)

## Formalization Notes
In Definition 3 (`def:problem`, L487), the literal condition `h(x) = (g ∘ f)(x - x^opt)` on
`{x | h x ≤ γ}` does not exclude points outside `{x | h x ≤ γ}` where `(g ∘ f)(x - x^opt) ≤ γ`;
`classT` includes the required equality of `γ`-sublevel sets, while `classTUnrepaired` records
the literal definition for the counterexample in `Errata.lean`. See `README.md#formalization-notes`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped Real InnerProductSpace NNReal

namespace Papers.arxiv_2209_12467

/-! ### Algorithm Parameters and State Space -/

/-- Hyperparameters of the (1+1)-ES with success-based step-size adaptation: increase factor
`αUp > 1` and decrease factor `0 < αDown < 1`. -/
@[ext]
structure ESParams where
  /-- Multiplicative step-size increase factor on a successful step (`α_↑ > 1`). -/
  αUp : ℝ
  /-- Multiplicative step-size decrease factor on an unsuccessful step (`0 < α_↓ < 1`). -/
  αDown : ℝ
  /-- Positivity/growth condition `1 < α_↑`. -/
  one_lt_αUp : 1 < αUp
  /-- Positivity of the decrease factor `0 < α_↓`. -/
  αDown_pos : 0 < αDown
  /-- Contraction condition `α_↓ < 1`. -/
  αDown_lt_one : αDown < 1

namespace ESParams

/-- Positivity of the step-size increase factor `0 < α_↑`. -/
lemma αUp_pos (p : ESParams) : 0 < p.αUp := zero_lt_one.trans p.one_lt_αUp

/-- Strict inequality `α_↓ < α_↑`. -/
lemma αDown_lt_αUp (p : ESParams) : p.αDown < p.αUp := p.αDown_lt_one.trans p.one_lt_αUp

/-- Positivity of `log α_↑`. -/
lemma log_αUp_pos (p : ESParams) : 0 < Real.log p.αUp := Real.log_pos p.one_lt_αUp

/-- Positivity of `log (1 / α_↓)`. -/
lemma log_inv_αDown_pos (p : ESParams) : 0 < Real.log (1 / p.αDown) :=
  Real.log_pos (one_lt_one_div p.αDown_pos p.αDown_lt_one)

/-- Negativity of `log α_↓`. -/
lemma log_αDown_neg (p : ESParams) : Real.log p.αDown < 0 :=
  Real.log_neg p.αDown_pos p.αDown_lt_one

/-- Positivity of `log (α_↑ / α_↓)`. -/
lemma log_ratio_pos (p : ESParams) : 0 < Real.log (p.αUp / p.αDown) :=
  Real.log_pos ((one_lt_div p.αDown_pos).mpr p.αDown_lt_αUp)

/-- Decomposition `log (α_↑ / α_↓) = log α_↑ + log (1 / α_↓)`. -/
lemma log_ratio_eq_add (p : ESParams) :
    Real.log (p.αUp / p.αDown) = Real.log p.αUp + Real.log (1 / p.αDown) := by
  rw [Real.log_div p.αUp_pos.ne' p.αDown_pos.ne', one_div, Real.log_inv]
  ring

/-- Target success probability `p_target = log(1 / α_↓) / log(α_↑ / α_↓)`. -/
noncomputable def pTarget (p : ESParams) : ℝ :=
  Real.log (1 / p.αDown) / Real.log (p.αUp / p.αDown)

/-- Definitional equation for `ESParams.pTarget`. -/
lemma pTarget_def (p : ESParams) :
    p.pTarget = Real.log (1 / p.αDown) / Real.log (p.αUp / p.αDown) := by rfl

/-- Positivity of the target success probability `0 < p_target`. -/
lemma pTarget_pos (p : ESParams) : 0 < p.pTarget :=
  div_pos p.log_inv_αDown_pos p.log_ratio_pos

/-- Strict upper bound `p_target < 1`. -/
lemma pTarget_lt_one (p : ESParams) : p.pTarget < 1 := by
  rw [pTarget_def, div_lt_one p.log_ratio_pos, p.log_ratio_eq_add]
  linarith [p.log_αUp_pos]

/-- Complement identity `1 - p_target = log α_↑ / log (α_↑ / α_↓)`. -/
lemma one_sub_pTarget (p : ESParams) :
    1 - p.pTarget = Real.log p.αUp / Real.log (p.αUp / p.αDown) := by
  rw [pTarget_def, one_sub_div p.log_ratio_pos.ne', p.log_ratio_eq_add]
  ring

end ESParams

/-- State space `Θ = ℝ^d × ℝ` of the (1+1)-ES, storing `θ = (m, log σ)`. -/
abbrev ESState (d : ℕ) := EuclideanSpace ℝ (Fin d) × ℝ

/-- Step-size `σ = exp(θ.2) > 0` extracted from a state `θ = (m, log σ)`. -/
noncomputable def esSigma {d : ℕ} (θ : ESState d) : ℝ := Real.exp θ.2

/-- Definitional equation for `esSigma`. -/
lemma esSigma_def {d : ℕ} (θ : ESState d) : esSigma θ = Real.exp θ.2 := by rfl

/-- Evaluation of `esSigma` on a pair `(m, η)`. -/
@[simp]
lemma esSigma_mk {d : ℕ} (m : EuclideanSpace ℝ (Fin d)) (η : ℝ) :
    esSigma (m, η) = Real.exp η := by rfl

/-- Positivity of the step-size `esSigma θ > 0`. -/
lemma esSigma_pos {d : ℕ} (θ : ESState d) : 0 < esSigma θ := by
  rw [esSigma_def]; exact Real.exp_pos θ.2

/-- Logarithm of `esSigma θ` recovers `θ.2`. -/
@[simp]
lemma log_esSigma {d : ℕ} (θ : ESState d) : Real.log (esSigma θ) = θ.2 := by
  rw [esSigma_def]; exact Real.log_exp θ.2

/-- Non-optimal state subspace `Θ_0 = {θ ∈ Θ | m ≠ 0}`. -/
def esStateZero (d : ℕ) : Set (ESState d) := {θ : ESState d | θ.1 ≠ 0}

/-- Membership characterization for `esStateZero`. -/
@[simp]
lemma mem_esStateZero {d : ℕ} {θ : ESState d} : θ ∈ esStateZero d ↔ θ.1 ≠ 0 := by rfl

/-- One-step increment `𝒢(θ, z; f)` of the (1+1)-ES state vector. -/
noncomputable def esStep {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) : ESState d :=
  if f (θ.1 + esSigma θ • z) ≤ f θ.1 then
    (esSigma θ • z, Real.log p.αUp)
  else
    (0, Real.log p.αDown)

/-- Definitional equation for `esStep`. -/
lemma esStep_def {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    esStep p f θ z =
      if f (θ.1 + esSigma θ • z) ≤ f θ.1 then (esSigma θ • z, Real.log p.αUp)
      else (0, Real.log p.αDown) := by rfl

/-- Evaluation of `esStep` on a successful candidate step. -/
lemma esStep_of_le {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {θ : ESState d} {z : EuclideanSpace ℝ (Fin d)}
    (h : f (θ.1 + esSigma θ • z) ≤ f θ.1) :
    esStep p f θ z = (esSigma θ • z, Real.log p.αUp) := by
  rw [esStep_def, ite_eq_left_iff]; intro hnot; exact (hnot h).elim

/-- Evaluation of `esStep` on an unsuccessful candidate step. -/
lemma esStep_of_gt {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    {θ : ESState d} {z : EuclideanSpace ℝ (Fin d)}
    (h : f θ.1 < f (θ.1 + esSigma θ • z)) :
    esStep p f θ z = (0, Real.log p.αDown) := by
  rw [esStep_def, ite_eq_right_iff]; intro hle; exact (not_le.mpr h hle).elim

/-- One-step transition `θ ↦ θ + 𝒢(θ, z; f)` of the (1+1)-ES. -/
noncomputable def esNext {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) : ESState d :=
  θ + esStep p f θ z

/-- Definitional equation for `esNext`. -/
lemma esNext_def {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    esNext p f θ z = θ + esStep p f θ z := by rfl

/-- First coordinate (search point) of `esNext`. -/
lemma esNext_fst {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    (esNext p f θ z).1 =
      if f (θ.1 + esSigma θ • z) ≤ f θ.1 then θ.1 + esSigma θ • z else θ.1 := by
  rw [esNext_def, esStep_def]
  split_ifs <;> simp

/-- Second coordinate (log step-size) of `esNext`. -/
lemma esNext_snd {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    (esNext p f θ z).2 =
      if f (θ.1 + esSigma θ • z) ≤ f θ.1 then θ.2 + Real.log p.αUp else θ.2 + Real.log p.αDown := by
  rw [esNext_def, esStep_def]
  split_ifs <;> simp

/-- Step-size after one transition `esNext`. -/
lemma esSigma_esNext {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    esSigma (esNext p f θ z) =
      if f (θ.1 + esSigma θ • z) ≤ f θ.1 then esSigma θ * p.αUp else esSigma θ * p.αDown := by
  rw [esSigma_def, esNext_snd]
  split_ifs
  · rw [Real.exp_add, Real.exp_log p.αUp_pos, esSigma_def]
  · rw [Real.exp_add, Real.exp_log p.αDown_pos, esSigma_def]

/-- Monotonicity (elitism) of the objective value under one step of the (1+1)-ES. -/
lemma esNext_objective_le {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    f (esNext p f θ z).1 ≤ f θ.1 := by
  rw [esNext_fst]
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Deterministic trajectory `esPath p f θ₀ z t` for a fixed noise sequence `z : ℕ → ℝ^d`. -/
noncomputable def esPath {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → ESState d
  | 0 => θ₀
  | t + 1 => esNext p f (esPath p f θ₀ z t) (z t)

/-- Base case `t = 0` of `esPath`. -/
@[simp]
lemma esPath_zero {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) :
    esPath p f θ₀ z 0 = θ₀ := by rfl

/-- Step recurrence of `esPath`. -/
@[simp]
lemma esPath_succ {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    esPath p f θ₀ z (t + 1) = esNext p f (esPath p f θ₀ z t) (z t) := by rfl

/-- Elitism along the trajectory: `f (m_t) ≤ f (m_0)` for all `t`. -/
lemma esPath_objective_le_zero {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    f (esPath p f θ₀ z t).1 ≤ f θ₀.1 := by
  induction t with
  | zero => exact le_rfl
  | succ t ih => exact (esNext_objective_le p f (esPath p f θ₀ z t) (z t)).trans ih

/-- Markov chain `{θ_t}_{t ≥ 0}` of the (1+1)-ES driven by perturbations `z : ℕ → Ω → ℝ^d`. -/
noncomputable def esChain {Ω : Type*} {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) : ESState d :=
  esPath p f θ₀ (fun k ↦ z k ω) t

/-- Definitional equation for `esChain`. -/
lemma esChain_def {Ω : Type*} {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p f θ₀ z t ω = esPath p f θ₀ (fun k ↦ z k ω) t := by rfl

/-- Base case `t = 0` of `esChain`. -/
@[simp]
lemma esChain_zero {Ω : Type*} {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    esChain p f θ₀ z 0 ω = θ₀ := by rfl

/-- Step recurrence of `esChain`. -/
@[simp]
lemma esChain_succ {Ω : Type*} {d : ℕ} (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ₀ : ESState d) (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (t : ℕ) (ω : Ω) :
    esChain p f θ₀ z (t + 1) ω = esNext p f (esChain p f θ₀ z t ω) (z t ω) := by rfl

/-- Measurability of the one-step transition map `(θ, z) ↦ esNext p f θ z`. -/
lemma measurable_esNext {d : ℕ} (p : ESParams) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Measurable f) :
    Measurable (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦ esNext p f q.1 q.2) := by
  have hcand : Measurable (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦
      q.1.1 + Real.exp q.1.2 • q.2) :=
    (measurable_fst.comp measurable_fst).add
      ((Real.continuous_exp.measurable.comp (measurable_snd.comp measurable_fst)).smul
        measurable_snd)
  have hset : MeasurableSet {q : ESState d × EuclideanSpace ℝ (Fin d) |
      f (q.1.1 + Real.exp q.1.2 • q.2) ≤ f q.1.1} :=
    measurableSet_le (hf.comp hcand) (hf.comp (measurable_fst.comp measurable_fst))
  have hstep : Measurable (fun q : ESState d × EuclideanSpace ℝ (Fin d) ↦
      esStep p f q.1 q.2) := by
    refine Measurable.ite hset ?_ measurable_const
    exact ((Real.continuous_exp.measurable.comp
      (measurable_snd.comp measurable_fst)).smul measurable_snd).prodMk measurable_const
  exact measurable_fst.add hstep

/-- Measurability of `esChain p f θ₀ z t` for every `t : ℕ`. -/
lemma measurable_esChain {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (θ₀ : ESState d) {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k)) :
    ∀ t, Measurable (esChain p f θ₀ z t)
  | 0 => measurable_const
  | t + 1 => (measurable_esNext p hf).comp ((measurable_esChain p hf θ₀ hz t).prodMk (hz t))

/-- Strong measurability of `esChain p f θ₀ z t`. -/
lemma stronglyMeasurable_esChain {Ω : Type*} [MeasurableSpace Ω] {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f)
    (θ₀ : ESState d) {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k))
    (t : ℕ) :
    StronglyMeasurable (esChain p f θ₀ z t) :=
  (measurable_esChain p hf θ₀ hz t).stronglyMeasurable

/-- Natural filtration `{ℱ_t}_{t ≥ 0}` of the (1+1)-ES Markov chain `{θ_t}`. -/
noncomputable def esFiltration {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (θ₀ : ESState d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k)) :
    Filtration ℕ mΩ :=
  Filtration.natural (esChain p f θ₀ z) (stronglyMeasurable_esChain p hf θ₀ hz)

/-- Definitional equation for `esFiltration`. -/
lemma esFiltration_def {Ω : Type*} [mΩ : MeasurableSpace Ω] {d : ℕ} (p : ESParams)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : Measurable f) (θ₀ : ESState d)
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hz : ∀ k, Measurable (z k)) :
    esFiltration p hf θ₀ hz =
      Filtration.natural (esChain p f θ₀ z) (stronglyMeasurable_esChain p hf θ₀ hz) := by rfl

/-! ### Convergence Rate (Definition 2) -/

/-- Logarithmic distance ratio `(1 / t) * log (‖m_t - x^opt‖ / ‖m_0 - x^opt‖)` as an `EReal`. -/
noncomputable def logDistRate {d : ℕ} (m : ℕ → EuclideanSpace ℝ (Fin d))
    (xOpt : EuclideanSpace ℝ (Fin d)) (t : ℕ) : EReal :=
  (((t : ℝ)⁻¹ * Real.log (‖m t - xOpt‖ / ‖m 0 - xOpt‖)) : ℝ)

/-- Definitional equation for `logDistRate`. -/
lemma logDistRate_def {d : ℕ} (m : ℕ → EuclideanSpace ℝ (Fin d))
    (xOpt : EuclideanSpace ℝ (Fin d)) (t : ℕ) :
    logDistRate m xOpt t =
      (((t : ℝ)⁻¹ * Real.log (‖m t - xOpt‖ / ‖m 0 - xOpt‖)) : ℝ) := by rfl

/-- Exact convergence rate `exp(-cr)` of the (1+1)-ES on `f` with optimum `xOpt`
(Definition 2, Eq. 5). -/
def IsConvergenceRate {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (cr : ℝ) : Prop :=
  0 < cr ∧ ∀ᵐ ω ∂P,
    Tendsto (fun t : ℕ ↦ (t : ℝ)⁻¹ *
      Real.log (‖(esChain p f θ₀ z t ω).1 - xOpt‖ / ‖θ₀.1 - xOpt‖))
      atTop (𝓝 (-cr))

/-- Upper convergence rate `exp(-crUpper)` of the (1+1)-ES on `f` (Definition 2, Eq. 6). -/
def IsUpperConvergenceRate {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (crUpper : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    limsup (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) xOpt t) atTop =
      ((-crUpper : ℝ) : EReal)

/-- Lower convergence rate `exp(-crLower)` of the (1+1)-ES on `f` (Definition 2, Eq. 7). -/
def IsLowerConvergenceRate {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    (P : Measure Ω) (p : ESParams) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (xOpt : EuclideanSpace ℝ (Fin d)) (θ₀ : ESState d)
    (z : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (crLower : ℝ) : Prop :=
  ∀ᵐ ω ∂P,
    liminf (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) xOpt t) atTop =
      ((-crLower : ℝ) : EReal)

/-- Characterization of `IsUpperConvergenceRate`. -/
lemma isUpperConvergenceRate_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : ESParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xOpt : EuclideanSpace ℝ (Fin d)} {θ₀ : ESState d}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {crUpper : ℝ} :
    IsUpperConvergenceRate P p f xOpt θ₀ z crUpper ↔
      ∀ᵐ ω ∂P, limsup (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) xOpt t)
        atTop = ((-crUpper : ℝ) : EReal) := by rfl

/-- Characterization of `IsLowerConvergenceRate`. -/
lemma isLowerConvergenceRate_iff {Ω : Type*} [MeasurableSpace Ω] {d : ℕ}
    {P : Measure Ω} {p : ESParams} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {xOpt : EuclideanSpace ℝ (Fin d)} {θ₀ : ESState d}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {crLower : ℝ} :
    IsLowerConvergenceRate P p f xOpt θ₀ z crLower ↔
      ∀ᵐ ω ∂P, liminf (fun t : ℕ ↦ logDistRate (fun k ↦ (esChain p f θ₀ z k ω).1) xOpt t)
        atTop = ((-crLower : ℝ) : EReal) := by rfl

/-! ### Strong Convexity, Lipschitz Smoothness, and Assumption 1 -/

/-- `L`-strong convexity of a differentiable function `f` over `S ⊆ ℝ^d` via its gradient
(Section II.C, Eq. 8). -/
def IsStronglyConvexOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (L : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x ∈ S, ∀ y ∈ S,
    f x + ⟪y - x, gradient f x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 ≤ f y

/-- Characterization of `IsStronglyConvexOn`. -/
lemma isStronglyConvexOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsStronglyConvexOn S L f ↔
      Differentiable ℝ f ∧ ∀ x ∈ S, ∀ y ∈ S,
        f x + ⟪y - x, gradient f x⟫_ℝ + (L / 2) * ‖x - y‖ ^ 2 ≤ f y := by rfl

/-- `U`-Lipschitz smoothness of a differentiable function `f` over `S ⊆ ℝ^d` via its gradient
(Section II.C, Eq. 9). -/
def IsLipschitzSmoothOn {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (U : ℝ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  Differentiable ℝ f ∧ ∀ x ∈ S, ∀ y ∈ S,
    f y ≤ f x + ⟪y - x, gradient f x⟫_ℝ + (U / 2) * ‖x - y‖ ^ 2

/-- Characterization of `IsLipschitzSmoothOn`. -/
lemma isLipschitzSmoothOn_iff {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} {U : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsLipschitzSmoothOn S U f ↔
      Differentiable ℝ f ∧ ∀ x ∈ S, ∀ y ∈ S,
        f y ≤ f x + ⟪y - x, gradient f x⟫_ℝ + (U / 2) * ‖x - y‖ ^ 2 := by rfl

/-- Assumption 1 (`asm:L_U_2diff`): `f : ℝ^d → ℝ` is measurable, `C¹`, `L`-strongly convex and
`U`-Lipschitz smooth on `ℝ^d` (`0 < L ≤ U`), with unique global minimum at `0` and `f 0 = 0`. -/
structure SatisfiesAsm1 {d : ℕ} (L U : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Positivity of the strong-convexity constant `0 < L`. -/
  L_pos : 0 < L
  /-- Ordering `L ≤ U`. -/
  L_le_U : L ≤ U
  /-- Measurability of `f`. -/
  measurable : Measurable f
  /-- Continuous differentiability (`C¹`) of `f`. -/
  contDiff : ContDiff ℝ 1 f
  /-- Global `L`-strong convexity of `f`. -/
  strongConvex : IsStronglyConvexOn Set.univ L f
  /-- Global `U`-Lipschitz smoothness of `f`. -/
  lipschitzSmooth : IsLipschitzSmoothOn Set.univ U f
  /-- Zero minimum value `f 0 = 0`. -/
  map_zero : f 0 = 0
  /-- Unique global minimum at the origin: `f x > 0` for `x ≠ 0`. -/
  pos_of_ne_zero : ∀ x, x ≠ 0 → 0 < f x

/-! ### Standard Normal CDF, Quantile, Quadratic Remainder, and Assumption 2 -/

/-- Cumulative distribution function `Φ` of the 1D standard normal distribution `𝒩(0, 1)`. -/
noncomputable def stdNormalCdf (x : ℝ) : ℝ :=
  cdf (gaussianReal 0 1) x

/-- Definitional equation for `stdNormalCdf`. -/
lemma stdNormalCdf_def (x : ℝ) : stdNormalCdf x = cdf (gaussianReal 0 1) x := by rfl

/-- Quantile function `Φ⁻¹` of the 1D standard normal distribution `𝒩(0, 1)`. -/
noncomputable def stdNormalInvCdf (u : ℝ) : ℝ :=
  (gaussianReal 0 1).quantile u

/-- Definitional equation for `stdNormalInvCdf`. -/
lemma stdNormalInvCdf_def (u : ℝ) : stdNormalInvCdf u = (gaussianReal 0 1).quantile u := by rfl

/-- Normalized first-order Taylor remainder `𝒬_z(θ)` (Eq. `eq:q-def`). -/
noncomputable def quadRem {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 / esSigma θ ^ 2) *
    (f (θ.1 + esSigma θ • z) - f θ.1 - ⟪gradient f θ.1, esSigma θ • z⟫_ℝ)

/-- Definitional equation for `quadRem`. -/
lemma quadRem_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (θ : ESState d) (z : EuclideanSpace ℝ (Fin d)) :
    quadRem f θ z = (2 / esSigma θ ^ 2) *
      (f (θ.1 + esSigma θ • z) - f θ.1 - ⟪gradient f θ.1, esSigma θ • z⟫_ℝ) := by rfl

/-- Projection `z_e = ⟪z, ∇ f m⟫ / ‖∇ f m‖` of `z` along the gradient direction at `m`. -/
noncomputable def gradProj {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪z, gradient f m⟫_ℝ / ‖gradient f m‖

/-- Definitional equation for `gradProj`. -/
lemma gradProj_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (m z : EuclideanSpace ℝ (Fin d)) :
    gradProj f m z = ⟪z, gradient f m⟫_ℝ / ‖gradient f m‖ := by rfl

/-- Gaussian expectation `𝔼[𝒬_z(θ)]`. -/
noncomputable def meanQ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  ∫ z, quadRem f θ z ∂stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Definitional equation for `meanQ`. -/
lemma meanQ_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    meanQ f θ = ∫ z, quadRem f θ z ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rfl

/-- Gaussian variance `Var[𝒬_z(θ)]`. -/
noncomputable def varQ {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  variance (quadRem f θ) (stdGaussian (EuclideanSpace ℝ (Fin d)))

/-- Definitional equation for `varQ`. -/
lemma varQ_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    varQ f θ = variance (quadRem f θ) (stdGaussian (EuclideanSpace ℝ (Fin d))) := by rfl

/-- Standardized variance `𝒱_std = Var[𝒬_z(θ)] / (𝔼[𝒬_z(θ)])²`. -/
noncomputable def vStd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  varQ f θ / (meanQ f θ) ^ 2

/-- Definitional equation for `vStd`. -/
lemma vStd_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    vStd f θ = varQ f θ / (meanQ f θ) ^ 2 := by rfl

/-- Half-space expectation `𝔼[𝒬_z(θ) · 𝟙_{z_e ≤ 0}]`. -/
noncomputable def meanQNeg {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) : ℝ :=
  ∫ z, quadRem f θ z * Set.indicator {z | gradProj f θ.1 z ≤ 0} (fun _ ↦ (1 : ℝ)) z
    ∂stdGaussian (EuclideanSpace ℝ (Fin d))

/-- Definitional equation for `meanQNeg`. -/
lemma meanQNeg_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) (θ : ESState d) :
    meanQNeg f θ = ∫ z, quadRem f θ z *
      Set.indicator {z | gradProj f θ.1 z ≤ 0} (fun _ ↦ (1 : ℝ)) z
      ∂stdGaussian (EuclideanSpace ℝ (Fin d)) := by rfl

/-- Supremum of `𝒱_std` over `Θ_0`. -/
noncomputable def supVStd {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sSup ((fun θ ↦ vStd f θ) '' esStateZero d)

/-- Definitional equation for `supVStd`. -/
lemma supVStd_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    supVStd f = sSup ((fun θ ↦ vStd f θ) '' esStateZero d) := by rfl

/-- Half-space ratio infimum `κ_inf = inf_{θ ∈ Θ_0} (𝔼[𝒬_z(θ)] / 𝔼[𝒬_z(θ) 𝟙_{z_e ≤ 0}])`. -/
noncomputable def kappaInf {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  sInf ((fun θ ↦ meanQ f θ / meanQNeg f θ) '' esStateZero d)

/-- Definitional equation for `kappaInf`. -/
lemma kappaInf_def {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    kappaInf f = sInf ((fun θ ↦ meanQ f θ / meanQNeg f θ) '' esStateZero d) := by rfl

/-- Assumption 2 (`asm:tr_cond`, Eq. `eq:tr_cond`): upper bound on `sup_{θ ∈ Θ_0} 𝒱_std`
in terms of `κ_inf` and the standard normal CDF `Φ`. -/
def SatisfiesAsm2 {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  supVStd f <
    (1 / 4 : ℝ) * min
      (stdNormalCdf (kappaInf f / 2 * (1 / √(2 * Real.pi))) - 1 / 2)
      (1 - stdNormalCdf (kappaInf f / 2 * (3 / √(2 * Real.pi))))

/-- Characterization of `SatisfiesAsm2`. -/
lemma satisfiesAsm2_iff {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    SatisfiesAsm2 f ↔
      supVStd f <
        (1 / 4 : ℝ) * min
          (stdNormalCdf (kappaInf f / 2 * (1 / √(2 * Real.pi))) - 1 / 2)
          (1 - stdNormalCdf (kappaInf f / 2 * (3 / √(2 * Real.pi)))) := by rfl

/-- Function class `𝒮_{d, L, U}` satisfying both Assumption 1 and Assumption 2. -/
def classS (d : ℕ) (L U : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | SatisfiesAsm1 L U f ∧ SatisfiesAsm2 f}

/-- Membership characterization for `classS`. -/
@[simp]
lemma mem_classS {d : ℕ} {L U : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ classS d L U ↔ SatisfiesAsm1 L U f ∧ SatisfiesAsm2 f := by rfl

/-! ### Local Transformed Function Classes `𝒯^γ(f)` and `𝒫_{d, L, U}^γ` (Definition 3) -/

/-- Literal wording of `𝒯^γ(f)` from Definition 3 (`def:problem`, L487), recorded solely for
the errata counterexample in `Errata.lean`. -/
def classTUnrepaired {d : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | Measurable h ∧ ∃ (g : ℝ → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)),
    StrictMono g ∧
    (∀ x, x ≠ xOpt → h xOpt < h x) ∧
    ∀ x, h x ≤ γ → h x = g (f (x - xOpt))}

/-- Membership characterization for `classTUnrepaired`. -/
@[simp]
lemma mem_classTUnrepaired {d : ℕ} {γ : ℝ} {f h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ classTUnrepaired γ f ↔
      Measurable h ∧ ∃ (g : ℝ → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)),
        StrictMono g ∧
        (∀ x, x ≠ xOpt → h xOpt < h x) ∧
        ∀ x, h x ≤ γ → h x = g (f (x - xOpt)) := by rfl

/-- Repaired transformed local class `𝒯^γ(f)` (Definition 3): `h` agrees with
`x ↦ g (f (x - xOpt))` on the `γ`-sublevel set `{h ≤ γ}`, and this sublevel set coincides with
`{x | g (f (x - xOpt)) ≤ γ}`. -/
def classT {d : ℕ} (γ : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | Measurable h ∧ ∃ (g : ℝ → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)),
    StrictMono g ∧
    (∀ x, x ≠ xOpt → h xOpt < h x) ∧
    {x | h x ≤ γ} = {x | g (f (x - xOpt)) ≤ γ} ∧
    ∀ x, h x ≤ γ → h x = g (f (x - xOpt))}

/-- Membership characterization for `classT`. -/
@[simp]
lemma mem_classT {d : ℕ} {γ : ℝ} {f h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ classT γ f ↔
      Measurable h ∧ ∃ (g : ℝ → ℝ) (xOpt : EuclideanSpace ℝ (Fin d)),
        StrictMono g ∧
        (∀ x, x ≠ xOpt → h xOpt < h x) ∧
        {x | h x ≤ γ} = {x | g (f (x - xOpt)) ≤ γ} ∧
        ∀ x, h x ≤ γ → h x = g (f (x - xOpt)) := by rfl

/-- Problem class `𝒫_{d, L, U}^γ = ⋃_{f ∈ 𝒮_{d, L, U}} 𝒯^γ(f)` (Definition 3). -/
def classP (d : ℕ) (L U γ : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {h | ∃ f ∈ classS d L U, h ∈ classT γ f}

/-- Membership characterization for `classP`. -/
@[simp]
lemma mem_classP {d : ℕ} {L U γ : ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ} :
    h ∈ classP d L U γ ↔ ∃ f ∈ classS d L U, h ∈ classT γ f := by rfl

end Papers.arxiv_2209_12467

module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis,
"Modelling host population support for combat adversaries", arXiv:2208.14823 (v1),
https://arxiv.org/abs/2208.14823. Original paper copyright (c) 2022 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.ODE.LocalFlow
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Host Population Support for Combat Adversaries: Models I and II

This module formalizes the foundational objects, differential equations, regularity, local flows,
conservation/depletion laws, monotonicity, carrying-capacity sign laws, and symmetric diagonal
invariance for the two five-dimensional nonlinear ODE models introduced in Section 2 of
Mathew Zuparic, Sergiy Shelyag, Maia Angelova, Ye Zhu, and Alexander Kalloniatis,
*Modelling host population support for combat adversaries* (arXiv:2208.14823v1).

## Main declarations

- **Smooth Heaviside step function**:
  `Papers.arxiv_2208_14823.smoothHeaviside`, `Papers.arxiv_2208_14823.heavisideScale`,
  `Papers.arxiv_2208_14823.heaviside`, with `(0, 1)` bounds, midpoint `4 / α`, smoothness,
  derivative formula, strict monotonicity, and limits at `±∞`.
- **Support modulation function**:
  `Papers.arxiv_2208_14823.supportModulation` ($f(x, y) = x / (y + 1)$), with sign, monotonicity,
  and smoothness on `y ≠ -1`.
- **Model I (Green supporters)**:
  `Papers.arxiv_2208_14823.supporterBDot`, `Papers.arxiv_2208_14823.supporterRDot`,
  `Papers.arxiv_2208_14823.supportergDot`, `Papers.arxiv_2208_14823.supporterGammaSmallDot`,
  `Papers.arxiv_2208_14823.supporterGammaDot`, `Papers.arxiv_2208_14823.supporterField`,
  `Papers.arxiv_2208_14823.supporterDomain`, `Papers.arxiv_2208_14823.IsSupporterSolOn`,
  `Papers.arxiv_2208_14823.IsSupporterSol`, Green conservation (`g + γ + Γ`), antitone force
  evolution, carrying-capacity threshold sign laws, local smooth flows, and symmetric diagonal
  invariance (`B = R`, `g = γ`).
- **Model II (Green contributors)**:
  `Papers.arxiv_2208_14823.contributorBDot`, `Papers.arxiv_2208_14823.contributorRDot`,
  `Papers.arxiv_2208_14823.contributorgDot`,
  `Papers.arxiv_2208_14823.contributorGammaSmallDot`,
  `Papers.arxiv_2208_14823.contributorGammaDot`, `Papers.arxiv_2208_14823.contributorField`,
  `Papers.arxiv_2208_14823.IsContributorSolOn`, `Papers.arxiv_2208_14823.IsContributorSol`,
  exact Green depletion and total population attrition rates, local smooth flows, and symmetric
  diagonal invariance.
- **Concrete intended-domain witnesses**:
  local flow existence at the Figure 2 (`(2, 1, 1, 1, 3)` and `(1.5, 1.5, 1, 2, 3)`) and Figure 3
  (`(20, 20, 10, 10, 10)`) regimes, plus global equilibrium solutions for both models.

## Source correspondence

- , : Model I equations,
  smooth Heaviside function, support modulation, Green conservation, and carrying-capacity sign.
- , : Model II equations
  and Green depletion law.
-  and : symmetric diagonal invariance (`B = R`, `g = γ`) for
  Models I and II under equal parameters and equal initial data.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2208_14823

/-! ### Smooth Heaviside step function -/

/-- The smooth Heaviside-step-like function
`Θ_α(x) = (tanh (α * (x - 4 / α)) + 1) / 2` with steepness and offset scale `α`. -/
noncomputable def smoothHeaviside (α x : ℝ) : ℝ :=
  (Real.tanh (α * (x - 4 / α)) + 1) / 2

theorem smoothHeaviside_def (α x : ℝ) :
    smoothHeaviside α x = (Real.tanh (α * (x - 4 / α)) + 1) / 2 := rfl

@[simp, grind =]
theorem smoothHeaviside_apply (α x : ℝ) :
    smoothHeaviside α x = (Real.tanh (α * (x - 4 / α)) + 1) / 2 := rfl

/-- The default steepness and offset scale `α = 10 ^ 6` used for the smooth Heaviside function. -/
def heavisideScale : ℝ := (10 : ℝ) ^ 6

theorem heavisideScale_def : heavisideScale = (10 : ℝ) ^ 6 := rfl

theorem heavisideScale_pos : 0 < heavisideScale := by rw [heavisideScale_def]; positivity

/-- The default smooth Heaviside function `Θ(x) = smoothHeaviside (10 ^ 6) x`. -/
noncomputable def heaviside (x : ℝ) : ℝ := smoothHeaviside heavisideScale x

theorem heaviside_def (x : ℝ) : heaviside x = smoothHeaviside heavisideScale x := rfl

@[simp, grind =]
theorem heaviside_apply (x : ℝ) :
    heaviside x = (Real.tanh (heavisideScale * (x - 4 / heavisideScale)) + 1) / 2 := rfl

/-- The smooth Heaviside function is strictly positive everywhere. -/
theorem smoothHeaviside_pos (α x : ℝ) : 0 < smoothHeaviside α x := by
  rw [smoothHeaviside_def]; linarith [Real.neg_one_lt_tanh (α * (x - 4 / α))]

/-- At `x = 0`, the smooth Heaviside function is strictly positive for every scale `α`. -/
theorem smoothHeaviside_zero_pos {α : ℝ} : 0 < smoothHeaviside α 0 :=
  smoothHeaviside_pos α 0

/-- The smooth Heaviside function is strictly less than `1` everywhere. -/
theorem smoothHeaviside_lt_one (α x : ℝ) : smoothHeaviside α x < 1 := by
  rw [smoothHeaviside_def]; linarith [Real.tanh_lt_one (α * (x - 4 / α))]

/-- The smooth Heaviside function is nonnegative everywhere. -/
theorem smoothHeaviside_nonneg (α x : ℝ) : 0 ≤ smoothHeaviside α x :=
  (smoothHeaviside_pos α x).le

/-- The smooth Heaviside function is bounded above by `1` everywhere. -/
theorem smoothHeaviside_le_one (α x : ℝ) : smoothHeaviside α x ≤ 1 :=
  (smoothHeaviside_lt_one α x).le

/-- At the transition offset `x = 4 / α` (for `α ≠ 0`), `smoothHeaviside α (4 / α) = 1 / 2`. -/
theorem smoothHeaviside_at_offset {α : ℝ} (hα : α ≠ 0) :
    smoothHeaviside α (4 / α) = 1 / 2 := by
  rw [smoothHeaviside_def, mul_sub, mul_div_cancel₀ _ hα, sub_self, Real.tanh_zero, zero_add]

/-- The smooth Heaviside function is `C^∞` for every scale `α`. -/
@[fun_prop]
theorem contDiff_smoothHeaviside (α : ℝ) : ContDiff ℝ ⊤ (smoothHeaviside α) :=
  ((Real.contDiff_tanh.comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).add contDiff_const).div_const 2

/-- The smooth Heaviside function is continuous for every scale `α`. -/
@[continuity, fun_prop]
theorem continuous_smoothHeaviside (α : ℝ) : Continuous (smoothHeaviside α) :=
  (contDiff_smoothHeaviside α).continuous

/-- Derivative of `smoothHeaviside α` at `x`:
`(α / 2) * (1 / cosh (α * (x - 4 / α)) ^ 2)`. -/
theorem hasDerivAt_smoothHeaviside (α x : ℝ) :
    HasDerivAt (smoothHeaviside α)
      ((α / 2) * (1 / Real.cosh (α * (x - 4 / α)) ^ 2)) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ α * (y - 4 / α)) α x := by
    simpa using ((hasDerivAt_id x).sub_const (4 / α)).const_mul α
  have htanh : HasDerivAt (fun y : ℝ ↦ Real.tanh (α * (y - 4 / α)))
      ((1 / Real.cosh (α * (x - 4 / α)) ^ 2) * α) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_tanh (α * (x - 4 / α))).comp x hlin
  have htot := (htanh.add_const (1 : ℝ)).div_const 2
  have hval : (1 / Real.cosh (α * (x - 4 / α)) ^ 2) * α / 2 =
      (α / 2) * (1 / Real.cosh (α * (x - 4 / α)) ^ 2) := by ring
  rwa [hval] at htot

/-- For positive scale `α > 0`, `smoothHeaviside α` is strictly increasing. -/
theorem strictMono_smoothHeaviside {α : ℝ} (hα : 0 < α) :
    StrictMono (smoothHeaviside α) := fun _ _ hxy ↦ by
  rw [smoothHeaviside_def, smoothHeaviside_def]
  linarith [Real.tanh_strictMono (mul_lt_mul_of_pos_left (sub_lt_sub_right hxy (4 / α)) hα)]

/-- For `α > 0`, `smoothHeaviside α x → 1` as `x → +∞`. -/
theorem tendsto_smoothHeaviside_atTop {α : ℝ} (hα : 0 < α) :
    Tendsto (smoothHeaviside α) atTop (𝓝 1) := by
  have harg : Tendsto (fun x : ℝ ↦ α * (x - 4 / α)) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).const_mul_atTop hα
  have hlim : Tendsto (fun x : ℝ ↦ (Real.tanh (α * (x - 4 / α)) + 1) / 2)
      atTop (𝓝 ((1 + 1) / 2)) :=
    ((Real.tendsto_tanh_atTop.comp harg).add tendsto_const_nhds).div_const 2
  have hval : ((1 + 1 : ℝ) / 2) = 1 := by norm_num
  rwa [hval] at hlim

/-- For `α > 0`, `smoothHeaviside α x → 0` as `x → -∞`. -/
theorem tendsto_smoothHeaviside_atBot {α : ℝ} (hα : 0 < α) :
    Tendsto (smoothHeaviside α) atBot (𝓝 0) := by
  have hsub : Tendsto (fun x : ℝ ↦ x - 4 / α) atBot atBot := by
    simpa [sub_eq_add_neg] using
      (tendsto_id : Tendsto (fun x : ℝ ↦ x) atBot atBot).atBot_add
        (tendsto_const_nhds (x := -(4 / α)))
  have hlim : Tendsto (fun x : ℝ ↦ (Real.tanh (α * (x - 4 / α)) + 1) / 2)
      atBot (𝓝 ((-1 + 1) / 2)) :=
    ((Real.tendsto_tanh_atBot.comp (hsub.const_mul_atBot hα)).add tendsto_const_nhds).div_const 2
  have hval : ((-1 + 1 : ℝ) / 2) = 0 := by norm_num
  rwa [hval] at hlim

/-- Exponential convergence rate of `smoothHeaviside α x` to the sharp Heaviside value `1`:
`1 - smoothHeaviside α x ≤ exp (-2 * (α * (x - 4 / α)))`. -/
theorem one_sub_smoothHeaviside_le {α x : ℝ} (_hα : 0 ≤ α) :
    1 - smoothHeaviside α x ≤ Real.exp (-2 * (α * (x - 4 / α))) := by
  rw [smoothHeaviside_def]
  have hle := Real.one_sub_tanh_le (α * (x - 4 / α))
  have hneg : -(2 * (α * (x - 4 / α))) = -2 * (α * (x - 4 / α)) := by ring
  rw [hneg] at hle
  linarith

/-- Sharp-Heaviside scale limit: for every `x > 0`, `smoothHeaviside α x → 1` as
`α → +∞`. -/
theorem tendsto_smoothHeaviside_atTop_scale {x : ℝ} (hx : 0 < x) :
    Tendsto (fun α : ℝ ↦ smoothHeaviside α x) atTop (𝓝 1) := by
  have harg : Tendsto (fun α : ℝ ↦ α * (x - 4 / α)) atTop atTop := by
    have hmul : Tendsto (fun α : ℝ ↦ α * x + (-4)) atTop atTop :=
      (tendsto_id.atTop_mul_const hx).atTop_add tendsto_const_nhds
    refine hmul.congr' ?_
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with α (hα : 0 < α)
    have hne : α ≠ 0 := hα.ne'
    field_simp [hne]
    ring
  have hlim : Tendsto (fun α : ℝ ↦ (Real.tanh (α * (x - 4 / α)) + 1) / 2)
      atTop (𝓝 ((1 + 1) / 2)) :=
    ((Real.tendsto_tanh_atTop.comp harg).add tendsto_const_nhds).div_const 2
  have hval : ((1 + 1 : ℝ) / 2) = 1 := by norm_num
  rwa [hval] at hlim

/-! ### Support modulation function `f(x, y) = x / (y + 1)` -/

/-- The dimensionless support modulation function `f(x, y) = x / (y + 1)` multiplying combat
lethality in Model I, where `x` is the supporting population and `y` is the detracting population.
-/
noncomputable def supportModulation (x y : ℝ) : ℝ := x / (y + 1)

theorem supportModulation_def (x y : ℝ) : supportModulation x y = x / (y + 1) := rfl

@[simp, grind =]
theorem supportModulation_apply (x y : ℝ) : supportModulation x y = x / (y + 1) := rfl

/-- At zero supporting population `x = 0`, `supportModulation 0 y = 0`. -/
@[grind =]
theorem supportModulation_zero_left (y : ℝ) : supportModulation 0 y = 0 := by
  rw [supportModulation_def, zero_div]

/-- The support modulation function is nonnegative when `x ≥ 0` and `y > -1`. -/
theorem supportModulation_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : -1 < y) :
    0 ≤ supportModulation x y := div_nonneg hx (by linarith)

/-- The support modulation function is strictly positive when `x > 0` and `y > -1`. -/
theorem supportModulation_pos {x y : ℝ} (hx : 0 < x) (hy : -1 < y) :
    0 < supportModulation x y := div_pos hx (by linarith)

/-- Increasing the supporting population `x` increases `supportModulation x y` for `y > -1`. -/
theorem supportModulation_mono_left {x₁ x₂ y : ℝ} (hx : x₁ ≤ x₂) (hy : -1 < y) :
    supportModulation x₁ y ≤ supportModulation x₂ y :=
  div_le_div_of_nonneg_right hx (by linarith)

/-- Increasing the detracting population `y` decreases `supportModulation x y` for `x ≥ 0` and
`-1 < y₁ ≤ y₂`. -/
theorem supportModulation_anti_right {x y₁ y₂ : ℝ} (hx : 0 ≤ x) (hy₁ : -1 < y₁)
    (hy : y₁ ≤ y₂) : supportModulation x y₂ ≤ supportModulation x y₁ :=
  div_le_div_of_nonneg_left hx (by linarith) (by linarith)

/-- The uncurried support modulation map is `C^∞` at every point `(x, y)` with `y ≠ -1`. -/
theorem contDiffAt_supportModulation {p : ℝ × ℝ} (hp : p.2 ≠ -1) :
    ContDiffAt ℝ ⊤ (fun q : ℝ × ℝ ↦ supportModulation q.1 q.2) p :=
  contDiffAt_fst.div (contDiffAt_snd.add contDiffAt_const) fun h ↦ hp (by linarith)

/-! ### Shared coordinate helpers and forward ODE uniqueness on open sets -/

/-- The 5D state vector `(B, R, g, γ, Γ)` in `EuclideanSpace ℝ (Fin 5)`. -/
def stateVec (B R g γ Γ : ℝ) : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 ![B, R, g, γ, Γ]

theorem stateVec_def (B R g γ Γ : ℝ) :
    stateVec B R g γ Γ = WithLp.toLp 2 ![B, R, g, γ, Γ] := rfl

@[simp, grind =] theorem stateVec_apply_zero (B R g γ Γ : ℝ) : stateVec B R g γ Γ 0 = B := rfl
@[simp, grind =] theorem stateVec_apply_one (B R g γ Γ : ℝ) : stateVec B R g γ Γ 1 = R := rfl
@[simp, grind =] theorem stateVec_apply_two (B R g γ Γ : ℝ) : stateVec B R g γ Γ 2 = g := rfl
@[simp, grind =] theorem stateVec_apply_three (B R g γ Γ : ℝ) : stateVec B R g γ Γ 3 = γ := rfl
@[simp, grind =] theorem stateVec_apply_four (B R g γ Γ : ℝ) : stateVec B R g γ Γ 4 = Γ := rfl

/-- The involution swapping Blue and Red states `(B, R, g, γ, Γ) ↦ (R, B, γ, g, Γ)`. -/
def swapBR (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  stateVec (x 1) (x 0) (x 3) (x 2) (x 4)

theorem swapBR_def (x : EuclideanSpace ℝ (Fin 5)) :
    swapBR x = stateVec (x 1) (x 0) (x 3) (x 2) (x 4) := rfl

@[simp]
theorem swapBR_stateVec (B R g γ Γ : ℝ) :
    swapBR (stateVec B R g γ Γ) = stateVec R B γ g Γ := rfl

@[simp]
theorem swapBR_swapBR (x : EuclideanSpace ℝ (Fin 5)) : swapBR (swapBR x) = x := by
  ext i; fin_cases i <;> rfl

private theorem hasDerivWithinAt_stateVec {S : Set ℝ} {t : ℝ}
    {B R g γ Γ : ℝ → ℝ} {B' R' g' γ' Γ' : ℝ}
    (hB : HasDerivWithinAt B B' S t) (hR : HasDerivWithinAt R R' S t)
    (hg : HasDerivWithinAt g g' S t) (hγ : HasDerivWithinAt γ γ' S t)
    (hΓ : HasDerivWithinAt Γ Γ' S t) :
    HasDerivWithinAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
      (stateVec B' R' g' γ' Γ') S t := by
  have hpi : HasDerivWithinAt (fun s ↦ ![B s, R s, g s, γ s, Γ s])
      ![B', R', g', γ', Γ'] S t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i <;> assumption
  exact (EuclideanSpace.equiv (Fin 5) ℝ).symm.hasFDerivAt.comp_hasDerivWithinAt t hpi

private theorem hasDerivWithinAt_of_stateVec {S : Set ℝ} {t : ℝ} {B R g γ Γ : ℝ → ℝ}
    {B' R' g' γ' Γ' : ℝ}
    (h : HasDerivWithinAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
      (stateVec B' R' g' γ' Γ') S t) :
    HasDerivWithinAt B B' S t ∧ HasDerivWithinAt R R' S t ∧ HasDerivWithinAt g g' S t ∧
      HasDerivWithinAt γ γ' S t ∧ HasDerivWithinAt Γ Γ' S t := by
  have hpi : HasDerivWithinAt (fun s ↦ ![B s, R s, g s, γ s, Γ s]) ![B', R', g', γ', Γ'] S t :=
    (EuclideanSpace.equiv (Fin 5) ℝ).hasFDerivAt.comp_hasDerivWithinAt t h
  rw [hasDerivWithinAt_pi] at hpi
  exact ⟨hpi 0, hpi 1, hpi 2, hpi 3, hpi 4⟩

private theorem hasDerivAt_stateVec {t : ℝ} {B R g γ Γ : ℝ → ℝ} {B' R' g' γ' Γ' : ℝ}
    (hB : HasDerivAt B B' t) (hR : HasDerivAt R R' t) (hg : HasDerivAt g g' t)
    (hγ : HasDerivAt γ γ' t) (hΓ : HasDerivAt Γ Γ' t) :
    HasDerivAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
      (stateVec B' R' g' γ' Γ') t := by
  rw [← hasDerivWithinAt_univ] at hB hR hg hγ hΓ ⊢
  exact hasDerivWithinAt_stateVec hB hR hg hγ hΓ

private theorem hasDerivAt_of_stateVec {t : ℝ} {B R g γ Γ : ℝ → ℝ} {B' R' g' γ' Γ' : ℝ}
    (h : HasDerivAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
      (stateVec B' R' g' γ' Γ') t) :
    HasDerivAt B B' t ∧ HasDerivAt R R' t ∧ HasDerivAt g g' t ∧
      HasDerivAt γ γ' t ∧ HasDerivAt Γ Γ' t := by
  have hpi : HasDerivAt (fun s ↦ ![B s, R s, g s, γ s, Γ s]) ![B', R', g', γ', Γ'] t :=
    (EuclideanSpace.equiv (Fin 5) ℝ).hasFDerivAt.comp_hasDerivAt t h
  rw [hasDerivAt_pi] at hpi
  exact ⟨hpi 0, hpi 1, hpi 2, hpi 3, hpi 4⟩

private theorem symm_eq_of_swapBR {U : Set (EuclideanSpace ℝ (Fin 5))} (hU : IsOpen U)
    {v : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5)} (hv : ContDiffOn ℝ 1 v U)
    (hswapU : ∀ x ∈ U, swapBR x ∈ U) (hswapV : ∀ x, v (swapBR x) = swapBR (v x))
    {B R g γ Γ : ℝ → ℝ}
    (hdom : ∀ t ∈ Ici (0 : ℝ), stateVec (B t) (R t) (g t) (γ t) (Γ t) ∈ U)
    (hsol : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt B (v (stateVec (B t) (R t) (g t) (γ t) (Γ t)) 0) (Ici 0) t ∧
      HasDerivWithinAt R (v (stateVec (B t) (R t) (g t) (γ t) (Γ t)) 1) (Ici 0) t ∧
      HasDerivWithinAt g (v (stateVec (B t) (R t) (g t) (γ t) (Γ t)) 2) (Ici 0) t ∧
      HasDerivWithinAt γ (v (stateVec (B t) (R t) (g t) (γ t) (Γ t)) 3) (Ici 0) t ∧
      HasDerivWithinAt Γ (v (stateVec (B t) (R t) (g t) (γ t) (Γ t)) 4) (Ici 0) t)
    (hBR0 : B 0 = R 0) (hgγ0 : g 0 = γ 0) :
    ∀ t ≥ (0 : ℝ), B t = R t ∧ g t = γ t := by
  let γ₁ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ stateVec (B t) (R t) (g t) (γ t) (Γ t)
  let γ₂ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ swapBR (γ₁ t)
  have hγ₁ : ∀ t ∈ Ici (0 : ℝ), γ₁ t ∈ U ∧ HasDerivWithinAt γ₁ (v (γ₁ t)) (Ici 0) t := by
    intro t ht
    rcases hsol t ht with ⟨hB, hR, hg, hγ, hΓ⟩
    have hv_eq : stateVec (v (γ₁ t) 0) (v (γ₁ t) 1) (v (γ₁ t) 2) (v (γ₁ t) 3) (v (γ₁ t) 4) =
        v (γ₁ t) := by ext i; fin_cases i <;> rfl
    exact ⟨hdom t ht, hv_eq ▸ hasDerivWithinAt_stateVec hB hR hg hγ hΓ⟩
  have hγ₂ : ∀ t ∈ Ici (0 : ℝ), γ₂ t ∈ U ∧ HasDerivWithinAt γ₂ (v (γ₂ t)) (Ici 0) t := by
    intro t ht
    rcases hsol t ht with ⟨hB, hR, hg, hγ, hΓ⟩
    have hd : HasDerivWithinAt γ₂ (swapBR (v (γ₁ t))) (Ici 0) t :=
      hasDerivWithinAt_stateVec hR hB hγ hg hΓ
    rw [← hswapV (γ₁ t)] at hd
    exact ⟨hswapU (γ₁ t) (hdom t ht), hd⟩
  have h0 : γ₁ 0 = γ₂ 0 := by
    ext i; fin_cases i
    · exact hBR0
    · exact hBR0.symm
    · exact hgγ0
    · exact hgγ0.symm
    · rfl
  have heq : EqOn γ₁ γ₂ (Ici 0) := ODE.eqOn_Ici_of_contDiffOn_open hU hv hγ₁ hγ₂ h0
  intro t ht
  have hpt := heq ht
  exact ⟨congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 0) hpt,
    congrArg (fun w : EuclideanSpace ℝ (Fin 5) ↦ w 2) hpt⟩

/-! ### Model I: Green supporters -/

/-- Rate of change of Blue force `B` in Model I: `Ḃ = -kLR * f(g, γ) * R * Θ_α(B)`. -/
noncomputable def supporterBDot (kLR α B R g γ : ℝ) : ℝ :=
  -kLR * supportModulation g γ * R * smoothHeaviside α B

theorem supporterBDot_def (kLR α B R g γ : ℝ) :
    supporterBDot kLR α B R g γ = -kLR * supportModulation g γ * R * smoothHeaviside α B := rfl

/-- Because `Θ_α(0) > 0`, `Ḃ` at `B = 0` is strictly negative whenever `kLR, g, R > 0` and
`γ > -1` (unlike a discontinuous indicator that vanishes at `B = 0`). -/
theorem supporterBDot_at_zero_neg {kLR α R g γ : ℝ} (hkLR : 0 < kLR) (hg : 0 < g)
    (hγ : -1 < γ) (hR : 0 < R) : supporterBDot kLR α 0 R g γ < 0 := by
  rw [supporterBDot_def]
  have hf := supportModulation_pos hg hγ
  have hθ : 0 < smoothHeaviside α 0 := smoothHeaviside_zero_pos
  have hprod : 0 < kLR * supportModulation g γ * R * smoothHeaviside α 0 := by positivity
  linarith

/-- Rate of change of Red force `R` in Model I: `Ṙ = -kLB * f(γ, g) * B * Θ_α(R)`. -/
noncomputable def supporterRDot (kLB α B R g γ : ℝ) : ℝ :=
  -kLB * supportModulation γ g * B * smoothHeaviside α R

theorem supporterRDot_def (kLB α B R g γ : ℝ) :
    supporterRDot kLB α B R g γ = -kLB * supportModulation γ g * B * smoothHeaviside α R := rfl

/-- Rate of change of Red supporters `g` in Model I:
`ġ = g * Γ * R * (1 - (R / kCR) * Θ_α(g))`. -/
noncomputable def supportergDot (kCR α R g Γ : ℝ) : ℝ :=
  g * Γ * R * (1 - R / kCR * smoothHeaviside α g)

theorem supportergDot_def (kCR α R g Γ : ℝ) :
    supportergDot kCR α R g Γ = g * Γ * R * (1 - R / kCR * smoothHeaviside α g) := rfl

/-- Rate of change of Blue supporters `γ` in Model I:
`γ̇ = γ * Γ * B * (1 - (B / kCB) * Θ_α(γ))`. -/
noncomputable def supporterGammaSmallDot (kCB α B γ Γ : ℝ) : ℝ :=
  γ * Γ * B * (1 - B / kCB * smoothHeaviside α γ)

theorem supporterGammaSmallDot_def (kCB α B γ Γ : ℝ) :
    supporterGammaSmallDot kCB α B γ Γ =
      γ * Γ * B * (1 - B / kCB * smoothHeaviside α γ) := rfl

/-- Rate of change of neutral population `Γ` in Model I: `Γ̇ = -ġ - γ̇`. -/
noncomputable def supporterGammaDot (kCR kCB α B R g γ Γ : ℝ) : ℝ :=
  -supportergDot kCR α R g Γ - supporterGammaSmallDot kCB α B γ Γ

theorem supporterGammaDot_def (kCR kCB α B R g γ Γ : ℝ) :
    supporterGammaDot kCR kCB α B R g γ Γ =
      -supportergDot kCR α R g Γ - supporterGammaSmallDot kCB α B γ Γ := rfl

/-- Five-dimensional vector field of Model I (Green supporters) on `EuclideanSpace ℝ (Fin 5)`
with coordinates `(0 : B, 1 : R, 2 : g, 3 : γ, 4 : Γ)`. -/
noncomputable def supporterField (kLR kLB kCR kCB α : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  stateVec
    (supporterBDot kLR α (x 0) (x 1) (x 2) (x 3))
    (supporterRDot kLB α (x 0) (x 1) (x 2) (x 3))
    (supportergDot kCR α (x 1) (x 2) (x 4))
    (supporterGammaSmallDot kCB α (x 0) (x 3) (x 4))
    (supporterGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4))

theorem supporterField_def (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x =
      stateVec
        (supporterBDot kLR α (x 0) (x 1) (x 2) (x 3))
        (supporterRDot kLB α (x 0) (x 1) (x 2) (x 3))
        (supportergDot kCR α (x 1) (x 2) (x 4))
        (supporterGammaSmallDot kCB α (x 0) (x 3) (x 4))
        (supporterGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4)) := rfl

@[simp, grind =]
theorem supporterField_apply_zero (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x 0 = supporterBDot kLR α (x 0) (x 1) (x 2) (x 3) := rfl

@[simp, grind =]
theorem supporterField_apply_one (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x 1 = supporterRDot kLB α (x 0) (x 1) (x 2) (x 3) := rfl

@[simp, grind =]
theorem supporterField_apply_two (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x 2 = supportergDot kCR α (x 1) (x 2) (x 4) := rfl

@[simp, grind =]
theorem supporterField_apply_three (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x 3 =
      supporterGammaSmallDot kCB α (x 0) (x 3) (x 4) := rfl

@[simp, grind =]
theorem supporterField_apply_four (kLR kLB kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α x 4 =
      supporterGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4) := rfl

/-- Open domain `{x | -1 < x 2 ∧ -1 < x 3}` on which the denominators `g + 1` and `γ + 1` of
Model I are strictly positive. -/
def supporterDomain : Set (EuclideanSpace ℝ (Fin 5)) := {x | -1 < x 2 ∧ -1 < x 3}

theorem supporterDomain_def :
    supporterDomain = {x : EuclideanSpace ℝ (Fin 5) | -1 < x 2 ∧ -1 < x 3} := rfl

@[simp, grind =]
theorem mem_supporterDomain_iff (x : EuclideanSpace ℝ (Fin 5)) :
    x ∈ supporterDomain ↔ -1 < x 2 ∧ -1 < x 3 := Iff.rfl

/-- `supporterDomain` is open in `EuclideanSpace ℝ (Fin 5)`. -/
theorem isOpen_supporterDomain : IsOpen supporterDomain :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (2 : Fin 5))).inter
    (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (3 : Fin 5)))

/-- Solution predicate for Model I (Green supporters) on a time set `S ⊆ ℝ`. -/
def IsSupporterSolOn (kLR kLB kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) S t ∧
    HasDerivWithinAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) S t ∧
    HasDerivWithinAt g (supportergDot kCR α (R t) (g t) (Γ t)) S t ∧
    HasDerivWithinAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) S t ∧
    HasDerivWithinAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t

theorem isSupporterSolOn_def (kLR kLB kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S,
        HasDerivWithinAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) S t ∧
        HasDerivWithinAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) S t ∧
        HasDerivWithinAt g (supportergDot kCR α (R t) (g t) (Γ t)) S t ∧
        HasDerivWithinAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) S t ∧
        HasDerivWithinAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t :=
  Iff.rfl

@[simp, grind =]
theorem isSupporterSolOn_iff (kLR kLB kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S,
        HasDerivWithinAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) S t ∧
        HasDerivWithinAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) S t ∧
        HasDerivWithinAt g (supportergDot kCR α (R t) (g t) (Γ t)) S t ∧
        HasDerivWithinAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) S t ∧
        HasDerivWithinAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t :=
  Iff.rfl

/-- Global solution predicate for Model I (Green supporters) on all of `ℝ`. -/
def IsSupporterSol (kLR kLB kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) t ∧
    HasDerivAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) t ∧
    HasDerivAt g (supportergDot kCR α (R t) (g t) (Γ t)) t ∧
    HasDerivAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) t ∧
    HasDerivAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t

theorem isSupporterSol_def (kLR kLB kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsSupporterSol kLR kLB kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ,
        HasDerivAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) t ∧
        HasDerivAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) t ∧
        HasDerivAt g (supportergDot kCR α (R t) (g t) (Γ t)) t ∧
        HasDerivAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) t ∧
        HasDerivAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t := Iff.rfl

@[simp, grind =]
theorem isSupporterSol_iff (kLR kLB kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsSupporterSol kLR kLB kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ,
        HasDerivAt B (supporterBDot kLR α (B t) (R t) (g t) (γ t)) t ∧
        HasDerivAt R (supporterRDot kLB α (B t) (R t) (g t) (γ t)) t ∧
        HasDerivAt g (supportergDot kCR α (R t) (g t) (Γ t)) t ∧
        HasDerivAt γ (supporterGammaSmallDot kCB α (B t) (γ t) (Γ t)) t ∧
        HasDerivAt Γ (supporterGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t := Iff.rfl

/-- A global Model I solution restricts to a solution on any time set `S`. -/
theorem IsSupporterSol.isSupporterSolOn {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSol kLR kLB kCR kCB α B R g γ Γ) (S : Set ℝ) :
    IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ := fun t _ ↦
  let ⟨hB, hR, hg, hγ, hΓ⟩ := h t
  ⟨hB.hasDerivWithinAt, hR.hasDerivWithinAt, hg.hasDerivWithinAt, hγ.hasDerivWithinAt,
    hΓ.hasDerivWithinAt⟩

/-- Equivalence between `IsSupporterSolOn` and solving `supporterField` within `S` in
`EuclideanSpace ℝ (Fin 5)`. -/
theorem isSupporterSolOn_iff_hasDerivWithinAt_stateVec {kLR kLB kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} :
    IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S, HasDerivWithinAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
        (supporterField kLR kLB kCR kCB α (stateVec (B t) (R t) (g t) (γ t) (Γ t))) S t :=
  ⟨fun h t ht ↦ let ⟨hB, hR, hg, hγ, hΓ⟩ := h t ht; hasDerivWithinAt_stateVec hB hR hg hγ hΓ,
   fun h t ht ↦ hasDerivWithinAt_of_stateVec (h t ht)⟩

/-- Equivalence between `IsSupporterSol` and solving `supporterField` in
`EuclideanSpace ℝ (Fin 5)`. -/
theorem isSupporterSol_iff_hasDerivAt_stateVec {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ} :
    IsSupporterSol kLR kLB kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
        (supporterField kLR kLB kCR kCB α (stateVec (B t) (R t) (g t) (γ t) (Γ t))) t :=
  ⟨fun h t ↦ let ⟨hB, hR, hg, hγ, hΓ⟩ := h t; hasDerivAt_stateVec hB hR hg hγ hΓ,
   fun h t ↦ hasDerivAt_of_stateVec (h t)⟩

/-- Algebraic conservation of total Green population rate in Model I: `ġ + γ̇ + Γ̇ = 0`. -/
theorem supporter_totalGreen_dot_eq_zero (kCR kCB α B R g γ Γ : ℝ) :
    supportergDot kCR α R g Γ + supporterGammaSmallDot kCB α B γ Γ +
      supporterGammaDot kCR kCB α B R g γ Γ = 0 := by
  rw [supporterGammaDot_def]; ring

/-- Along any Model I solution on `S`, `g + γ + Γ` has derivative `0` within `S`. -/
theorem IsSupporterSolOn.hasDerivWithinAt_totalGreen {kLR kLB kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ)
    {t : ℝ} (ht : t ∈ S) : HasDerivWithinAt (fun s ↦ g s + γ s + Γ s) 0 S t := by
  rcases h t ht with ⟨_, _, hg, hγ, hΓ⟩
  convert (hg.add hγ).add hΓ using 1
  exact (supporter_totalGreen_dot_eq_zero kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)).symm

/-- Along any Model I solution on a convex time set `S`, `g + γ + Γ` is conserved. -/
theorem IsSupporterSolOn.totalGreen_const_of_convex {kLR kLB kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ)
    (hS : Convex ℝ S) {t t₀ : ℝ} (ht : t ∈ S) (ht₀ : t₀ ∈ S) :
    g t + γ t + Γ t = g t₀ + γ t₀ + Γ t₀ := by
  have hnorm : ‖(g t + γ t + Γ t) - (g t₀ + γ t₀ + Γ t₀)‖ ≤ 0 * ‖t - t₀‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s ↦ g s + γ s + Γ s) (f' := fun _ ↦ (0 : ℝ))
      (fun s hs ↦ h.hasDerivWithinAt_totalGreen hs) (fun _ _ ↦ by simp) hS ht₀ ht
  rwa [zero_mul, norm_le_zero_iff, sub_eq_zero] at hnorm

/-- Along any global Model I solution, total Green population `g + γ + Γ` is constant. -/
theorem IsSupporterSol.totalGreen_const {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSol kLR kLB kCR kCB α B R g γ Γ) (t : ℝ) :
    g t + γ t + Γ t = g 0 + γ 0 + Γ 0 :=
  (h.isSupporterSolOn univ).totalGreen_const_of_convex convex_univ (mem_univ t) (mem_univ 0)

/-- In Model I, `Ḃ ≤ 0` whenever `kLR ≥ 0`, `g ≥ 0`, `γ > -1`, and `R ≥ 0`. -/
theorem supporterBDot_nonpos {kLR α B R g γ : ℝ} (hkLR : 0 ≤ kLR) (hg : 0 ≤ g)
    (hγ : -1 < γ) (hR : 0 ≤ R) : supporterBDot kLR α B R g γ ≤ 0 := by
  rw [supporterBDot_def]
  have hf := supportModulation_nonneg hg hγ
  have hθ := smoothHeaviside_nonneg α B
  have hprod : 0 ≤ kLR * supportModulation g γ * R * smoothHeaviside α B := by positivity
  linarith

/-- In Model I, `Ṙ ≤ 0` whenever `kLB ≥ 0`, `γ ≥ 0`, `g > -1`, and `B ≥ 0`. -/
theorem supporterRDot_nonpos {kLB α B R g γ : ℝ} (hkLB : 0 ≤ kLB) (hγ : 0 ≤ γ)
    (hg : -1 < g) (hB : 0 ≤ B) : supporterRDot kLB α B R g γ ≤ 0 := by
  rw [supporterRDot_def]
  have hf := supportModulation_nonneg hγ hg
  have hθ := smoothHeaviside_nonneg α R
  have hprod : 0 ≤ kLB * supportModulation γ g * B * smoothHeaviside α R := by positivity
  linarith

/-- Along a Model I solution on a convex set `S` with `R, g ≥ 0` and `γ > -1`, `B` is antitone. -/
theorem IsSupporterSolOn.antitoneOn_B {kLR kLB kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ)
    (hS : Convex ℝ S) (hkLR : 0 ≤ kLR)
    (hnonneg : ∀ t ∈ S, 0 ≤ R t ∧ 0 ≤ g t ∧ -1 < γ t) : AntitoneOn B S := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS
    (fun t ht ↦ (h t ht).1.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).1.mono interior_subset) fun t ht ↦ ?_
  rcases hnonneg t (interior_subset ht) with ⟨hR, hg, hγ⟩
  exact supporterBDot_nonpos hkLR hg hγ hR

/-- Along a Model I solution on a convex set `S` with `B, γ ≥ 0` and `g > -1`, `R` is antitone. -/
theorem IsSupporterSolOn.antitoneOn_R {kLR kLB kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsSupporterSolOn kLR kLB kCR kCB α S B R g γ Γ)
    (hS : Convex ℝ S) (hkLB : 0 ≤ kLB)
    (hnonneg : ∀ t ∈ S, 0 ≤ B t ∧ 0 ≤ γ t ∧ -1 < g t) : AntitoneOn R S := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS
    (fun t ht ↦ (h t ht).2.1.continuousWithinAt)
    (fun t ht ↦ (h t (interior_subset ht)).2.1.mono interior_subset) fun t ht ↦ ?_
  rcases hnonneg t (interior_subset ht) with ⟨hB, hγ, hg⟩
  exact supporterRDot_nonpos hkLB hγ hg hB

/-- Carrying-capacity rescission criterion for Red supporters `g` in Model I:
when `g, Γ, R, kCR > 0`, `ġ < 0` iff `kCR < R * Θ_α(g)`. -/
theorem supportergDot_neg_iff {kCR α R g Γ : ℝ}
    (hg : 0 < g) (hΓ : 0 < Γ) (hR : 0 < R) (hkCR : 0 < kCR) :
    supportergDot kCR α R g Γ < 0 ↔ kCR < R * smoothHeaviside α g := by
  rw [supportergDot_def, mul_neg_iff]
  have hpre : 0 < g * Γ * R := by positivity
  constructor
  · rintro (⟨_, hfac⟩ | ⟨hneg, _⟩)
    · have h1 : 1 < R / kCR * smoothHeaviside α g := by linarith
      rwa [div_mul_eq_mul_div, one_lt_div hkCR] at h1
    · linarith
  · intro hlt
    refine Or.inl ⟨hpre, ?_⟩
    have h1 : 1 < R * smoothHeaviside α g / kCR := (one_lt_div hkCR).2 hlt
    rw [← div_mul_eq_mul_div] at h1; linarith

/-- Carrying-capacity growth criterion for Red supporters `g` in Model I:
when `g, Γ, R, kCR > 0`, `0 < ġ` iff `R * Θ_α(g) < kCR`. -/
theorem supportergDot_pos_iff {kCR α R g Γ : ℝ}
    (hg : 0 < g) (hΓ : 0 < Γ) (hR : 0 < R) (hkCR : 0 < kCR) :
    0 < supportergDot kCR α R g Γ ↔ R * smoothHeaviside α g < kCR := by
  rw [supportergDot_def, mul_pos_iff]
  have hpre : 0 < g * Γ * R := by positivity
  constructor
  · rintro (⟨_, hfac⟩ | ⟨hneg, _⟩)
    · have h1 : R / kCR * smoothHeaviside α g < 1 := by linarith
      rwa [div_mul_eq_mul_div, div_lt_one hkCR] at h1
    · linarith
  · intro hlt
    refine Or.inl ⟨hpre, ?_⟩
    have h1 : R * smoothHeaviside α g / kCR < 1 := (div_lt_one hkCR).2 hlt
    rw [← div_mul_eq_mul_div] at h1; linarith

/-- If Red force `R ≤ kCR` (with `g, Γ, R > 0`), then Red supporters `g` strictly increase. -/
theorem supportergDot_pos_of_le_carryingCapacity {kCR α R g Γ : ℝ}
    (hg : 0 < g) (hΓ : 0 < Γ) (hR : 0 < R) (hRk : R ≤ kCR) :
    0 < supportergDot kCR α R g Γ := by
  rw [supportergDot_pos_iff hg hΓ hR (lt_of_lt_of_le hR hRk)]
  calc R * smoothHeaviside α g < R * 1 :=
        mul_lt_mul_of_pos_left (smoothHeaviside_lt_one α g) hR
    _ = R := mul_one R
    _ ≤ kCR := hRk

/-- Carrying-capacity rescission criterion for Blue supporters `γ` in Model I:
when `γ, Γ, B, kCB > 0`, `γ̇ < 0` iff `kCB < B * Θ_α(γ)`. -/
theorem supporterGammaSmallDot_neg_iff {kCB α B γ Γ : ℝ}
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hB : 0 < B) (hkCB : 0 < kCB) :
    supporterGammaSmallDot kCB α B γ Γ < 0 ↔ kCB < B * smoothHeaviside α γ :=
  supportergDot_neg_iff hγ hΓ hB hkCB

/-- Carrying-capacity growth criterion for Blue supporters `γ` in Model I:
when `γ, Γ, B, kCB > 0`, `0 < γ̇` iff `B * Θ_α(γ) < kCB`. -/
theorem supporterGammaSmallDot_pos_iff {kCB α B γ Γ : ℝ}
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hB : 0 < B) (hkCB : 0 < kCB) :
    0 < supporterGammaSmallDot kCB α B γ Γ ↔ B * smoothHeaviside α γ < kCB :=
  supportergDot_pos_iff hγ hΓ hB hkCB

/-- If Blue force `B ≤ kCB` (with `γ, Γ, B > 0`), then Blue supporters `γ` strictly increase. -/
theorem supporterGammaSmallDot_pos_of_le_carryingCapacity {kCB α B γ Γ : ℝ}
    (hγ : 0 < γ) (hΓ : 0 < Γ) (hB : 0 < B) (hBk : B ≤ kCB) :
    0 < supporterGammaSmallDot kCB α B γ Γ :=
  supportergDot_pos_of_le_carryingCapacity hγ hΓ hB hBk

/-- The Model I vector field `supporterField` is `C^∞` on `supporterDomain`. -/
theorem contDiffOn_supporterField (kLR kLB kCR kCB α : ℝ) :
    ContDiffOn ℝ ⊤ (supporterField kLR kLB kCR kCB α) supporterDomain := by
  rw [contDiffOn_piLp]
  have hcoord (i : Fin 5) :
      ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) supporterDomain :=
    contDiffOn_piLp_apply 2
  have hθ (i : Fin 5) :
      ContDiffOn ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ smoothHeaviside α (x i))
        supporterDomain :=
    (contDiff_smoothHeaviside α).contDiffOn.comp (hcoord i) (mapsTo_univ _ _)
  have hg : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ supportergDot kCR α (x 1) (x 2) (x 4))
      supporterDomain :=
    (((hcoord 2).mul (hcoord 4)).mul (hcoord 1)).mul
      (contDiffOn_const.sub (((hcoord 1).div_const kCR).mul (hθ 2)))
  have hγ : ContDiffOn ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ supporterGammaSmallDot kCB α (x 0) (x 3) (x 4))
      supporterDomain :=
    (((hcoord 3).mul (hcoord 4)).mul (hcoord 0)).mul
      (contDiffOn_const.sub (((hcoord 0).div_const kCB).mul (hθ 3)))
  intro i
  fin_cases i
  · exact ((contDiffOn_const.mul ((hcoord 2).div ((hcoord 3).add contDiffOn_const)
      fun x hx ↦ by linarith [hx.2])).mul (hcoord 1)).mul (hθ 0)
  · exact ((contDiffOn_const.mul ((hcoord 3).div ((hcoord 2).add contDiffOn_const)
      fun x hx ↦ by linarith [hx.1])).mul (hcoord 0)).mul (hθ 1)
  · exact hg
  · exact hγ
  · exact hg.neg.sub hγ

/-- Local smooth flow existence for Model I around every initial state `a ∈ supporterDomain`. -/
theorem exists_localFlow_supporterField (kLR kLB kCR kCB α : ℝ)
    {a : EuclideanSpace ℝ (Fin 5)} (ha : a ∈ supporterDomain) :
    ∃ Φ : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffAt ℝ (↑(⊤ : ℕ∞) + 1)
        (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ Φ p.1 p.2) (a, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∀ᶠ p in 𝓝 ((a, 0) : EuclideanSpace ℝ (Fin 5) × ℝ),
        HasDerivAt (Φ p.1) (supporterField kLR kLB kCR kCB α (Φ p.1 p.2)) p.2 :=
  ODE.exists_contDiffAt_localFlow (n := ⊤) (supporterField kLR kLB kCR kCB α)
    ((contDiffOn_supporterField kLR kLB kCR kCB α).of_le le_top)
    (isOpen_supporterDomain.mem_nhds ha)

/-- Swapping `(B ↔ R, g ↔ γ)` commutes with `supporterField` when `kLR = kLB` and `kCR = kCB`. -/
theorem supporterField_swap_symm {kLR kLB kCR kCB α : ℝ}
    (hkL : kLR = kLB) (hkC : kCR = kCB) (x : EuclideanSpace ℝ (Fin 5)) :
    supporterField kLR kLB kCR kCB α (swapBR x) =
      swapBR (supporterField kLR kLB kCR kCB α x) := by
  subst hkL hkC
  ext i
  fin_cases i
  · change supporterBDot kLR α (x 1) (x 0) (x 3) (x 2) =
      supporterRDot kLR α (x 0) (x 1) (x 2) (x 3)
    rw [supporterBDot_def, supporterRDot_def]
  · change supporterRDot kLR α (x 1) (x 0) (x 3) (x 2) =
      supporterBDot kLR α (x 0) (x 1) (x 2) (x 3)
    rw [supporterRDot_def, supporterBDot_def]
  · change supportergDot kCR α (x 0) (x 3) (x 4) =
      supporterGammaSmallDot kCR α (x 0) (x 3) (x 4)
    rw [supportergDot_def, supporterGammaSmallDot_def]
  · change supporterGammaSmallDot kCR α (x 1) (x 2) (x 4) =
      supportergDot kCR α (x 1) (x 2) (x 4)
    rw [supporterGammaSmallDot_def, supportergDot_def]
  · change supporterGammaDot kCR kCR α (x 1) (x 0) (x 3) (x 2) (x 4) =
      supporterGammaDot kCR kCR α (x 0) (x 1) (x 2) (x 3) (x 4)
    rw [supporterGammaDot_def, supporterGammaDot_def, supportergDot_def, supportergDot_def,
      supporterGammaSmallDot_def, supporterGammaSmallDot_def]
    ring

/-- Symmetric diagonal invariance for Model I: when `kLR = kLB`, `kCR = kCB`, and a solution on
`[0, ∞)` stays in `supporterDomain` with `B 0 = R 0` and `g 0 = γ 0`, then `B t = R t` and
`g t = γ t` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.symm_eq_of_eq_zero {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ)
    (hdom : ∀ t ∈ Ici (0 : ℝ), stateVec (B t) (R t) (g t) (γ t) (Γ t) ∈ supporterDomain)
    (hkL : kLR = kLB) (hkC : kCR = kCB) (hBR0 : B 0 = R 0) (hgγ0 : g 0 = γ 0) :
    ∀ t ≥ (0 : ℝ), B t = R t ∧ g t = γ t :=
  symm_eq_of_swapBR isOpen_supporterDomain
    ((contDiffOn_supporterField kLR kLB kCR kCB α).of_le le_top)
    (fun _ hx ↦ ⟨hx.2, hx.1⟩) (supporterField_swap_symm hkL hkC) hdom h hBR0 hgγ0

/-- Multiplicative positivity barrier on `[0, t]`: `y 0 > 0` and `y' = c * y` on `[0, t]` imply
`y t > 0`. -/
private lemma pos_of_hasDerivWithinAt_mul_Icc {y c : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hc : ContinuousOn c (Icc 0 t))
    (hyd : ∀ s ∈ Icc 0 t, HasDerivWithinAt y (c s * y s) (Icc 0 t) s) (hy0 : 0 < y 0) :
    0 < y t := by
  by_contra hnot
  have hyt : y t ≤ 0 := not_lt.mp hnot
  have hy_cont : ContinuousOn y (Icc 0 t) := fun s hs ↦ (hyd s hs).continuousWithinAt
  let S : Set ℝ := {s ∈ Icc 0 t | y s ≤ 0}
  have hS_closed : IsClosed S := hy_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let tstar : ℝ := sInf S
  have hmem : tstar ∈ S := hS_closed.csInf_mem ⟨t, ⟨ht, le_rfl⟩, hyt⟩ ⟨0, fun _ hs ↦ hs.1.1⟩
  have hlt0 : 0 < tstar := lt_of_le_of_ne hmem.1.1 (fun h ↦ by
    have h0 : y 0 ≤ 0 := h ▸ hmem.2
    linarith)
  have hpos_before : ∀ s ∈ Ico 0 tstar, 0 < y s := fun s hs ↦ by
    by_contra hle
    exact (not_le_of_gt hs.2)
      (csInf_le ⟨0, fun _ h ↦ h.1.1⟩ ⟨⟨hs.1, hs.2.le.trans hmem.1.2⟩, not_lt.mp hle⟩)
  obtain ⟨m, hm⟩ := (isCompact_Icc.image_of_continuousOn hc).bddBelow
  let M : ℝ := max (-m) 0
  have hcM : ∀ s ∈ Icc 0 t, 0 ≤ c s + M := fun s hs ↦ by
    have hms : m ≤ c s := hm ⟨s, hs, rfl⟩
    linarith [le_max_left (-m) 0]
  let w : ℝ → ℝ := fun s ↦ y s * Real.exp (M * s)
  have hsub : Icc 0 tstar ⊆ Icc 0 t := Icc_subset_Icc_right hmem.1.2
  have hw_mono : MonotoneOn w (Icc 0 tstar) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 tstar)
      ((hy_cont.mono hsub).mul (Continuous.continuousOn (by fun_prop)))
      (f' := fun s ↦ (c s + M) * y s * Real.exp (M * s)) ?_ ?_
    · intro s hs
      have hy_s := (hyd s (hsub (interior_subset hs))).mono (interior_subset.trans hsub)
      have hexp_s : HasDerivWithinAt (fun r ↦ Real.exp (M * r)) (M * Real.exp (M * s))
          (interior (Icc 0 tstar)) s :=
        (((hasDerivAt_id' s).const_mul M).exp.hasDerivWithinAt).congr_deriv (by ring)
      exact (hy_s.mul hexp_s).congr_deriv (by ring)
    · intro s hs
      rw [interior_Icc] at hs
      exact mul_nonneg (mul_nonneg (hcM s (hsub (Ioo_subset_Icc_self hs)))
        (hpos_before s ⟨hs.1.le, hs.2⟩).le) (Real.exp_pos _).le
  have hle : w 0 ≤ w tstar := hw_mono ⟨le_rfl, hlt0.le⟩ ⟨hlt0.le, le_rfl⟩ hlt0.le
  have hw0 : 0 < w 0 := by simpa [w] using hy0
  have hwt : w tstar ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hmem.2 (Real.exp_pos _).le
  linarith

/-- Automatic positivity propagation for Red supporters `g` in Model I:
if `g 0 > 0` along a solution on `[0, ∞)`, then `g t > 0` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.g_pos {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ) (hg0 : 0 < g 0) :
    ∀ t ∈ Ici (0 : ℝ), 0 < g t := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
  have hR_cont : ContinuousOn R (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.1.continuousWithinAt.mono hsub
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.1.continuousWithinAt.mono hsub
  have hΓ_cont : ContinuousOn Γ (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.2.2.continuousWithinAt.mono hsub
  have hc : ContinuousOn
      (fun s ↦ Γ s * R s * (1 - R s / kCR * smoothHeaviside α (g s))) (Icc 0 t) :=
    (hΓ_cont.mul hR_cont).mul (continuousOn_const.sub ((hR_cont.div_const kCR).mul
      ((continuous_smoothHeaviside α).comp_continuousOn hg_cont)))
  refine pos_of_hasDerivWithinAt_mul_Icc ht hc (fun s hs ↦ ?_) hg0
  have hds := (h s (hsub hs)).2.2.1.mono hsub
  refine hds.congr_deriv ?_
  rw [supportergDot_def]
  ring

/-- Automatic positivity propagation for Blue supporters `γ` in Model I:
if `γ 0 > 0` along a solution on `[0, ∞)`, then `γ t > 0` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.gammaSmall_pos {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ) (hγ0 : 0 < γ 0) :
    ∀ t ∈ Ici (0 : ℝ), 0 < γ t := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
  have hB_cont : ContinuousOn B (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).1.continuousWithinAt.mono hsub
  have hγ_cont : ContinuousOn γ (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.2.1.continuousWithinAt.mono hsub
  have hΓ_cont : ContinuousOn Γ (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.2.2.continuousWithinAt.mono hsub
  have hc : ContinuousOn
      (fun s ↦ Γ s * B s * (1 - B s / kCB * smoothHeaviside α (γ s))) (Icc 0 t) :=
    (hΓ_cont.mul hB_cont).mul (continuousOn_const.sub ((hB_cont.div_const kCB).mul
      ((continuous_smoothHeaviside α).comp_continuousOn hγ_cont)))
  refine pos_of_hasDerivWithinAt_mul_Icc ht hc (fun s hs ↦ ?_) hγ0
  have hds := (h s (hsub hs)).2.2.2.1.mono hsub
  refine hds.congr_deriv ?_
  rw [supporterGammaSmallDot_def]
  ring

/-- Automatic positivity propagation for neutral population `Γ` in Model I:
if `Γ 0 > 0` along a solution on `[0, ∞)`, then `Γ t > 0` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.Gamma_pos {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ) (hΓ0 : 0 < Γ 0) :
    ∀ t ∈ Ici (0 : ℝ), 0 < Γ t := by
  intro t ht
  have hsub : Icc (0 : ℝ) t ⊆ Ici 0 := Icc_subset_Ici_self
  have hB_cont : ContinuousOn B (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).1.continuousWithinAt.mono hsub
  have hR_cont : ContinuousOn R (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.1.continuousWithinAt.mono hsub
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.1.continuousWithinAt.mono hsub
  have hγ_cont : ContinuousOn γ (Icc 0 t) :=
    fun s hs ↦ (h s (hsub hs)).2.2.2.1.continuousWithinAt.mono hsub
  have hterm1 : ContinuousOn
      (fun s ↦ g s * R s * (1 - R s / kCR * smoothHeaviside α (g s))) (Icc 0 t) :=
    (hg_cont.mul hR_cont).mul (continuousOn_const.sub ((hR_cont.div_const kCR).mul
      ((continuous_smoothHeaviside α).comp_continuousOn hg_cont)))
  have hterm2 : ContinuousOn
      (fun s ↦ γ s * B s * (1 - B s / kCB * smoothHeaviside α (γ s))) (Icc 0 t) :=
    (hγ_cont.mul hB_cont).mul (continuousOn_const.sub ((hB_cont.div_const kCB).mul
      ((continuous_smoothHeaviside α).comp_continuousOn hγ_cont)))
  refine pos_of_hasDerivWithinAt_mul_Icc ht (hterm1.add hterm2).neg (fun s hs ↦ ?_) hΓ0
  have hds := (h s (hsub hs)).2.2.2.2.mono hsub
  refine hds.congr_deriv ?_
  simp only [Pi.neg_apply, Pi.add_apply]
  rw [supporterGammaDot_def, supportergDot_def, supporterGammaSmallDot_def]
  ring

/-- Any Model I solution on `[0, ∞)` starting with `g 0 > 0` and `γ 0 > 0` remains in
`supporterDomain` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.mem_supporterDomain_of_pos_zero {kLR kLB kCR kCB α : ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ)
    (hg0 : 0 < g 0) (hγ0 : 0 < γ 0) :
    ∀ t ∈ Ici (0 : ℝ), stateVec (B t) (R t) (g t) (γ t) (Γ t) ∈ supporterDomain := by
  intro t ht
  rw [mem_supporterDomain_iff, stateVec_apply_two, stateVec_apply_three]
  exact ⟨by linarith [h.g_pos hg0 t ht], by linarith [h.gammaSmall_pos hγ0 t ht]⟩

/-- Symmetric diagonal invariance for Model I from positive initial supporter sizes:
when `kLR = kLB`, `kCR = kCB`, `B 0 = R 0`, `g 0 = γ 0`, and `0 < g 0`, any solution on `[0, ∞)`
satisfies `B t = R t` and `g t = γ t` for all `t ≥ 0`. -/
theorem IsSupporterSolOn.symm_eq_of_pos_zero {kLR kLB kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsSupporterSolOn kLR kLB kCR kCB α (Ici 0) B R g γ Γ)
    (hkL : kLR = kLB) (hkC : kCR = kCB) (hBR0 : B 0 = R 0) (hgγ0 : g 0 = γ 0)
    (hg0 : 0 < g 0) :
    ∀ t ≥ (0 : ℝ), B t = R t ∧ g t = γ t :=
  h.symm_eq_of_eq_zero (h.mem_supporterDomain_of_pos_zero hg0 (hgγ0 ▸ hg0))
    hkL hkC hBR0 hgγ0

/-! ### Model II: Green contributors -/

/-- Rate of change of Blue force `B` in Model II: `Ḃ = -R * Θ_α(B) + kTB * γ * Θ_α(γ)`. -/
noncomputable def contributorBDot (kTB α B R γ : ℝ) : ℝ :=
  -R * smoothHeaviside α B + kTB * γ * smoothHeaviside α γ

theorem contributorBDot_def (kTB α B R γ : ℝ) :
    contributorBDot kTB α B R γ =
      -R * smoothHeaviside α B + kTB * γ * smoothHeaviside α γ := rfl

/-- Rate of change of Red force `R` in Model II: `Ṙ = -B * Θ_α(R) + kTR * g * Θ_α(g)`. -/
noncomputable def contributorRDot (kTR α B R g : ℝ) : ℝ :=
  -B * smoothHeaviside α R + kTR * g * smoothHeaviside α g

theorem contributorRDot_def (kTR α B R g : ℝ) :
    contributorRDot kTR α B R g =
      -B * smoothHeaviside α R + kTR * g * smoothHeaviside α g := rfl

/-- Rate of change of Red contributors `g` in Model II:
`ġ = g * Γ * R * (1 - (R / kCR) * Θ_α(g)) - kTR * g * Θ_α(g)`. -/
noncomputable def contributorgDot (kTR kCR α R g Γ : ℝ) : ℝ :=
  supportergDot kCR α R g Γ - kTR * g * smoothHeaviside α g

theorem contributorgDot_def (kTR kCR α R g Γ : ℝ) :
    contributorgDot kTR kCR α R g Γ =
      g * Γ * R * (1 - R / kCR * smoothHeaviside α g) - kTR * g * smoothHeaviside α g := rfl

/-- Rate of change of Blue contributors `γ` in Model II:
`γ̇ = γ * Γ * B * (1 - (B / kCB) * Θ_α(γ)) - kTB * γ * Θ_α(γ)`. -/
noncomputable def contributorGammaSmallDot (kTB kCB α B γ Γ : ℝ) : ℝ :=
  supporterGammaSmallDot kCB α B γ Γ - kTB * γ * smoothHeaviside α γ

theorem contributorGammaSmallDot_def (kTB kCB α B γ Γ : ℝ) :
    contributorGammaSmallDot kTB kCB α B γ Γ =
      γ * Γ * B * (1 - B / kCB * smoothHeaviside α γ) - kTB * γ * smoothHeaviside α γ := rfl

/-- Rate of change of neutral population `Γ` in Model II: same logistic exchange as Model I. -/
noncomputable def contributorGammaDot (kCR kCB α B R g γ Γ : ℝ) : ℝ :=
  supporterGammaDot kCR kCB α B R g γ Γ

theorem contributorGammaDot_def (kCR kCB α B R g γ Γ : ℝ) :
    contributorGammaDot kCR kCB α B R g γ Γ =
      -supportergDot kCR α R g Γ - supporterGammaSmallDot kCB α B γ Γ := rfl

/-- Five-dimensional vector field of Model II (Green contributors) on `EuclideanSpace ℝ (Fin 5)`
with coordinates `(0 : B, 1 : R, 2 : g, 3 : γ, 4 : Γ)`. -/
noncomputable def contributorField (kTB kTR kCR kCB α : ℝ)
    (x : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  stateVec
    (contributorBDot kTB α (x 0) (x 1) (x 3))
    (contributorRDot kTR α (x 0) (x 1) (x 2))
    (contributorgDot kTR kCR α (x 1) (x 2) (x 4))
    (contributorGammaSmallDot kTB kCB α (x 0) (x 3) (x 4))
    (contributorGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4))

theorem contributorField_def (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x =
      stateVec
        (contributorBDot kTB α (x 0) (x 1) (x 3))
        (contributorRDot kTR α (x 0) (x 1) (x 2))
        (contributorgDot kTR kCR α (x 1) (x 2) (x 4))
        (contributorGammaSmallDot kTB kCB α (x 0) (x 3) (x 4))
        (contributorGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4)) := rfl

@[simp, grind =]
theorem contributorField_apply_zero (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x 0 = contributorBDot kTB α (x 0) (x 1) (x 3) := rfl

@[simp, grind =]
theorem contributorField_apply_one (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x 1 = contributorRDot kTR α (x 0) (x 1) (x 2) := rfl

@[simp, grind =]
theorem contributorField_apply_two (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x 2 = contributorgDot kTR kCR α (x 1) (x 2) (x 4) := rfl

@[simp, grind =]
theorem contributorField_apply_three (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x 3 =
      contributorGammaSmallDot kTB kCB α (x 0) (x 3) (x 4) := rfl

@[simp, grind =]
theorem contributorField_apply_four (kTB kTR kCR kCB α : ℝ) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α x 4 =
      contributorGammaDot kCR kCB α (x 0) (x 1) (x 2) (x 3) (x 4) := rfl

/-- Solution predicate for Model II (Green contributors) on a time set `S ⊆ ℝ`. -/
def IsContributorSolOn (kTB kTR kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) : Prop :=
  ∀ t ∈ S,
    HasDerivWithinAt B (contributorBDot kTB α (B t) (R t) (γ t)) S t ∧
    HasDerivWithinAt R (contributorRDot kTR α (B t) (R t) (g t)) S t ∧
    HasDerivWithinAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) S t ∧
    HasDerivWithinAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) S t ∧
    HasDerivWithinAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t

theorem isContributorSolOn_def (kTB kTR kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S,
        HasDerivWithinAt B (contributorBDot kTB α (B t) (R t) (γ t)) S t ∧
        HasDerivWithinAt R (contributorRDot kTR α (B t) (R t) (g t)) S t ∧
        HasDerivWithinAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) S t ∧
        HasDerivWithinAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) S t ∧
        HasDerivWithinAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t :=
  Iff.rfl

@[simp, grind =]
theorem isContributorSolOn_iff (kTB kTR kCR kCB α : ℝ) (S : Set ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S,
        HasDerivWithinAt B (contributorBDot kTB α (B t) (R t) (γ t)) S t ∧
        HasDerivWithinAt R (contributorRDot kTR α (B t) (R t) (g t)) S t ∧
        HasDerivWithinAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) S t ∧
        HasDerivWithinAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) S t ∧
        HasDerivWithinAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) S t :=
  Iff.rfl

/-- Global solution predicate for Model II (Green contributors) on all of `ℝ`. -/
def IsContributorSol (kTB kTR kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt B (contributorBDot kTB α (B t) (R t) (γ t)) t ∧
    HasDerivAt R (contributorRDot kTR α (B t) (R t) (g t)) t ∧
    HasDerivAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) t ∧
    HasDerivAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) t ∧
    HasDerivAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t

theorem isContributorSol_def (kTB kTR kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsContributorSol kTB kTR kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ,
        HasDerivAt B (contributorBDot kTB α (B t) (R t) (γ t)) t ∧
        HasDerivAt R (contributorRDot kTR α (B t) (R t) (g t)) t ∧
        HasDerivAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) t ∧
        HasDerivAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) t ∧
        HasDerivAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t := Iff.rfl

@[simp, grind =]
theorem isContributorSol_iff (kTB kTR kCR kCB α : ℝ) (B R g γ Γ : ℝ → ℝ) :
    IsContributorSol kTB kTR kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ,
        HasDerivAt B (contributorBDot kTB α (B t) (R t) (γ t)) t ∧
        HasDerivAt R (contributorRDot kTR α (B t) (R t) (g t)) t ∧
        HasDerivAt g (contributorgDot kTR kCR α (R t) (g t) (Γ t)) t ∧
        HasDerivAt γ (contributorGammaSmallDot kTB kCB α (B t) (γ t) (Γ t)) t ∧
        HasDerivAt Γ (contributorGammaDot kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)) t := Iff.rfl

/-- A global Model II solution restricts to a solution on any time set `S`. -/
theorem IsContributorSol.isContributorSolOn {kTB kTR kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsContributorSol kTB kTR kCR kCB α B R g γ Γ) (S : Set ℝ) :
    IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ := fun t _ ↦
  let ⟨hB, hR, hg, hγ, hΓ⟩ := h t
  ⟨hB.hasDerivWithinAt, hR.hasDerivWithinAt, hg.hasDerivWithinAt, hγ.hasDerivWithinAt,
    hΓ.hasDerivWithinAt⟩

/-- Equivalence between `IsContributorSolOn` and solving `contributorField` within `S` in
`EuclideanSpace ℝ (Fin 5)`. -/
theorem isContributorSolOn_iff_hasDerivWithinAt_stateVec {kTB kTR kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} :
    IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ ↔
      ∀ t ∈ S, HasDerivWithinAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
        (contributorField kTB kTR kCR kCB α (stateVec (B t) (R t) (g t) (γ t) (Γ t))) S t :=
  ⟨fun h t ht ↦ let ⟨hB, hR, hg, hγ, hΓ⟩ := h t ht; hasDerivWithinAt_stateVec hB hR hg hγ hΓ,
   fun h t ht ↦ hasDerivWithinAt_of_stateVec (h t ht)⟩

/-- Equivalence between `IsContributorSol` and solving `contributorField` in
`EuclideanSpace ℝ (Fin 5)`. -/
theorem isContributorSol_iff_hasDerivAt_stateVec {kTB kTR kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ} :
    IsContributorSol kTB kTR kCR kCB α B R g γ Γ ↔
      ∀ t : ℝ, HasDerivAt (fun s ↦ stateVec (B s) (R s) (g s) (γ s) (Γ s))
        (contributorField kTB kTR kCR kCB α (stateVec (B t) (R t) (g t) (γ t) (Γ t))) t :=
  ⟨fun h t ↦ let ⟨hB, hR, hg, hγ, hΓ⟩ := h t; hasDerivAt_stateVec hB hR hg hγ hΓ,
   fun h t ↦ hasDerivAt_of_stateVec (h t)⟩

/-- Exact depletion rate of total Green population `G = g + γ + Γ` in Model II:
`Ġ = -kTB * γ * Θ_α(γ) - kTR * g * Θ_α(g)`. -/
theorem contributor_totalGreen_dot (kTB kTR kCR kCB α B R g γ Γ : ℝ) :
    contributorgDot kTR kCR α R g Γ + contributorGammaSmallDot kTB kCB α B γ Γ +
      contributorGammaDot kCR kCB α B R g γ Γ =
      -kTB * γ * smoothHeaviside α γ - kTR * g * smoothHeaviside α g := by
  rw [contributorgDot_def, contributorGammaSmallDot_def, contributorGammaDot_def,
    supportergDot_def, supporterGammaSmallDot_def]
  ring

/-- Along any Model II solution on `S`, `g + γ + Γ` has the exact transfer depletion derivative. -/
theorem IsContributorSolOn.hasDerivWithinAt_totalGreen {kTB kTR kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ)
    {t : ℝ} (ht : t ∈ S) :
    HasDerivWithinAt (fun s ↦ g s + γ s + Γ s)
      (-kTB * γ t * smoothHeaviside α (γ t) - kTR * g t * smoothHeaviside α (g t)) S t := by
  rcases h t ht with ⟨_, _, hg, hγ, hΓ⟩
  convert (hg.add hγ).add hΓ using 1
  exact (contributor_totalGreen_dot kTB kTR kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)).symm

/-- Along any global Model II solution, `g + γ + Γ` has the exact transfer depletion derivative. -/
theorem IsContributorSol.hasDerivAt_totalGreen {kTB kTR kCR kCB α : ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsContributorSol kTB kTR kCR kCB α B R g γ Γ) (t : ℝ) :
    HasDerivAt (fun s ↦ g s + γ s + Γ s)
      (-kTB * γ t * smoothHeaviside α (γ t) - kTR * g t * smoothHeaviside α (g t)) t := by
  rcases h t with ⟨_, _, hg, hγ, hΓ⟩
  convert (hg.add hγ).add hΓ using 1
  exact (contributor_totalGreen_dot kTB kTR kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)).symm

/-- Along a Model II solution on a convex set `S` with `kTB, kTR ≥ 0` and `g, γ ≥ 0`,
total Green population `g + γ + Γ` is nonincreasing on `S`. -/
theorem IsContributorSolOn.antitoneOn_totalGreen {kTB kTR kCR kCB α : ℝ} {S : Set ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsContributorSolOn kTB kTR kCR kCB α S B R g γ Γ)
    (hS : Convex ℝ S) (hkTB : 0 ≤ kTB) (hkTR : 0 ≤ kTR)
    (hnonneg : ∀ t ∈ S, 0 ≤ g t ∧ 0 ≤ γ t) : AntitoneOn (fun s ↦ g s + γ s + Γ s) S := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS
    (fun t ht ↦ (h.hasDerivWithinAt_totalGreen ht).continuousWithinAt)
    (fun t ht ↦ (h.hasDerivWithinAt_totalGreen (interior_subset ht)).mono interior_subset)
    fun t ht ↦ ?_
  rcases hnonneg t (interior_subset ht) with ⟨hg, hγ⟩
  have h1 := mul_nonneg (mul_nonneg hkTB hγ) (smoothHeaviside_nonneg α (γ t))
  have h2 := mul_nonneg (mul_nonneg hkTR hg) (smoothHeaviside_nonneg α (g t))
  linarith

/-- Exact attrition rate of total combined population `B + R + g + γ + Γ` in Model II:
all internal Green transfers cancel, leaving `-R * Θ_α(B) - B * Θ_α(R)`. -/
theorem contributor_totalPop_dot (kTB kTR kCR kCB α B R g γ Γ : ℝ) :
    contributorBDot kTB α B R γ + contributorRDot kTR α B R g +
      contributorgDot kTR kCR α R g Γ + contributorGammaSmallDot kTB kCB α B γ Γ +
      contributorGammaDot kCR kCB α B R g γ Γ =
      -R * smoothHeaviside α B - B * smoothHeaviside α R := by
  rw [contributorBDot_def, contributorRDot_def, contributorgDot_def,
    contributorGammaSmallDot_def, contributorGammaDot_def,
    supportergDot_def, supporterGammaSmallDot_def]
  ring

/-- Along any global Model II solution, the derivative of `B + R + g + γ + Γ` equals
`-R * Θ_α(B) - B * Θ_α(R)`. -/
theorem IsContributorSol.hasDerivAt_totalPop {kTB kTR kCR kCB α : ℝ}
    {B R g γ Γ : ℝ → ℝ} (h : IsContributorSol kTB kTR kCR kCB α B R g γ Γ) (t : ℝ) :
    HasDerivAt (fun s ↦ B s + R s + g s + γ s + Γ s)
      (-R t * smoothHeaviside α (B t) - B t * smoothHeaviside α (R t)) t := by
  rcases h t with ⟨hB, hR, hg, hγ, hΓ⟩
  convert (((hB.add hR).add hg).add hγ).add hΓ using 1
  exact (contributor_totalPop_dot kTB kTR kCR kCB α (B t) (R t) (g t) (γ t) (Γ t)).symm

/-- The Model II vector field `contributorField` is `C^∞` on all of `EuclideanSpace ℝ (Fin 5)`. -/
theorem contDiff_contributorField (kTB kTR kCR kCB α : ℝ) :
    ContDiff ℝ ⊤ (contributorField kTB kTR kCR kCB α) := by
  rw [contDiff_piLp]
  have hcoord (i : Fin 5) : ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ x i) :=
    contDiff_piLp_apply 2
  have hθ (i : Fin 5) :
      ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin 5) ↦ smoothHeaviside α (x i)) :=
    (contDiff_smoothHeaviside α).comp (hcoord i)
  have hgSup : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ supportergDot kCR α (x 1) (x 2) (x 4)) :=
    (((hcoord 2).mul (hcoord 4)).mul (hcoord 1)).mul
      (contDiff_const.sub (((hcoord 1).div_const kCR).mul (hθ 2)))
  have hγSup : ContDiff ℝ ⊤
      (fun x : EuclideanSpace ℝ (Fin 5) ↦ supporterGammaSmallDot kCB α (x 0) (x 3) (x 4)) :=
    (((hcoord 3).mul (hcoord 4)).mul (hcoord 0)).mul
      (contDiff_const.sub (((hcoord 0).div_const kCB).mul (hθ 3)))
  intro i
  fin_cases i
  · exact ((hcoord 1).neg.mul (hθ 0)).add ((contDiff_const.mul (hcoord 3)).mul (hθ 3))
  · exact ((hcoord 0).neg.mul (hθ 1)).add ((contDiff_const.mul (hcoord 2)).mul (hθ 2))
  · exact hgSup.sub ((contDiff_const.mul (hcoord 2)).mul (hθ 2))
  · exact hγSup.sub ((contDiff_const.mul (hcoord 3)).mul (hθ 3))
  · exact hgSup.neg.sub hγSup

/-- Local smooth flow existence for Model II around every initial state
`a : EuclideanSpace ℝ (Fin 5)`. -/
theorem exists_localFlow_contributorField (kTB kTR kCR kCB α : ℝ)
    (a : EuclideanSpace ℝ (Fin 5)) :
    ∃ Φ : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffAt ℝ (↑(⊤ : ℕ∞) + 1)
        (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ Φ p.1 p.2) (a, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∀ᶠ p in 𝓝 ((a, 0) : EuclideanSpace ℝ (Fin 5) × ℝ),
        HasDerivAt (Φ p.1) (contributorField kTB kTR kCR kCB α (Φ p.1 p.2)) p.2 :=
  ODE.exists_contDiffAt_localFlow (n := ⊤) (contributorField kTB kTR kCR kCB α)
    ((contDiff_contributorField kTB kTR kCR kCB α).contDiffOn.of_le le_top) univ_mem

/-- Swapping `(B ↔ R, g ↔ γ)` commutes with `contributorField` when `kTB = kTR` and
`kCR = kCB`. -/
theorem contributorField_swap_symm {kTB kTR kCR kCB α : ℝ}
    (hkT : kTB = kTR) (hkC : kCR = kCB) (x : EuclideanSpace ℝ (Fin 5)) :
    contributorField kTB kTR kCR kCB α (swapBR x) =
      swapBR (contributorField kTB kTR kCR kCB α x) := by
  subst hkT hkC
  ext i
  fin_cases i
  · change contributorBDot kTB α (x 1) (x 0) (x 2) = contributorRDot kTB α (x 0) (x 1) (x 2)
    rw [contributorBDot_def, contributorRDot_def]
  · change contributorRDot kTB α (x 1) (x 0) (x 3) = contributorBDot kTB α (x 0) (x 1) (x 3)
    rw [contributorRDot_def, contributorBDot_def]
  · change contributorgDot kTB kCR α (x 0) (x 3) (x 4) =
      contributorGammaSmallDot kTB kCR α (x 0) (x 3) (x 4)
    rw [contributorgDot_def, contributorGammaSmallDot_def]
  · change contributorGammaSmallDot kTB kCR α (x 1) (x 2) (x 4) =
      contributorgDot kTB kCR α (x 1) (x 2) (x 4)
    rw [contributorGammaSmallDot_def, contributorgDot_def]
  · change contributorGammaDot kCR kCR α (x 1) (x 0) (x 3) (x 2) (x 4) =
      contributorGammaDot kCR kCR α (x 0) (x 1) (x 2) (x 3) (x 4)
    rw [contributorGammaDot_def, contributorGammaDot_def, supportergDot_def, supportergDot_def,
      supporterGammaSmallDot_def, supporterGammaSmallDot_def]
    ring

/-- Symmetric diagonal invariance for Model II: when `kTB = kTR`, `kCR = kCB`, and a solution on
`[0, ∞)` starts with `B 0 = R 0` and `g 0 = γ 0`, then `B t = R t` and `g t = γ t` for all
`t ≥ 0`. -/
theorem IsContributorSolOn.symm_eq_of_eq_zero {kTB kTR kCR kCB α : ℝ} {B R g γ Γ : ℝ → ℝ}
    (h : IsContributorSolOn kTB kTR kCR kCB α (Ici 0) B R g γ Γ)
    (hkT : kTB = kTR) (hkC : kCR = kCB) (hBR0 : B 0 = R 0) (hgγ0 : g 0 = γ 0) :
    ∀ t ≥ (0 : ℝ), B t = R t ∧ g t = γ t :=
  symm_eq_of_swapBR isOpen_univ
    ((contDiff_contributorField kTB kTR kCR kCB α).contDiffOn.of_le le_top)
    (fun _ _ ↦ mem_univ _) (contributorField_swap_symm hkT hkC)
    (fun _ _ ↦ mem_univ _) h hBR0 hgγ0

/-! ### Concrete paper-domain non-vacuity witnesses -/

/-- Local smooth flow witness for Model I at the Figure 2 top-left initial condition
`(B, R, g, γ, Γ) = (2, 1, 1, 1, 3)` with `kLR = 1`, `kLB = 1`, `kCR = 2`, `kCB = 2`,
and `α = heavisideScale`. -/
theorem exists_localFlow_supporter_fig2 :
    ∃ Φ : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffAt ℝ (↑(⊤ : ℕ∞) + 1)
        (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ Φ p.1 p.2) (stateVec 2 1 1 1 3, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∀ᶠ p in 𝓝 ((stateVec 2 1 1 1 3, 0) : EuclideanSpace ℝ (Fin 5) × ℝ),
        HasDerivAt (Φ p.1) (supporterField 1 1 2 2 heavisideScale (Φ p.1 p.2)) p.2 :=
  exists_localFlow_supporterField 1 1 2 2 heavisideScale (by norm_num [mem_supporterDomain_iff])

/-- Local smooth flow witness for Model I at the Figure 2 bottom-right initial condition
`(B, R, g, γ, Γ) = (1.5, 1.5, 1, 2, 3)` with `kLR = 1`, `kLB = 1`, `kCR = 1`, `kCB = 1`,
and `α = heavisideScale`. -/
theorem exists_localFlow_supporter_fig2_bottom :
    ∃ Φ : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffAt ℝ (↑(⊤ : ℕ∞) + 1)
        (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ Φ p.1 p.2) (stateVec (3 / 2) (3 / 2) 1 2 3, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∀ᶠ p in 𝓝 ((stateVec (3 / 2) (3 / 2) 1 2 3, 0) : EuclideanSpace ℝ (Fin 5) × ℝ),
        HasDerivAt (Φ p.1) (supporterField 1 1 1 1 heavisideScale (Φ p.1 p.2)) p.2 :=
  exists_localFlow_supporterField 1 1 1 1 heavisideScale (by norm_num [mem_supporterDomain_iff])

/-- Local smooth flow witness for Model II at the Figure 3 top-left initial condition
`(B, R, g, γ, Γ) = (20, 20, 10, 10, 10)` with `kTB = 1`, `kTR = 1`, `kCR = 10`, `kCB = 10`,
and `α = heavisideScale`. -/
theorem exists_localFlow_contributor_fig3 :
    ∃ Φ : EuclideanSpace ℝ (Fin 5) → ℝ → EuclideanSpace ℝ (Fin 5),
      ContDiffAt ℝ (↑(⊤ : ℕ∞) + 1)
        (fun p : EuclideanSpace ℝ (Fin 5) × ℝ ↦ Φ p.1 p.2) (stateVec 20 20 10 10 10, 0) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      ∀ᶠ p in 𝓝 ((stateVec 20 20 10 10 10, 0) : EuclideanSpace ℝ (Fin 5) × ℝ),
        HasDerivAt (Φ p.1) (contributorField 1 1 10 10 heavisideScale (Φ p.1 p.2)) p.2 :=
  exists_localFlow_contributorField 1 1 10 10 heavisideScale (stateVec 20 20 10 10 10)

/-- Global equilibrium witness for Model I: any constant state `(B₀, R₀, 0, 0, Γ₀)` with zero
supporters `g = γ = 0` is a global solution of Model I for all parameters. -/
theorem isSupporterSol_const_zero_supporters (kLR kLB kCR kCB α B₀ R₀ Γ₀ : ℝ) :
    IsSupporterSol kLR kLB kCR kCB α
      (fun _ ↦ B₀) (fun _ ↦ R₀) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Γ₀) := fun t ↦
  ⟨by simpa [supporterBDot_def] using hasDerivAt_const t B₀,
   by simpa [supporterRDot_def] using hasDerivAt_const t R₀,
   by simpa [supportergDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [supporterGammaSmallDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [supporterGammaDot_def, supportergDot_def, supporterGammaSmallDot_def] using
      hasDerivAt_const t Γ₀⟩

/-- Global equilibrium witness for Model II: any constant state `(0, 0, 0, 0, Γ₀)` with zero
combatants and zero contributors is a global solution of Model II for all parameters. -/
theorem isContributorSol_const_neutral (kTB kTR kCR kCB α Γ₀ : ℝ) :
    IsContributorSol kTB kTR kCR kCB α
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ Γ₀) := fun t ↦
  ⟨by simpa [contributorBDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [contributorRDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [contributorgDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [contributorGammaSmallDot_def] using hasDerivAt_const t (0 : ℝ),
   by simpa [contributorGammaDot_def, supportergDot_def, supporterGammaSmallDot_def] using
      hasDerivAt_const t Γ₀⟩

end Papers.arxiv_2208_14823

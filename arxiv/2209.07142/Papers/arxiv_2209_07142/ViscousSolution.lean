module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v1),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ErfcAsymp
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.Basic

/-!
# Explicit Viscous Solutions, Positivity, Uniform Bounds, and Regularity

This module formalizes the explicit viscous heat-kernel solutions, generalized Hopf–Cole
potentials, uniform bounds, spatial smoothness, and joint spacetime regularity for the modified
adhesion system from Abhishek Das's paper `arXiv:2209.07142v1` (Section 2):

* the explicit heat-kernel solutions `heatV` and `heatS` to the linear heat equations
  `V_t = (ε / 2) V_{xx}` and `S_t = (ε / 2) S_{xx}`;
* the generalized Hopf–Cole potentials `viscousPotentialU = -ε log V` and
  `viscousPotentialR = S / V`, together with the velocity `viscousVelocity` and density
  `viscousDensity = R_x`;
* positivity (`viscousDenom_pos`, `heatV_pos`), convex-combination representations
  (`heatV_convex_comb`, `viscousNumS_eq_weights`), and uniform `L^∞` bounds
  (`viscousPotentialU_bounds`, `viscousPotentialU_abs_le`, `viscousPotentialR_abs_le`);
* spatial `C^n` smoothness (`contDiff_erfcKernel_x`, `contDiff_viscousDenom_x`,
  `contDiff_heatV_x`, `contDiff_heatS_x`, `contDiff_viscousPotentialU_x`,
  `contDiff_viscousPotentialR_x_of_order`, `contDiff_viscousPotentialR_x`), joint spacetime
  continuity (`continuousOn_erfcKernel`, `continuousOn_viscousDenom`, `continuousOn_viscousNumS`,
  `continuousOn_viscousPotentialR`), and joint spacetime a.e.-strong measurability
  (`aestronglyMeasurable_viscousPotentialR`).

## Main declarations

* `Papers.arxiv_2209_07142.viscousDenom`, `Papers.arxiv_2209_07142.viscousNumS`,
  `Papers.arxiv_2209_07142.heatV`, `Papers.arxiv_2209_07142.heatS`,
  `Papers.arxiv_2209_07142.viscousPotentialU`, `Papers.arxiv_2209_07142.viscousPotentialR`,
  `Papers.arxiv_2209_07142.viscousVelocity`, `Papers.arxiv_2209_07142.viscousDensity`,
  `Papers.arxiv_2209_07142.erfcKernel`: explicit viscous heat-kernel solutions, potentials, and
  complementary error kernel.
* `Papers.arxiv_2209_07142.viscousDenom_pos`, `Papers.arxiv_2209_07142.heatV_pos`,
  `Papers.arxiv_2209_07142.viscousPotentialU_bounds`,
  `Papers.arxiv_2209_07142.viscousPotentialU_abs_le`,
  `Papers.arxiv_2209_07142.viscousPotentialR_abs_le`: positivity and uniform `L^∞` bounds.
* `Papers.arxiv_2209_07142.contDiff_erfcKernel_x`,
  `Papers.arxiv_2209_07142.continuousOn_erfcKernel`,
  `Papers.arxiv_2209_07142.contDiff_viscousPotentialR_x`,
  `Papers.arxiv_2209_07142.continuousOn_viscousPotentialR`,
  `Papers.arxiv_2209_07142.aestronglyMeasurable_viscousPotentialR`: spatial smoothness, joint
  spacetime continuity, and measurability.

## Source correspondence (`Interaction_between_two_delta_waves.tex`)

* Equations `\eqref{comms-7}`–`\eqref{comms-9}` and `\eqref{intro-11}`–`\eqref{intro-12}`
  (lines 848–947).

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped ContDiff

namespace Papers.arxiv_2209_07142

/-! ### 1. Explicit Viscous Heat-Kernel Solutions and Potentials -/

section Definitions

/-- Explicit viscous denominator `√π - erfc(-(x-a)/√(2tε)) + ...` appearing in `V^ε`, `u^ε`,
and `R^ε`. -/
def viscousDenom (a b u_a u_b ε x t : ℝ) : ℝ :=
  Real.sqrt Real.pi - paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) +
    Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
    Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε))

/-- Unfolding lemma for `viscousDenom`. -/
theorem viscousDenom_def (a b u_a u_b ε x t : ℝ) :
    viscousDenom a b u_a u_b ε x t =
      Real.sqrt Real.pi - paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) +
        Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
          paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
        Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) := by rfl

/-- Explicit viscous numerator `S^ε * √π` appearing in `S^ε` and `R^ε`. -/
def viscousNumS (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  ρ_c * Real.exp (-u_a / ε) * (paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
    ρ_c * Real.exp (-(u_a + u_b) / ε) * (paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - d) / Real.sqrt (2 * t * ε))) +
    (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) *
      paperErfc (-(x - d) / Real.sqrt (2 * t * ε))

/-- Unfolding lemma for `viscousNumS`. -/
theorem viscousNumS_def (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t =
      ρ_c * Real.exp (-u_a / ε) * (paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) -
          paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
        ρ_c * Real.exp (-(u_a + u_b) / ε) * (paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) -
          paperErfc (-(x - d) / Real.sqrt (2 * t * ε))) +
        (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) *
          paperErfc (-(x - d) / Real.sqrt (2 * t * ε)) := by rfl

/-- Heat-kernel solution `V^ε(x, t) = (1 / √π) * viscousDenom` to the linear heat equation. -/
def heatV (a b u_a u_b ε x t : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * viscousDenom a b u_a u_b ε x t

/-- Unfolding lemma for `heatV`. -/
theorem heatV_def (a b u_a u_b ε x t : ℝ) :
    heatV a b u_a u_b ε x t = (1 / Real.sqrt Real.pi) * viscousDenom a b u_a u_b ε x t := by rfl

/-- Heat-kernel solution `S^ε(x, t) = (1 / √π) * viscousNumS` to the linear heat equation. -/
def heatS (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) * viscousNumS c b d u_a u_b ρ_c ρ_d ε x t

/-- Unfolding lemma for `heatS`. -/
theorem heatS_def (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    heatS c b d u_a u_b ρ_c ρ_d ε x t =
      (1 / Real.sqrt Real.pi) * viscousNumS c b d u_a u_b ρ_c ρ_d ε x t := by rfl

/-- Hopf–Cole velocity potential `U^ε(x, t) = -ε log (V^ε(x, t))`. -/
def viscousPotentialU (a b u_a u_b ε x t : ℝ) : ℝ :=
  -ε * Real.log (heatV a b u_a u_b ε x t)

/-- Unfolding lemma for `viscousPotentialU`. -/
theorem viscousPotentialU_def (a b u_a u_b ε x t : ℝ) :
    viscousPotentialU a b u_a u_b ε x t = -ε * Real.log (heatV a b u_a u_b ε x t) := by rfl

/-- Viscous density potential `R^ε(x, t) = viscousNumS / viscousDenom`. -/
def viscousPotentialR (a c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / viscousDenom a b u_a u_b ε x t

/-- Unfolding lemma for `viscousPotentialR`. -/
theorem viscousPotentialR_def (a c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      viscousNumS c b d u_a u_b ρ_c ρ_d ε x t / viscousDenom a b u_a u_b ε x t := by rfl

/-- Representation `R^ε = S^ε / V^ε` of the viscous density potential. -/
theorem viscousPotentialR_eq_heatS_div_heatV (a c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t =
      heatS c b d u_a u_b ρ_c ρ_d ε x t / heatV a b u_a u_b ε x t := by
  rw [viscousPotentialR_def, heatS_def, heatV_def]
  have hpi : (1 / Real.sqrt Real.pi) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
  exact (mul_div_mul_left _ _ hpi).symm

/-- Explicit viscous velocity `u^ε(x, t)`. -/
def viscousVelocity (a b u_a u_b ε x t : ℝ) : ℝ :=
  (ε / Real.sqrt (2 * t * ε)) *
    (Real.exp (-((x - a) ^ 2 / (2 * t * ε))) * (1 - Real.exp (-u_a / ε)) +
      Real.exp (-((x - b) ^ 2 / (2 * t * ε))) *
        (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) /
    viscousDenom a b u_a u_b ε x t

/-- Unfolding lemma for `viscousVelocity`. -/
theorem viscousVelocity_def (a b u_a u_b ε x t : ℝ) :
    viscousVelocity a b u_a u_b ε x t =
      (ε / Real.sqrt (2 * t * ε)) *
        (Real.exp (-((x - a) ^ 2 / (2 * t * ε))) * (1 - Real.exp (-u_a / ε)) +
          Real.exp (-((x - b) ^ 2 / (2 * t * ε))) *
            (Real.exp (-u_a / ε) - Real.exp (-(u_a + u_b) / ε))) /
        viscousDenom a b u_a u_b ε x t := by rfl

/-- Viscous density `ρ^ε(x, t) = ∂_x R^ε(x, t)`. -/
def viscousDensity (a c b d u_a u_b ρ_c ρ_d ε x t : ℝ) : ℝ :=
  deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t) x

/-- Unfolding lemma for `viscousDensity`. -/
theorem viscousDensity_def (a c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t =
      deriv (fun y ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε y t) x := by rfl

end Definitions

/-! ### 2. Positivity, Convex-Combination Identities, and Uniform Bounds -/

section PositivityAndBounds

private lemma erfc_arg_mono {p q x S : ℝ} (hpq : p ≤ q) (hS : 0 ≤ S) :
    -(x - p) / S ≤ -(x - q) / S :=
  div_le_div_of_nonneg_right (by linarith) hS

private lemma paperErfc_neg_arg_antitone {p q x S : ℝ} (hpq : p ≤ q) (hS : 0 ≤ S) :
    paperErfc (-(x - q) / S) ≤ paperErfc (-(x - p) / S) :=
  strictAnti_paperErfc.antitone (erfc_arg_mono hpq hS)

/-- Rewrite `√π - erfc(-(x - a) / S)` as `erfc((x - a) / S)` inside `viscousDenom`. -/
theorem viscousDenom_eq_sum (a b u_a u_b ε x t : ℝ) :
    viscousDenom a b u_a u_b ε x t =
      paperErfc ((x - a) / Real.sqrt (2 * t * ε)) +
        Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
          paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
        Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) := by
  rw [viscousDenom_def]
  have href : Real.sqrt Real.pi - paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) =
      paperErfc ((x - a) / Real.sqrt (2 * t * ε)) := by
    rw [show -(x - a) / Real.sqrt (2 * t * ε) = -((x - a) / Real.sqrt (2 * t * ε)) by ring,
      paperErfc_neg]
    ring
  rw [href]

/-- Strict positivity of `viscousDenom` whenever `a ≤ b`. -/
theorem viscousDenom_pos {a b u_a u_b ε x t : ℝ} (hab : a ≤ b) :
    0 < viscousDenom a b u_a u_b ε x t := by
  rw [viscousDenom_eq_sum]
  have h1 : 0 < paperErfc ((x - a) / Real.sqrt (2 * t * ε)) := paperErfc_pos _
  have hdiff : 0 ≤ paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) :=
    sub_nonneg.mpr (paperErfc_neg_arg_antitone hab (Real.sqrt_nonneg _))
  have h2 : 0 ≤ Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) :=
    mul_nonneg (Real.exp_pos _).le hdiff
  have h3 : 0 < Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) :=
    mul_pos (Real.exp_pos _) (paperErfc_pos _)
  linarith

/-- Strict positivity of `heatV` whenever `a ≤ b`. -/
theorem heatV_pos {a b u_a u_b ε x t : ℝ} (hab : a ≤ b) :
    0 < heatV a b u_a u_b ε x t := by
  rw [heatV_def]
  exact mul_pos (one_div_pos.mpr (Real.sqrt_pos.mpr Real.pi_pos)) (viscousDenom_pos hab)

/-- Convex-combination identity for `heatV`: its three exponential weights are nonnegative
(for `a ≤ b`) and sum to `1`. -/
theorem heatV_convex_comb (a b u_a u_b ε x t : ℝ) :
    let w₁ := paperErfc ((x - a) / Real.sqrt (2 * t * ε)) / Real.sqrt Real.pi
    let w₂ := (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) / Real.sqrt Real.pi
    let w₃ := paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) / Real.sqrt Real.pi
    w₁ + w₂ + w₃ = 1 ∧
      heatV a b u_a u_b ε x t =
        w₁ * 1 + w₂ * Real.exp (-u_a / ε) + w₃ * Real.exp (-(u_a + u_b) / ε) := by
  intro w₁ w₂ w₃
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  refine ⟨?_, ?_⟩
  · dsimp only [w₁, w₂, w₃]
    have hadd : paperErfc ((x - a) / Real.sqrt (2 * t * ε)) +
        paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) = Real.sqrt Real.pi := by
      rw [show -(x - a) / Real.sqrt (2 * t * ε) = -((x - a) / Real.sqrt (2 * t * ε)) by ring]
      exact paperErfc_add_paperErfc_neg _
    rw [neg_div] at hadd ⊢
    field_simp [hpi]
    linarith
  · rw [heatV_def, viscousDenom_eq_sum]
    dsimp only [w₁, w₂, w₃]
    ring

/-- Uniform pointwise bounds on `viscousPotentialU` for `a ≤ b` and `ε > 0`. -/
theorem viscousPotentialU_bounds {a b u_a u_b ε x t : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    min 0 (min u_a (u_a + u_b)) ≤ viscousPotentialU a b u_a u_b ε x t ∧
      viscousPotentialU a b u_a u_b ε x t ≤ max 0 (max u_a (u_a + u_b)) := by
  set m := min 0 (min u_a (u_a + u_b))
  set M := max 0 (max u_a (u_a + u_b))
  have hm0 : m ≤ 0 := min_le_left _ _
  have hm1 : m ≤ u_a := (min_le_right _ _).trans (min_le_left _ _)
  have hm2 : m ≤ u_a + u_b := (min_le_right _ _).trans (min_le_right _ _)
  have hM0 : 0 ≤ M := le_max_left _ _
  have hM1 : u_a ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hM2 : u_a + u_b ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hanti : ∀ {r s : ℝ}, r ≤ s → Real.exp (-s / ε) ≤ Real.exp (-r / ε) := fun hrs ↦
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hrs) hε.le)
  have hconv := heatV_convex_comb a b u_a u_b ε x t
  set w₁ := paperErfc ((x - a) / Real.sqrt (2 * t * ε)) / Real.sqrt Real.pi
  set w₂ := (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
    paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) / Real.sqrt Real.pi
  set w₃ := paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) / Real.sqrt Real.pi
  have hw₁ : 0 ≤ w₁ := div_nonneg (paperErfc_pos _).le (Real.sqrt_nonneg _)
  have hw₂ : 0 ≤ w₂ := div_nonneg
    (sub_nonneg.mpr (paperErfc_neg_arg_antitone hab (Real.sqrt_nonneg _))) (Real.sqrt_nonneg _)
  have hw₃ : 0 ≤ w₃ := div_nonneg (paperErfc_pos _).le (Real.sqrt_nonneg _)
  have hsum : w₁ + w₂ + w₃ = 1 := hconv.1
  have hv : heatV a b u_a u_b ε x t =
      w₁ * 1 + w₂ * Real.exp (-u_a / ε) + w₃ * Real.exp (-(u_a + u_b) / ε) := hconv.2
  have hexp_lo : Real.exp (-M / ε) ≤ heatV a b u_a u_b ε x t := by
    have e0 : Real.exp (-M / ε) ≤ 1 := by
      simpa [zero_div, Real.exp_zero] using hanti hM0
    have e1 : Real.exp (-M / ε) ≤ Real.exp (-u_a / ε) := hanti hM1
    have e2 : Real.exp (-M / ε) ≤ Real.exp (-(u_a + u_b) / ε) := hanti hM2
    calc
      Real.exp (-M / ε) = (w₁ + w₂ + w₃) * Real.exp (-M / ε) := by rw [hsum, one_mul]
      _ = w₁ * Real.exp (-M / ε) + w₂ * Real.exp (-M / ε) + w₃ * Real.exp (-M / ε) := by ring
      _ ≤ w₁ * 1 + w₂ * Real.exp (-u_a / ε) + w₃ * Real.exp (-(u_a + u_b) / ε) := by
          gcongr
      _ = heatV a b u_a u_b ε x t := hv.symm
  have hexp_hi : heatV a b u_a u_b ε x t ≤ Real.exp (-m / ε) := by
    have e0 : 1 ≤ Real.exp (-m / ε) := by
      simpa [zero_div, Real.exp_zero] using hanti hm0
    have e1 : Real.exp (-u_a / ε) ≤ Real.exp (-m / ε) := hanti hm1
    have e2 : Real.exp (-(u_a + u_b) / ε) ≤ Real.exp (-m / ε) := hanti hm2
    calc
      heatV a b u_a u_b ε x t =
          w₁ * 1 + w₂ * Real.exp (-u_a / ε) + w₃ * Real.exp (-(u_a + u_b) / ε) := hv
      _ ≤ w₁ * Real.exp (-m / ε) + w₂ * Real.exp (-m / ε) + w₃ * Real.exp (-m / ε) := by
          gcongr
      _ = (w₁ + w₂ + w₃) * Real.exp (-m / ε) := by ring
      _ = Real.exp (-m / ε) := by rw [hsum, one_mul]
  have hv_pos : 0 < heatV a b u_a u_b ε x t := heatV_pos hab
  have hlog_lo : -M / ε ≤ Real.log (heatV a b u_a u_b ε x t) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_lo
  have hlog_hi : Real.log (heatV a b u_a u_b ε x t) ≤ -m / ε := by
    simpa [Real.log_exp] using Real.log_le_log hv_pos hexp_hi
  rw [viscousPotentialU_def]
  constructor
  · have := mul_le_mul_of_nonneg_left hlog_hi hε.le
    have heq : ε * (-m / ε) = -m := by field_simp [hε.ne']
    linarith
  · have := mul_le_mul_of_nonneg_left hlog_lo hε.le
    have heq : ε * (-M / ε) = -M := by field_simp [hε.ne']
    linarith

/-- Uniform `L^∞` absolute-value bound `|U^ε(x, t)| ≤ max |u_a| |u_a + u_b|` for `a ≤ b` and
`ε > 0`. -/
theorem viscousPotentialU_abs_le {a b u_a u_b ε x t : ℝ} (hab : a ≤ b) (hε : 0 < ε) :
    |viscousPotentialU a b u_a u_b ε x t| ≤ max |u_a| |u_a + u_b| := by
  have hb := viscousPotentialU_bounds (u_a := u_a) (u_b := u_b) (x := x) (t := t) hab hε
  have hB : 0 ≤ max |u_a| |u_a + u_b| := le_trans (abs_nonneg u_a) (le_max_left _ _)
  have hlo : -max |u_a| |u_a + u_b| ≤ min 0 (min u_a (u_a + u_b)) := by
    refine le_min (by linarith) (le_min ?_ ?_)
    · linarith [neg_abs_le u_a, le_max_left |u_a| |u_a + u_b|]
    · linarith [neg_abs_le (u_a + u_b), le_max_right |u_a| |u_a + u_b|]
  have hhi : max 0 (max u_a (u_a + u_b)) ≤ max |u_a| |u_a + u_b| := by
    refine max_le hB (max_le ?_ ?_)
    · exact le_trans (le_abs_self u_a) (le_max_left _ _)
    · exact le_trans (le_abs_self (u_a + u_b)) (le_max_right _ _)
  exact abs_le.mpr ⟨hlo.trans hb.1, hb.2.trans hhi⟩

/-- Decomposition of `viscousNumS` as `ρ_c * W_c + ρ_d * W_d` with nonnegative weights bounded by
`viscousDenom` when `a ≤ c ≤ b ≤ d`. -/
theorem viscousNumS_eq_weights {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    let Wc := Real.exp (-u_a / ε) * (paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) -
        paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
      Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε))
    let Wd := Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - d) / Real.sqrt (2 * t * ε))
    viscousNumS c b d u_a u_b ρ_c ρ_d ε x t = ρ_c * Wc + ρ_d * Wd ∧
      0 ≤ Wc ∧ Wc ≤ viscousDenom a b u_a u_b ε x t ∧
      0 ≤ Wd ∧ Wd ≤ viscousDenom a b u_a u_b ε x t := by
  intro Wc Wd
  have hS := Real.sqrt_nonneg (2 * t * ε)
  have hcb_erfc : paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) ≤
      paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) :=
    paperErfc_neg_arg_antitone hcb hS
  have hac_erfc : paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) ≤
      paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) :=
    paperErfc_neg_arg_antitone hac hS
  have hbd_erfc : paperErfc (-(x - d) / Real.sqrt (2 * t * ε)) ≤
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) :=
    paperErfc_neg_arg_antitone hbd hS
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [viscousNumS_def]
    dsimp only [Wc, Wd]
    ring
  · dsimp only [Wc]
    exact add_nonneg (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hcb_erfc))
      (mul_nonneg (Real.exp_pos _).le (paperErfc_pos _).le)
  · rw [viscousDenom_eq_sum]
    dsimp only [Wc]
    have h1 : 0 ≤ paperErfc ((x - a) / Real.sqrt (2 * t * ε)) := (paperErfc_pos _).le
    have h2 : Real.exp (-u_a / ε) * (paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) -
        paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) ≤
        Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
          paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right hac_erfc _) (Real.exp_pos _).le
    linarith
  · dsimp only [Wd]
    exact mul_nonneg (Real.exp_pos _).le (paperErfc_pos _).le
  · rw [viscousDenom_eq_sum]
    dsimp only [Wd]
    have h1 : 0 ≤ paperErfc ((x - a) / Real.sqrt (2 * t * ε)) := (paperErfc_pos _).le
    have h2 : 0 ≤ Real.exp (-u_a / ε) * (paperErfc (-(x - a) / Real.sqrt (2 * t * ε)) -
        paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) := by
      have hS_ab := paperErfc_neg_arg_antitone (x := x) (hac.trans hcb) hS
      exact mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr hS_ab)
    have h3 : Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - d) / Real.sqrt (2 * t * ε)) ≤
        Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε)) :=
      mul_le_mul_of_nonneg_left hbd_erfc (Real.exp_pos _).le
    linarith

/-- Uniform bound `|R^ε(x, t)| ≤ |ρ_c| + |ρ_d|` for `a ≤ c ≤ b ≤ d`. -/
theorem viscousPotentialR_abs_le {a c b d u_a u_b ρ_c ρ_d ε x t : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) :
    |viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t| ≤ |ρ_c| + |ρ_d| := by
  have hab : a ≤ b := hac.trans hcb
  have hD_pos : 0 < viscousDenom a b u_a u_b ε x t := viscousDenom_pos hab
  rcases viscousNumS_eq_weights (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d)
    (ε := ε) (x := x) (t := t) hac hcb hbd with ⟨hnum, hWc0, hWcD, hWd0, hWdD⟩
  set Wc := Real.exp (-u_a / ε) * (paperErfc (-(x - c) / Real.sqrt (2 * t * ε)) -
      paperErfc (-(x - b) / Real.sqrt (2 * t * ε))) +
    Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - b) / Real.sqrt (2 * t * ε))
  set Wd := Real.exp (-(u_a + u_b) / ε) * paperErfc (-(x - d) / Real.sqrt (2 * t * ε))
  have hratio_c : |Wc / viscousDenom a b u_a u_b ε x t| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hWc0 hD_pos.le)]
    exact (div_le_one hD_pos).mpr hWcD
  have hratio_d : |Wd / viscousDenom a b u_a u_b ε x t| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg hWd0 hD_pos.le)]
    exact (div_le_one hD_pos).mpr hWdD
  rw [viscousPotentialR_def, hnum, add_div, mul_div_assoc, mul_div_assoc]
  calc
    |ρ_c * (Wc / viscousDenom a b u_a u_b ε x t) +
        ρ_d * (Wd / viscousDenom a b u_a u_b ε x t)|
      ≤ |ρ_c * (Wc / viscousDenom a b u_a u_b ε x t)| +
          |ρ_d * (Wd / viscousDenom a b u_a u_b ε x t)| := abs_add_le _ _
    _ = |ρ_c| * |Wc / viscousDenom a b u_a u_b ε x t| +
          |ρ_d| * |Wd / viscousDenom a b u_a u_b ε x t| := by rw [abs_mul, abs_mul]
    _ ≤ |ρ_c| * 1 + |ρ_d| * 1 := by gcongr
    _ = |ρ_c| + |ρ_d| := by ring

end PositivityAndBounds

/-! ### 3. Spatial Smoothness and Joint Spacetime Measurability -/

section Regularity

/-- Complementary error kernel `erfc(-(x - p) / √(2tε))` centered at `p : ℝ`. -/
def erfcKernel (p ε x t : ℝ) : ℝ :=
  paperErfc (-(x - p) / Real.sqrt (2 * t * ε))

/-- Unfolding lemma for `erfcKernel`. -/
theorem erfcKernel_def (p ε x t : ℝ) :
    erfcKernel p ε x t = paperErfc (-(x - p) / Real.sqrt (2 * t * ε)) := by rfl

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `erfcKernel` for all `p, ε, t : ℝ`. -/
theorem contDiff_erfcKernel_x (p ε t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ erfcKernel p ε x t) := by
  simp_rw [erfcKernel_def]
  exact contDiff_paperErfc.comp (((contDiff_id.sub contDiff_const).neg).div_const _)

/-- Joint continuity of `(x, t) ↦ erfcKernel p ε x t` on `ℝ × (0, ∞)` for `ε > 0`. -/
theorem continuousOn_erfcKernel (p ε : ℝ) (hε : 0 < ε) :
    ContinuousOn (fun q : ℝ × ℝ ↦ erfcKernel p ε q.1 q.2) (univ ×ˢ Ioi (0 : ℝ)) := by
  simp_rw [erfcKernel_def]
  refine continuous_paperErfc.comp_continuousOn ?_
  refine ((continuous_fst.sub continuous_const).neg.continuousOn).div ?_ fun q hq ↦ ?_
  · exact (Real.continuous_sqrt.comp ((continuous_const.mul continuous_snd).mul
      continuous_const)).continuousOn
  · exact (Real.sqrt_pos.mpr (mul_pos (mul_pos two_pos hq.2) hε)).ne'

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `viscousDenom` for all `ε, t : ℝ`. -/
theorem contDiff_viscousDenom_x (a b u_a u_b ε t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ viscousDenom a b u_a u_b ε x t) := by
  simp_rw [viscousDenom_def, ← erfcKernel_def]
  exact ((contDiff_const.sub (contDiff_erfcKernel_x a ε t)).add
    (contDiff_const.mul ((contDiff_erfcKernel_x a ε t).sub
      (contDiff_erfcKernel_x b ε t)))).add
    (contDiff_const.mul (contDiff_erfcKernel_x b ε t))

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `heatV` for all `ε, t : ℝ`. -/
theorem contDiff_heatV_x (a b u_a u_b ε t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ heatV a b u_a u_b ε x t) := by
  simp_rw [heatV_def]
  exact contDiff_const.mul (contDiff_viscousDenom_x a b u_a u_b ε t)

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `heatS` for all `ε, t : ℝ`. -/
theorem contDiff_heatS_x (c b d u_a u_b ρ_c ρ_d ε t : ℝ) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) := by
  simp_rw [heatS_def, viscousNumS_def, ← erfcKernel_def]
  exact contDiff_const.mul
    (((contDiff_const.mul ((contDiff_erfcKernel_x c ε t).sub
      (contDiff_erfcKernel_x b ε t))).add
      (contDiff_const.mul ((contDiff_erfcKernel_x b ε t).sub
        (contDiff_erfcKernel_x d ε t)))).add
      (contDiff_const.mul (contDiff_erfcKernel_x d ε t)))

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `viscousPotentialU` when `a ≤ b`. -/
theorem contDiff_viscousPotentialU_x {a b : ℝ} (u_a u_b ε t : ℝ) (hab : a ≤ b) {n : ℕ∞} :
    ContDiff ℝ n (fun x ↦ viscousPotentialU a b u_a u_b ε x t) := by
  simp_rw [viscousPotentialU_def]
  exact contDiff_const.mul
    ((contDiff_heatV_x a b u_a u_b ε t).log fun x ↦ (heatV_pos hab).ne')

/-- Spatial `C^n` smoothness (`n : ℕ∞`) of `viscousPotentialR` when `a ≤ b`. -/
theorem contDiff_viscousPotentialR_x_of_order {a c b d u_a u_b ρ_c ρ_d : ℝ} (hab : a ≤ b)
    {n : ℕ∞} :
    ∀ ε > 0, ∀ t > 0,
      ContDiff ℝ n (fun x ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) := by
  intro ε hε t ht
  simp_rw [viscousPotentialR_eq_heatS_div_heatV]
  exact (contDiff_heatS_x c b d u_a u_b ρ_c ρ_d ε t).div
    (contDiff_heatV_x a b u_a u_b ε t) fun x ↦ (heatV_pos hab).ne'

/-- Spatial `C^1` smoothness of `viscousPotentialR` for `ε > 0`, `t > 0` when `a ≤ b`. -/
theorem contDiff_viscousPotentialR_x {a c b d u_a u_b ρ_c ρ_d : ℝ} (hab : a ≤ b) :
    ∀ ε > 0, ∀ t > 0,
      ContDiff ℝ 1 (fun x ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) :=
  contDiff_viscousPotentialR_x_of_order hab

/-- Joint continuity of `(x, t) ↦ viscousDenom a b u_a u_b ε x t` on `ℝ × (0, ∞)`. -/
theorem continuousOn_viscousDenom (a b u_a u_b ε : ℝ) (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (viscousDenom a b u_a u_b ε)) (univ ×ˢ Ioi (0 : ℝ)) := by
  have hfn : Function.uncurry (viscousDenom a b u_a u_b ε) = fun q : ℝ × ℝ ↦
      Real.sqrt Real.pi - erfcKernel a ε q.1 q.2 +
        Real.exp (-u_a / ε) * (erfcKernel a ε q.1 q.2 - erfcKernel b ε q.1 q.2) +
        Real.exp (-(u_a + u_b) / ε) * erfcKernel b ε q.1 q.2 := by
    ext ⟨x, t⟩
    simp [viscousDenom_def, erfcKernel_def]
  rw [hfn]
  exact ((continuousOn_const.sub (continuousOn_erfcKernel a ε hε)).add
    (continuousOn_const.mul ((continuousOn_erfcKernel a ε hε).sub
      (continuousOn_erfcKernel b ε hε)))).add
    (continuousOn_const.mul (continuousOn_erfcKernel b ε hε))

/-- Joint continuity of `(x, t) ↦ viscousNumS c b d u_a u_b ρ_c ρ_d ε x t` on `ℝ × (0, ∞)`. -/
theorem continuousOn_viscousNumS (c b d u_a u_b ρ_c ρ_d ε : ℝ) (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (viscousNumS c b d u_a u_b ρ_c ρ_d ε))
      (univ ×ˢ Ioi (0 : ℝ)) := by
  have hfn : Function.uncurry (viscousNumS c b d u_a u_b ρ_c ρ_d ε) = fun q : ℝ × ℝ ↦
      ρ_c * Real.exp (-u_a / ε) * (erfcKernel c ε q.1 q.2 - erfcKernel b ε q.1 q.2) +
        ρ_c * Real.exp (-(u_a + u_b) / ε) * (erfcKernel b ε q.1 q.2 - erfcKernel d ε q.1 q.2) +
        (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) * erfcKernel d ε q.1 q.2 := by
    ext ⟨x, t⟩
    simp [viscousNumS_def, erfcKernel_def]
  rw [hfn]
  exact ((continuousOn_const.mul ((continuousOn_erfcKernel c ε hε).sub
    (continuousOn_erfcKernel b ε hε))).add
    (continuousOn_const.mul ((continuousOn_erfcKernel b ε hε).sub
      (continuousOn_erfcKernel d ε hε)))).add
    (continuousOn_const.mul (continuousOn_erfcKernel d ε hε))

/-- Joint continuity of `(x, t) ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t` on
`ℝ × (0, ∞)` when `a ≤ b`. -/
theorem continuousOn_viscousPotentialR {a c b d u_a u_b ρ_c ρ_d ε : ℝ} (hab : a ≤ b)
    (hε : 0 < ε) :
    ContinuousOn (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε))
      (univ ×ˢ Ioi (0 : ℝ)) := by
  have hfn : Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε) = fun q : ℝ × ℝ ↦
      Function.uncurry (viscousNumS c b d u_a u_b ρ_c ρ_d ε) q /
        Function.uncurry (viscousDenom a b u_a u_b ε) q := by
    ext ⟨x, t⟩
    simp [viscousPotentialR_def]
  rw [hfn]
  exact (continuousOn_viscousNumS c b d u_a u_b ρ_c ρ_d ε hε).div
    (continuousOn_viscousDenom a b u_a u_b ε hε) fun q _ ↦ (viscousDenom_pos hab).ne'

/-- Joint a.e.-strong measurability of `viscousPotentialR` on `ℝ × (0, ∞)` for `a ≤ b`,
`ε > 0`. -/
theorem aestronglyMeasurable_viscousPotentialR {a c b d u_a u_b ρ_c ρ_d ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) :
    AEStronglyMeasurable (Function.uncurry (viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε))
      (volume.restrict (univ ×ˢ Ioi (0 : ℝ))) :=
  (continuousOn_viscousPotentialR hab hε).aestronglyMeasurable
    (MeasurableSet.univ.prod measurableSet_Ioi)

end Regularity

end Papers.arxiv_2209_07142

end

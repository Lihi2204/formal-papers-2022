module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. D. Anderson, "Dynamics of a Rotated
   Orthogonal Gravitational Wedge Billiard", arXiv:2206.04997 (v1),
   https://arxiv.org/abs/2206.04997, DOI: https://doi.org/10.1142/S0218127423501365. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2206_04997.Hamiltonian
public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# 1D and 2D Piecewise-Parabolic Bouncing Flow

Exact piecewise-parabolic 1D bouncing trajectories on `[0, ∞)` under constant acceleration and
their decoupled 2D assembly on phase space `Plane × Plane` in $\mathcal{B}_W(\theta)$.

## Main declarations

- `vmax`, `bouncePeriod`, `bouncePhase0`, `bouncePos1D`, `bounceVel1D`: 1D kinematics, continuity
  (`continuous_bouncePos1D`), initial values (`bouncePos1D_zero`, `bounceVel1D_zero_of_pos`,
  `bounceVel1D_zero_of_nonneg`, `bounceVel1D_zero_at_wall_neg`), periodicity
  (`bouncePos1D_add_period`, `bounceVel1D_add_period`), bounds (`bouncePos1D_nonneg`,
  `bouncePos1D_le`, `bounceVel1D_abs_le`), energy conservation (`bounce1D_energy`), inter-bounce
  ODE (`bouncePos1D_eq_parabola_on_Ico`, `hasDerivAt_bouncePos1D_on_Ioo`,
  `hasDerivAt_bounceVel1D_on_Ioo`), and wall hits (`bouncePos1D_eq_zero_iff`,
  `tendsto_bounceVel1D_nhdsLT_bounceTime`, `tendsto_bounceVel1D_nhdsGT_bounceTime`).
- `bounceTrajW`: 2D wedge flow with continuity (`continuous_bounceTrajW_pos`), wedge invariance
  (`bounceTrajW_mem_allowedRegion`), energy conservation (`Hx_bounceTrajW`, `Hy_bounceTrajW`,
  `billiardH_bounceTrajW`), bounds (`xTildeCoord_bounceTrajW_bounds`,
  `yTildeCoord_bounceTrajW_bounds`), interior Hamilton ODE
  (`hasDerivAt_bounceTrajW_of_not_mem_wedge`), and wall hits (`bounceTrajW_mem_wallB_iff`,
  `bounceTrajW_mem_wallA_iff`, `bouncePeriod_cos_of_mem_wallB`, `bouncePeriod_sin_of_mem_wallA`).

## Source correspondence

`manuscript_rowb_arxiv.tex` (`arXiv:2206.04997`), Section 2.3
(–) and Section 3.2.
-/

@[expose] public section

open scoped Real InnerProductSpace Topology

namespace Papers.arxiv_2206_04997

section BouncingFlow1D

/-- Maximum speed `√(2E)` at energy `E`. -/
noncomputable def vmax (E : ℝ) : ℝ := Real.sqrt (2 * E)

/-- Full bounce period `2√(2E) / g` of 1D motion on `[0, ∞)` under constant acceleration `g`. -/
noncomputable def bouncePeriod (g E : ℝ) : ℝ := 2 * Real.sqrt (2 * E) / g

/-- Time offset `(√(2E) - v₀) / g` back to the last preceding bounce instant. -/
noncomputable def bouncePhase0 (g E v₀ : ℝ) : ℝ := (Real.sqrt (2 * E) - v₀) / g

/-- Exact 1D bouncing position under constant acceleration `g > 0` on `[0, ∞)` with energy `E`
and initial velocity `v₀`. -/
noncomputable def bouncePos1D (g E v₀ t : ℝ) : ℝ :=
  let s := Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)
  (E / g) * (4 * s * (1 - s))

/-- Exact 1D bouncing velocity (right-continuous post-bounce convention) under constant
acceleration `g > 0` on `[0, ∞)` with energy `E` and initial velocity `v₀`. -/
noncomputable def bounceVel1D (g E v₀ t : ℝ) : ℝ :=
  let s := Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)
  Real.sqrt (2 * E) * (1 - 2 * s)

/-- Definitional unfolding of `vmax`. -/
lemma vmax_def (E : ℝ) : vmax E = Real.sqrt (2 * E) := rfl

/-- Definitional unfolding of `bouncePeriod`. -/
lemma bouncePeriod_def (g E : ℝ) : bouncePeriod g E = 2 * Real.sqrt (2 * E) / g := rfl

/-- Definitional unfolding of `bouncePhase0`. -/
lemma bouncePhase0_def (g E v₀ : ℝ) : bouncePhase0 g E v₀ = (Real.sqrt (2 * E) - v₀) / g := rfl

/-- Definitional unfolding of `bouncePos1D`. -/
lemma bouncePos1D_def (g E v₀ t : ℝ) :
    bouncePos1D g E v₀ t =
      (E / g) * (4 * Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) *
        (1 - Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E))) := rfl

/-- Definitional unfolding of `bounceVel1D`. -/
lemma bounceVel1D_def (g E v₀ t : ℝ) :
    bounceVel1D g E v₀ t =
      Real.sqrt (2 * E) * (1 - 2 * Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)) := rfl

/-- `vmax E > 0` whenever `E > 0`. -/
lemma vmax_pos {E : ℝ} (hE : 0 < E) : 0 < vmax E :=
  Real.sqrt_pos.2 (by positivity)

/-- `bouncePeriod g E > 0` whenever `g > 0` and `E > 0`. -/
lemma bouncePeriod_pos {g E : ℝ} (hg : 0 < g) (hE : 0 < E) : 0 < bouncePeriod g E := by
  rw [bouncePeriod_def]
  exact div_pos (mul_pos two_pos (vmax_pos hE)) hg

/-- At zero energy, `bouncePos1D` vanishes identically. -/
@[simp]
lemma bouncePos1D_zero_energy (g v₀ t : ℝ) : bouncePos1D g 0 v₀ t = 0 := by
  simp [bouncePos1D_def]

/-- At zero energy, `bounceVel1D` vanishes identically. -/
@[simp]
lemma bounceVel1D_zero_energy (g v₀ t : ℝ) : bounceVel1D g 0 v₀ t = 0 := by
  simp [bounceVel1D_def]

/-- Smooth-norm identity on `UnitAddCircle`:
`4 * fract x * (1 - fract x) = 1 - (1 - 2 * ‖(x : UnitAddCircle)‖)²`. -/
lemma four_mul_fract_mul_one_sub_fract_eq_unitAddCircle_norm (x : ℝ) :
    4 * Int.fract x * (1 - Int.fract x) = 1 - (1 - 2 * ‖(x : UnitAddCircle)‖) ^ 2 := by
  rw [UnitAddCircle.norm_eq, abs_sub_round_eq_min]
  rcases le_total (Int.fract x) (1 - Int.fract x) with h | h
  · rw [min_eq_left h]
    ring
  · rw [min_eq_right h]
    ring

/-- Representation of `bouncePos1D` via the continuous `UnitAddCircle` norm. -/
lemma bouncePos1D_eq_unitAddCircle_norm (g E v₀ t : ℝ) :
    bouncePos1D g E v₀ t =
      (E / g) * (1 - (1 - 2 *
        ‖(((t + bouncePhase0 g E v₀) / bouncePeriod g E : ℝ) : UnitAddCircle)‖) ^ 2) := by
  rw [bouncePos1D_def, four_mul_fract_mul_one_sub_fract_eq_unitAddCircle_norm]

/-- `bouncePos1D g E v₀` is continuous in `t` for all `g`, `E`, `v₀`. -/
theorem continuous_bouncePos1D (g E v₀ : ℝ) : Continuous (bouncePos1D g E v₀) := by
  have hfun : bouncePos1D g E v₀ = fun t =>
      (E / g) * (1 - (1 - 2 *
        ‖(((t + bouncePhase0 g E v₀) / bouncePeriod g E : ℝ) : UnitAddCircle)‖) ^ 2) :=
    funext (bouncePos1D_eq_unitAddCircle_norm g E v₀)
  rw [hfun]
  have hcircle : Continuous fun t : ℝ =>
      (((t + bouncePhase0 g E v₀) / bouncePeriod g E : ℝ) : UnitAddCircle) :=
    (AddCircle.continuous_mk' (1 : ℝ)).comp ((continuous_id.add continuous_const).div_const _)
  exact continuous_const.mul (continuous_const.sub ((continuous_const.sub
    (continuous_const.mul hcircle.norm)).pow 2))

/-- Velocity bound `|v₀| ≤ vmax E` from `v₀² / 2 + g z₀ = E` with `g > 0` and `z₀ ≥ 0`. -/
lemma abs_le_vmax_of_energy {g E z₀ v₀ : ℝ} (hg : 0 < g) (hz₀ : 0 ≤ z₀)
    (hE : v₀ ^ 2 / 2 + g * z₀ = E) : |v₀| ≤ vmax E := by
  have hvsq : v₀ ^ 2 ≤ 2 * E := by nlinarith [mul_nonneg hg.le hz₀]
  rw [vmax_def, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt hvsq

/-- Initial phase `bouncePhase0 g E v₀` lies in `[0, bouncePeriod g E]`. -/
lemma bouncePhase0_mem_Icc {g E z₀ v₀ : ℝ} (hg : 0 < g) (hz₀ : 0 ≤ z₀)
    (hE : v₀ ^ 2 / 2 + g * z₀ = E) :
    bouncePhase0 g E v₀ ∈ Set.Icc 0 (bouncePeriod g E) := by
  have habs := abs_le_vmax_of_energy hg hz₀ hE
  rw [vmax_def] at habs
  obtain ⟨hv1, hv2⟩ := abs_le.1 habs
  rw [bouncePhase0_def, bouncePeriod_def]
  exact ⟨div_nonneg (sub_nonneg.2 hv2) hg.le,
    div_le_div_of_nonneg_right (by linarith) hg.le⟩

/-- At `t = 0`, `bouncePos1D g E v₀ 0 = z₀` whenever `g > 0`, `z₀ ≥ 0`, and `v₀² / 2 + g z₀ = E`. -/
theorem bouncePos1D_zero {g E z₀ v₀ : ℝ} (hg : 0 < g) (hz₀ : 0 ≤ z₀)
    (hE : v₀ ^ 2 / 2 + g * z₀ = E) : bouncePos1D g E v₀ 0 = z₀ := by
  have hEnn : 0 ≤ E := by nlinarith [sq_nonneg v₀, mul_nonneg hg.le hz₀]
  rcases eq_or_lt_of_le hEnn with rfl | hEpos
  · have hz0 : z₀ = 0 := by nlinarith [sq_nonneg v₀, mul_nonneg hg.le hz₀]
    rw [hz0, bouncePos1D_zero_energy]
  · have hV : 0 < vmax E := vmax_pos hEpos
    have hVsq : vmax E ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    have htau : bouncePeriod g E = 2 * vmax E / g := rfl
    have ht0 : bouncePhase0 g E v₀ = (vmax E - v₀) / g := rfl
    have habs := abs_le_vmax_of_energy hg hz₀ hE
    obtain ⟨hv1, hv2⟩ := abs_le.1 habs
    have hratio : (0 + bouncePhase0 g E v₀) / bouncePeriod g E =
        (vmax E - v₀) / (2 * vmax E) := by
      rw [zero_add, ht0, htau]
      field_simp [hg.ne']
    rw [bouncePos1D_def, hratio]
    rcases eq_or_lt_of_le hv1 with rfl | hvgt
    · have hz0 : z₀ = 0 := by
        have hsq : (-vmax E) ^ 2 = 2 * E := by rw [neg_sq, hVsq]
        nlinarith
      have h1 : (-vmax E) = -vmax E := rfl
      have hdiv : (vmax E - -vmax E) / (2 * vmax E) = 1 := by
        field_simp [hV.ne']
        ring
      rw [hdiv, Int.fract_one, hz0]
      ring
    · have hx0 : (vmax E - v₀) / (2 * vmax E) ∈ Set.Ico 0 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 hv2) (by positivity), ?_⟩
        rw [div_lt_one (by positivity)]
        linarith
      rw [Int.fract_eq_self.2 hx0]
      have hz_formula : g * z₀ = (2 * E - v₀ ^ 2) / 2 := by linarith
      field_simp [hg.ne', hV.ne']
      nlinarith [hVsq]

/-- At `t = 0`, `bounceVel1D g E v₀ 0 = v₀` whenever `v₀ ≠ -vmax E`. -/
theorem bounceVel1D_zero_of_ne_neg_vmax {g E z₀ v₀ : ℝ} (hg : 0 < g) (hEpos : 0 < E)
    (hz₀ : 0 ≤ z₀) (hE : v₀ ^ 2 / 2 + g * z₀ = E) (hv : v₀ ≠ -vmax E) :
    bounceVel1D g E v₀ 0 = v₀ := by
  have hV : 0 < vmax E := vmax_pos hEpos
  obtain ⟨hv1, hv2⟩ := abs_le.1 (abs_le_vmax_of_energy hg hz₀ hE)
  have hvgt : -vmax E < v₀ := lt_of_le_of_ne hv1 hv.symm
  have hratio : (0 + bouncePhase0 g E v₀) / bouncePeriod g E =
      (vmax E - v₀) / (2 * vmax E) := by
    rw [zero_add, bouncePhase0_def, bouncePeriod_def, vmax_def]
    field_simp [hg.ne']
  have hx0 : (vmax E - v₀) / (2 * vmax E) ∈ Set.Ico 0 1 := by
    refine ⟨div_nonneg (sub_nonneg.2 hv2) (by positivity), ?_⟩
    rw [div_lt_one (by positivity)]
    linarith
  rw [bounceVel1D_def, hratio, Int.fract_eq_self.2 hx0, ← vmax_def]
  field_simp [hV.ne']
  ring

/-- At `t = 0`, `bounceVel1D g E v₀ 0 = v₀` whenever initial height `z₀ > 0`. -/
theorem bounceVel1D_zero_of_pos {g E z₀ v₀ : ℝ} (hg : 0 < g) (hz₀ : 0 < z₀)
    (hE : v₀ ^ 2 / 2 + g * z₀ = E) : bounceVel1D g E v₀ 0 = v₀ := by
  have hEpos : 0 < E := by nlinarith [sq_nonneg v₀, mul_pos hg hz₀]
  refine bounceVel1D_zero_of_ne_neg_vmax hg hEpos hz₀.le hE ?_
  intro hneg
  have hVsq : vmax E ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  have hvsq : v₀ ^ 2 = 2 * E := by rw [hneg, neg_sq, hVsq]
  nlinarith [mul_pos hg hz₀]

/-- At `t = 0`, `bounceVel1D g E v₀ 0 = v₀` whenever initial velocity `v₀ ≥ 0`. -/
theorem bounceVel1D_zero_of_nonneg {g E z₀ v₀ : ℝ} (hg : 0 < g) (hz₀ : 0 ≤ z₀) (hv₀ : 0 ≤ v₀)
    (hE : v₀ ^ 2 / 2 + g * z₀ = E) : bounceVel1D g E v₀ 0 = v₀ := by
  have hEnn : 0 ≤ E := by nlinarith [sq_nonneg v₀, mul_nonneg hg.le hz₀]
  rcases eq_or_lt_of_le hEnn with rfl | hEpos
  · have hv0 : v₀ = 0 := by nlinarith [sq_nonneg v₀, mul_nonneg hg.le hz₀]
    rw [hv0, bounceVel1D_zero_energy]
  · refine bounceVel1D_zero_of_ne_neg_vmax hg hEpos hz₀ hE ?_
    have hV : 0 < vmax E := vmax_pos hEpos
    linarith

/-- At `t = 0` on the wall (`z₀ = 0`) with inward/nonpositive velocity `v₀ ≤ 0`, `bounceVel1D`
reflects to `-v₀ = vmax E`. -/
theorem bounceVel1D_zero_at_wall_neg {g E v₀ : ℝ} (hg : 0 < g) (hEpos : 0 ≤ E)
    (hE : v₀ ^ 2 / 2 = E) (hv : v₀ ≤ 0) : bounceVel1D g E v₀ 0 = -v₀ := by
  rcases eq_or_lt_of_le hEpos with rfl | hEgt
  · have hv0 : v₀ = 0 := by nlinarith [sq_nonneg v₀]
    rw [hv0, bounceVel1D_zero_energy, neg_zero]
  · have hV : 0 < vmax E := vmax_pos hEgt
    have hVsq : vmax E ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
    have hv_eq : v₀ = -vmax E := by
      have hsq : v₀ ^ 2 = vmax E ^ 2 := by linarith
      nlinarith
    have hratio : (0 + bouncePhase0 g E v₀) / bouncePeriod g E = 1 := by
      rw [zero_add, bouncePhase0_def, bouncePeriod_def, ← vmax_def, hv_eq]
      field_simp [hg.ne', hV.ne']
      ring
    rw [bounceVel1D_def, hratio, Int.fract_one, ← vmax_def, hv_eq]
    ring

/-- Periodicity of `bouncePos1D` with period `bouncePeriod g E`. -/
theorem bouncePos1D_add_period {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) :
    bouncePos1D g E v₀ (t + bouncePeriod g E) = bouncePos1D g E v₀ t := by
  have htau : bouncePeriod g E ≠ 0 := (bouncePeriod_pos hg hE).ne'
  have harg : (t + bouncePeriod g E + bouncePhase0 g E v₀) / bouncePeriod g E =
      (t + bouncePhase0 g E v₀) / bouncePeriod g E + 1 := by
    field_simp [htau]
    ring
  rw [bouncePos1D_def, bouncePos1D_def, harg, Int.fract_add_one]

/-- Periodicity of `bounceVel1D` with period `bouncePeriod g E`. -/
theorem bounceVel1D_add_period {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) :
    bounceVel1D g E v₀ (t + bouncePeriod g E) = bounceVel1D g E v₀ t := by
  have htau : bouncePeriod g E ≠ 0 := (bouncePeriod_pos hg hE).ne'
  have harg : (t + bouncePeriod g E + bouncePhase0 g E v₀) / bouncePeriod g E =
      (t + bouncePhase0 g E v₀) / bouncePeriod g E + 1 := by
    field_simp [htau]
    ring
  rw [bounceVel1D_def, bounceVel1D_def, harg, Int.fract_add_one]

/-- Nonnegativity `0 ≤ bouncePos1D g E v₀ t` for `g > 0` and `E ≥ 0`. -/
theorem bouncePos1D_nonneg {g E : ℝ} (hg : 0 < g) (hE : 0 ≤ E) (v₀ t : ℝ) :
    0 ≤ bouncePos1D g E v₀ t := by
  rw [bouncePos1D_def]
  have hs0 : 0 ≤ Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) := Int.fract_nonneg _
  have hs1 : Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) < 1 := Int.fract_lt_one _
  exact mul_nonneg (div_nonneg hE hg.le)
    (mul_nonneg (mul_nonneg (by norm_num) hs0) (sub_nonneg.2 hs1.le))

/-- Upper bound `bouncePos1D g E v₀ t ≤ E / g` for `g > 0` and `E ≥ 0`. -/
theorem bouncePos1D_le {g E : ℝ} (hg : 0 < g) (hE : 0 ≤ E) (v₀ t : ℝ) :
    bouncePos1D g E v₀ t ≤ E / g := by
  rw [bouncePos1D_def]
  set s := Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)
  have h4s : 4 * s * (1 - s) ≤ 1 := by nlinarith [sq_nonneg (1 - 2 * s)]
  simpa using mul_le_mul_of_nonneg_left h4s (div_nonneg hE hg.le)

/-- Velocity bound `|bounceVel1D g E v₀ t| ≤ vmax E`. -/
theorem bounceVel1D_abs_le (g E v₀ t : ℝ) :
    |bounceVel1D g E v₀ t| ≤ vmax E := by
  rw [bounceVel1D_def, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), ← vmax_def]
  have hs0 : 0 ≤ Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) := Int.fract_nonneg _
  have hs1 : Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) < 1 := Int.fract_lt_one _
  have h12 : |1 - 2 * Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith
  simpa [vmax_def] using mul_le_mul_of_nonneg_left h12 (Real.sqrt_nonneg (2 * E))

/-- Exact conservation of 1D mechanical energy `v² / 2 + g z = E` at all times `t : ℝ`. -/
theorem bounce1D_energy {g E : ℝ} (hg : g ≠ 0) (hE : 0 ≤ E) (v₀ t : ℝ) :
    bounceVel1D g E v₀ t ^ 2 / 2 + g * bouncePos1D g E v₀ t = E := by
  rw [bounceVel1D_def, bouncePos1D_def]
  set s := Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E)
  have hsq : Real.sqrt (2 * E) ^ 2 = 2 * E := Real.sq_sqrt (by positivity)
  rw [mul_pow, hsq]
  field_simp [hg]
  ring

/-- `bouncePos1D` hits zero at `t` iff `((t + t₀) / τ : UnitAddCircle) = 0`. -/
theorem bouncePos1D_eq_zero_iff_unitAddCircle {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) :
    bouncePos1D g E v₀ t = 0 ↔
      (((t + bouncePhase0 g E v₀) / bouncePeriod g E : ℝ) : UnitAddCircle) = 0 := by
  rw [bouncePos1D_def]
  set x := (t + bouncePhase0 g E v₀) / bouncePeriod g E
  have hEg : E / g ≠ 0 := (div_pos hE hg).ne'
  have hs1 : 1 - Int.fract x ≠ 0 := sub_ne_zero.2 (Int.fract_lt_one x).ne'
  rw [mul_eq_zero, or_iff_right hEg, mul_eq_zero, or_iff_left hs1, mul_eq_zero,
    or_iff_right (by norm_num), Int.fract_eq_zero_iff, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simp [hk]⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa using hk⟩

/-- `bouncePos1D g E v₀ t = 0` iff `t + bouncePhase0 g E v₀` is an integer multiple of
`bouncePeriod g E`. -/
theorem bouncePos1D_eq_zero_iff {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ t : ℝ) :
    bouncePos1D g E v₀ t = 0 ↔
      ∃ k : ℤ, t + bouncePhase0 g E v₀ = k * bouncePeriod g E := by
  rw [bouncePos1D_eq_zero_iff_unitAddCircle hg hE, AddCircle.coe_eq_zero_iff]
  have htau : bouncePeriod g E ≠ 0 := (bouncePeriod_pos hg hE).ne'
  constructor <;> rintro ⟨k, hk⟩ <;> refine ⟨k, ?_⟩
  · rw [zsmul_eq_mul, mul_one] at hk
    exact (div_eq_iff htau).1 hk.symm
  · rw [zsmul_eq_mul, mul_one, eq_comm, div_eq_iff htau]
    exact hk

private lemma fract_on_bounce_interval {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Ico (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀)) :
    Int.fract ((t + bouncePhase0 g E v₀) / bouncePeriod g E) =
      (t - (k * bouncePeriod g E - bouncePhase0 g E v₀)) / bouncePeriod g E := by
  have htau : 0 < bouncePeriod g E := bouncePeriod_pos hg hE
  have hfloor : ⌊(t + bouncePhase0 g E v₀) / bouncePeriod g E⌋ = k := by
    rw [Int.floor_eq_iff]
    constructor
    · rw [le_div_iff₀ htau]
      linarith [ht.1]
    · rw [div_lt_iff₀ htau]
      linarith [ht.2]
  rw [Int.fract, hfloor]
  field_simp [htau.ne']
  ring

/-- On each half-open inter-bounce interval `[k τ - t₀, (k + 1) τ - t₀)`, `bouncePos1D` equals
the exact free-flight parabola from `t_k = k τ - t₀`. -/
theorem bouncePos1D_eq_parabola_on_Ico {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Ico (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀)) :
    bouncePos1D g E v₀ t =
      Real.sqrt (2 * E) * (t - (k * bouncePeriod g E - bouncePhase0 g E v₀)) -
        g / 2 * (t - (k * bouncePeriod g E - bouncePhase0 g E v₀)) ^ 2 := by
  rw [bouncePos1D_def, fract_on_bounce_interval hg hE v₀ k ht]
  have hV : Real.sqrt (2 * E) ≠ 0 := (vmax_pos hE).ne'
  have hE2 : E = Real.sqrt (2 * E) ^ 2 / 2 := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have htau : bouncePeriod g E = 2 * Real.sqrt (2 * E) / g := rfl
  rw [htau]
  nth_rw 1 [hE2]
  field_simp [hg.ne', hV]
  ring

/-- On each half-open inter-bounce interval `[k τ - t₀, (k + 1) τ - t₀)`, `bounceVel1D` is linear
with slope `-g` starting at `√(2E)`. -/
theorem bounceVel1D_eq_linear_on_Ico {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Ico (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀)) :
    bounceVel1D g E v₀ t =
      Real.sqrt (2 * E) - g * (t - (k * bouncePeriod g E - bouncePhase0 g E v₀)) := by
  rw [bounceVel1D_def, fract_on_bounce_interval hg hE v₀ k ht]
  have hV : Real.sqrt (2 * E) ≠ 0 := (vmax_pos hE).ne'
  have htau : bouncePeriod g E = 2 * Real.sqrt (2 * E) / g := rfl
  rw [htau]
  field_simp [hg.ne', hV]

/-- Between consecutive bounce instants, `bouncePos1D` has derivative `bounceVel1D`. -/
theorem hasDerivAt_bouncePos1D_on_Ioo {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Ioo (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀)) :
    HasDerivAt (bouncePos1D g E v₀) (bounceVel1D g E v₀ t) t := by
  let t0 := k * bouncePeriod g E - bouncePhase0 g E v₀
  have hev : bouncePos1D g E v₀ =ᶠ[𝓝 t] fun τ =>
      Real.sqrt (2 * E) * (τ - t0) - g / 2 * (τ - t0) ^ 2 := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact bouncePos1D_eq_parabola_on_Ico hg hE v₀ k ⟨hτ.1.le, hτ.2⟩
  have hvel : bounceVel1D g E v₀ t = Real.sqrt (2 * E) - g * (t - t0) :=
    bounceVel1D_eq_linear_on_Ico hg hE v₀ k ⟨ht.1.le, ht.2⟩
  rw [hvel]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd : HasDerivAt (fun τ => Real.sqrt (2 * E) * (τ - t0) - g / 2 * (τ - t0) ^ 2)
      (Real.sqrt (2 * E) * 1 - g / 2 * (2 * (t - t0) ^ (2 - 1) * 1)) t := by
    have hsub : HasDerivAt (fun τ : ℝ => τ - t0) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t0
    exact (hsub.const_mul _).sub ((hsub.pow 2).const_mul _)
  convert hd using 1
  ring

/-- Between consecutive bounce instants, `bounceVel1D` has derivative `-g`. -/
theorem hasDerivAt_bounceVel1D_on_Ioo {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ)
    {t : ℝ} (ht : t ∈ Set.Ioo (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀)) :
    HasDerivAt (bounceVel1D g E v₀) (-g) t := by
  let t0 := k * bouncePeriod g E - bouncePhase0 g E v₀
  have hev : bounceVel1D g E v₀ =ᶠ[𝓝 t] fun τ => Real.sqrt (2 * E) - g * (τ - t0) := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with τ hτ
    exact bounceVel1D_eq_linear_on_Ico hg hE v₀ k ⟨hτ.1.le, hτ.2⟩
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  have hd : HasDerivAt (fun τ => Real.sqrt (2 * E) - g * (τ - t0)) (0 - g * 1) t :=
    (hasDerivAt_const t _).sub (((hasDerivAt_id t).sub_const t0).const_mul g)
  simpa using hd

/-- At each bounce instant `t_k = k * bouncePeriod g E - bouncePhase0 g E v₀`, `bouncePos1D = 0`.
-/
theorem bouncePos1D_at_bounceTime {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ) :
    bouncePos1D g E v₀ (k * bouncePeriod g E - bouncePhase0 g E v₀) = 0 := by
  rw [bouncePos1D_eq_zero_iff hg hE]
  exact ⟨k, by ring⟩

/-- At each bounce instant `t_k`, the post-bounce velocity equals `+vmax E`. -/
theorem bounceVel1D_at_bounceTime {g E : ℝ} (hg : 0 < g) (hE : 0 < E) (v₀ : ℝ) (k : ℤ) :
    bounceVel1D g E v₀ (k * bouncePeriod g E - bouncePhase0 g E v₀) = vmax E := by
  have htau : 0 < bouncePeriod g E := bouncePeriod_pos hg hE
  have hmem : k * bouncePeriod g E - bouncePhase0 g E v₀ ∈
      Set.Ico (k * bouncePeriod g E - bouncePhase0 g E v₀)
        ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀) :=
    ⟨le_rfl, by linarith⟩
  rw [bounceVel1D_eq_linear_on_Ico hg hE v₀ k hmem, sub_self, mul_zero, sub_zero, vmax_def]

/-- Pre-bounce left limit of `bounceVel1D` at bounce instant `t_k` is `-vmax E` (elastic reflection
into `+vmax E`). -/
theorem tendsto_bounceVel1D_nhdsLT_bounceTime {g E : ℝ} (hg : 0 < g) (hE : 0 < E)
    (v₀ : ℝ) (k : ℤ) :
    Filter.Tendsto (bounceVel1D g E v₀)
      (𝓝[<] (k * bouncePeriod g E - bouncePhase0 g E v₀)) (𝓝 (-vmax E)) := by
  have htau : 0 < bouncePeriod g E := bouncePeriod_pos hg hE
  let tk := k * bouncePeriod g E - bouncePhase0 g E v₀
  let tprev := (k - 1 : ℤ) * bouncePeriod g E - bouncePhase0 g E v₀
  have hlt : tprev < tk := by
    dsimp [tprev, tk]
    push_cast
    linarith
  have hev : bounceVel1D g E v₀ =ᶠ[𝓝[<] tk] fun τ => Real.sqrt (2 * E) - g * (τ - tprev) := by
    filter_upwards [Ioo_mem_nhdsLT hlt] with τ hτ
    have hmem : τ ∈ Set.Ico tprev (((k - 1 : ℤ) + 1) * bouncePeriod g E - bouncePhase0 g E v₀) := by
      refine ⟨hτ.1.le, ?_⟩
      simpa [tk, sub_add_cancel] using hτ.2
    exact bounceVel1D_eq_linear_on_Ico hg hE v₀ (k - 1) hmem
  have hlim : Filter.Tendsto (fun τ => Real.sqrt (2 * E) - g * (τ - tprev)) (𝓝[<] tk)
      (𝓝 (-vmax E)) := by
    have hval : Real.sqrt (2 * E) - g * (tk - tprev) = -vmax E := by
      have hdiff : tk - tprev = bouncePeriod g E := by
        dsimp [tk, tprev]
        push_cast
        ring
      rw [hdiff, bouncePeriod_def, vmax_def]
      field_simp [hg.ne']
      ring
    rw [← hval]
    exact (((continuous_const.sub (continuous_const.mul
      (continuous_id.sub continuous_const))).tendsto tk).mono_left nhdsWithin_le_nhds)
  exact hlim.congr' hev.symm

/-- Post-bounce right limit of `bounceVel1D` at bounce instant `t_k` is `+vmax E`. -/
theorem tendsto_bounceVel1D_nhdsGT_bounceTime {g E : ℝ} (hg : 0 < g) (hE : 0 < E)
    (v₀ : ℝ) (k : ℤ) :
    Filter.Tendsto (bounceVel1D g E v₀)
      (𝓝[>] (k * bouncePeriod g E - bouncePhase0 g E v₀)) (𝓝 (vmax E)) := by
  have htau : 0 < bouncePeriod g E := bouncePeriod_pos hg hE
  let tk := k * bouncePeriod g E - bouncePhase0 g E v₀
  let tnext := (k + 1) * bouncePeriod g E - bouncePhase0 g E v₀
  have hlt : tk < tnext := by
    dsimp [tk, tnext]
    linarith
  have hev : bounceVel1D g E v₀ =ᶠ[𝓝[>] tk] fun τ => Real.sqrt (2 * E) - g * (τ - tk) := by
    filter_upwards [Ioo_mem_nhdsGT hlt] with τ hτ
    exact bounceVel1D_eq_linear_on_Ico hg hE v₀ k ⟨hτ.1.le, hτ.2⟩
  have hlim : Filter.Tendsto (fun τ => Real.sqrt (2 * E) - g * (τ - tk)) (𝓝[>] tk)
      (𝓝 (vmax E)) := by
    have hval : Real.sqrt (2 * E) - g * (tk - tk) = vmax E := by simp [vmax_def]
    rw [← hval]
    exact (((continuous_const.sub (continuous_const.mul
      (continuous_id.sub continuous_const))).tendsto tk).mono_left nhdsWithin_le_nhds)
  exact hlim.congr' hev.symm

end BouncingFlow1D

section BouncingTrajectories

/-- Assembled 2D bouncing trajectory in the wedge `allowedRegion θ`, coupling two independent 1D
bouncing flows along `erW θ` (acceleration `cos θ`, energy `Hx θ z₀`) and `eθW θ` (acceleration
`sin θ`, energy `Hy θ z₀`). -/
noncomputable def bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) : Plane × Plane :=
  let xt := bouncePos1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t
  let yt := bouncePos1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t
  let ut := bounceVel1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t
  let wt := bounceVel1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t
  (xt • erW θ + yt • eθW θ, ut • erW θ + wt • eθW θ)

/-- Definitional unfolding of `bounceTrajW`. -/
lemma bounceTrajW_def (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    bounceTrajW θ z₀ t =
      (bouncePos1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t • erW θ +
          bouncePos1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t • eθW θ,
        bounceVel1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t • erW θ +
          bounceVel1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t • eθW θ) := rfl

/-- First $\mathcal{B}_W(\theta)$ position coordinate of `bounceTrajW`. -/
lemma xTildeCoord_bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    xTildeCoord θ (bounceTrajW θ z₀ t).1 =
      bouncePos1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t :=
  xTildeCoord_smul_erW_add_smul_eθW θ _ _

/-- Second $\mathcal{B}_W(\theta)$ position coordinate of `bounceTrajW`. -/
lemma yTildeCoord_bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    yTildeCoord θ (bounceTrajW θ z₀ t).1 =
      bouncePos1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t :=
  yTildeCoord_smul_erW_add_smul_eθW θ _ _

/-- First $\mathcal{B}_W(\theta)$ momentum coordinate of `bounceTrajW`. -/
lemma uTildeCoord_bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    uTildeCoord θ (bounceTrajW θ z₀ t).2 =
      bounceVel1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t :=
  uTildeCoord_smul_erW_add_smul_eθW θ _ _

/-- Second $\mathcal{B}_W(\theta)$ momentum coordinate of `bounceTrajW`. -/
lemma wTildeCoord_bounceTrajW (θ : ℝ) (z₀ : Plane × Plane) (t : ℝ) :
    wTildeCoord θ (bounceTrajW θ z₀ t).2 =
      bounceVel1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t :=
  wTildeCoord_smul_erW_add_smul_eθW θ _ _

/-- Spatial continuity of `bounceTrajW` for all times `t : ℝ`. -/
theorem continuous_bounceTrajW_pos (θ : ℝ) (z₀ : Plane × Plane) :
    Continuous (fun t => (bounceTrajW θ z₀ t).1) :=
  ((continuous_bouncePos1D _ _ _).smul continuous_const).add
    ((continuous_bouncePos1D _ _ _).smul continuous_const)

/-- Initial position of `bounceTrajW` at `t = 0` matches `z₀.1`. -/
theorem bounceTrajW_zero_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) :
    (bounceTrajW θ z₀ 0).1 = z₀.1 := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hxy := (mem_allowedRegion_iff_xTilde_yTilde hθ z₀.1).1 hz₀
  have hx0 : bouncePos1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) 0 =
      xTildeCoord θ z₀.1 :=
    bouncePos1D_zero hc hxy.1 (by rw [Hx_def, mul_comm (xTildeCoord θ z₀.1)])
  have hy0 : bouncePos1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) 0 =
      yTildeCoord θ z₀.1 :=
    bouncePos1D_zero hs hxy.2 (by rw [Hy_def, mul_comm (yTildeCoord θ z₀.1)])
  rw [bounceTrajW_def, hx0, hy0, ← plane_eq_xTilde_yTilde]

/-- Full initial state `bounceTrajW θ z₀ 0 = z₀` when starting strictly in the wedge interior. -/
theorem bounceTrajW_zero_of_mem_allowedRegion_diff_wedge {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) {z₀ : Plane × Plane}
    (hz₀ : z₀.1 ∈ allowedRegion θ \ wedge θ) :
    bounceTrajW θ z₀ 0 = z₀ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hxy := (mem_allowedRegion_iff_xTilde_yTilde hθ z₀.1).1 hz₀.1
  have hnot : ¬(xTildeCoord θ z₀.1 = 0 ∨ yTildeCoord θ z₀.1 = 0) := by
    intro hzero
    apply hz₀.2
    exact (mem_wedge_iff_xTilde_yTilde hθ z₀.1).2 ⟨hxy.1, hxy.2, hzero⟩
  push Not at hnot
  have hxpos : 0 < xTildeCoord θ z₀.1 := lt_of_le_of_ne hxy.1 (Ne.symm hnot.1)
  have hypos : 0 < yTildeCoord θ z₀.1 := lt_of_le_of_ne hxy.2 (Ne.symm hnot.2)
  have hu0 : bounceVel1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) 0 =
      uTildeCoord θ z₀.2 :=
    bounceVel1D_zero_of_pos hc hxpos (by rw [Hx_def, mul_comm (xTildeCoord θ z₀.1)])
  have hw0 : bounceVel1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) 0 =
      wTildeCoord θ z₀.2 :=
    bounceVel1D_zero_of_pos hs hypos (by rw [Hy_def, mul_comm (yTildeCoord θ z₀.1)])
  refine Prod.ext (bounceTrajW_zero_pos hθ hz₀.1) ?_
  rw [bounceTrajW_def, hu0, hw0, ← plane_eq_uTilde_wTilde]

/-- Full initial state `bounceTrajW θ z₀ 0 = z₀` for nonnegative wall-frame initial velocities. -/
theorem bounceTrajW_zero_of_nonneg_vels {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ)
    (hu : 0 ≤ uTildeCoord θ z₀.2) (hw : 0 ≤ wTildeCoord θ z₀.2) :
    bounceTrajW θ z₀ 0 = z₀ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hxy := (mem_allowedRegion_iff_xTilde_yTilde hθ z₀.1).1 hz₀
  have hu0 : bounceVel1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) 0 =
      uTildeCoord θ z₀.2 :=
    bounceVel1D_zero_of_nonneg hc hxy.1 hu (by rw [Hx_def, mul_comm (xTildeCoord θ z₀.1)])
  have hw0 : bounceVel1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) 0 =
      wTildeCoord θ z₀.2 :=
    bounceVel1D_zero_of_nonneg hs hxy.2 hw (by rw [Hy_def, mul_comm (yTildeCoord θ z₀.1)])
  refine Prod.ext (bounceTrajW_zero_pos hθ hz₀) ?_
  rw [bounceTrajW_def, hu0, hw0, ← plane_eq_uTilde_wTilde]

/-- Forward/backward invariance of `allowedRegion θ` under `bounceTrajW`. -/
theorem bounceTrajW_mem_allowedRegion {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    (bounceTrajW θ z₀ t).1 ∈ allowedRegion θ := by
  rw [mem_allowedRegion_iff_xTilde_yTilde hθ, xTildeCoord_bounceTrajW, yTildeCoord_bounceTrajW]
  exact ⟨bouncePos1D_nonneg (cos_pos_of_mem_Ioo_pi_div_two hθ)
      (Hx_nonneg_of_mem_allowedRegion hθ hz₀) _ _,
    bouncePos1D_nonneg (sin_pos_of_mem_Ioo_pi_div_two hθ)
      (Hy_nonneg_of_mem_allowedRegion hθ hz₀) _ _⟩

/-- Conservation of `Hx θ` along `bounceTrajW`. -/
theorem Hx_bounceTrajW {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    Hx θ (bounceTrajW θ z₀ t) = Hx θ z₀ := by
  rw [Hx_def, uTildeCoord_bounceTrajW, xTildeCoord_bounceTrajW,
    mul_comm (bouncePos1D _ _ _ _) (Real.cos θ)]
  exact bounce1D_energy (cos_ne_zero_of_mem_Ioo_pi_div_two hθ)
    (Hx_nonneg_of_mem_allowedRegion hθ hz₀) (uTildeCoord θ z₀.2) t

/-- Conservation of `Hy θ` along `bounceTrajW`. -/
theorem Hy_bounceTrajW {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    Hy θ (bounceTrajW θ z₀ t) = Hy θ z₀ := by
  rw [Hy_def, wTildeCoord_bounceTrajW, yTildeCoord_bounceTrajW,
    mul_comm (bouncePos1D _ _ _ _) (Real.sin θ)]
  exact bounce1D_energy (sin_ne_zero_of_mem_Ioo_pi_div_two hθ)
    (Hy_nonneg_of_mem_allowedRegion hθ hz₀) (wTildeCoord θ z₀.2) t

/-- Conservation of total energy `billiardH` along `bounceTrajW`. -/
theorem billiardH_bounceTrajW {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    billiardH (bounceTrajW θ z₀ t) = billiardH z₀ := by
  rw [billiardH_eq_Hx_add_Hy θ, billiardH_eq_Hx_add_Hy θ, Hx_bounceTrajW hθ hz₀ t,
    Hy_bounceTrajW hθ hz₀ t]

/-- Componentwise and total configuration-space bounds along `bounceTrajW` in the `\tilde{x}`
direction. -/
theorem xTildeCoord_bounceTrajW_bounds {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    0 ≤ xTildeCoord θ (bounceTrajW θ z₀ t).1 ∧
      xTildeCoord θ (bounceTrajW θ z₀ t).1 ≤ Hx θ z₀ / Real.cos θ ∧
      Hx θ z₀ / Real.cos θ ≤ billiardH z₀ / Real.cos θ := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hHx := Hx_nonneg_of_mem_allowedRegion hθ hz₀
  refine ⟨?_, ?_, ?_⟩
  · rw [xTildeCoord_bounceTrajW]
    exact bouncePos1D_nonneg hc hHx _ _
  · rw [xTildeCoord_bounceTrajW]
    exact bouncePos1D_le hc hHx _ _
  · exact div_le_div_of_nonneg_right (Hx_le_billiardH_of_mem_allowedRegion hθ hz₀) hc.le

/-- Componentwise and total configuration-space bounds along `bounceTrajW` in the `\tilde{y}`
direction. -/
theorem yTildeCoord_bounceTrajW_bounds {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (t : ℝ) :
    0 ≤ yTildeCoord θ (bounceTrajW θ z₀ t).1 ∧
      yTildeCoord θ (bounceTrajW θ z₀ t).1 ≤ Hy θ z₀ / Real.sin θ ∧
      Hy θ z₀ / Real.sin θ ≤ billiardH z₀ / Real.sin θ := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hHy := Hy_nonneg_of_mem_allowedRegion hθ hz₀
  refine ⟨?_, ?_, ?_⟩
  · rw [yTildeCoord_bounceTrajW]
    exact bouncePos1D_nonneg hs hHy _ _
  · rw [yTildeCoord_bounceTrajW]
    exact bouncePos1D_le hs hHy _ _
  · exact div_le_div_of_nonneg_right (Hy_le_billiardH_of_mem_allowedRegion hθ hz₀) hs.le

/-- Left-wall collision times along `bounceTrajW` when `Hx θ z₀ > 0`. -/
theorem bounceTrajW_mem_wallB_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (hHx : 0 < Hx θ z₀) (t : ℝ) :
    (bounceTrajW θ z₀ t).1 ∈ wallB θ ↔
      ∃ k : ℤ, t + bouncePhase0 (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) =
        k * bouncePeriod (Real.cos θ) (Hx θ z₀) := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hreg := bounceTrajW_mem_allowedRegion hθ hz₀ t
  have hy : 0 ≤ yTildeCoord θ (bounceTrajW θ z₀ t).1 :=
    ((mem_allowedRegion_iff_xTilde_yTilde hθ _).1 hreg).2
  rw [mem_wallB_iff_xTilde_yTilde hθ, and_iff_left hy, xTildeCoord_bounceTrajW,
    bouncePos1D_eq_zero_iff hc hHx]

/-- Right-wall collision times along `bounceTrajW` when `Hy θ z₀ > 0`. -/
theorem bounceTrajW_mem_wallA_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) (hHy : 0 < Hy θ z₀) (t : ℝ) :
    (bounceTrajW θ z₀ t).1 ∈ wallA θ ↔
      ∃ k : ℤ, t + bouncePhase0 (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) =
        k * bouncePeriod (Real.sin θ) (Hy θ z₀) := by
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hreg := bounceTrajW_mem_allowedRegion hθ hz₀ t
  have hx : 0 ≤ xTildeCoord θ (bounceTrajW θ z₀ t).1 :=
    ((mem_allowedRegion_iff_xTilde_yTilde hθ _).1 hreg).1
  rw [mem_wallA_iff_xTilde_yTilde hθ, and_iff_right hx, yTildeCoord_bounceTrajW,
    bouncePos1D_eq_zero_iff hs hHy]

private lemma mem_Ioo_bounce_of_pos {g E : ℝ} (hg : 0 < g) (hEnn : 0 ≤ E) (v₀ t : ℝ)
    (hpos : 0 < bouncePos1D g E v₀ t) :
    0 < E ∧ ∃ k : ℤ, t ∈ Set.Ioo (k * bouncePeriod g E - bouncePhase0 g E v₀)
      ((k + 1) * bouncePeriod g E - bouncePhase0 g E v₀) := by
  have hE : 0 < E := by
    rcases eq_or_lt_of_le hEnn with rfl | hE
    · simp at hpos
    · exact hE
  have htau : 0 < bouncePeriod g E := bouncePeriod_pos hg hE
  set x := (t + bouncePhase0 g E v₀) / bouncePeriod g E
  have hne : Int.fract x ≠ 0 := by
    intro h0
    rw [bouncePos1D_def, h0, mul_zero, zero_mul, mul_zero] at hpos
    exact lt_irrefl 0 hpos
  have hfloor_lt : (⌊x⌋ : ℝ) < x := (Int.floor_lt_self_iff).2 fun ⟨k, hk⟩ =>
    hne (by rw [← hk, Int.fract_intCast])
  have hlt_succ : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
  refine ⟨hE, ⌊x⌋, ?_, ?_⟩
  · have := (lt_div_iff₀ htau).1 hfloor_lt
    linarith
  · have := (div_lt_iff₀ htau).1 hlt_succ
    linarith

/-- Whenever `bounceTrajW θ z₀ t` lies in the interior `allowedRegion θ \ wedge θ`, it satisfies
Hamilton's ODE `X_H` for `billiardH`. -/
theorem hasDerivAt_bounceTrajW_of_not_mem_wedge {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ allowedRegion θ) {t : ℝ}
    (ht : (bounceTrajW θ z₀ t).1 ∉ wedge θ) :
    HasDerivAt (bounceTrajW θ z₀)
      ((TauCeti.stdSymplecticForm (V := Plane)).hamiltonianVectorField billiardH
        (bounceTrajW θ z₀ t)) t := by
  have hc := cos_pos_of_mem_Ioo_pi_div_two hθ
  have hs := sin_pos_of_mem_Ioo_pi_div_two hθ
  have hreg := bounceTrajW_mem_allowedRegion hθ hz₀ t
  have hxy := (mem_allowedRegion_iff_xTilde_yTilde hθ _).1 hreg
  have hnot : ¬(xTildeCoord θ (bounceTrajW θ z₀ t).1 = 0 ∨
      yTildeCoord θ (bounceTrajW θ z₀ t).1 = 0) := fun h =>
    ht ((mem_wedge_iff_xTilde_yTilde hθ _).2 ⟨hxy.1, hxy.2, h⟩)
  push Not at hnot
  have hxp : 0 < bouncePos1D (Real.cos θ) (Hx θ z₀) (uTildeCoord θ z₀.2) t := by
    rw [← xTildeCoord_bounceTrajW]
    exact lt_of_le_of_ne hxy.1 (Ne.symm hnot.1)
  have hyp : 0 < bouncePos1D (Real.sin θ) (Hy θ z₀) (wTildeCoord θ z₀.2) t := by
    rw [← yTildeCoord_bounceTrajW]
    exact lt_of_le_of_ne hxy.2 (Ne.symm hnot.2)
  obtain ⟨hHx, kx, hkx⟩ := mem_Ioo_bounce_of_pos hc (Hx_nonneg_of_mem_allowedRegion hθ hz₀)
    (uTildeCoord θ z₀.2) t hxp
  obtain ⟨hHy, ky, hky⟩ := mem_Ioo_bounce_of_pos hs (Hy_nonneg_of_mem_allowedRegion hθ hz₀)
    (wTildeCoord θ z₀.2) t hyp
  have hdx := hasDerivAt_bouncePos1D_on_Ioo hc hHx (uTildeCoord θ z₀.2) kx hkx
  have hdy := hasDerivAt_bouncePos1D_on_Ioo hs hHy (wTildeCoord θ z₀.2) ky hky
  have hdu := hasDerivAt_bounceVel1D_on_Ioo hc hHx (uTildeCoord θ z₀.2) kx hkx
  have hdw := hasDerivAt_bounceVel1D_on_Ioo hs hHy (wTildeCoord θ z₀.2) ky hky
  have hpos : HasDerivAt (fun τ => (bounceTrajW θ z₀ τ).1) (bounceTrajW θ z₀ t).2 t :=
    (hdx.smul_const (erW θ)).fun_add (hdy.smul_const (eθW θ))
  have hvel : HasDerivAt (fun τ => (bounceTrajW θ z₀ τ).2) gravityC t := by
    have hg : (-Real.cos θ) • erW θ + (-Real.sin θ) • eθW θ = gravityC := by
      calc (-Real.cos θ) • erW θ + (-Real.sin θ) • eθW θ
          = xTildeCoord θ gravityC • erW θ + yTildeCoord θ gravityC • eθW θ := by
              rw [xTildeCoord_eq_basisW_repr_zero, yTildeCoord_eq_basisW_repr_one,
                gravityW_coords_zero, gravityW_coords_one]
        _ = gravityC := (plane_eq_xTilde_yTilde θ gravityC).symm
    rw [← hg]
    exact (hdu.smul_const (erW θ)).fun_add (hdw.smul_const (eθW θ))
  rw [hamiltonianVectorField_billiardH]
  exact hpos.prodMk hvel

/-- When launching from `wallB θ` (`\tilde{x}_0 = 0`) with `\tilde{u}_0 ≥ 0`, the `\tilde{x}`-bounce
period equals `2 * \tilde{u}_0 / cos θ` (`2 T_A`). -/
lemma bouncePeriod_cos_of_mem_wallB {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallB θ) (hu : 0 ≤ uTildeCoord θ z₀.2) :
    bouncePeriod (Real.cos θ) (Hx θ z₀) = 2 * uTildeCoord θ z₀.2 / Real.cos θ := by
  have hx0 : xTildeCoord θ z₀.1 = 0 := ((mem_wallB_iff_xTilde_yTilde hθ z₀.1).1 hz₀).1
  rw [bouncePeriod_def, Hx_def, hx0, zero_mul, add_zero, mul_div_cancel₀ _ two_ne_zero,
    Real.sqrt_sq hu]

/-- When launching from `wallA θ` (`\tilde{y}_0 = 0`) with `\tilde{w}_0 ≥ 0`, the `\tilde{y}`-bounce
period equals `2 * \tilde{w}_0 / sin θ` (`2 T_B`). -/
lemma bouncePeriod_sin_of_mem_wallA {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    {z₀ : Plane × Plane} (hz₀ : z₀.1 ∈ wallA θ) (hw : 0 ≤ wTildeCoord θ z₀.2) :
    bouncePeriod (Real.sin θ) (Hy θ z₀) = 2 * wTildeCoord θ z₀.2 / Real.sin θ := by
  have hy0 : yTildeCoord θ z₀.1 = 0 := ((mem_wallA_iff_xTilde_yTilde hθ z₀.1).1 hz₀).2
  rw [bouncePeriod_def, Hy_def, hy0, zero_mul, add_zero, mul_div_cancel₀ _ two_ne_zero,
    Real.sqrt_sq hw]

end BouncingTrajectories

end Papers.arxiv_2206_04997

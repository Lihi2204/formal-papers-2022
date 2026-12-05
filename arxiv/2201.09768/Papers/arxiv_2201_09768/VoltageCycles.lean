module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. A. Kovtunenko, L. Karpenko-Jereb, "Study
   of voltage cycling conditions on Pt oxidation and dissolution in polymer electrolyte fuel
   cells", arXiv:2201.09768v1, https://arxiv.org/abs/2201.09768v1, DOI:
   https://doi.org/10.1016/j.jpowsour.2021.229693. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Accelerated Stress Test Voltage Cycles, Platinum Mass Ratio, and Lifetime Prognosis

Formalization of the cyclic operating voltage protocols, cycle-averaged potentials, normalized
platinum nanoparticle mass ratio, and linear mass-loss failure prognosis from Section 4 and
Section 6 of V. A. Kovtunenko and L. Karpenko-Jereb, *Study of voltage cycling conditions on Pt
oxidation and dissolution in polymer electrolyte fuel cells* (`arXiv:2201.09768v1`).

## Main declarations

All public declarations reside in `namespace Papers.arxiv_2201_09768.PtDegradation`:

- **Periodic phase reduction**:
  `cyclePhase`, `cyclePhase_def`, `cyclePhase_eq_mul_fract`, `cyclePhase_nonneg`, `cyclePhase_lt`,
  `cyclePhase_mem_Ico`, `cyclePhase_eq_self`, `cyclePhase_periodic`, `measurable_cyclePhase`.
- **Symmetric $\Lambda$-shaped triangle wave (DOE protocol)**:
  `hatVoltage`, `doeHatVoltage`, `hatVoltage_periodic`, `doeHatVoltage_periodic`,
  `hatVoltage_zero`, `hatVoltage_half`, `hatVoltage_self`, `hatVoltage_sub_self`, `hatVoltage_neg`,
  `continuous_hatVoltage`, `continuous_doeHatVoltage`, `hatVoltage_mem_Icc`,
  `doeHatVoltage_mem_Icc`, `range_doeHatVoltage_subset_Icc`, `hasDerivAt_hatVoltage_left`,
  `deriv_hatVoltage_left`, `hasDerivAt_hatVoltage_right`, `deriv_hatVoltage_right`,
  `deriv_doeHatVoltage_left`, `deriv_doeHatVoltage_right`.
- **Discontinuous $\Pi$-shaped square impulse wave (TTU protocol)**:
  `impulseVoltage`, `ttuImpulseVoltage`, `impulseVoltage_periodic`, `ttuImpulseVoltage_periodic`,
  `impulseVoltage_of_mem_Ico_left`, `impulseVoltage_of_mem_Ico_right`, `impulseVoltage_mem_Icc`,
  `ttuImpulseVoltage_mem_Icc`, `range_ttuImpulseVoltage_subset_Icc`,
  `tendsto_impulseVoltage_nhdsLT_half`, `not_continuousAt_impulseVoltage_half`,
  `not_continuousAt_ttuImpulseVoltage`.
- **Asymmetric $\angle$-shaped anodic sawtooth wave (Nissan protocol) & idle voltage**:
  `angleVoltage`, `nissanAngleVoltage`, `angleVoltage_periodic`, `nissanAngleVoltage_periodic`,
  `angleVoltage_of_mem_Ico`, `hasDerivAt_angleVoltage`, `deriv_angleVoltage`,
  `deriv_nissanAngleVoltage`, `angleVoltage_mem_Icc`, `nissanAngleVoltage_mem_Icc`,
  `nissanAngleVoltage_mem_Icc_one`, `range_nissanAngleVoltage_subset_Icc`,
  `tendsto_angleVoltage_nhdsLT_self`, `not_continuousAt_angleVoltage_self`,
  `not_continuousAt_nissanAngleVoltage`, `constVoltage`.
- **Measurability, uniform bounds, integrability & cycle means**:
  `measurable_hatVoltage`, `measurable_impulseVoltage`, `measurable_angleVoltage`,
  `measurable_constVoltage`, `measurable_doeHatVoltage`, `measurable_ttuImpulseVoltage`,
  `measurable_nissanAngleVoltage`, `norm_hatVoltage_le`, `norm_impulseVoltage_le`,
  `norm_angleVoltage_le`, `norm_constVoltage`, `intervalIntegrable_hatVoltage`,
  `intervalIntegrable_impulseVoltage`, `intervalIntegrable_angleVoltage`,
  `intervalIntegrable_constVoltage`, `intervalIntegrable_exp_mul_hatVoltage`,
  `intervalIntegrable_exp_mul_impulseVoltage`, `intervalIntegrable_exp_mul_angleVoltage`,
  `intervalIntegrable_exp_mul_constVoltage`, `intervalIntegrable_exp_mul_doeHatVoltage`,
  `intervalIntegrable_exp_mul_ttuImpulseVoltage`, `intervalIntegrable_exp_mul_nissanAngleVoltage`,
  `cycleMean`, `cycleMean_hatVoltage`, `cycleMean_impulseVoltage`, `cycleMean_angleVoltage`,
  `cycleMean_constVoltage`, `cycleMean_doeHatVoltage`, `cycleMean_ttuImpulseVoltage`,
  `cycleMean_nissanAngleVoltage`.
- **Normalized platinum mass ratio & linear failure prognosis**:
  `sphereVolumeFromDiam`, `paperMassRatioRaw`, `ptMassRatio`, `meanPtMassRatio`,
  `paperMassRatioRaw_eq_eight_mul`, `paperMassRatioRaw_initial_eq_eight`,
  `not_paperMassRatioRaw_initial_mem_Icc`, `ptMassRatio_eq_cube_div`, `ptMassRatio_self`,
  `ptMassRatio_zero`, `ptMassRatio_mem_Icc_iff`, `strictMonoOn_ptMassRatio`,
  `meanPtMassRatio_mem_Icc`, `linearMassLoss`, `prognosisCycles`, `prognosisTime`,
  `linearMassLoss_eq_zero_iff`, `linearMassLoss_pos_iff`, `strictAntiOn_prognosisCycles`,
  `strictAntiOn_prognosisTime`, `prognosisCycles_table2_strictChain`.

## Source correspondence

- `kjkR1.tex` (`arXiv:2201.09768v1`):
  - Section 2 (`\label{sec2}`, lines 667–671): spherical nanoparticle volume
    $V_{\mathrm{Pt}} = \frac{4}{3}\pi (d_{\mathrm{Pt}} / 2)^3$ (`sphereVolumeFromDiam`).
  - Section 4 (`\label{sec4}`, lines 904, 956–1003, 1065–1070, 1082–1095, 1128–1151,
    Table `\label{tab2}`): constant operating potential (`constVoltage`), DOE $\Lambda$-shaped
    wave (`hatVoltage`, `doeHatVoltage`), TTU $\Pi$-shaped wave (`impulseVoltage`,
    `ttuImpulseVoltage`), Nissan $\angle$-shaped wave (`angleVoltage`, `nissanAngleVoltage`),
    cycle-averaged voltages `0.8` V, `0.75` V, `0.775` V (`cycleMean_hatVoltage`,
    `cycleMean_impulseVoltage`, `cycleMean_angleVoltage`, `cycleMean_constVoltage`,
    `cycleMean_doeHatVoltage`, `cycleMean_ttuImpulseVoltage`, `cycleMean_nissanAngleVoltage`),
    normalized platinum mass ratio (`ptMassRatio`, `meanPtMassRatio`), and Table 2 failure
    prognosis (`linearMassLoss`, `prognosisCycles`, `prognosisTime`).
  - Section 6 (`\label{sec6}`, item `(i)`, lines 1214–1217): operating voltage range inclusions
    $[0.6, 1.0]$ V for the $\Lambda$- and $\angle$-shaped protocols and $[0.6, 0.9]$ V for the
    $\Pi$-shaped protocol (`range_doeHatVoltage_subset_Icc`, `range_ttuImpulseVoltage_subset_Icc`,
    `range_nissanAngleVoltage_subset_Icc`).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_09768.PtDegradation

/-! ### 1. Periodic phase reduction -/

/-- Phase of time `t` reduced modulo period `p`, defined by $t - p \lfloor t / p \rfloor$. -/
def cyclePhase (p t : ℝ) : ℝ :=
  t - p * ⌊t / p⌋

/-- Definitional unfolding of `cyclePhase`. -/
theorem cyclePhase_def (p t : ℝ) : cyclePhase p t = t - p * ⌊t / p⌋ := by
  rfl

/-- For any nonzero period `p`, `cyclePhase p t` equals `p * Int.fract (t / p)`. -/
theorem cyclePhase_eq_mul_fract {p : ℝ} (hp : p ≠ 0) (t : ℝ) :
    cyclePhase p t = p * Int.fract (t / p) := by
  rw [cyclePhase_def, Int.fract, mul_sub, mul_div_cancel₀ _ hp]

@[simp, grind =]
theorem cyclePhase_zero_right (p : ℝ) : cyclePhase p 0 = 0 := by
  simp [cyclePhase_def]

@[simp, grind =]
theorem cyclePhase_self {p : ℝ} (hp : p ≠ 0) : cyclePhase p p = 0 := by
  rw [cyclePhase_def, div_self hp]
  simp

/-- For a positive period `p`, the reduced phase `cyclePhase p t` is nonnegative. -/
theorem cyclePhase_nonneg {p : ℝ} (hp : 0 < p) (t : ℝ) : 0 ≤ cyclePhase p t := by
  rw [cyclePhase_eq_mul_fract hp.ne']
  exact mul_nonneg hp.le (Int.fract_nonneg _)

/-- For a positive period `p`, the reduced phase `cyclePhase p t` is strictly less than `p`. -/
theorem cyclePhase_lt {p : ℝ} (hp : 0 < p) (t : ℝ) : cyclePhase p t < p := by
  rw [cyclePhase_eq_mul_fract hp.ne']
  exact mul_lt_of_lt_one_right hp (Int.fract_lt_one _)

/-- For a positive period `p`, `cyclePhase p t` lies in the half-open fundamental interval
`[0, p)`. -/
theorem cyclePhase_mem_Ico {p : ℝ} (hp : 0 < p) (t : ℝ) : cyclePhase p t ∈ Ico 0 p :=
  ⟨cyclePhase_nonneg hp t, cyclePhase_lt hp t⟩

/-- On the fundamental interval `[0, p)`, `cyclePhase p` acts as the identity. -/
theorem cyclePhase_eq_self {p t : ℝ} (ht : t ∈ Ico 0 p) : cyclePhase p t = t := by
  have hp : 0 < p := ht.1.trans_lt ht.2
  rw [cyclePhase_eq_mul_fract hp.ne',
    Int.fract_eq_self.mpr ⟨div_nonneg ht.1 hp.le, (div_lt_one hp).mpr ht.2⟩,
    mul_div_cancel₀ _ hp.ne']

/-- For a positive period `p`, `cyclePhase p` is periodic with period `p`. -/
theorem cyclePhase_periodic {p : ℝ} (hp : 0 < p) : Function.Periodic (cyclePhase p) p := by
  intro t
  rw [cyclePhase_eq_mul_fract hp.ne', cyclePhase_eq_mul_fract hp.ne', add_div, div_self hp.ne',
    Int.fract_add_one]

/-- Borel measurability of `cyclePhase p`. -/
@[fun_prop]
theorem measurable_cyclePhase (p : ℝ) : Measurable (cyclePhase p) := by
  unfold cyclePhase
  exact measurable_id.sub (measurable_const.mul
    (measurable_from_top.comp (Int.measurable_floor.comp (measurable_id.div_const p))))

/-! ### 2. Symmetric $\Lambda$-shaped triangle wave (DOE protocol) -/

/-- Symmetric $\Lambda$-shaped triangle-wave voltage of period `p`, ramping linearly from `Vmin`
at the start of each cycle to `Vmax` at `p / 2` and back to `Vmin` at `p`. -/
def hatVoltage (p Vmin Vmax t : ℝ) : ℝ :=
  if cyclePhase p t ≤ p / 2 then
    Vmin + 2 * (Vmax - Vmin) / p * cyclePhase p t
  else
    Vmax - 2 * (Vmax - Vmin) / p * (cyclePhase p t - p / 2)

/-- Definitional unfolding of `hatVoltage`. -/
theorem hatVoltage_def (p Vmin Vmax t : ℝ) :
    hatVoltage p Vmin Vmax t =
      if cyclePhase p t ≤ p / 2 then
        Vmin + 2 * (Vmax - Vmin) / p * cyclePhase p t
      else
        Vmax - 2 * (Vmax - Vmin) / p * (cyclePhase p t - p / 2) := by
  rfl

/-- Equivalent descending-branch formula expressing `hatVoltage` in terms of `p - cyclePhase p t`
on the second half-cycle. -/
theorem hatVoltage_eq_of_gt {p Vmin Vmax t : ℝ} (hp : 0 < p) (ht : p / 2 < cyclePhase p t) :
    hatVoltage p Vmin Vmax t = Vmin + 2 * (Vmax - Vmin) / p * (p - cyclePhase p t) := by
  have hp' : p ≠ 0 := hp.ne'
  rw [hatVoltage_def, ite_eq_right ht.not_ge]
  field_simp [hp']
  ring

/-- U.S. Department of Energy (DOE) accelerated stress test $\Lambda$-shaped triangle-wave voltage
of period `16` s oscillating between `0.6` V and `1.0` V at `±0.05` V/s. -/
def doeHatVoltage : ℝ → ℝ :=
  hatVoltage 16 0.6 1.0

/-- Definitional unfolding of `doeHatVoltage`. -/
theorem doeHatVoltage_def : doeHatVoltage = hatVoltage 16 0.6 1.0 := by
  rfl

/-- For a positive period `p`, `hatVoltage p Vmin Vmax` is `p`-periodic. -/
theorem hatVoltage_periodic {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Function.Periodic (hatVoltage p Vmin Vmax) p := by
  intro t
  simp only [hatVoltage_def, cyclePhase_periodic hp t]

/-- Periodicity of `doeHatVoltage` with period `16` s. -/
theorem doeHatVoltage_periodic : Function.Periodic doeHatVoltage 16 := by
  rw [doeHatVoltage_def]
  exact hatVoltage_periodic (by norm_num) 0.6 1.0

/-- Evaluation of `hatVoltage` on the ascending half-cycle `[0, p / 2]`. -/
theorem hatVoltage_of_mem_Icc_left {p Vmin Vmax t : ℝ} (hp : 0 < p) (ht : t ∈ Icc 0 (p / 2)) :
    hatVoltage p Vmin Vmax t = Vmin + 2 * (Vmax - Vmin) / p * t := by
  have hlt : t < p := by linarith [ht.2]
  have hph : cyclePhase p t = t := cyclePhase_eq_self ⟨ht.1, hlt⟩
  rw [hatVoltage_def, hph, ite_eq_left ht.2]

/-- Evaluation of `hatVoltage` on the descending half-cycle `[p / 2, p)`. -/
theorem hatVoltage_of_mem_Ico_right {p Vmin Vmax t : ℝ} (ht : t ∈ Ico (p / 2) p) :
    hatVoltage p Vmin Vmax t = Vmax - 2 * (Vmax - Vmin) / p * (t - p / 2) := by
  have hp : 0 < p := by linarith [ht.1, ht.2]
  have h0 : 0 ≤ t := by linarith [ht.1]
  have hph : cyclePhase p t = t := cyclePhase_eq_self ⟨h0, ht.2⟩
  rw [hatVoltage_def, hph]
  split_ifs with hle
  · have heq : t = p / 2 := le_antisymm hle ht.1
    subst heq
    have hp' : p ≠ 0 := hp.ne'
    field_simp [hp']
    ring
  · rfl

/-- At `t = 0`, `hatVoltage` starts at `Vmin`. -/
@[simp, grind =]
theorem hatVoltage_zero {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    hatVoltage p Vmin Vmax 0 = Vmin := by
  rw [hatVoltage_of_mem_Icc_left hp ⟨le_rfl, by positivity⟩]
  ring

/-- At the half-period `p / 2`, `hatVoltage` attains `Vmax`. -/
@[simp, grind =]
theorem hatVoltage_half {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    hatVoltage p Vmin Vmax (p / 2) = Vmax := by
  have hp' : p ≠ 0 := hp.ne'
  rw [hatVoltage_of_mem_Icc_left hp ⟨by positivity, le_rfl⟩]
  field_simp [hp']
  ring

/-- At `t = p`, `hatVoltage` returns to `Vmin`. -/
@[simp, grind =]
theorem hatVoltage_self {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    hatVoltage p Vmin Vmax p = Vmin := by
  simpa using (hatVoltage_periodic hp Vmin Vmax 0).trans (hatVoltage_zero hp Vmin Vmax)

/-- Reflection symmetry of `hatVoltage` across the midpoint of a period:
$V(p - t) = V(t)$ for all `t : ℝ`. -/
theorem hatVoltage_sub_self {p : ℝ} (hp : 0 < p) (Vmin Vmax t : ℝ) :
    hatVoltage p Vmin Vmax (p - t) = hatVoltage p Vmin Vmax t := by
  have hp' : p ≠ 0 := hp.ne'
  have hfract_arg : (p - t) / p = -(t / p) + 1 := by
    field_simp [hp']
    ring
  by_cases hf : Int.fract (t / p) = 0
  · have hf' : Int.fract ((p - t) / p) = 0 := by
      rw [hfract_arg, Int.fract_add_one, Int.fract_neg_eq_zero]
      exact hf
    have hc1 : cyclePhase p t = 0 := by
      rw [cyclePhase_eq_mul_fract hp', hf, mul_zero]
    have hc2 : cyclePhase p (p - t) = 0 := by
      rw [cyclePhase_eq_mul_fract hp', hf', mul_zero]
    simp [hatVoltage_def, hc1, hc2]
  · have hf' : Int.fract ((p - t) / p) = 1 - Int.fract (t / p) := by
      rw [hfract_arg, Int.fract_add_one, Int.fract_neg hf]
    have hc2 : cyclePhase p (p - t) = p - cyclePhase p t := by
      rw [cyclePhase_eq_mul_fract hp', cyclePhase_eq_mul_fract hp', hf']
      ring
    rw [hatVoltage_def, hatVoltage_def, hc2]
    rcases lt_trichotomy (cyclePhase p t) (p / 2) with hlt | heq | hgt
    · rw [ite_eq_right (by linarith), ite_eq_left hlt.le]
      field_simp [hp']
      ring
    · rw [heq]
      have hmid : p - p / 2 = p / 2 := by ring
      rw [hmid]
    · rw [ite_eq_left (by linarith), ite_eq_right hgt.not_ge]
      field_simp [hp']
      ring

/-- Even time-reversal symmetry $V(-t) = V(t)$ of `hatVoltage`. -/
theorem hatVoltage_neg {p : ℝ} (hp : 0 < p) (Vmin Vmax t : ℝ) :
    hatVoltage p Vmin Vmax (-t) = hatVoltage p Vmin Vmax t := by
  have hper := hatVoltage_periodic hp Vmin Vmax (-t)
  rw [neg_add_eq_sub] at hper
  exact hper.symm.trans (hatVoltage_sub_self hp Vmin Vmax t)

/-- Global continuity of the $\Lambda$-shaped triangle wave `hatVoltage` on `ℝ`. -/
theorem continuous_hatVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Continuous (hatVoltage p Vmin Vmax) := by
  have hp' : p ≠ 0 := hp.ne'
  let g : ℝ → ℝ := fun u ↦
    if u ≤ 1 / 2 then
      Vmin + 2 * (Vmax - Vmin) * u
    else
      Vmax - 2 * (Vmax - Vmin) * (u - 1 / 2)
  have hg_cont : Continuous g := by
    refine Continuous.if_le ?_ ?_ continuous_id continuous_const (fun u hu ↦ ?_)
    · fun_prop
    · fun_prop
    · rw [hu]
      ring
  have hg_per : Continuous (g ∘ Int.fract) :=
    hg_cont.continuousOn.comp_fract'' (by norm_num [g]; ring)
  have h_eq : hatVoltage p Vmin Vmax = fun t ↦ g (Int.fract (t / p)) := by
    ext t
    simp only [hatVoltage_def, g, cyclePhase_eq_mul_fract hp']
    have hiff : p * Int.fract (t / p) ≤ p / 2 ↔ Int.fract (t / p) ≤ 1 / 2 := by
      constructor <;> intro h
      · exact (mul_le_mul_iff_right₀ hp).mp (by linarith)
      · linarith [mul_le_mul_of_nonneg_left h hp.le]
    by_cases h : Int.fract (t / p) ≤ 1 / 2
    · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
      field_simp [hp']
    · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]
      field_simp [hp']
  rw [h_eq]
  exact hg_per.comp (continuous_id.div_const p)

/-- Global continuity of `doeHatVoltage`. -/
theorem continuous_doeHatVoltage : Continuous doeHatVoltage := by
  rw [doeHatVoltage_def]
  exact continuous_hatVoltage (by norm_num) 0.6 1.0

/-- Range bound $V(t) \in [V_{\min}, V_{\max}]$ for `hatVoltage` whenever `0 < p` and
`Vmin ≤ Vmax`. -/
theorem hatVoltage_mem_Icc {p Vmin Vmax : ℝ} (hp : 0 < p) (hV : Vmin ≤ Vmax) (t : ℝ) :
    hatVoltage p Vmin Vmax t ∈ Icc Vmin Vmax := by
  have hs0 : 0 ≤ cyclePhase p t := cyclePhase_nonneg hp t
  have hsp : cyclePhase p t < p := cyclePhase_lt hp t
  have hslope : 0 ≤ 2 * (Vmax - Vmin) / p :=
    div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hV)) hp.le
  rw [hatVoltage_def]
  split_ifs with hle
  · refine ⟨by linarith [mul_nonneg hslope hs0], ?_⟩
    have hmul : 2 * (Vmax - Vmin) / p * cyclePhase p t ≤ 2 * (Vmax - Vmin) / p * (p / 2) :=
      mul_le_mul_of_nonneg_left hle hslope
    have htop : 2 * (Vmax - Vmin) / p * (p / 2) = Vmax - Vmin := by
      field_simp [hp.ne']
    linarith
  · push Not at hle
    have hsub_nonneg : 0 ≤ cyclePhase p t - p / 2 := sub_nonneg.mpr hle.le
    have hsub_le : cyclePhase p t - p / 2 ≤ p / 2 := by linarith
    have hmul : 2 * (Vmax - Vmin) / p * (cyclePhase p t - p / 2) ≤
        2 * (Vmax - Vmin) / p * (p / 2) :=
      mul_le_mul_of_nonneg_left hsub_le hslope
    have htop : 2 * (Vmax - Vmin) / p * (p / 2) = Vmax - Vmin := by
      field_simp [hp.ne']
    exact ⟨by linarith, by linarith [mul_nonneg hslope hsub_nonneg]⟩

/-- The DOE $\Lambda$-shaped voltage stays within `[0.6, 1.0]` V for all times `t`. -/
theorem doeHatVoltage_mem_Icc (t : ℝ) : doeHatVoltage t ∈ Icc 0.6 1.0 := by
  rw [doeHatVoltage_def]
  exact hatVoltage_mem_Icc (by norm_num) (by norm_num) t

/-- Range inclusion `range doeHatVoltage ⊆ [0.6, 1.0]` V. -/
theorem range_doeHatVoltage_subset_Icc : range doeHatVoltage ⊆ Icc 0.6 1.0 := by
  rintro _ ⟨t, rfl⟩
  exact doeHatVoltage_mem_Icc t

/-- Positive ramp derivative `2 * (Vmax - Vmin) / p` of `hatVoltage` on `(0, p / 2)`. -/
theorem hasDerivAt_hatVoltage_left {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo 0 (p / 2)) :
    HasDerivAt (hatVoltage p Vmin Vmax) (2 * (Vmax - Vmin) / p) t := by
  have hp : 0 < p := by linarith [ht.1, ht.2]
  have hlin : HasDerivAt (fun s ↦ Vmin + 2 * (Vmax - Vmin) / p * s) (2 * (Vmax - Vmin) / p) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * (Vmax - Vmin) / p) |>.const_add Vmin
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hatVoltage_of_mem_Icc_left hp ⟨hs.1.le, hs.2.le⟩

/-- Derivative value `2 * (Vmax - Vmin) / p` of `hatVoltage` on `(0, p / 2)`. -/
theorem deriv_hatVoltage_left {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo 0 (p / 2)) :
    deriv (hatVoltage p Vmin Vmax) t = 2 * (Vmax - Vmin) / p :=
  (hasDerivAt_hatVoltage_left ht).deriv

/-- Negative ramp derivative `-(2 * (Vmax - Vmin) / p)` of `hatVoltage` on `(p / 2, p)`. -/
theorem hasDerivAt_hatVoltage_right {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo (p / 2) p) :
    HasDerivAt (hatVoltage p Vmin Vmax) (-(2 * (Vmax - Vmin) / p)) t := by
  have hlin : HasDerivAt (fun s ↦ Vmax - 2 * (Vmax - Vmin) / p * (s - p / 2))
      (-(2 * (Vmax - Vmin) / p)) t := by
    have h1 : HasDerivAt (fun s ↦ s - p / 2) 1 t := by
      simpa using (hasDerivAt_id t).sub_const (p / 2)
    simpa using (h1.const_mul (2 * (Vmax - Vmin) / p)).const_sub Vmax
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact hatVoltage_of_mem_Ico_right ⟨hs.1.le, hs.2⟩

/-- Derivative value `-(2 * (Vmax - Vmin) / p)` of `hatVoltage` on `(p / 2, p)`. -/
theorem deriv_hatVoltage_right {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo (p / 2) p) :
    deriv (hatVoltage p Vmin Vmax) t = -(2 * (Vmax - Vmin) / p) :=
  (hasDerivAt_hatVoltage_right ht).deriv

/-- Ascending scan rate `+0.05` V/s of `doeHatVoltage` on `(0, 8)`. -/
theorem hasDerivAt_doeHatVoltage_left {t : ℝ} (ht : t ∈ Ioo 0 8) :
    HasDerivAt doeHatVoltage 0.05 t := by
  have h := hasDerivAt_hatVoltage_left (Vmin := 0.6) (Vmax := 1.0) (p := 16)
    (by exact ⟨ht.1, by linarith [ht.2]⟩)
  norm_num [doeHatVoltage_def] at h ⊢
  exact h

/-- Derivative `+0.05` V/s of `doeHatVoltage` on `(0, 8)`. -/
theorem deriv_doeHatVoltage_left {t : ℝ} (ht : t ∈ Ioo 0 8) :
    deriv doeHatVoltage t = 0.05 :=
  (hasDerivAt_doeHatVoltage_left ht).deriv

/-- Descending scan rate `-0.05` V/s of `doeHatVoltage` on `(8, 16)`. -/
theorem hasDerivAt_doeHatVoltage_right {t : ℝ} (ht : t ∈ Ioo 8 16) :
    HasDerivAt doeHatVoltage (-0.05) t := by
  have h := hasDerivAt_hatVoltage_right (Vmin := 0.6) (Vmax := 1.0) (p := 16)
    (by exact ⟨by linarith [ht.1], ht.2⟩)
  norm_num [doeHatVoltage_def] at h ⊢
  exact h

/-- Derivative `-0.05` V/s of `doeHatVoltage` on `(8, 16)`. -/
theorem deriv_doeHatVoltage_right {t : ℝ} (ht : t ∈ Ioo 8 16) :
    deriv doeHatVoltage t = -0.05 :=
  (hasDerivAt_doeHatVoltage_right ht).deriv

/-! ### 3. Discontinuous $\Pi$-shaped square impulse wave (TTU protocol) -/

/-- Discontinuous $\Pi$-shaped square-wave voltage of period `p`, holding `Vmax` on the first
half-cycle `[0, p / 2)` and switching to `Vmin` on `[p / 2, p)`. -/
def impulseVoltage (p Vmin Vmax t : ℝ) : ℝ :=
  if cyclePhase p t < p / 2 then Vmax else Vmin

/-- Definitional unfolding of `impulseVoltage`. -/
theorem impulseVoltage_def (p Vmin Vmax t : ℝ) :
    impulseVoltage p Vmin Vmax t = if cyclePhase p t < p / 2 then Vmax else Vmin := by
  rfl

/-- Tennessee Tech University (TTU) accelerated durability $\Pi$-shaped square-wave voltage of
period `10` s holding `0.9` V for `5` s and `0.6` V for `5` s. -/
def ttuImpulseVoltage : ℝ → ℝ :=
  impulseVoltage 10 0.6 0.9

/-- Definitional unfolding of `ttuImpulseVoltage`. -/
theorem ttuImpulseVoltage_def : ttuImpulseVoltage = impulseVoltage 10 0.6 0.9 := by
  rfl

/-- For a positive period `p`, `impulseVoltage p Vmin Vmax` is `p`-periodic. -/
theorem impulseVoltage_periodic {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Function.Periodic (impulseVoltage p Vmin Vmax) p := by
  intro t
  simp only [impulseVoltage_def, cyclePhase_periodic hp t]

/-- Periodicity of `ttuImpulseVoltage` with period `10` s. -/
theorem ttuImpulseVoltage_periodic : Function.Periodic ttuImpulseVoltage 10 := by
  rw [ttuImpulseVoltage_def]
  exact impulseVoltage_periodic (by norm_num) 0.6 0.9

/-- On the first half-cycle `[0, p / 2)`, `impulseVoltage` equals `Vmax`. -/
theorem impulseVoltage_of_mem_Ico_left {p Vmin Vmax t : ℝ} (ht : t ∈ Ico 0 (p / 2)) :
    impulseVoltage p Vmin Vmax t = Vmax := by
  have hlt : t < p := by linarith [ht.1, ht.2]
  rw [impulseVoltage_def, cyclePhase_eq_self ⟨ht.1, hlt⟩, ite_eq_left ht.2]

/-- On the second half-cycle `[p / 2, p)`, `impulseVoltage` equals `Vmin`. -/
theorem impulseVoltage_of_mem_Ico_right {p Vmin Vmax t : ℝ} (ht : t ∈ Ico (p / 2) p) :
    impulseVoltage p Vmin Vmax t = Vmin := by
  have h0 : 0 ≤ t := by linarith [ht.1, ht.2]
  rw [impulseVoltage_def, cyclePhase_eq_self ⟨h0, ht.2⟩, ite_eq_right (not_lt_of_ge ht.1)]

@[simp, grind =]
theorem impulseVoltage_zero {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    impulseVoltage p Vmin Vmax 0 = Vmax :=
  impulseVoltage_of_mem_Ico_left ⟨le_rfl, half_pos hp⟩

@[simp, grind =]
theorem impulseVoltage_half {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    impulseVoltage p Vmin Vmax (p / 2) = Vmin :=
  impulseVoltage_of_mem_Ico_right ⟨le_rfl, half_lt_self hp⟩

/-- Range bound $V(t) \in [V_{\min}, V_{\max}]$ for `impulseVoltage` whenever `Vmin ≤ Vmax`. -/
theorem impulseVoltage_mem_Icc {p Vmin Vmax : ℝ} (hV : Vmin ≤ Vmax) (t : ℝ) :
    impulseVoltage p Vmin Vmax t ∈ Icc Vmin Vmax := by
  rw [impulseVoltage_def]
  split_ifs
  · exact ⟨hV, le_rfl⟩
  · exact ⟨le_rfl, hV⟩

/-- The TTU $\Pi$-shaped voltage stays within `[0.6, 0.9]` V for all times `t`. -/
theorem ttuImpulseVoltage_mem_Icc (t : ℝ) : ttuImpulseVoltage t ∈ Icc 0.6 0.9 := by
  rw [ttuImpulseVoltage_def]
  exact impulseVoltage_mem_Icc (by norm_num) t

/-- Range inclusion `range ttuImpulseVoltage ⊆ [0.6, 0.9]` V. -/
theorem range_ttuImpulseVoltage_subset_Icc : range ttuImpulseVoltage ⊆ Icc 0.6 0.9 := by
  rintro _ ⟨t, rfl⟩
  exact ttuImpulseVoltage_mem_Icc t

/-- Left-hand limit `Vmax` of `impulseVoltage` as `t` approaches the switching point `p / 2` from
below. -/
theorem tendsto_impulseVoltage_nhdsLT_half {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Tendsto (impulseVoltage p Vmin Vmax) (𝓝[<] (p / 2)) (𝓝 Vmax) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (half_pos hp)] with t ht
  exact (impulseVoltage_of_mem_Ico_left ⟨ht.1.le, ht.2⟩).symm

/-- Discontinuity of `impulseVoltage` at the switching point `p / 2` whenever `Vmin ≠ Vmax`. -/
theorem not_continuousAt_impulseVoltage_half {p Vmin Vmax : ℝ} (hp : 0 < p) (hV : Vmin ≠ Vmax) :
    ¬ ContinuousAt (impulseVoltage p Vmin Vmax) (p / 2) := by
  intro hcont
  have hright : Tendsto (impulseVoltage p Vmin Vmax) (𝓝[<] (p / 2)) (𝓝 Vmin) := by
    simpa [impulseVoltage_half hp Vmin Vmax] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hV (tendsto_nhds_unique hright (tendsto_impulseVoltage_nhdsLT_half hp Vmin Vmax))

/-- The TTU $\Pi$-shaped impulse protocol is discontinuous at `t = 5` s. -/
theorem not_continuousAt_ttuImpulseVoltage : ¬ ContinuousAt ttuImpulseVoltage 5 := by
  have h := not_continuousAt_impulseVoltage_half (p := 10) (Vmin := 0.6) (Vmax := 0.9)
    (by norm_num) (by norm_num)
  norm_num [ttuImpulseVoltage_def] at h ⊢
  exact h

/-! ### 4. Asymmetric $\angle$-shaped sawtooth wave (Nissan protocol) & idle voltage -/

/-- Asymmetric $\angle$-shaped anodic sawtooth voltage of period `p`, ramping linearly from `Vmin`
toward `Vmax` across `[0, p)` and resetting to `Vmin` at `p`. -/
def angleVoltage (p Vmin Vmax t : ℝ) : ℝ :=
  Vmin + (Vmax - Vmin) / p * cyclePhase p t

/-- Definitional unfolding of `angleVoltage`. -/
theorem angleVoltage_def (p Vmin Vmax t : ℝ) :
    angleVoltage p Vmin Vmax t = Vmin + (Vmax - Vmin) / p * cyclePhase p t := by
  rfl

/-- Nissan durability protocol $\angle$-shaped slow anodic triangular wave of period `10` s
ramping from `0.6` V to `0.95` V at `0.035` V/s. -/
def nissanAngleVoltage : ℝ → ℝ :=
  angleVoltage 10 0.6 0.95

/-- Definitional unfolding of `nissanAngleVoltage`. -/
theorem nissanAngleVoltage_def : nissanAngleVoltage = angleVoltage 10 0.6 0.95 := by
  rfl

/-- For a positive period `p`, `angleVoltage p Vmin Vmax` is `p`-periodic. -/
theorem angleVoltage_periodic {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Function.Periodic (angleVoltage p Vmin Vmax) p := by
  intro t
  simp only [angleVoltage_def, cyclePhase_periodic hp t]

/-- Periodicity of `nissanAngleVoltage` with period `10` s. -/
theorem nissanAngleVoltage_periodic : Function.Periodic nissanAngleVoltage 10 := by
  rw [nissanAngleVoltage_def]
  exact angleVoltage_periodic (by norm_num) 0.6 0.95

/-- On the fundamental cycle `[0, p)`, `angleVoltage` equals the affine ramp
`Vmin + (Vmax - Vmin) / p * t`. -/
theorem angleVoltage_of_mem_Ico {p Vmin Vmax t : ℝ} (ht : t ∈ Ico 0 p) :
    angleVoltage p Vmin Vmax t = Vmin + (Vmax - Vmin) / p * t := by
  rw [angleVoltage_def, cyclePhase_eq_self ht]

@[simp, grind =]
theorem angleVoltage_zero (p Vmin Vmax : ℝ) : angleVoltage p Vmin Vmax 0 = Vmin := by
  simp [angleVoltage_def]

@[simp, grind =]
theorem angleVoltage_self {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    angleVoltage p Vmin Vmax p = Vmin := by
  simp [angleVoltage_def, hp.ne']

/-- Constant anodic ramp derivative `(Vmax - Vmin) / p` of `angleVoltage` on `(0, p)`. -/
theorem hasDerivAt_angleVoltage {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo 0 p) :
    HasDerivAt (angleVoltage p Vmin Vmax) ((Vmax - Vmin) / p) t := by
  have hlin : HasDerivAt (fun s ↦ Vmin + (Vmax - Vmin) / p * s) ((Vmax - Vmin) / p) t := by
    simpa using (hasDerivAt_id t).const_mul ((Vmax - Vmin) / p) |>.const_add Vmin
  refine hlin.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact angleVoltage_of_mem_Ico ⟨hs.1.le, hs.2⟩

/-- Derivative `(Vmax - Vmin) / p` of `angleVoltage` on `(0, p)`. -/
theorem deriv_angleVoltage {p Vmin Vmax t : ℝ} (ht : t ∈ Ioo 0 p) :
    deriv (angleVoltage p Vmin Vmax) t = (Vmax - Vmin) / p :=
  (hasDerivAt_angleVoltage ht).deriv

/-- Anodic ramp derivative `0.035` V/s of `nissanAngleVoltage` on `(0, 10)`. -/
theorem hasDerivAt_nissanAngleVoltage {t : ℝ} (ht : t ∈ Ioo 0 10) :
    HasDerivAt nissanAngleVoltage 0.035 t := by
  have h := hasDerivAt_angleVoltage (Vmin := 0.6) (Vmax := 0.95) ht
  norm_num [nissanAngleVoltage_def] at h ⊢
  exact h

/-- Derivative `0.035` V/s of `nissanAngleVoltage` on `(0, 10)`. -/
theorem deriv_nissanAngleVoltage {t : ℝ} (ht : t ∈ Ioo 0 10) :
    deriv nissanAngleVoltage t = 0.035 :=
  (hasDerivAt_nissanAngleVoltage ht).deriv

/-- Range bound $V(t) \in [V_{\min}, V_{\max}]$ for `angleVoltage` whenever `0 < p` and
`Vmin ≤ Vmax`. -/
theorem angleVoltage_mem_Icc {p Vmin Vmax : ℝ} (hp : 0 < p) (hV : Vmin ≤ Vmax) (t : ℝ) :
    angleVoltage p Vmin Vmax t ∈ Icc Vmin Vmax := by
  have hs0 : 0 ≤ cyclePhase p t := cyclePhase_nonneg hp t
  have hsp : cyclePhase p t ≤ p := (cyclePhase_lt hp t).le
  have hslope : 0 ≤ (Vmax - Vmin) / p := div_nonneg (sub_nonneg.mpr hV) hp.le
  rw [angleVoltage_def]
  refine ⟨by linarith [mul_nonneg hslope hs0], ?_⟩
  have hmul : (Vmax - Vmin) / p * cyclePhase p t ≤ (Vmax - Vmin) / p * p :=
    mul_le_mul_of_nonneg_left hsp hslope
  rw [div_mul_cancel₀ _ hp.ne'] at hmul
  linarith

/-- Exact protocol range bound `nissanAngleVoltage t ∈ [0.6, 0.95]` V. -/
theorem nissanAngleVoltage_mem_Icc (t : ℝ) : nissanAngleVoltage t ∈ Icc 0.6 0.95 := by
  rw [nissanAngleVoltage_def]
  exact angleVoltage_mem_Icc (by norm_num) (by norm_num) t

/-- Admissible operating window inclusion `nissanAngleVoltage t ∈ [0.6, 1.0]` V. -/
theorem nissanAngleVoltage_mem_Icc_one (t : ℝ) : nissanAngleVoltage t ∈ Icc 0.6 1.0 :=
  Icc_subset_Icc_right (by norm_num) (nissanAngleVoltage_mem_Icc t)

/-- Range inclusion `range nissanAngleVoltage ⊆ [0.6, 1.0]` V. -/
theorem range_nissanAngleVoltage_subset_Icc : range nissanAngleVoltage ⊆ Icc 0.6 1.0 := by
  rintro _ ⟨t, rfl⟩
  exact nissanAngleVoltage_mem_Icc_one t

/-- Left-hand limit `Vmax` of `angleVoltage` as `t` approaches the period endpoint `p` from
below. -/
theorem tendsto_angleVoltage_nhdsLT_self {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    Tendsto (angleVoltage p Vmin Vmax) (𝓝[<] p) (𝓝 Vmax) := by
  have hcont : Continuous (fun s ↦ Vmin + (Vmax - Vmin) / p * s) := by fun_prop
  have hlim : Tendsto (fun s ↦ Vmin + (Vmax - Vmin) / p * s) (𝓝[<] p) (𝓝 Vmax) := by
    have hval : Vmin + (Vmax - Vmin) / p * p = Vmax := by
      rw [div_mul_cancel₀ _ hp.ne']
      ring
    simpa [hval] using (hcont.continuousAt (x := p)).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT hp] with t ht
  exact (angleVoltage_of_mem_Ico ⟨ht.1.le, ht.2⟩).symm

/-- Discontinuity of `angleVoltage` at `p` whenever `Vmin ≠ Vmax` (left-limit `Vmax` versus reset
value `Vmin`). -/
theorem not_continuousAt_angleVoltage_self {p Vmin Vmax : ℝ} (hp : 0 < p) (hV : Vmin ≠ Vmax) :
    ¬ ContinuousAt (angleVoltage p Vmin Vmax) p := by
  intro hcont
  have hright : Tendsto (angleVoltage p Vmin Vmax) (𝓝[<] p) (𝓝 Vmin) := by
    simpa [angleVoltage_self hp Vmin Vmax] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  exact hV (tendsto_nhds_unique hright (tendsto_angleVoltage_nhdsLT_self hp Vmin Vmax))

/-- The Nissan $\angle$-shaped protocol is discontinuous at `t = 10` s. -/
theorem not_continuousAt_nissanAngleVoltage : ¬ ContinuousAt nissanAngleVoltage 10 := by
  rw [nissanAngleVoltage_def]
  exact not_continuousAt_angleVoltage_self (by norm_num) (by norm_num)

/-- Constant (idle-state) operating voltage $V(t) = V_0$. -/
def constVoltage (V0 : ℝ) : ℝ → ℝ :=
  Function.const ℝ V0

/-- Definitional unfolding of `constVoltage`. -/
theorem constVoltage_def (V0 t : ℝ) : constVoltage V0 t = V0 := by
  rfl

@[simp, grind =]
theorem constVoltage_apply (V0 t : ℝ) : constVoltage V0 t = V0 := by
  rfl

/-! ### 5. Measurability, uniform bounds, integrability & cycle-averaged voltages -/

/-- Borel measurability of `hatVoltage p Vmin Vmax`. -/
@[fun_prop]
theorem measurable_hatVoltage (p Vmin Vmax : ℝ) : Measurable (hatVoltage p Vmin Vmax) := by
  unfold hatVoltage
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_le (measurable_cyclePhase p) measurable_const
  · exact measurable_const.add (measurable_const.mul (measurable_cyclePhase p))
  · exact measurable_const.sub (measurable_const.mul ((measurable_cyclePhase p).sub
      measurable_const))

/-- Borel measurability of `impulseVoltage p Vmin Vmax`. -/
@[fun_prop]
theorem measurable_impulseVoltage (p Vmin Vmax : ℝ) : Measurable (impulseVoltage p Vmin Vmax) := by
  unfold impulseVoltage
  exact Measurable.ite (measurableSet_lt (measurable_cyclePhase p) measurable_const)
    measurable_const measurable_const

/-- Borel measurability of `angleVoltage p Vmin Vmax`. -/
@[fun_prop]
theorem measurable_angleVoltage (p Vmin Vmax : ℝ) : Measurable (angleVoltage p Vmin Vmax) := by
  unfold angleVoltage
  exact measurable_const.add (measurable_const.mul (measurable_cyclePhase p))

/-- Borel measurability of `constVoltage V0`. -/
@[fun_prop]
theorem measurable_constVoltage (V0 : ℝ) : Measurable (constVoltage V0) := by
  unfold constVoltage Function.const
  exact measurable_const

/-- Borel measurability of `doeHatVoltage`. -/
@[fun_prop]
theorem measurable_doeHatVoltage : Measurable doeHatVoltage := by
  rw [doeHatVoltage_def]
  exact measurable_hatVoltage 16 0.6 1.0

/-- Borel measurability of `ttuImpulseVoltage`. -/
@[fun_prop]
theorem measurable_ttuImpulseVoltage : Measurable ttuImpulseVoltage := by
  rw [ttuImpulseVoltage_def]
  exact measurable_impulseVoltage 10 0.6 0.9

/-- Borel measurability of `nissanAngleVoltage`. -/
@[fun_prop]
theorem measurable_nissanAngleVoltage : Measurable nissanAngleVoltage := by
  rw [nissanAngleVoltage_def]
  exact measurable_angleVoltage 10 0.6 0.95

private lemma norm_convex_combo_le {u a b : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    ‖(1 - u) * a + u * b‖ ≤ max |a| |b| := by
  rw [Real.norm_eq_abs]
  calc
    |(1 - u) * a + u * b| ≤ |(1 - u) * a| + |u * b| := abs_add_le _ _
    _ = (1 - u) * |a| + u * |b| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hu1), abs_of_nonneg hu0]
    _ ≤ (1 - u) * max |a| |b| + u * max |a| |b| :=
      add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) (sub_nonneg.mpr hu1))
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hu0)
    _ = max |a| |b| := by ring

/-- Global norm bound `‖hatVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax|` for all `Vmin, Vmax : ℝ`
and `0 < p`. -/
theorem norm_hatVoltage_le {p : ℝ} (hp : 0 < p) (Vmin Vmax t : ℝ) :
    ‖hatVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax| := by
  have hs0 : 0 ≤ cyclePhase p t := cyclePhase_nonneg hp t
  have hsp : cyclePhase p t < p := cyclePhase_lt hp t
  have hp' : p ≠ 0 := hp.ne'
  rw [hatVoltage_def]
  split_ifs with hle
  · have hu0 : 0 ≤ 2 * cyclePhase p t / p := div_nonneg (mul_nonneg zero_le_two hs0) hp.le
    have hu1 : 2 * cyclePhase p t / p ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hrew : Vmin + 2 * (Vmax - Vmin) / p * cyclePhase p t =
        (1 - 2 * cyclePhase p t / p) * Vmin + (2 * cyclePhase p t / p) * Vmax := by
      field_simp [hp']
      ring
    rw [hrew]
    exact norm_convex_combo_le hu0 hu1
  · push Not at hle
    let u := 2 * (cyclePhase p t - p / 2) / p
    have hu0 : 0 ≤ u := div_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hle.le)) hp.le
    have hu1 : u ≤ 1 := (div_le_one hp).mpr (by linarith)
    have hrew : Vmax - 2 * (Vmax - Vmin) / p * (cyclePhase p t - p / 2) =
        (1 - u) * Vmax + u * Vmin := by
      dsimp [u]
      field_simp [hp']
      ring
    rw [hrew, max_comm]
    exact norm_convex_combo_le hu0 hu1

/-- Global norm bound `‖impulseVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax|`. -/
theorem norm_impulseVoltage_le (p Vmin Vmax t : ℝ) :
    ‖impulseVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax| := by
  rw [impulseVoltage_def, Real.norm_eq_abs]
  split_ifs
  · exact le_max_right _ _
  · exact le_max_left _ _

/-- Global norm bound `‖angleVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax|` for `0 < p`. -/
theorem norm_angleVoltage_le {p : ℝ} (hp : 0 < p) (Vmin Vmax t : ℝ) :
    ‖angleVoltage p Vmin Vmax t‖ ≤ max |Vmin| |Vmax| := by
  have hs0 : 0 ≤ cyclePhase p t := cyclePhase_nonneg hp t
  have hsp : cyclePhase p t ≤ p := (cyclePhase_lt hp t).le
  have hu0 : 0 ≤ cyclePhase p t / p := div_nonneg hs0 hp.le
  have hu1 : cyclePhase p t / p ≤ 1 := (div_le_one hp).mpr hsp
  have hrew : angleVoltage p Vmin Vmax t =
      (1 - cyclePhase p t / p) * Vmin + (cyclePhase p t / p) * Vmax := by
    rw [angleVoltage_def]
    field_simp [hp.ne']
    ring
  rw [hrew]
  exact norm_convex_combo_le hu0 hu1

/-- Norm evaluation `‖constVoltage V0 t‖ = |V0|`. -/
@[grind =]
theorem norm_constVoltage (V0 t : ℝ) : ‖constVoltage V0 t‖ = |V0| := by
  simp [Real.norm_eq_abs]

/-- Global norm bound `‖constVoltage V0 t‖ ≤ |V0|`. -/
theorem norm_constVoltage_le (V0 t : ℝ) : ‖constVoltage V0 t‖ ≤ |V0| :=
  (norm_constVoltage V0 t).le

private lemma intervalIntegrable_of_measurable_of_norm_le {V : ℝ → ℝ} {M : ℝ}
    (hV : Measurable V) (hM : ∀ t, ‖V t‖ ≤ M) (a b : ℝ) :
    IntervalIntegrable V volume a b :=
  intervalIntegrable_const.mono_fun' hV.aestronglyMeasurable (Eventually.of_forall hM)

private lemma intervalIntegrable_exp_mul_of_measurable_of_norm_le {V : ℝ → ℝ} {M : ℝ}
    (hV : Measurable V) (hM : ∀ t, ‖V t‖ ≤ M) (c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * V t)) volume a b := by
  have hexp_meas : Measurable (fun t ↦ Real.exp (c * V t)) :=
    Real.measurable_exp.comp (measurable_const.mul hV)
  refine intervalIntegrable_of_measurable_of_norm_le (M := Real.exp (|c| * M)) hexp_meas
    (fun t ↦ ?_) a b
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine Real.exp_le_exp.mpr ?_
  calc
    c * V t ≤ |c * V t| := le_abs_self _
    _ = |c| * ‖V t‖ := by rw [abs_mul, Real.norm_eq_abs]
    _ ≤ |c| * M := mul_le_mul_of_nonneg_left (hM t) (abs_nonneg c)

/-- Interval integrability of `hatVoltage p Vmin Vmax` on every interval `[a, b]`. -/
theorem intervalIntegrable_hatVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax a b : ℝ) :
    IntervalIntegrable (hatVoltage p Vmin Vmax) volume a b :=
  intervalIntegrable_of_measurable_of_norm_le (measurable_hatVoltage p Vmin Vmax)
    (norm_hatVoltage_le hp Vmin Vmax) a b

/-- Interval integrability of `impulseVoltage p Vmin Vmax` on every interval `[a, b]`. -/
theorem intervalIntegrable_impulseVoltage (p Vmin Vmax a b : ℝ) :
    IntervalIntegrable (impulseVoltage p Vmin Vmax) volume a b :=
  intervalIntegrable_of_measurable_of_norm_le (measurable_impulseVoltage p Vmin Vmax)
    (norm_impulseVoltage_le p Vmin Vmax) a b

/-- Interval integrability of `angleVoltage p Vmin Vmax` on every interval `[a, b]`. -/
theorem intervalIntegrable_angleVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax a b : ℝ) :
    IntervalIntegrable (angleVoltage p Vmin Vmax) volume a b :=
  intervalIntegrable_of_measurable_of_norm_le (measurable_angleVoltage p Vmin Vmax)
    (norm_angleVoltage_le hp Vmin Vmax) a b

/-- Interval integrability of `constVoltage V0` on every interval `[a, b]`. -/
theorem intervalIntegrable_constVoltage (V0 a b : ℝ) :
    IntervalIntegrable (constVoltage V0) volume a b := by
  unfold constVoltage Function.const
  exact intervalIntegrable_const

/-- Interval integrability of `t ↦ exp (c * hatVoltage p Vmin Vmax t)` on every interval
`[a, b]`. -/
theorem intervalIntegrable_exp_mul_hatVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * hatVoltage p Vmin Vmax t)) volume a b :=
  intervalIntegrable_exp_mul_of_measurable_of_norm_le (measurable_hatVoltage p Vmin Vmax)
    (norm_hatVoltage_le hp Vmin Vmax) c a b

/-- Interval integrability of `t ↦ exp (c * impulseVoltage p Vmin Vmax t)` on every interval
`[a, b]`. -/
theorem intervalIntegrable_exp_mul_impulseVoltage (p Vmin Vmax c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * impulseVoltage p Vmin Vmax t)) volume a b :=
  intervalIntegrable_exp_mul_of_measurable_of_norm_le (measurable_impulseVoltage p Vmin Vmax)
    (norm_impulseVoltage_le p Vmin Vmax) c a b

/-- Interval integrability of `t ↦ exp (c * angleVoltage p Vmin Vmax t)` on every interval
`[a, b]`. -/
theorem intervalIntegrable_exp_mul_angleVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * angleVoltage p Vmin Vmax t)) volume a b :=
  intervalIntegrable_exp_mul_of_measurable_of_norm_le (measurable_angleVoltage p Vmin Vmax)
    (norm_angleVoltage_le hp Vmin Vmax) c a b

/-- Interval integrability of `t ↦ exp (c * constVoltage V0 t)` on every interval `[a, b]`. -/
theorem intervalIntegrable_exp_mul_constVoltage (V0 c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * constVoltage V0 t)) volume a b := by
  simp only [constVoltage_apply]
  exact intervalIntegrable_const

/-- Interval integrability of `doeHatVoltage` on every interval `[a, b]`. -/
theorem intervalIntegrable_doeHatVoltage (a b : ℝ) :
    IntervalIntegrable doeHatVoltage volume a b := by
  rw [doeHatVoltage_def]
  exact intervalIntegrable_hatVoltage (by norm_num) 0.6 1.0 a b

/-- Interval integrability of `t ↦ exp (c * doeHatVoltage t)` on every interval `[a, b]`. -/
theorem intervalIntegrable_exp_mul_doeHatVoltage (c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * doeHatVoltage t)) volume a b := by
  simp only [doeHatVoltage_def]
  exact intervalIntegrable_exp_mul_hatVoltage (by norm_num) 0.6 1.0 c a b

/-- Interval integrability of `ttuImpulseVoltage` on every interval `[a, b]`. -/
theorem intervalIntegrable_ttuImpulseVoltage (a b : ℝ) :
    IntervalIntegrable ttuImpulseVoltage volume a b := by
  rw [ttuImpulseVoltage_def]
  exact intervalIntegrable_impulseVoltage 10 0.6 0.9 a b

/-- Interval integrability of `t ↦ exp (c * ttuImpulseVoltage t)` on every interval `[a, b]`. -/
theorem intervalIntegrable_exp_mul_ttuImpulseVoltage (c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * ttuImpulseVoltage t)) volume a b := by
  simp only [ttuImpulseVoltage_def]
  exact intervalIntegrable_exp_mul_impulseVoltage 10 0.6 0.9 c a b

/-- Interval integrability of `nissanAngleVoltage` on every interval `[a, b]`. -/
theorem intervalIntegrable_nissanAngleVoltage (a b : ℝ) :
    IntervalIntegrable nissanAngleVoltage volume a b := by
  rw [nissanAngleVoltage_def]
  exact intervalIntegrable_angleVoltage (by norm_num) 0.6 0.95 a b

/-- Interval integrability of `t ↦ exp (c * nissanAngleVoltage t)` on every interval `[a, b]`. -/
theorem intervalIntegrable_exp_mul_nissanAngleVoltage (c a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.exp (c * nissanAngleVoltage t)) volume a b := by
  simp only [nissanAngleVoltage_def]
  exact intervalIntegrable_exp_mul_angleVoltage (by norm_num) 0.6 0.95 c a b

/-- Time-averaged voltage $(1 / p) \int_0^p V(t)\,\mathrm{d}t$ over one period `[0, p]`. -/
def cycleMean (p : ℝ) (V : ℝ → ℝ) : ℝ :=
  (1 / p) * ∫ t in 0..p, V t

/-- Definitional unfolding of `cycleMean`. -/
theorem cycleMean_def (p : ℝ) (V : ℝ → ℝ) :
    cycleMean p V = (1 / p) * ∫ t in 0..p, V t := by
  rfl

private lemma integral_affine (a b c m : ℝ) :
    ∫ t in a..b, (c + m * t) = c * (b - a) + m / 2 * (b ^ 2 - a ^ 2) := by
  let G : ℝ → ℝ := fun t ↦ c * t + m / 2 * t ^ 2
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt G (c + m * x) x := by
    intro x _
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hmul : HasDerivAt (fun t : ℝ ↦ m / 2 * t ^ 2) (m * x) x := by
      convert hpow.const_mul (m / 2) using 1
      ring
    have hlin : HasDerivAt (fun t : ℝ ↦ c * t) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    exact hlin.add hmul
  have hint : IntervalIntegrable (fun t ↦ c + m * t) volume a b :=
    (continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]
  ring

/-- The cycle mean of the $\Lambda$-shaped triangle wave `hatVoltage` over `[0, p]` equals
`(Vmin + Vmax) / 2`. -/
theorem cycleMean_hatVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    cycleMean p (hatVoltage p Vmin Vmax) = (Vmin + Vmax) / 2 := by
  have hp' : p ≠ 0 := hp.ne'
  rw [cycleMean_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_hatVoltage hp Vmin Vmax 0 (p / 2))
    (intervalIntegrable_hatVoltage hp Vmin Vmax (p / 2) p)]
  have hleft : ∫ t in 0..(p / 2), hatVoltage p Vmin Vmax t =
      ∫ t in 0..(p / 2), (Vmin + 2 * (Vmax - Vmin) / p * t) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) (fun t ht ↦ ?_)
    exact hatVoltage_of_mem_Icc_left hp ⟨ht.1.le, ht.2.le⟩
  have hright : ∫ t in (p / 2)..p, hatVoltage p Vmin Vmax t =
      ∫ t in (p / 2)..p, ((2 * Vmax - Vmin) + (-(2 * (Vmax - Vmin) / p)) * t) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) (fun t ht ↦ ?_)
    rw [hatVoltage_of_mem_Ico_right ⟨ht.1.le, ht.2⟩]
    field_simp [hp']
    ring
  rw [hleft, hright, integral_affine, integral_affine]
  field_simp [hp']
  ring

/-- The cycle mean of the $\Pi$-shaped square wave `impulseVoltage` over `[0, p]` equals
`(Vmin + Vmax) / 2`. -/
theorem cycleMean_impulseVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    cycleMean p (impulseVoltage p Vmin Vmax) = (Vmin + Vmax) / 2 := by
  have hp' : p ≠ 0 := hp.ne'
  rw [cycleMean_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_impulseVoltage p Vmin Vmax 0 (p / 2))
    (intervalIntegrable_impulseVoltage p Vmin Vmax (p / 2) p)]
  have hleft : ∫ t in 0..(p / 2), impulseVoltage p Vmin Vmax t = ∫ _ in 0..(p / 2), Vmax := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by positivity) (fun t ht ↦ ?_)
    exact impulseVoltage_of_mem_Ico_left ⟨ht.1.le, ht.2⟩
  have hright : ∫ t in (p / 2)..p, impulseVoltage p Vmin Vmax t = ∫ _ in (p / 2)..p, Vmin := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by linarith) (fun t ht ↦ ?_)
    exact impulseVoltage_of_mem_Ico_right ⟨ht.1.le, ht.2⟩
  rw [hleft, hright, intervalIntegral.integral_const, intervalIntegral.integral_const,
    smul_eq_mul, smul_eq_mul]
  field_simp [hp']
  ring

/-- The cycle mean of the $\angle$-shaped sawtooth wave `angleVoltage` over `[0, p]` equals
`(Vmin + Vmax) / 2`. -/
theorem cycleMean_angleVoltage {p : ℝ} (hp : 0 < p) (Vmin Vmax : ℝ) :
    cycleMean p (angleVoltage p Vmin Vmax) = (Vmin + Vmax) / 2 := by
  have hp' : p ≠ 0 := hp.ne'
  have hint_eq : ∫ t in 0..p, angleVoltage p Vmin Vmax t =
      ∫ t in 0..p, (Vmin + (Vmax - Vmin) / p * t) := by
    refine intervalIntegral.integral_congr_Ioo_of_le hp.le (fun t ht ↦ ?_)
    exact angleVoltage_of_mem_Ico ⟨ht.1.le, ht.2⟩
  rw [cycleMean_def, hint_eq, integral_affine]
  field_simp [hp']
  ring

/-- The cycle mean of a constant voltage `V0` over `[0, p]` equals `V0`. -/
@[simp, grind =]
theorem cycleMean_constVoltage {p : ℝ} (hp : 0 < p) (V0 : ℝ) :
    cycleMean p (constVoltage V0) = V0 := by
  simp only [cycleMean_def, constVoltage_apply, intervalIntegral.integral_const, smul_eq_mul]
  field_simp [hp.ne']
  ring

/-- Cycle-averaged voltage `0.8` V for the DOE $\Lambda$-shaped protocol (`p = 16` s). -/
theorem cycleMean_doeHatVoltage : cycleMean 16 doeHatVoltage = 0.8 := by
  rw [doeHatVoltage_def, cycleMean_hatVoltage (by norm_num)]
  norm_num

/-- Cycle-averaged voltage `0.75` V for the TTU $\Pi$-shaped protocol (`p = 10` s). -/
theorem cycleMean_ttuImpulseVoltage : cycleMean 10 ttuImpulseVoltage = 0.75 := by
  rw [ttuImpulseVoltage_def, cycleMean_impulseVoltage (by norm_num)]
  norm_num

/-- Cycle-averaged voltage `0.775` V for the Nissan $\angle$-shaped protocol (`p = 10` s). -/
theorem cycleMean_nissanAngleVoltage : cycleMean 10 nissanAngleVoltage = 0.775 := by
  rw [nissanAngleVoltage_def, cycleMean_angleVoltage (by norm_num)]
  norm_num

/-! ### 6. Normalized platinum mass ratio, diameter-vs-radius factor & linear prognosis -/

/-- Volume $\frac{4}{3}\pi (d / 2)^3$ of a spherical nanoparticle of diameter `d`. -/
def sphereVolumeFromDiam (d : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * (d / 2) ^ 3

/-- Definitional unfolding of `sphereVolumeFromDiam`. -/
theorem sphereVolumeFromDiam_def (d : ℝ) :
    sphereVolumeFromDiam d = (4 / 3 : ℝ) * Real.pi * (d / 2) ^ 3 := by
  rfl

/-- Equivalent closed form $\frac{\pi}{6} d^3$ for `sphereVolumeFromDiam d`. -/
theorem sphereVolumeFromDiam_eq_pi_div_six_mul_cube (d : ℝ) :
    sphereVolumeFromDiam d = Real.pi / 6 * d ^ 3 := by
  rw [sphereVolumeFromDiam_def]
  ring

@[simp, grind =]
theorem sphereVolumeFromDiam_zero : sphereVolumeFromDiam 0 = 0 := by
  simp [sphereVolumeFromDiam_def]

/-- Positivity of `sphereVolumeFromDiam d` for `0 < d`. -/
theorem sphereVolumeFromDiam_pos {d : ℝ} (hd : 0 < d) : 0 < sphereVolumeFromDiam d := by
  rw [sphereVolumeFromDiam_eq_pi_div_six_mul_cube]
  positivity

/-- Nonvanishing of `sphereVolumeFromDiam d` for `d ≠ 0`. -/
theorem sphereVolumeFromDiam_ne_zero {d : ℝ} (hd : d ≠ 0) : sphereVolumeFromDiam d ≠ 0 := by
  rw [sphereVolumeFromDiam_eq_pi_div_six_mul_cube]
  exact mul_ne_zero (div_ne_zero Real.pi_ne_zero (by norm_num)) (pow_ne_zero 3 hd)

/-- Unnormalized cubic diameter quotient $\frac{4}{3}\pi d^3 / V_{\mathrm{Pt}}$ formed with full
diameter $d$ in the numerator rather than radius $d / 2$. -/
def paperMassRatioRaw (dPt d : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.pi * d ^ 3 / sphereVolumeFromDiam dPt

/-- Definitional unfolding of `paperMassRatioRaw`. -/
theorem paperMassRatioRaw_def (dPt d : ℝ) :
    paperMassRatioRaw dPt d = (4 / 3 : ℝ) * Real.pi * d ^ 3 / sphereVolumeFromDiam dPt := by
  rfl

/-- Radius-consistent normalized platinum nanoparticle mass (volume) ratio
$V(d) / V(d_{\mathrm{Pt}})$. -/
def ptMassRatio (dPt d : ℝ) : ℝ :=
  sphereVolumeFromDiam d / sphereVolumeFromDiam dPt

/-- Definitional unfolding of `ptMassRatio`. -/
theorem ptMassRatio_def (dPt d : ℝ) :
    ptMassRatio dPt d = sphereVolumeFromDiam d / sphereVolumeFromDiam dPt := by
  rfl

/-- Spatial mean $(1 / L) \int_0^L m_{\mathrm{Pt}}(x)\,\mathrm{d}x$ of the normalized platinum mass
ratio across a catalyst layer of thickness `L`. -/
def meanPtMassRatio (L dPt : ℝ) (d : ℝ → ℝ) : ℝ :=
  (1 / L) * ∫ x in 0..L, ptMassRatio dPt (d x)

/-- Definitional unfolding of `meanPtMassRatio`. -/
theorem meanPtMassRatio_def (L dPt : ℝ) (d : ℝ → ℝ) :
    meanPtMassRatio L dPt d = (1 / L) * ∫ x in 0..L, ptMassRatio dPt (d x) := by
  rfl

/-- The unnormalized quotient `paperMassRatioRaw` exceeds the radius-consistent ratio
`ptMassRatio` by an exact factor of $2^3 = 8$. -/
theorem paperMassRatioRaw_eq_eight_mul (dPt d : ℝ) :
    paperMassRatioRaw dPt d = 8 * ptMassRatio dPt d := by
  simp only [paperMassRatioRaw_def, ptMassRatio_def, sphereVolumeFromDiam_def]
  ring

/-- Cubic diameter-ratio identity `ptMassRatio dPt d = (d / dPt) ^ 3` for `dPt ≠ 0`. -/
theorem ptMassRatio_eq_cube_div {dPt : ℝ} (hdPt : dPt ≠ 0) (d : ℝ) :
    ptMassRatio dPt d = (d / dPt) ^ 3 := by
  have hV : sphereVolumeFromDiam dPt ≠ 0 := sphereVolumeFromDiam_ne_zero hdPt
  rw [ptMassRatio_def, div_pow, div_eq_div_iff hV (pow_ne_zero 3 hdPt),
    sphereVolumeFromDiam_eq_pi_div_six_mul_cube, sphereVolumeFromDiam_eq_pi_div_six_mul_cube]
  ring

/-- At the initial diameter `d = dPt ≠ 0`, `ptMassRatio dPt dPt` equals `1`. -/
@[simp, grind =]
theorem ptMassRatio_self {dPt : ℝ} (hdPt : dPt ≠ 0) : ptMassRatio dPt dPt = 1 := by
  rw [ptMassRatio_def]
  exact div_self (sphereVolumeFromDiam_ne_zero hdPt)

/-- At zero nanoparticle diameter, `ptMassRatio dPt 0` vanishes. -/
@[simp, grind =]
theorem ptMassRatio_zero (dPt : ℝ) : ptMassRatio dPt 0 = 0 := by
  simp [ptMassRatio_def]

/-- At any nonzero initial nanoparticle diameter `d = dPt`, the unnormalized quotient
`paperMassRatioRaw dPt dPt` evaluates to `8`. -/
theorem paperMassRatioRaw_initial_eq_eight {dPt : ℝ} (hdPt : dPt ≠ 0) :
    paperMassRatioRaw dPt dPt = 8 := by
  rw [paperMassRatioRaw_eq_eight_mul, ptMassRatio_self hdPt, mul_one]

/-- For every positive initial nanoparticle diameter `0 < dPt`, `paperMassRatioRaw dPt dPt` does
not lie in `[0, 1]`. -/
theorem not_paperMassRatioRaw_initial_mem_Icc {dPt : ℝ} (hdPt : 0 < dPt) :
    paperMassRatioRaw dPt dPt ∉ Icc (0 : ℝ) 1 := by
  rw [paperMassRatioRaw_initial_eq_eight hdPt.ne']
  norm_num

/-- At the benchmark initial platinum nanoparticle diameter `dPt = 3e-7` cm,
`paperMassRatioRaw 3e-7 3e-7 = 8 ∉ [0, 1]`. -/
theorem paperMassRatioRaw_table1_not_mem_Icc :
    paperMassRatioRaw 3e-7 3e-7 ∉ Icc (0 : ℝ) 1 :=
  not_paperMassRatioRaw_initial_mem_Icc (by norm_num)

/-- For `0 < dPt`, the normalized platinum mass ratio `ptMassRatio dPt d` lies in `[0, 1]` if and
only if the nanoparticle diameter `d` lies in `[0, dPt]`. -/
theorem ptMassRatio_mem_Icc_iff {dPt d : ℝ} (hdPt : 0 < dPt) :
    ptMassRatio dPt d ∈ Icc 0 1 ↔ d ∈ Icc 0 dPt := by
  have hodd : Odd 3 := by decide
  rw [ptMassRatio_eq_cube_div hdPt.ne', mem_Icc, mem_Icc]
  have h0 : (0 : ℝ) ≤ (d / dPt) ^ 3 ↔ 0 ≤ d := by
    refine ⟨fun h ↦ ?_, fun hd ↦ pow_nonneg (div_nonneg hd hdPt.le) 3⟩
    have hdiv : (0 : ℝ) ≤ d / dPt := hodd.strictMono_pow.le_iff_le.mp (by simpa using h)
    exact ((div_nonneg_iff.mp hdiv).resolve_right
      (fun hneg ↦ absurd hneg.2 (not_le_of_gt hdPt))).1
  have h1 : (d / dPt) ^ 3 ≤ 1 ↔ d ≤ dPt := by
    rw [show (1 : ℝ) = 1 ^ 3 by norm_num, hodd.strictMono_pow.le_iff_le, div_le_one hdPt]
  exact and_congr h0 h1

/-- Strict monotonicity of `ptMassRatio dPt` on `[0, ∞)` for `0 < dPt`. -/
theorem strictMonoOn_ptMassRatio {dPt : ℝ} (hdPt : 0 < dPt) :
    StrictMonoOn (ptMassRatio dPt) (Ici 0) := by
  have hodd : Odd 3 := by decide
  intro x _ y _ hxy
  rw [ptMassRatio_eq_cube_div hdPt.ne', ptMassRatio_eq_cube_div hdPt.ne']
  exact hodd.strictMono_pow (div_lt_div_of_pos_right hxy hdPt)

/-- At the uniform initial diameter profile `x ↦ dPt`, the spatial mean `meanPtMassRatio` equals
`1`. -/
@[simp, grind =]
theorem meanPtMassRatio_const_self {L dPt : ℝ} (hL : L ≠ 0) (hdPt : dPt ≠ 0) :
    meanPtMassRatio L dPt (fun _ ↦ dPt) = 1 := by
  simp [meanPtMassRatio_def, hdPt, hL]

/-- Whenever `0 < L`, `0 < dPt`, `x ↦ ptMassRatio dPt (d x)` is interval-integrable on `[0, L]`,
and `d x ∈ [0, dPt]` across `[0, L]`, the spatial mean `meanPtMassRatio L dPt d` lies in
`[0, 1]`. -/
theorem meanPtMassRatio_mem_Icc {L dPt : ℝ} {d : ℝ → ℝ} (hL : 0 < L) (hdPt : 0 < dPt)
    (hint : IntervalIntegrable (fun x ↦ ptMassRatio dPt (d x)) volume 0 L)
    (hd : ∀ x ∈ Icc 0 L, d x ∈ Icc 0 dPt) :
    meanPtMassRatio L dPt d ∈ Icc 0 1 := by
  have hpt : ∀ x ∈ Icc 0 L, ptMassRatio dPt (d x) ∈ Icc 0 1 := fun x hx ↦
    (ptMassRatio_mem_Icc_iff hdPt).mpr (hd x hx)
  have hlow_int : 0 ≤ ∫ x in 0..L, ptMassRatio dPt (d x) :=
    intervalIntegral.integral_nonneg hL.le (fun x hx ↦ (hpt x hx).1)
  have hupp_int : ∫ x in 0..L, ptMassRatio dPt (d x) ≤ ∫ _ in 0..L, (1 : ℝ) :=
    intervalIntegral.integral_mono_on hL.le hint intervalIntegrable_const
      (fun x hx ↦ (hpt x hx).2)
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at hupp_int
  rw [meanPtMassRatio_def]
  refine ⟨mul_nonneg (by positivity) hlow_int, ?_⟩
  calc
    1 / L * ∫ x in 0..L, ptMassRatio dPt (d x) ≤ 1 / L * L :=
      mul_le_mul_of_nonneg_left hupp_int (by positivity)
    _ = 1 := one_div_mul_cancel hL.ne'

/-- Linear extrapolation $1 - s N$ of the normalized platinum mass ratio after `cycles` voltage
cycles at constant per-cycle mass-loss slope `slope`. -/
def linearMassLoss (slope cycles : ℝ) : ℝ :=
  1 - slope * cycles

/-- Definitional unfolding of `linearMassLoss`. -/
theorem linearMassLoss_def (slope cycles : ℝ) :
    linearMassLoss slope cycles = 1 - slope * cycles := by
  rfl

/-- Extrapolated cycle count $1 / s$ at which linear mass loss reaches complete depletion. -/
def prognosisCycles (slope : ℝ) : ℝ :=
  1 / slope

/-- Definitional unfolding of `prognosisCycles`. -/
theorem prognosisCycles_def (slope : ℝ) : prognosisCycles slope = 1 / slope := by
  rfl

/-- Extrapolated catalyst lifetime $p / s$ (in the time units of `period`) under cycle period
`period` and per-cycle mass-loss slope `slope`. -/
def prognosisTime (period slope : ℝ) : ℝ :=
  period / slope

/-- Definitional unfolding of `prognosisTime`. -/
theorem prognosisTime_def (period slope : ℝ) : prognosisTime period slope = period / slope := by
  rfl

/-- Factorization `prognosisTime period slope = period * prognosisCycles slope`. -/
theorem prognosisTime_eq_mul_prognosisCycles (period slope : ℝ) :
    prognosisTime period slope = period * prognosisCycles slope := by
  rw [prognosisTime_def, prognosisCycles_def]
  exact div_eq_mul_one_div period slope

@[simp, grind =]
theorem linearMassLoss_zero_right (slope : ℝ) : linearMassLoss slope 0 = 1 := by
  simp [linearMassLoss_def]

@[simp, grind =]
theorem linearMassLoss_prognosisCycles {slope : ℝ} (hslope : slope ≠ 0) :
    linearMassLoss slope (prognosisCycles slope) = 0 := by
  rw [linearMassLoss_def, prognosisCycles_def, mul_one_div_cancel hslope, sub_self]

/-- For `0 < slope`, linear mass loss vanishes if and only if `cycles = prognosisCycles slope`. -/
theorem linearMassLoss_eq_zero_iff {slope cycles : ℝ} (hslope : 0 < slope) :
    linearMassLoss slope cycles = 0 ↔ cycles = prognosisCycles slope := by
  have hs : slope ≠ 0 := hslope.ne'
  rw [linearMassLoss_def, prognosisCycles_def]
  constructor <;> intro h
  · field_simp [hs] at h ⊢
    linarith
  · rw [h, mul_one_div_cancel hs, sub_self]

/-- For `0 < slope`, remaining platinum mass is strictly positive if and only if
`cycles < prognosisCycles slope`. -/
theorem linearMassLoss_pos_iff {slope cycles : ℝ} (hslope : 0 < slope) :
    0 < linearMassLoss slope cycles ↔ cycles < prognosisCycles slope := by
  rw [linearMassLoss_def, prognosisCycles_def, sub_pos, lt_div_iff₀ hslope, mul_comm]

/-- Larger positive mass-loss slope strictly reduces the failure-prognosis cycle count on
`(0, ∞)`. -/
theorem strictAntiOn_prognosisCycles : StrictAntiOn prognosisCycles (Ioi 0) := by
  intro s₁ hs₁ s₂ _ hs
  rw [prognosisCycles_def, prognosisCycles_def]
  exact one_div_lt_one_div_of_lt hs₁ hs

/-- For a positive cycle period `period`, larger positive mass-loss slope strictly reduces the
failure-prognosis operating time on `(0, ∞)`. -/
theorem strictAntiOn_prognosisTime {period : ℝ} (hperiod : 0 < period) :
    StrictAntiOn (prognosisTime period) (Ioi 0) := by
  intro s₁ hs₁ s₂ hs₂ hs
  rw [prognosisTime_eq_mul_prognosisCycles, prognosisTime_eq_mul_prognosisCycles]
  exact mul_lt_mul_of_pos_left (strictAntiOn_prognosisCycles hs₁ hs₂ hs) hperiod

/-- Strict lifetime ordering across the four benchmark per-cycle mass-loss slopes
`1.6e-4 > 6e-5 > 2.6e-5 > 6e-8` ($\Lambda$-shaped, $\Pi$-shaped, $\angle$-shaped, and constant
operating potentials). -/
theorem prognosisCycles_table2_strictChain :
    prognosisCycles 1.6e-4 < prognosisCycles 6e-5 ∧
      prognosisCycles 6e-5 < prognosisCycles 2.6e-5 ∧
      prognosisCycles 2.6e-5 < prognosisCycles 6e-8 :=
  ⟨strictAntiOn_prognosisCycles (by norm_num : (0 : ℝ) < 6e-5) (by norm_num : (0 : ℝ) < 1.6e-4)
      (by norm_num),
    strictAntiOn_prognosisCycles (by norm_num : (0 : ℝ) < 2.6e-5) (by norm_num : (0 : ℝ) < 6e-5)
      (by norm_num),
    strictAntiOn_prognosisCycles (by norm_num : (0 : ℝ) < 6e-8) (by norm_num : (0 : ℝ) < 2.6e-5)
      (by norm_num)⟩

end Papers.arxiv_2201_09768.PtDegradation

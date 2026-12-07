module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abhishek Das, "Explicit structure of the vanishing viscosity limits with initial data consisting
of delta-distributions starting from two point sources", arXiv:2209.07142 (v2),
https://arxiv.org/abs/2209.07142. Original paper copyright (c) 2022 Abhishek Das, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2209_07142.ViscousPDE
public import Papers.arxiv_2209_07142.DistributionalLimit

import Mathlib.Analysis.Calculus.Deriv.Support

/-!
# Initial Trace Limits as `t → 0⁺` for the Viscous Two-Delta System

Built on `Papers.arxiv_2209_07142.ViscousPDE` and
`Papers.arxiv_2209_07142.DistributionalLimit`, this module formalizes the `t → 0⁺` pointwise
and distributional initial-data trace limits for the viscous heat-kernel solutions, generalized
Hopf–Cole potentials, velocity, and density in Abhishek Das's paper `arXiv:2209.07142v2`
(Section 2):

* pointwise `t → 0⁺` initial limits of the linear heat solutions `V^ε`
  (`tendsto_heatV_nhdsGT_zero_lt`, `tendsto_heatV_nhdsGT_zero_Ioo`,
  `tendsto_heatV_nhdsGT_zero_gt`) and `S^ε` (`tendsto_heatS_nhdsGT_zero_lt`,
  `tendsto_heatS_nhdsGT_zero_Ioo_left`, `tendsto_heatS_nhdsGT_zero_Ioo_right`,
  `tendsto_heatS_nhdsGT_zero_gt`) off the jump points `a ≤ c ≤ b ≤ d`;
* pointwise `t → 0⁺` initial limits of the Hopf–Cole potentials `U^ε`
  (`tendsto_viscousPotentialU_nhdsGT_zero_lt`, `tendsto_viscousPotentialU_nhdsGT_zero_Ioo`,
  `tendsto_viscousPotentialU_nhdsGT_zero_gt`) and `R^ε`
  (`tendsto_viscousPotentialR_nhdsGT_zero_lt`, `tendsto_viscousPotentialR_nhdsGT_zero_Ioo`,
  `tendsto_viscousPotentialR_nhdsGT_zero_gt`);
* distributional initial trace limits `∫ u^ε(x, t) ψ(x) dx → u_a ψ(a) + u_b ψ(b)`
  (`tendsto_viscousVelocity_integral_nhdsGT_zero`) and
  `∫ ρ^ε(x, t) ψ(x) dx → ρ_c ψ(c) + ρ_d ψ(d)`
  (`tendsto_viscousDensity_integral_nhdsGT_zero`) against compactly supported `C¹` test functions.

## Main declarations

* `Papers.arxiv_2209_07142.tendsto_heatV_nhdsGT_zero_lt`,
  `Papers.arxiv_2209_07142.tendsto_heatV_nhdsGT_zero_Ioo`,
  `Papers.arxiv_2209_07142.tendsto_heatV_nhdsGT_zero_gt`: pointwise `t → 0⁺` limits of `V^ε`.
* `Papers.arxiv_2209_07142.tendsto_heatS_nhdsGT_zero_lt`,
  `Papers.arxiv_2209_07142.tendsto_heatS_nhdsGT_zero_Ioo_left`,
  `Papers.arxiv_2209_07142.tendsto_heatS_nhdsGT_zero_Ioo_right`,
  `Papers.arxiv_2209_07142.tendsto_heatS_nhdsGT_zero_gt`: pointwise `t → 0⁺` limits of `S^ε`.
* `Papers.arxiv_2209_07142.tendsto_viscousPotentialU_nhdsGT_zero_lt`,
  `Papers.arxiv_2209_07142.tendsto_viscousPotentialU_nhdsGT_zero_Ioo`,
  `Papers.arxiv_2209_07142.tendsto_viscousPotentialU_nhdsGT_zero_gt`: pointwise `t → 0⁺`
  limits of `U^ε`.
* `Papers.arxiv_2209_07142.tendsto_viscousPotentialR_nhdsGT_zero_lt`,
  `Papers.arxiv_2209_07142.tendsto_viscousPotentialR_nhdsGT_zero_Ioo`,
  `Papers.arxiv_2209_07142.tendsto_viscousPotentialR_nhdsGT_zero_gt`: pointwise `t → 0⁺`
  limits of `R^ε`.
* `Papers.arxiv_2209_07142.tendsto_viscousVelocity_integral_nhdsGT_zero`,
  `Papers.arxiv_2209_07142.tendsto_viscousDensity_integral_nhdsGT_zero`: distributional initial
  traces of `u^ε` and `ρ^ε` as `t → 0⁺`.

## Source correspondence

From `Interaction_between_two_delta_waves.tex`
(`arXiv:2209.07142v2`):

* Equations `\eqref{comms-4}` (lines 813–816), `\eqref{comms-6}` (lines 825–845), and
  `\eqref{comms-8}`–`\eqref{comms-9}` (lines 861–881).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2209_07142

/-! ### Initial Data Limits as `t → 0⁺` -/

section InitialTraceLimits

private lemma tendsto_sqrt_two_mul_eps_nhdsGT_zero {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun t : ℝ ↦ Real.sqrt (2 * t * ε)) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have h0 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (2 * t * ε)) 0 := by fun_prop
    simpa using h0.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact Real.sqrt_pos.mpr (by positivity)

private lemma tendsto_erfcKernel_zero_of_lt {p ε x : ℝ} (hε : 0 < ε) (hxp : x < p) :
    Tendsto (fun t ↦ erfcKernel p ε x t) (𝓝[>] 0) (𝓝 0) := by
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * t * ε))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_two_mul_eps_nhdsGT_zero hε)
  have harg : Tendsto (fun t ↦ -(x - p) / Real.sqrt (2 * t * ε)) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using hinv.const_mul_atTop (show 0 < -(x - p) by linarith)
  simp_rw [erfcKernel_def]
  exact tendsto_paperErfc_atTop.comp harg

private lemma tendsto_erfcKernel_sqrtPi_of_gt {p ε x : ℝ} (hε : 0 < ε) (hpx : p < x) :
    Tendsto (fun t ↦ erfcKernel p ε x t) (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi)) := by
  have hinv : Tendsto (fun t : ℝ ↦ (Real.sqrt (2 * t * ε))⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_two_mul_eps_nhdsGT_zero hε)
  have harg : Tendsto (fun t ↦ -(x - p) / Real.sqrt (2 * t * ε)) (𝓝[>] 0) atBot := by
    have hpos : Tendsto (fun t ↦ (x - p) * (Real.sqrt (2 * t * ε))⁻¹) (𝓝[>] 0) atTop :=
      hinv.const_mul_atTop (sub_pos.mpr hpx)
    exact (tendsto_neg_atTop_atBot.comp hpos).congr fun t ↦ by simp [Function.comp_apply]; ring
  simp_rw [erfcKernel_def]
  exact tendsto_paperErfc_atBot.comp harg

private lemma erfcKernel_self (p ε t : ℝ) : erfcKernel p ε p t = Real.sqrt Real.pi / 2 := by
  rw [erfcKernel_def, sub_self, neg_zero, zero_div, paperErfc_zero]

private lemma heatV_eq_kernel (a b u_a u_b ε x t : ℝ) :
    heatV a b u_a u_b ε x t = (1 / Real.sqrt Real.pi) *
      (Real.sqrt Real.pi - erfcKernel a ε x t +
        Real.exp (-u_a / ε) * (erfcKernel a ε x t - erfcKernel b ε x t) +
        Real.exp (-(u_a + u_b) / ε) * erfcKernel b ε x t) := by
  simp_rw [heatV_def, viscousDenom_def, erfcKernel_def]

private lemma heatS_eq_kernel (c b d u_a u_b ρ_c ρ_d ε x t : ℝ) :
    heatS c b d u_a u_b ρ_c ρ_d ε x t = (1 / Real.sqrt Real.pi) *
      (ρ_c * Real.exp (-u_a / ε) * (erfcKernel c ε x t - erfcKernel b ε x t) +
        ρ_c * Real.exp (-(u_a + u_b) / ε) * (erfcKernel b ε x t - erfcKernel d ε x t) +
        (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) * erfcKernel d ε x t) := by
  simp_rw [heatS_def, viscousNumS_def, erfcKernel_def]

private lemma tendsto_heatV_comb {a b u_a u_b ε x lA lB lim : ℝ}
    (hA : Tendsto (fun t ↦ erfcKernel a ε x t) (𝓝[>] 0) (𝓝 lA))
    (hB : Tendsto (fun t ↦ erfcKernel b ε x t) (𝓝[>] 0) (𝓝 lB))
    (heq : (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi - lA +
      Real.exp (-u_a / ε) * (lA - lB) + Real.exp (-(u_a + u_b) / ε) * lB) = lim) :
    Tendsto (fun t ↦ heatV a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 lim) := by
  rw [← heq]
  simp_rw [heatV_eq_kernel]
  exact tendsto_const_nhds.mul
    (((tendsto_const_nhds.sub hA).add (tendsto_const_nhds.mul (hA.sub hB))).add
      (tendsto_const_nhds.mul hB))

private lemma tendsto_heatS_comb {c b d u_a u_b ρ_c ρ_d ε x lC lB lD lim : ℝ}
    (hC : Tendsto (fun t ↦ erfcKernel c ε x t) (𝓝[>] 0) (𝓝 lC))
    (hB : Tendsto (fun t ↦ erfcKernel b ε x t) (𝓝[>] 0) (𝓝 lB))
    (hD : Tendsto (fun t ↦ erfcKernel d ε x t) (𝓝[>] 0) (𝓝 lD))
    (heq : (1 / Real.sqrt Real.pi) *
      (ρ_c * Real.exp (-u_a / ε) * (lC - lB) +
        ρ_c * Real.exp (-(u_a + u_b) / ε) * (lB - lD) +
        (ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε) * lD) = lim) :
    Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 lim) := by
  rw [← heq]
  simp_rw [heatS_eq_kernel]
  exact tendsto_const_nhds.mul
    (((tendsto_const_nhds.mul (hC.sub hB)).add (tendsto_const_nhds.mul (hB.sub hD))).add
      (tendsto_const_nhds.mul hD))

/-- Initial limit of `V^ε(x, t)` as `t → 0⁺` for `x < a` (`V^ε → 1`). -/
theorem tendsto_heatV_nhdsGT_zero_lt {a b u_a u_b ε x : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hx : x < a) :
    Tendsto (fun t ↦ heatV a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 1) :=
  tendsto_heatV_comb (tendsto_erfcKernel_zero_of_lt hε hx)
    (tendsto_erfcKernel_zero_of_lt hε (hx.trans_le hab))
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `V^ε(x, t)` as `t → 0⁺` for `a < x < b` (`V^ε → exp (-u_a / ε)`). -/
theorem tendsto_heatV_nhdsGT_zero_Ioo {a b u_a u_b ε x : ℝ} (hε : 0 < ε)
    (hax : a < x) (hxb : x < b) :
    Tendsto (fun t ↦ heatV a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 (Real.exp (-u_a / ε))) :=
  tendsto_heatV_comb (tendsto_erfcKernel_sqrtPi_of_gt hε hax)
    (tendsto_erfcKernel_zero_of_lt hε hxb)
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `V^ε(x, t)` as `t → 0⁺` for `b < x` (`V^ε → exp (-(u_a + u_b) / ε)`). -/
theorem tendsto_heatV_nhdsGT_zero_gt {a b u_a u_b ε x : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (hx : b < x) :
    Tendsto (fun t ↦ heatV a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 (Real.exp (-(u_a + u_b) / ε))) :=
  tendsto_heatV_comb (tendsto_erfcKernel_sqrtPi_of_gt hε (hab.trans_lt hx))
    (tendsto_erfcKernel_sqrtPi_of_gt hε hx)
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `S^ε(x, t)` as `t → 0⁺` for `x < c` (`S^ε → 0`). -/
theorem tendsto_heatS_nhdsGT_zero_lt {c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) (hx : x < c) :
    Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 0) :=
  tendsto_heatS_comb (tendsto_erfcKernel_zero_of_lt hε hx)
    (tendsto_erfcKernel_zero_of_lt hε (hx.trans_le hcb))
    (tendsto_erfcKernel_zero_of_lt hε ((hx.trans_le hcb).trans_le hbd)) (by ring)

/-- Initial limit of `S^ε(x, t)` as `t → 0⁺` for `c < x < b`
(`S^ε → ρ_c * exp (-u_a / ε)`). -/
theorem tendsto_heatS_nhdsGT_zero_Ioo_left {c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hbd : b ≤ d) (hε : 0 < ε) (hcx : c < x) (hxb : x < b) :
    Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
      (𝓝 (ρ_c * Real.exp (-u_a / ε))) :=
  tendsto_heatS_comb (tendsto_erfcKernel_sqrtPi_of_gt hε hcx)
    (tendsto_erfcKernel_zero_of_lt hε hxb)
    (tendsto_erfcKernel_zero_of_lt hε (hxb.trans_le hbd))
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `S^ε(x, t)` as `t → 0⁺` for `b < x < d`
(`S^ε → ρ_c * exp (-(u_a + u_b) / ε)`). -/
theorem tendsto_heatS_nhdsGT_zero_Ioo_right {c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hcb : c ≤ b) (hε : 0 < ε) (hbx : b < x) (hxd : x < d) :
    Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
      (𝓝 (ρ_c * Real.exp (-(u_a + u_b) / ε))) :=
  tendsto_heatS_comb (tendsto_erfcKernel_sqrtPi_of_gt hε (hcb.trans_lt hbx))
    (tendsto_erfcKernel_sqrtPi_of_gt hε hbx)
    (tendsto_erfcKernel_zero_of_lt hε hxd)
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `S^ε(x, t)` as `t → 0⁺` for `d < x`
(`S^ε → (ρ_c + ρ_d) * exp (-(u_a + u_b) / ε)`). -/
theorem tendsto_heatS_nhdsGT_zero_gt {c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) (hx : d < x) :
    Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
      (𝓝 ((ρ_c + ρ_d) * Real.exp (-(u_a + u_b) / ε))) :=
  tendsto_heatS_comb (tendsto_erfcKernel_sqrtPi_of_gt hε ((hcb.trans hbd).trans_lt hx))
    (tendsto_erfcKernel_sqrtPi_of_gt hε (hbd.trans_lt hx))
    (tendsto_erfcKernel_sqrtPi_of_gt hε hx)
    (by
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring)

/-- Initial limit of `U^ε(x, t)` as `t → 0⁺` for `x < a` (`U^ε → 0`). -/
theorem tendsto_viscousPotentialU_nhdsGT_zero_lt {a b u_a u_b ε x : ℝ} (hab : a ≤ b)
    (hε : 0 < ε) (hx : x < a) :
    Tendsto (fun t ↦ viscousPotentialU a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 0) := by
  have hlog : Tendsto (fun t ↦ Real.log (heatV a b u_a u_b ε x t)) (𝓝[>] 0) (𝓝 0) := by
    simpa [Real.log_one] using (tendsto_heatV_nhdsGT_zero_lt hab hε hx).log one_ne_zero
  simpa only [viscousPotentialU_def, mul_zero] using hlog.const_mul (-ε)

/-- Initial limit of `U^ε(x, t)` as `t → 0⁺` for `a < x < b` (`U^ε → u_a`). -/
theorem tendsto_viscousPotentialU_nhdsGT_zero_Ioo {a b u_a u_b ε x : ℝ}
    (hε : 0 < ε) (hax : a < x) (hxb : x < b) :
    Tendsto (fun t ↦ viscousPotentialU a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 u_a) := by
  have hlog :
      Tendsto (fun t ↦ Real.log (heatV a b u_a u_b ε x t)) (𝓝[>] 0) (𝓝 (-u_a / ε)) := by
    simpa [Real.log_exp] using
      (tendsto_heatV_nhdsGT_zero_Ioo (u_b := u_b) hε hax hxb).log (Real.exp_pos _).ne'
  have hmul := hlog.const_mul (-ε)
  have heq : -ε * (-u_a / ε) = u_a := by field_simp [hε.ne']
  simpa only [viscousPotentialU_def, heq] using hmul

/-- Initial limit of `U^ε(x, t)` as `t → 0⁺` for `b < x` (`U^ε → u_a + u_b`). -/
theorem tendsto_viscousPotentialU_nhdsGT_zero_gt {a b u_a u_b ε x : ℝ} (hab : a ≤ b)
    (hε : 0 < ε) (hx : b < x) :
    Tendsto (fun t ↦ viscousPotentialU a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 (u_a + u_b)) := by
  have hlog : Tendsto (fun t ↦ Real.log (heatV a b u_a u_b ε x t)) (𝓝[>] 0)
      (𝓝 (-(u_a + u_b) / ε)) := by
    simpa [Real.log_exp] using
      (tendsto_heatV_nhdsGT_zero_gt hab hε hx).log (Real.exp_pos _).ne'
  have hmul := hlog.const_mul (-ε)
  have heq : -ε * (-(u_a + u_b) / ε) = u_a + u_b := by field_simp [hε.ne']
  simpa only [viscousPotentialU_def, heq] using hmul

private lemma tendsto_div_of_eq {f g : ℝ → ℝ} {F : Filter ℝ} {L1 L2 L : ℝ}
    (hf : Tendsto f F (𝓝 L1)) (hg : Tendsto g F (𝓝 L2)) (hne : L2 ≠ 0) (heq : L1 / L2 = L) :
    Tendsto (fun t ↦ f t / g t) F (𝓝 L) := by
  subst heq
  exact (hf.div hg hne).congr fun _ ↦ rfl

/-- Initial limit of `R^ε(x, t)` as `t → 0⁺` for `x < c` (`R^ε → 0`). -/
theorem tendsto_viscousPotentialR_nhdsGT_zero_lt {a c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) (hx : x < c) :
    Tendsto (fun t ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 0) := by
  have hS : Tendsto (fun t ↦ heatS c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 0) :=
    tendsto_heatS_nhdsGT_zero_lt hcb hbd hε hx
  have hV_lim : ∃ L > 0, Tendsto (fun t ↦ heatV a b u_a u_b ε x t) (𝓝[>] 0) (𝓝 L) := by
    rcases lt_trichotomy x a with hxa | rfl | hax
    · exact ⟨1, one_pos, tendsto_heatV_nhdsGT_zero_lt (hac.trans hcb) hε hxa⟩
    · have hB : Tendsto (fun t ↦ erfcKernel b ε x t) (𝓝[>] 0) (𝓝 0) :=
        tendsto_erfcKernel_zero_of_lt hε (hx.trans_le hcb)
      have hA :
          Tendsto (fun t ↦ erfcKernel x ε x t) (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi / 2)) := by
        simp_rw [erfcKernel_self]; exact tendsto_const_nhds
      refine ⟨(1 + Real.exp (-u_a / ε)) / 2, by positivity, tendsto_heatV_comb hA hB ?_⟩
      have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hpi]; ring
    · exact ⟨Real.exp (-u_a / ε), Real.exp_pos _,
        tendsto_heatV_nhdsGT_zero_Ioo hε hax (hx.trans_le hcb)⟩
  rcases hV_lim with ⟨L, hL_pos, hV⟩
  simp_rw [viscousPotentialR_eq_heatS_div_heatV]
  exact tendsto_div_of_eq hS hV hL_pos.ne' (zero_div L)

/-- Initial limit of `R^ε(x, t)` as `t → 0⁺` for `c < x < d` (`R^ε → ρ_c`). -/
theorem tendsto_viscousPotentialR_nhdsGT_zero_Ioo {a c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) (hcx : c < x) (hxd : x < d) :
    Tendsto (fun t ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0) (𝓝 ρ_c) := by
  simp_rw [viscousPotentialR_eq_heatS_div_heatV]
  rcases lt_trichotomy x b with hxb | rfl | hbx
  · have hV := tendsto_heatV_nhdsGT_zero_Ioo (u_a := u_a) (u_b := u_b) hε (hac.trans_lt hcx) hxb
    have hS := tendsto_heatS_nhdsGT_zero_Ioo_left (u_a := u_a) (u_b := u_b)
      (ρ_c := ρ_c) (ρ_d := ρ_d) hbd hε hcx hxb
    exact tendsto_div_of_eq hS hV (Real.exp_pos _).ne'
      (mul_div_cancel_right₀ _ (Real.exp_pos _).ne')
  · have hA := tendsto_erfcKernel_sqrtPi_of_gt hε (hac.trans_lt hcx)
    have hC := tendsto_erfcKernel_sqrtPi_of_gt hε hcx
    have hD := tendsto_erfcKernel_zero_of_lt hε hxd
    have hB : Tendsto (fun t ↦ erfcKernel x ε x t) (𝓝[>] 0) (𝓝 (Real.sqrt Real.pi / 2)) := by
      simp_rw [erfcKernel_self]; exact tendsto_const_nhds
    have hL : 0 < (Real.exp (-u_a / ε) + Real.exp (-(u_a + u_b) / ε)) / 2 := by positivity
    have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hV : Tendsto (fun t ↦ heatV a x u_a u_b ε x t) (𝓝[>] 0)
        (𝓝 ((Real.exp (-u_a / ε) + Real.exp (-(u_a + u_b) / ε)) / 2)) :=
      tendsto_heatV_comb hA hB (by field_simp [hpi]; ring)
    have hS : Tendsto (fun t ↦ heatS c x d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
        (𝓝 (ρ_c * ((Real.exp (-u_a / ε) + Real.exp (-(u_a + u_b) / ε)) / 2))) :=
      tendsto_heatS_comb hC hB hD (by field_simp [hpi]; ring)
    exact tendsto_div_of_eq hS hV hL.ne' (mul_div_cancel_right₀ _ hL.ne')
  · have hV := tendsto_heatV_nhdsGT_zero_gt (u_a := u_a) (u_b := u_b) (hac.trans hcb) hε hbx
    have hS := tendsto_heatS_nhdsGT_zero_Ioo_right (u_a := u_a) (u_b := u_b)
      (ρ_c := ρ_c) (ρ_d := ρ_d) hcb hε hbx hxd
    exact tendsto_div_of_eq hS hV (Real.exp_pos _).ne'
      (mul_div_cancel_right₀ _ (Real.exp_pos _).ne')

/-- Initial limit of `R^ε(x, t)` as `t → 0⁺` for `d < x` (`R^ε → ρ_c + ρ_d`). -/
theorem tendsto_viscousPotentialR_nhdsGT_zero_gt {a c b d u_a u_b ρ_c ρ_d ε x : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) (hx : d < x) :
    Tendsto (fun t ↦ viscousPotentialR a c b d u_a u_b ρ_c ρ_d ε x t) (𝓝[>] 0)
      (𝓝 (ρ_c + ρ_d)) := by
  simp_rw [viscousPotentialR_eq_heatS_div_heatV]
  have hV := tendsto_heatV_nhdsGT_zero_gt (u_a := u_a) (u_b := u_b) (hac.trans hcb) hε
    (hbd.trans_lt hx)
  have hS := tendsto_heatS_nhdsGT_zero_gt (u_a := u_a) (u_b := u_b) (ρ_c := ρ_c) (ρ_d := ρ_d)
    hcb hbd hε hx
  exact tendsto_div_of_eq hS hV (Real.exp_pos _).ne'
    (mul_div_cancel_right₀ _ (Real.exp_pos _).ne')

private lemma tendsto_deriv_integral_initial_trace {c₁ c₂ ρ₁ ρ₂ M : ℝ} (hc : c₁ ≤ c₂)
    {F : ℝ → ℝ → ℝ} (hF_cd : ∀ t > 0, ContDiff ℝ 1 (fun x ↦ F x t))
    (hF_bdd : ∀ t > 0, ∀ x, |F x t| ≤ M)
    (hF_lim : ∀ᵐ x : ℝ, Tendsto (fun t ↦ F x t) (𝓝[>] 0)
      (𝓝 (if x < c₁ then 0 else if x < c₂ then ρ₁ else ρ₁ + ρ₂)))
    {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ x : ℝ, deriv (fun y ↦ F y t) x * ψ x) (𝓝[>] 0)
      (𝓝 (ρ₁ * ψ c₁ + ρ₂ * ψ c₂)) := by
  let F₀ : ℝ → ℝ := fun x ↦ if x < c₁ then 0 else if x < c₂ then ρ₁ else ρ₁ + ρ₂
  have hftc : ρ₁ * ψ c₁ + ρ₂ * ψ c₂ = -∫ x : ℝ, F₀ x * deriv ψ x :=
    (neg_integral_twoJump_mul_deriv_eq hc (ae_of_all _ fun _ ↦ rfl) hψ_cd hψ_supp).symm
  have hibp : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ x : ℝ, deriv (fun y ↦ F y t) x * ψ x = -∫ x : ℝ, F x t * deriv ψ x := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    exact integral_deriv_mul_eq_neg_integral_mul_deriv (hF_cd t ht) hψ_cd hψ_supp
  rw [hftc]
  refine (Tendsto.neg (tendsto_of_seq_tendsto fun u hu ↦ ?_)).congr'
    (hibp.mono fun _ h ↦ h.symm)
  have hu_pos : ∀ᶠ n : ℕ in atTop, 0 < u n := hu self_mem_nhdsWithin
  have hmeas' : ∀ᶠ n : ℕ in atTop, AEStronglyMeasurable (fun x : ℝ ↦ F x (u n) * deriv ψ x)
      volume := by
    filter_upwards [hu_pos] with n hn
    exact (hF_cd (u n) hn).continuous.aestronglyMeasurable.mul
      hψ_cd.continuous_deriv_one.aestronglyMeasurable
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ x : ℝ,
      ‖F x (u n) * deriv ψ x‖ ≤ max M 0 * |deriv ψ x| := by
    filter_upwards [hu_pos] with n hn
    refine ae_of_all _ fun x ↦ ?_
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right ((hF_bdd (u n) hn x).trans (le_max_left _ _)) (abs_nonneg _)
  have hdom : Integrable (fun x : ℝ ↦ max M 0 * |deriv ψ x|) :=
    (hψ_cd.continuous_deriv_one.integrable_of_hasCompactSupport
      hψ_supp.deriv).norm.const_mul (max M 0)
  have hlim : ∀ᵐ x : ℝ, Tendsto (fun n : ℕ ↦ F x (u n) * deriv ψ x) atTop
      (𝓝 (F₀ x * deriv ψ x)) := by
    filter_upwards [hF_lim] with x hx
    exact (hx.comp hu).mul_const (deriv ψ x)
  exact tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ max M 0 * |deriv ψ x|) hmeas' hbound hdom hlim

/-- Distributional initial trace `∫ u^ε(x, t) ψ(x) dx → u_a ψ(a) + u_b ψ(b)` as `t → 0⁺`
for `a ≤ b`, `ε > 0`, and every compactly supported `C¹` test function `ψ`. -/
theorem tendsto_viscousVelocity_integral_nhdsGT_zero {a b u_a u_b ε : ℝ}
    (hab : a ≤ b) (hε : 0 < ε) {ψ : ℝ → ℝ} (hψ_cd : ContDiff ℝ 1 ψ)
    (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ x : ℝ, viscousVelocity a b u_a u_b ε x t * ψ x) (𝓝[>] 0)
      (𝓝 (u_a * ψ a + u_b * ψ b)) := by
  have hbase : Tendsto
      (fun t ↦ ∫ x : ℝ, deriv (fun y ↦ viscousPotentialU a b u_a u_b ε y t) x * ψ x)
      (𝓝[>] 0) (𝓝 (u_a * ψ a + u_b * ψ b)) := by
    refine tendsto_deriv_integral_initial_trace hab
      (fun t _ ↦ contDiff_viscousPotentialU_x u_a u_b ε t hab)
      (fun _ _ _ ↦ viscousPotentialU_abs_le hab hε) ?_ hψ_cd hψ_supp
    refine ae_of_finite_exceptions (S := ({a, b} : Set ℝ)) (Set.toFinite _) fun x hx ↦ ?_
    have hxa : x ≠ a := fun h ↦ hx (Or.inl h)
    have hxb : x ≠ b := fun h ↦ hx (Or.inr h)
    rcases lt_or_gt_of_ne hxa with hlt | hgt
    · simpa [hlt] using tendsto_viscousPotentialU_nhdsGT_zero_lt (u_a := u_a) (u_b := u_b)
        hab hε hlt
    · rcases lt_or_gt_of_ne hxb with hlt_b | hgt_b
      · simpa [not_lt.mpr hgt.le, hlt_b] using
          tendsto_viscousPotentialU_nhdsGT_zero_Ioo (u_a := u_a) (u_b := u_b) hε hgt hlt_b
      · simpa [not_lt.mpr hgt.le, not_lt.mpr hgt_b.le] using
          tendsto_viscousPotentialU_nhdsGT_zero_gt (u_a := u_a) (u_b := u_b) hab hε hgt_b
  refine hbase.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  congr 1; ext x
  rw [deriv_viscousPotentialU_eq_viscousVelocity hab hε ht]

/-- Distributional initial trace `∫ ρ^ε(x, t) ψ(x) dx → ρ_c ψ(c) + ρ_d ψ(d)` as `t → 0⁺`
for `a ≤ c ≤ b ≤ d`, `ε > 0`, and every compactly supported `C¹` test function `ψ`. -/
theorem tendsto_viscousDensity_integral_nhdsGT_zero {a c b d u_a u_b ρ_c ρ_d ε : ℝ}
    (hac : a ≤ c) (hcb : c ≤ b) (hbd : b ≤ d) (hε : 0 < ε) {ψ : ℝ → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_supp : HasCompactSupport ψ) :
    Tendsto (fun t ↦ ∫ x : ℝ, viscousDensity a c b d u_a u_b ρ_c ρ_d ε x t * ψ x) (𝓝[>] 0)
      (𝓝 (ρ_c * ψ c + ρ_d * ψ d)) := by
  have hab : a ≤ b := hac.trans hcb
  simp_rw [viscousDensity_def]
  refine tendsto_deriv_integral_initial_trace (hcb.trans hbd)
    (fun t ht ↦ contDiff_viscousPotentialR_x hab ε hε t ht)
    (fun _ _ _ ↦ viscousPotentialR_abs_le hac hcb hbd) ?_ hψ_cd hψ_supp
  refine ae_of_finite_exceptions (S := ({c, d} : Set ℝ)) (Set.toFinite _) fun x hx ↦ ?_
  have hxc : x ≠ c := fun h ↦ hx (Or.inl h)
  have hxd : x ≠ d := fun h ↦ hx (Or.inr h)
  rcases lt_or_gt_of_ne hxc with hlt | hgt
  · simpa [hlt] using tendsto_viscousPotentialR_nhdsGT_zero_lt (u_a := u_a) (u_b := u_b)
      (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hε hlt
  · rcases lt_or_gt_of_ne hxd with hlt_d | hgt_d
    · simpa [not_lt.mpr hgt.le, hlt_d] using
        tendsto_viscousPotentialR_nhdsGT_zero_Ioo (u_a := u_a) (u_b := u_b)
          (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hε hgt hlt_d
    · simpa [not_lt.mpr hgt.le, not_lt.mpr hgt_d.le] using
        tendsto_viscousPotentialR_nhdsGT_zero_gt (u_a := u_a) (u_b := u_b)
          (ρ_c := ρ_c) (ρ_d := ρ_d) hac hcb hbd hε hgt_d

end InitialTraceLimits

end Papers.arxiv_2209_07142

end

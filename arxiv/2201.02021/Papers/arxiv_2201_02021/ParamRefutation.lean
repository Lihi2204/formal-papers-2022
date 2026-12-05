module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kun Wang, Zheng Chen, Han Wang, Jun Li,
   "Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target",
   arXiv:2201.02021v1, https://arxiv.org/abs/2201.02021, DOI: https://doi.org/10.2514/1.G006666.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_02021.ParamCompleteness

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Disproofs of Lemma 5 and Standing Non-Vacuity

This module proves the time-reversed trajectory and extremal identification for the
parameterized system Eq.--Eq., establishes three
independent counterexamples refuting Lemma 5 (,
Eq. , `main.tex:416-425`) of Kun Wang, Zheng Chen, Han Wang, and
Jun Li, *Nonlinear Optimal Guidance for Fixed-Time Impact on a Stationary Target*
(`arXiv:2201.02021v1`), proves the literal disproof `lemma5_literal_disproof`, and verifies
joint non-vacuity of the standing and local hypotheses (`standing_hypotheses_nonvacuous`),
all under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2201_02021.trajectory_paramU_rev`,
  `Papers.arxiv_2201_02021.isFeasibleControl_paramU_rev`,
  `Papers.arxiv_2201_02021.isExtremal_paramU_rev`: exact identification of the reversed
  parameterized control `u_param s := paramU α β (T - s)` as a feasible Pontryagin extremal
  steering `(paramX α β T, paramY α β T, paramTheta α β T)` to `(0, 0, 0)`.
* `Papers.arxiv_2201_02021.lemma5_refuted_pi_sixth_nonoptimal`: at `(α, β) = (1, π / 6)` and
  `s₁ = halfPeriod 1 (π / 6) < paramExitTime 1 (π / 6)`, `(paramR, paramSigma, s₁)` is strictly
  interior in `IsPolarFeasible`, yet `u_param` is non-optimal by `lemma1_repaired` because
  `paramCosSigma 1 (π / 6) t* = -1` at an interior time `t* ∈ (0, s₁)`.
* `Papers.arxiv_2201_02021.lemma5_refuted_figure8_zero_radius`: for a figure-8 parameter
  `β* ∈ (π / 6, π / 2)`, `paramExitTime 1 β* = ⊤` and `0 < s₁ < paramExitTime 1 β*`, yet
  `paramR 1 β* s₁ = 0`, violating `IsPolarFeasible`.
* `Papers.arxiv_2201_02021.lemma5_refuted_figure8_circle_comparison`: for the same figure-8
  parameter `β*` at `t₂ = (5 / 2) * s₁`, `0 < t₂ < paramExitTime 1 β*` and
  `(paramR, paramSigma, t₂) ∈ IsPolarFeasible` with `paramSigma ∈ (0, π)`, yet comparing against
  a constant-turn circle of duration `2 * s₁` beats `u_param` in `controlEffort` via
  Cauchy–Schwarz, proving `¬ IsOptimalControl`.
* `Papers.arxiv_2201_02021.lemma5_literal_disproof`: explicit negation of literal Lemma 5
  (including open-interval `t < paramExitTime` variants and single-valued `C` failure).
* `Papers.arxiv_2201_02021.standing_hypotheses_nonvacuous`: concrete joint witnesses at
  `(1, π / 2, 2)`, `(1, π / 6)`, and `(1, β*)`.

## Source correspondence

* `main.tex`:
  * Section 4 (, Eq. , lines 416--425) and
    Appendix B (, line 937): `lemma5_refuted_pi_sixth_nonoptimal`,
    `lemma5_refuted_figure8_zero_radius`, `lemma5_refuted_figure8_circle_comparison`,
    `lemma5_literal_disproof`.

## Formalization notes

* Lemma 5 (, `main.tex:416-425`) and Appendix B (`main.tex:937`) are
  irreparably false: `paramCosSigma ≠ 1` on `(0, T(α, β))` rules out only `cos σ = +1`, not
  `cos σ = -1` (violating `lemma1_repaired` at `(1, π / 6)`), not repeated hits on the target
  origin `R = 0` (`lemma5_refuted_figure8_zero_radius`), and not strictly suboptimal excess loops
  whose arc cost exceeds a `2π` circle (`lemma5_refuted_figure8_circle_comparison`).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2201_02021

/-! ### Reversed Parameterized Trajectory and Extremal Identification -/

/-- Exact time-reversed trajectory identification: for any `α, β : ℝ` and `T ≥ 0`, the control
`u_param s := paramU α β (T - s)` starting from `(paramX α β T, paramY α β T, paramTheta α β T)`
agrees with `(paramX α β (T - s), paramY α β (T - s), paramTheta α β (T - s))` on `[0, T]`. -/
theorem trajectory_paramU_rev (α β : ℝ) {T : ℝ} (hT : 0 ≤ T) :
    let u_param : ℝ → ℝ := fun s ↦ paramU α β (T - s)
    ∀ s ∈ Icc 0 T,
      posXOf (paramX α β T) (paramTheta α β T) u_param s = paramX α β (T - s) ∧
      posYOf (paramY α β T) (paramTheta α β T) u_param s = paramY α β (T - s) ∧
      headingOf (paramTheta α β T) u_param s = paramTheta α β (T - s) := by
  intro u_param
  let x_rev : ℝ → ℝ := fun s ↦ paramX α β (T - s)
  let y_rev : ℝ → ℝ := fun s ↦ paramY α β (T - s)
  let θ_rev : ℝ → ℝ := fun s ↦ paramTheta α β (T - s)
  have hmaps : MapsTo (fun s ↦ T - s) (Icc 0 T) (Ici 0) := fun _ hs ↦ sub_nonneg.mpr hs.2
  have hsub : ContinuousOn (fun s ↦ T - s) (Icc 0 T) :=
    (continuous_const.sub continuous_id).continuousOn
  have hu_cont : ContinuousOn u_param (Icc 0 T) := (continuousOn_paramU α β).comp hsub hmaps
  have hx_cont : ContinuousOn x_rev (Icc 0 T) := (continuousOn_paramX α β).comp hsub hmaps
  have hy_cont : ContinuousOn y_rev (Icc 0 T) := (continuousOn_paramY α β).comp hsub hmaps
  have hθ_cont : ContinuousOn θ_rev (Icc 0 T) := (continuousOn_paramTheta α β).comp hsub hmaps
  have heq := eq_trajectory_of_hasDerivWithinAt hT hu_cont hx_cont hy_cont hθ_cont
    (fun s hs ↦ ((paramX_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by dsimp only [θ_rev]; ring))
    (fun s hs ↦ ((paramY_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by dsimp only [θ_rev]; ring))
    (fun s hs ↦ ((paramTheta_hasDerivAt α β (sub_pos.mpr hs.2)).comp s
      ((hasDerivAt_id s).const_sub T)).congr_deriv (by
        dsimp only [x_rev, y_rev, u_param]; rw [paramU_def]; ring))
  intro s hs
  obtain ⟨hθs, hxs, hys⟩ := heq s hs
  have hx0 : x_rev 0 = paramX α β T := by simp [x_rev]
  have hy0 : y_rev 0 = paramY α β T := by simp [y_rev]
  have hθ0 : θ_rev 0 = paramTheta α β T := by simp [θ_rev]
  rw [hx0, hθ0] at hxs
  rw [hy0, hθ0] at hys
  rw [hθ0] at hθs
  exact ⟨hxs.symm, hys.symm, hθs.symm⟩

/-- Feasibility of the reversed parameterized control: for any `α, β : ℝ` and `T > 0`,
`u_param s := paramU α β (T - s)` steers `(paramX α β T, paramY α β T, paramTheta α β T)` to
`(0, 0)` at time `T`. -/
theorem isFeasibleControl_paramU_rev (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    IsFeasibleControl T (paramX α β T) (paramY α β T) (paramTheta α β T)
      (fun s ↦ paramU α β (T - s)) := by
  have hu_cont : ContinuousOn (fun s ↦ paramU α β (T - s)) (Icc 0 T) :=
    (continuousOn_paramU α β).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2
  obtain ⟨hxT, hyT, _⟩ := trajectory_paramU_rev α β hT.le T (right_mem_Icc.mpr hT.le)
  rw [sub_self, paramX_zero] at hxT
  rw [sub_self, paramY_zero] at hyT
  exact isFeasibleControl_mk hT (isL2Control_of_continuousOn hu_cont) hxT hyT

/-- Extremality of the reversed parameterized control: for any `α, β : ℝ` and `T > 0`,
`u_param s := paramU α β (T - s)` is a Pontryagin extremal on `[0, T]` from
`(paramX α β T, paramY α β T, paramTheta α β T)` with costates
`(α * Real.cos β, α * Real.sin β)`. -/
theorem isExtremal_paramU_rev (α β : ℝ) {T : ℝ} (hT : 0 < T) :
    IsExtremal T (paramX α β T) (paramY α β T) (paramTheta α β T)
      (α * Real.cos β) (α * Real.sin β) (fun s ↦ paramU α β (T - s)) := by
  have hu_cont : ContinuousOn (fun s ↦ paramU α β (T - s)) (Icc 0 T) :=
    (continuousOn_paramU α β).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2
  have hfeas := isFeasibleControl_paramU_rev α β hT
  have htraj := trajectory_paramU_rev α β hT.le
  refine isExtremal_mk hT hu_cont hfeas.posX hfeas.posY fun s hs ↦ ?_
  obtain ⟨hxs, hys, _⟩ := htraj s hs
  rw [hxs, hys, paramU_def]
  ring

/-! ### Auxiliary Look-Angle and Strict Interior Radius Lemmas -/

private lemma arccos_mem_Ioo_of_abs_lt_one {c : ℝ} (hc : |c| < 1) :
    Real.arccos c ∈ Ioo 0 Real.pi := by
  obtain ⟨hgt, hlt⟩ := abs_lt.mp hc
  refine ⟨lt_of_le_of_ne (Real.arccos_nonneg c) ?_,
    lt_of_le_of_ne (Real.arccos_le_pi c) ?_⟩
  · intro h0
    have hcos : Real.cos (Real.arccos c) = 1 := by rw [← h0, Real.cos_zero]
    rw [Real.cos_arccos hgt.le hlt.le] at hcos
    linarith
  · intro hpi
    have hcos : Real.cos (Real.arccos c) = -1 := by rw [hpi, Real.cos_pi]
    rw [Real.cos_arccos hgt.le hlt.le] at hcos
    linarith

private lemma paramSigma_mem_Ioo_of_abs_cos_lt_one {α β t : ℝ}
    (hcos : |paramCosSigma α β t| < 1) : paramSigma α β t ∈ Ioo 0 Real.pi := by
  rw [paramSigma_eq_arccos]
  exact arccos_mem_Ioo_of_abs_lt_one hcos

private lemma paramR_lt_of_pos {α β t : ℝ} (hα : 0 < α) (hβ : β ∈ Ioo 0 Real.pi)
    (ht : 0 < t) : paramR α β t < t := by
  have hfeas := isFeasibleControl_paramU_rev α β ht
  have hle : paramR α β t ≤ t := by
    rw [paramR_def, polarRadius_def]
    exact dist_le_time_of_isFeasibleControl hfeas
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  rw [paramR_def, polarRadius_def] at heq
  obtain ⟨hae, _, _⟩ := straight_line_of_feasible_eq hfeas heq
  have hu_cont : ContinuousOn (fun s ↦ paramU α β (t - s)) (Icc 0 t) :=
    (continuousOn_paramU α β).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2
  have heq0 := Measure.eqOn_Icc_of_ae_eq volume ht.ne hae hu_cont continuousOn_const
  let s₀ := min (t / 2) (halfPeriod α β / 2)
  have hs₀_pos : 0 < s₀ := lt_min (half_pos ht) (half_pos (halfPeriod_pos hα hβ))
  have hs₀_lt_t : s₀ < t := (min_le_left _ _).trans_lt (half_lt_self ht)
  have hs₀_lt_hp : s₀ < halfPeriod α β :=
    (min_le_right _ _).trans_lt (half_lt_self (halfPeriod_pos hα hβ))
  have h0 := heq0 ⟨sub_nonneg.mpr hs₀_lt_t.le, sub_le_self t hs₀_pos.le⟩
  dsimp only at h0
  rw [sub_sub_cancel, Pi.zero_apply] at h0
  linarith [paramU_pos_on_Ioo_halfPeriod hα hβ ⟨hs₀_pos, hs₀_lt_hp⟩]

/-! ### Refutation 1: `(1, π / 6)` Look-Angle Reversal Non-Optimality -/

/-- First refutation of Lemma 5 (, Eq. ,
`main.tex:416-425`): at `(α, β) = (1, π / 6)` and `s₁ = halfPeriod 1 (π / 6)`, we have
`0 < s₁ < paramExitTime 1 (π / 6)` with `paramCosSigma ≠ 1` on `(0, s₁]`, the polar state
`(paramR, paramSigma, s₁)` belongs to `IsPolarFeasible` with `paramSigma ∈ (0, π)` and
`0 < paramR < s₁`, and `u_param s := paramU 1 (π / 6) (s₁ - s)` is an extremal, YET `u_param`
is not optimal because `paramCosSigma 1 (π / 6) t* = -1` at an interior time `t* ∈ (0, s₁)`. -/
theorem lemma5_refuted_pi_sixth_nonoptimal :
    let β : ℝ := Real.pi / 6
    let s₁ : ℝ := halfPeriod 1 β
    let u_param : ℝ → ℝ := fun s ↦ paramU 1 β (s₁ - s)
    (0 : ℝ) < 1 ∧ β ∈ Ioo 0 Real.pi ∧ 0 < s₁ ∧
      (∀ s ∈ Ioc 0 s₁, paramCosSigma 1 β s ≠ 1) ∧
      (s₁ : WithTop ℝ) < paramExitTime 1 β ∧
      0 < paramR 1 β s₁ ∧ paramR 1 β s₁ < s₁ ∧
      paramSigma 1 β s₁ ∈ Ioo 0 Real.pi ∧
      IsPolarFeasible (paramR 1 β s₁) (paramSigma 1 β s₁) s₁ ∧
      IsExtremal s₁ (paramX 1 β s₁) (paramY 1 β s₁) (paramTheta 1 β s₁)
        (1 * Real.cos β) (1 * Real.sin β) u_param ∧
      ¬ IsOptimalControl s₁ (paramX 1 β s₁) (paramY 1 β s₁) (paramTheta 1 β s₁) u_param := by
  intro β s₁ u_param
  have hβ : β ∈ Ioo 0 Real.pi :=
    ⟨by dsimp only [β]; positivity, by dsimp only [β]; linarith [Real.pi_pos]⟩
  have hs₁_pos : 0 < s₁ := halfPeriod_pos one_pos hβ
  obtain ⟨tStar, htStar, hcos_neg1, hne_one⟩ := exists_paramCosSigma_eq_neg_one_one_pi_div_six
  have hR_pos : 0 < paramR 1 β s₁ := by
    have hxi_ne : paramXi 1 β s₁ ≠ 0 := paramXi_one_pi_div_six_halfPeriod_neg.ne
    rw [paramR_eq_sqrt_xi_eta]
    exact Real.sqrt_pos.mpr (by nlinarith [sq_pos_of_ne_zero hxi_ne, sq_nonneg (paramEta 1 β s₁)])
  have hR_lt : paramR 1 β s₁ < s₁ := paramR_lt_of_pos one_pos hβ hs₁_pos
  have hexit_lt : (s₁ : WithTop ℝ) < paramExitTime 1 β :=
    lt_paramExitTime_of_forall_ne_one_Ioc_of_pos hs₁_pos hR_pos (fun s hs _ ↦ hne_one s hs)
  have hcos_lt : |paramCosSigma 1 β s₁| < 1 :=
    (abs_paramCosSigma_lt_one_iff hR_pos).mpr paramD_one_pi_div_six_halfPeriod_neg.ne
  have hSigma : paramSigma 1 β s₁ ∈ Ioo 0 Real.pi :=
    paramSigma_mem_Ioo_of_abs_cos_lt_one hcos_lt
  have hpf : IsPolarFeasible (paramR 1 β s₁) (paramSigma 1 β s₁) s₁ := by
    rw [isPolarFeasible_iff]
    exact ⟨hR_pos, Ioo_subset_Icc_self hSigma, hs₁_pos, hR_lt.le, fun heq ↦ absurd heq hR_lt.ne⟩
  have hext := isExtremal_paramU_rev 1 β hs₁_pos
  have hnot_opt :
      ¬ IsOptimalControl s₁ (paramX 1 β s₁) (paramY 1 β s₁) (paramTheta 1 β s₁) u_param := by
    have hr_lt : polarRadius (paramX 1 β s₁) (paramY 1 β s₁) < s₁ := by
      rw [← paramR_def]; exact hR_lt
    refine lemma1_repaired hr_lt hext
      ⟨s₁ - tStar, ⟨sub_pos.mpr htStar.2, sub_lt_self s₁ htStar.1⟩, ?_⟩
    obtain ⟨hx, hy, hθ⟩ := trajectory_paramU_rev 1 β hs₁_pos.le (s₁ - tStar)
      ⟨(sub_pos.mpr htStar.2).le, (sub_lt_self s₁ htStar.1).le⟩
    rw [hx, hy, hθ, sub_sub_cancel, ← paramR_def, ← paramCosSigma_def]
    refine ⟨paramR_pos_on_Ioo_halfPeriod one_pos hβ htStar, ?_⟩
    rw [hcos_neg1, abs_neg, abs_one]
  exact ⟨one_pos, hβ, hs₁_pos, hne_one, hexit_lt, hR_pos, hR_lt, hSigma, hpf, hext, hnot_opt⟩

/-! ### Refutations 2 & 3: Figure-8 Origin Hit and Circle Comparison -/

private lemma figure8_exit_eq_top {βStar : ℝ} (hβ : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2))
    (hxi : paramXi 1 βStar (halfPeriod 1 βStar) = 0) :
    βStar ∈ Ioo 0 Real.pi ∧ paramExitTime 1 βStar = ⊤ := by
  have hβ_pi : βStar ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, hβ.1], by linarith [Real.pi_pos, hβ.2]⟩
  exact ⟨hβ_pi, paramExitTime_eq_top_of_forall_ne_one fun _ ht hR ↦
    paramCosSigma_ne_one_of_paramXi_eq_zero one_pos hβ_pi hxi ht hR⟩

private lemma figure8_zero_radius_of {βStar : ℝ} (hβ : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2))
    (hxi : paramXi 1 βStar (halfPeriod 1 βStar) = 0) :
    let s₁ : ℝ := halfPeriod 1 βStar
    (0 : ℝ) < 1 ∧ βStar ∈ Ioo 0 Real.pi ∧
      paramExitTime 1 βStar = ⊤ ∧ 0 < s₁ ∧
      (s₁ : WithTop ℝ) < paramExitTime 1 βStar ∧
      paramR 1 βStar s₁ = 0 ∧
      ¬ IsPolarFeasible (paramR 1 βStar s₁) (paramSigma 1 βStar s₁) s₁ := by
  intro s₁
  obtain ⟨hβ_pi, hexit⟩ := figure8_exit_eq_top hβ hxi
  have hs₁_pos : 0 < s₁ := halfPeriod_pos one_pos hβ_pi
  have hexit_lt : (s₁ : WithTop ℝ) < paramExitTime 1 βStar := by
    rw [hexit]; exact WithTop.coe_lt_top s₁
  have hR0 : paramR 1 βStar s₁ = 0 := by
    simpa [s₁] using paramR_nat_mul_halfPeriod_eq_zero_of_paramXi_eq_zero one_pos hβ_pi hxi 1
  exact ⟨one_pos, hβ_pi, hexit, hs₁_pos, hexit_lt, hR0, fun hpf ↦ by linarith [hpf.r_pos]⟩

/-- Second refutation of Lemma 5 (,
Eq. , `main.tex:416-425`): there exists a figure-8 parameter
`β* ∈ (π / 6, π / 2)` with `α = 1` such that `paramExitTime 1 β* = ⊤` and
`0 < s₁ = halfPeriod 1 β* < paramExitTime 1 β*`, YET `paramR 1 β* s₁ = 0` and hence
`(paramR 1 β* s₁, paramSigma 1 β* s₁, s₁) ∉ IsPolarFeasible`. -/
theorem lemma5_refuted_figure8_zero_radius :
    ∃ βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2),
      let s₁ : ℝ := halfPeriod 1 βStar
      (0 : ℝ) < 1 ∧ βStar ∈ Ioo 0 Real.pi ∧
        paramExitTime 1 βStar = ⊤ ∧ 0 < s₁ ∧
        (s₁ : WithTop ℝ) < paramExitTime 1 βStar ∧
        paramR 1 βStar s₁ = 0 ∧
        ¬ IsPolarFeasible (paramR 1 βStar s₁) (paramSigma 1 βStar s₁) s₁ := by
  obtain ⟨βStar, hβ, hxi, _⟩ := exists_figure8_beta
  exact ⟨βStar, hβ, figure8_zero_radius_of hβ hxi⟩

private lemma cauchy_schwarz_interval {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) :
    (∫ s in (0 : ℝ)..T, f s) ^ 2 / T ≤ ∫ s in (0 : ℝ)..T, (f s) ^ 2 := by
  let I : ℝ := ∫ s in (0 : ℝ)..T, f s
  let c : ℝ := I / T
  have hf_int : IntervalIntegrable f volume 0 T := hf.intervalIntegrable_of_Icc hT.le
  have hf2_int : IntervalIntegrable (fun s ↦ (f s) ^ 2) volume 0 T :=
    (hf.pow 2).intervalIntegrable_of_Icc hT.le
  have hnn : 0 ≤ ∫ s in (0 : ℝ)..T, (f s - c) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hexp : ∫ s in (0 : ℝ)..T, (f s - c) ^ 2 =
      (∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * c * I + c ^ 2 * T := by
    have hcongr : ∫ s in (0 : ℝ)..T, (f s - c) ^ 2 =
        ∫ s in (0 : ℝ)..T, ((f s) ^ 2 - 2 * c * f s + c ^ 2) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr,
      intervalIntegral.integral_add (hf2_int.sub (hf_int.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hf2_int (hf_int.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      sub_zero]
    change (∫ s in (0 : ℝ)..T, (f s) ^ 2) - 2 * c * I + T * c ^ 2 = _
    ring
  have hquad : 2 * c * I - c ^ 2 * T = I ^ 2 / T := by
    dsimp only [c]; field_simp [hT.ne']; ring
  linarith

private lemma figure8_circle_alt_effort {βStar : ℝ}
    (hβ : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2))
    (hxi : paramXi 1 βStar (halfPeriod 1 βStar) = 0) :
    let s₁ : ℝ := halfPeriod 1 βStar
    let t₂ : ℝ := (5 / 2 : ℝ) * s₁
    let u_param : ℝ → ℝ := fun s ↦ paramU 1 βStar (t₂ - s)
    let u_alt : ℝ → ℝ := fun s ↦ if s ≤ s₁ / 2 then paramU 1 βStar (t₂ - s) else Real.pi / s₁
    IsFeasibleControl t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt ∧
      controlEffort t₂ u_alt =
        (∫ s in (0 : ℝ)..(s₁ / 2), (1 / 2 : ℝ) * (u_param s) ^ 2) + Real.pi ^ 2 / s₁ := by
  intro s₁ t₂ u_param u_alt
  have hβ_pi := (figure8_exit_eq_top hβ hxi).1
  have hs₁_pos : 0 < s₁ := halfPeriod_pos one_pos hβ_pi
  have ht₂_pos : 0 < t₂ := by positivity
  have ht_sub : t₂ - s₁ / 2 = 2 * s₁ := by dsimp only [t₂]; ring
  have hR2 : paramR 1 βStar (2 * s₁) = 0 := by
    simpa [s₁] using paramR_nat_mul_halfPeriod_eq_zero_of_paramXi_eq_zero one_pos hβ_pi hxi 2
  have hsq2 : paramX 1 βStar (2 * s₁) ^ 2 + paramY 1 βStar (2 * s₁) ^ 2 = 0 := by
    rw [← paramR_sq, hR2, zero_pow two_ne_zero]
  have hX2 : paramX 1 βStar (2 * s₁) = 0 := by
    nlinarith [sq_nonneg (paramX 1 βStar (2 * s₁)), sq_nonneg (paramY 1 βStar (2 * s₁))]
  have hY2 : paramY 1 βStar (2 * s₁) = 0 := by
    nlinarith [sq_nonneg (paramX 1 βStar (2 * s₁)), sq_nonneg (paramY 1 βStar (2 * s₁))]
  have hTheta2 : paramTheta 1 βStar (2 * s₁) = 0 := by
    have hpsi2 := paramPsi_two_mul_halfPeriod_add one_pos hβ_pi le_rfl
    change paramPsi 1 βStar (2 * s₁ + 0) = paramPsi 1 βStar 0 at hpsi2
    rw [add_zero, paramPsi_zero, paramPsi_def] at hpsi2; linarith
  have hu_param_l2 : IsL2Control t₂ u_param := isL2Control_of_continuousOn
    ((continuousOn_paramU 1 βStar).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2)
  have hu_alt_l2 : IsL2Control t₂ u_alt := hu_param_l2.piecewise (by positivity)
    (by dsimp only [t₂]; linarith) (isL2Control_of_continuousOn continuousOn_const)
  have hae_half : u_alt =ᵐ[volume.restrict (Icc 0 (s₁ / 2))] u_param := by
    change ∀ᵐ s ∂volume.restrict (Icc 0 (s₁ / 2)), u_alt s = u_param s
    rw [ae_restrict_iff' measurableSet_Icc]
    exact ae_of_all _ fun s hs ↦ ite_eq_left_iff.mpr fun hnot ↦ absurd hs.2 hnot
  have hhalf_mem : s₁ / 2 ∈ Icc 0 t₂ := ⟨by positivity, by dsimp only [t₂]; linarith⟩
  have htraj_half := trajectory_paramU_rev 1 βStar ht₂_pos.le (s₁ / 2) hhalf_mem
  have hθ_half : headingOf (paramTheta 1 βStar t₂) u_alt (s₁ / 2) = 0 := by
    rw [headingOf_congr_ae hae_half (right_mem_Icc.mpr (by positivity)),
      htraj_half.2.2, ht_sub, hTheta2]
  have hx_half : posXOf (paramX 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt (s₁ / 2) = 0 := by
    rw [posXOf_congr_ae hae_half (right_mem_Icc.mpr (by positivity)), htraj_half.1, ht_sub, hX2]
  have hy_half : posYOf (paramY 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt (s₁ / 2) = 0 := by
    rw [posYOf_congr_ae hae_half (right_mem_Icc.mpr (by positivity)), htraj_half.2.1, ht_sub, hY2]
  let ω : ℝ := Real.pi / s₁
  have hω_ne : ω ≠ 0 := (div_pos Real.pi_pos hs₁_pos).ne'
  have hθ_on (s : ℝ) (hs : s ∈ Icc (s₁ / 2) t₂) :
      headingOf (paramTheta 1 βStar t₂) u_alt s = ω * (s - s₁ / 2) := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hu_alt_l2.intervalIntegrable (left_mem_Icc.mpr ht₂_pos.le) hhalf_mem)
      (hu_alt_l2.intervalIntegrable hhalf_mem ⟨by linarith [hs.1], hs.2⟩)
    have hleft : paramTheta 1 βStar t₂ + ∫ r in (0 : ℝ)..(s₁ / 2), u_alt r = 0 := by
      rw [← headingOf_def]; exact hθ_half
    have hright : ∫ r in (s₁ / 2)..s, u_alt r = ω * (s - s₁ / 2) := by
      rw [intervalIntegral.integral_of_le hs.1,
        setIntegral_congr_fun measurableSet_Ioc
          (fun r hr ↦ ite_eq_right_iff.mpr fun hle ↦ absurd hle (not_le.mpr hr.1)),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr hs.1), mul_comm]
    rw [headingOf_def, ← hadj, ← add_assoc, hleft, zero_add, hright]
  have harg_t2 : ω * (t₂ - s₁ / 2) = 2 * Real.pi := by
    dsimp only [ω]; rw [ht_sub]; field_simp [hs₁_pos.ne']
  have hc_alt : ContinuousOn (fun s ↦ Real.cos (headingOf (paramTheta 1 βStar t₂) u_alt s))
      (Icc 0 t₂) :=
    Real.continuous_cos.comp_continuousOn (continuousOn_headingOf ht₂_pos.le _ hu_alt_l2)
  have hs_alt : ContinuousOn (fun s ↦ Real.sin (headingOf (paramTheta 1 βStar t₂) u_alt s))
      (Icc 0 t₂) :=
    Real.continuous_sin.comp_continuousOn (continuousOn_headingOf ht₂_pos.le _ hu_alt_l2)
  have hx_alt : posXOf (paramX 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt t₂ = 0 := by
    rw [posXOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((hc_alt.mono (Icc_subset_Icc_right hhalf_mem.2)).intervalIntegrable_of_Icc (by positivity))
      ((hc_alt.mono (Icc_subset_Icc_left hhalf_mem.1)).intervalIntegrable_of_Icc
        (by dsimp only [t₂]; linarith)),
      ← add_assoc, ← posXOf_def, hx_half, zero_add]
    rw [intervalIntegral.integral_congr (g := fun s ↦ Real.cos (ω * (s - s₁ / 2))) fun s hs ↦ by
        rw [uIcc_of_le (by dsimp only [t₂]; linarith)] at hs; rw [hθ_on s hs],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ Real.sin (ω * (r - s₁ / 2)) / ω)
        (f' := fun s ↦ Real.cos (ω * (s - s₁ / 2)))
        (fun s _ ↦ by
          refine (((hasDerivAt_id s).sub_const (s₁ / 2)).const_mul ω).sin.div_const ω
            |>.congr_deriv ?_
          change Real.cos (ω * (s - s₁ / 2)) * (ω * 1) / ω = Real.cos (ω * (s - s₁ / 2))
          field_simp [hω_ne])
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      harg_t2, sub_self, mul_zero, Real.sin_two_pi, Real.sin_zero, zero_div, sub_self]
  have hy_alt : posYOf (paramY 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt t₂ = 0 := by
    rw [posYOf_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((hs_alt.mono (Icc_subset_Icc_right hhalf_mem.2)).intervalIntegrable_of_Icc (by positivity))
      ((hs_alt.mono (Icc_subset_Icc_left hhalf_mem.1)).intervalIntegrable_of_Icc
        (by dsimp only [t₂]; linarith)),
      ← add_assoc, ← posYOf_def, hy_half, zero_add]
    rw [intervalIntegral.integral_congr (g := fun s ↦ Real.sin (ω * (s - s₁ / 2))) fun s hs ↦ by
        rw [uIcc_of_le (by dsimp only [t₂]; linarith)] at hs; rw [hθ_on s hs],
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun r ↦ -Real.cos (ω * (r - s₁ / 2)) / ω)
        (f' := fun s ↦ Real.sin (ω * (s - s₁ / 2)))
        (fun s _ ↦ by
          refine (((hasDerivAt_id s).sub_const (s₁ / 2)).const_mul ω).cos.neg.div_const ω
            |>.congr_deriv ?_
          change -(-Real.sin (ω * (s - s₁ / 2)) * (ω * 1)) / ω = Real.sin (ω * (s - s₁ / 2))
          field_simp [hω_ne])
        (Continuous.intervalIntegrable (by fun_prop) _ _),
      harg_t2, sub_self, mul_zero, Real.cos_two_pi, Real.cos_zero, sub_self]
  have heff : controlEffort t₂ u_alt =
      (∫ s in (0 : ℝ)..(s₁ / 2), (1 / 2 : ℝ) * (u_param s) ^ 2) + Real.pi ^ 2 / s₁ := by
    rw [controlEffort_def, ← intervalIntegral.integral_add_adjacent_intervals
      ((hu_alt_l2.intervalIntegrable_sq (left_mem_Icc.mpr ht₂_pos.le) hhalf_mem).const_mul (1 / 2))
      ((hu_alt_l2.intervalIntegrable_sq hhalf_mem (right_mem_Icc.mpr ht₂_pos.le)).const_mul
        (1 / 2))]
    have hl : ∫ s in (0 : ℝ)..(s₁ / 2), (1 / 2 : ℝ) * (u_alt s) ^ 2 =
        ∫ s in (0 : ℝ)..(s₁ / 2), (1 / 2 : ℝ) * (u_param s) ^ 2 :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le (by positivity)] at hs; simp [u_alt, u_param, hs.2]
    have hcongr_r : ∀ s ∈ Ioc (s₁ / 2) t₂,
        (1 / 2 : ℝ) * (u_alt s) ^ 2 = (1 / 2 : ℝ) * ω ^ 2 := fun s hs ↦ by
      simp [u_alt, ω, not_le.mpr hs.1]
    have hr : ∫ s in (s₁ / 2)..t₂, (1 / 2 : ℝ) * (u_alt s) ^ 2 = Real.pi ^ 2 / s₁ := by
      rw [intervalIntegral.integral_of_le (by dsimp only [t₂]; linarith),
        setIntegral_congr_fun measurableSet_Ioc hcongr_r,
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        ENNReal.toReal_ofReal (by dsimp only [t₂]; linarith), ht_sub]
      dsimp only [ω]; field_simp [hs₁_pos.ne']
    rw [hl, hr]
  exact ⟨isFeasibleControl_mk ht₂_pos hu_alt_l2 hx_alt hy_alt, heff⟩

private lemma figure8_paramU_rev_effort {βStar : ℝ}
    (hβ : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2)) :
    let s₁ : ℝ := halfPeriod 1 βStar
    let t₂ : ℝ := (5 / 2 : ℝ) * s₁
    let u_param : ℝ → ℝ := fun s ↦ paramU 1 βStar (t₂ - s)
    controlEffort t₂ u_param =
      (∫ s in (0 : ℝ)..(s₁ / 2), (1 / 2 : ℝ) * (u_param s) ^ 2) +
        ∫ r in (0 : ℝ)..s₁, (paramU 1 βStar r) ^ 2 := by
  intro s₁ t₂ u_param
  have hβ_pi : βStar ∈ Ioo 0 Real.pi :=
    ⟨by linarith [Real.pi_pos, hβ.1], by linarith [Real.pi_pos, hβ.2]⟩
  have hs₁_pos : 0 < s₁ := halfPeriod_pos one_pos hβ_pi
  have ht₂_pos : 0 < t₂ := by positivity
  have hu_l2 : IsL2Control t₂ u_param := isL2Control_of_continuousOn
    ((continuousOn_paramU 1 βStar).comp (continuous_const.sub continuous_id).continuousOn
      fun _ hs ↦ sub_nonneg.mpr hs.2)
  have hhalf_mem : s₁ / 2 ∈ Icc 0 t₂ := ⟨by positivity, by dsimp only [t₂]; linarith⟩
  rw [controlEffort_def, ← intervalIntegral.integral_add_adjacent_intervals
    ((hu_l2.intervalIntegrable_sq (left_mem_Icc.mpr ht₂_pos.le) hhalf_mem).const_mul (1 / 2))
    ((hu_l2.intervalIntegrable_sq hhalf_mem (right_mem_Icc.mpr ht₂_pos.le)).const_mul (1 / 2))]
  congr 1
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun r ↦ (1 / 2 : ℝ) * (paramU 1 βStar r) ^ 2) t₂ (a := s₁ / 2) (b := t₂)
  rw [sub_self, show t₂ - s₁ / 2 = 2 * s₁ by dsimp only [t₂]; ring] at hsub
  change ∫ s in (s₁ / 2)..t₂, (1 / 2 : ℝ) * (paramU 1 βStar (t₂ - s)) ^ 2 = _
  rw [hsub]
  have hU_int (a b : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun r ↦ (1 / 2 : ℝ) * (paramU 1 βStar r) ^ 2) volume a b :=
    ((continuousOn_const.mul ((continuousOn_paramU 1 βStar).pow 2)).mono
      (fun _ (hr : _ ∈ Icc a b) ↦ ha.trans hr.1)).intervalIntegrable_of_Icc hab
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hU_int 0 s₁ le_rfl hs₁_pos.le) (hU_int s₁ (2 * s₁) hs₁_pos.le (by linarith))]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun τ ↦ (1 / 2 : ℝ) * (paramU 1 βStar τ) ^ 2) s₁ (a := 0) (b := s₁)
  rw [add_zero, show s₁ + s₁ = 2 * s₁ by ring] at hshift
  have hperiod : ∫ τ in (0 : ℝ)..s₁, (1 / 2 : ℝ) * (paramU 1 βStar (s₁ + τ)) ^ 2 =
      ∫ τ in (0 : ℝ)..s₁, (1 / 2 : ℝ) * (paramU 1 βStar τ) ^ 2 :=
    intervalIntegral.integral_congr fun τ hτ ↦ by
      rw [uIcc_of_le hs₁_pos.le] at hτ
      rw [paramU_eq_mul_paramEta, paramU_eq_mul_paramEta, one_mul, one_mul]
      change (1 / 2 : ℝ) * (paramEta 1 βStar (halfPeriod 1 βStar + τ)) ^ 2 = _
      rw [paramEta_halfPeriod_add one_pos hβ_pi hτ.1, neg_sq]
  rw [← hshift, hperiod, ← two_mul, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun r _ ↦ by ring

private lemma figure8_circle_comparison_of {βStar : ℝ}
    (hβ : βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2))
    (hxi : paramXi 1 βStar (halfPeriod 1 βStar) = 0) :
    let s₁ : ℝ := halfPeriod 1 βStar
    let t₂ : ℝ := (5 / 2 : ℝ) * s₁
    let u_param : ℝ → ℝ := fun s ↦ paramU 1 βStar (t₂ - s)
    let u_alt : ℝ → ℝ := fun s ↦ if s ≤ s₁ / 2 then paramU 1 βStar (t₂ - s) else Real.pi / s₁
    (0 : ℝ) < 1 ∧ βStar ∈ Ioo 0 Real.pi ∧ 0 < s₁ ∧ 0 < t₂ ∧
      paramExitTime 1 βStar = ⊤ ∧ (t₂ : WithTop ℝ) < paramExitTime 1 βStar ∧
      (∀ k : ℕ, t₂ ≠ (k : ℝ) * s₁) ∧
      0 < paramR 1 βStar t₂ ∧ |paramCosSigma 1 βStar t₂| < 1 ∧
      paramSigma 1 βStar t₂ ∈ Ioo 0 Real.pi ∧ paramR 1 βStar t₂ < t₂ ∧
      IsPolarFeasible (paramR 1 βStar t₂) (paramSigma 1 βStar t₂) t₂ ∧
      IsExtremal t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂)
        (1 * Real.cos βStar) (1 * Real.sin βStar) u_param ∧
      IsFeasibleControl t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂) u_alt ∧
      controlEffort t₂ u_alt < controlEffort t₂ u_param ∧
      ¬ IsOptimalControl t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂)
        u_param := by
  intro s₁ t₂ u_param u_alt
  obtain ⟨hβ_pi, hexit⟩ := figure8_exit_eq_top hβ hxi
  have hs₁_pos : 0 < s₁ := halfPeriod_pos one_pos hβ_pi
  have ht₂_pos : 0 < t₂ := by positivity
  have hexit_lt : (t₂ : WithTop ℝ) < paramExitTime 1 βStar := by
    rw [hexit]; exact WithTop.coe_lt_top t₂
  have hne_mul : ∀ k : ℕ, t₂ ≠ (k : ℝ) * s₁ := fun k hk ↦ by
    have hk' : (5 / 2 : ℝ) = (k : ℝ) := mul_right_cancel₀ hs₁_pos.ne' hk
    have hnat : ((5 : ℕ) : ℝ) = ((2 * k : ℕ) : ℝ) := by push_cast; linarith
    have h5 : 5 = 2 * k := Nat.cast_injective hnat
    omega
  have hR_pos : 0 < paramR 1 βStar t₂ :=
    paramR_pos_of_ne_nat_mul_halfPeriod_of_paramXi_eq_zero one_pos hβ_pi hxi ht₂_pos hne_mul
  have hcos_lt : |paramCosSigma 1 βStar t₂| < 1 :=
    abs_paramCosSigma_lt_one_of_paramR_pos_of_paramXi_eq_zero one_pos hβ_pi hxi ht₂_pos hR_pos
  have hSigma : paramSigma 1 βStar t₂ ∈ Ioo 0 Real.pi :=
    paramSigma_mem_Ioo_of_abs_cos_lt_one hcos_lt
  have hR_lt : paramR 1 βStar t₂ < t₂ := paramR_lt_of_pos one_pos hβ_pi ht₂_pos
  have hpf : IsPolarFeasible (paramR 1 βStar t₂) (paramSigma 1 βStar t₂) t₂ := by
    rw [isPolarFeasible_iff]
    exact ⟨hR_pos, Ioo_subset_Icc_self hSigma, ht₂_pos, hR_lt.le, fun heq ↦ absurd heq hR_lt.ne⟩
  have hext := isExtremal_paramU_rev 1 βStar ht₂_pos
  obtain ⟨halt_feas, halt_eff⟩ := figure8_circle_alt_effort hβ hxi
  have hparam_eff := figure8_paramU_rev_effort hβ
  have hftc_eta : ∫ s in (0 : ℝ)..s₁, paramEta 1 βStar s = 2 * Real.pi - 2 * βStar := by
    have hint : IntervalIntegrable (fun s ↦ -1 * paramEta 1 βStar s) volume 0 s₁ :=
      (continuousOn_const.mul ((continuousOn_paramEta 1 βStar).mono
        Icc_subset_Ici_self)).intervalIntegrable_of_Icc hs₁_pos.le
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs₁_pos.le
      ((continuousOn_paramPsi 1 βStar).mono Icc_subset_Ici_self)
      (fun s hs ↦ paramPsi_hasDerivAt 1 βStar hs.1) hint
    have hrew : (fun s ↦ -1 * paramEta 1 βStar s) = fun s ↦ -paramEta 1 βStar s := by
      ext s; ring
    rw [hrew, intervalIntegral.integral_neg, paramPsi_halfPeriod one_pos hβ_pi,
      paramPsi_zero] at hftc
    linarith
  have hU_int : ∫ s in (0 : ℝ)..s₁, paramU 1 βStar s = 2 * Real.pi - 2 * βStar := by
    rw [intervalIntegral.integral_congr (g := paramEta 1 βStar) fun s _ ↦ by
        rw [paramU_eq_mul_paramEta, one_mul], hftc_eta]
  have hcs := cauchy_schwarz_interval hs₁_pos
    ((continuousOn_paramU 1 βStar).mono Icc_subset_Ici_self)
  rw [hU_int] at hcs
  have hdiv_lt : Real.pi ^ 2 / s₁ < (2 * Real.pi - 2 * βStar) ^ 2 / s₁ :=
    div_lt_div_of_pos_right (by nlinarith [Real.pi_pos, hβ.2]) hs₁_pos
  have heff_lt : controlEffort t₂ u_alt < controlEffort t₂ u_param := by
    dsimp only at halt_eff hparam_eff; linarith
  exact ⟨one_pos, hβ_pi, hs₁_pos, ht₂_pos, hexit, hexit_lt, hne_mul, hR_pos, hcos_lt,
    hSigma, hR_lt, hpf, hext, halt_feas, heff_lt, fun hopt ↦ by linarith [hopt.effort_le halt_feas]⟩

/-- Third refutation of Lemma 5 (,
Eq. , `main.tex:416-425`): for the figure-8 parameter
`β* ∈ (π / 6, π / 2)` at `t₂ = (5 / 2) * s₁`, `0 < t₂ < paramExitTime 1 β* = ⊤` and
`(paramR, paramSigma, t₂) ∈ IsPolarFeasible` with `paramSigma ∈ (0, π)`, and `u_param` is an
extremal, YET `u_param` is strictly beaten in `controlEffort` by switching at `s₁ / 2` from
`(0, 0, 0)` to a constant-turn `2π` circle. -/
theorem lemma5_refuted_figure8_circle_comparison :
    ∃ βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2),
      let s₁ : ℝ := halfPeriod 1 βStar
      let t₂ : ℝ := (5 / 2 : ℝ) * s₁
      let u_param : ℝ → ℝ := fun s ↦ paramU 1 βStar (t₂ - s)
      let u_alt : ℝ → ℝ := fun s ↦ if s ≤ s₁ / 2 then paramU 1 βStar (t₂ - s) else Real.pi / s₁
      (0 : ℝ) < 1 ∧ βStar ∈ Ioo 0 Real.pi ∧ 0 < s₁ ∧ 0 < t₂ ∧
        paramExitTime 1 βStar = ⊤ ∧ (t₂ : WithTop ℝ) < paramExitTime 1 βStar ∧
        (∀ k : ℕ, t₂ ≠ (k : ℝ) * s₁) ∧
        0 < paramR 1 βStar t₂ ∧ |paramCosSigma 1 βStar t₂| < 1 ∧
        paramSigma 1 βStar t₂ ∈ Ioo 0 Real.pi ∧ paramR 1 βStar t₂ < t₂ ∧
        IsPolarFeasible (paramR 1 βStar t₂) (paramSigma 1 βStar t₂) t₂ ∧
        IsExtremal t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂)
          (1 * Real.cos βStar) (1 * Real.sin βStar) u_param ∧
        IsFeasibleControl t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂)
          u_alt ∧
        controlEffort t₂ u_alt < controlEffort t₂ u_param ∧
        ¬ IsOptimalControl t₂ (paramX 1 βStar t₂) (paramY 1 βStar t₂) (paramTheta 1 βStar t₂)
          u_param := by
  obtain ⟨βStar, hβ, hxi, _⟩ := exists_figure8_beta
  exact ⟨βStar, hβ, figure8_circle_comparison_of hβ hxi⟩

/-! ### Literal Disproof of Lemma 5 and Joint Non-Vacuity Witness -/

/-- Literal disproof of Lemma 5 (, Eq. ,
`main.tex:416-425`): the universal statement fails over `0 < t ≤ paramExitTime α β`, both
`IsPolarFeasible` and `IsOptimalControl` fail even on the strict interior `0 < t < paramExitTime`,
and no single-valued optimal command function `C(r_c, σ_c, t_g)` exists. -/
theorem lemma5_literal_disproof :
    (¬ ∀ α β t : ℝ, 0 < α → β ∈ Icc 0 Real.pi →
      (0 < t ∧ (t : WithTop ℝ) ≤ paramExitTime α β) →
      IsPolarFeasible (paramR α β t) (paramSigma α β t) t ∧
        IsOptimalControl t (paramX α β t) (paramY α β t) (paramTheta α β t)
          (fun s ↦ paramU α β (t - s))) ∧
      (¬ ∀ α β t : ℝ, 0 < α → β ∈ Icc 0 Real.pi →
        (0 < t ∧ (t : WithTop ℝ) < paramExitTime α β) →
        IsPolarFeasible (paramR α β t) (paramSigma α β t) t) ∧
      (¬ ∀ α β t : ℝ, 0 < α → β ∈ Icc 0 Real.pi →
        (0 < t ∧ (t : WithTop ℝ) < paramExitTime α β) →
        IsPolarFeasible (paramR α β t) (paramSigma α β t) t →
        IsOptimalControl t (paramX α β t) (paramY α β t) (paramTheta α β t)
          (fun s ↦ paramU α β (t - s))) ∧
      (¬ ∃ C : ℝ → ℝ → ℝ → ℝ,
        ∀ t_f x₀ y₀ θ₀ u, IsOptimalControl t_f x₀ y₀ θ₀ u →
          ContinuousOn u (Icc 0 t_f) → 0 < polarRadius x₀ y₀ →
          C (polarRadius x₀ y₀) (lookAngle x₀ y₀ θ₀) t_f = u 0) := by
  obtain ⟨h1, hβ, hs₁, _, hexit, _, _, _, hpf, _, hnot_opt⟩ :=
    lemma5_refuted_pi_sixth_nonoptimal
  obtain ⟨βStar, hβStar, _, hβStar_pi, _, hs₁_fig, hexit_fig, _, hnot_pf⟩ :=
    lemma5_refuted_figure8_zero_radius
  refine ⟨?_, ?_, ?_, not_exists_singleValued_command⟩
  · intro hall
    exact hnot_opt (hall 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6)) h1
      (Ioo_subset_Icc_self hβ) ⟨hs₁, hexit.le⟩).2
  · intro hall
    exact hnot_pf (hall 1 βStar (halfPeriod 1 βStar) one_pos
      (Ioo_subset_Icc_self hβStar_pi) ⟨hs₁_fig, hexit_fig⟩)
  · intro hall
    exact hnot_opt (hall 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6)) h1
      (Ioo_subset_Icc_self hβ) ⟨hs₁, hexit⟩ hpf)

/-- Joint non-vacuity of the standing and local hypotheses of the repaired interior theorems
(`lemma1_repaired_interior_polar`, `lemma4_repaired`) and the Lemma 5 refutations:
`(1, π / 2, 2)` is strictly interior in `IsPolarFeasible`, realizes a continuous optimal Pontryagin
extremal via `lemma4_repaired`, and `(1, π / 6)` and `(1, β*)` satisfy the exact refutation
hypotheses. -/
theorem standing_hypotheses_nonvacuous :
    (IsPolarFeasible 1 (Real.pi / 2) 2 ∧ (1 : ℝ) < 2 ∧
      (∃ p_x p_y : ℝ, ∃ u : ℝ → ℝ,
        polarRadius (-1 : ℝ) 0 = 1 ∧
        lookAngle (-1 : ℝ) 0 (-(Real.pi / 2)) = Real.pi / 2 ∧
        IsExtremal 2 (-1) 0 (-(Real.pi / 2)) p_x p_y u ∧
        IsOptimalControl 2 (-1) 0 (-(Real.pi / 2)) u ∧
        ContinuousOn u (Icc 0 2) ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          0 < polarRadius (posXOf (-1) (-(Real.pi / 2)) u t)
            (posYOf 0 (-(Real.pi / 2)) u t)) ∧
        (∀ t ∈ Ioo (0 : ℝ) 2,
          |cosLookAngle (posXOf (-1) (-(Real.pi / 2)) u t)
            (posYOf 0 (-(Real.pi / 2)) u t) (headingOf (-(Real.pi / 2)) u t)| < 1)) ∧
      (∃ α > 0, ∃ β ∈ Ioo 0 Real.pi,
        (∀ s ∈ Ioc 0 2, paramCosSigma α β s ≠ 1) ∧
        (2 : WithTop ℝ) < paramExitTime α β ∧
        paramR α β 2 = 1 ∧ paramSigma α β 2 = Real.pi / 2 ∧
        IsOptimalInitialControl 1 (Real.pi / 2) 2 (paramU α β 2))) ∧
    ((0 : ℝ) < 1 ∧ Real.pi / 6 ∈ Ioo 0 Real.pi ∧ 0 < halfPeriod 1 (Real.pi / 6) ∧
      ((halfPeriod 1 (Real.pi / 6) : ℝ) : WithTop ℝ) < paramExitTime 1 (Real.pi / 6) ∧
      IsPolarFeasible (paramR 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6)))
        (paramSigma 1 (Real.pi / 6) (halfPeriod 1 (Real.pi / 6))) (halfPeriod 1 (Real.pi / 6))) ∧
    (∃ βStar ∈ Ioo (Real.pi / 6) (Real.pi / 2),
      let s₁ : ℝ := halfPeriod 1 βStar
      let t₂ : ℝ := (5 / 2 : ℝ) * s₁
      paramExitTime 1 βStar = ⊤ ∧ 0 < s₁ ∧ (s₁ : WithTop ℝ) < paramExitTime 1 βStar ∧
        paramR 1 βStar s₁ = 0 ∧
        0 < t₂ ∧ (t₂ : WithTop ℝ) < paramExitTime 1 βStar ∧
        IsPolarFeasible (paramR 1 βStar t₂) (paramSigma 1 βStar t₂) t₂) := by
  have hpf : IsPolarFeasible 1 (Real.pi / 2) 2 := by
    rw [isPolarFeasible_iff]
    exact ⟨one_pos, ⟨by positivity, by linarith [Real.pi_pos]⟩, two_pos, by norm_num,
      fun h ↦ by norm_num at h⟩
  obtain ⟨u_raw, hu_raw⟩ := hpf.exists_isOptimalControl
  obtain ⟨p_x, p_y, hext, hopt, _⟩ := isOptimalControl_exists_extremal hu_raw
  let u_ext : ℝ → ℝ :=
    fun t ↦ p_x * posYOf 0 (-(Real.pi / 2)) u_raw t - p_y * posXOf (-1) (-(Real.pi / 2)) u_raw t
  change IsExtremal 2 (-1) 0 (-(Real.pi / 2)) p_x p_y u_ext at hext
  change IsOptimalControl 2 (-1) 0 (-(Real.pi / 2)) u_ext at hopt
  have hr1 : polarRadius (-1 : ℝ) 0 = 1 := polarRadius_neg_left_zero zero_le_one
  have hlook : lookAngle (-1 : ℝ) 0 (-(Real.pi / 2)) = Real.pi / 2 :=
    lookAngle_neg_left_zero one_pos ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpol := lemma1_repaired_interior_polar (by rw [hr1]; norm_num : polarRadius (-1 : ℝ) 0 < 2)
    hopt hext.cont
  obtain ⟨α, hα, β, hβ, _, _, hsig, hR, hSigma, hinit⟩ := lemma4_repaired hpf (by norm_num)
  obtain ⟨hIoc, hexit_lt⟩ := hsig (half_pos Real.pi_pos)
  obtain ⟨h1, hβ6, hs₁6, _, hexit6, _, _, _, hpf6, _⟩ := lemma5_refuted_pi_sixth_nonoptimal
  obtain ⟨βStar, hβStar, hxi, _⟩ := exists_figure8_beta
  obtain ⟨_, _, hexit_f, hs₁_f, hs₁_lt, hR0, _⟩ := figure8_zero_radius_of hβStar hxi
  obtain ⟨_, _, _, ht₂_f, _, ht₂_lt, _, _, _, _, _, hpf_t2, _⟩ :=
    figure8_circle_comparison_of hβStar hxi
  refine ⟨⟨hpf, by norm_num, ⟨p_x, p_y, u_ext, hr1, hlook, hext, hopt, hext.cont,
      hpol.1, hpol.2.1⟩, ⟨α, hα, β, hβ, hIoc, hexit_lt, hR, hSigma, hinit⟩⟩,
    ⟨h1, hβ6, hs₁6, hexit6, hpf6⟩,
    ⟨βStar, hβStar, hexit_f, hs₁_f, hs₁_lt, hR0, ht₂_f, ht₂_lt, hpf_t2⟩⟩

end Papers.arxiv_2201_02021

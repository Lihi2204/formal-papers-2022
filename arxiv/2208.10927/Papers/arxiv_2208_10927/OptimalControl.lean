module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Cook, Suzanne Lenhart, William
   Hager, Guoxun Chen, "Optimally Controlling Nutrition and Propulsion Force in a Long Distance
   Running Race", arXiv:2208.10927, https://arxiv.org/abs/2208.10927. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Papers.arxiv_2208_10927.FuelAndBenchmarks

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic

/-!
# Optimal Control Formulation and Existence of Optimal Runner Force

Optimal control problem formulation, admissible `L²(0, T)` force
set `\mathcal{U}`, nonemptiness via zero force, existence of an optimal propulsive force `f^*` for
every nutrition intake strategy (Theorem in Section 4.2), and outer optimization over finite sets of
nutrition strategies from Cook, Lenhart, Hager, and Chen (`arXiv:2208.10927`).

## Main declarations

* `runnerDistance`, `IsAdmissibleRunnerForce`, `admissibleRunnerForces`.
* `zero_mem_admissibleRunnerForces`, `bddAbove_runnerDistance_admissible`.
* `exists_optimal_runner_force`: main existence theorem (Section 4.2 Theorem) proved via
  `Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`.
* `exists_optimal_runner_strategy_and_force`: joint maximization over a finite nonempty set `S` of
  nutrition strategies.
* `admissibleRunnerForces_mono_source`, `optimal_runnerDistance_mono_source`,
  `runnerGlycogenEnergy_anti_glyc`, `admissibleRunnerForces_anti_glyc`,
  `optimal_runnerDistance_anti_glyc`: monotonicity of admissible controls and optimal distance in
  nutrition intake `s` and antitonicity in the glycogen-allocation curve `glyc` (Section 6.2).

## Source correspondence

* `SIAPRunningCookResubmit7_7.tex` (`arXiv:2208.10927`):
  * Section 4.1: `runnerDistance`, `IsAdmissibleRunnerForce`,
    `admissibleRunnerForces`, `exists_optimal_runner_strategy_and_force`.
  * Section 4.2 (Theorem, lines 730–784): `zero_mem_admissibleRunnerForces`,
    `exists_optimal_runner_force`.
  * Section 6.2 (lines 1456, 1490, 1614, 1734; Table `\label{table:VLaR}`):
    `admissibleRunnerForces_mono_source`, `optimal_runnerDistance_mono_source`,
    `runnerGlycogenEnergy_anti_glyc`, `admissibleRunnerForces_anti_glyc`,
    `optimal_runnerDistance_anti_glyc`.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2208_10927/Estimate.lean` for the
repaired Section 4.2 integral estimate and counterexample to line 764.
-/

@[expose] public section

namespace Papers.arxiv_2208_10927

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

/-! ### Objective functional and admissible force set -/

section Setup

/-- Total distance functional `J(f) = ∫ t in 0..T, V(t)` evaluated along the
velocity rollout `runnerVelocity τ V₀ f`. -/
noncomputable def runnerDistance (τ V₀ T : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, runnerVelocity τ V₀ f t

theorem runnerDistance_def (τ V₀ T : ℝ) (f : ℝ → ℝ) :
    runnerDistance τ V₀ T f = ∫ t in (0 : ℝ)..T, runnerVelocity τ V₀ f t := rfl

@[grind =]
theorem runnerDistance_apply (τ V₀ T : ℝ) (f : ℝ → ℝ) :
    runnerDistance τ V₀ T f = ∫ t in (0 : ℝ)..T, runnerVelocity τ V₀ f t := rfl

/-- Total distance vanishes on a zero-horizon race `T = 0`. -/
@[simp]
theorem runnerDistance_zero_horizon (τ V₀ : ℝ) (f : ℝ → ℝ) : runnerDistance τ V₀ 0 f = 0 := by
  simp [runnerDistance_apply]

/-- Nonnegativity of `runnerDistance` when `0 ≤ T`, `0 ≤ V₀`, and `0 ≤ᵐ f` on `[0, T]`. -/
theorem runnerDistance_nonneg {τ V₀ T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hV₀ : 0 ≤ V₀) (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r) :
    0 ≤ runnerDistance τ V₀ T f :=
  intervalIntegral.integral_nonneg hT fun t ht ↦ runnerVelocity_nonneg hV₀ hf₀ t ht

/-- Uniform upper bound `runnerDistance τ V₀ T f ≤ T * (V₀ + f_max * τ)` for `0 ≤ T`, `0 < τ`,
`0 ≤ V₀`, `0 ≤ f_max`, and `f ≤ᵐ f_max` on `[0, T]`. -/
theorem runnerDistance_le_of_ae_le {τ V₀ f_max T : ℝ} {f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hV₀ : 0 ≤ V₀) (hf_max : 0 ≤ f_max)
    (hf : IntegrableOn f (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), f r ≤ f_max) :
    runnerDistance τ V₀ T f ≤ T * (V₀ + f_max * τ) := by
  have hi := (continuousOn_runnerVelocity (V₀ := V₀) hT hτ hf).intervalIntegrable_of_Icc
    (μ := volume) hT
  have hle_int := intervalIntegral.integral_mono_on hT hi intervalIntegrable_const
    fun t ht ↦ runnerVelocity_le_of_ae_le hτ hV₀ hf_max hf hle t ht
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, runnerDistance_apply]
    using hle_int

/-- Almost-everywhere congruence of `runnerDistance` on `[0, T]` with respect to `f`. -/
theorem runnerDistance_congr_ae {τ V₀ T : ℝ} {f₁ f₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hf : f₁ =ᵐ[volume.restrict (Icc 0 T)] f₂) :
    runnerDistance τ V₀ T f₁ = runnerDistance τ V₀ T f₂ := by
  rw [runnerDistance_apply, runnerDistance_apply]
  exact intervalIntegral.integral_congr (uIcc_of_le hT ▸ runnerVelocity_congr_ae hf)

/-- Admissible control predicate for `\mathcal{U}` (Section 4.1–4.2): `f ∈ L²([0, T])`,
`f t ∈ [0, f_max]` a.e. on `[0, T]`, and both `runnerFatEnergy` and `runnerGlycogenEnergy`
stay nonnegative on `[0, T]`. -/
def IsAdmissibleRunnerForce (τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ)
    (glyc s f : ℝ → ℝ) : Prop :=
  MemLp f 2 (volume.restrict (Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc f t) ∧
    (∀ t ∈ Icc 0 T, 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t)

theorem isAdmissibleRunnerForce_def (τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ)
    (glyc s f : ℝ → ℝ) :
    IsAdmissibleRunnerForce τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s f =
      (MemLp f 2 (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc f t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t)) := rfl

@[simp, grind =]
theorem isAdmissibleRunnerForce_iff (τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ)
    (glyc s f : ℝ → ℝ) :
    IsAdmissibleRunnerForce τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s f ↔
      MemLp f 2 (volume.restrict (Icc 0 T)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc f t) ∧
        (∀ t ∈ Icc 0 T, 0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f t) := Iff.rfl

/-- Set `\mathcal{U}` of admissible propulsive force controls for nutrition strategy `s`. -/
def admissibleRunnerForces (τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ)
    (glyc s : ℝ → ℝ) : Set (ℝ → ℝ) :=
  {f | IsAdmissibleRunnerForce τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s f}

theorem mem_admissibleRunnerForces_iff (τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ)
    (glyc s f : ℝ → ℝ) :
    f ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s ↔
      IsAdmissibleRunnerForce τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s f := Iff.rfl

/-- Helper extracting `IntegrableOn f (Icc 0 T)` from `IsAdmissibleRunnerForce`. -/
theorem IsAdmissibleRunnerForce.integrableOn
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s f : ℝ → ℝ}
    (hf : IsAdmissibleRunnerForce τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s f) :
    IntegrableOn f (Icc 0 T) :=
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  hf.1.integrable one_le_two

/-- The zero propulsive force `f = 0` belongs to `admissibleRunnerForces` whenever `0 ≤ f_max`,
`0 ≤ c₃, 0 ≤ c₄`, `0 ≤ E_G0, 0 ≤ E_F0, 0 ≤ N₀`, and `0 ≤ᵐ s` on `[0, T]`. -/
theorem zero_mem_admissibleRunnerForces
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s : ℝ → ℝ}
    (hf_max : 0 ≤ f_max) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hEG0 : 0 ≤ E_G0) (hEF0 : 0 ≤ E_F0) (hN₀ : 0 ≤ N₀)
    (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    (0 : ℝ → ℝ) ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s :=
  ⟨MemLp.zero, Eventually.of_forall fun _ ↦ ⟨le_rfl, hf_max⟩,
    runnerFatEnergy_nonneg_of_zero_force hEF0,
    runnerGlycogenEnergy_nonneg_of_zero_force hc₃ hc₄ hEG0 hN₀ hs₀⟩

/-- Uniform upper boundedness of the image `runnerDistance τ V₀ T '' admissibleRunnerForces ...`. -/
theorem bddAbove_runnerDistance_admissible
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hV₀ : 0 ≤ V₀) (hf_max : 0 ≤ f_max) :
    BddAbove (runnerDistance τ V₀ T ''
      admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s) := by
  refine ⟨T * (V₀ + f_max * τ), ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  exact runnerDistance_le_of_ae_le hT hτ hV₀ hf_max hf.integrableOn
    (hf.2.1.mono fun _ ht ↦ ht.2)

end Setup

/-! ### Main existence theorem (Section 4.2) and joint nutrition-strategy maximization -/

section Existence

private lemma memLp_two_of_ae_mem_Icc {f_max T : ℝ} {f : ℝ → ℝ}
    (hm : AEStronglyMeasurable f (volume.restrict (Icc 0 T)))
    (hb : ∀ᵐ t ∂volume.restrict (Icc 0 T), f t ∈ Icc 0 f_max) :
    MemLp f 2 (volume.restrict (Icc 0 T)) := by
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  refine MemLp.of_bound hm f_max (hb.mono fun t ht ↦ ?_)
  rw [Real.norm_of_nonneg ht.1]; exact ht.2

private lemma intervalIntegrable_of_integrableOn_Icc_zero {g : ℝ → ℝ} {T t : ℝ}
    (hg : IntegrableOn g (Icc 0 T)) (ht : t ∈ Icc 0 T) :
    IntervalIntegrable g volume 0 t :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    (hg.mono_set (Icc_subset_Icc_right ht.2))

private lemma integrableOn_fatDrain (a : ℝ) {T : ℝ} {glyc f V : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun r ↦ a * f r * V r * (1 - glyc (V r))) (Icc 0 T) := by
  have hcont : ContinuousOn (fun r ↦ V r * (1 - glyc (V r))) (Icc 0 T) :=
    hV.mul ((continuousOn_const (c := (1 : ℝ))).sub (hglyc.comp_continuousOn hV))
  exact (IntegrableOn.mul_continuousOn (hf.const_mul a) hcont isCompact_Icc).congr_fun
    (fun _ _ ↦ by ring) measurableSet_Icc

private lemma integrableOn_neg_fatDrain (a : ℝ) {T : ℝ} {glyc f V : ℝ → ℝ}
    (hglyc : Continuous glyc) (hf : IntegrableOn f (Icc 0 T)) (hV : ContinuousOn V (Icc 0 T)) :
    IntegrableOn (fun r ↦ -a * f r * V r * (1 - glyc (V r))) (Icc 0 T) :=
  (integrableOn_fatDrain a hglyc hf hV).neg.congr_fun
    (fun _ _ ↦ by simp only [Pi.neg_apply]; ring) measurableSet_Icc

private lemma integral_fin_three_apply {g : ℝ → (Fin 3 → ℝ)} {a b : ℝ}
    (hg : IntervalIntegrable g volume a b) (i : Fin 3) :
    (∫ s in a..b, g s) i = ∫ s in a..b, g s i := by
  let projI : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ ↦ ℝ) i
  exact (projI.intervalIntegral_comp_comm hg).symm

/-- **Existence of Optimal Propulsive Force (Cook–Lenhart–Hager–Chen, Section 4.2 Theorem).**
Given any nutrition strategy `s ∈ L¹([0, T])` with `0 ≤ᵐ s`, continuous fuel-allocation function
`glyc : ℝ → ℝ`, horizon `0 ≤ T`, resistance constant `0 < τ`, and nonnegative parameters and initial
data `0 ≤ f_max, c₃, c₄, V₀, E_G0, E_F0, N₀`, there exists an admissible optimal control
`f_star ∈ admissibleRunnerForces ...` maximizing `runnerDistance τ V₀ T` over
`admissibleRunnerForces ...`. -/
theorem exists_optimal_runner_force
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf_max : 0 ≤ f_max)
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hV₀ : 0 ≤ V₀) (hEG0 : 0 ≤ E_G0) (hEF0 : 0 ≤ E_F0) (hN₀ : 0 ≤ N₀)
    (hglyc : Continuous glyc)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    ∃ f_star ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s,
      IsMaxOn (runnerDistance τ V₀ T)
        (admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s) f_star := by
  set U_ad := admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s
  rcases hT.eq_or_lt with rfl | hT_pos
  · refine ⟨0, zero_mem_admissibleRunnerForces hf_max hc₃ hc₄ hEG0 hEF0 hN₀ hs₀, ?_⟩
    intro f _
    change runnerDistance τ V₀ 0 f ≤ runnerDistance τ V₀ 0 0
    simp
  have hzero_mem : (0 : ℝ → ℝ) ∈ U_ad :=
    zero_mem_admissibleRunnerForces hf_max hc₃ hc₄ hEG0 hEF0 hN₀ hs₀
  have hbdd : BddAbove (runnerDistance τ V₀ T '' U_ad) :=
    bddAbove_runnerDistance_admissible hT hτ hV₀ hf_max
  have hne : (runnerDistance τ V₀ T '' U_ad).Nonempty := ⟨_, mem_image_of_mem _ hzero_mem⟩
  set J_star : ℝ := sSup (runnerDistance τ V₀ T '' U_ad)
  have hex_seq : ∀ n : ℕ, ∃ fn ∈ U_ad,
      J_star - 1 / ((n : ℝ) + 1) < runnerDistance τ V₀ T fn := fun n ↦ by
    obtain ⟨y, ⟨fn, hfn, rfl⟩, hy⟩ :=
      exists_lt_of_lt_csSup hne (sub_lt_self J_star (by positivity : 0 < 1 / ((n : ℝ) + 1)))
    exact ⟨fn, hfn, hy⟩
  choose f_seq hf_seq_mem hf_seq_gt using hex_seq
  let U : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Icc 0 f_max
  have hU_comp : IsCompact U := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hU_conv : Convex ℝ U := convex_pi fun _ _ ↦ convex_Icc 0 f_max
  let F₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun x ↦ ![-(x 0) / τ, 0, 0]
  let F : Fin 1 → (Fin 3 → ℝ) → (Fin 3 → ℝ) :=
    fun _ x ↦ ![1, -a * x 0 * glyc (x 0), -a * x 0 * (1 - glyc (x 0))]
  have hF₀_cont : Continuous F₀ := continuous_pi fun i ↦ by
    fin_cases i
    · exact (continuous_apply (0 : Fin 3) : Continuous fun x : Fin 3 → ℝ ↦ x 0).neg.div_const τ
    · exact continuous_const
    · exact continuous_const
  have hF_cont : ∀ k : Fin 1, Continuous (F k) := fun _ ↦ continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_const
    · exact ((continuous_const.mul (continuous_apply (0 : Fin 3))).mul
        (hglyc.comp (continuous_apply (0 : Fin 3))))
    · exact ((continuous_const.mul (continuous_apply (0 : Fin 3))).mul
        (continuous_const.sub (hglyc.comp (continuous_apply (0 : Fin 3)))))
  let u : ℕ → ℝ → (Fin 1 → ℝ) := fun j t _ ↦ f_seq j t
  let y : ℕ → ℝ → (Fin 3 → ℝ) := fun j t ↦
    ![runnerVelocity τ V₀ (f_seq j) t,
      ∫ r in (0 : ℝ)..t,
        (-a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
          glyc (runnerVelocity τ V₀ (f_seq j) r)),
      runnerFatEnergy τ a V₀ E_F0 glyc (f_seq j) t]
  have hu_meas : ∀ j, AEStronglyMeasurable (u j) (volume.restrict (Icc 0 T)) := fun j ↦
    (continuous_pi fun _ : Fin 1 ↦ continuous_id).comp_aestronglyMeasurable
      (hf_seq_mem j).1.aestronglyMeasurable
  have hu_mem : ∀ j, ∀ᵐ t ∂volume.restrict (Icc 0 T), u j t ∈ U := fun j ↦
    (hf_seq_mem j).2.1.mono fun t ht _ _ ↦ ht
  set R_V : ℝ := V₀ + f_max * τ
  have hR_V_nn : 0 ≤ R_V := by positivity
  obtain ⟨M_g0, hM_g0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hglyc.continuousOn (s := Icc 0 R_V))
  set M_g : ℝ := max M_g0 0
  have hM_g_nn : 0 ≤ M_g := le_max_right _ _
  set R_W : ℝ := T * (|a| * f_max * R_V * (1 + M_g))
  set R : ℝ := max R_V (max R_W (|E_F0| + R_W))
  have hR_nn : 0 ≤ R := le_trans hR_V_nn (le_max_left _ _)
  have hy_bdd : ∃ R₀, ∀ j, ∀ t ∈ Icc 0 T, ‖y j t‖ ≤ R₀ := by
    refine ⟨R, fun j t ht ↦ ?_⟩
    rw [pi_norm_le_iff_of_nonneg hR_nn]
    have hfj_int := (hf_seq_mem j).integrableOn
    have hVj_cont := continuousOn_runnerVelocity (V₀ := V₀) hT hτ hfj_int
    have hVj_nn := runnerVelocity_nonneg (τ := τ) hV₀ ((hf_seq_mem j).2.1.mono fun _ h ↦ h.1)
    have hVj_le := runnerVelocity_le_of_ae_le hτ hV₀ hf_max hfj_int
      ((hf_seq_mem j).2.1.mono fun _ h ↦ h.2)
    have hgm : ∀ r ∈ Icc 0 T, |glyc (runnerVelocity τ V₀ (f_seq j) r)| ≤ M_g := fun r hr ↦
      (hM_g0 _ ⟨hVj_nn r hr, hVj_le r hr⟩).trans (le_max_left _ _)
    have hW_int : IntervalIntegrable (fun r ↦ -a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
        glyc (runnerVelocity τ V₀ (f_seq j) r)) volume 0 t := by
      have hcont : ContinuousOn (fun r ↦ runnerVelocity τ V₀ (f_seq j) r *
          glyc (runnerVelocity τ V₀ (f_seq j) r)) (Icc 0 T) :=
        hVj_cont.mul (hglyc.comp_continuousOn hVj_cont)
      exact intervalIntegrable_of_integrableOn_Icc_zero
        ((IntegrableOn.mul_continuousOn (hfj_int.const_mul (-a)) hcont isCompact_Icc).congr_fun
          (fun _ _ ↦ by ring) measurableSet_Icc) ht
    have hF_int := intervalIntegrable_of_integrableOn_Icc_zero
      (integrableOn_fatDrain a hglyc hfj_int hVj_cont) ht
    intro i
    fin_cases i
    · change ‖runnerVelocity τ V₀ (f_seq j) t‖ ≤ R
      rw [Real.norm_of_nonneg (hVj_nn t ht)]
      exact (hVj_le t ht).trans (le_max_left _ _)
    · change ‖∫ r in (0 : ℝ)..t, -a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
          glyc (runnerVelocity τ V₀ (f_seq j) r)‖ ≤ R
      have hnorm_le : ‖∫ r in (0 : ℝ)..t, -a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
          glyc (runnerVelocity τ V₀ (f_seq j) r)‖ ≤
          ∫ _ in (0 : ℝ)..t, |a| * f_max * R_V * (1 + M_g) := by
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        refine intervalIntegral.integral_mono_ae_restrict ht.1 hW_int.norm
          intervalIntegrable_const ?_
        rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf_seq_mem j).2.1]
          with r hfr hrt
        have hrm : r ∈ Icc 0 T := ⟨hrt.1, hrt.2.trans ht.2⟩
        have hf_r := hfr hrm
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
          abs_of_nonneg hf_r.1, abs_of_nonneg (hVj_nn r hrm)]
        have h1 : |a| * f_seq j r * runnerVelocity τ V₀ (f_seq j) r ≤ |a| * f_max * R_V :=
          mul_le_mul (mul_le_mul_of_nonneg_left hf_r.2 (abs_nonneg a)) (hVj_le r hrm)
            (hVj_nn r hrm) (mul_nonneg (abs_nonneg a) hf_max)
        exact mul_le_mul h1 ((hgm r hrm).trans (by linarith)) (abs_nonneg _) (by positivity)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hnorm_le
      have htT : t * (|a| * f_max * R_V * (1 + M_g)) ≤ R_W :=
        mul_le_mul_of_nonneg_right ht.2 (by positivity)
      exact (hnorm_le.trans htT).trans (le_trans (le_max_left _ _) (le_max_right _ _))
    · change ‖runnerFatEnergy τ a V₀ E_F0 glyc (f_seq j) t‖ ≤ R
      rw [runnerFatEnergy_apply]
      have hnorm_F : ‖∫ r in (0 : ℝ)..t, a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
          (1 - glyc (runnerVelocity τ V₀ (f_seq j) r))‖ ≤ R_W := by
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        have hle1 : (∫ r in (0 : ℝ)..t, ‖a * f_seq j r * runnerVelocity τ V₀ (f_seq j) r *
            (1 - glyc (runnerVelocity τ V₀ (f_seq j) r))‖) ≤
            ∫ _ in (0 : ℝ)..t, |a| * f_max * R_V * (1 + M_g) := by
          refine intervalIntegral.integral_mono_ae_restrict ht.1 hF_int.norm
            intervalIntegrable_const ?_
          rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (hf_seq_mem j).2.1]
            with r hfr hrt
          have hrm : r ∈ Icc 0 T := ⟨hrt.1, hrt.2.trans ht.2⟩
          have hf_r := hfr hrm
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg hf_r.1,
            abs_of_nonneg (hVj_nn r hrm)]
          have h1 : |a| * f_seq j r * runnerVelocity τ V₀ (f_seq j) r ≤ |a| * f_max * R_V :=
            mul_le_mul (mul_le_mul_of_nonneg_left hf_r.2 (abs_nonneg a)) (hVj_le r hrm)
              (hVj_nn r hrm) (mul_nonneg (abs_nonneg a) hf_max)
          have h1g : |1 - glyc (runnerVelocity τ V₀ (f_seq j) r)| ≤ 1 + M_g :=
            (abs_sub _ _).trans (by simpa only [abs_one] using add_le_add_right (hgm r hrm) 1)
          exact mul_le_mul h1 h1g (abs_nonneg _) (by positivity)
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle1
        exact hle1.trans (mul_le_mul_of_nonneg_right ht.2 (by positivity))
      exact ((norm_sub_le _ _).trans (add_le_add le_rfl hnorm_F)).trans
        (le_trans (le_max_right _ _) (le_max_right _ _))
  have hy_eq : ∀ j, ∀ t ∈ Icc 0 T, y j t = y j 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) := by
    intro j t ht
    have hfj_int := (hf_seq_mem j).integrableOn
    have hVj_cont := continuousOn_runnerVelocity (V₀ := V₀) hT hτ hfj_int
    have hW_int : IntegrableOn (fun s ↦ -a * f_seq j s * runnerVelocity τ V₀ (f_seq j) s *
        glyc (runnerVelocity τ V₀ (f_seq j) s)) (Icc 0 T) := by
      have hcont : ContinuousOn (fun s ↦ runnerVelocity τ V₀ (f_seq j) s *
          glyc (runnerVelocity τ V₀ (f_seq j) s)) (Icc 0 T) :=
        hVj_cont.mul (hglyc.comp_continuousOn hVj_cont)
      exact (IntegrableOn.mul_continuousOn (hfj_int.const_mul (-a)) hcont isCompact_Icc).congr_fun
        (fun _ _ ↦ by ring) measurableSet_Icc
    have hg_int : IntegrableOn
        (fun s ↦ F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) (Icc 0 T) := by
      rw [IntegrableOn, integrable_pi_iff]
      intro i
      fin_cases i
      · change IntegrableOn (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 0)
          (Icc 0 T)
        have h0 : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 0) =
            fun s ↦ f_seq j s - runnerVelocity τ V₀ (f_seq j) s / τ := by
          ext s; simp [F₀, F, u, y]; ring
        rw [h0]
        exact hfj_int.sub ((hVj_cont.div_const τ).integrableOn_Icc)
      · change IntegrableOn (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 1)
          (Icc 0 T)
        have h1 : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 1) =
            fun s ↦ -a * f_seq j s * runnerVelocity τ V₀ (f_seq j) s *
              glyc (runnerVelocity τ V₀ (f_seq j) s) := by
          ext s; simp [F₀, F, u, y]; ring
        rw [h1]; exact hW_int
      · change IntegrableOn (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 2)
          (Icc 0 T)
        have h2 : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 2) =
            fun s ↦ -a * f_seq j s * runnerVelocity τ V₀ (f_seq j) s *
              (1 - glyc (runnerVelocity τ V₀ (f_seq j) s)) := by
          ext s; simp [F₀, F, u, y]; ring
        rw [h2]; exact integrableOn_neg_fatDrain a hglyc hfj_int hVj_cont
    have hg_ii : IntervalIntegrable
        (fun s ↦ F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) volume 0 t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hg_int.mono_set (Icc_subset_Icc_right ht.2))
    ext i
    rw [Pi.add_apply, integral_fin_three_apply hg_ii i]
    fin_cases i
    · change y j t 0 = y j 0 0 +
          ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 0
      have heq : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 0) =
          fun s ↦ f_seq j s - runnerVelocity τ V₀ (f_seq j) s / τ := by
        ext s; simp [F₀, F, u, y]; ring
      rw [heq]; simp only [y, Matrix.cons_val_zero, runnerVelocity_zero]
      exact runnerVelocity_eq_add_intervalIntegral hT hτ hfj_int t ht
    · change y j t 1 = y j 0 1 +
          ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 1
      have heq : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 1) =
          fun s ↦ -a * f_seq j s * runnerVelocity τ V₀ (f_seq j) s *
            glyc (runnerVelocity τ V₀ (f_seq j) s) := by
        ext s; simp [F₀, F, u, y]; ring
      rw [heq]; simp [y]
    · change y j t 2 = y j 0 2 +
          ∫ s in (0 : ℝ)..t, (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 2
      have heq : (fun s ↦ (F₀ (y j s) + ∑ k : Fin 1, u j s k • F k (y j s)) 2) =
          fun s ↦ -a * f_seq j s * runnerVelocity τ V₀ (f_seq j) s *
            (1 - glyc (runnerVelocity τ V₀ (f_seq j) s)) := by
        ext s; simp [F₀, F, u, y]; ring
      rw [heq]; simp only [y, Matrix.cons_val_two, runnerFatEnergy_zero]
      exact runnerFatEnergy_eq_add_neg_intervalIntegral τ a V₀ E_F0 glyc (f_seq j) t
  obtain ⟨φ, y_lim, u_lim, hφ_mono, hu_lim_meas, hu_lim_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hT_pos hU_comp hU_conv
      hF₀_cont hF_cont hu_meas hu_mem hy_bdd hy_eq
  let f_star : ℝ → ℝ := fun t ↦ u_lim t 0
  have hf_star_meas : AEStronglyMeasurable f_star (volume.restrict (Icc 0 T)) :=
    (continuous_apply (0 : Fin 1)).comp_aestronglyMeasurable hu_lim_meas
  have hf_star_box : ∀ᵐ t ∂volume.restrict (Icc 0 T), f_star t ∈ Icc 0 f_max :=
    hu_lim_mem.mono fun t ht ↦ ht 0 (mem_univ 0)
  have hf_star_memLp : MemLp f_star 2 (volume.restrict (Icc 0 T)) :=
    memLp_two_of_ae_mem_Icc hf_star_meas hf_star_box
  have : IsFiniteMeasure (volume.restrict (Icc 0 T)) := ⟨by simp⟩
  have hf_star_int : IntegrableOn f_star (Icc 0 T) volume := hf_star_memLp.integrable one_le_two
  have hy_lim_zero : y_lim 0 = ![V₀, 0, E_F0] := by
    have h0_const : ∀ r, y (φ r) 0 = ![V₀, 0, E_F0] := fun r ↦ by
      ext i; fin_cases i <;> simp [y]
    exact tendsto_nhds_unique (hy_unif.tendsto_at (left_mem_Icc.mpr hT))
      (by simp_rw [h0_const]; exact tendsto_const_nhds)
  have hN_cont := continuousOn_runnerNutrition (d := d) (c₄ := c₄) (N₀ := N₀) hT hs
  let G_in : ℝ → ℝ := fun t ↦
    ∫ r in (0 : ℝ)..t, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)
  let V_lim : ℝ → ℝ := fun t ↦ y_lim t 0
  let E_G_lim : ℝ → ℝ := fun t ↦ E_G0 + G_in t + y_lim t 1
  let E_F_lim : ℝ → ℝ := fun t ↦ y_lim t 2
  have hV_lim_cont : ContinuousOn V_lim (Icc 0 T) :=
    (continuous_apply (0 : Fin 3)).comp_continuousOn
      (uIcc_of_le hT ▸ AbsolutelyContinuousOnInterval.continuousOn' hy_lim_ac)
  have hy_lim_rhs_int : IntegrableOn
      (fun r ↦ F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) (Icc 0 T) := by
    rw [IntegrableOn, integrable_pi_iff]; intro i
    fin_cases i
    · change IntegrableOn (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 0)
        (Icc 0 T)
      have h0 : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 0) =
          fun r ↦ f_star r - V_lim r / τ := by ext r; simp [F₀, F, f_star, V_lim]; ring
      rw [h0]; exact hf_star_int.sub (hV_lim_cont.div_const τ).integrableOn_Icc
    · change IntegrableOn (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 1)
        (Icc 0 T)
      have h1 : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 1) =
          fun r ↦ -a * f_star r * V_lim r * glyc (V_lim r) := by
        ext r; simp [F₀, F, f_star, V_lim]; ring
      rw [h1]
      exact (IntegrableOn.mul_continuousOn (hf_star_int.const_mul (-a))
        (hV_lim_cont.mul (hglyc.comp_continuousOn hV_lim_cont)) isCompact_Icc).congr_fun
        (fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring) measurableSet_Icc
    · change IntegrableOn (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 2)
        (Icc 0 T)
      have h2 : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 2) =
          fun r ↦ -a * f_star r * V_lim r * (1 - glyc (V_lim r)) := by
        ext r; simp [F₀, F, f_star, V_lim]; ring
      rw [h2]; exact integrableOn_neg_fatDrain a hglyc hf_star_int hV_lim_cont
  have hsol_lim : IsRunnerODESolution τ a c₃ c₄ d T glyc s f_star
      V_lim E_G_lim E_F_lim (runnerNutrition d c₄ N₀ s) := by
    rw [isRunnerODESolution_iff_eq_add_intervalIntegral hT hτ hglyc hs hf_star_int]
    have hV0_val : V_lim 0 = V₀ := by simp [V_lim, hy_lim_zero]
    have hEG0_val : E_G_lim 0 = E_G0 := by simp [E_G_lim, G_in, hy_lim_zero]
    have hEF0_val : E_F_lim 0 = E_F0 := by simp [E_F_lim, hy_lim_zero]
    refine ⟨hV_lim_cont, hN_cont, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · have hy_ii : IntervalIntegrable
          (fun r ↦ F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_lim_rhs_int.mono_set (Icc_subset_Icc_right ht.2))
      have hcomp := congrFun (hy_lim_eq t ht) 0
      rw [Pi.add_apply, integral_fin_three_apply hy_ii 0] at hcomp
      have heq : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 0) =
          fun r ↦ f_star r - V_lim r / τ := by ext r; simp [F₀, F, f_star, V_lim]; ring
      simpa only [V_lim, hV0_val, heq] using hcomp
    · have hy_ii : IntervalIntegrable
          (fun r ↦ F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_lim_rhs_int.mono_set (Icc_subset_Icc_right ht.2))
      have hcomp := congrFun (hy_lim_eq t ht) 1
      rw [Pi.add_apply, integral_fin_three_apply hy_ii 1] at hcomp
      have hy1_0 : y_lim 0 1 = 0 := by simp [hy_lim_zero]
      rw [hy1_0, zero_add] at hcomp
      have hG_int : IntervalIntegrable
          (fun r ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) volume 0 t :=
        intervalIntegrable_of_integrableOn_Icc_zero
          (((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
            hN_cont)).integrableOn_Icc) ht
      have hW_int : IntervalIntegrable
          (fun r ↦ a * f_star r * V_lim r * glyc (V_lim r)) volume 0 t :=
        intervalIntegrable_of_integrableOn_Icc_zero
          ((IntegrableOn.mul_continuousOn (hf_star_int.const_mul a)
            (hV_lim_cont.mul (hglyc.comp_continuousOn hV_lim_cont)) isCompact_Icc).congr_fun
              (fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)
              measurableSet_Icc) ht
      have heq : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 1) =
          fun r ↦ -(a * f_star r * V_lim r * glyc (V_lim r)) := by
        ext r; simp [F₀, F, f_star, V_lim]; ring
      rw [heq, intervalIntegral.integral_neg] at hcomp
      rw [hEG0_val]
      dsimp only [E_G_lim, G_in]
      rw [hcomp, intervalIntegral.integral_sub hG_int hW_int]; ring
    · have hy_ii : IntervalIntegrable
          (fun r ↦ F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) volume 0 t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (hy_lim_rhs_int.mono_set (Icc_subset_Icc_right ht.2))
      have hcomp := congrFun (hy_lim_eq t ht) 2
      rw [Pi.add_apply, integral_fin_three_apply hy_ii 2] at hcomp
      have heq : (fun r ↦ (F₀ (y_lim r) + ∑ k : Fin 1, u_lim r k • F k (y_lim r)) 2) =
          fun r ↦ -a * f_star r * V_lim r * (1 - glyc (V_lim r)) := by
        ext r; simp [F₀, F, f_star, V_lim]; ring
      simpa only [E_F_lim, hEF0_val, heq] using hcomp
    · simpa only [runnerNutrition_zero] using
        runnerNutrition_eq_add_intervalIntegral (d := d) (c₄ := c₄) (N₀ := N₀) hT hs t ht
  have hroll := eqOn_runnerRollout_of_isRunnerODESolution hτ hglyc hs hf_star_int hsol_lim
  have hV0_val : V_lim 0 = V₀ := by simp [V_lim, hy_lim_zero]
  have hEG0_val : E_G_lim 0 = E_G0 := by simp [E_G_lim, G_in, hy_lim_zero]
  have hEF0_val : E_F_lim 0 = E_F0 := by simp [E_F_lim, hy_lim_zero]
  have hV_eq : EqOn V_lim (runnerVelocity τ V₀ f_star) (Icc 0 T) := fun t ht ↦ by
    simpa only [hV0_val] using hroll.1 ht
  have hEG_eq : EqOn E_G_lim
      (runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f_star) (Icc 0 T) := fun t ht ↦ by
    simpa only [hV0_val, hEG0_val, runnerNutrition_zero] using hroll.2.1 ht
  have hEF_eq : EqOn E_F_lim (runnerFatEnergy τ a V₀ E_F0 glyc f_star) (Icc 0 T) := fun t ht ↦ by
    simpa only [hV0_val, hEF0_val] using hroll.2.2.1 ht
  have hEF_lim_nn : ∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc f_star t := by
    intro t ht
    rw [← hEF_eq ht]
    have htend := ((continuous_apply (2 : Fin 3)).tendsto (y_lim t)).comp (hy_unif.tendsto_at ht)
    exact ge_of_tendsto htend (Eventually.of_forall fun r ↦ (hf_seq_mem (φ r)).2.2.1 t ht)
  have hEG_lim_nn : ∀ t ∈ Icc 0 T,
      0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s f_star t := by
    intro t ht
    rw [← hEG_eq ht]
    have htend_y1 := ((continuous_apply (1 : Fin 3)).tendsto (y_lim t)).comp
      (hy_unif.tendsto_at ht)
    have htend_EG : Tendsto (fun r ↦ E_G0 + G_in t + y (φ r) t 1) atTop
        (𝓝 (E_G_lim t)) := tendsto_const_nhds.add htend_y1
    refine ge_of_tendsto htend_EG (Eventually.of_forall fun r ↦ ?_)
    have hfr_int := (hf_seq_mem (φ r)).integrableOn
    have hVr_cont := continuousOn_runnerVelocity (V₀ := V₀) hT hτ hfr_int
    have hG_ii : IntervalIntegrable
        (fun w ↦ c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s w)) volume 0 t :=
      intervalIntegrable_of_integrableOn_Icc_zero
        (((continuousOn_const (c := c₃)).mul ((continuousOn_const (c := c₄)).mul
          hN_cont)).integrableOn_Icc) ht
    have hW_ii : IntervalIntegrable (fun w ↦ a * f_seq (φ r) w *
        runnerVelocity τ V₀ (f_seq (φ r)) w *
        glyc (runnerVelocity τ V₀ (f_seq (φ r)) w)) volume 0 t :=
      intervalIntegrable_of_integrableOn_Icc_zero
        ((IntegrableOn.mul_continuousOn (hfr_int.const_mul a)
          (hVr_cont.mul (hglyc.comp_continuousOn hVr_cont)) isCompact_Icc).congr_fun
            (fun _ _ ↦ by simp only [Pi.mul_apply, Function.comp_apply]; ring)
            measurableSet_Icc) ht
    have hEG_seq : E_G0 + G_in t + y (φ r) t 1 =
        runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc s (f_seq (φ r)) t := by
      have hy_neg : y (φ r) t 1 = -(∫ w in (0 : ℝ)..t, a * f_seq (φ r) w *
          runnerVelocity τ V₀ (f_seq (φ r)) w *
          glyc (runnerVelocity τ V₀ (f_seq (φ r)) w)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun w _ ↦ ?_)
        ring
      rw [runnerGlycogenEnergy_apply, intervalIntegral.integral_sub hG_ii hW_ii, hy_neg]
      simp only [G_in]; ring
    rw [hEG_seq]
    exact (hf_seq_mem (φ r)).2.2.2 t ht
  have hf_star_mem : f_star ∈ U_ad := ⟨hf_star_memLp, hf_star_box, hEF_lim_nn, hEG_lim_nn⟩
  have hJ_tend_star : Tendsto (fun r ↦ runnerDistance τ V₀ T (f_seq (φ r))) atTop
      (𝓝 (runnerDistance τ V₀ T f_star)) := by
    have h_unif_V : TendstoUniformlyOn (fun r t ↦ y (φ r) t 0) V_lim atTop (Icc 0 T) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hy_unif ε hε)
      refine Filter.eventually_atTop.mpr ⟨N, fun r hr t ht ↦ ?_⟩
      exact (norm_le_pi_norm (y_lim t - y (φ r) t) 0).trans_lt (by
        simpa only [Pi.sub_apply, Real.dist_eq, dist_eq_norm] using hN r hr t ht)
    have h_int_tend : Tendsto (fun r ↦ ∫ t in (0 : ℝ)..T, y (φ r) t 0) atTop
        (𝓝 (∫ t in (0 : ℝ)..T, V_lim t)) := by
      simp_rw [intervalIntegral.integral_of_le hT]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ R_V)
        (fun r ↦ ((continuousOn_runnerVelocity (V₀ := V₀) hT hτ
          (hf_seq_mem (φ r)).integrableOn).aestronglyMeasurable measurableSet_Icc).mono_measure
            (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        (fun r ↦ by
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have htm : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
          have hVnn := runnerVelocity_nonneg (τ := τ) hV₀
            ((hf_seq_mem (φ r)).2.1.mono fun _ h ↦ h.1) t htm
          have hVle := runnerVelocity_le_of_ae_le hτ hV₀ hf_max (hf_seq_mem (φ r)).integrableOn
            ((hf_seq_mem (φ r)).2.1.mono fun _ h ↦ h.2) t htm
          change ‖runnerVelocity τ V₀ (f_seq (φ r)) t‖ ≤ R_V
          rw [Real.norm_of_nonneg hVnn]; exact hVle)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
            exact h_unif_V.tendsto_at (Ioc_subset_Icc_self ht))
    have hV_lim_int : (∫ t in (0 : ℝ)..T, V_lim t) = runnerDistance τ V₀ T f_star := by
      rw [runnerDistance_apply]
      exact intervalIntegral.integral_congr (uIcc_of_le hT ▸ hV_eq)
    simp only [y, Matrix.cons_val_zero] at h_int_tend
    simpa only [runnerDistance_apply, hV_lim_int] using h_int_tend
  have hJ_tend_sup : Tendsto (fun r ↦ runnerDistance τ V₀ T (f_seq (φ r))) atTop (𝓝 J_star) := by
    have hsub_tend : Tendsto (fun r ↦ J_star - 1 / ((φ r : ℝ) + 1)) atTop (𝓝 J_star) := by
      have h0 : Tendsto (fun r ↦ (1 : ℝ) / ((φ r : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds)
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds
      (fun r ↦ (hf_seq_gt (φ r)).le)
      (fun r ↦ le_csSup hbdd (mem_image_of_mem _ (hf_seq_mem (φ r))))
  have hJ_eq : runnerDistance τ V₀ T f_star = J_star :=
    tendsto_nhds_unique hJ_tend_star hJ_tend_sup
  refine ⟨f_star, hf_star_mem, fun f hf ↦ ?_⟩
  rw [hJ_eq]
  exact le_csSup hbdd (mem_image_of_mem _ hf)

/-- **Joint optimization over finite nutrition strategies (`\label{eqtnU}`, Section 4.1).**
For any nonempty finite set `S` of integrable nonnegative nutrition strategies `s`, there exist
`s_star ∈ S` and an admissible force `f_star ∈ admissibleRunnerForces ... s_star` maximizing
`runnerDistance τ V₀ T` jointly over all pairs `(s, f)` with `s ∈ S` and
`f ∈ admissibleRunnerForces ... s`. -/
theorem exists_optimal_runner_strategy_and_force
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc : ℝ → ℝ}
    {S : Finset (ℝ → ℝ)} (hS_ne : S.Nonempty)
    (hT : 0 ≤ T) (hτ : 0 < τ) (hf_max : 0 ≤ f_max)
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hV₀ : 0 ≤ V₀) (hEG0 : 0 ≤ E_G0) (hEF0 : 0 ≤ E_F0) (hN₀ : 0 ≤ N₀)
    (hglyc : Continuous glyc)
    (hS_int : ∀ s ∈ S, IntegrableOn s (Icc 0 T))
    (hS_nn : ∀ s ∈ S, ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r) :
    ∃ s_star ∈ S,
      ∃ f_star ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s_star,
        ∀ s ∈ S, ∀ f ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s,
          runnerDistance τ V₀ T f ≤ runnerDistance τ V₀ T f_star := by
  classical
  have hex : ∀ s ∈ S, ∃ f_opt ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s,
      IsMaxOn (runnerDistance τ V₀ T)
        (admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s) f_opt := fun s hs ↦
    exists_optimal_runner_force hT hτ hf_max hc₃ hc₄ hV₀ hEG0 hEF0 hN₀ hglyc
      (hS_int s hs) (hS_nn s hs)
  let f_choice : (ℝ → ℝ) → (ℝ → ℝ) := fun s ↦
    if hs : s ∈ S then (hex s hs).choose else 0
  have hf_choice_spec : ∀ s ∈ S,
      f_choice s ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s ∧
      IsMaxOn (runnerDistance τ V₀ T)
        (admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s) (f_choice s) :=
    fun s hs ↦ by
      simp only [f_choice, hs, ↓reduceDIte]
      exact (hex s hs).choose_spec
  obtain ⟨s_star, hs_star, hmax_s⟩ :=
    S.exists_max_image (fun s ↦ runnerDistance τ V₀ T (f_choice s)) hS_ne
  refine ⟨s_star, hs_star, f_choice s_star, (hf_choice_spec s_star hs_star).1, fun s hs f hf ↦ ?_⟩
  exact ((hf_choice_spec s hs).2 hf).trans (hmax_s s hs)

/-- Increasing the in-race nutrition intake profile `s₁ ≤ᵐ s₂` on `[0, T]` enlarges the admissible
propulsive force set `admissibleRunnerForces` whenever `0 ≤ c₃` and `0 ≤ c₄`. -/
theorem admissibleRunnerForces_mono_source
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s₁ s₂ : ℝ → ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hs₁ : IntegrableOn s₁ (Icc 0 T)) (hs₂ : IntegrableOn s₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s₁ r ≤ s₂ r) :
    admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s₁ ⊆
      admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s₂ := by
  intro f hf
  exact ⟨hf.1, hf.2.1, hf.2.2.1, fun t ht ↦
    (hf.2.2.2 t ht).trans (runnerGlycogenEnergy_mono_source hc₃ hc₄ hs₁ hs₂ hle t ht)⟩

/-- Increasing the in-race nutrition intake profile `s₁ ≤ᵐ s₂` on `[0, T]` yields at least as large
an optimal race distance whenever `0 ≤ c₃` and `0 ≤ c₄`. -/
theorem optimal_runnerDistance_mono_source
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T : ℝ} {glyc s₁ s₂ f₁ f₂ : ℝ → ℝ}
    (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hs₁ : IntegrableOn s₁ (Icc 0 T)) (hs₂ : IntegrableOn s₂ (Icc 0 T))
    (hle : ∀ᵐ r ∂volume.restrict (Icc 0 T), s₁ r ≤ s₂ r)
    (hf₁ : f₁ ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s₁)
    (hf₂ : IsMaxOn (runnerDistance τ V₀ T)
      (admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc s₂) f₂) :
    runnerDistance τ V₀ T f₁ ≤ runnerDistance τ V₀ T f₂ :=
  hf₂ (admissibleRunnerForces_mono_source hc₃ hc₄ hs₁ hs₂ hle hf₁)

/-- Antitonicity of muscle glycogen energy `runnerGlycogenEnergy` in the fuel-allocation curve
`glyc`: a glycogen-sparing runner with `glyc₁ v ≤ glyc₂ v` for all `v ≥ 0` retains at least as much
glycogen energy at every `t ∈ [0, T]` along any nonnegative integrable force profile `f`. -/
theorem runnerGlycogenEnergy_anti_glyc
    {τ a c₃ c₄ d V₀ E_G0 N₀ T : ℝ} {glyc₁ glyc₂ s f : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 ≤ a) (hV₀ : 0 ≤ V₀)
    (hglyc₁ : Continuous glyc₁) (hglyc₂ : Continuous glyc₂)
    (hglyc_le : ∀ v, 0 ≤ v → glyc₁ v ≤ glyc₂ v)
    (hs : IntegrableOn s (Icc 0 T)) (hf : IntegrableOn f (Icc 0 T))
    (hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r) :
    ∀ t ∈ Icc 0 T,
      runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc₂ s f t ≤
        runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc₁ s f t := by
  set V := runnerVelocity τ V₀ f
  set N := runnerNutrition d c₄ N₀ s
  have hV_cont : ContinuousOn V (Icc 0 T) := continuousOn_runnerVelocity hT hτ hf
  have hN_cont : ContinuousOn N (Icc 0 T) := continuousOn_runnerNutrition hT hs
  have hV_nn := runnerVelocity_nonneg (τ := τ) hV₀ hf₀
  intro t ht
  have hi₁ := intervalIntegrable_of_integrableOn_Icc_zero
    (integrableOn_glycogenDrift a c₃ c₄ hglyc₁ hf hV_cont hN_cont) ht
  have hi₂ := intervalIntegrable_of_integrableOn_Icc_zero
    (integrableOn_glycogenDrift a c₃ c₄ hglyc₂ hf hV_cont hN_cont) ht
  rw [runnerGlycogenEnergy_apply, runnerGlycogenEnergy_apply]
  refine add_le_add_right (intervalIntegral.integral_mono_ae_restrict ht.1 hi₂ hi₁ ?_) E_G0
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Icc]
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf₀] with r hfr hrt
  have hrm : r ∈ Icc 0 T := ⟨hrt.1, hrt.2.trans ht.2⟩
  have hwork_nn : 0 ≤ a * f r * V r := mul_nonneg (mul_nonneg ha (hfr hrm)) (hV_nn r hrm)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (hglyc_le (V r) (hV_nn r hrm)) hwork_nn) _

/-- Under the non-binding fat-reserve threshold, a glycogen-sparing runner with `glyc₁ ≤ glyc₂`
on `[0, ∞)` (such as a lower-VLa runner) has a superset of admissible propulsive force controls. -/
theorem admissibleRunnerForces_anti_glyc
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ g_min f_max T : ℝ} {glyc₁ glyc₂ s : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 ≤ a) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hg_pos : 0 < g_min) (hg_le : g_min ≤ 1)
    (hglyc₁ : Continuous glyc₁) (hglyc₂ : Continuous glyc₂)
    (hglyc₁_bdd : ∀ v, 0 ≤ v → g_min ≤ glyc₁ v ∧ glyc₁ v ≤ 1)
    (hglyc_le : ∀ v, 0 ≤ v → glyc₁ v ≤ glyc₂ v)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hEF0 : ((1 - g_min) / g_min) *
        (E_G0 + ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) <
      E_F0) :
    admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc₂ s ⊆
      admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc₁ s := by
  intro f hf
  have hf_int : IntegrableOn f (Icc 0 T) := hf.integrableOn
  have hf₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ f r := hf.2.1.mono fun _ h ↦ h.1
  have hEG₁ : ∀ t ∈ Icc 0 T,
      0 ≤ runnerGlycogenEnergy τ a c₃ c₄ d V₀ E_G0 N₀ glyc₁ s f t := fun t ht ↦
    (hf.2.2.2 t ht).trans
      (runnerGlycogenEnergy_anti_glyc hT hτ ha hV₀ hglyc₁ hglyc₂ hglyc_le hs hf_int hf₀ t ht)
  have hEF₁ : ∀ t ∈ Icc 0 T, 0 ≤ runnerFatEnergy τ a V₀ E_F0 glyc₁ f t := fun t ht ↦
    (runnerFatEnergy_pos_of_glycogen_nonneg hT hτ ha hc₃ hc₄ hg_pos hg_le hglyc₁ hglyc₁_bdd
      hV₀ hN₀ hs hf_int hs₀ hf₀ hEG₁ hEF0 t ht).le
  exact ⟨hf.1, hf.2.1, hEF₁, hEG₁⟩

/-- Under the non-binding fat-reserve threshold, a glycogen-sparing runner with `glyc₁ ≤ glyc₂` on
`[0, ∞)` achieves at least as large an optimal race distance as a runner with fuel-allocation curve
`glyc₂`. -/
theorem optimal_runnerDistance_anti_glyc
    {τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ g_min f_max T : ℝ} {glyc₁ glyc₂ s f₁ f₂ : ℝ → ℝ}
    (hT : 0 ≤ T) (hτ : 0 < τ) (ha : 0 ≤ a) (hc₃ : 0 ≤ c₃) (hc₄ : 0 ≤ c₄)
    (hg_pos : 0 < g_min) (hg_le : g_min ≤ 1)
    (hglyc₁ : Continuous glyc₁) (hglyc₂ : Continuous glyc₂)
    (hglyc₁_bdd : ∀ v, 0 ≤ v → g_min ≤ glyc₁ v ∧ glyc₁ v ≤ 1)
    (hglyc_le : ∀ v, 0 ≤ v → glyc₁ v ≤ glyc₂ v)
    (hV₀ : 0 ≤ V₀) (hN₀ : 0 ≤ N₀)
    (hs : IntegrableOn s (Icc 0 T)) (hs₀ : ∀ᵐ r ∂volume.restrict (Icc 0 T), 0 ≤ s r)
    (hEF0 : ((1 - g_min) / g_min) *
        (E_G0 + ∫ r in (0 : ℝ)..T, c₃ * nutritionUptake c₄ (runnerNutrition d c₄ N₀ s r)) <
      E_F0)
    (hf₂ : f₂ ∈ admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc₂ s)
    (hf₁ : IsMaxOn (runnerDistance τ V₀ T)
      (admissibleRunnerForces τ a c₃ c₄ d V₀ E_G0 E_F0 N₀ f_max T glyc₁ s) f₁) :
    runnerDistance τ V₀ T f₂ ≤ runnerDistance τ V₀ T f₁ :=
  hf₁ (admissibleRunnerForces_anti_glyc hT hτ ha hc₃ hc₄ hg_pos hg_le hglyc₁ hglyc₂
    hglyc₁_bdd hglyc_le hV₀ hN₀ hs hs₀ hEF0 hf₂)

end Existence

end Papers.arxiv_2208_10927

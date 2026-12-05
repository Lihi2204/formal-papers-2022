/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niles Armstrong, Jory Denny, Jeremy
   LeCrone, "Kinodynamic Control Systems and Discontinuities in Clearance", arXiv:2208.07488v1,
   https://arxiv.org/abs/2208.07488, DOI: https://doi.org/10.1137/22m1516221. Original paper
   Copyright © 2023 Niles Armstrong, Jory Denny, Jeremy LeCrone, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07488.Defs
public import Papers.arxiv_2208_07488.TrajectoryAPI
public import Papers.arxiv_2208_07488.CostCompactness
public import Papers.arxiv_2208_07488.PositiveHamiltonian
public import Papers.arxiv_2208_07488.IntrinsicClearance
public import Papers.arxiv_2208_07488.WaveEnvelope
public import Papers.arxiv_2208_07488.ExamplesGalaga
public import Papers.arxiv_2208_07488.ExamplesHorizontal
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Errata Counterexamples (Reachability & Attainment) for `arXiv:2208.07488`

Formalizes compiling genuine-carrier disproofs for Errata 1–2 of
*Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488` v1), with
Errata 3–9 formalized in `Papers/arxiv_2208_07488/ErrataClearance.lean`:

- **Erratum 1 (`prop:CostProperties(a)`)**: `err1F`, `err1Psi`,
  `erratum1_forwardReach_hausdorffEDist_eq_top`.
- **Erratum 2 (`prop:CostProperties(b),(c)`)**: `err2Psi`, `err2ConvPsi`, `sawtoothTraj`,
  `erratum2_nonconvex_no_minimizer`, `erratum2_convexVel_limit_not_attained`.

## Source correspondence

- `DiscontinuousClearance_ArxivVersion_Aug15_2022.tex`:
  `prop:CostProperties` (`L409–420`).

## Formalization Notes

- **Erratum 1 (`L409–410`)**: `forwardReach` fails Hausdorff boundedness when `ψ` is only
  continuous positive (`HasPosRunningCost`) rather than uniformly positive.
- **Erratum 2 (`L412–420`)**: under `HasUnifPosRunningCost` without velocity convexity, optimal
  trajectories may fail to exist; under `HasConvexVelRunningCost` without state-only cost, the
  limit trajectory cost can drop strictly below the limit of trajectory costs.
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

private noncomputable abbrev E1 := EuclideanSpace ℝ (Fin 1)
private noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev E3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev p1 (i : Fin 1) : E1 →L[ℝ] ℝ := EuclideanSpace.proj i
private noncomputable abbrev p2 (i : Fin 2) : E2 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ## 1. Shared Constant-Singleton and Unit-Cost Helpers -/

section Helpers

private lemma standingHypotheses_const_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v₀ : E) : StandingHypotheses (fun _ : E ↦ ({v₀} : Set E)) := by
  refine ⟨⟨fun _ ↦ ⟨v₀, rfl⟩, fun _ ↦ convex_singleton v₀, ?_, fun _ ↦ ⟨univ, univ_mem, ‖v₀‖,
    fun _ _ v hv ↦ by simp only [mem_singleton_iff] at hv; rw [hv]⟩⟩,
    ⟨1, ‖v₀‖ + 1, zero_lt_one, by positivity, fun x v hv ↦ by
      simp only [mem_singleton_iff] at hv; rw [hv]; linarith [norm_nonneg x]⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ v hv ↦ Set.mem_add.mpr ⟨v, hv, 0,
      ⟨0, mem_closedBall_self zero_le_one, smul_zero _⟩, add_zero v⟩⟩⟩
  rw [ODE.hasClosedGraphSetValued_iff,
    show {p : E × E | p.2 ∈ ({v₀} : Set E)} = Prod.snd ⁻¹' {v₀} by rfl]
  exact isClosed_singleton.preimage continuous_snd

private lemma isUnconstrainedTraj_const_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (v₀ x : E) {T : ℝ} (hT : 0 ≤ T) :
    IsUnconstrainedTraj (fun _ : E ↦ ({v₀} : Set E)) x (x + T • v₀) T (fun t ↦ x + t • v₀) :=
  IsUnconstrainedTraj.mk hT (by simp) rfl ⟨fun _ ↦ v₀, intervalIntegrable_const,
    fun _ _ ↦ by rw [intervalIntegral.integral_const, sub_zero]; simp,
    Eventually.of_forall fun _ ↦ rfl⟩

private lemma const_singleton_traj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {v₀ x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj (fun _ : E ↦ ({v₀} : Set E)) x y T π) :
    (∀ t ∈ Set.Icc 0 T, π t = x + t • v₀) ∧ y = x + T • v₀ := by
  obtain ⟨v, _, hrep, hae⟩ := hπ.sol
  have heq : ∀ t ∈ Set.Icc 0 T, π t = x + t • v₀ := fun t ht ↦ by
    have hae_t : v =ᵐ[volume.restrict (Set.Icc 0 t)] fun _ ↦ v₀ :=
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae).mono
        fun _ h ↦ h
    have hint : ∫ s in (0 : ℝ)..t, v s = t • v₀ := by
      rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_congr_set Ioc_ae_eq_Icc,
        MeasureTheory.integral_congr_ae hae_t, ← Measure.restrict_congr_set Ioc_ae_eq_Icc,
        ← intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_const, sub_zero]
    rw [hrep t ht, hπ.start_eq, hint]
  exact ⟨heq, hπ.end_eq ▸ heq T ⟨hπ.nonneg, le_rfl⟩⟩

private lemma unitCost_isStateOnly (E : Type*) [TopologicalSpace E] :
    IsStateOnlyRunningCost (fun _ : E × E ↦ (1 : ℝ)) :=
  isStateOnlyRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨continuous_const, 1, zero_lt_one, fun _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩

private lemma trajCost_unitCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (π : ℝ → E) : trajCost (fun _ : E × E ↦ (1 : ℝ)) T π = T := by
  rw [trajCost_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma mem_closure_compl_singleton_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (v : E) (hv : v ≠ 0) (x : E) : x ∈ closure ({x}ᶜ : Set E) := by
  have hc : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add ((continuous_id : Continuous (fun t : ℝ ↦ t)).smul continuous_const)
  have ht : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht_pos ↦
    fun heq ↦ by
      have h0 : t • v = 0 := by simpa using congrArg (· - x) heq
      rcases smul_eq_zero.mp h0 with ht0 | hv0
      · exact (ne_of_gt ht_pos) ht0
      · exact hv hv0)

end Helpers

/-! ## 2. Erratum 1 (`prop:CostProperties(a)`, L409–410) -/

section Erratum1

/-- Constant unit velocity multifunction `F₁(x) = {!₂[1]}` on `EuclideanSpace ℝ (Fin 1)`. -/
def err1F (_ : EuclideanSpace ℝ (Fin 1)) : Set (EuclideanSpace ℝ (Fin 1)) := {!₂[1]}

theorem err1F_def (x : EuclideanSpace ℝ (Fin 1)) : err1F x = {!₂[1]} := (rfl)

@[simp]
theorem mem_err1F_iff {x v : EuclideanSpace ℝ (Fin 1)} : v ∈ err1F x ↔ v = !₂[1] := Iff.rfl

/-- Exponentially decaying positive running cost `ψ₁(x, v) = exp (-x₀)` on `E₁ × E₁`. -/
noncomputable def err1Psi (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) : ℝ :=
  Real.exp (-p.1 0)

theorem err1Psi_def (p : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) :
    err1Psi p = Real.exp (-p.1 0) := (rfl)

@[simp]
theorem err1Psi_apply (x v : EuclideanSpace ℝ (Fin 1)) : err1Psi (x, v) = Real.exp (-x 0) := (rfl)

/-- `StandingHypotheses` holds for `err1F`. -/
theorem err1F_standingHypotheses : StandingHypotheses err1F :=
  standingHypotheses_const_singleton !₂[1]

/-- `HasPosRunningCost` holds for `err1Psi` (though `err1Psi` is not uniformly positive). -/
theorem err1Psi_hasPosRunningCost : HasPosRunningCost err1Psi :=
  hasPosRunningCost_iff.mpr
    ⟨Real.continuous_exp.comp ((p1 0).continuous.comp continuous_fst).neg, fun _ ↦ Real.exp_pos _⟩

/-- Exact cost `trajCost err1Psi T (fun t ↦ !₂[t]) = 1 - Real.exp (-T)`. -/
theorem err1_trajCost_eq (T : ℝ) :
    trajCost err1Psi T (fun t ↦ !₂[t]) = 1 - Real.exp (-T) := by
  have hd : ∀ t : ℝ, deriv (fun s : ℝ ↦ (!₂[s] : E1)) t = !₂[1] := fun t ↦ by
    have hfun : (fun s : ℝ ↦ (!₂[s] : E1)) = fun s ↦ s • (!₂[1] : E1) := by
      ext s i; fin_cases i; simp
    rw [hfun]
    exact (((hasDerivAt_id t).smul_const (!₂[1] : E1)).congr_deriv (by simp)).deriv
  rw [trajCost_def]
  simp_rw [hd, err1Psi_apply]
  rw [show (fun t : ℝ ↦ Real.exp (-((!₂[t] : E1) 0))) = fun t ↦ Real.exp (-t) from rfl,
    intervalIntegral.integral_comp_neg Real.exp, neg_zero, integral_exp]
  simp

/-- Erratum 1 (`prop:CostProperties(a)`, L409–410): under `HasPosRunningCost err1Psi` without
uniform positivity, `forwardReach err1F ∅ err1Psi 0 ρ` is bounded for `ρ ∈ (0, 1)` while
`forwardReach err1F ∅ err1Psi 0 1` is unbounded (`[0, ∞)`), so `hausdorffEDist = ⊤`. -/
theorem erratum1_forwardReach_hausdorffEDist_eq_top {ρ : ℝ} (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) :
    StandingHypotheses err1F ∧ HasPosRunningCost err1Psi ∧
      Metric.hausdorffEDist (forwardReach err1F ∅ err1Psi 0 ρ)
        (forwardReach err1F ∅ err1Psi 0 1) = ⊤ := by
  refine ⟨err1F_standingHypotheses, err1Psi_hasPosRunningCost, ?_⟩
  let R : ℝ := -Real.log (1 - ρ)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
  have hbound : ∀ z ∈ forwardReach err1F ∅ err1Psi 0 ρ, z 0 < R := fun z hz ↦ by
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hz)
    obtain ⟨hπ_eq, hz_eq⟩ := const_singleton_traj_eq hπ.unconstrained
    have hT : 0 ≤ T := hπ.unconstrained.nonneg
    have hcost_eq : trajCost err1Psi T π = 1 - Real.exp (-T) := by
      rw [← err1_trajCost_eq T, trajCost_eq_integral_vel hT (v := fun _ ↦ !₂[1])
        intervalIntegrable_const (fun t ht ↦ by
          rw [hπ_eq t ht, hπ.unconstrained.start_eq, intervalIntegral.integral_const, sub_zero])
        (Eventually.of_forall fun _ ↦ mem_err1F_iff.mpr rfl),
        trajCost_eq_integral_vel hT (v := fun _ ↦ !₂[1]) intervalIntegrable_const
        (fun t _ ↦ by
          rw [intervalIntegral.integral_const, sub_zero]; ext i; fin_cases i; simp)
        (Eventually.of_forall fun _ ↦ mem_err1F_iff.mpr rfl)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hT] at ht; simp [hπ_eq t ht]
    have hc_lt : 1 - Real.exp (-T) < ρ := hcost_eq ▸ (ENNReal.ofReal_lt_ofReal_iff hρ.1).mp hc
    have hT_eq : z 0 = T := by rw [hz_eq]; simp
    rw [hT_eq, show R = -Real.log (1 - ρ) by rfl, lt_neg]
    exact Real.log_lt_iff_lt_exp h1ρ |>.mpr (by linarith)
  have hmem1 : ∀ T ≥ (0 : ℝ), (!₂[T] : E1) ∈ forwardReach err1F ∅ err1Psi 0 1 := fun T hT ↦ by
    rw [mem_forwardReach_iff]
    have htraj : IsAdmissibleTraj err1F ∅ 0 (!₂[T]) T (fun t ↦ !₂[t]) := by
      have hu := isUnconstrainedTraj_const_singleton (!₂[1] : E1) 0 hT
      rw [show (0 : E1) + T • (!₂[1] : E1) = !₂[T] by ext i; fin_cases i; simp,
        show (fun t : ℝ ↦ (0 : E1) + t • (!₂[1] : E1)) = fun t ↦ !₂[t] by
          funext t; ext i; fin_cases i; simp] at hu
      exact IsAdmissibleTraj.mk hu fun _ _ ↦ by simp [freeSpace_def]
    refine (costDist_le_of_isAdmissibleTraj (ψ := err1Psi) htraj).trans_lt ?_
    rw [err1_trajCost_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [Real.exp_pos (-T)])
  refine eq_top_iff.mpr (le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_)
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt hr.ne
  let T : ℝ := max 0 R + (n : ℝ)
  have hT_mem : (!₂[T] : E1) ∈ forwardReach err1F ∅ err1Psi 0 1 := hmem1 T (by positivity)
  have hle_inf : (n : ℝ≥0∞) ≤ Metric.infEDist (!₂[T] : E1) (forwardReach err1F ∅ err1Psi 0 ρ) := by
    refine le_infEDist.mpr fun z hz ↦ ?_
    have hz_lt : z 0 < R := hbound z hz
    have hdist_ge : (n : ℝ) ≤ dist (!₂[T] : E1) z := by
      have hcoord : |(!₂[T] : E1) 0 - z 0| ≤ dist (!₂[T] : E1) z := by
        simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le ((!₂[T] : E1) - z) 0
      have hT_sub : (n : ℝ) ≤ (!₂[T] : E1) 0 - z 0 := by
        simp only [Fin.isValue, Matrix.cons_val_zero, T]; linarith [le_max_right (0 : ℝ) R]
      exact hT_sub.trans ((le_abs_self _).trans hcoord)
    rw [edist_dist]
    exact (by simp : (n : ℝ≥0∞) = ENNReal.ofReal (n : ℝ)) ▸ ENNReal.ofReal_le_ofReal hdist_ge
  rw [Metric.hausdorffEDist_comm]
  exact hn.le.trans (hle_inf.trans (Metric.infEDist_le_hausdorffEDist_of_mem hT_mem))

end Erratum1

/-! ## 3. Erratum 2 (`prop:CostProperties(b), (c)`, L412–420) -/

section Erratum2

/-- Non-convex running cost `ψ₂(x, v) = 1 + x₀² + 1 / (1 + v₀²)` on `E₂ × E₂`. -/
noncomputable def err2Psi (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + p.1 0 ^ 2 + 1 / (1 + p.2 0 ^ 2)

theorem err2Psi_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    err2Psi p = 1 + p.1 0 ^ 2 + 1 / (1 + p.2 0 ^ 2) := (rfl)

@[simp]
theorem err2Psi_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    err2Psi (x, v) = 1 + x 0 ^ 2 + 1 / (1 + v 0 ^ 2) := (rfl)

/-- Velocity-convex running cost `ψ₂c(x, v) = 1 + v₀² / (1 + x₀²)` on `E₂ × E₂`. -/
noncomputable def err2ConvPsi (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + p.2 0 ^ 2 / (1 + p.1 0 ^ 2)

theorem err2ConvPsi_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    err2ConvPsi p = 1 + p.2 0 ^ 2 / (1 + p.1 0 ^ 2) := (rfl)

@[simp]
theorem err2ConvPsi_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    err2ConvPsi (x, v) = 1 + v 0 ^ 2 / (1 + x 0 ^ 2) := (rfl)

/-- `HasUnifPosRunningCost` holds for `err2Psi` (with uniform lower bound `c₀ = 1`). -/
theorem err2Psi_hasUnifPosRunningCost : HasUnifPosRunningCost err2Psi := by
  refine hasUnifPosRunningCost_iff.mpr ⟨?_, 1, zero_lt_one, fun p ↦ ?_⟩
  · have hx : Continuous (fun p : E2 × E2 ↦ 1 + p.1 0 ^ 2) :=
      continuous_const.add (((p2 0).continuous.comp continuous_fst).pow 2)
    have hv : Continuous (fun p : E2 × E2 ↦ 1 + p.2 0 ^ 2) :=
      continuous_const.add (((p2 0).continuous.comp continuous_snd).pow 2)
    exact hx.add (continuous_const.div hv fun p ↦ by positivity)
  · have h1 : 0 ≤ p.1 0 ^ 2 := sq_nonneg _
    have h2 : 0 ≤ 1 / (1 + p.2 0 ^ 2) := by positivity
    dsimp [err2Psi]; linarith

/-- `HasConvexVelRunningCost` holds for `err2ConvPsi`. -/
theorem err2ConvPsi_hasConvexVelRunningCost : HasConvexVelRunningCost err2ConvPsi := by
  refine hasConvexVelRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr ⟨?_, 1, zero_lt_one, ?_⟩,
    fun x ↦ ⟨convex_univ, fun v₁ _ v₂ _ a b ha hb hab ↦ ?_⟩⟩
  · have hx : Continuous (fun p : E2 × E2 ↦ 1 + p.1 0 ^ 2) :=
      continuous_const.add (((p2 0).continuous.comp continuous_fst).pow 2)
    have hv : Continuous (fun p : E2 × E2 ↦ p.2 0 ^ 2) :=
      ((p2 0).continuous.comp continuous_snd).pow 2
    exact continuous_const.add (hv.div hx fun p ↦ by positivity)
  · intro p; dsimp [err2ConvPsi]
    have h : 0 ≤ p.2 0 ^ 2 / (1 + p.1 0 ^ 2) := by positivity
    linarith
  · simp only [err2ConvPsi_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hden : 0 < 1 + x 0 ^ 2 := by positivity
    have hsq : (a * v₁ 0 + b * v₂ 0) ^ 2 ≤ a * v₁ 0 ^ 2 + b * v₂ 0 ^ 2 := by
      have h1 : (a + b) * (a * v₁ 0 ^ 2 + b * v₂ 0 ^ 2) - (a * v₁ 0 + b * v₂ 0) ^ 2 =
          a * b * (v₁ 0 - v₂ 0) ^ 2 := by ring
      rw [hab, one_mul] at h1
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (v₁ 0 - v₂ 0))]
    have hdiv := div_le_div_of_nonneg_right hsq hden.le
    have hlin : a * (1 + v₁ 0 ^ 2 / (1 + x 0 ^ 2)) + b * (1 + v₂ 0 ^ 2 / (1 + x 0 ^ 2)) =
        1 + (a * v₁ 0 ^ 2 + b * v₂ 0 ^ 2) / (1 + x 0 ^ 2) := by
      calc a * (1 + v₁ 0 ^ 2 / (1 + x 0 ^ 2)) + b * (1 + v₂ 0 ^ 2 / (1 + x 0 ^ 2))
          = (a + b) + (a * v₁ 0 ^ 2 + b * v₂ 0 ^ 2) / (1 + x 0 ^ 2) := by ring
        _ = 1 + (a * v₁ 0 ^ 2 + b * v₂ 0 ^ 2) / (1 + x 0 ^ 2) := by rw [hab]
    linarith

private noncomputable def triOnUnit (u : ℝ) : ℝ := max 0 (1 / 2 - |u - 1 / 2|)

private lemma triOnUnit_continuous : Continuous triOnUnit :=
  continuous_const.max (continuous_const.sub (continuous_id.sub continuous_const).abs)

private lemma triOnUnit_bounds (u : ℝ) : 0 ≤ triOnUnit u ∧ triOnUnit u ≤ 1 / 2 :=
  ⟨le_max_left _ _, max_le (by norm_num) (by linarith [abs_nonneg (u - 1 / 2)])⟩

private lemma triOnUnit_eq_zero_of_le_zero {u : ℝ} (hu : u ≤ 0) : triOnUnit u = 0 := by
  dsimp [triOnUnit]; rw [abs_of_neg (by linarith)]; exact max_eq_left (by linarith)

private lemma triOnUnit_eq_zero_of_one_le {u : ℝ} (hu : 1 ≤ u) : triOnUnit u = 0 := by
  dsimp [triOnUnit]; rw [abs_of_nonneg (by linarith)]; exact max_eq_left (by linarith)

private noncomputable def saw0 (k : ℕ) (t : ℝ) : ℝ :=
  (1 / ((max k 1 : ℕ) : ℝ)) *
    ∑ j ∈ Finset.range (max k 1), triOnUnit (((max k 1 : ℕ) : ℝ) * t - (j : ℝ))

private noncomputable def sawVel (k : ℕ) (t : ℝ) : ℝ :=
  if ⌊2 * ((max k 1 : ℕ) : ℝ) * t⌋ % 2 = 0 then 1 else -1

/-- Sawtooth trajectory `π_k` on `[0, 1]` with `2 * max k 1` linear segments and velocity
`v₀ = ±1`. -/
noncomputable def sawtoothTraj (k : ℕ) (t : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[saw0 k t, t]

private lemma sawVel_sq (k : ℕ) (t : ℝ) : sawVel k t ^ 2 = 1 := by
  dsimp [sawVel]; split_ifs <;> norm_num

private lemma sawVel_mem_Icc (k : ℕ) (t : ℝ) : sawVel k t ∈ Set.Icc (-1 : ℝ) 1 := by
  dsimp [sawVel]; split_ifs <;> constructor <;> norm_num

private lemma saw0_continuous (k : ℕ) : Continuous (saw0 k) := by
  refine continuous_const.mul ?_
  have hsum : ∀ s : Finset ℕ, Continuous fun t : ℝ ↦
      ∑ j ∈ s, triOnUnit (((max k 1 : ℕ) : ℝ) * t - (j : ℝ)) := fun s ↦ by
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (triOnUnit_continuous.comp
        ((continuous_const.mul continuous_id').sub continuous_const)).add ih
  exact hsum (Finset.range (max k 1))

private lemma saw0_bounds (k : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ saw0 k t ∧ saw0 k t ≤ 1 / (2 * ((max k 1 : ℕ) : ℝ)) := by
  let m : ℕ := max k 1
  have hm : (0 : ℝ) < (m : ℝ) := by positivity
  have hsum_nn : 0 ≤ ∑ j ∈ Finset.range m, triOnUnit ((m : ℝ) * t - (j : ℝ)) :=
    Finset.sum_nonneg fun _ _ ↦ (triOnUnit_bounds _).1
  refine ⟨mul_nonneg (by positivity) hsum_nn, ?_⟩
  rcases eq_or_lt_of_le ht.2 with rfl | ht1
  · have hz : ∑ j ∈ Finset.range m, triOnUnit ((m : ℝ) * 1 - (j : ℝ)) = 0 :=
      Finset.sum_eq_zero fun j hj ↦ triOnUnit_eq_zero_of_one_le (by
        have hj' : j + 1 ≤ m := Finset.mem_range.mp hj
        have : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj'
        linarith)
    dsimp [saw0]; rw [hz, mul_zero]; positivity
  · let j₀ : ℕ := ⌊(m : ℝ) * t⌋.toNat
    have hj₀_eq : (j₀ : ℝ) = ⌊(m : ℝ) * t⌋ := by
      have hnn : 0 ≤ ⌊(m : ℝ) * t⌋ := Int.floor_nonneg.mpr (mul_nonneg hm.le ht.1)
      exact_mod_cast Int.toNat_of_nonneg hnn
    have hj₀_lt : j₀ < m := by
      rw [← Nat.cast_lt (α := ℝ), hj₀_eq]
      exact (Int.floor_le ((m : ℝ) * t)).trans_lt (by nlinarith)
    have hsum_eq : ∑ j ∈ Finset.range m, triOnUnit ((m : ℝ) * t - (j : ℝ)) =
        triOnUnit ((m : ℝ) * t - (j₀ : ℝ)) := by
      refine Finset.sum_eq_single_of_mem j₀ (Finset.mem_range.mpr hj₀_lt) fun j _ hne ↦ ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine triOnUnit_eq_zero_of_one_le ?_
        have h1 : (j : ℝ) + 1 ≤ (j₀ : ℝ) := by exact_mod_cast hlt
        linarith [Int.floor_le ((m : ℝ) * t), hj₀_eq]
      · refine triOnUnit_eq_zero_of_le_zero ?_
        have h1 : (j₀ : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hgt
        linarith [Int.lt_floor_add_one ((m : ℝ) * t), hj₀_eq]
    dsimp [saw0]; rw [hsum_eq]
    calc (1 / (m : ℝ)) * triOnUnit ((m : ℝ) * t - (j₀ : ℝ))
        ≤ (1 / (m : ℝ)) * (1 / 2) :=
          mul_le_mul_of_nonneg_left (triOnUnit_bounds _).2 (by positivity)
      _ = 1 / (2 * (m : ℝ)) := by ring

private lemma saw0_hasDerivAt (k : ℕ) :
    let m : ℕ := max k 1
    let s : Set ℝ := (Finset.range (2 * m + 1)).image (fun j : ℕ ↦ (j : ℝ) / (2 * (m : ℝ)))
    ∀ t ∈ Set.Ioo (0 : ℝ) 1 \ s, HasDerivAt (saw0 k) (sawVel k t) t := by
  intro m s t ⟨ht, hts⟩
  have hm : (0 : ℝ) < (m : ℝ) := by positivity
  let n : ℕ := ⌊2 * (m : ℝ) * t⌋.toNat
  have hn_int : (n : ℤ) = ⌊2 * (m : ℝ) * t⌋ :=
    Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by nlinarith [ht.1]))
  have hn_eq : (n : ℝ) = (⌊2 * (m : ℝ) * t⌋ : ℝ) := by exact_mod_cast hn_int
  have hn_lt : n < 2 * m := by
    rw [← Nat.cast_lt (α := ℝ), hn_eq]
    push_cast; exact (Int.floor_le _).trans_lt (by nlinarith [ht.2])
  have hn_ne : (n : ℝ) ≠ 2 * (m : ℝ) * t := fun heq ↦ hts (by
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (by omega), ?_⟩)
    field_simp [hm.ne']; linarith)
  have hnt_lo : (n : ℝ) < 2 * (m : ℝ) * t :=
    lt_of_le_of_ne (hn_eq ▸ Int.floor_le _) hn_ne
  have hnt_hi : 2 * (m : ℝ) * t < (n : ℝ) + 1 :=
    hn_eq ▸ Int.lt_floor_add_one _
  let j₀ : ℕ := n / 2
  let r : ℕ := n % 2
  have hjr : n = 2 * j₀ + r := (Nat.div_add_mod n 2).symm
  have hr_cases : r = 0 ∨ r = 1 := Nat.mod_two_eq_zero_or_one n
  have hj₀_lt : j₀ < m := by omega
  let U : Set ℝ := Set.Ioo ((n : ℝ) / (2 * (m : ℝ))) (((n : ℝ) + 1) / (2 * (m : ℝ)))
  have hU_open : IsOpen U := isOpen_Ioo
  have htU : t ∈ U := ⟨(div_lt_iff₀ (by positivity)).mpr (by linarith),
    (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩
  have hsum_U : ∀ u ∈ U, saw0 k u = (1 / (m : ℝ)) * triOnUnit ((m : ℝ) * u - (j₀ : ℝ)) := by
    intro u hu
    have hu_lo : (n : ℝ) < 2 * (m : ℝ) * u := by
      have := (div_lt_iff₀ (by positivity)).mp hu.1; linarith
    have hu_hi : 2 * (m : ℝ) * u < (n : ℝ) + 1 := by
      have := (lt_div_iff₀ (by positivity)).mp hu.2; linarith
    dsimp [saw0]; congr 1
    refine Finset.sum_eq_single_of_mem j₀ (Finset.mem_range.mpr hj₀_lt) fun j _ hne ↦ ?_
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine triOnUnit_eq_zero_of_one_le ?_
      have h1 : 2 * (j : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast (by omega : 2 * j + 2 ≤ n)
      linarith
    · refine triOnUnit_eq_zero_of_le_zero ?_
      have h1 : (n : ℝ) + 1 ≤ 2 * (j : ℝ) := by exact_mod_cast (by omega : n + 1 ≤ 2 * j)
      linarith
  have hfl_mod : ⌊2 * (m : ℝ) * t⌋ % 2 = (r : ℤ) := by
    rw [← hn_int]; exact_mod_cast rfl
  rcases hr_cases with hr0 | hr1
  · have hvel : sawVel k t = 1 := by dsimp [sawVel]; rw [hfl_mod, hr0]; simp
    have hderiv : HasDerivAt (fun u : ℝ ↦ u - (j₀ : ℝ) / (m : ℝ)) 1 t := by
      simpa using (hasDerivAt_id t).sub_const ((j₀ : ℝ) / (m : ℝ))
    rw [hvel]; refine hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem
      (hU_open.mem_nhds htU) fun u hu ↦ ?_)
    have hu_lo : (n : ℝ) < 2 * ((m : ℝ) * u) := by
      have := (div_lt_iff₀ (by positivity)).mp hu.1; linarith
    have hu_hi : 2 * ((m : ℝ) * u) < (n : ℝ) + 1 := by
      have := (lt_div_iff₀ (by positivity)).mp hu.2; linarith
    have hn_eq2 : (n : ℝ) = 2 * (j₀ : ℝ) := by exact_mod_cast (by omega : n = 2 * j₀)
    have htri : triOnUnit ((m : ℝ) * u - (j₀ : ℝ)) = (m : ℝ) * u - (j₀ : ℝ) := by
      dsimp [triOnUnit]; rw [abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
    rw [hsum_U u hu, htri]; field_simp [hm.ne']
  · have hvel : sawVel k t = -1 := by dsimp [sawVel]; rw [hfl_mod, hr1]; simp
    have hderiv : HasDerivAt (fun u : ℝ ↦ ((j₀ : ℝ) + 1) / (m : ℝ) - u) (-1) t :=
      ((hasDerivAt_const t (((j₀ : ℝ) + 1) / (m : ℝ))).sub (hasDerivAt_id t)).congr_deriv (by simp)
    rw [hvel]; refine hderiv.congr_of_eventuallyEq (Filter.eventually_of_mem
      (hU_open.mem_nhds htU) fun u hu ↦ ?_)
    have hu_lo : (n : ℝ) < 2 * ((m : ℝ) * u) := by
      have := (div_lt_iff₀ (by positivity)).mp hu.1; linarith
    have hu_hi : 2 * ((m : ℝ) * u) < (n : ℝ) + 1 := by
      have := (lt_div_iff₀ (by positivity)).mp hu.2; linarith
    have hn_eq2 : (n : ℝ) = 2 * (j₀ : ℝ) + 1 := by exact_mod_cast (by omega : n = 2 * j₀ + 1)
    have htri : triOnUnit ((m : ℝ) * u - (j₀ : ℝ)) = 1 - ((m : ℝ) * u - (j₀ : ℝ)) := by
      dsimp [triOnUnit]; rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    rw [hsum_U u hu, htri]; field_simp [hm.ne']; ring

/-- Admissibility and `L^∞` bound of `sawtoothTraj k` from `0` to `!₂[0, 1]` on `[0, 1]`. -/
theorem sawtoothTraj_isAdmissible (k : ℕ) :
    IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) 1 (sawtoothTraj k) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, |sawtoothTraj k t 0| ≤ 1 / (2 * ((max k 1 : ℕ) : ℝ)) := by
  let m : ℕ := max k 1
  let s : Set ℝ := (Finset.range (2 * m + 1)).image (fun j : ℕ ↦ (j : ℝ) / (2 * (m : ℝ)))
  let vel : ℝ → E2 := fun t ↦ (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)
  have hvel0_meas : Measurable (sawVel k) := Measurable.ite
    ((measurableSet_singleton (0 : ℤ)).preimage
      ((measurable_of_countable (fun z : ℤ ↦ z % 2)).comp
        (Int.measurable_floor.comp (measurable_const.mul measurable_id))))
    measurable_const measurable_const
  have hvel0_int : IntervalIntegrable (sawVel k) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hvel0_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; dsimp [sawVel]; split_ifs <;> norm_num))
  have hvel_int : IntervalIntegrable vel volume 0 1 :=
    (hvel0_int.smul_continuousOn continuousOn_const).add intervalIntegrable_const
  have hsaw0_zero : saw0 k 0 = 0 := by
    dsimp [saw0]
    rw [Finset.sum_eq_zero fun j _ ↦ triOnUnit_eq_zero_of_le_zero (by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith), mul_zero]
  have hsaw0_one : saw0 k 1 = 0 := by
    dsimp [saw0]
    rw [Finset.sum_eq_zero fun j hj ↦ triOnUnit_eq_zero_of_one_le (by
      have hj' : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
      linarith), mul_zero]
  have hsaw0_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..t, sawVel k u = saw0 k t := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (saw0 k) (sawVel k) ht.1 (s := s) (Finset.finite_toSet _).countable
      (saw0_continuous k).continuousOn
      (fun u hu ↦ saw0_hasDerivAt k u ⟨⟨hu.1.1, hu.1.2.trans_le ht.2⟩, hu.2⟩)
      (hvel0_int.mono_set hsub)
    linarith [hsaw0_zero]
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sawtoothTraj k t = sawtoothTraj k 0 + ∫ u in (0 : ℝ)..t, vel u := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have hint0 : IntervalIntegrable (fun u ↦ (sawVel k u) • (!₂[1, 0] : E2)) volume 0 t :=
      (hvel0_int.mono_set hsub).smul_continuousOn continuousOn_const
    rw [intervalIntegral.integral_add hint0 intervalIntegrable_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_const, sub_zero,
      hsaw0_int t ht]
    ext i; fin_cases i <;> simp [sawtoothTraj, hsaw0_zero]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      vel t ∈ galagaF (sawtoothTraj k t) := Eventually.of_forall fun t ↦ by
    rw [mem_galagaF_iff]
    refine ⟨?_, by simp [vel]⟩
    simpa [vel] using sawVel_mem_Icc k t
  have hadm : IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) 1 (sawtoothTraj k) := by
    refine IsAdmissibleTraj.mk (IsUnconstrainedTraj.mk zero_le_one ?_ ?_
      ⟨vel, hvel_int, hrep, hae⟩) fun _ _ ↦ by simp [freeSpace_def]
    · ext i; fin_cases i <;> simp [sawtoothTraj, hsaw0_zero]
    · ext i; fin_cases i <;> simp [sawtoothTraj, hsaw0_one]
  refine ⟨hadm, fun t ht ↦ ?_⟩
  have hb := saw0_bounds k ht
  rw [show sawtoothTraj k t 0 = saw0 k t by rfl, abs_of_nonneg hb.1]
  exact hb.2

private lemma sawtoothTraj_trajCost_eq {ψ : E2 × E2 → ℝ} (hψ : Continuous ψ) (k : ℕ) :
    trajCost ψ 1 (sawtoothTraj k) =
      ∫ t in (0 : ℝ)..1,
        ψ (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) ∧
      IntervalIntegrable
        (fun t ↦ ψ (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)))
        volume 0 1 := by
  let m : ℕ := max k 1
  let s : Set ℝ := (Finset.range (2 * m + 1)).image (fun j : ℕ ↦ (j : ℝ) / (2 * (m : ℝ)))
  let vel : ℝ → E2 := fun t ↦ (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)
  have hvel0_meas : Measurable (sawVel k) := Measurable.ite
    ((measurableSet_singleton (0 : ℤ)).preimage
      ((measurable_of_countable (fun z : ℤ ↦ z % 2)).comp
        (Int.measurable_floor.comp (measurable_const.mul measurable_id))))
    measurable_const measurable_const
  have hvel0_int : IntervalIntegrable (sawVel k) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      (MeasureTheory.IntegrableOn.of_bound measure_Icc_lt_top hvel0_meas.aestronglyMeasurable 1
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_eq_abs]; dsimp [sawVel]; split_ifs <;> norm_num))
  have hsaw0_zero : saw0 k 0 = 0 := by
    dsimp [saw0]
    rw [Finset.sum_eq_zero fun j _ ↦ triOnUnit_eq_zero_of_le_zero (by
      have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; linarith), mul_zero]
  have hsaw0_int : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∫ u in (0 : ℝ)..t, sawVel k u = saw0 k t := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have hftc := MeasureTheory.integral_eq_of_hasDerivAt_off_countable_of_le
      (saw0 k) (sawVel k) ht.1 (s := s) (Finset.finite_toSet _).countable
      (saw0_continuous k).continuousOn
      (fun u hu ↦ saw0_hasDerivAt k u ⟨⟨hu.1.1, hu.1.2.trans_le ht.2⟩, hu.2⟩)
      (hvel0_int.mono_set hsub)
    linarith [hsaw0_zero]
  have hvel_int : IntervalIntegrable vel volume 0 1 :=
    (hvel0_int.smul_continuousOn continuousOn_const).add intervalIntegrable_const
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      sawtoothTraj k t = sawtoothTraj k 0 + ∫ u in (0 : ℝ)..t, vel u := fun t ht ↦ by
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [uIcc_of_le ht.1, uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have hint0 : IntervalIntegrable (fun u ↦ (sawVel k u) • (!₂[1, 0] : E2)) volume 0 t :=
      (hvel0_int.mono_set hsub).smul_continuousOn continuousOn_const
    rw [intervalIntegral.integral_add hint0 intervalIntegrable_const,
      intervalIntegral.integral_smul_const, intervalIntegral.integral_const, sub_zero,
      hsaw0_int t ht]
    ext i; fin_cases i <;> simp [sawtoothTraj, hsaw0_zero]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      vel t ∈ galagaF (sawtoothTraj k t) := Eventually.of_forall fun t ↦ by
    rw [mem_galagaF_iff]
    exact ⟨by simpa [vel] using sawVel_mem_Icc k t, by simp [vel]⟩
  exact ⟨trajCost_eq_integral_vel zero_le_one hvel_int hrep hae,
    (sawtoothTraj_isAdmissible k).1.unconstrained.intervalIntegrable_cost
      galaga_standingHypotheses hψ hvel_int hrep hae⟩

private lemma not_ae_pi0_eq_zero_and_vel_sq_eq_one {π v : ℝ → E2}
    (hcont : ContinuousOn π (Set.Icc 0 1)) (hv : IntervalIntegrable v volume 0 1)
    (hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1, π t = π 0 + ∫ s in (0 : ℝ)..t, v s)
    (hae_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), π t 0 = 0 ∧ v t 0 ^ 2 = 1) :
    False := by
  have hpi_dense : ∀ t ∈ Set.Icc (0 : ℝ) 1, π t 0 = 0 := fun t ht ↦ by
    by_contra hne
    have hc0 : ContinuousOn (fun s ↦ π s 0) (Set.Icc 0 1) :=
      (p2 0).continuous.comp_continuousOn hcont
    obtain ⟨δ, hδ, hδ_ne⟩ := Metric.continuousOn_iff.mp hc0 t ht |π t 0| (abs_pos.mpr hne)
    let a := max (0 : ℝ) (t - δ / 2)
    let b := min (1 : ℝ) (t + δ / 2)
    have hab : a < b := by
      dsimp [a, b]; rw [lt_min_iff, max_lt_iff, max_lt_iff]
      exact ⟨⟨zero_lt_one, by linarith [ht.2, hδ]⟩, ⟨by linarith [ht.1, hδ], by linarith [hδ]⟩⟩
    have hsub : Set.Ioo a b ⊆ Set.Ioc 0 1 := fun s hs ↦
      ⟨(le_max_left 0 _).trans_lt hs.1, hs.2.le.trans (min_le_left 1 _)⟩
    have hpos_m : 0 < volume (Set.Ioo a b) := by simp [hab]
    have hsub_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioo a b)), π s 0 = 0 :=
      (ae_restrict_of_ae_restrict_of_subset hsub hae_pt).mono fun _ h ↦ h.1
    have hne_all : Set.Ioo a b ⊆ {s | π s 0 ≠ 0} := fun s hs h0 ↦ by
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self (hsub hs)
      have hdist : dist s t < δ := by
        rw [Real.dist_eq, abs_lt]
        have ha' : t - δ / 2 ≤ a := le_max_right _ _
        have hb' : b ≤ t + δ / 2 := min_le_right _ _
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have h3 := hδ_ne s hsI hdist
      rw [Real.dist_eq, h0, zero_sub, abs_neg] at h3; exact lt_irrefl _ h3
    have hvol0 : volume (Set.Ioo a b) = 0 := by
      have h1 : volume.restrict (Set.Ioo a b) (Set.Ioo a b) ≤
          volume.restrict (Set.Ioo a b) {s | π s 0 ≠ 0} := measure_mono hne_all
      rw [Measure.restrict_apply_self, ae_iff.mp hsub_ae] at h1
      exact le_antisymm h1 bot_le
    exact hpos_m.ne' hvol0
  have hderiv_ae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
      HasDerivAt (fun s ↦ π s 0) (v t 0) t := by
    have hv0 : IntervalIntegrable (fun s ↦ v s 0) volume 0 1 :=
      ⟨(p2 0).integrable_comp hv.1, (p2 0).integrable_comp hv.2⟩
    refine ODE.IsAbsolutelyContinuousOn.ae_hasDerivAt zero_le_one hv0 fun t ht ↦ ?_
    have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 1 := by
      rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc_right ht.2
    have h1 := congrArg (p2 0) (hrep t ht)
    rw [map_add, ← (p2 0).intervalIntegral_comp_comm (hv.mono_set hsub)] at h1
    exact h1
  have hderiv_zero : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun s ↦ π s 0) 0 t := fun t ht ↦
    (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq (Filter.eventually_of_mem
      (isOpen_Ioo.mem_nhds ht) fun s hs ↦ hpi_dense s (Set.Ioo_subset_Icc_self hs))
  have hae_zoo : ∀ᵐ t ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)),
      v t 0 = 0 ∧ v t 0 ^ 2 = 1 := by
    have hd1 := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self hderiv_ae
    have hd2 := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Ioc_self hae_pt
    filter_upwards [hd1, hd2, ae_restrict_mem measurableSet_Ioo] with t hdt ⟨_, hvsq⟩ htI
    exact ⟨hdt.unique (hderiv_zero t htI), hvsq⟩
  have hvol0 : volume (Set.Ioo (0 : ℝ) 1) = 0 := by
    have h1 : volume.restrict (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) ≤
        volume.restrict (Set.Ioo (0 : ℝ) 1) {t | ¬ (v t 0 = 0 ∧ v t 0 ^ 2 = 1)} :=
      measure_mono fun t _ ⟨ht0, htsq⟩ ↦ by rw [ht0] at htsq; norm_num at htsq
    rw [Measure.restrict_apply_self, ae_iff.mp hae_zoo] at h1
    exact le_antisymm h1 bot_le
  simp at hvol0

/-- Erratum 2a (`prop:CostProperties(c)`, L417–420): under `HasUnifPosRunningCost err2Psi` (not
convex in `v`), `costDist galagaF ∅ err2Psi 0 !₂[0, 1] = ENNReal.ofReal (3 / 2)` is never
attained by any admissible trajectory, so `!₂[0, 1] ∉ forwardAttainable ... (3 / 2)` while
`!₂[0, 1] ∈ forwardReach ... (3 / 2 + ε)` for every `ε > 0`. -/
theorem erratum2_nonconvex_no_minimizer :
    StandingHypotheses galagaF ∧ HasUnifPosRunningCost err2Psi ∧
      costDist galagaF ∅ err2Psi 0 (!₂[0, 1]) = ENNReal.ofReal (3 / 2) ∧
      (!₂[0, 1]) ∉ forwardAttainable galagaF ∅ err2Psi 0 (3 / 2) ∧
      (∀ ε > (0 : ℝ), (!₂[0, 1]) ∈ forwardReach galagaF ∅ err2Psi 0 (3 / 2 + ε)) ∧
      ¬ ∃ T π, IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) T π ∧
        ENNReal.ofReal (trajCost err2Psi T π) = costDist galagaF ∅ err2Psi 0 (!₂[0, 1]) := by
  have hstrict : ∀ {T : ℝ} {π : ℝ → E2}, IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) T π →
      (3 / 2 : ℝ) < trajCost err2Psi T π := fun {T π} hπ ↦ by
    have hcoord :=
      galaga_unconstrained_eq_coord hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
    rw [hπ.unconstrained.end_eq] at hcoord
    have hT : T = 1 := by
      have h1 := hcoord.1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply,
        zero_add] at h1
      linarith
    subst hT
    obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
    have hint_cost := hπ.unconstrained.intervalIntegrable_cost galaga_standingHypotheses
      err2Psi_hasUnifPosRunningCost.continuous hv hrep hae
    have hlow_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        (3 / 2 : ℝ) ≤ err2Psi (π t, v t) := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht htI
      have hv_bd := (mem_galagaF_iff.mp (ht ⟨htI.1.le, htI.2⟩)).1
      have hv_sq : v t 0 ^ 2 ≤ 1 := by
        nlinarith [(Set.mem_Icc.mp hv_bd).1, (Set.mem_Icc.mp hv_bd).2]
      have hx_sq : 0 ≤ π t 0 ^ 2 := sq_nonneg _
      have hden : 0 < 1 + v t 0 ^ 2 := by positivity
      have hdiv : (1 / 2 : ℝ) ≤ 1 / (1 + v t 0 ^ 2) :=
        one_div_le_one_div_of_le hden (by linarith)
      simp only [err2Psi_apply]; linarith
    have hge : (3 / 2 : ℝ) ≤ trajCost err2Psi 1 π := by
      rw [trajCost_eq_integral_vel zero_le_one hv hrep hae]
      have hlow_icc : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          (3 / 2 : ℝ) ≤ err2Psi (π t, v t) := by
        rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      have hm := intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const
        hint_cost hlow_icc
      simpa [intervalIntegral.integral_const, smul_eq_mul] using hm
    refine lt_of_le_of_ne hge fun heq ↦ ?_
    have hint_diff : IntegrableOn (fun t ↦ err2Psi (π t, v t) - 3 / 2) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (hint_cost.sub intervalIntegrable_const)
    have hint_z : ∫ t in Set.Ioc (0 : ℝ) 1, (err2Psi (π t, v t) - 3 / 2) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub hint_cost intervalIntegrable_const,
        ← trajCost_eq_integral_vel zero_le_one hv hrep hae, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, ← heq]; ring
    have hae_z : (fun t ↦ err2Psi (π t, v t) - 3 / 2) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hlow_ae.mono fun _ h ↦ sub_nonneg.mpr h)
        hint_diff).mp hint_z
    have hae_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        π t 0 = 0 ∧ v t 0 ^ 2 = 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_z,
        (ae_restrict_iff' measurableSet_Icc).mp hae] with t hz hvt htI
      have hvt0 := (mem_galagaF_iff.mp (hvt ⟨htI.1.le, htI.2⟩)).1
      have hden : 0 < 1 + v t 0 ^ 2 := by positivity
      have hv_sq : v t 0 ^ 2 ≤ 1 := by nlinarith [hvt0.1, hvt0.2]
      have hdiv : (1 / 2 : ℝ) ≤ 1 / (1 + v t 0 ^ 2) :=
        one_div_le_one_div_of_le hden (by linarith)
      have hzt := hz htI
      simp only [Pi.zero_apply, err2Psi_apply] at hzt
      have hpi_z : π t 0 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (π t 0)])
      have hdiv_eq : 1 / (1 + v t 0 ^ 2) = 1 / 2 := by linarith [sq_nonneg (π t 0)]
      have hv_eq : 1 + v t 0 ^ 2 = 2 := by
        have h := congrArg (·⁻¹) hdiv_eq
        simpa [one_div] using h
      exact ⟨hpi_z, by linarith⟩
    exact not_ae_pi0_eq_zero_and_vel_sq_eq_one hπ.continuousOn hv hrep hae_pt
  have hub_k : ∀ k : ℕ, trajCost err2Psi 1 (sawtoothTraj k) ≤
      3 / 2 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2) := fun k ↦ by
    obtain ⟨hcost_eq, hint_k⟩ := sawtoothTraj_trajCost_eq err2Psi_hasUnifPosRunningCost.continuous k
    rw [hcost_eq]
    have hae_ub : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
        err2Psi (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) ≤
          3 / 2 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have h0_bd := (sawtoothTraj_isAdmissible k).2 t ht
      have hm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by positivity
      have h0_sq : sawtoothTraj k t 0 ^ 2 ≤ 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2) := by
        rw [← sq_abs (sawtoothTraj k t 0)]
        exact (pow_le_pow_left₀ (abs_nonneg _) h0_bd 2).trans_eq (by ring)
      have hv_sq : ((sawVel k t • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) 0) ^ 2 = 1 := by
        simpa using sawVel_sq k t
      have h12 : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
      simp only [err2Psi_apply, hv_sq, h12]; linarith
    simpa [intervalIntegral.integral_const, smul_eq_mul] using
      intervalIntegral.integral_mono_ae_restrict zero_le_one hint_k intervalIntegrable_const hae_ub
  have hcost_ge : ENNReal.ofReal (3 / 2) ≤ costDist galagaF ∅ err2Psi 0 (!₂[0, 1]) := by
    rw [costDist_def]; exact le_sInf fun _ ⟨T, π, hπ, heq⟩ ↦
      heq ▸ ENNReal.ofReal_le_ofReal (hstrict hπ).le
  have hreach_eps : ∀ ε > (0 : ℝ), (!₂[0, 1]) ∈ forwardReach galagaF ∅ err2Psi 0 (3 / 2 + ε) :=
    fun ε hε ↦ by
      obtain ⟨k₀, hk₀⟩ := exists_nat_one_div_lt (mul_pos (by norm_num : (0 : ℝ) < 4) hε)
      let k := max k₀ 2
      have hk_max : max k 1 = k := max_eq_left (by omega)
      have hk_le : (k₀ : ℝ) + 1 ≤ (k : ℝ) ^ 2 := by
        have hk2 : 2 ≤ k := le_max_right _ _
        have hkk0 : k₀ ≤ k := le_max_left _ _
        have h1 : k₀ + 1 ≤ k * k := by nlinarith
        exact_mod_cast (by simpa [sq] using h1)
      have hk_bd : 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2) < ε := by
        rw [hk_max]
        have h1 : 1 / (k : ℝ) ^ 2 ≤ 1 / ((k₀ : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hk_le
        have h2 : 1 / (k : ℝ) ^ 2 < 4 * ε := h1.trans_lt hk₀
        have hkpos : (0 : ℝ) < (k : ℝ) ^ 2 := by positivity
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hkpos).mp h2
        linarith
      have hlt : trajCost err2Psi 1 (sawtoothTraj k) < 3 / 2 + ε :=
        (hub_k k).trans_lt (by linarith)
      exact mem_forwardReach_iff.mpr ((costDist_le_of_isAdmissibleTraj
        (sawtoothTraj_isAdmissible k).1).trans_lt
        ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr hlt))
  have hcost_eq : costDist galagaF ∅ err2Psi 0 (!₂[0, 1]) = ENNReal.ofReal (3 / 2) := by
    refine le_antisymm ?_ hcost_ge
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hεr : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.mpr hε
    have hmem := mem_forwardReach_iff.mp (hreach_eps (ε : ℝ) hεr)
    rw [ENNReal.ofReal_add (by norm_num) hεr.le, ENNReal.ofReal_coe_nnreal] at hmem
    exact hmem.le
  refine ⟨galaga_standingHypotheses, err2Psi_hasUnifPosRunningCost, hcost_eq, ?_, hreach_eps, ?_⟩
  · intro hmem
    obtain ⟨T, π, hπ, heq⟩ := mem_forwardAttainable_iff.mp hmem
    exact (hstrict hπ).ne' heq
  · rintro ⟨T, π, hπ, heq⟩
    rw [hcost_eq] at heq
    have h1 := (ENNReal.ofReal_eq_ofReal_iff (trajCost_nonneg (fun p ↦
      (err2Psi_hasUnifPosRunningCost.hasPosRunningCost.pos p).le)
      hπ.unconstrained.nonneg π) (by norm_num)).mp heq
    exact (hstrict hπ).ne' h1

/-- Erratum 2b (`prop:CostProperties(b)`, L412–416): under `HasConvexVelRunningCost err2ConvPsi`,
`sawtoothTraj k` converges uniformly to `π₀ t = !₂[0, t]` on `[0, 1]`, with
`trajCost err2ConvPsi 1 (sawtoothTraj k) → 2`, while the limit trajectory has strictly smaller cost
`trajCost err2ConvPsi 1 π₀ = 1 < 2`, and no admissible trajectory from `0` to `!₂[0, 1]` attains
cost `2`. -/
theorem erratum2_convexVel_limit_not_attained :
    StandingHypotheses galagaF ∧ HasConvexVelRunningCost err2ConvPsi ∧
      (∀ k : ℕ, IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) 1 (sawtoothTraj k)) ∧
      TendstoUniformlyOn sawtoothTraj
        (fun t ↦ (!₂[0, t] : EuclideanSpace ℝ (Fin 2))) atTop (Set.Icc 0 1) ∧
      IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) 1 (fun t ↦ !₂[0, t]) ∧
      Tendsto (fun k ↦ trajCost err2ConvPsi 1 (sawtoothTraj k)) atTop (𝓝 2) ∧
      trajCost err2ConvPsi 1 (fun t ↦ (!₂[0, t] : EuclideanSpace ℝ (Fin 2))) = 1 ∧
      ¬ ∃ T π, IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) T π ∧ trajCost err2ConvPsi T π = 2 := by
  let π₀ : ℝ → E2 := fun t ↦ !₂[0, t]
  have hπ₀_adm : IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) 1 π₀ := by
    have hu := galaga_isUnconstrainedTraj_affine (0 : E2) (u₀ := 0) (T := 1)
      ⟨by norm_num, by norm_num⟩ zero_le_one
    rw [show (0 : E2) + (1 : ℝ) • !₂[0, 1] = !₂[0, 1] by ext i; fin_cases i <;> simp,
      show (fun t : ℝ ↦ (0 : E2) + t • !₂[0, 1]) = π₀ by
        funext t; ext i; fin_cases i <;> simp [π₀]] at hu
    exact IsAdmissibleTraj.mk hu fun _ _ ↦ by simp [freeSpace_def]
  have hπ₀_cost : trajCost err2ConvPsi 1 π₀ = 1 := by
    have hv_int : IntervalIntegrable (fun _ : ℝ ↦ (!₂[0, 1] : E2)) volume 0 1 :=
      intervalIntegrable_const
    have hrep : ∀ t ∈ Set.Icc (0 : ℝ) 1, π₀ t = π₀ 0 + ∫ _ in (0 : ℝ)..t, (!₂[0, 1] : E2) :=
      fun t _ ↦ by
        rw [intervalIntegral.integral_const, sub_zero]
        ext i; fin_cases i <;> simp [π₀]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), (!₂[0, 1] : E2) ∈ galagaF (π₀ t) :=
      Eventually.of_forall fun _ ↦ mem_galagaF_iff.mpr ⟨⟨by norm_num, by norm_num⟩, by simp⟩
    rw [trajCost_eq_integral_vel zero_le_one hv_int hrep hae]
    simp [err2ConvPsi_apply]
  have hunif : TendstoUniformlyOn sawtoothTraj π₀ atTop (Set.Icc 0 1) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    rw [Filter.eventually_atTop]
    refine ⟨N, fun k hk t ht ↦ ?_⟩
    have hbd := (sawtoothTraj_isAdmissible k).2 t ht
    have hdist : dist (π₀ t) (sawtoothTraj k t) = |sawtoothTraj k t 0| := by
      rw [dist_comm, dist_eq_norm]
      have heq : sawtoothTraj k t - π₀ t = (sawtoothTraj k t 0) • (!₂[1, 0] : E2) := by
        ext i; fin_cases i <;> simp [sawtoothTraj, π₀]
      rw [heq, norm_smul, Real.norm_eq_abs, show ‖(!₂[1, 0] : E2)‖ = 1 by
        refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp]
      ring
    rw [hdist]
    have hle1 : 1 / (2 * ((max k 1 : ℕ) : ℝ)) ≤ 1 / ((N : ℝ) + 1) := by
      have hN_le : (N : ℝ) + 1 ≤ 2 * ((max k 1 : ℕ) : ℝ) := by
        have hkn : N + 1 ≤ 2 * max k 1 := by omega
        exact_mod_cast hkn
      exact one_div_le_one_div_of_le (by positivity) hN_le
    exact hbd.trans_lt (hle1.trans_lt hN)
  have hlim_cost : Tendsto (fun k ↦ trajCost err2ConvPsi 1 (sawtoothTraj k)) atTop (𝓝 2) := by
    let lo : ℕ → ℝ := fun k ↦ 1 + 1 / (1 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2))
    have h_bounds : ∀ k : ℕ, lo k ≤ trajCost err2ConvPsi 1 (sawtoothTraj k) ∧
        trajCost err2ConvPsi 1 (sawtoothTraj k) ≤ 2 := fun k ↦ by
      obtain ⟨hcost_eq, hint_k⟩ :=
        sawtoothTraj_trajCost_eq err2ConvPsi_hasConvexVelRunningCost.unifPos.continuous k
      rw [hcost_eq]
      have hae_lo : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          lo k ≤ err2ConvPsi (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) :=
        (ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ by
          have h0_bd := (sawtoothTraj_isAdmissible k).2 t ht
          have hm : (0 : ℝ) < ((max k 1 : ℕ) : ℝ) := by positivity
          have h0_sq : sawtoothTraj k t 0 ^ 2 ≤ 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2) := by
            rw [← sq_abs (sawtoothTraj k t 0)]
            exact (pow_le_pow_left₀ (abs_nonneg _) h0_bd 2).trans_eq (by ring)
          have hv_sq : ((sawVel k t • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) 0) ^ 2 = 1 := by
            simpa using sawVel_sq k t
          simp only [err2ConvPsi_apply, hv_sq, lo]
          have hden : 0 < 1 + sawtoothTraj k t 0 ^ 2 := by positivity
          have hdiv := one_div_le_one_div_of_le hden
            (by linarith : 1 + sawtoothTraj k t 0 ^ 2 ≤ 1 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2))
          linarith
      have hae_hi : ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) 1)),
          err2ConvPsi (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) ≤ 2 :=
        Eventually.of_forall fun t ↦ by
          have hv_sq : ((sawVel k t • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) 0) ^ 2 = 1 := by
            simpa using sawVel_sq k t
          simp only [err2ConvPsi_apply, hv_sq]
          have hdiv : 1 / (1 + sawtoothTraj k t 0 ^ 2) ≤ 1 :=
            div_le_one_of_le₀ (by linarith [sq_nonneg (sawtoothTraj k t 0)]) (by positivity)
          linarith
      have hlo_int : lo k ≤
          ∫ t in (0 : ℝ)..1,
            err2ConvPsi (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2)) := by
        simpa only [lo, intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using
          intervalIntegral.integral_mono_ae_restrict zero_le_one intervalIntegrable_const hint_k
            hae_lo
      have hhi_int :
          (∫ t in (0 : ℝ)..1,
            err2ConvPsi (sawtoothTraj k t, (sawVel k t) • (!₂[1, 0] : E2) + (!₂[0, 1] : E2))) ≤
              2 := by
        simpa only [intervalIntegral.integral_const, smul_eq_mul, sub_zero, one_mul] using
          intervalIntegral.integral_mono_ae_restrict zero_le_one hint_k intervalIntegrable_const
            hae_hi
      exact ⟨hlo_int, hhi_int⟩
    have hmax_lim : Tendsto (fun k : ℕ ↦ ((max k 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp
        (Filter.tendsto_atTop_mono (fun k ↦ le_max_left k 1) tendsto_id)
    have hsq_lim : Tendsto (fun k : ℕ ↦ 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hmax_lim).const_mul_atTop (by norm_num))
    have hlo_lim : Tendsto lo atTop (𝓝 2) := by
      have h1 : Tendsto (fun k ↦ 1 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2)) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hsq_lim
      have h2 : Tendsto (fun k ↦ (1 : ℝ) / (1 + 1 / (4 * ((max k 1 : ℕ) : ℝ) ^ 2)))
          atTop (𝓝 1) := by
        simpa only [one_div, inv_one] using h1.inv₀ one_ne_zero
      simpa [lo, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).add h2
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo_lim tendsto_const_nhds
      (fun k ↦ (h_bounds k).1) (fun k ↦ (h_bounds k).2)
  have hno_att : ¬ ∃ T π, IsAdmissibleTraj galagaF ∅ 0 (!₂[0, 1]) T π ∧
      trajCost err2ConvPsi T π = 2 := by
    rintro ⟨T, π, hπ, heq⟩
    have hcoord :=
      galaga_unconstrained_eq_coord hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
    rw [hπ.unconstrained.end_eq] at hcoord
    have hT : T = 1 := by
      have h1 := hcoord.1
      simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, PiLp.zero_apply,
        zero_add] at h1
      linarith
    subst hT
    obtain ⟨v, hv, hrep, hae⟩ := hπ.unconstrained.sol
    have hint_cost := hπ.unconstrained.intervalIntegrable_cost galaga_standingHypotheses
      err2ConvPsi_hasConvexVelRunningCost.unifPos.continuous hv hrep hae
    have hup_ae : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        err2ConvPsi (π t, v t) ≤ 2 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hae] with t ht htI
      have hv_bd := (mem_galagaF_iff.mp (ht ⟨htI.1.le, htI.2⟩)).1
      have hv_sq : v t 0 ^ 2 ≤ 1 := by
        nlinarith [(Set.mem_Icc.mp hv_bd).1, (Set.mem_Icc.mp hv_bd).2]
      have hdiv : v t 0 ^ 2 / (1 + π t 0 ^ 2) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [sq_nonneg (π t 0)]) (by positivity)
      simp only [err2ConvPsi_apply]; linarith
    have hint_diff : IntegrableOn (fun t ↦ 2 - err2ConvPsi (π t, v t)) (Set.Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        (intervalIntegrable_const.sub hint_cost)
    have hint_z : ∫ t in Set.Ioc (0 : ℝ) 1, (2 - err2ConvPsi (π t, v t)) = 0 := by
      rw [← intervalIntegral.integral_of_le zero_le_one,
        intervalIntegral.integral_sub intervalIntegrable_const hint_cost,
        ← trajCost_eq_integral_vel zero_le_one hv hrep hae, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul, heq]; ring
    have hae_z : (fun t ↦ 2 - err2ConvPsi (π t, v t)) =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hup_ae.mono fun _ h ↦ sub_nonneg.mpr h)
        hint_diff).mp hint_z
    have hae_pt : ∀ᵐ t ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        π t 0 = 0 ∧ v t 0 ^ 2 = 1 := by
      rw [ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hae_z,
        (ae_restrict_iff' measurableSet_Icc).mp hae] with t hz hvt htI
      have hvt0 := (mem_galagaF_iff.mp (hvt ⟨htI.1.le, htI.2⟩)).1
      have hv_sq : v t 0 ^ 2 ≤ 1 := by nlinarith [hvt0.1, hvt0.2]
      have hzt := hz htI
      simp only [Pi.zero_apply, err2ConvPsi_apply] at hzt
      have hden : (1 + π t 0 ^ 2) ≠ 0 := by positivity
      have hdiv_eq : v t 0 ^ 2 / (1 + π t 0 ^ 2) = 1 := by linarith
      have hv_eq : v t 0 ^ 2 = 1 + π t 0 ^ 2 := (div_eq_one_iff_eq hden).mp hdiv_eq
      have hpi_z : π t 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (π t 0)])
      exact ⟨hpi_z, by rw [hpi_z] at hv_eq; linarith⟩
    exact not_ae_pi0_eq_zero_and_vel_sq_eq_one hπ.continuousOn hv hrep hae_pt
  exact ⟨galaga_standingHypotheses, err2ConvPsi_hasConvexVelRunningCost,
    fun k ↦ (sawtoothTraj_isAdmissible k).1, hunif, hπ₀_adm, hlim_cost, hπ₀_cost, hno_att⟩

end Erratum2

end Papers.arxiv_2208_07488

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
public import Papers.arxiv_2208_07488.EnvelopeGenerators
public import Papers.arxiv_2208_07488.ExamplesGalaga
public import Papers.arxiv_2208_07488.ExamplesHorizontal
public import Papers.arxiv_2208_07488.ErrataCounterexamples
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Errata Counterexamples (Lipschitzness, Propagation, and Envelopes) for `arXiv:2208.07488`

Formalizes compiling genuine-carrier disproofs for Errata 3–10 of
*Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488` v1), with
Errata 1–2 formalized in `Papers/arxiv_2208_07488/ErrataCounterexamples.lean`:

- **Erratum 3 (`prop:CostProperties(d)`)**: `err3F`, `err3Obst`, `err3Psi`,
  `erratum3_obstacle_hausdorffDist_jump`, `erratum3_nonLipschitz_cost_counterexample`.
- **Erratum 4 (`prop:DirectPropagation`)**: `err4F`, `erratum4_directPropagation_counterexample`.
- **Erratum 5 (`thm:PersistentBddry`, `Ex 4.14(a)`)**:
  `erratum5_persistentBoundary_counterexample`, `erratum5_isolated_1d_not_isEnvelopeGenerator`.
- **Erratum 6 (`ex:GalagaIntro` Slanted Wall)**: `erratum6_galagaSloped_clearance_z`.
- **Erratum 7 (`Def:WaveEnvelope`, `rem:Envelope(c)`)**: `err7F`, `err7Obst`,
  `erratum7_waveSet_counterexample`, `erratum7_rhoMin_ne_clearance`.
- **Erratum 8 (`Ex 4.11(b)`)**: `erratum8_modGalaga_original_x_miss`.
- **Erratum 9 (`Ex 4.14(c)`)**: `erratum9_horzF_not_standingHypotheses`.
- **Erratum 10 (`lem:NoWitnessesInStarBall`)**: `err10Obst`,
  `erratum10_noWitnessesInStarBall_infinite_clearance`.

## Source correspondence

- `DiscontinuousClearance_ArxivVersion_Aug15_2022.tex`:
  `prop:CostProperties` (`L422–426`), `prop:DirectPropagation` (`L513`), `thm:PersistentBddry`
  (`L654–666`), `ex:GalagaIntro` (`L840–844`), `Def:WaveEnvelope` (`L964`), `rem:Envelope(c)`
  (`L991`), `Ex 4.11(b)` (`L1223–1228`), `lem:NoWitnessesInStarBall` (`L1311–1314`),
  `Ex 4.14(a)` (`L1502`), `Ex 4.14(c)` (`L1635–1637`).

## Formalization Notes

All eight items below disprove the verbatim un-repaired source claims on genuine carriers under
all stated standing hypotheses.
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
private noncomputable abbrev p3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

/-! ## 1. Shared Constant-Singleton Helpers -/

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
    [NormedSpace ℝ E] [CompleteSpace E] {F : E → Set E} {v₀ : E} (hF : ∀ z, F z = {v₀})
    (x : E) {T : ℝ} (hT : 0 ≤ T) :
    IsUnconstrainedTraj F x (x + T • v₀) T (fun t ↦ x + t • v₀) :=
  IsUnconstrainedTraj.mk hT (by simp) rfl ⟨fun _ ↦ v₀, intervalIntegrable_const,
    fun _ _ ↦ by rw [intervalIntegral.integral_const, sub_zero]; simp,
    Eventually.of_forall fun t ↦ show v₀ ∈ F (x + t • v₀) by rw [hF]; rfl⟩

private lemma const_singleton_traj_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {F : E → Set E} {v₀ : E} (hF : ∀ z, F z = {v₀}) {x y : E} {T : ℝ}
    {π : ℝ → E} (hπ : IsUnconstrainedTraj F x y T π) :
    (∀ t ∈ Set.Icc 0 T, π t = x + t • v₀) ∧ y = x + T • v₀ := by
  obtain ⟨v, _, hrep, hae⟩ := hπ.sol
  have heq : ∀ t ∈ Set.Icc 0 T, π t = x + t • v₀ := fun t ht ↦ by
    have hae_t : v =ᵐ[volume.restrict (Set.Icc 0 t)] fun _ ↦ v₀ :=
      (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae).mono
        fun s hs ↦ by simpa [hF (π s)] using hs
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

private lemma minimalHamiltonian_const_singleton {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {F : E → Set E} {v₀ : E} (hF : ∀ z, F z = {v₀}) (x ξ : E) :
    minimalHamiltonian F x ξ = ⟪v₀, ξ⟫_ℝ := by
  have hFeq : F = fun _ ↦ {v₀} := funext hF
  subst hFeq
  exact le_antisymm
    (minimalHamiltonian_le_inner (standingHypotheses_const_singleton v₀).marchaud ξ rfl)
    ((le_minimalHamiltonian_iff (standingHypotheses_const_singleton v₀).marchaud).mpr
      fun v hv ↦ by simp only [Set.mem_singleton_iff] at hv; rw [hv])

end Helpers

/-! ## 2. Erratum 3 (`prop:CostProperties(d)`, L422–426) -/

section Erratum3

/-- Constant upward velocity multifunction `F₃(x) = {!₂[0, 1]}` on `EuclideanSpace ℝ (Fin 2)`. -/
def err3F (_ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[0, 1]}

theorem err3F_def (x : EuclideanSpace ℝ (Fin 2)) : err3F x = {!₂[0, 1]} := (rfl)

@[simp]
theorem mem_err3F_iff {x v : EuclideanSpace ℝ (Fin 2)} : v ∈ err3F x ↔ v = !₂[0, 1] := Iff.rfl

/-- `StandingHypotheses` holds for `err3F`. -/
theorem err3F_standingHypotheses : StandingHypotheses err3F :=
  standingHypotheses_const_singleton !₂[0, 1]

/-- Closed obstacle `{p : E₂ | p₀ ≤ 0 ∧ 1 ≤ p₁}` blocking the left half-plane above `p₁ = 1`. -/
def err3Obst : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ≤ 0 ∧ 1 ≤ p 1}

theorem err3Obst_def : err3Obst = {p : EuclideanSpace ℝ (Fin 2) | p 0 ≤ 0 ∧ 1 ≤ p 1} := (rfl)

@[simp]
theorem mem_err3Obst_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ err3Obst ↔ p 0 ≤ 0 ∧ 1 ≤ p 1 := Iff.rfl

/-- `err3Obst` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem err3Obst_isClosed : IsClosed err3Obst :=
  (isClosed_le (p2 0).continuous continuous_const).inter
    (isClosed_le continuous_const (p2 1).continuous)

/-- Continuous, uniformly positive, state-only, non-Lipschitz cost `ψ₃(x, v) = 1 + √|x₀|`. -/
noncomputable def err3Psi (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 + Real.sqrt |p.1 0|

theorem err3Psi_def (p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :
    err3Psi p = 1 + Real.sqrt |p.1 0| := (rfl)

@[simp]
theorem err3Psi_apply (x v : EuclideanSpace ℝ (Fin 2)) :
    err3Psi (x, v) = 1 + Real.sqrt |x 0| := (rfl)

/-- `IsStateOnlyRunningCost` holds for `err3Psi`. -/
theorem err3Psi_isStateOnly : IsStateOnlyRunningCost err3Psi :=
  isStateOnlyRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨continuous_const.add (Real.continuous_sqrt.comp ((p2 0).continuous.comp continuous_fst).abs),
      1, zero_lt_one, fun p ↦ by dsimp [err3Psi]; linarith [Real.sqrt_nonneg |p.1 0|]⟩,
    fun _ _ _ ↦ rfl⟩

/-- Erratum 3a (`prop:CostProperties(d)`, L422–426): with closed obstacle `err3Obst`,
`forwardReach` fails even continuity (hence local Lipschitzness) at `0` under unit cost. -/
theorem erratum3_obstacle_hausdorffDist_jump :
    StandingHypotheses err3F ∧ IsClosed err3Obst ∧
      IsStateOnlyRunningCost (fun _ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        (1 : ℝ)) ∧
      ¬ ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
        ∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
          ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
            Metric.hausdorffDist (forwardReach err3F err3Obst (fun _ ↦ 1) x₁ 2)
              (forwardReach err3F err3Obst (fun _ ↦ 1) x₂ 2) ≤ K * dist x₁ x₂ := by
  refine ⟨err3F_standingHypotheses, err3Obst_isClosed, unitCost_isStateOnly E2, ?_⟩
  rintro ⟨δ, hδ, K, hK, hLip⟩
  let r : ℝ := min (δ / 2) (1 / (4 * (K + 1)))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (by positivity)
  have hr_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hKr : K * r < 1 / 2 := by
    have hrK : r ≤ 1 / (4 * (K + 1)) := min_le_right _ _
    have hK1 : (0 : ℝ) < K + 1 := by positivity
    have h1 : K * r ≤ K / (4 * (K + 1)) :=
      (mul_le_mul_of_nonneg_left hrK hK).trans_eq (by ring)
    have h2 : K / (4 * (K + 1)) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (K + 1))]
      linarith
    linarith
  have hmem_0 : (!₂[0, 3 / 2] : E2) ∈ forwardReach err3F err3Obst (fun _ ↦ 1) 0 2 := by
    rw [mem_forwardReach_iff]
    have hu := isUnconstrainedTraj_const_singleton err3F_def 0 (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rw [show (0 : E2) + (3 / 2 : ℝ) • (!₂[0, 1] : E2) = !₂[0, 3 / 2] by
      ext i; fin_cases i <;> simp] at hu
    have hadm : IsAdmissibleTraj err3F err3Obst 0 (!₂[0, 3 / 2]) (3 / 2)
        (fun t ↦ (0 : E2) + t • !₂[0, 1]) := by
      refine IsAdmissibleTraj.mk hu fun t _ ↦ ?_
      have hc : Continuous (fun ε : ℝ ↦ (t • (!₂[0, 1] : E2) + ε • (!₂[1, 0] : E2))) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have htnd : Tendsto (fun ε : ℝ ↦ t • (!₂[0, 1] : E2) + ε • (!₂[1, 0] : E2))
          (𝓝[>] 0) (𝓝 (0 + t • (!₂[0, 1] : E2))) := by
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      refine mem_closure_of_tendsto htnd
        (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
      rw [mem_freeSpace_iff, mem_err3Obst_iff]
      rintro ⟨h0, _⟩
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue,
        Matrix.cons_val_zero, mul_zero, mul_one, zero_add] at h0
      exact not_le_of_gt hε h0
    refine (costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ)) hadm).trans_lt ?_
    rw [trajCost_unitCost]; exact (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr (by norm_num)
  have hmem_r : (!₂[-r, 0] : E2) ∈ forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2 := by
    rw [mem_forwardReach_iff]
    have hfr : (!₂[-r, 0] : E2) ∈ freeSpace err3Obst := by
      rw [mem_freeSpace_iff, mem_err3Obst_iff]; rintro ⟨_, h1⟩; simp at h1; linarith
    refine (costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ))
      (isAdmissibleTraj_refl err3F err3Obst (subset_closure hfr))).trans_lt ?_
    rw [trajCost_unitCost]; exact (ENNReal.ofReal_lt_ofReal_iff two_pos).mpr two_pos
  have hw_bd : ∀ {x₀ w : E2}, w ∈ forwardReach err3F err3Obst (fun _ ↦ 1) x₀ 2 →
      ∃ T ∈ Set.Ico (0 : ℝ) 2, w = x₀ + T • !₂[0, 1] := fun {x₀ w} hw ↦ by
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hw)
    obtain ⟨_, hw_eq⟩ := const_singleton_traj_eq err3F_def hπ.unconstrained
    rw [trajCost_unitCost] at hc
    exact ⟨T, ⟨hπ.unconstrained.nonneg, (ENNReal.ofReal_lt_ofReal_iff two_pos).mp hc⟩, hw_eq⟩
  have hwr_le : ∀ w ∈ forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2, w 1 ≤ 1 := by
    intro w hw
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_forwardReach_iff.mp hw)
    obtain ⟨_, hw_eq⟩ := const_singleton_traj_eq err3F_def hπ.unconstrained
    have hw0 : w 0 = -r := by rw [hw_eq]; simp
    by_contra hgt; push Not at hgt
    let U : Set E2 := {z | z 0 < 0 ∧ 1 < z 1}
    have hU_open : IsOpen U := (isOpen_lt (p2 0).continuous continuous_const).inter
      (isOpen_lt continuous_const (p2 1).continuous)
    have hwU : w ∈ U := ⟨by linarith [hw0], hgt⟩
    obtain ⟨z, hzU, hzfree⟩ := mem_closure_iff_nhds.mp hπ.mem_closure_freeSpace_right
      U (hU_open.mem_nhds hwU)
    exact (mem_freeSpace_iff.mp hzfree) (mem_err3Obst_iff.mpr ⟨hzU.1.le, hzU.2.le⟩)
  have hdist_ge : ∀ w ∈ forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2,
      (1 / 2 : ℝ) ≤ dist (!₂[0, 3 / 2] : E2) w := fun w hw ↦ by
    have hw1 := hwr_le w hw
    have hcoord : |(!₂[0, 3 / 2] : E2) 1 - w 1| ≤ dist (!₂[0, 3 / 2] : E2) w := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le ((!₂[0, 3 / 2] : E2) - w) 1
    exact (by simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith :
      (1 / 2 : ℝ) ≤ (!₂[0, 3 / 2] : E2) 1 - w 1).trans ((le_abs_self _).trans hcoord)
  have hfin : Metric.hausdorffEDist (forwardReach err3F err3Obst (fun _ ↦ 1) 0 2)
      (forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2) ≤ ENNReal.ofReal (r + 4) := by
    have hn1 : ‖(!₂[0, 1] : E2)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
    have h_all : ∀ a ∈ forwardReach err3F err3Obst (fun _ ↦ 1) 0 2,
        ∀ b ∈ forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2,
          edist a b ≤ ENNReal.ofReal (r + 4) := fun a ha b hb ↦ by
      obtain ⟨Ta, hTa, rfl⟩ := hw_bd ha
      obtain ⟨Tb, hTb, rfl⟩ := hw_bd hb
      have h1 : ‖(0 : E2) + Ta • !₂[0, 1]‖ ≤ 2 := by
        rw [zero_add, norm_smul, Real.norm_of_nonneg hTa.1, hn1, mul_one]; exact hTa.2.le
      have h2 : ‖(!₂[-r, 0] : E2) + Tb • !₂[0, 1]‖ ≤ r + 2 := by
        have hnr : ‖(!₂[-r, 0] : E2)‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
        exact (norm_add_le _ _).trans (by
          rw [hnr, norm_smul, Real.norm_of_nonneg hTb.1, hn1, mul_one]; linarith [hTb.2])
      rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
    exact Metric.hausdorffEDist_le_of_mem_edist
      (fun a ha ↦ ⟨!₂[-r, 0], hmem_r, h_all a ha _ hmem_r⟩)
      (fun b hb ↦ ⟨!₂[0, 3 / 2], hmem_0, by rw [edist_comm]; exact h_all _ hmem_0 b hb⟩)
  have hne_top : Metric.hausdorffEDist (forwardReach err3F err3Obst (fun _ ↦ 1) 0 2)
      (forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2) ≠ ⊤ :=
    (hfin.trans_lt ENNReal.ofReal_lt_top).ne
  have hinf_le : ENNReal.ofReal (1 / 2) ≤
      Metric.hausdorffEDist (forwardReach err3F err3Obst (fun _ ↦ 1) 0 2)
        (forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2) := by
    have hinf : ENNReal.ofReal (1 / 2) ≤
        Metric.infEDist (!₂[0, 3 / 2] : E2)
          (forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2) :=
      le_infEDist.mpr fun w hw ↦ by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist_ge w hw)
    exact hinf.trans (Metric.infEDist_le_hausdorffEDist_of_mem hmem_0)
  have hhd_ge : (1 / 2 : ℝ) ≤
      Metric.hausdorffDist (forwardReach err3F err3Obst (fun _ ↦ 1) 0 2)
        (forwardReach err3F err3Obst (fun _ ↦ 1) (!₂[-r, 0]) 2) :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hinf_le
  have hx1_b : (0 : E2) ∈ Metric.ball (0 : E2) δ := Metric.mem_ball_self hδ
  have hx2_b : (!₂[-r, 0] : E2) ∈ Metric.ball (0 : E2) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]).trans_lt hr_δ
  have hdist_r : dist (0 : E2) (!₂[-r, 0]) = r := by
    rw [dist_zero_left]
    exact (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  have hLip0 := hLip 0 hx1_b (!₂[-r, 0]) hx2_b
  rw [hdist_r] at hLip0
  linarith

/-- Erratum 3b (`prop:CostProperties(d)`, L422–426): even with `Xobst = ∅` and
`IsStateOnlyRunningCost err3Psi`, without local Lipschitzness of `ψ` `forwardReachUnconstrained`
fails local Lipschitzness near `0`. -/
theorem erratum3_nonLipschitz_cost_counterexample :
    StandingHypotheses err3F ∧ IsStateOnlyRunningCost err3Psi ∧
      ¬ ∃ δ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
        ∀ x₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
          ∀ x₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) δ,
            Metric.hausdorffDist (forwardReachUnconstrained err3F err3Psi x₁ 1)
              (forwardReachUnconstrained err3F err3Psi x₂ 1) ≤ K * dist x₁ x₂ := by
  refine ⟨err3F_standingHypotheses, err3Psi_isStateOnly, ?_⟩
  have hcost_const : ∀ (a T : ℝ) (π : ℝ → E2),
      IsUnconstrainedTraj err3F (!₂[a, 0]) (!₂[a, T]) T π →
      trajCost err3Psi T π = (1 + Real.sqrt |a|) * T := fun a T π hπ ↦ by
    obtain ⟨hπ_eq, _⟩ := const_singleton_traj_eq err3F_def hπ
    have hv_int : IntervalIntegrable (fun _ : ℝ ↦ (!₂[0, 1] : E2)) volume 0 T :=
      intervalIntegrable_const
    have hrep : ∀ t ∈ Set.Icc 0 T, π t = π 0 + ∫ s in (0 : ℝ)..t, (!₂[0, 1] : E2) :=
      fun t ht ↦ by rw [hπ_eq t ht, hπ.start_eq, intervalIntegral.integral_const, sub_zero]
    have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), (!₂[0, 1] : E2) ∈ err3F (π t) :=
      Eventually.of_forall fun _ ↦ mem_err3F_iff.mpr rfl
    rw [trajCost_eq_integral_vel hπ.nonneg hv_int hrep hae]
    have hcon : ∫ t in (0 : ℝ)..T, err3Psi (π t, !₂[0, 1]) =
        ∫ _ in (0 : ℝ)..T, (1 + Real.sqrt |a|) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [uIcc_of_le hπ.nonneg] at ht
      simp [err3Psi_apply, hπ_eq t ht]
    rw [hcon, intervalIntegral.integral_const, sub_zero, smul_eq_mul]; ring
  rintro ⟨δ, hδ, K, hK, hLip⟩
  let r : ℝ := min (δ / 2) (min 1 (1 / (16 * (K + 1) ^ 2)))
  have hr_pos : 0 < r := lt_min (half_pos hδ) (lt_min zero_lt_one (by positivity))
  have hr_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_1 : r ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hsqrt_le_1 : Real.sqrt r ≤ 1 := (Real.sqrt_le_sqrt hr_1).trans_eq Real.sqrt_one
  have hsqrt_K : Real.sqrt r ≤ 1 / (4 * (K + 1)) := by
    have h1 : r ≤ (1 / (4 * (K + 1))) ^ 2 :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_eq (by field_simp; ring)
    exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq (by positivity))
  have hK_lt : K * r < (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) := by
    have hK_sq : K * Real.sqrt r < 3 / 8 := by
      have hK1 : K * Real.sqrt r ≤ K / (4 * (K + 1)) :=
        (mul_le_mul_of_nonneg_left hsqrt_K hK).trans_eq (by ring)
      have hK2 : K / (4 * (K + 1)) < 1 / 4 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (K + 1))]; linarith
      linarith
    have hden_le : 1 + Real.sqrt r ≤ 2 := by linarith
    have hfrac : (3 / 8) * Real.sqrt r ≤ (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < 1 + Real.sqrt r)]
      nlinarith [Real.sqrt_nonneg r]
    have hmul : K * r = (K * Real.sqrt r) * Real.sqrt r := by
      rw [mul_assoc, Real.mul_self_sqrt hr_pos.le]
    have hsr_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr hr_pos
    nlinarith
  let T₀ : ℝ := 1 - Real.sqrt r / (4 * (1 + Real.sqrt r))
  have hT₀_pos : 0 < T₀ := by
    have h1 : Real.sqrt r / (4 * (1 + Real.sqrt r)) < 1 / 4 := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 4 * (1 + Real.sqrt r))]
      linarith [Real.sqrt_nonneg r]
    dsimp [T₀]; linarith
  have hT₀_lt : T₀ < 1 := by
    have h1 : 0 < Real.sqrt r / (4 * (1 + Real.sqrt r)) := by positivity
    dsimp [T₀]; linarith
  have h00 : (0 : E2) = !₂[0, 0] := by ext i; fin_cases i <;> simp
  have hmem_0 : (!₂[0, T₀] : E2) ∈ forwardReachUnconstrained err3F err3Psi 0 1 := by
    rw [mem_forwardReachUnconstrained_iff, costDistUnconstrained_def]
    have hu := isUnconstrainedTraj_const_singleton err3F_def (0 : E2) hT₀_pos.le
    rw [show (0 : E2) + T₀ • (!₂[0, 1] : E2) = !₂[0, T₀] by ext i; fin_cases i <;> simp] at hu
    have hcost : trajCost err3Psi T₀ (fun t ↦ (0 : E2) + t • !₂[0, 1]) = T₀ := by
      have h := hcost_const 0 T₀ (fun t ↦ !₂[0, 0] + t • !₂[0, 1]) (h00 ▸ hu)
      rw [← h00] at h
      simpa using h
    have hadm : IsAdmissibleTraj err3F ∅ 0 (!₂[0, T₀]) T₀ (fun t ↦ (0 : E2) + t • !₂[0, 1]) :=
      IsAdmissibleTraj.mk hu fun _ _ ↦ by simp [freeSpace_def]
    refine (costDist_le_of_isAdmissibleTraj (ψ := err3Psi) hadm).trans_lt ?_
    rw [hcost]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hT₀_lt
  have hmem_r : (!₂[r, 0] : E2) ∈ forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1 := by
    rw [mem_forwardReachUnconstrained_iff, costDistUnconstrained_def]
    have hadm : IsAdmissibleTraj err3F ∅ (!₂[r, 0]) (!₂[r, 0]) 0 (fun _ ↦ (!₂[r, 0] : E2)) :=
      IsAdmissibleTraj.mk (isUnconstrainedTraj_refl err3F (!₂[r, 0])) fun _ _ ↦ by
        simp [freeSpace_def]
    refine (costDist_le_of_isAdmissibleTraj (ψ := err3Psi) hadm).trans_lt ?_
    rw [trajCost_zero]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr zero_lt_one
  have hw_bd : ∀ (a : ℝ) {w : E2}, w ∈ forwardReachUnconstrained err3F err3Psi (!₂[a, 0]) 1 →
      ∃ T ∈ Set.Ico (0 : ℝ) (1 / (1 + Real.sqrt |a|)), w = !₂[a, T] := fun a {w} hw ↦ by
    rw [mem_forwardReachUnconstrained_iff, costDistUnconstrained_def] at hw
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt hw
    obtain ⟨_, hw_eq⟩ := const_singleton_traj_eq err3F_def hπ.unconstrained
    have hw_vec : w = !₂[a, T] := by rw [hw_eq]; ext i; fin_cases i <;> simp
    have hu : IsUnconstrainedTraj err3F (!₂[a, 0]) (!₂[a, T]) T π := hw_vec ▸ hπ.unconstrained
    rw [hcost_const a T π hu] at hc
    have hlt := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hc
    refine ⟨T, ⟨hπ.unconstrained.nonneg, (lt_div_iff₀ (by positivity)).mpr (by linarith)⟩, hw_vec⟩
  have hfin : Metric.hausdorffEDist (forwardReachUnconstrained err3F err3Psi 0 1)
      (forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1) ≤ ENNReal.ofReal (r + 2) := by
    have h_all : ∀ a ∈ forwardReachUnconstrained err3F err3Psi 0 1,
        ∀ b ∈ forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1,
          edist a b ≤ ENNReal.ofReal (r + 2) := fun a ha b hb ↦ by
      obtain ⟨Ta, hTa, rfl⟩ := hw_bd 0 (h00 ▸ ha)
      obtain ⟨Tb, hTb, rfl⟩ := hw_bd r hb
      have hTa1 : Ta < 1 := hTa.2.trans_le (by simp)
      have hTb1 : Tb < 1 := hTb.2.trans_le
        (div_le_one_of_le₀ (by linarith [Real.sqrt_nonneg |r|]) (by positivity))
      have h1 : ‖(!₂[0, Ta] : E2)‖ ≤ 1 := by
        have hsq : ‖(!₂[0, Ta] : E2)‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
            Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
          nlinarith [hTa.1, hTa1]
        exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
      have h2 : ‖(!₂[r, Tb] : E2)‖ ≤ r + 1 := by
        have hvec : (!₂[r, Tb] : E2) = (!₂[r, 0] : E2) + (!₂[0, Tb] : E2) := by
          ext i; fin_cases i <;> simp
        have hr_norm : ‖(!₂[r, 0] : E2)‖ = r := (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
        have hTb_norm : ‖(!₂[0, Tb] : E2)‖ ≤ 1 := by
          have hsq : ‖(!₂[0, Tb] : E2)‖ ^ 2 ≤ 1 ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Real.norm_eq_abs, sq_abs, Fin.isValue, Matrix.cons_val_zero,
              Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
              zero_add]
            nlinarith [hTb.1, hTb1]
          exact le_of_pow_le_pow_left₀ two_ne_zero zero_le_one hsq
        rw [hvec]; exact (norm_add_le _ _).trans (by linarith)
      rw [edist_dist, dist_eq_norm]
      exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans (by linarith))
    exact Metric.hausdorffEDist_le_of_mem_edist
      (fun a ha ↦ ⟨!₂[r, 0], hmem_r, h_all a ha _ hmem_r⟩)
      (fun b hb ↦ ⟨!₂[0, T₀], hmem_0, by rw [edist_comm]; exact h_all _ hmem_0 b hb⟩)
  have hne_top : Metric.hausdorffEDist (forwardReachUnconstrained err3F err3Psi 0 1)
      (forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1) ≠ ⊤ :=
    (hfin.trans_lt ENNReal.ofReal_lt_top).ne
  have hdist_ge : ∀ w ∈ forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1,
      (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) ≤ dist (!₂[0, T₀] : E2) w := fun w hw ↦ by
    obtain ⟨Tb, hTb, rfl⟩ := hw_bd r hw
    rw [abs_of_pos hr_pos] at hTb
    have hgap : (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) ≤ T₀ - Tb := by
      dsimp [T₀]
      have hsub : 1 - Real.sqrt r / (4 * (1 + Real.sqrt r)) - 1 / (1 + Real.sqrt r) =
          (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) := by
        have hden : (1 + Real.sqrt r) ≠ 0 := by positivity
        field_simp [hden]; ring
      linarith [hTb.2]
    have hcoord :
        |(!₂[0, T₀] : E2) 1 - (!₂[r, Tb] : E2) 1| ≤ dist (!₂[0, T₀] : E2) (!₂[r, Tb]) := by
      simpa [dist_eq_norm, Real.norm_eq_abs] using
        PiLp.norm_apply_le ((!₂[0, T₀] : E2) - !₂[r, Tb]) 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at hcoord
    exact hgap.trans ((le_abs_self _).trans hcoord)
  have hinf_le : ENNReal.ofReal ((3 / 4) * Real.sqrt r / (1 + Real.sqrt r)) ≤
      Metric.hausdorffEDist (forwardReachUnconstrained err3F err3Psi 0 1)
        (forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1) := by
    have hinf : ENNReal.ofReal ((3 / 4) * Real.sqrt r / (1 + Real.sqrt r)) ≤
        Metric.infEDist (!₂[0, T₀] : E2)
          (forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1) :=
      le_infEDist.mpr fun w hw ↦ by
        rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (hdist_ge w hw)
    exact hinf.trans (Metric.infEDist_le_hausdorffEDist_of_mem hmem_0)
  have hhd_ge : (3 / 4) * Real.sqrt r / (1 + Real.sqrt r) ≤
      Metric.hausdorffDist (forwardReachUnconstrained err3F err3Psi 0 1)
        (forwardReachUnconstrained err3F err3Psi (!₂[r, 0]) 1) :=
    (ENNReal.ofReal_le_iff_le_toReal hne_top).mp hinf_le
  have hx1_b : (0 : E2) ∈ Metric.ball (0 : E2) δ := Metric.mem_ball_self hδ
  have hx2_b : (!₂[r, 0] : E2) ∈ Metric.ball (0 : E2) δ := by
    rw [Metric.mem_ball, dist_zero_right]
    exact ((sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]).trans_lt hr_δ
  have hdist_r : dist (0 : E2) (!₂[r, 0]) = r := by
    rw [dist_zero_left]
    exact (sq_eq_sq₀ (norm_nonneg _) hr_pos.le).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [sq_abs]
  have hLip0 := hLip 0 hx1_b (!₂[r, 0]) hx2_b
  rw [hdist_r] at hLip0
  linarith

end Erratum3

/-! ## 3. Erratum 4 (`prop:DirectPropagation`, L513) -/

section Erratum4

/-- Constant diagonal velocity `F₄(x) = {!₂[1, 1]}` on `EuclideanSpace ℝ (Fin 2)`. -/
def err4F (_ : EuclideanSpace ℝ (Fin 2)) : Set (EuclideanSpace ℝ (Fin 2)) := {!₂[1, 1]}

theorem err4F_def (x : EuclideanSpace ℝ (Fin 2)) : err4F x = {!₂[1, 1]} := (rfl)

@[simp]
theorem mem_err4F_iff {x v : EuclideanSpace ℝ (Fin 2)} : v ∈ err4F x ↔ v = !₂[1, 1] := Iff.rfl

/-- `StandingHypotheses` holds for `err4F`. -/
theorem err4F_standingHypotheses : StandingHypotheses err4F :=
  standingHypotheses_const_singleton !₂[1, 1]

/-- Erratum 4 (`prop:DirectPropagation`, L513): on `E₂` with `x = 0`, `ξ = !₂[1, 0]`, `r★ = 1`,
and constant control `err4F z = {!₂[1, 1]}`, `h_F(0, x★ - 0) / r★ = 1`, yet along the unique
trajectory `π(t) = !₂[t, t]` we have `-1 < deriv (‖x★ - π ·‖) s` for every `s ∈ (0, 1/2)`,
disproving the verbatim `-h_F / r★` bound on `[0, t★]` for every `t★ > 0`. -/
theorem erratum4_directPropagation_counterexample :
    StandingHypotheses err4F ∧
      0 < minimalHamiltonian err4F 0 (!₂[1, 0]) ∧
      ∀ tStar > (0 : ℝ), ∃ y π, IsUnconstrainedTraj err4F 0 y (max tStar 1) π ∧
        ¬ (∀ᵐ s ∂(volume.restrict (Set.Icc 0 tStar)),
            HasDerivAt (fun u ↦ ‖(0 + ((1 : ℝ) / ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖) •
              !₂[1, 0]) - π u‖)
              (deriv (fun u ↦ ‖(0 + ((1 : ℝ) / ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖) •
                !₂[1, 0]) - π u‖) s) s ∧
            deriv (fun u ↦ ‖(0 + ((1 : ℝ) / ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖) •
              !₂[1, 0]) - π u‖) s ≤
              -minimalHamiltonian err4F 0
                ((0 + ((1 : ℝ) / ‖(!₂[1, 0] : EuclideanSpace ℝ (Fin 2))‖) •
                  !₂[1, 0]) - 0) / 1) := by
  have hn10 : ‖(!₂[1, 0] : E2)‖ = 1 := (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp
  have hxStar : (0 : E2) + ((1 : ℝ) / ‖(!₂[1, 0] : E2)‖) • !₂[1, 0] = !₂[1, 0] := by
    rw [hn10, div_one, one_smul, zero_add]
  have hham : minimalHamiltonian err4F 0 (!₂[1, 0]) = 1 := by
    rw [minimalHamiltonian_const_singleton err4F_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_two]
    simp
  refine ⟨err4F_standingHypotheses, by linarith [hham], fun tStar htStar ↦ ?_⟩
  let T := max tStar 1
  let π : ℝ → E2 := fun t ↦ !₂[t, t]
  have htraj : IsUnconstrainedTraj err4F 0 (!₂[T, T]) T π := by
    have hu := isUnconstrainedTraj_const_singleton err4F_def 0 (by positivity : 0 ≤ T)
    rw [show (0 : E2) + T • (!₂[1, 1] : E2) = !₂[T, T] by ext i; fin_cases i <;> simp,
      show (fun t : ℝ ↦ (0 : E2) + t • (!₂[1, 1] : E2)) = π by
        funext t; ext i; fin_cases i <;> simp [π]] at hu
    exact hu
  refine ⟨!₂[T, T], π, htraj, fun hae ↦ ?_⟩
  rw [hxStar, sub_zero, hham] at hae
  let b := min tStar (1 / 2)
  have hb : 0 < b := lt_min htStar (by norm_num)
  have hsub : Set.Ioo 0 b ⊆ Set.Icc 0 tStar := fun s hs ↦
    ⟨hs.1.le, hs.2.le.trans (min_le_left _ _)⟩
  have hbad : ∀ s ∈ Set.Ioo 0 b,
      -1 < deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s := fun s hs ↦ by
    have hfun : (fun u : ℝ ↦ ‖(!₂[1, 0] : E2) - π u‖) =
        fun u ↦ Real.sqrt (1 - 2 * u + 2 * u ^ 2) := by
      funext u
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [π, Real.norm_eq_abs, sq_abs]
      congr 1; ring
    have hpos_q : 0 < 1 - 2 * s + 2 * s ^ 2 := by
      have h1 : 1 - 2 * s + 2 * s ^ 2 = (1 - s) ^ 2 + s ^ 2 := by ring
      nlinarith [hs.1]
    have hq_sq : (fun u : ℝ ↦ 1 - 2 * u + 2 * u ^ 2) = fun u ↦ (1 - u) ^ 2 + u ^ 2 := by
      funext u; ring
    have hd_1u : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) s := by
      simpa using (hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_id s)
    have hd_q : HasDerivAt (fun u : ℝ ↦ 1 - 2 * u + 2 * u ^ 2) (-2 + 4 * s) s := by
      rw [hq_sq]
      exact ((hd_1u.pow 2).fun_add ((hasDerivAt_id s).pow 2)).congr_deriv (by simp [id_eq]; ring)
    have hd_s : HasDerivAt (fun u ↦ Real.sqrt (1 - 2 * u + 2 * u ^ 2))
        ((-2 + 4 * s) / (2 * Real.sqrt (1 - 2 * s + 2 * s ^ 2))) s :=
      hd_q.sqrt hpos_q.ne'
    have hderiv_eq : deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s =
        (2 * s - 1) / Real.sqrt (1 - 2 * s + 2 * s ^ 2) := by
      rw [hfun, hd_s.deriv]; ring
    rw [hderiv_eq]
    have hs_lt : s < 1 / 2 := hs.2.trans_le (min_le_right _ _)
    have hsq_lt : (1 - 2 * s) ^ 2 < 1 - 2 * s + 2 * s ^ 2 := by
      have h1 : (1 - 2 * s + 2 * s ^ 2) - (1 - 2 * s) ^ 2 = 2 * s * (1 - s) := by ring
      nlinarith [hs.1, hs_lt]
    have hnn : 0 ≤ 1 - 2 * s := by linarith [hs_lt]
    have hsqrt_gt : 1 - 2 * s < Real.sqrt (1 - 2 * s + 2 * s ^ 2) :=
      lt_of_eq_of_lt (Real.sqrt_sq hnn).symm (Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt)
    have hden_pos : 0 < Real.sqrt (1 - 2 * s + 2 * s ^ 2) := Real.sqrt_pos.mpr hpos_q
    rw [lt_div_iff₀ hden_pos]; linarith
  have hae_sub := ae_restrict_of_ae_restrict_of_subset hsub hae
  have hvol0 : volume (Set.Ioo 0 b) = 0 := by
    have h1 : volume.restrict (Set.Ioo 0 b) (Set.Ioo 0 b) ≤
        volume.restrict (Set.Ioo 0 b) {s | ¬ (deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s ≤
          -(1 : ℝ) / 1)} :=
      measure_mono fun s hs _ ↦ by linarith [hbad s hs]
    have h2 : volume.restrict (Set.Ioo 0 b)
        {s | ¬ (HasDerivAt (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖)
            (deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s) s ∧
          deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s ≤ -(1 : ℝ) / 1)} = 0 :=
      ae_iff.mp hae_sub
    have h3 : {s : ℝ | ¬ (deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s ≤ -(1 : ℝ) / 1)} ⊆
        {s | ¬ (HasDerivAt (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖)
            (deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s) s ∧
          deriv (fun u ↦ ‖(!₂[1, 0] : E2) - π u‖) s ≤ -(1 : ℝ) / 1)} :=
      fun s hs ⟨_, hle⟩ ↦ hs hle
    rw [Measure.restrict_apply_self] at h1
    exact le_antisymm (h1.trans ((measure_mono h3).trans h2.le)) bot_le
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at hvol0
  exact hb.not_ge hvol0

end Erratum4

/-! ## 4. Erratum 5 (`thm:PersistentBddry` L654–666 & `Ex 4.14(a)` L1502–1519) -/

section Erratum5

/-- Erratum 5a (`thm:PersistentBddry`, L654–666): in dimension `1` (`EuclideanSpace ℝ (Fin 1)`),
every hypothesis of `thm:PersistentBddry` holds for `(err1F, ∅, 1, 0, !₂[1])`, yet for every `r > 0`
and `ρ > 0` and every `μ ∈ (0, ρ)`, the intersection of reverse-reach frontiers in `ball 0 r`
contains no point other than `0`. -/
theorem erratum5_persistentBoundary_counterexample :
    StandingHypotheses err1F ∧ IsClosed (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsStateOnlyRunningCost (fun _ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 : ℝ)) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ freeSpace (∅ : Set (EuclideanSpace ℝ (Fin 1))) ∧
      0 < minimalHamiltonian err1F 0 (!₂[1]) ∧
      ∀ r > (0 : ℝ), ∀ ρ > (0 : ℝ), ∀ μ ∈ Set.Ioo (0 : ℝ) ρ,
        ((frontier (reverseReach err1F ∅ (fun _ ↦ 1) 0 ρ) ∩
          frontier (reverseReach err1F ∅ (fun _ ↦ 1) 0 μ) ∩ Metric.ball 0 r) \ {0}) = ∅ := by
  have hrev_eq : ∀ {α : ℝ}, 0 < α →
      reverseReach err1F ∅ (fun _ ↦ 1) 0 α = {p : E1 | p 0 ∈ Set.Ioc (-α) 0} := by
    intro α hα; ext p; rw [mem_reverseReach_iff]
    constructor
    · intro hlt
      obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt hlt
      obtain ⟨_, h0⟩ := const_singleton_traj_eq err1F_def hπ.unconstrained
      rw [trajCost_unitCost] at hc
      have hT_lt : T < α := (ENNReal.ofReal_lt_ofReal_iff hα).mp hc
      have hp0 : p 0 = -T := by
        have h := congrArg (p1 0) h0
        simp only [p1, PiLp.proj_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, mul_one] at h
        linarith
      rw [Set.mem_ofPred_eq, hp0]; exact ⟨by linarith, by linarith [hπ.unconstrained.nonneg]⟩
    · rintro ⟨hgt, hle⟩
      have hu := isUnconstrainedTraj_const_singleton err1F_def p (by linarith : 0 ≤ -p 0)
      rw [show p + (-p 0) • (!₂[1] : E1) = 0 by ext i; fin_cases i; simp] at hu
      have hadm : IsAdmissibleTraj err1F ∅ p 0 (-p 0) (fun t ↦ p + t • !₂[1]) :=
        IsAdmissibleTraj.mk hu fun _ _ ↦ by simp [freeSpace_def]
      refine (costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ)) hadm).trans_lt ?_
      rw [trajCost_unitCost]; exact (ENNReal.ofReal_lt_ofReal_iff hα).mpr (by linarith)
  have hfr_sub : ∀ {α : ℝ}, 0 < α →
      frontier (reverseReach err1F ∅ (fun _ ↦ 1) 0 α) ⊆ {0, !₂[-α]} := by
    intro α hα p hp
    rw [hrev_eq hα] at hp
    have hnot_int : p 0 ∉ Set.Ioo (-α) 0 := fun hmem ↦ by
      have hopen : IsOpen {z : E1 | z 0 ∈ Set.Ioo (-α) 0} :=
        isOpen_Ioo.preimage (p1 0).continuous
      have hsub : {z : E1 | z 0 ∈ Set.Ioo (-α) 0} ⊆ {z : E1 | z 0 ∈ Set.Ioc (-α) 0} :=
        fun _ hz ↦ ⟨hz.1, hz.2.le⟩
      exact hp.2 (interior_mono hsub (hopen.interior_eq.symm ▸ hmem))
    have hle_ge : -α ≤ p 0 ∧ p 0 ≤ 0 := by
      constructor <;> by_contra hbad
      · push Not at hbad
        obtain ⟨q, hq_lt, hq_mem⟩ := mem_closure_iff_nhds.mp hp.1 _
          ((isOpen_lt (p1 0).continuous continuous_const).mem_nhds hbad)
        exact hq_mem.1.not_gt hq_lt
      · push Not at hbad
        obtain ⟨q, hq_gt, hq_mem⟩ := mem_closure_iff_nhds.mp hp.1 _
          ((isOpen_lt continuous_const (p1 0).continuous).mem_nhds hbad)
        exact hq_mem.2.not_gt hq_gt
    rcases eq_or_lt_of_le hle_ge.1 with h1 | h1
    · right; ext i; fin_cases i; exact h1.symm
    · rcases eq_or_lt_of_le hle_ge.2 with h2 | h2
      · left; ext i; fin_cases i; exact h2
      · exact (hnot_int ⟨h1, h2⟩).elim
  have hham : 0 < minimalHamiltonian err1F 0 (!₂[1]) := by
    rw [minimalHamiltonian_const_singleton err1F_def, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, Fin.sum_univ_one]
    norm_num
  refine ⟨err1F_standingHypotheses, isClosed_empty, unitCost_isStateOnly E1,
    by simp [freeSpace_def], hham, fun r _ ρ hρ μ hμ ↦ ?_⟩
  ext p
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  rintro ⟨⟨hp_rho, hp_mu⟩, _⟩ hne
  rcases hfr_sub hρ hp_rho with rfl | rfl
  · exact hne rfl
  · rcases hfr_sub hμ.1 hp_mu with h0 | heq
    · exact hne h0
    · have h0 := congrArg (p1 0) heq
      simp only [p1, PiLp.proj_apply, Matrix.cons_val_zero] at h0
      linarith [hμ.2]

/-- Erratum 5b (`Ex 4.14(a)`, L1502–1519): in `EuclideanSpace ℝ (Fin 1)`, `y₀ = 0` is an isolated
obstacle point of `Xobst = {0}` with `(err1F, 1)`, yet `waveEnvelope err1F {0} 1 = ∅` and `0` is
not an envelope generator. -/
theorem erratum5_isolated_1d_not_isEnvelopeGenerator :
    StandingHypotheses err1F ∧ IsClosed ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      IsStateOnlyRunningCost (fun _ : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        (1 : ℝ)) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈ frontier ({0} : Set (EuclideanSpace ℝ (Fin 1))) ∧
      ¬ IsEnvelopeGenerator err1F ({0} : Set (EuclideanSpace ℝ (Fin 1))) (fun _ ↦ 1) 0 := by
  have hfr0 : (0 : E1) ∈ frontier ({0} : Set E1) := by
    rw [frontier_eq_closure_inter_closure, isClosed_singleton.closure_eq]
    refine ⟨rfl, ?_⟩
    have hc : Continuous (fun t : ℝ ↦ t • (!₂[1] : E1)) := continuous_id.smul continuous_const
    have ht : Tendsto (fun t : ℝ ↦ t • (!₂[1] : E1)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht_pos h0 ↦
      by
        rw [Set.mem_singleton_iff] at h0
        have := congrArg (p1 0) h0; simp at this; linarith [Set.mem_Ioi.mp ht_pos])
  have hclr_neg : ∀ z : E1, z 0 < 0 →
      clearance err1F ({0} : Set E1) (fun _ ↦ 1) z = ENNReal.ofReal (-z 0) := fun z hz ↦ by
    refine le_antisymm ?_ ?_
    · have hu := isUnconstrainedTraj_const_singleton err1F_def z (by linarith : 0 ≤ -z 0)
      rw [show z + (-z 0) • (!₂[1] : E1) = 0 by ext i; fin_cases i; simp] at hu
      have hadm : IsAdmissibleTraj err1F ({0} : Set E1) z 0 (-z 0)
          (fun t ↦ z + t • (!₂[1] : E1)) :=
        IsAdmissibleTraj.mk hu fun t _ ↦ by
          by_cases h0 : z + t • (!₂[1] : E1) = 0
          · rw [h0, freeSpace_def]
            have hf := hfr0; rw [frontier_eq_closure_inter_closure] at hf; exact hf.2
          · exact subset_closure (by simpa [freeSpace_def] using h0)
      rw [clearance_def]
      refine (iInf_le _ ⟨0, rfl⟩).trans ?_
      simpa [trajCost_unitCost] using costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ)) hadm
    · rw [clearance_def]
      refine le_iInf fun ⟨y, hy⟩ ↦ ?_
      rw [Set.mem_singleton_iff] at hy; subst hy
      rw [costDist_def]
      refine le_sInf ?_; rintro _ ⟨T, π, hπ, rfl⟩
      obtain ⟨_, h0⟩ := const_singleton_traj_eq err1F_def hπ.unconstrained
      have hT_eq : T = -z 0 := by
        have h := congrArg (p1 0) h0
        simp only [p1, PiLp.proj_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, mul_one] at h
        linarith
      rw [trajCost_unitCost, hT_eq]
  have hno_env : ∀ x : E1, x ∉ waveEnvelope err1F ({0} : Set E1) (fun _ ↦ 1) := by
    intro x hx
    obtain ⟨hx_free, _⟩ := mem_waveEnvelope_iff.mp hx
    have hx_ne : x 0 ≠ 0 := fun h0 ↦
      (mem_freeSpace_iff.mp hx_free) (by ext i; fin_cases i; exact h0)
    rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
    · have hU : {z : E1 | z 0 < 0} ∈ 𝓝 x :=
        (isOpen_lt (p1 0).continuous continuous_const).mem_nhds hx_neg
      have hcont : ContinuousAt (clearance err1F ({0} : Set E1) (fun _ ↦ 1)) x :=
        ((ENNReal.continuous_ofReal.comp (p1 0).continuous.neg).continuousAt).congr
          (Filter.eventually_of_mem hU fun z hz ↦ (hclr_neg z hz).symm)
      exact (not_continuousAt_clearance_iff_mem_waveEnvelope err1F_standingHypotheses
        isClosed_singleton (unitCost_isStateOnly E1).hasConvexVelRunningCost hx_free).mpr hx
        hcont
    · have htop : clearance err1F ({0} : Set E1) (fun _ ↦ 1) x = ⊤ := by
        rw [clearance_def, iInf_eq_top]
        intro ⟨y, hy⟩; rw [Set.mem_singleton_iff] at hy; subst hy
        rw [costDist_def, sInf_eq_top]
        rintro _ ⟨T, π, hπ, rfl⟩
        obtain ⟨_, h0⟩ := const_singleton_traj_eq err1F_def hπ.unconstrained
        have h := congrArg (p1 0) h0
        simp only [p1, PiLp.proj_apply, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val_zero, mul_one] at h
        linarith [hπ.unconstrained.nonneg]
      obtain ⟨_, hlt⟩ := mem_waveEnvelope_iff.mp hx
      rw [rhoMin_of_clearance_eq_top htop, rhoMax_of_clearance_eq_top htop] at hlt
      exact lt_irrefl _ hlt
  refine ⟨err1F_standingHypotheses, isClosed_singleton, unitCost_isStateOnly E1, hfr0, ?_⟩
  intro hgen
  obtain ⟨_, x_seq, hx_env, _, _⟩ := isEnvelopeGenerator_iff.mp hgen
  exact hno_env (x_seq 0) (hx_env 0)

end Erratum5

/-! ## 5. Erratum 6 (`ex:GalagaIntro` Slanted Wall, L840–844) -/

section Erratum6

/-- Erratum 6 (`ex:GalagaIntro` Slanted Wall, L840–844): at the paper's original point
`z = (-1/2, 2)`, `clr(z) = 3 ≠ 5` and `d_c((-1/2, -1), z) = 3`, so `eqn:NotLipschitz` fails at
`z = (-1/2, 2)` (repaired in `IntrinsicClearance` at `z' = (1/2, 2)`). -/
theorem erratum6_galagaSloped_clearance_z :
    (!₂[-1 / 2, 2] : EuclideanSpace ℝ (Fin 2)) ∈ galagaSlopedFree ∧
      clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, 2]) = 3 ∧
      clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, 2]) ≠ 5 ∧
      costDist galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, -1]) (!₂[-1 / 2, 2]) = 3 ∧
      ¬ (costDist galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, -1]) (!₂[-1 / 2, 2]) <
        clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, 2]) -
          clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, -1])) := by
  have hz_free : (!₂[-1 / 2, 2] : E2) ∈ galagaSlopedFree := by
    rw [mem_galagaSlopedFree_iff]; norm_num
  have hclr_z : clearance galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, 2]) = 3 := by
    rw [galagaSloped_clearance_eq hz_free]
    norm_num [show max ((-1 / 2 : ℝ) + 1) (2 * (-1 / 2) + 2 + 2) = 3 by norm_num]
  have hdc_xz : costDist galagaF galagaSlopedObst galagaPsi (!₂[-1 / 2, -1]) (!₂[-1 / 2, 2]) =
      3 := by
    refine le_antisymm ?_ ?_
    · have hu := galaga_isUnconstrainedTraj_affine (!₂[-1 / 2, -1] : E2) (u₀ := 0) (T := 3)
        ⟨by norm_num, by norm_num⟩ (by norm_num)
      rw [show (!₂[-1 / 2, -1] : E2) + (3 : ℝ) • (!₂[0, 1] : E2) = !₂[-1 / 2, 2] by
        ext i; fin_cases i <;> simp; norm_num] at hu
      have hadm : IsAdmissibleTraj galagaF galagaSlopedObst (!₂[-1 / 2, -1]) (!₂[-1 / 2, 2]) 3
          (fun t ↦ (!₂[-1 / 2, -1] : E2) + t • !₂[0, 1]) :=
        IsAdmissibleTraj.mk hu fun t ht ↦ by
          rw [freeSpace_galagaSlopedObst]; refine subset_closure ?_
          rw [mem_galagaSlopedFree_iff]
          rcases le_or_gt (-1 + t) 0 with hle | hgt
          · left; exact ⟨by simp; norm_num, by simp [hle]⟩
          · right; exact ⟨by simp; linarith [ht.1], by simp [hgt]⟩
      have hcd := costDist_le_of_isAdmissibleTraj (ψ := galagaPsi) hadm
      rw [trajCost_galagaPsi, ENNReal.ofReal_ofNat] at hcd
      exact hcd
    · have hge := galaga_costDist_ge galagaSlopedObst (!₂[-1 / 2, -1]) (!₂[-1 / 2, 2])
      rw [show (!₂[-1 / 2, 2] : E2) 1 - (!₂[-1 / 2, -1] : E2) 1 = 3 by simp; norm_num,
        ENNReal.ofReal_ofNat] at hge
      exact hge
  refine ⟨hz_free, hclr_z, by rw [hclr_z]; norm_num, hdc_xz, ?_⟩
  rw [hdc_xz, hclr_z, galagaSloped_clearance_x]
  intro hlt
  have h3 : (3 : ℝ≥0∞) = ENNReal.ofReal 3 := (ENNReal.ofReal_ofNat (n := 3)).symm
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [h3, hhalf, ← ENNReal.ofReal_sub _ (by norm_num),
    ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hlt
  linarith

end Erratum6

/-! ## 6. Erratum 7 (`Def:WaveEnvelope` L964 & `rem:Envelope(c)` L991) -/

section Erratum7

/-- Velocity multifunction for Erratum 7 (`err7F = err1F` on `E₁`). -/
def err7F : EuclideanSpace ℝ (Fin 1) → Set (EuclideanSpace ℝ (Fin 1)) := err1F

theorem err7F_def : err7F = err1F := (rfl)

/-- Half-line obstacle `{p : E₁ | p₀ ≤ 0}` for Erratum 7. -/
def err7Obst : Set (EuclideanSpace ℝ (Fin 1)) := {p | p 0 ≤ 0}

theorem err7Obst_def : err7Obst = {p : EuclideanSpace ℝ (Fin 1) | p 0 ≤ 0} := (rfl)

@[simp]
theorem mem_err7Obst_iff {p : EuclideanSpace ℝ (Fin 1)} : p ∈ err7Obst ↔ p 0 ≤ 0 := Iff.rfl

/-- `err7Obst` is closed in `EuclideanSpace ℝ (Fin 1)`. -/
theorem err7Obst_isClosed : IsClosed err7Obst :=
  isClosed_le (p1 0).continuous continuous_const

private lemma zero_mem_frontier_err7Obst : (0 : E1) ∈ frontier err7Obst := by
  rw [frontier_eq_closure_inter_closure, err7Obst_isClosed.closure_eq]
  refine ⟨by simp, ?_⟩
  have hc : Continuous (fun t : ℝ ↦ t • (!₂[1] : E1)) := continuous_id.smul continuous_const
  have ht : Tendsto (fun t : ℝ ↦ t • (!₂[1] : E1)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact mem_closure_of_tendsto ht (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht_pos hmem ↦
    by
      rw [mem_err7Obst_iff] at hmem
      simp only [PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_zero,
        mul_one] at hmem
      exact not_le_of_gt (Set.mem_Ioi.mp ht_pos) hmem)

private lemma zero_mem_closure_freeSpace_err7Obst : (0 : E1) ∈ closure (freeSpace err7Obst) := by
  have hf := zero_mem_frontier_err7Obst
  rw [frontier_eq_closure_inter_closure] at hf
  rw [freeSpace_def]
  exact hf.2

private lemma waveSet_err7_eq_empty (ρ : ℝ) :
    waveSet err7F err7Obst (fun _ ↦ 1) ρ = ∅ := by
  have h7F : ∀ z : E1, err7F z = {!₂[1]} := fun z ↦ err7F_def ▸ err1F_def z
  ext x; simp only [mem_waveSet_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx_free hlt
  have hx_pos : 0 < x 0 := lt_of_not_ge fun hle ↦ (mem_freeSpace_iff.mp hx_free) hle
  have htop : clearance err7F err7Obst (fun _ ↦ 1) x = ⊤ := by
    rw [clearance_def, iInf_eq_top]
    intro ⟨y, hy⟩
    rw [costDist_def, sInf_eq_top]
    rintro _ ⟨T, π, hπ, rfl⟩
    obtain ⟨_, hy_eq⟩ := const_singleton_traj_eq h7F hπ.unconstrained
    have h0 := congrArg (p1 0) hy_eq
    simp only [p1, PiLp.proj_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, mul_one] at h0
    have hy0 : y 0 ≤ 0 := hy
    linarith [hπ.unconstrained.nonneg]
  rw [htop] at hlt; exact hlt.not_ge le_top

/-- Erratum 7a (`Def:WaveEnvelope`, L964): without intersecting `⋃ y ∈ ∂Xobst, R_ρ(y)` with
`freeSpace`, boundary point `0 ∈ err7Obst` belongs to `⋃ y ∈ frontier err7Obst, reverseReach ...`
while `0 ∉ waveSet ... 1`. -/
theorem erratum7_waveSet_counterexample :
    StandingHypotheses err7F ∧ IsClosed err7Obst ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∈
        (⋃ y ∈ frontier err7Obst, reverseReach err7F err7Obst (fun _ ↦ 1) y 1) ∧
      (0 : EuclideanSpace ℝ (Fin 1)) ∉ waveSet err7F err7Obst (fun _ ↦ 1) 1 := by
  have h0_rev : (0 : E1) ∈ reverseReach err7F err7Obst (fun _ ↦ 1) 0 1 := by
    rw [mem_reverseReach_iff]
    refine (costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ))
      (isAdmissibleTraj_refl err7F err7Obst zero_mem_closure_freeSpace_err7Obst)).trans_lt ?_
    rw [trajCost_zero]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr zero_lt_one
  refine ⟨err1F_standingHypotheses, err7Obst_isClosed,
    Set.mem_iUnion₂.mpr ⟨0, zero_mem_frontier_err7Obst, h0_rev⟩, ?_⟩
  rw [waveSet_err7_eq_empty]
  exact Set.notMem_empty 0

/-- Erratum 7b (`rem:Envelope(c)`, L991): on `Xobst` (here at `0 ∈ frontier err7Obst`),
`clearance = 0` while `rhoMin = ⊤ ≠ 0`, so `rhoMin = clearance` fails outside `freeSpace`. -/
theorem erratum7_rhoMin_ne_clearance :
    StandingHypotheses err7F ∧ IsClosed err7Obst ∧
      clearance err7F err7Obst (fun _ ↦ 1) 0 = 0 ∧
      rhoMin err7F err7Obst (fun _ ↦ 1) 0 = ⊤ ∧
      rhoMin err7F err7Obst (fun _ ↦ 1) 0 ≠ clearance err7F err7Obst (fun _ ↦ 1) 0 := by
  have hclr0 : clearance err7F err7Obst (fun _ ↦ 1) 0 = 0 := by
    rw [clearance_def]
    refine le_antisymm ?_ zero_le
    refine (iInf_le _ ⟨0, by simp⟩).trans ?_
    refine (costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ))
      (isAdmissibleTraj_refl err7F err7Obst zero_mem_closure_freeSpace_err7Obst)).trans ?_
    simp [trajCost_zero]
  have hrho0 : rhoMin err7F err7Obst (fun _ ↦ 1) 0 = ⊤ := by
    rw [rhoMin_def, ite_eq_right (by rw [hclr0]; exact ENNReal.zero_ne_top)]
    have hemp : {r : ℝ≥0∞ | ∃ ρ > 0, r = ENNReal.ofReal ρ ∧
        (0 : E1) ∈ frontier (waveSet err7F err7Obst (fun _ ↦ 1) ρ)} = ∅ := by
      ext r; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨ρ, _, rfl, hfr⟩
      rw [waveSet_err7_eq_empty, frontier_empty] at hfr
      exact hfr
    rw [hemp, sInf_empty]
  refine ⟨err1F_standingHypotheses, err7Obst_isClosed, hclr0, hrho0, ?_⟩
  rw [hclr0, hrho0]; exact ENNReal.top_ne_zero

end Erratum7

/-! ## 7. Errata 8 & 9 (`Ex 4.11(b)` L1223–1228 & `Ex 4.14(c)` L1635–1637) -/

section Errata8And9

/-- Erratum 8 (`Ex 4.11(b)`, L1223–1228): at the paper's original starting point
`xOrig(v) = (-1/2, -(1 + 2*v)/4, v + 1/2)`, the paper's curve `πOrig(v)` evaluates at `t = 1/2` to
`(-1, -1/8, v) ≠ (-1, 0, v) = y₀`, and `ENNReal.ofReal (1 / 2) < costDist ... xOrig y₀`, so `y₀`
does not lie in `witnessSet` of `xOrig(v)` (whereas repaired `x'(v)` in `ExamplesGalaga` does). -/
theorem erratum8_modGalaga_original_x_miss {v : ℝ} (hv : 0 < v) :
    let xOrig : EuclideanSpace ℝ (Fin 3) := !₂[-1 / 2, -(1 + 2 * v) / 4, v + 1 / 2]
    let y₀ : EuclideanSpace ℝ (Fin 3) := !₂[-1, 0, v]
    let πOrig : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun t ↦ xOrig + !₂[-t, v * t + t / 2 - t ^ 2 / 2, -t]
    xOrig ∈ modGalagaFree ∧
      πOrig (1 / 2) = !₂[-1, -1 / 8, v] ∧
      πOrig (1 / 2) ≠ y₀ ∧
      ENNReal.ofReal (1 / 2) < costDist modGalagaF modGalagaObst (fun _ ↦ 1) xOrig y₀ := by
  intro xOrig y₀ πOrig
  have hx_free : xOrig ∈ modGalagaFree := by
    rw [mem_modGalagaFree_iff]
    refine Or.inl ⟨⟨by simp [xOrig]; norm_num, by simp [xOrig]; norm_num⟩,
      by simp [xOrig]; linarith⟩
  have hpi_half : πOrig (1 / 2) = !₂[-1, -1 / 8, v] := by
    ext i; fin_cases i <;> simp [πOrig, xOrig] <;> ring
  have hpi_ne : πOrig (1 / 2) ≠ y₀ := by
    intro heq
    have h := congrArg (p3 1) (hpi_half.symm.trans heq)
    simp [y₀] at h
  let δ₀ := min (1 : ℝ) (1 / (8 * (v + 1)))
  have hδ₀_pos : 0 < δ₀ := lt_min zero_lt_one (by positivity)
  have hT_lb : ∀ {T : ℝ} {π : ℝ → E3},
      IsAdmissibleTraj modGalagaF modGalagaObst xOrig y₀ T π → 1 / 2 + δ₀ ≤ T := fun {T π} hπ ↦ by
    have hb := modGalaga_unconstrained_bounds hπ.unconstrained T ⟨hπ.unconstrained.nonneg, le_rfl⟩
    have hT_half : 1 / 2 ≤ T := by
      have h0 := hb.1; rw [hπ.unconstrained.end_eq] at h0
      simp only [y₀, xOrig, Fin.isValue, Matrix.cons_val_zero] at h0
      rw [abs_le] at h0; linarith
    obtain ⟨u, hu, hrep, hae⟩ := hπ.unconstrained.sol
    have hcoord (i : Fin 3) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
        π t i - xOrig i = ∫ s in (0 : ℝ)..t, u s i := by
      have hsub : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hπ.unconstrained.nonneg]
        exact Set.Icc_subset_Icc_right ht.2
      have h1 := congrArg (p3 i) (hrep t ht)
      rw [hπ.unconstrained.start_eq, map_add, ← (p3 i).intervalIntegral_comp_comm
        (hu.mono_set hsub)] at h1
      simp only [p3, PiLp.proj_apply] at h1; linarith
    have hu2_int : IntervalIntegrable (fun s ↦ u s 2) volume 0 T :=
      ⟨(p3 2).integrable_comp hu.1, (p3 2).integrable_comp hu.2⟩
    have hu2_sum : ∫ s in (0 : ℝ)..T, (u s 2 + 1) = T - 1 / 2 := by
      rw [intervalIntegral.integral_add hu2_int (intervalIntegrable_const :
          IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T),
        ← hcoord 2 ⟨hπ.unconstrained.nonneg, le_rfl⟩, hπ.unconstrained.end_eq,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      simp [y₀, xOrig]; ring
    have hu2_nn : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), 0 ≤ u s 2 + 1 :=
      hae.mono fun s hs ↦ by dsimp only at hs; linarith [(mem_modGalagaF_iff.mp hs).2.2.1]
    have hpi2_ub : ∀ t ∈ Set.Icc 0 T, π t 2 ≤ v + T - t := fun t ht ↦ by
      have hsub1 : Set.uIcc 0 t ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.1, Set.uIcc_of_le hπ.unconstrained.nonneg]
        exact Set.Icc_subset_Icc_right ht.2
      have hsub2 : Set.uIcc t T ⊆ Set.uIcc 0 T := by
        rw [Set.uIcc_of_le ht.2, Set.uIcc_of_le hπ.unconstrained.nonneg]
        exact Set.Icc_subset_Icc_left ht.1
      have h1 := (hu2_int.add (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T)).mono_set hsub1
      have h2 := (hu2_int.add (intervalIntegrable_const :
        IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 T)).mono_set hsub2
      have hadj := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have htail_nn : 0 ≤ ∫ s in t..T, (u s 2 + 1) := by
        have h3 := intervalIntegral.integral_mono_ae_restrict ht.2 (intervalIntegrable_const :
            IntervalIntegrable (fun _ : ℝ ↦ (0 : ℝ)) volume t T) h2
          (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_left ht.1) hu2_nn)
        simpa using h3
      have hhead : ∫ s in (0 : ℝ)..t, (u s 2 + 1) = π t 2 - (v + 1 / 2) + t := by
        rw [intervalIntegral.integral_add (hu2_int.mono_set hsub1) (intervalIntegrable_const :
            IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 t),
          ← hcoord 2 ht, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
        simp [xOrig]
      linarith [hadj, hu2_sum, htail_nn, hhead]
    have h_int_1 : ∫ s in (0 : ℝ)..T, u s 1 = ∫ s in (0 : ℝ)..T, π s 2 := by
      rw [intervalIntegral.integral_of_le hπ.unconstrained.nonneg,
        intervalIntegral.integral_of_le hπ.unconstrained.nonneg,
        Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact integral_congr_ae (hae.mono fun s hs ↦ by
        dsimp only at hs; exact (mem_modGalagaF_iff.mp hs).2.1)
    have hpi2_int : IntervalIntegrable (fun s ↦ π s 2) volume 0 T :=
      ((p3 2).continuous.comp_continuousOn hπ.continuousOn).intervalIntegrable_of_Icc
        hπ.unconstrained.nonneg
    have h_ub_int : ∫ s in (0 : ℝ)..T, π s 2 ≤ ∫ s in (0 : ℝ)..T, (v + T - s) :=
      intervalIntegral.integral_mono_on hπ.unconstrained.nonneg hpi2_int
        ((continuous_const.sub continuous_id).intervalIntegrable 0 T) hpi2_ub
    have h_calc : ∫ s in (0 : ℝ)..T, (v + T - s) = v * T + T ^ 2 / 2 := by
      rw [intervalIntegral.integral_sub (f := fun _ ↦ v + T) (g := fun s ↦ s)
        intervalIntegrable_const (continuous_id.intervalIntegrable 0 T),
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, integral_id]
      ring
    have h_end1 : π T 1 - xOrig 1 = (1 + 2 * v) / 4 := by
      rw [hπ.unconstrained.end_eq]; simp [y₀, xOrig]; ring
    have hpoly : 1 / 8 ≤ (T - 1 / 2) * (v + 1 / 2 + (T - 1 / 2) / 2) := by
      have h1 := hcoord 1 ⟨hπ.unconstrained.nonneg, le_rfl⟩
      nlinarith
    by_contra hlt; push Not at hlt
    have hδ_lt1 : T - 1 / 2 < 1 := by linarith [min_le_left (1 : ℝ) (1 / (8 * (v + 1)))]
    have hδ_lt2 : T - 1 / 2 < 1 / (8 * (v + 1)) := by
      linarith [min_le_right (1 : ℝ) (1 / (8 * (v + 1)))]
    have hf_lt : (T - 1 / 2) * (v + 1 / 2 + (T - 1 / 2) / 2) <
        (1 / (8 * (v + 1))) * (v + 1) :=
      mul_lt_mul' hδ_lt2.le (by linarith) (by linarith) (by positivity)
    have h_rhs : (1 / (8 * (v + 1))) * (v + 1) = 1 / 8 := by
      have hv1 : (v + 1) ≠ 0 := by linarith
      field_simp [hv1]
    linarith
  have hdc_ge : ENNReal.ofReal (1 / 2 + δ₀) ≤
      costDist modGalagaF modGalagaObst (fun _ ↦ 1) xOrig y₀ := by
    rw [costDist_def]; refine le_sInf ?_; rintro _ ⟨T, π, hπ, rfl⟩
    rw [trajCost_unitCost]; exact ENNReal.ofReal_le_ofReal (hT_lb hπ)
  exact ⟨hx_free, hpi_half, hpi_ne,
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)).trans_le hdc_ge⟩

/-- Erratum 9 (`Ex 4.14(c)`, L1635–1637): `horzF` violates `StandingHypotheses` because its
upper-semicircle velocity set is not convex (proved directly as `horzF_not_standingHypotheses` in
`ExamplesHorizontal`; convexifying to `horzConvF` resolves this while preserving clearance and the
envelope generator at `0`). -/
theorem erratum9_horzF_not_standingHypotheses : ¬ StandingHypotheses horzF :=
  horzF_not_standingHypotheses

end Errata8And9

/-! ## 8. Erratum 10 (`lem:NoWitnessesInStarBall`, L1311–1314) -/

section Erratum10

/-- Closed horizontal strip obstacle `{p : E₂ | 0 ≤ p₁ ∧ p₁ ≤ 1}` for Erratum 10. -/
def err10Obst : Set (EuclideanSpace ℝ (Fin 2)) := {p | 0 ≤ p 1 ∧ p 1 ≤ 1}

theorem err10Obst_def : err10Obst = {p : EuclideanSpace ℝ (Fin 2) | 0 ≤ p 1 ∧ p 1 ≤ 1} := (rfl)

@[simp]
theorem mem_err10Obst_iff {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ err10Obst ↔ 0 ≤ p 1 ∧ p 1 ≤ 1 := Iff.rfl

/-- `err10Obst` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem err10Obst_isClosed : IsClosed err10Obst :=
  (isClosed_le continuous_const (p2 1).continuous).inter
    (isClosed_le (p2 1).continuous continuous_const)

private lemma mem_frontier_err10Obst {p : E2} (hp1 : p 1 = 1) : p ∈ frontier err10Obst := by
  rw [frontier_eq_closure_inter_closure, err10Obst_isClosed.closure_eq]
  refine ⟨⟨by linarith, hp1.le⟩, ?_⟩
  have htnd : Tendsto (fun ε : ℝ ↦ p + ε • (!₂[0, 1] : E2)) (𝓝[>] 0) (𝓝 p) := by
    have hc : Continuous (fun ε : ℝ ↦ p + ε • (!₂[0, 1] : E2)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto htnd (Filter.eventually_of_mem self_mem_nhdsWithin fun ε hε ↦ ?_)
  rw [Set.mem_compl_iff, mem_err10Obst_iff]
  rintro ⟨_, hle⟩
  have hε0 : (0 : ℝ) < ε := hε
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Fin.isValue, Matrix.cons_val_one,
    Matrix.cons_val_zero, mul_one, hp1] at hle
  linarith

/-- Erratum 10 (`lem:NoWitnessesInStarBall`, L1311–1314): without the finiteness guard
`clearance F Xobst ψ x < ⊤`, `lem:NoWitnessesInStarBall` fails when `clr(x) = ⊤` (even under
`StandingHypotheses`, `IsClosed`, `IsStateOnlyRunningCost`, `HasConvexVelRunningCost`,
`EnvGenH1At`, and `x ∈ freeSpace Xobst`). Here `F ≡ {(0, 1)}`, `Xobst = {0 ≤ p₁ ≤ 1}`, `ψ ≡ 1`,
`y₀ = (0, 1)`, `ξ = (3, 4)`, `r★ = 1`, `x = (0, 2)` has `clr(x) = ⊤`, and
`y = (3/5, 1) ∈ wit(x) ∩ B₁(y★)`. -/
theorem erratum10_noWitnessesInStarBall_infinite_clearance :
    let ψ : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1
    let y₀ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let ξ : EuclideanSpace ℝ (Fin 2) := !₂[3, 4]
    let rStar : ℝ := 1
    let x : EuclideanSpace ℝ (Fin 2) := !₂[0, 2]
    let y : EuclideanSpace ℝ (Fin 2) := !₂[3 / 5, 1]
    StandingHypotheses err3F ∧ IsClosed err10Obst ∧
      IsStateOnlyRunningCost ψ ∧ HasConvexVelRunningCost ψ ∧
      EnvGenH1At err3F err10Obst ψ y₀ ξ rStar ∧
      x ∈ freeSpace err10Obst ∧ clearance err3F err10Obst ψ x = ⊤ ∧
      y ∈ shelfSet err3F err10Obst ψ ∧
      y ∈ witnessSet err3F err10Obst ψ x ∩ Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ∧
      (witnessSet err3F err10Obst ψ x ∩ Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar).Nonempty := by
  intro ψ y₀ ξ rStar x y
  have hψ_so : IsStateOnlyRunningCost ψ := unitCost_isStateOnly E2
  have hnorm_ξ : ‖ξ‖ = 5 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [ξ]; norm_num
  have hyStar_eq : y₀ + (rStar / ‖ξ‖) • ξ = !₂[3 / 5, 9 / 5] := by
    rw [hnorm_ξ]; ext i; fin_cases i <;> simp [y₀, ξ, rStar] <;> norm_num
  have hy₀_fr : y₀ ∈ frontier err10Obst := mem_frontier_err10Obst (by simp [y₀])
  have hy_fr : y ∈ frontier err10Obst := mem_frontier_err10Obst (by simp [y])
  have hham : 0 < minimalHamiltonian err3F y₀ ξ := by
    rw [minimalHamiltonian_const_singleton err3F_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [ξ]
  have hball_shelf : Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar ∩ frontier err10Obst ⊆
      shelfSet err3F err10Obst ψ := by
    intro w ⟨hw_ball, hw_fr⟩
    rw [hyStar_eq, Metric.mem_ball, dist_eq_norm] at hw_ball
    have hw_c1 : |w 1 - 9 / 5| < 1 := by
      have h := PiLp.norm_apply_le (w - !₂[3 / 5, 9 / 5]) 1
      simp only [PiLp.sub_apply, Real.norm_eq_abs, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero] at h
      exact h.trans_lt hw_ball
    have hw_lo : 4 / 5 < w 1 := by linarith [(abs_lt.mp hw_c1).1]
    have hw_hi : w 1 ≤ 1 :=
      (mem_err10Obst_iff.mp ((err10Obst_isClosed.closure_eq ▸ frontier_subset_closure) hw_fr)).2
    refine mem_shelfSet_iff.mpr ⟨hw_fr, 1 / 2, by norm_num, Set.eq_empty_iff_forall_notMem.mpr ?_⟩
    rintro z ⟨hz_rev, hz_free⟩
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt (mem_reverseReach_iff.mp hz_rev)
    rw [trajCost_unitCost, ENNReal.ofReal_lt_ofReal_iff (by norm_num)] at hc
    obtain ⟨_, hw_eq⟩ := const_singleton_traj_eq err3F_def hπ.unconstrained
    have hw1 : w 1 = z 1 + T := by
      have h := congrArg (p2 1) hw_eq
      simpa [p2] using h
    have hz_in : z ∈ err10Obst := mem_err10Obst_iff.mpr
      ⟨by linarith [hπ.unconstrained.nonneg], by linarith [hπ.unconstrained.nonneg]⟩
    exact (mem_freeSpace_iff.mp hz_free) hz_in
  have hH1 : EnvGenH1At err3F err10Obst ψ y₀ ξ rStar :=
    envGenH1At_iff.mpr ⟨hy₀_fr, by simp [rStar], hham, hball_shelf⟩
  have hx_free : x ∈ freeSpace err10Obst := by
    rw [mem_freeSpace_iff, mem_err10Obst_iff]; rintro ⟨_, hle⟩; simp [x] at hle
  have hcd_top : ∀ w ∈ err10Obst, costDist err3F err10Obst ψ x w = ⊤ := fun w hw ↦ by
    rw [costDist_def]; refine eq_top_iff.mpr (le_sInf ?_)
    rintro _ ⟨T, π, hπ, _⟩
    obtain ⟨_, hw_eq⟩ := const_singleton_traj_eq err3F_def hπ.unconstrained
    have hw1 : w 1 = 2 + T := by
      have h := congrArg (p2 1) hw_eq
      simpa [p2, x] using h
    linarith [(mem_err10Obst_iff.mp hw).2, hπ.unconstrained.nonneg]
  have hclr_top : clearance err3F err10Obst ψ x = ⊤ := by
    rw [clearance_def, iInf_eq_top]
    exact fun ⟨w, hw⟩ ↦ hcd_top w hw
  have hy_ball : y ∈ Metric.ball (y₀ + (rStar / ‖ξ‖) • ξ) rStar := by
    rw [hyStar_eq, Metric.mem_ball, dist_eq_norm]; dsimp only [rStar]
    have hn : ‖y - !₂[3 / 5, 9 / 5]‖ = 4 / 5 := (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [y]; norm_num
    linarith
  have hy_wit : y ∈ witnessSet err3F err10Obst ψ x :=
    mem_witnessSet_iff.mpr ⟨hy_fr, (hcd_top y (err10Obst_isClosed.frontier_subset hy_fr)).trans
      hclr_top.symm⟩
  exact ⟨err3F_standingHypotheses, err10Obst_isClosed, hψ_so, hψ_so.hasConvexVelRunningCost,
    hH1, hx_free, hclr_top, hball_shelf ⟨hy_ball, hy_fr⟩, ⟨hy_wit, hy_ball⟩, ⟨y, hy_wit, hy_ball⟩⟩

end Erratum10

end Papers.arxiv_2208_07488


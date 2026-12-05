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
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.ODE.TonelliSemicontinuity
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Normed.Module.Connected

/-!
# Galaga, Generalized Galaga, and Isolated Obstacle Examples for `arXiv:2208.07488`

Formalizes Examples 4.11(a)–(b) (`L1183–1262`) and Example 4.14(a) (`L1502–1519`) of
*Kinodynamic Control Systems and Discontinuities in Clearance* (`arXiv:2208.07488` v1).

## Main declarations

- **Example 4.11(a)**: `galaga_corner_x_clearance`, `galaga_corner_x_mem_witnessSet`,
  `galaga_corner_x_mem_waveEnvelope`, `galaga_corner_isEnvelopeGenerator`.
- **Example 4.11(b)**: `modGalagaControl`, `modGalagaF`, `modGalagaFree`, `modGalagaObst`,
  `modGalaga_standingHypotheses`, `modGalaga_unconstrained_bounds`, `modGalaga_x_clearance`,
  `modGalaga_x_mem_witnessSet`, `modGalaga_x_mem_waveEnvelope`, `modGalaga_isEnvelopeGenerator`.
- **Example 4.14(a)**: `isEnvelopeGenerator_of_isolated_obstacle`,
  `waveSet_inter_ball_eq_reverseReach_of_isolated`, `frontier_waveSet_inter_ball_eq_of_isolated`.

## Source correspondence

- `DiscontinuousClearance_ArxivVersion_Aug15_2022.tex`:
  - `Ex 4.11(a)` (`L1183–1193`): `galaga_corner_*`.
  - `Ex 4.11(b)` (`L1194–1262`): `modGalaga*`.
  - `Ex 4.14(a)` (`L1502–1519`):
    `isEnvelopeGenerator_of_isolated_obstacle`, `waveSet_inter_ball_eq_reverseReach_of_isolated`,
    `frontier_waveSet_inter_ball_eq_of_isolated`.

## Formalization Notes

- **Erratum 8** (`Ex 4.11(b)`, `L1223–1229`): repaired state
  `x'(v) = (-1/2, -(1 + 4v)/8, v + 1/2)` reaches `y₀ = (-1, 0, v)` at `T = 1/2`.
- **Erratum 5** (`Ex 4.14(a)`, `L1502–1519`): requires `2 ≤ Module.finrank ℝ E` for
  connectedness of `Metric.ball y₀ r \ {y₀}` (`thm:PersistentBddry` / `(H2)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

private noncomputable abbrev E2 := EuclideanSpace ℝ (Fin 2)
private noncomputable abbrev E3 := EuclideanSpace ℝ (Fin 3)
private noncomputable abbrev p3 (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i
private lemma ofReal_half : ENNReal.ofReal (1 / 2 : ℝ) = 1 / 2 := by simp

private lemma unitCost_isStateOnly (E : Type*) [TopologicalSpace E] :
    IsStateOnlyRunningCost (fun _ : E × E ↦ (1 : ℝ)) :=
  isStateOnlyRunningCost_iff.mpr ⟨hasUnifPosRunningCost_iff.mpr
    ⟨continuous_const, 1, zero_lt_one, fun _ ↦ le_rfl⟩, fun _ _ _ ↦ rfl⟩

private lemma trajCost_unitCost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (π : ℝ → E) : trajCost (fun _ : E × E ↦ (1 : ℝ)) T π = T := by
  rw [trajCost_def, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]

private lemma tendsto_add_smul_nhdsGT {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x v : E) : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) := by
  have hc : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds

private lemma closure_freeSpace_of_Ico {E : Type*} [TopologicalSpace E] {Xobst : Set E}
    {π : ℝ → E} {T : ℝ} (hT : 0 < T) (hc : Continuous π)
    (hf : ∀ t ∈ Set.Ico 0 T, π t ∈ freeSpace Xobst) :
    ∀ t ∈ Set.Icc 0 T, π t ∈ closure (freeSpace Xobst) := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.2 with ht_eq | hlt
  · rw [ht_eq]; exact mem_closure_of_tendsto ((hc.tendsto T).mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT hT) fun s hs ↦ hf s ⟨hs.1.le, hs.2⟩)
  · exact subset_closure (hf t ⟨ht.1, hlt⟩)

private lemma isEnvelopeGenerator_of_optimal_half_unitCost {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst) {ψ : E × E → ℝ}
    (hψ : HasConvexVelRunningCost ψ) (hψ_unit : ∀ T π, trajCost ψ T π = T)
    {x y₀ : E} (hx : x ∈ waveEnvelope F Xobst ψ) (hy : y₀ ∈ witnessSet F Xobst ψ x)
    {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y₀ (1 / 2) π)
    (hclr : clearance F Xobst ψ x = 1 / 2) : IsEnvelopeGenerator F Xobst ψ y₀ := by
  have halong := mem_waveEnvelope_along_optimal_witness_traj hF hX hψ hx hy hπ
    (by rw [hψ_unit, hclr, ofReal_half])
  let t_seq : ℕ → ℝ := fun n ↦ 1 / 2 - 1 / (2 * ((n : ℝ) + 2))
  have ht_mem (n : ℕ) : t_seq n ∈ Set.Ico (0 : ℝ) (1 / 2) := by
    have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 2) := by positivity
    have hle : 1 / (2 * ((n : ℝ) + 2)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    exact ⟨by dsimp [t_seq]; linarith, by dsimp [t_seq]; linarith [div_pos one_pos hpos]⟩
  have hdiv : Tendsto (fun n : ℕ ↦ 1 / (2 * ((n : ℝ) + 2))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop two_pos)
  have ht_nhds : Tendsto t_seq atTop (𝓝[Set.Icc 0 (1 / 2)] (1 / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within t_seq
      (by simpa [t_seq] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub hdiv)
      (Eventually.of_forall fun n ↦ ⟨(ht_mem n).1, (ht_mem n).2.le⟩)
  refine isEnvelopeGenerator_iff.mpr ⟨(mem_witnessSet_iff.mp hy).1, fun n ↦ π (t_seq n),
    fun n ↦ halong _ (ht_mem n), ?_, ?_⟩
  · simpa only [Function.comp_def, hπ.unconstrained.end_eq] using
      (hπ.continuousOn (1 / 2) ⟨by norm_num, le_rfl⟩).tendsto.comp ht_nhds
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hdiv) (fun _ ↦ bot_le) fun n ↦ ?_
    rw [rhoMin_eq_clearance hF hX hψ (mem_waveEnvelope_iff.mp (halong _ (ht_mem n))).1,
      clearance_def]
    refine (iInf_le _ ⟨y₀, hX.frontier_subset (mem_witnessSet_iff.mp hy).1⟩).trans
      ((costDist_le_of_isAdmissibleTraj (hπ.shift (ht_mem n).1 (ht_mem n).2.le)).trans_eq ?_)
    rw [hψ_unit]; congr 1; dsimp [t_seq]; ring

/-! ## 1. Galaga Sharp Corner (`Ex 4.11(a)`, L1183–1193) -/

section GalagaCorner

private lemma galagaPassage_cone_obst {y : E2} (hy : y ∈ galagaPassageObst) :
    (y 1 ≤ 0 ∧ (y 0 ≤ -1 ∨ 2 ≤ y 0)) ∨ (0 < y 1 ∧ (y 0 ≤ -5 ∨ 2 ≤ y 0)) := by
  rcases le_or_gt (y 1) 0 with h1 | h1
  · refine Or.inl ⟨h1, by_contra fun h ↦ mem_galagaPassageObst_iff.mp hy
      (mem_galagaPassageFree_iff.mpr (Or.inl ⟨by push Not at h; exact h, h1⟩))⟩
  · refine Or.inr ⟨h1, by_contra fun h ↦ mem_galagaPassageObst_iff.mp hy
      (mem_galagaPassageFree_iff.mpr (Or.inr ⟨by push Not at h; exact h, h1⟩))⟩

private lemma galaga_costDist_ge_of {Xobst : Set E2} {x y : E2} {c : ℝ}
    (h : x 1 ≤ y 1 → |y 0 - x 0| ≤ y 1 - x 1 → c ≤ y 1 - x 1) :
    ENNReal.ofReal c ≤ costDist galagaF Xobst galagaPsi x y :=
  if hc : x 1 ≤ y 1 ∧ |y 0 - x 0| ≤ y 1 - x 1 then
    (ENNReal.ofReal_le_ofReal (h hc.1 hc.2)).trans (galaga_costDist_ge Xobst x y)
  else (galaga_costDist_eq_top_of_not_cone Xobst hc).symm ▸ le_top

private lemma galaga_corner_traj :
    IsAdmissibleTraj galagaF galagaPassageObst (!₂[-1 / 2, -1 / 2]) (!₂[-1, 0]) (1 / 2)
      (fun t ↦ !₂[-1 / 2 - t, -1 / 2 + t]) := by
  have heq : (fun t : ℝ ↦ (!₂[-1 / 2 - t, -1 / 2 + t] : E2)) =
      fun t ↦ !₂[-1 / 2, -1 / 2] + t • !₂[-1, 1] := by
    ext t i; fin_cases i <;> simp [sub_eq_add_neg]
  have hu : IsUnconstrainedTraj galagaF (!₂[-1 / 2, -1 / 2]) (!₂[-1, 0]) (1 / 2)
      (fun t ↦ !₂[-1 / 2 - t, -1 / 2 + t]) := by
    rw [heq]; convert galaga_isUnconstrainedTraj_affine (!₂[-1 / 2, -1 / 2]) (u₀ := -1)
      (T := 1 / 2) (by norm_num) (by norm_num) using 2; ext i; fin_cases i <;> norm_num
  refine IsAdmissibleTraj.mk hu (closure_freeSpace_of_Ico (by norm_num) (by
    rw [heq]; exact continuous_const.add (continuous_id.smul continuous_const)) fun t ht ↦ ?_)
  rw [freeSpace_galagaPassageObst, mem_galagaPassageFree_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact Or.inl ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by linarith [ht.2]⟩

/-- Clearance at `(-1/2, -1/2)` in the Galaga Corner Passage is `1/2` (`Ex 4.11(a)`). -/
theorem galaga_corner_x_clearance :
    clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 / 2]) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [clearance_def]; refine (iInf_le _ ⟨!₂[-1, 0], by simp⟩).trans ?_
    simpa [trajCost_galagaPsi, ofReal_half] using
      costDist_le_of_isAdmissibleTraj (ψ := galagaPsi) galaga_corner_traj
  · rw [clearance_def, ← ofReal_half]
    refine le_iInf fun ⟨y, hy⟩ ↦ galaga_costDist_ge_of fun _ habs ↦ ?_
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      abs_le] at habs ⊢
    rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, _⟩ <;> linarith

/-- `(-1, 0)` belongs to `witnessSet` of `(-1/2, -1/2)` in Corner Passage (`Ex 4.11(a)`). -/
theorem galaga_corner_x_mem_witnessSet :
    (!₂[-1, 0]) ∈ witnessSet galagaF galagaPassageObst galagaPsi (!₂[-1 / 2, -1 / 2]) := by
  rw [mem_witnessSet_iff]; refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [frontier_eq_closure_inter_closure, galagaPassageObst_isClosed.closure_eq]
    exact ⟨by simp, by simpa [freeSpace_def] using galaga_corner_traj.mem_closure_freeSpace_right⟩
  · rw [galaga_corner_x_clearance]
    simpa [trajCost_galagaPsi, ofReal_half] using
      costDist_le_of_isAdmissibleTraj (ψ := galagaPsi) galaga_corner_traj
  · rw [clearance_def]
    exact iInf_le (fun y : galagaPassageObst ↦ costDist galagaF galagaPassageObst galagaPsi
      (!₂[-1 / 2, -1 / 2]) y) ⟨!₂[-1, 0], by simp⟩

/-- `(-1/2, -1/2)` lies in `waveEnvelope` in Corner Passage (`Ex 4.11(a)`). -/
theorem galaga_corner_x_mem_waveEnvelope :
    (!₂[-1 / 2, -1 / 2]) ∈ waveEnvelope galagaF galagaPassageObst galagaPsi := by
  have hx_free : (!₂[-1 / 2, -1 / 2]) ∈ freeSpace galagaPassageObst := by
    rw [freeSpace_galagaPassageObst, mem_galagaPassageFree_iff]
    exact Or.inl ⟨⟨by norm_num, by norm_num⟩, by norm_num⟩
  rw [← not_continuousAt_clearance_iff_mem_waveEnvelope galaga_standingHypotheses
    galagaPassageObst_isClosed galagaPsi_isStateOnly.hasConvexVelRunningCost hx_free]
  intro hcont
  have htnd : Tendsto (fun t : ℝ ↦ (!₂[-1 / 2 + t, -1 / 2] : E2)) (𝓝[>] 0)
      (𝓝 (!₂[-1 / 2, -1 / 2])) := by
    rw [show (fun t : ℝ ↦ (!₂[-1 / 2 + t, -1 / 2] : E2)) =
      fun t ↦ !₂[-1 / 2, -1 / 2] + t • !₂[1, 0] from by ext t i; fin_cases i <;> simp]
    exact tendsto_add_smul_nhdsGT _ _
  have hev1 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2 + t, -1 / 2]) < 2 :=
    (hcont.tendsto.comp htnd) (Iio_mem_nhds (by
      rw [galaga_corner_x_clearance, ← ofReal_half,
        show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ENNReal.ofReal_lt_ofReal_iff two_pos]
      norm_num))
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (2 : ℝ≥0∞) ≤ clearance galagaF galagaPassageObst galagaPsi (!₂[-1 / 2 + t, -1 / 2]) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)) fun δ hδ ↦ by
      rw [clearance_def]; refine le_trans (le_of_eq (by norm_num : (2 : ℝ≥0∞) = ENNReal.ofReal 2))
        (le_iInf fun ⟨y, hy⟩ ↦ galaga_costDist_ge_of fun _ habs ↦ ?_)
      simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        abs_le] at habs ⊢
      rcases galagaPassage_cone_obst hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith [hδ.1, hδ.2]
  obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists; exact (not_le.mpr ht1) ht2

/-- `y₀ = (-1, 0)` is an envelope generator in Corner Passage (`Ex 4.11(a)`, L1183–1193). -/
theorem galaga_corner_isEnvelopeGenerator :
    IsEnvelopeGenerator galagaF galagaPassageObst galagaPsi (!₂[-1, 0]) :=
  isEnvelopeGenerator_of_optimal_half_unitCost galaga_standingHypotheses
    galagaPassageObst_isClosed galagaPsi_isStateOnly.hasConvexVelRunningCost trajCost_galagaPsi
    galaga_corner_x_mem_waveEnvelope galaga_corner_x_mem_witnessSet galaga_corner_traj
    galaga_corner_x_clearance

end GalagaCorner

/-! ## 2. Generalized Galaga Sharp Corner (`Ex 4.11(b)`, L1194–1262, Erratum 8 repair) -/

section GeneralizedGalaga

/-- Control field for Generalized Galaga (`Eqn:ModGalagaSystem`): `(x, u) ↦ (u₁, x₃, u₂)`. -/
def modGalagaControl (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) := !₂[u.1, x 2, u.2]

theorem modGalagaControl_def (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    modGalagaControl x u = !₂[u.1, x 2, u.2] := (rfl)

@[simp]
theorem modGalagaControl_apply (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ × ℝ) :
    modGalagaControl x u = !₂[u.1, x 2, u.2] := by rfl

/-- Velocity multifunction for Generalized Galaga with `(u₁, u₂) ∈ [-1, 1] × [-1, 1]`. -/
def modGalagaF : EuclideanSpace ℝ (Fin 3) → Set (EuclideanSpace ℝ (Fin 3)) :=
  paramVelocitySet modGalagaControl (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1)

theorem modGalagaF_def :
    modGalagaF = paramVelocitySet modGalagaControl (Set.Icc (-1) 1 ×ˢ Set.Icc (-1) 1) := (rfl)

@[simp]
theorem mem_modGalagaF_iff {x v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ modGalagaF x ↔ v 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ v 1 = x 2 ∧ v 2 ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [modGalagaF_def, mem_paramVelocitySet_iff]
  exact ⟨fun ⟨_, ⟨hu1, hu2⟩, heq⟩ ↦ heq ▸ ⟨by simpa using hu1, by simp, by simpa using hu2⟩,
    fun ⟨hv0, hv1, hv2⟩ ↦ ⟨(v 0, v 2), ⟨hv0, hv2⟩, by ext i; fin_cases i <;> simp [hv1]⟩⟩

/-- Free space for Generalized Galaga (`L1207–1209`). -/
def modGalagaFree : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1)}

theorem modGalagaFree_def : modGalagaFree = {p : EuclideanSpace ℝ (Fin 3) |
    (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1)} := (rfl)

@[simp]
theorem mem_modGalagaFree_iff {p : EuclideanSpace ℝ (Fin 3)} : p ∈ modGalagaFree ↔
    (p 0 ∈ Set.Ioo (-1 : ℝ) 2 ∧ p 1 ≤ 0) ∨ (p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1) := Iff.rfl

/-- Obstacle set complementary to `modGalagaFree`. -/
def modGalagaObst : Set (EuclideanSpace ℝ (Fin 3)) := modGalagaFreeᶜ

theorem modGalagaObst_def : modGalagaObst = modGalagaFreeᶜ := (rfl)

@[simp]
theorem mem_modGalagaObst_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ modGalagaObst ↔ ¬ p ∈ modGalagaFree := Iff.rfl

@[simp]
theorem freeSpace_modGalagaObst : freeSpace modGalagaObst = modGalagaFree :=
  freeSpace_def _ ▸ modGalagaObst_def ▸ compl_compl _

/-- `modGalagaObst` is closed in `EuclideanSpace ℝ (Fin 3)`. -/
theorem modGalagaObst_isClosed : IsClosed modGalagaObst := by
  rw [modGalagaObst_def, isClosed_compl_iff, show modGalagaFree =
    {p : E3 | p 0 ∈ Set.Ioo (-1 : ℝ) 2} ∪ {p : E3 | p 0 ∈ Set.Ioo (-5 : ℝ) 2 ∧ 0 < p 1} from
      Set.ext fun p ↦ ⟨(·.elim (fun h ↦ Or.inl h.1) Or.inr), (·.elim (fun h ↦ (le_or_gt (p 1)
        0).elim (Or.inl ⟨h, ·⟩) (Or.inr ⟨⟨by linarith [h.1], h.2⟩, ·⟩)) Or.inr)⟩]
  exact (isOpen_Ioo.preimage (p3 0).continuous).union
    ((isOpen_Ioo.preimage (p3 0).continuous).inter (isOpen_Ioi.preimage (p3 1).continuous))

private lemma modGalagaF_norm_le {x v : E3} (hv : v ∈ modGalagaF x) : ‖v‖ ≤ ‖x‖ + 2 := by
  rw [mem_modGalagaF_iff] at hv
  have hx2 : |x 2| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x 2
  have h1 : (x 2) ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 2)) hx2 2
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp only [Real.norm_eq_abs, sq_abs, hv.2.1]
  nlinarith [hv.1.1, hv.1.2, hv.2.2.1, hv.2.2.2, norm_nonneg x]

/-- Standing hypotheses **(SH1)**–**(SH3)** hold for `modGalagaF`. -/
theorem modGalaga_standingHypotheses : StandingHypotheses modGalagaF := by
  refine ⟨⟨fun x ↦ ⟨!₂[0, x 2, 0], by simp⟩, fun x v₁ hv₁ v₂ hv₂ a b ha hb hab ↦ ?_, ?_,
    fun x ↦ ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ‖x‖ + 3, fun y hy v hv ↦ ?_⟩⟩,
    ⟨1, 2, zero_lt_one, two_pos, fun x v hv ↦ by simpa using modGalagaF_norm_le hv⟩,
    fun _ _ ↦ ⟨1, zero_lt_one, fun x _ y _ v hv ↦ ?_⟩⟩
  · rw [mem_modGalagaF_iff] at hv₁ hv₂ ⊢; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    exact ⟨⟨by nlinarith [hv₁.1.1, hv₂.1.1], by nlinarith [hv₁.1.2, hv₂.1.2]⟩,
      by rw [hv₁.2.1, hv₂.2.1]; linear_combination x 2 * hab,
      ⟨by nlinarith [hv₁.2.2.1, hv₂.2.2.1], by nlinarith [hv₁.2.2.2, hv₂.2.2.2]⟩⟩
  · rw [ODE.hasClosedGraphSetValued_iff, show {p : E3 × E3 | p.2 ∈ modGalagaF p.1} =
      ((fun p : E3 × E3 ↦ p.2 0) ⁻¹' Set.Icc (-1) 1) ∩ {p : E3 × E3 | p.2 1 = p.1 2} ∩
      ((fun p : E3 × E3 ↦ p.2 2) ⁻¹' Set.Icc (-1) 1) from by ext ⟨_, _⟩; simp [and_assoc]]
    exact ((isClosed_Icc.preimage ((p3 0).continuous.comp continuous_snd)).inter
      (isClosed_eq ((p3 1).continuous.comp continuous_snd)
        ((p3 2).continuous.comp continuous_fst))).inter
      (isClosed_Icc.preimage ((p3 2).continuous.comp continuous_snd))
  · have htri := norm_add_le (y - x) x; rw [sub_add_cancel] at htri
    rw [Metric.mem_ball, dist_eq_norm] at hy; exact (modGalagaF_norm_le hv).trans (by linarith)
  · have hv_mem : v ∈ modGalagaF x := hv; rw [mem_modGalagaF_iff] at hv
    let w : E3 := !₂[v 0, y 2, v 2]
    have hw : w ∈ modGalagaF y := mem_modGalagaF_iff.mpr
      ⟨by simpa [w] using hv.1, by simp [w], by simpa [w] using hv.2.2⟩
    rcases eq_or_ne x y with rfl | hne
    · exact Set.mem_add.mpr ⟨v, hv_mem, 0, ⟨0, Metric.mem_closedBall_self zero_le_one,
        smul_zero _⟩, add_zero v⟩
    · have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hvw : ‖v - w‖ ≤ ‖x - y‖ := by
        have hsub : v - w = !₂[0, x 2 - y 2, 0] := by ext i; fin_cases i <;> simp [w, hv.2.1]
        have hsq : ‖v - w‖ ^ 2 = (x 2 - y 2) ^ 2 := by
          rw [hsub, EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]
        have hx2 : |x 2 - y 2| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
        refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
        rw [hsq]; simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hx2 2
      refine Set.mem_add.mpr ⟨w, hw, v - w, ⟨‖x - y‖⁻¹ • (v - w), ?_, ?_⟩, add_sub_cancel w v⟩
      · simpa [Metric.mem_closedBall, dist_zero_right, norm_smul, inv_mul_le_one₀ hpos] using hvw
      · dsimp only; rw [one_mul, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

/-- Coordinate inequalities for any unconstrained trajectory of `modGalagaF` (`Ex 4.11(b)`):
`|π t 0 - x 0| ≤ t`, `|π t 2 - x 2| ≤ t`, and `x 1 + x 2 * t - t ^ 2 / 2 ≤ π t 1`. -/
theorem modGalaga_unconstrained_bounds {x w : EuclideanSpace ℝ (Fin 3)} {T : ℝ}
    {π : ℝ → EuclideanSpace ℝ (Fin 3)} (hπ : IsUnconstrainedTraj modGalagaF x w T π) :
    ∀ t ∈ Set.Icc 0 T,
      |π t 0 - x 0| ≤ t ∧ |π t 2 - x 2| ≤ t ∧ x 1 + x 2 * t - t ^ 2 / 2 ≤ π t 1 := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hcoord (i : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      π t i - x i = ∫ s in (0 : ℝ)..t, v s i := by
    have hv_t := hv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right ht.2)
    exact (congrArg (p3 i) (by rw [hrep t ht, hπ.start_eq, add_sub_cancel_left] :
      π t - x = ∫ s in (0 : ℝ)..t, v s)).trans ((p3 i).intervalIntegral_comp_comm hv_t).symm
  have hbd_i (i : Fin 3) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
      (hIcc : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 t)), v s i ∈ Set.Icc (-1 : ℝ) 1) :
      |π t i - x i| ≤ t := by
    have hv_t := hv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le hπ.nonneg]; exact Set.Icc_subset_Icc_right ht.2)
    have hvi : IntervalIntegrable (fun s ↦ v s i) volume 0 t :=
      ⟨(p3 i).integrable_comp hv_t.1, (p3 i).integrable_comp hv_t.2⟩
    refine hcoord i t ht ▸ abs_le.mpr ⟨?_, ?_⟩
    · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 intervalIntegrable_const hvi
        (hIcc.mono fun _ hs ↦ hs.1)
    · simpa using intervalIntegral.integral_mono_ae_restrict ht.1 hvi intervalIntegrable_const
        (hIcc.mono fun _ hs ↦ hs.2)
  have hb02 (t : ℝ) (ht : t ∈ Set.Icc 0 T) : |π t 0 - x 0| ≤ t ∧ |π t 2 - x 2| ≤ t := by
    have hae_t := (ae_restrict_of_ae_restrict_of_subset (Set.Icc_subset_Icc_right ht.2) hae).mono
      fun _ ↦ mem_modGalagaF_iff.mp
    exact ⟨hbd_i 0 t ht (hae_t.mono fun _ hs ↦ hs.1), hbd_i 2 t ht (hae_t.mono fun _ hs ↦ hs.2.2)⟩
  intro t ht; refine ⟨(hb02 t ht).1, (hb02 t ht).2, ?_⟩
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right ht.2
  have h_eq : ∫ s in (0 : ℝ)..t, v s 1 = ∫ s in (0 : ℝ)..t, π s 2 := by
    rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
      Measure.restrict_congr_set Ioc_ae_eq_Icc]
    exact integral_congr_ae (((ae_restrict_of_ae_restrict_of_subset hsub hae).mono
      fun _ h ↦ (mem_modGalagaF_iff.mp h).2.1))
  have hπ2_int : IntervalIntegrable (fun s ↦ π s 2) volume 0 t :=
    ((p3 2).continuous.comp_continuousOn (hπ.continuousOn.mono hsub)).intervalIntegrable_of_Icc ht.1
  have hmono : ∫ s in (0 : ℝ)..t, (x 2 - s) ≤ ∫ s in (0 : ℝ)..t, π s 2 :=
    intervalIntegral.integral_mono_on ht.1 ((continuous_const.sub continuous_id).intervalIntegrable
      0 t) hπ2_int fun s hs ↦ by linarith [(abs_le.mp (hb02 s ⟨hs.1, hs.2.trans ht.2⟩).2).1]
  have hcalc : ∫ s in (0 : ℝ)..t, (x 2 - s) = x 2 * t - t ^ 2 / 2 := by
    rw [intervalIntegral.integral_sub (f := fun _ ↦ x 2) (g := fun s ↦ s)
      intervalIntegrable_const (continuous_id.intervalIntegrable 0 t),
      intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t (x 2), integral_id]; ring
  linarith [hcoord 1 t ht, h_eq, hmono, hcalc]

private lemma modGalaga_obst_coord {y : E3} (hy : y ∈ modGalagaObst) :
    (y 1 ≤ 0 ∧ (y 0 ≤ -1 ∨ 2 ≤ y 0)) ∨ (0 < y 1 ∧ (y 0 ≤ -5 ∨ 2 ≤ y 0)) := by
  rcases le_or_gt (y 1) 0 with h1 | h1
  · refine Or.inl ⟨h1, by_contra fun h ↦
      (mem_modGalagaObst_iff.mp hy) (Or.inl ⟨by push Not at h; exact h, h1⟩)⟩
  · refine Or.inr ⟨h1, by_contra fun h ↦
      (mem_modGalagaObst_iff.mp hy) (Or.inr ⟨by push Not at h; exact h, h1⟩)⟩

private lemma modGalaga_corner_traj {v : ℝ} (hv : 0 < v) :
    IsAdmissibleTraj modGalagaF modGalagaObst
      (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]) (!₂[-1, 0, v]) (1 / 2)
      (fun t ↦ !₂[-1 / 2 - t, -(1 + 4 * v) / 8 + (v + 1 / 2) * t - t ^ 2 / 2, v + 1 / 2 - t]) := by
  let π : ℝ → E3 := fun t ↦
    !₂[-1 / 2 - t, -(1 + 4 * v) / 8 + (v + 1 / 2) * t - t ^ 2 / 2, v + 1 / 2 - t]
  let vel : ℝ → E3 := fun t ↦ !₂[-1, v + 1 / 2 - t, -1]
  have hvel_eq : vel = fun t ↦ !₂[-1, v + 1 / 2, -1] + (-t) • (!₂[0, 1, 0] : E3) := by
    ext t i; fin_cases i <;> simp [vel]; ring
  have hπ_eq : π = fun t ↦ !₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2] +
      (t • (!₂[-1, v + 1 / 2, -1] : E3) + (-(t ^ 2 / 2)) • (!₂[0, 1, 0] : E3)) := by
    ext t i; fin_cases i <;> simp [π] <;> ring
  have hvel_int : IntervalIntegrable vel volume 0 (1 / 2) := by
    rw [hvel_eq]; exact (continuous_const.add
      (continuous_id.neg.smul continuous_const)).intervalIntegrable 0 _
  have hrep (t : ℝ) (_ : t ∈ Set.Icc (0 : ℝ) (1 / 2)) : π t = π 0 + ∫ s in (0 : ℝ)..t, vel s := by
    have hπ0 : π 0 = !₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2] := by ext i; fin_cases i <;> simp [π]
    have hlin2 : IntervalIntegrable (fun s : ℝ ↦ (-s) • (!₂[0, 1, 0] : E3)) volume 0 t :=
      (continuous_id.neg.smul continuous_const).intervalIntegrable 0 t
    rw [hπ0, hvel_eq, intervalIntegral.integral_add intervalIntegrable_const hlin2,
      intervalIntegral.integral_const, sub_zero, intervalIntegral.integral_smul_const,
      intervalIntegral.integral_neg, integral_id, show -((t ^ 2 - 0 ^ 2) / 2) = -(t ^ 2 / 2) by
        ring]
    exact congrFun hπ_eq t
  have hu : IsUnconstrainedTraj modGalagaF (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2])
      (!₂[-1, 0, v]) (1 / 2) π :=
    IsUnconstrainedTraj.mk (by norm_num) (by ext i; fin_cases i <;> simp [π])
      (by ext i; fin_cases i <;> simp [π] <;> ring)
      ⟨vel, hvel_int, hrep, Eventually.of_forall fun t ↦ mem_modGalagaF_iff.mpr
        ⟨⟨by dsimp [vel]; norm_num, by dsimp [vel]; norm_num⟩, by simp [vel, π],
          ⟨by dsimp [vel]; norm_num, by dsimp [vel]; norm_num⟩⟩⟩
  have hπ_cont : Continuous π := by
    rw [hπ_eq]; exact continuous_const.add ((continuous_id.smul continuous_const).add
      (((continuous_id.pow 2).div_const 2).neg.smul continuous_const))
  refine IsAdmissibleTraj.mk hu (closure_freeSpace_of_Ico (by norm_num) hπ_cont fun t ht ↦ ?_)
  rw [freeSpace_modGalagaObst, mem_modGalagaFree_iff]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfac : -(1 + 4 * v) / 8 + (v + 1 / 2) * t - t ^ 2 / 2 =
      (t - 1 / 2) * (1 / 2 + 2 * v - t) / 2 := by ring
  exact Or.inl ⟨⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [hfac]; nlinarith [ht.2, hv]⟩

private lemma modGalaga_costDist_ge {x y : E3} {c : ℝ}
    (h : ∀ {T : ℝ} {π : ℝ → E3}, IsAdmissibleTraj modGalagaF modGalagaObst x y T π → c ≤ T) :
    ENNReal.ofReal c ≤ costDist modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ)) x y := by
  rw [costDist_def]; refine le_sInf ?_; rintro _ ⟨T, π, hπ, rfl⟩
  exact ENNReal.ofReal_le_ofReal ((h hπ).trans_eq (trajCost_unitCost T π).symm)

/-- At repaired `x'(v) = (-1/2, -(1 + 4*v)/8, v + 1/2)` (`v > 0`), `clr(x'(v)) = 1/2`
(`Ex 4.11(b)`, Erratum 8). -/
theorem modGalaga_x_clearance {v : ℝ} (hv : 0 < v) :
    clearance modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ))
      (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]) = 1 / 2 := by
  refine le_antisymm ?_ ?_
  · rw [clearance_def]; refine (iInf_le _ ⟨!₂[-1, 0, v], by simp [mem_modGalagaObst_iff]⟩).trans ?_
    simpa [trajCost_unitCost, ofReal_half] using
      costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ)) (modGalaga_corner_traj hv)
  · rw [clearance_def, ← ofReal_half]
    refine le_iInf fun ⟨y, hy⟩ ↦ modGalaga_costDist_ge fun hπ ↦ ?_
    have hb := modGalaga_unconstrained_bounds hπ.unconstrained _ ⟨hπ.unconstrained.nonneg, le_rfl⟩
    simp only [hπ.unconstrained.end_eq, Fin.isValue, Matrix.cons_val_zero, abs_le] at hb
    rcases modGalaga_obst_coord hy with ⟨_, h | h⟩ | ⟨_, h | h⟩ <;> linarith [hb.1.1, hb.1.2]

/-- `y₀ = (-1, 0, v)` belongs to `witnessSet` of `x'(v)` (`Ex 4.11(b)`, Erratum 8). -/
theorem modGalaga_x_mem_witnessSet {v : ℝ} (hv : 0 < v) :
    (!₂[-1, 0, v]) ∈ witnessSet modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ))
      (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]) := by
  rw [mem_witnessSet_iff]; refine ⟨?_, le_antisymm ?_ ?_⟩
  · rw [frontier_eq_closure_inter_closure, modGalagaObst_isClosed.closure_eq]
    exact ⟨by simp,
      by simpa [freeSpace_def] using (modGalaga_corner_traj hv).mem_closure_freeSpace_right⟩
  · rw [modGalaga_x_clearance hv]
    simpa [trajCost_unitCost, ofReal_half] using
      costDist_le_of_isAdmissibleTraj (ψ := fun _ ↦ (1 : ℝ)) (modGalaga_corner_traj hv)
  · rw [clearance_def]
    exact iInf_le (fun y : modGalagaObst ↦ costDist modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ))
      (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]) y) ⟨!₂[-1, 0, v], by simp [mem_modGalagaObst_iff]⟩

/-- Repaired `x'(v)` lies in `waveEnvelope` for all `v > 0` (`Ex 4.11(b)`, Erratum 8). -/
theorem modGalaga_x_mem_waveEnvelope {v : ℝ} (hv : 0 < v) :
    (!₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]) ∈
      waveEnvelope modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ)) := by
  let x' : E3 := !₂[-1 / 2, -(1 + 4 * v) / 8, v + 1 / 2]
  have hx'_free : x' ∈ freeSpace modGalagaObst := by
    rw [freeSpace_modGalagaObst, mem_modGalagaFree_iff]
    simp only [x', Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact Or.inl ⟨⟨by norm_num, by norm_num⟩, by linarith⟩
  rw [← not_continuousAt_clearance_iff_mem_waveEnvelope modGalaga_standingHypotheses
    modGalagaObst_isClosed (unitCost_isStateOnly E3).hasConvexVelRunningCost hx'_free]
  intro hcont
  have htnd : Tendsto (fun δ : ℝ ↦ (!₂[-1 / 2 + δ, -(1 + 4 * v) / 8, v + 1 / 2] : E3))
      (𝓝[>] 0) (𝓝 x') := by
    rw [show (fun δ : ℝ ↦ (!₂[-1 / 2 + δ, -(1 + 4 * v) / 8, v + 1 / 2] : E3)) =
      fun δ ↦ x' + δ • !₂[1, 0, 0] from by ext δ i; fin_cases i <;> simp [x']]
    exact tendsto_add_smul_nhdsGT _ _
  have hlt_min : (1 / 2 : ℝ) < min (1 / 2 + 2 * v) 2 := lt_min (by linarith) (by norm_num)
  have hev1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      clearance modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ))
        (!₂[-1 / 2 + δ, -(1 + 4 * v) / 8, v + 1 / 2]) < ENNReal.ofReal (min (1 / 2 + 2 * v) 2) :=
    (hcont.tendsto.comp htnd) (Iio_mem_nhds (by
      rw [modGalaga_x_clearance hv, ← ofReal_half]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt_min))
  have hev2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ENNReal.ofReal (min (1 / 2 + 2 * v) 2) ≤
      clearance modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ))
        (!₂[-1 / 2 + δ, -(1 + 4 * v) / 8, v + 1 / 2]) :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 4)) fun δ hδ ↦ by
      rw [clearance_def]; refine le_iInf fun ⟨y, hy⟩ ↦ modGalaga_costDist_ge fun {T π} hπ ↦ ?_
      have hb := modGalaga_unconstrained_bounds hπ.unconstrained T
        ⟨hπ.unconstrained.nonneg, le_rfl⟩
      simp only [hπ.unconstrained.end_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, abs_le] at hb
      have hfac : -(1 + 4 * v) / 8 + (v + 1 / 2) * T - T ^ 2 / 2 =
          (T - 1 / 2) * (1 / 2 + 2 * v - T) / 2 := by ring
      rcases modGalaga_obst_coord hy with ⟨_, hy0 | hy0⟩ | ⟨_, hy0 | hy0⟩
      · have hT_gt : 1 / 2 < T := by linarith [hb.1.1, hδ.1]
        have hprod : (T - 1 / 2) * (1 / 2 + 2 * v - T) / 2 ≤ 0 := by linarith [hb.2.2, hfac]
        exact (min_le_left _ _).trans (by nlinarith)
      · exact (min_le_right _ _).trans (by linarith [hb.1.2, hδ.2])
      · exact (min_le_right _ _).trans (by linarith [hb.1.1, hδ.1])
      · exact (min_le_right _ _).trans (by linarith [hb.1.2, hδ.2])
  obtain ⟨δ, hδ1, hδ2⟩ := (hev1.and hev2).exists; exact (not_le.mpr hδ1) hδ2

/-- For every `v > 0`, `y₀ = (-1, 0, v)` is an envelope generator in Generalized Galaga
(`Ex 4.11(b)`, L1194–1262, Erratum 8 repair). -/
theorem modGalaga_isEnvelopeGenerator :
    ∀ v > (0 : ℝ),
      IsEnvelopeGenerator modGalagaF modGalagaObst (fun _ ↦ (1 : ℝ)) (!₂[-1, 0, v]) :=
  fun _ hv ↦ isEnvelopeGenerator_of_optimal_half_unitCost modGalaga_standingHypotheses
    modGalagaObst_isClosed (unitCost_isStateOnly E3).hasConvexVelRunningCost trajCost_unitCost
    (modGalaga_x_mem_waveEnvelope hv) (modGalaga_x_mem_witnessSet hv) (modGalaga_corner_traj hv)
    (modGalaga_x_clearance hv)

end GeneralizedGalaga

/-! ## 3. Isolated Obstacle Points (`Ex 4.14(a)`, L1502–1519, Erratum 5 repair) -/

section IsolatedObstacle

private lemma minimalHamiltonian_neg_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F : E → Set E) (y₀ ξ : E) :
    minimalHamiltonian (fun z ↦ -F z) y₀ (-ξ) = minimalHamiltonian F y₀ ξ := by
  rw [minimalHamiltonian_def, minimalHamiltonian_def]; congr 1; ext r; simp only [Set.mem_image,
    Set.mem_neg]; exact ⟨fun ⟨v, hv, h⟩ ↦ ⟨-v, hv, by simpa using h⟩, fun ⟨v, hv, h⟩ ↦
    ⟨-v, by simpa using hv, by simpa using h⟩⟩

private lemma dist_target_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y₀ ξ : E} {r : ℝ} (hr : 0 ≤ r) (hξ : ξ ≠ 0) : dist (y₀ + (r / ‖ξ‖) • ξ) y₀ = r := by
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hξ)]

private lemma starBall_subset_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {y₀ ξ : E} {R₀ : ℝ} (hξ : ξ ≠ 0) (hR₀ : 0 < R₀) :
    Metric.ball (y₀ + ((R₀ / 3) / ‖ξ‖) • ξ) (R₀ / 3) ⊆ Metric.ball y₀ R₀ := fun z hz ↦ by
  have hd := dist_target_eq (y₀ := y₀) (r := R₀ / 3) (by positivity) hξ
  rw [Metric.mem_ball] at hz ⊢; linarith [dist_triangle z (y₀ + ((R₀ / 3) / ‖ξ‖) • ξ) y₀]

private lemma starBall_subset_freeSpace_of_isolated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Xobst : Set E} {y₀ ξ : E} {R₀ : ℝ} (hξ : ξ ≠ 0) (hR₀ : 0 < R₀)
    (hiso : Metric.ball y₀ R₀ ∩ Xobst = {y₀}) :
    Metric.ball (y₀ + ((R₀ / 3) / ‖ξ‖) • ξ) (R₀ / 3) ⊆ freeSpace Xobst := fun z hz ↦ by
  have hd := dist_target_eq (y₀ := y₀) (r := R₀ / 3) (by positivity) hξ
  have hz_ne : z ≠ y₀ := fun heq ↦ by
    rw [heq, Metric.mem_ball, dist_comm, hd] at hz; exact lt_irrefl (R₀ / 3) hz
  exact mem_freeSpace_iff.mpr fun ho ↦
    hz_ne (Set.mem_singleton_iff.mp (hiso.subset ⟨starBall_subset_ball hξ hR₀ hz, ho⟩))

/-- `Ex 4.14(a)` (`L1502–1519`, Erratum 5 repair `2 ≤ Module.finrank ℝ E`):
an isolated obstacle point `y₀ ∈ Xobst` with `0 < minimalHamiltonian F y₀ ξ` is an envelope
generator. -/
theorem isEnvelopeGenerator_of_isolated_obstacle {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (hdim : 2 ≤ Module.finrank ℝ E)
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {y₀ ξ : E}
    (hy₀ : y₀ ∈ Xobst) (hiso : ∃ r > (0 : ℝ), Metric.ball y₀ r ∩ Xobst = {y₀})
    (hpos : 0 < minimalHamiltonian F y₀ ξ) : IsEnvelopeGenerator F Xobst ψ y₀ := by
  obtain ⟨R₀, hR₀, hball_iso⟩ := hiso
  have hrank : (1 : Cardinal) < Module.rank ℝ E := by
    rw [← Module.finrank_eq_rank']; exact (Nat.one_lt_cast (α := Cardinal)).mpr (by omega)
  have hξ : ξ ≠ 0 := ne_zero_of_minimalHamiltonian_pos hF.marchaud hpos
  let rStar : ℝ := R₀ / 3; have hrStar : 0 < rStar := by positivity
  have hball_fwd := starBall_subset_freeSpace_of_isolated hξ hR₀ hball_iso
  have hy₀_fr : y₀ ∈ frontier Xobst := by
    rw [frontier_eq_closure_inter_closure, hX.closure_eq]
    refine ⟨hy₀, Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
    obtain ⟨z, hz_ball, hz_ne⟩ :=
      (TauCeti.isConnected_ball_sdiff_singleton hrank y₀ (lt_min hε hR₀)).nonempty
    exact ⟨z, fun ho ↦ hz_ne (Set.mem_singleton_iff.mp (hball_iso.subset
      ⟨Metric.ball_subset_ball (min_le_right _ _) hz_ball, ho⟩)),
      dist_comm z y₀ ▸ Metric.ball_subset_ball (min_le_left _ _) hz_ball⟩
  have hH1 : EnvGenH1At F Xobst ψ y₀ ξ rStar := envGenH1At_iff.mpr ⟨hy₀_fr, hrStar, hpos,
    fun z ⟨hz_star, hz_fr⟩ ↦
      absurd (hX.frontier_subset hz_fr) (mem_freeSpace_iff.mp (hball_fwd hz_star))⟩
  have hH2 : EnvGenH2 Xobst y₀ := envGenH2_iff.mpr ⟨R₀, hR₀, fun r hr ↦ by
    have heq : Metric.ball y₀ r ∩ freeSpace Xobst = Metric.ball y₀ r \ {y₀} := by
      ext z; simp only [Set.mem_inter_iff, mem_freeSpace_iff, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hb, hno⟩ ↦ ⟨hb, fun h ↦ hno (h ▸ hy₀)⟩, fun ⟨hb, hne⟩ ↦ ⟨hb, fun ho ↦
        hne (Set.mem_singleton_iff.mp (hball_iso.subset ⟨Metric.ball_subset_ball hr.2.le hb, ho⟩))⟩⟩
    rw [heq]; exact TauCeti.isConnected_ball_sdiff_singleton hrank y₀ hr.1⟩
  have hrev : ∀ ρ > (0 : ℝ), (reverseReach F Xobst ψ y₀ ρ ∩ freeSpace Xobst).Nonempty := by
    intro ρ hρ; have hF_neg := hF.neg
    have hpos_neg : 0 < minimalHamiltonian (fun z ↦ -F z) y₀ (-ξ) := by
      rwa [minimalHamiltonian_neg_eq]
    have hball_neg := starBall_subset_freeSpace_of_isolated (neg_ne_zero.mpr hξ) hR₀ hball_iso
    obtain ⟨tStar, htStar, hpen⟩ := uniformPenetration hF_neg hpos_neg hrStar
    obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
      (isCompact_closedBall y₀ R₀)
    obtain ⟨pMax, _, hpMax⟩ := ((isCompact_closedBall y₀ R₀).prod
      (isCompact_closedBall (0 : E) M)).exists_isMaxOn
      ⟨(y₀, 0), Metric.mem_closedBall_self hR₀.le, Metric.mem_closedBall_self hM0⟩
      hψ.unifPos.continuous.continuousOn
    have hψMax : 0 < ψ pMax := hψ.unifPos.hasPosRunningCost.pos pMax
    let T : ℝ := min tStar (ρ / (2 * ψ pMax))
    have hT_pos : 0 < T := lt_min htStar (div_pos hρ (by positivity))
    obtain ⟨w, σ, hσ⟩ := exists_unconstrainedTraj_of_nonneg hF_neg y₀ hT_pos.le
    have hσ_free (s : ℝ) (hs : s ∈ Set.Ioc 0 T) : σ s ∈ freeSpace Xobst := by
      obtain ⟨ηStar, hη, hη_pen⟩ := hpen s ⟨hs.1, hs.2.trans (min_le_left _ _)⟩
      exact hball_neg (Metric.ball_subset_ball (mul_le_of_le_one_left hrStar.le hη.2.le)
        (hη_pen hσ hs.2))
    let π : ℝ → E := fun t ↦ σ (T - t)
    have hπ_un : IsUnconstrainedTraj F w y₀ T π := IsUnconstrainedTraj.mk hT_pos.le
      (by simp [π, hσ.end_eq]) (by simp [π, hσ.start_eq])
      ((ODE.isNonautDiffInclusionSolOn_timeReverse hT_pos.le).mpr
        (by simpa only [π, sub_sub_cancel] using hσ.sol))
    have hπ_cl : ∀ t ∈ Set.Icc 0 T, π t ∈ closure (freeSpace Xobst) := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · dsimp only [π]; rw [sub_self, hσ.start_eq]; rw [frontier_eq_closure_inter_closure] at hy₀_fr
        simpa [freeSpace_def] using hy₀_fr.2
      · exact subset_closure (hσ_free (T - t) ⟨sub_pos.mpr ht_lt, sub_le_self T ht.1⟩)
    have hπ_K : ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.closedBall y₀ R₀ := fun t ht ↦ by
      rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
      · simpa [π, hσ.start_eq] using Metric.mem_closedBall_self (x := y₀) hR₀.le
      · obtain ⟨ηStar, hη, hη_pen⟩ :=
          hpen (T - t) ⟨sub_pos.mpr ht_lt, (sub_le_self T ht.1).trans (min_le_left _ _)⟩
        exact Metric.ball_subset_closedBall (starBall_subset_ball (neg_ne_zero.mpr hξ) hR₀
          (Metric.ball_subset_ball (mul_le_of_le_one_left hrStar.le hη.2.le)
            (hη_pen hσ (sub_le_self T ht.1))))
    obtain ⟨v_π, hv_π, hrep_π, hae_π⟩ := hπ_un.sol
    have hcost_le : trajCost ψ T π ≤ ψ pMax * T := by
      have hbd : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 T)), ψ (π t, v_π t) ≤ ψ pMax := by
        filter_upwards [hae_π, ae_restrict_mem measurableSet_Icc] with t ht htI
        exact hpMax ⟨hπ_K t htI,
          by simpa [Metric.mem_closedBall, dist_zero_right] using hM (π t) (hπ_K t htI) _ ht⟩
      rw [trajCost_eq_integral_vel hT_pos.le hv_π hrep_π hae_π]
      exact (intervalIntegral.integral_mono_ae_restrict hT_pos.le
        (hπ_un.intervalIntegrable_cost hF hψ.unifPos.continuous hv_π hrep_π hae_π)
        intervalIntegrable_const hbd).trans_eq
        (by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm])
    have hcost_lt : trajCost ψ T π < ρ := by
      have h2 : ψ pMax * (ρ / (2 * ψ pMax)) = ρ / 2 := by field_simp [hψMax.ne']
      linarith [mul_le_mul_of_nonneg_left (min_le_right tStar (ρ / (2 * ψ pMax))) hψMax.le]
    exact ⟨w, mem_reverseReach_iff.mpr ((costDist_le_of_isAdmissibleTraj
      (IsAdmissibleTraj.mk hπ_un hπ_cl)).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hρ).mpr hcost_lt)),
      hσ.end_eq ▸ hσ_free T ⟨hT_pos, le_rfl⟩⟩
  exact isEnvelopeGenerator_of_starBall_subset_freeSpace hF hX hψ hH1 hH2 hball_fwd hrev

private lemma isolated_traj_stay_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F) {ψ : E × E → ℝ}
    (hψ : HasPosRunningCost ψ) {y₀ x w : E} {R₀ M : ℝ} (hR₀ : 0 < R₀) (hM0 : 0 ≤ M)
    (hM : ∀ z ∈ Metric.closedBall y₀ R₀, ∀ v ∈ F z, ‖v‖ ≤ M) {p₀ : E × E}
    (hp₀ : ∀ q ∈ Metric.closedBall y₀ R₀ ×ˢ Metric.closedBall (0 : E) M, ψ p₀ ≤ ψ q)
    (hx : dist x y₀ < R₀ / 2) {T : ℝ} {π : ℝ → E} (hπ : IsUnconstrainedTraj F x w T π)
    (hc : trajCost ψ T π < ψ p₀ * ((R₀ / 2) / (M + 1))) :
    ∀ t ∈ Set.Icc 0 T, π t ∈ Metric.ball y₀ R₀ := fun t ht ↦ by_contra fun hnot ↦ by
  rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
  let S : Set ℝ := {s ∈ Set.Icc 0 t | ‖π s - y₀‖ = R₀}
  have hSb : BddBelow S := ⟨0, fun _ h ↦ h.1.1⟩
  have hcf : ContinuousOn (fun s ↦ ‖π s - y₀‖) (Set.Icc 0 t) :=
    ((hπ.continuousOn.mono (Set.Icc_subset_Icc_right ht.2)).sub continuousOn_const).norm
  have hx_R₀ : ‖x - y₀‖ < R₀ / 2 := dist_eq_norm x y₀ ▸ hx
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := intermediate_value_Icc ht.1 hcf ⟨by rw [hπ.start_eq]; linarith, hnot⟩
  have hs₀ : sInf S ∈ S := (hcf.preimage_isClosed_of_isClosed isClosed_Icc
    isClosed_singleton).csInf_mem ⟨s₁, hs₁, hs₁_eq⟩ hSb
  have hs₀_T : sInf S ≤ T := hs₀.1.2.trans ht.2
  have hs₀_gt : 0 < sInf S := lt_of_le_of_ne hs₀.1.1 fun h0 ↦ by
    have h := hs₀.2; rw [← h0, hπ.start_eq] at h; linarith
  have hs₀_ball : ∀ s ∈ Set.Icc 0 (sInf S), π s ∈ Metric.closedBall y₀ R₀ := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; by_contra hgt; push Not at hgt
    have hs_lt : s < sInf S := lt_of_le_of_ne hs.2 fun heq ↦ by linarith [heq ▸ hs₀.2]
    obtain ⟨s', hs', hs'_eq⟩ := intermediate_value_Icc hs.1
      (hcf.mono (Set.Icc_subset_Icc_right (hs.2.trans hs₀.1.2)))
      ⟨by rw [hπ.start_eq]; linarith, hgt.le⟩
    exact (not_lt.mpr (csInf_le hSb ⟨⟨hs'.1, hs'.2.trans (hs.2.trans hs₀.1.2)⟩, hs'_eq⟩))
      (hs'.2.trans_lt hs_lt)
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have hsub : Set.Icc 0 (sInf S) ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right hs₀_T
  have hsub_u : Set.uIcc 0 (sInf S) ⊆ Set.uIcc 0 T := by
    rw [uIcc_of_le hs₀_gt.le, uIcc_of_le hπ.nonneg]; exact hsub
  have hint_n : ‖π (sInf S) - x‖ ≤ M * sInf S := by
    rw [show π (sInf S) - x = ∫ u in (0 : ℝ)..(sInf S), v u by
      rw [hrep (sInf S) ⟨hs₀.1.1, hs₀_T⟩, hπ.start_eq]; abel]
    have hbd_v : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 (sInf S))), ‖v s‖ ≤ M :=
      (ae_restrict_of_ae_restrict_of_subset hsub hae).mp
        ((ae_restrict_mem measurableSet_Icc).mono fun s hsI hs ↦ hM (π s) (hs₀_ball s hsI) _ hs)
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using
      (intervalIntegral.norm_integral_le_integral_norm hs₀_gt.le).trans
        (intervalIntegral.integral_mono_ae_restrict hs₀_gt.le (hv.mono_set hsub_u).norm
          intervalIntegrable_const hbd_v)
  have hnorm_diff : R₀ / 2 ≤ M * sInf S := by
    have htri := norm_sub_norm_le (π (sInf S) - y₀) (x - y₀)
    rw [sub_sub_sub_cancel_right] at htri; linarith [hs₀.2]
  have hs₀_ge : (R₀ / 2) / (M + 1) ≤ sInf S :=
    (div_le_iff₀ (by positivity : 0 < M + 1)).mpr (by nlinarith)
  have hbd_ψ : ∀ᵐ u ∂(volume.restrict (Set.Icc 0 (sInf S))), ψ p₀ ≤ ψ (π u, v u) := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hae,
      ae_restrict_mem measurableSet_Icc] with u hu huI
    exact hp₀ _ ⟨hs₀_ball u huI,
      by simpa [Metric.mem_closedBall, dist_zero_right] using hM (π u) (hs₀_ball u huI) _ hu⟩
  have h1 := intervalIntegral.integral_mono_ae_restrict hs₀_gt.le intervalIntegrable_const
    ((hπ.intervalIntegrable_cost hF hψ.continuous hv hrep hae).mono_set hsub_u) hbd_ψ
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm,
    ← trajCost_eq_integral_vel_of_le hs₀_gt.le hs₀_T hv hrep hae] at h1
  have hcost_ge := (mul_le_mul_of_nonneg_left hs₀_ge (hψ.pos p₀).le).trans h1
  linarith [trajCost_mono hF hψ.continuous (fun p ↦ (hψ.pos p).le) hπ hs₀_gt.le hs₀_T le_rfl]

/-- Local wave/reverse-reach identity near an isolated obstacle point (`Ex 4.14(a)`, L1517–1518):
for `r, ρ > 0` sufficiently small,
`waveSet F Xobst ψ ρ ∩ Metric.ball y₀ r = (reverseReach F Xobst ψ y₀ ρ ∩ Metric.ball y₀ r) \ {y₀}`.
-/
theorem waveSet_inter_ball_eq_reverseReach_of_isolated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {y₀ : E}
    (hy₀ : y₀ ∈ Xobst) (hiso : ∃ r > (0 : ℝ), Metric.ball y₀ r ∩ Xobst = {y₀}) :
    ∃ r₀ > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ ρ ∈ Set.Ioo (0 : ℝ) ρ₀,
      waveSet F Xobst ψ ρ ∩ Metric.ball y₀ r =
        (reverseReach F Xobst ψ y₀ ρ ∩ Metric.ball y₀ r) \ {y₀} := by
  obtain ⟨R₀, hR₀, hball_iso⟩ := hiso
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact
    (isCompact_closedBall y₀ R₀)
  obtain ⟨p₀, _, hp₀⟩ := ((isCompact_closedBall y₀ R₀).prod
    (isCompact_closedBall (0 : E) M)).exists_isMinOn
    ⟨(y₀, 0), Metric.mem_closedBall_self hR₀.le, Metric.mem_closedBall_self hM0⟩
    hψ.continuous.continuousOn
  let ρ₀ : ℝ := ψ p₀ * ((R₀ / 2) / (M + 1))
  refine ⟨R₀ / 2, half_pos hR₀, ρ₀, mul_pos (hψ.pos p₀) (div_pos (half_pos hR₀) (by positivity)),
    fun r hr ρ hρ ↦ Set.ext fun x ↦ ?_⟩
  simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
    mem_waveSet_iff, mem_reverseReach_iff, mem_freeSpace_iff]
  constructor
  · rintro ⟨⟨hx_not, hclr⟩, hx_ball⟩
    refine ⟨⟨?_, hx_ball⟩, fun heq ↦ hx_not (heq ▸ hy₀)⟩
    rw [clearance_def, iInf_lt_iff] at hclr; obtain ⟨⟨w, hw⟩, hw_dist⟩ := hclr
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt hw_dist
    have hstay := isolated_traj_stay_in_ball hF hψ hR₀ hM0 hM (fun _ hq ↦ hp₀ hq)
      ((Metric.mem_ball.mp hx_ball).trans hr.2) hπ.unconstrained
      (((ENNReal.ofReal_lt_ofReal_iff hρ.1).mp hc).trans hρ.2)
    have hT_mem := hstay T ⟨hπ.unconstrained.nonneg, le_rfl⟩
    rw [hπ.unconstrained.end_eq] at hT_mem
    exact (Set.mem_singleton_iff.mp (hball_iso.subset ⟨hT_mem, hw⟩)) ▸ hw_dist
  · rintro ⟨⟨hdist, hx_ball⟩, hx_ne⟩
    refine ⟨⟨fun hx_obst ↦ hx_ne (Set.mem_singleton_iff.mp (hball_iso.subset
      ⟨Metric.ball_subset_ball (hr.2.le.trans (half_le_self hR₀.le)) hx_ball, hx_obst⟩)), ?_⟩,
      hx_ball⟩
    rw [clearance_def]
    exact (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w) ⟨y₀, hy₀⟩).trans_lt hdist

/-- Local frontier agreement between `waveSet` and `reverseReach` near an isolated obstacle point
(`Ex 4.14(a)`, Approach 2 bridge L1515–1518). -/
theorem frontier_waveSet_inter_ball_eq_of_isolated {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [ProperSpace E] {F : E → Set E} (hF : StandingHypotheses F)
    {Xobst : Set E} {ψ : E × E → ℝ} (hψ : HasPosRunningCost ψ) {y₀ : E}
    (hy₀ : y₀ ∈ Xobst) (hiso : ∃ r > (0 : ℝ), Metric.ball y₀ r ∩ Xobst = {y₀}) :
    ∃ r₀ > (0 : ℝ), ∃ ρ₀ > (0 : ℝ), ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ ρ ∈ Set.Ioo (0 : ℝ) ρ₀,
      frontier (waveSet F Xobst ψ ρ) ∩ (Metric.ball y₀ r \ {y₀}) =
        frontier (reverseReach F Xobst ψ y₀ ρ) ∩ (Metric.ball y₀ r \ {y₀}) := by
  obtain ⟨r₀, hr₀, ρ₀, hρ₀, heq⟩ :=
    waveSet_inter_ball_eq_reverseReach_of_isolated hF hψ hy₀ hiso
  refine ⟨r₀, hr₀, ρ₀, hρ₀, fun r hr ρ hρ ↦ ?_⟩
  let U : Set E := Metric.ball y₀ r \ {y₀}
  have hU : IsOpen U := isOpen_ball.sdiff isClosed_singleton
  have hU_eq : waveSet F Xobst ψ ρ ∩ U = reverseReach F Xobst ψ y₀ ρ ∩ U := by
    have hsub : waveSet F Xobst ψ ρ ∩ Metric.ball y₀ r = waveSet F Xobst ψ ρ ∩ U := by
      ext x; simp only [U, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        mem_waveSet_iff, mem_freeSpace_iff]
      exact ⟨fun ⟨⟨hn, hc⟩, hb⟩ ↦ ⟨⟨hn, hc⟩, hb, fun heq ↦ hn (heq ▸ hy₀)⟩,
        fun ⟨h1, hb, _⟩ ↦ ⟨h1, hb⟩⟩
    rw [← hsub, heq r hr ρ hρ]; ext x; simp [U, and_assoc]
  have hfr_cl {A B : Set E} (hAB : A ∩ U = B ∩ U) {x : E} (hxU : x ∈ U) (hxA : x ∈ closure A) :
      x ∈ closure B := mem_closure_iff_nhds.mpr fun V hV ↦ by
    obtain ⟨z, hzV, hzA⟩ := mem_closure_iff_nhds.mp hxA _ (Filter.inter_mem hV (hU.mem_nhds hxU))
    exact ⟨z, hzV.1, (hAB ▸ show z ∈ A ∩ U from ⟨hzA, hzV.2⟩).1⟩
  have hU_compl : (waveSet F Xobst ψ ρ)ᶜ ∩ U = (reverseReach F Xobst ψ y₀ ρ)ᶜ ∩ U := by
    ext x; have h := congrArg (x ∈ ·) hU_eq; simp only [Set.mem_inter_iff, Set.mem_compl_iff] at h ⊢
    tauto
  ext x; simp only [Set.mem_inter_iff, frontier_eq_closure_inter_closure]
  exact ⟨fun ⟨⟨h1, h2⟩, hxU⟩ ↦ ⟨⟨hfr_cl hU_eq hxU h1, hfr_cl hU_compl hxU h2⟩, hxU⟩,
    fun ⟨⟨h1, h2⟩, hxU⟩ ↦ ⟨⟨hfr_cl hU_eq.symm hxU h1, hfr_cl hU_compl.symm hxU h2⟩, hxU⟩⟩

end IsolatedObstacle

end Papers.arxiv_2208_07488

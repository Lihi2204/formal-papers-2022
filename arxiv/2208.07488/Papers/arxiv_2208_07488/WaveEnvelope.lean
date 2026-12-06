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
public import Papers.arxiv_2208_07488.IntrinsicClearance

import Papers.arxiv_2208_07488.CostProperties

/-!
# Propagating Waves and the Wave Envelope for `arXiv:2208.07488`

Formalizes Section 5.1 (`sec:CLRDisc`, L961–1097) of *Kinodynamic Control Systems and
Discontinuities in Clearance* (`arXiv:2208.07488` v1).

## Main declarations

- `waveSet_eq_iUnion_reverseReach_inter_freeSpace`: repaired wave-set union representation
  (`Def:WaveEnvelope`).
- `mem_frontier_waveSet_of_clearance`: every finite-clearance state `x ∈ freeSpace Xobst` lies on
  the wave frontier `frontier (waveSet F Xobst ψ (clearance F Xobst ψ x).toReal)`.
- `rhoMin_eq_clearance`: `rhoMin F Xobst ψ x = clearance F Xobst ψ x` on `freeSpace Xobst`
  (`rem:Envelope(c)`).
- `waveEnvelope_compl_mem_interior`: off-envelope wave-interior characterization
  (`rem:Envelope(a)`).
- `mem_frontier_waveSet_of_mem_waveEnvelope`: persistent wave boundary on `waveEnvelope`
  (`rem:Envelope(b)`).
- `not_continuousAt_clearance_iff_mem_waveEnvelope`: characterization of free-space
  discontinuities of `clearance` as `waveEnvelope` (`thm:DiscontinuousOnE`).
- `jump_discontinuous_along_admissibleTraj`: jump discontinuities of `clearance` along admissible
  trajectories (`cor:JumpDiscontinuousOnTrajectories`).
- `mem_waveEnvelope_along_optimal_witness_traj`: persistence of `waveEnvelope` backward along
  optimal witness trajectories (`thm:EAlongTrajectories`).

## Source correspondence

- `DiscontinuousClearance_ArxivVersion_Aug15_2022.tex`
  (`sec:CLRDisc`, L961–1097):
  - `Def:WaveEnvelope` (L964): `waveSet_eq_iUnion_reverseReach_inter_freeSpace`.
  - `rem:Envelope` (L982–993): `waveEnvelope_compl_mem_interior`,
    `mem_frontier_waveSet_of_mem_waveEnvelope`, `rhoMin_eq_clearance`.
  - `thm:DiscontinuousOnE` (L1003–1037): `not_continuousAt_clearance_iff_mem_waveEnvelope`.
  - `cor:JumpDiscontinuousOnTrajectories` (L1044–1057):
    `jump_discontinuous_along_admissibleTraj`.
  - `thm:EAlongTrajectories` (L1064–1096): `mem_waveEnvelope_along_optimal_witness_traj`.

## Formalization Notes

- `Def:WaveEnvelope` (L964) requires intersecting `⋃ y ∈ frontier Xobst, reverseReach F Xobst ψ y ρ`
  with `freeSpace Xobst`, since `reverseReach` includes boundary points in `Xobst`.
- `rem:Envelope(c)` (L991) holds on `freeSpace Xobst` rather than all of `E`, because obstacle
  points (both interior obstacle points and shelf points on `frontier Xobst`) satisfy
  `clearance = 0` while lying outside `frontier (waveSet ρ)` for small `ρ > 0`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Propagating Waves, Arrival Radii, and Envelope Properties -/

section WaveProperties

/-- Repaired `Def:WaveEnvelope` (L964): `W_ρ = (⋃ y ∈ ∂Xobst, R_ρ(y)) ∩ Xfree`. -/
theorem waveSet_eq_iUnion_reverseReach_inter_freeSpace
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Set E) {Xobst : Set E} (hX : IsClosed Xobst) (ψ : E × E → ℝ) (ρ : ℝ) :
    waveSet F Xobst ψ ρ =
      (⋃ y ∈ frontier Xobst, reverseReach F Xobst ψ y ρ) ∩ freeSpace Xobst := by
  ext x
  simp only [mem_waveSet_iff, mem_inter_iff, mem_iUnion₂, mem_reverseReach_iff]
  constructor
  · rintro ⟨hx_free, hclr⟩
    rw [clearance_def, iInf_lt_iff] at hclr
    obtain ⟨⟨y, hy_obst⟩, hy_dist⟩ := hclr
    obtain ⟨_, _, hπ, _⟩ := exists_isAdmissibleTraj_of_costDist_lt hy_dist
    have hy_fr : y ∈ frontier Xobst := by
      rw [frontier_eq_closure_inter_closure]
      refine ⟨subset_closure hy_obst, ?_⟩
      simpa [freeSpace_def] using hπ.mem_closure_freeSpace_right
    exact ⟨⟨y, hy_fr, hy_dist⟩, hx_free⟩
  · rintro ⟨⟨y, hy_fr, hy_dist⟩, hx_free⟩
    refine ⟨hx_free, ?_⟩
    rw [clearance_def]
    exact (iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w)
      ⟨y, hX.frontier_subset hy_fr⟩).trans_lt hy_dist

private lemma mem_interior_compl_waveSet_of_lt_clearance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E} {ρ : ℝ}
    (hlt : ENNReal.ofReal ρ < clearance F Xobst ψ x) :
    x ∈ interior (waveSet F Xobst ψ ρ)ᶜ := by
  have hnhd := lowerSemicontinuous_clearance hF hX hψ x (ENNReal.ofReal ρ) hlt
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhd fun z hz hz_mem ↦ ?_)
  exact (not_le.mpr (mem_waveSet_iff.mp hz_mem).2) (le_of_lt hz)

/-- Every `x ∈ freeSpace Xobst` with `clr(x) < ⊤` has positive real clearance `ρ := clr(x).toReal`
and lies on the frontier of `waveSet F Xobst ψ ρ`. -/
theorem mem_frontier_waveSet_of_clearance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hx : x ∈ freeSpace Xobst) (hclr : clearance F Xobst ψ x < ⊤) :
    0 < (clearance F Xobst ψ x).toReal ∧
      x ∈ frontier (waveSet F Xobst ψ (clearance F Xobst ψ x).toReal) := by
  have hψ_pos := hψ.unifPos.hasPosRunningCost
  have hψ_cont := hψ.unifPos.continuous
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.unifPos.exists_pos_le
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hψ_ge p)
  have hclr_pos : 0 < clearance F Xobst ψ x := clearance_pos_of_mem_freeSpace hF hX hψ_pos hx
  let ρ : ℝ := (clearance F Xobst ψ x).toReal
  have hρ_pos : 0 < ρ := ENNReal.toReal_pos hclr_pos.ne' hclr.ne
  have hρ_eq : ENNReal.ofReal ρ = clearance F Xobst ψ x := ENNReal.ofReal_toReal hclr.ne
  obtain ⟨y, hy⟩ := witnessSet_nonempty_of_clearance_lt_top hF hX hψ hclr
  obtain ⟨T, π, hπ, hopt⟩ := exists_optimal_isAdmissibleTraj_of_mem_witnessSet hF hψ hclr hy
  have hT_pos : 0 < T := hπ.unconstrained.nonneg.lt_of_ne' fun h0 ↦ by
    rw [h0, trajCost_zero, ENNReal.ofReal_zero] at hopt
    exact hclr_pos.ne hopt
  have hwave_t : ∀ t ∈ Set.Ioo 0 T, π t ∈ waveSet F Xobst ψ ρ := fun t ht ↦ by
    refine mem_waveSet_iff.mpr
      ⟨mem_freeSpace_of_optimal_lt hF Xobst hψ_pos hπ hopt ⟨ht.1.le, ht.2⟩, ?_⟩
    obtain ⟨hclr_t, hd_t, _, hadd_t⟩ := principle_of_optimality_clearance
      hF hX hψ_cont hψ_nn hclr hy hπ hopt ⟨ht.1.le, ht.2.le⟩
    have hcost_pos : 0 < trajCost ψ t π := by
      simpa [trajCost_zero] using trajCost_lt_of_lt hF hψ_pos hπ.unconstrained le_rfl ht.1 ht.2.le
    have hd_pos : 0 < costDist F Xobst ψ x (π t) := by
      rw [hd_t]
      exact ENNReal.ofReal_pos.mpr hcost_pos
    rw [hρ_eq, ← hadd_t]
    exact ENNReal.lt_add_right hclr_t.ne hd_pos.ne'
  have hx_cl : x ∈ closure (waveSet F Xobst ψ ρ) := by
    have hcont0 : ContinuousWithinAt π (Set.Icc 0 T) 0 :=
      hπ.continuousOn 0 ⟨le_rfl, hT_pos.le⟩
    have hnhds_le : 𝓝[>] (0 : ℝ) ≤ 𝓝[Set.Icc 0 T] 0 :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hT_pos) fun _ ht ↦
        ⟨ht.1.le, ht.2.le⟩)
    have htend : Tendsto π (𝓝[>] 0) (𝓝 x) := by
      simpa only [hπ.unconstrained.start_eq] using hcont0.tendsto.mono_left hnhds_le
    exact mem_closure_of_tendsto htend
      (Filter.eventually_of_mem (Ioo_mem_nhdsGT hT_pos) hwave_t)
  have hx_not : x ∉ waveSet F Xobst ψ ρ := fun hmem ↦ by
    have hlt := (mem_waveSet_iff.mp hmem).2
    rw [hρ_eq] at hlt
    exact lt_irrefl _ hlt
  refine ⟨hρ_pos, ?_⟩
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hx_cl, subset_closure hx_not⟩

/-- `rem:Envelope(c)` (repaired on `freeSpace Xobst`): `rhoMin F Xobst ψ x = clr(x)`. -/
theorem rhoMin_eq_clearance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E} (hx : x ∈ freeSpace Xobst) :
    rhoMin F Xobst ψ x = clearance F Xobst ψ x := by
  by_cases hclr : clearance F Xobst ψ x = ⊤
  · rw [rhoMin_of_clearance_eq_top hclr, hclr]
  · have hclr_lt : clearance F Xobst ψ x < ⊤ := lt_top_iff_ne_top.mpr hclr
    obtain ⟨hρ_pos, hx_fr⟩ := mem_frontier_waveSet_of_clearance hF hX hψ hx hclr_lt
    rw [rhoMin_def, ite_eq_right hclr]
    refine le_antisymm ?_ ?_
    · exact sInf_le ⟨(clearance F Xobst ψ x).toReal, hρ_pos,
        (ENNReal.ofReal_toReal hclr).symm, hx_fr⟩
    · refine le_sInf ?_
      rintro _ ⟨ρ, _, rfl, hfr⟩
      by_contra hlt
      rw [not_le] at hlt
      have hint := mem_interior_compl_waveSet_of_lt_clearance hF hX hψ hlt
      rw [interior_compl] at hint
      exact hint (frontier_subset_closure hfr)

private lemma rhoMin_le_rhoMax_of_clearance_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hx : x ∈ freeSpace Xobst) (hclr : clearance F Xobst ψ x < ⊤) :
    rhoMin F Xobst ψ x ≤ rhoMax F Xobst ψ x := by
  obtain ⟨hρ_pos, hx_fr⟩ := mem_frontier_waveSet_of_clearance hF hX hψ hx hclr
  rw [rhoMin_def, rhoMax_def, ite_eq_right hclr.ne, ite_eq_right hclr.ne]
  exact sInf_le_sSup ⟨clearance F Xobst ψ x, (clearance F Xobst ψ x).toReal, hρ_pos,
    (ENNReal.ofReal_toReal hclr.ne).symm, hx_fr⟩

/-- `rem:Envelope(a)`: off the wave envelope in `freeSpace Xobst`, `rhoMin = rhoMax = clr`,
smaller waves leave `x` in `interior (waveSet ρ)ᶜ`, and larger waves contain `x` in
`interior (waveSet ρ)`. -/
theorem waveEnvelope_compl_mem_interior
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hx : x ∈ freeSpace Xobst \ waveEnvelope F Xobst ψ) :
    rhoMin F Xobst ψ x = rhoMax F Xobst ψ x ∧
      rhoMin F Xobst ψ x = clearance F Xobst ψ x ∧
      (∀ ρ : ℝ, ENNReal.ofReal ρ < clearance F Xobst ψ x →
        x ∈ interior (waveSet F Xobst ψ ρ)ᶜ) ∧
      (∀ ρ : ℝ, 0 < ρ → clearance F Xobst ψ x < ENNReal.ofReal ρ →
        x ∈ interior (waveSet F Xobst ψ ρ)) := by
  have hx_free : x ∈ freeSpace Xobst := hx.1
  have hnot_lt : ¬ rhoMin F Xobst ψ x < rhoMax F Xobst ψ x := fun hlt ↦
    hx.2 (mem_waveEnvelope_iff.mpr ⟨hx_free, hlt⟩)
  have hmin_eq_clr : rhoMin F Xobst ψ x = clearance F Xobst ψ x :=
    rhoMin_eq_clearance hF hX hψ hx_free
  have hmin_eq_max : rhoMin F Xobst ψ x = rhoMax F Xobst ψ x := by
    by_cases hclr : clearance F Xobst ψ x = ⊤
    · rw [rhoMin_of_clearance_eq_top hclr, rhoMax_of_clearance_eq_top hclr]
    · exact le_antisymm (rhoMin_le_rhoMax_of_clearance_lt_top hF hX hψ hx_free
        (lt_top_iff_ne_top.mpr hclr)) (not_lt.mp hnot_lt)
  refine ⟨hmin_eq_max, hmin_eq_clr,
    fun ρ hlt ↦ mem_interior_compl_waveSet_of_lt_clearance hF hX hψ hlt, fun ρ hρ hlt ↦ ?_⟩
  have hclr_ne : clearance F Xobst ψ x ≠ ⊤ := fun htop ↦
    (not_lt_of_ge le_top) (htop ▸ hlt)
  by_contra hnot_int
  have hwave : x ∈ waveSet F Xobst ψ ρ := mem_waveSet_iff.mpr ⟨hx_free, hlt⟩
  have hx_fr : x ∈ frontier (waveSet F Xobst ψ ρ) :=
    ⟨subset_closure hwave, hnot_int⟩
  have hle_max : ENNReal.ofReal ρ ≤ rhoMax F Xobst ψ x := by
    rw [rhoMax_def, ite_eq_right hclr_ne]
    exact le_sSup ⟨ρ, hρ, rfl, hx_fr⟩
  rw [← hmin_eq_max, hmin_eq_clr] at hle_max
  exact (not_le.mpr hlt) hle_max

/-- `rem:Envelope(b)`: for `x ∈ waveEnvelope F Xobst ψ`, `x` lies on `frontier (waveSet ρ)`
whenever `rhoMin F Xobst ψ x ≤ ENNReal.ofReal ρ < rhoMax F Xobst ψ x`. -/
theorem mem_frontier_waveSet_of_mem_waveEnvelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hx : x ∈ waveEnvelope F Xobst ψ) :
    ∀ ρ : ℝ, rhoMin F Xobst ψ x ≤ ENNReal.ofReal ρ → ENNReal.ofReal ρ < rhoMax F Xobst ψ x →
      x ∈ frontier (waveSet F Xobst ψ ρ) := by
  intro ρ hmin_le hlt_max
  have hx_free : x ∈ freeSpace Xobst := (mem_waveEnvelope_iff.mp hx).1
  have hclr_ne : clearance F Xobst ψ x ≠ ⊤ := fun htop ↦ by
    have hlt := (mem_waveEnvelope_iff.mp hx).2
    rw [rhoMin_of_clearance_eq_top htop, rhoMax_of_clearance_eq_top htop] at hlt
    exact lt_irrefl _ hlt
  have hclr_lt : clearance F Xobst ψ x < ⊤ := lt_top_iff_ne_top.mpr hclr_ne
  have hmin_eq : rhoMin F Xobst ψ x = clearance F Xobst ψ x :=
    rhoMin_eq_clearance hF hX hψ hx_free
  have hclr_pos : 0 < clearance F Xobst ψ x :=
    clearance_pos_of_mem_freeSpace hF hX hψ.unifPos.hasPosRunningCost hx_free
  have hρ_pos : 0 < ρ := ENNReal.ofReal_pos.mp (hclr_pos.trans_le (hmin_eq ▸ hmin_le))
  obtain ⟨_, hc_fr⟩ := mem_frontier_waveSet_of_clearance hF hX hψ hx_free hclr_lt
  have hc_le_ρ : (clearance F Xobst ψ x).toReal ≤ ρ := by
    refine (ENNReal.ofReal_le_ofReal_iff hρ_pos.le).mp ?_
    rw [ENNReal.ofReal_toReal hclr_ne, ← hmin_eq]
    exact hmin_le
  have hsub_c : waveSet F Xobst ψ (clearance F Xobst ψ x).toReal ⊆ waveSet F Xobst ψ ρ :=
    fun z hz ↦ mem_waveSet_iff.mpr
      ⟨(mem_waveSet_iff.mp hz).1, (mem_waveSet_iff.mp hz).2.trans_le
        (ENNReal.ofReal_le_ofReal hc_le_ρ)⟩
  have hx_cl : x ∈ closure (waveSet F Xobst ψ ρ) :=
    closure_mono hsub_c (frontier_subset_closure hc_fr)
  rw [rhoMax_def, ite_eq_right hclr_ne, lt_sSup_iff] at hlt_max
  obtain ⟨r, ⟨μ, hμ_pos, rfl, hμ_fr⟩, hρ_lt_μ⟩ := hlt_max
  have hρμ : ρ < μ := (ENNReal.ofReal_lt_ofReal_iff hμ_pos).mp hρ_lt_μ
  have hsub_μ : waveSet F Xobst ψ ρ ⊆ waveSet F Xobst ψ μ := fun z hz ↦
    mem_waveSet_iff.mpr ⟨(mem_waveSet_iff.mp hz).1,
      (mem_waveSet_iff.mp hz).2.trans (ENNReal.ofReal_lt_ofReal_iff hμ_pos |>.mpr hρμ)⟩
  have hx_cl_compl : x ∈ closure (waveSet F Xobst ψ ρ)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hμ_fr
    exact closure_mono (Set.compl_subset_compl.mpr hsub_μ) hμ_fr.2
  rw [frontier_eq_closure_inter_closure]
  exact ⟨hx_cl, hx_cl_compl⟩

end WaveProperties

/-! ## 2. Characterization of Discontinuities and Propagation Along Trajectories -/

section Discontinuities

private lemma clearance_lt_top_of_mem_waveEnvelope
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → Set E} {Xobst : Set E} {ψ : E × E → ℝ} {x : E}
    (hx : x ∈ waveEnvelope F Xobst ψ) : clearance F Xobst ψ x < ⊤ := by
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  have hlt := (mem_waveEnvelope_iff.mp hx).2
  rw [rhoMin_of_clearance_eq_top htop, rhoMax_of_clearance_eq_top htop] at hlt
  exact lt_irrefl _ hlt

private lemma exists_real_btwn_of_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ ρ : ℝ, 0 < ρ ∧ a < ENNReal.ofReal ρ ∧ ENNReal.ofReal ρ < b := by
  obtain ⟨r, har, hrb⟩ := exists_between hab
  have hr_top : r < ⊤ := hrb.trans_le le_top
  have hr_pos : 0 < r := bot_le.trans_lt har
  refine ⟨r.toReal, ENNReal.toReal_pos hr_pos.ne' hr_top.ne, ?_, ?_⟩ <;>
    simpa only [ENNReal.ofReal_toReal hr_top.ne]

private lemma tendsto_clearance_of_eq_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hclr : clearance F Xobst ψ x = ⊤) :
    Tendsto (clearance F Xobst ψ) (𝓝 x) (𝓝 ⊤) := by
  rw [tendsto_order]
  exact ⟨fun a' ha' ↦ lowerSemicontinuous_clearance hF hX hψ x a'
      (by dsimp only; rw [hclr]; exact ha'),
    fun a' ha' ↦ absurd ha' (not_lt_of_ge le_top)⟩

/-- `thm:DiscontinuousOnE`: for `x ∈ freeSpace Xobst`, `clearance` is discontinuous at `x`
if and only if `x ∈ waveEnvelope F Xobst ψ`. -/
theorem not_continuousAt_clearance_iff_mem_waveEnvelope
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E} (hx : x ∈ freeSpace Xobst) :
    ¬ ContinuousAt (clearance F Xobst ψ) x ↔ x ∈ waveEnvelope F Xobst ψ := by
  constructor
  · intro hnot
    by_contra hnotE
    apply hnot
    by_cases hclr : clearance F Xobst ψ x = ⊤
    · rw [ContinuousAt, hclr]
      exact tendsto_clearance_of_eq_top hF hX hψ hclr
    · have hrem := waveEnvelope_compl_mem_interior hF hX hψ ⟨hx, hnotE⟩
      rw [ContinuousAt, tendsto_order]
      refine ⟨fun a' ha' ↦ lowerSemicontinuous_clearance hF hX hψ x a' ha', fun a' ha' ↦ ?_⟩
      obtain ⟨ρ, hρ_pos, hclr_lt, hr_lt⟩ := exists_real_btwn_of_lt ha'
      have hnhd : waveSet F Xobst ψ ρ ∈ 𝓝 x :=
        mem_interior_iff_mem_nhds.mp (hrem.2.2.2 ρ hρ_pos hclr_lt)
      exact Filter.mem_of_superset hnhd fun z hz ↦ (mem_waveSet_iff.mp hz).2.trans hr_lt
  · intro hxE hcont
    have hlt_max : rhoMin F Xobst ψ x < rhoMax F Xobst ψ x := (mem_waveEnvelope_iff.mp hxE).2
    have hmin_eq : rhoMin F Xobst ψ x = clearance F Xobst ψ x :=
      rhoMin_eq_clearance hF hX hψ hx
    obtain ⟨ρ, _, hclr_lt, hlt_ρmax⟩ := exists_real_btwn_of_lt (hmin_eq ▸ hlt_max)
    have hfr := mem_frontier_waveSet_of_mem_waveEnvelope hF hX hψ hxE ρ
      (hmin_eq ▸ hclr_lt.le) hlt_ρmax
    have hx_cl_compl : x ∈ closure (waveSet F Xobst ψ ρ)ᶜ := by
      rw [frontier_eq_closure_inter_closure] at hfr
      exact hfr.2
    have hnhd_lt : {z : E | clearance F Xobst ψ z < ENNReal.ofReal ρ} ∈ 𝓝 x :=
      hcont.tendsto (Iio_mem_nhds hclr_lt)
    have hnhd_free : freeSpace Xobst ∈ 𝓝 x := (isOpen_freeSpace hX).mem_nhds hx
    have hnhd_wave : waveSet F Xobst ψ ρ ∈ 𝓝 x := by
      rw [show waveSet F Xobst ψ ρ =
          freeSpace Xobst ∩ {z : E | clearance F Xobst ψ z < ENNReal.ofReal ρ} from
        Set.ext fun _ ↦ mem_waveSet_iff]
      exact Filter.inter_mem hnhd_free hnhd_lt
    obtain ⟨z, hz_wave, hz_compl⟩ := mem_closure_iff_nhds.mp hx_cl_compl _ hnhd_wave
    exact hz_compl hz_wave

/-- `cor:JumpDiscontinuousOnTrajectories`: any discontinuity of `t ↦ clr(π t)` along an
admissible trajectory at `τ ∈ Set.Ioo 0 T` is a strict upward jump `l₁ < l₂`, and
`π τ ∈ freeSpace Xobst → π τ ∈ waveEnvelope F Xobst ψ`. -/
theorem jump_discontinuous_along_admissibleTraj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x y : E} {T τ : ℝ} {π : ℝ → E}
    (hπ : IsAdmissibleTraj F Xobst x y T π) (hτ : τ ∈ Set.Ioo 0 T)
    (hnot : ¬ ContinuousAt (fun t ↦ clearance F Xobst ψ (π t)) τ) :
    (∃ l₁ l₂ : ℝ≥0∞,
      Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[<] τ) (𝓝 l₁) ∧
      Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝[>] τ) (𝓝 l₂) ∧
      l₁ < l₂) ∧
    (π τ ∈ freeSpace Xobst → π τ ∈ waveEnvelope F Xobst ψ) := by
  have hπ_at : ContinuousAt π τ :=
    (hπ.continuousOn τ ⟨hτ.1.le, hτ.2.le⟩).continuousAt (Icc_mem_nhds hτ.1 hτ.2)
  have hclr_lt : clearance F Xobst ψ (π τ) < ⊤ := by
    by_contra htop
    rw [not_lt, top_le_iff] at htop
    exact hnot (show ContinuousAt (fun t ↦ clearance F Xobst ψ (π t)) τ from by
      change Tendsto (fun t ↦ clearance F Xobst ψ (π t)) (𝓝 τ) (𝓝 (clearance F Xobst ψ (π τ)))
      rw [htop]
      exact (tendsto_clearance_of_eq_top hF hX hψ htop).comp hπ_at.tendsto)
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.unifPos.exists_pos_le
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hψ_ge p)
  obtain ⟨l₁, l₂, hl₁, hl₂, hle₁, hle₂⟩ := tendsto_clearance_nhdsLT_and_nhdsGT_along_traj
    hF hψ.unifPos.continuous hψ_nn hπ hτ hclr_lt
  have hl_lt : l₁ < l₂ := by
    refine lt_of_le_of_ne (hle₁.trans hle₂) fun heq ↦ hnot ?_
    have hval1 : l₁ = clearance F Xobst ψ (π τ) := le_antisymm hle₁ (heq ▸ hle₂)
    have hval2 : l₂ = clearance F Xobst ψ (π τ) := heq.symm.trans hval1
    rw [hval1] at hl₁
    rw [hval2] at hl₂
    have hsup : 𝓝[<] τ ⊔ 𝓝[>] τ ⊔ pure τ = 𝓝 τ := by
      rw [← nhdsWithin_singleton, ← nhdsWithin_union, ← nhdsWithin_union, Set.Iio_union_Ioi,
        Set.compl_union_self, nhdsWithin_univ]
    rw [ContinuousAt, ← hsup]
    exact (hl₁.sup hl₂).sup (tendsto_pure_nhds (fun t ↦ clearance F Xobst ψ (π t)) τ)
  refine ⟨⟨l₁, l₂, hl₁, hl₂, hl_lt⟩, fun hfree ↦ ?_⟩
  rw [← not_continuousAt_clearance_iff_mem_waveEnvelope hF hX hψ hfree]
  exact fun hcont ↦ hnot (hcont.comp hπ_at)

/-- `thm:EAlongTrajectories`: if `x ∈ waveEnvelope F Xobst ψ`, `y ∈ witnessSet F Xobst ψ x`, and
`π` is an optimal admissible trajectory from `x` to `y`, then `π t ∈ waveEnvelope F Xobst ψ` for
all `t ∈ Set.Ico 0 T`. -/
theorem mem_waveEnvelope_along_optimal_witness_traj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x y : E}
    (hx : x ∈ waveEnvelope F Xobst ψ) (hy : y ∈ witnessSet F Xobst ψ x)
    {T : ℝ} {π : ℝ → E} (hπ : IsAdmissibleTraj F Xobst x y T π)
    (hopt : ENNReal.ofReal (trajCost ψ T π) = clearance F Xobst ψ x) :
    ∀ t ∈ Set.Ico 0 T, π t ∈ waveEnvelope F Xobst ψ := by
  intro t ht
  have hx_free : x ∈ freeSpace Xobst := (mem_waveEnvelope_iff.mp hx).1
  have hclr_lt : clearance F Xobst ψ x < ⊤ := clearance_lt_top_of_mem_waveEnvelope hx
  have hψ_pos := hψ.unifPos.hasPosRunningCost
  have hψ_cont := hψ.unifPos.continuous
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.unifPos.exists_pos_le
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hψ_ge p)
  have hfree_seg : ∀ s ∈ Set.Icc 0 t, π s ∈ freeSpace Xobst := fun s hs ↦
    mem_freeSpace_of_optimal_lt hF Xobst hψ_pos hπ hopt ⟨hs.1, hs.2.trans_lt ht.2⟩
  have ht_free : π t ∈ freeSpace Xobst := hfree_seg t ⟨ht.1, le_rfl⟩
  rw [← not_continuousAt_clearance_iff_mem_waveEnvelope hF hX hψ ht_free]
  intro hcont
  have hmin_eq : rhoMin F Xobst ψ x = clearance F Xobst ψ x :=
    rhoMin_eq_clearance hF hX hψ hx_free
  obtain ⟨ρ, _, hclr_lt_ρ, hlt_ρmax⟩ :=
    exists_real_btwn_of_lt (hmin_eq ▸ (mem_waveEnvelope_iff.mp hx).2)
  have hfr_ρ := mem_frontier_waveSet_of_mem_waveEnvelope hF hX hψ hx ρ
    (hmin_eq ▸ hclr_lt_ρ.le) hlt_ρmax
  have hx_cl_compl : x ∈ closure (waveSet F Xobst ψ ρ)ᶜ := by
    rw [frontier_eq_closure_inter_closure] at hfr_ρ
    exact hfr_ρ.2
  let c : ℝ := (clearance F Xobst ψ x).toReal
  have hc_eq : ENNReal.ofReal c = clearance F Xobst ψ x := ENNReal.ofReal_toReal hclr_lt.ne
  have hc_lt_ρ : c < ρ := by
    refine (ENNReal.ofReal_lt_ofReal_iff ?_).mp (hc_eq.symm ▸ hclr_lt_ρ)
    exact ENNReal.ofReal_pos.mp (bot_le.trans_lt hclr_lt_ρ)
  let ε : ℝ := (ρ - c) / 2
  have hε_pos : 0 < ε := half_pos (sub_pos.mpr hc_lt_ρ)
  obtain ⟨hclr_t_lt, hd_t, _, hadd_t⟩ := principle_of_optimality_clearance
    hF hX hψ_cont hψ_nn hclr_lt hy hπ hopt ⟨ht.1, ht.2.le⟩
  let c_t : ℝ := (clearance F Xobst ψ (π t)).toReal
  let c_0t : ℝ := trajCost ψ t π
  have hc_t_nn : 0 ≤ c_t := ENNReal.toReal_nonneg
  have hc_0t_nn : 0 ≤ c_0t := trajCost_nonneg hψ_nn ht.1 π
  have hc_t_eq : ENNReal.ofReal c_t = clearance F Xobst ψ (π t) :=
    ENNReal.ofReal_toReal hclr_t_lt.ne
  have hc_sum : c_t + c_0t = c := by
    refine (ENNReal.ofReal_eq_ofReal_iff (add_nonneg hc_t_nn hc_0t_nn)
      ENNReal.toReal_nonneg).mp ?_
    rw [ENNReal.ofReal_add hc_t_nn hc_0t_nn, hc_t_eq, ← hd_t, hadd_t, hc_eq]
  have hlt_ε : clearance F Xobst ψ (π t) < ENNReal.ofReal (c_t + ε) := by
    rw [← hc_t_eq]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hnhd_t : {w : E | clearance F Xobst ψ w < ENNReal.ofReal (c_t + ε)} ∈ 𝓝 (π t) :=
    hcont.tendsto (Iio_mem_nhds hlt_ε)
  obtain ⟨r, hr_pos, hball_r⟩ := Metric.mem_nhds_iff.mp hnhd_t
  obtain ⟨δ, hδ_pos, hpert⟩ := exists_isAdmissibleTraj_perturb_cost_lt hF hX hψ.unifPos
    (hπ.mono_right ht.1 ht.2.le) hfree_seg hr_pos hε_pos
  obtain ⟨r_free, hr_free_pos, hball_free⟩ :=
    Metric.isOpen_iff.mp (isOpen_freeSpace hX) x hx_free
  obtain ⟨z, hz_compl, hz_ball⟩ :=
    Metric.mem_closure_iff.mp hx_cl_compl (min δ r_free) (lt_min hδ_pos hr_free_pos)
  rw [dist_comm] at hz_ball
  have hz_free : z ∈ freeSpace Xobst :=
    hball_free (ball_subset_ball (min_le_right _ _) hz_ball)
  have hz_clr_ge : ENNReal.ofReal ρ ≤ clearance F Xobst ψ z := by
    by_contra hlt_z
    rw [not_le] at hlt_z
    exact hz_compl (mem_waveSet_iff.mpr ⟨hz_free, hlt_z⟩)
  obtain ⟨T', π', hπ', _, hw_ball, hcost'⟩ :=
    hpert z (ball_subset_ball (min_le_left _ _) hz_ball)
  have hw_lt : clearance F Xobst ψ (π' T') < ENNReal.ofReal (c_t + ε) := hball_r hw_ball
  have hc'_nn : 0 ≤ trajCost ψ T' π' := trajCost_nonneg hψ_nn hπ'.unconstrained.nonneg π'
  have hcost'_lt : ENNReal.ofReal (trajCost ψ T' π') < ENNReal.ofReal (c_0t + ε) :=
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcost'
  have htri := (clearance_le_clearance_add_costDist hF Xobst hψ_cont hψ_nn z (π' T')).trans
    (add_le_add le_rfl (costDist_le_of_isAdmissibleTraj hπ'))
  have hsum_lt : clearance F Xobst ψ (π' T') + ENNReal.ofReal (trajCost ψ T' π') <
      ENNReal.ofReal ρ := by
    refine (ENNReal.add_lt_add hw_lt hcost'_lt).trans_eq ?_
    rw [← ENNReal.ofReal_add (by linarith) (by linarith),
      show (c_t + ε) + (c_0t + ε) = ρ by dsimp [ε]; linarith]
  exact lt_irrefl (ENNReal.ofReal ρ) ((hz_clr_ge.trans htri).trans_lt hsum_lt)

end Discontinuities

end Papers.arxiv_2208_07488

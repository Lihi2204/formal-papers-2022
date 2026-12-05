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

import PaperLib.Analysis.ODE.TonelliSemicontinuity

/-!
# Compactness, Attainment, Lower Semicontinuity, and Closure for `arXiv:2208.07488`

Formalizes `prop:CostProperties(b), (c), (e)` and lower semicontinuity results of Section 2
(`sec:DefAss`) of *Kinodynamic Control Systems and Discontinuities in Clearance*
(`arXiv:2208.07488`):

- `exists_isAdmissibleTraj_cost_le_of_tendsto` (`prop:CostProperties(b)` under
  `HasConvexVelRunningCost`) and `exists_isAdmissibleTraj_cost_eq_of_tendsto` (exact cost
  equality under `IsStateOnlyRunningCost`).
- `exists_optimal_isAdmissibleTraj`, `witnessSet_nonempty_of_clearance_lt_top`, and
  `exists_optimal_isAdmissibleTraj_of_mem_witnessSet` (`prop:CostProperties(c)`).
- `lowerSemicontinuous_costDist`, `costDist_le_liminf`, `lowerSemicontinuous_clearance`, and
  `clearance_le_liminf`.
- `closure_forwardReach_subset`, `closure_reverseReach_subset`, and `closure_costBall_subset`
  (`prop:CostProperties(e)`).
-/

public section

open Filter Function intervalIntegral MeasureTheory Metric Set
open scoped ENNReal NNReal Topology InnerProductSpace Pointwise

namespace Papers.arxiv_2208_07488

/-! ## 1. Sequential Compactness and `prop:CostProperties(b)` -/

section CostCompactness

/-- Helper: uniform upper bound on a convergent real sequence `u n → c`. -/
private lemma exists_forall_le_of_tendsto {u : ℕ → ℝ} {c : ℝ}
    (hu : Tendsto u atTop (𝓝 c)) : ∃ B : ℝ, ∀ n : ℕ, u n ≤ B := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hu 1 zero_lt_one
  let B₀ : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩ u
  refine ⟨max (c + 1) B₀, fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' u (Finset.mem_range.mpr (Nat.lt_succ_of_lt hn))).trans (le_max_right _ _)
  · have hdist := hN n (not_lt.mp hn)
    rw [Real.dist_eq] at hdist
    exact (by linarith [(abs_lt.mp hdist).2] : u n ≤ c + 1).trans (le_max_left _ _)

/-- Velocity-bound distance estimate for an unconstrained trajectory inside a compact set `K`. -/
private lemma norm_end_sub_start_le_of_mem_compact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → Set E} {K : Set E} {M : ℝ}
    (hM : ∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M) {x y : E} {T : ℝ} {π : ℝ → E}
    (hπ : IsUnconstrainedTraj F x y T π) (hmem : ∀ t ∈ Set.Icc 0 T, π t ∈ K) :
    ‖y - x‖ ≤ M * T := by
  obtain ⟨v, hv, hrep, hae⟩ := hπ.sol
  have h1 := hrep T ⟨hπ.nonneg, le_rfl⟩
  rw [hπ.start_eq, hπ.end_eq] at h1
  have h2 : y - x = ∫ s in (0 : ℝ)..T, v s := by rw [h1]; abel
  rw [h2]
  have hbd : ∀ᵐ s ∂(volume.restrict (Set.Icc 0 T)), ‖v s‖ ≤ M := by
    filter_upwards [hae, ae_restrict_mem measurableSet_Icc] with s hs hsI
    exact hM (π s) (hmem s hsI) (v s) hs
  have hle1 : ‖∫ s in (0 : ℝ)..T, v s‖ ≤ ∫ s in (0 : ℝ)..T, ‖v s‖ :=
    intervalIntegral.norm_integral_le_integral_norm hπ.nonneg
  have hle2 := intervalIntegral.integral_mono_ae_restrict hπ.nonneg hv.norm
    intervalIntegrable_const hbd
  simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle1.trans hle2

/-- Common compactness and subsequence-horizon extraction for converging admissible trajectories. -/
private lemma admissible_seq_compact_data {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} {ψ : E × E → ℝ}
    (hψ : HasUnifPosRunningCost ψ) {x_seq y_seq : ℕ → E} {x : E}
    (hx_lim : Tendsto x_seq atTop (𝓝 x)) {T_seq : ℕ → ℝ} {π_seq : ℕ → ℝ → E}
    (hπ : ∀ n, IsAdmissibleTraj F Xobst (x_seq n) (y_seq n) (T_seq n) (π_seq n))
    {B₀ : ℝ} (hB : ∀ n, trajCost ψ (T_seq n) (π_seq n) ≤ B₀) :
    ∃ (K : Set E) (M T : ℝ) (ψ₀ : ℕ → ℕ),
      IsCompact K ∧ 0 ≤ M ∧ (∀ z ∈ K, ∀ v ∈ F z, ‖v‖ ≤ M) ∧ 0 ≤ T ∧ StrictMono ψ₀ ∧
      Tendsto (fun k ↦ T_seq (ψ₀ k)) atTop (𝓝 T) ∧
      ∀ n, ∀ t ∈ Set.Icc 0 (T_seq n), π_seq n t ∈ K := by
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.exists_pos_le
  have hT_le : ∀ n, T_seq n ≤ B₀ / c₀ := fun n ↦
    (hπ n).unconstrained.time_le_of_cost_le hF hψ.continuous hc₀ hψ_ge (hB n)
  have hT_mem : ∀ n, T_seq n ∈ Set.Icc 0 (B₀ / c₀) :=
    fun n ↦ ⟨(hπ n).unconstrained.nonneg, hT_le n⟩
  obtain ⟨Rx, hRx⟩ := exists_forall_le_of_tendsto hx_lim.norm
  obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
  let R_K : ℝ := max 0 ((max Rx 0 + c_g / γ) * Real.exp (γ * (B₀ / c₀)))
  let K : Set E := Metric.closedBall (0 : E) R_K
  have hK : IsCompact K := isCompact_closedBall 0 R_K
  have hπ_mem : ∀ n, ∀ t ∈ Set.Icc 0 (T_seq n), π_seq n t ∈ K := fun n t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hbd := (hπ n).unconstrained.norm_le_gronwall_of_linearGrowth hγ hc_g hlin t ht
    have hrx : ‖x_seq n‖ ≤ max Rx 0 := (hRx n).trans (le_max_left _ _)
    have hexp : Real.exp (γ * T_seq n) ≤ Real.exp (γ * (B₀ / c₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hT_le n) hγ.le)
    have hpos1 : 0 ≤ ‖x_seq n‖ + c_g / γ := add_nonneg (norm_nonneg _) (div_nonneg hc_g.le hγ.le)
    have hpos2 : 0 ≤ max Rx 0 + c_g / γ := add_nonneg (le_max_right _ _) (div_nonneg hc_g.le hγ.le)
    calc ‖π_seq n t‖ ≤ (‖x_seq n‖ + c_g / γ) * Real.exp (γ * T_seq n) := hbd
      _ ≤ (‖x_seq n‖ + c_g / γ) * Real.exp (γ * (B₀ / c₀)) :=
          mul_le_mul_of_nonneg_left hexp hpos1
      _ ≤ (max Rx 0 + c_g / γ) * Real.exp (γ * (B₀ / c₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ R_K := le_max_right _ _
  obtain ⟨M, hM0, hM⟩ := hF.marchaud.isLocallyBounded.exists_bound_on_isCompact hK
  obtain ⟨T, hT_I, ψ₀, hψ₀_mono, hT_tend⟩ := isCompact_Icc.isSeqCompact hT_mem
  exact ⟨K, M, T, ψ₀, hK, hM0, hM, hT_I.1, hψ₀_mono, hT_tend, hπ_mem⟩

/-- Limit extraction in the positive-horizon case `0 < T`. -/
private lemma exists_admissible_limit_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : E → Set E}
    (hF : StandingHypotheses F) {Xobst : Set E} {x_seq y_seq : ℕ → E} {x y : E}
    (hx_lim : Tendsto x_seq atTop (𝓝 x)) (hy_lim : Tendsto y_seq atTop (𝓝 y))
    {T_seq : ℕ → ℝ} {π_seq : ℕ → ℝ → E}
    (hπ : ∀ n, IsAdmissibleTraj F Xobst (x_seq n) (y_seq n) (T_seq n) (π_seq n))
    {K : Set E} (hK : IsCompact K) (hmem : ∀ n, ∀ t ∈ Set.Icc 0 (T_seq n), π_seq n t ∈ K)
    {T : ℝ} (hT : 0 < T) {ψ₀ : ℕ → ℕ} (hψ₀_mono : StrictMono ψ₀)
    (hT_tend : Tendsto (fun k ↦ T_seq (ψ₀ k)) atTop (𝓝 T)) :
    ∃ (φ : ℕ → ℕ) (γ_lim : ℝ → E), StrictMono φ ∧
      IsAdmissibleTraj F Xobst x y T γ_lim ∧
      (∀ t ∈ Set.Icc 0 T, γ_lim t ∈ K) ∧
      Tendsto (fun k ↦ T_seq (φ k)) atTop (𝓝 T) ∧
      (∀ k, 0 < T_seq (φ k)) ∧
      TendstoUniformlyOn (fun k s ↦ π_seq (φ k) (s * T_seq (φ k)))
        (fun s ↦ γ_lim (s * T)) atTop (Set.Icc 0 1) ∧
      ∀ a ∈ Set.Ioo 0 T, TendstoUniformlyOn (fun k ↦ π_seq (φ k)) γ_lim atTop (Set.Icc 0 a) := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hT_tend.eventually (Ioi_mem_nhds hT))
  let idx : ℕ → ℕ := fun j ↦ ψ₀ (j + N₀)
  have hidx_mono : StrictMono idx := fun i j hij ↦ hψ₀_mono (Nat.add_lt_add_right hij N₀)
  have hT_pos : ∀ j, 0 < T_seq (idx j) := fun j ↦ hN₀ (j + N₀) (Nat.le_add_left N₀ j)
  have hT_tend' : Tendsto (fun j ↦ T_seq (idx j)) atTop (𝓝 T) :=
    hT_tend.comp (tendsto_add_atTop_nat N₀)
  obtain ⟨φ₀, γ_lim, hφ₀_mono, hsol_lim, hmem_lim, h0_tend, hT_tend_end, hrescaled, ha_unif⟩ :=
    ODE.exists_subseq_tendstoUniformlyOn_isNonautDiffInclusionSolOn_varyingHorizon hF.marchaud hK
      hT hT_pos hT_tend' (fun j ↦ (hπ (idx j)).unconstrained.sol) (fun j ↦ hmem (idx j))
  let φ : ℕ → ℕ := fun k ↦ idx (φ₀ k)
  have hφ_mono : StrictMono φ := hidx_mono.comp hφ₀_mono
  have hx_eq : γ_lim 0 = x := by
    have h0' : Tendsto (fun k ↦ π_seq (φ k) 0) atTop (𝓝 x) :=
      (hx_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hπ (φ k)).unconstrained.start_eq.symm
    exact tendsto_nhds_unique h0_tend h0'
  have hy_eq : γ_lim T = y := by
    have hT' : Tendsto (fun k ↦ π_seq (φ k) (T_seq (φ k))) atTop (𝓝 y) :=
      (hy_lim.comp hφ_mono.tendsto_atTop).congr fun k ↦ (hπ (φ k)).unconstrained.end_eq.symm
    exact tendsto_nhds_unique hT_tend_end hT'
  have hadm_lim : IsAdmissibleTraj F Xobst x y T γ_lim := by
    refine IsAdmissibleTraj.mk (IsUnconstrainedTraj.mk hT.le hx_eq hy_eq hsol_lim) fun t ht ↦ ?_
    let s : ℝ := t / T
    have hs_mem : s ∈ Set.Icc 0 1 :=
      ⟨div_nonneg ht.1 hT.le, (div_le_one hT).mpr ht.2⟩
    have hlim_s : Tendsto (fun k ↦ π_seq (φ k) (s * T_seq (φ k))) atTop (𝓝 (γ_lim (s * T))) :=
      hrescaled.tendsto_at hs_mem
    have hsT_eq : s * T = t := div_mul_cancel₀ t hT.ne'
    rw [hsT_eq] at hlim_s
    refine isClosed_closure.mem_of_tendsto hlim_s (Eventually.of_forall fun k ↦ ?_)
    refine (hπ (φ k)).mem_closure (s * T_seq (φ k))
      ⟨mul_nonneg hs_mem.1 (hT_pos (φ₀ k)).le, ?_⟩
    exact mul_le_of_le_one_left (hT_pos (φ₀ k)).le hs_mem.2
  exact ⟨φ, γ_lim, hφ_mono, hadm_lim, hmem_lim, hT_tend'.comp hφ₀_mono.tendsto_atTop,
    fun k ↦ hT_pos (φ₀ k), hrescaled, ha_unif⟩

/-- `prop:CostProperties(b)` under `HasConvexVelRunningCost`: sequential limit of admissible
trajectories has cost at most `c`. -/
theorem exists_isAdmissibleTraj_cost_le_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ)
    {x_seq y_seq : ℕ → E} {x y : E}
    (hx_lim : Tendsto x_seq atTop (𝓝 x)) (hy_lim : Tendsto y_seq atTop (𝓝 y))
    {T_seq : ℕ → ℝ} {π_seq : ℕ → ℝ → E}
    (hπ : ∀ n, IsAdmissibleTraj F Xobst (x_seq n) (y_seq n) (T_seq n) (π_seq n))
    {c : ℝ} (hc_lim : Tendsto (fun n ↦ trajCost ψ (T_seq n) (π_seq n)) atTop (𝓝 c)) :
    ∃ T π, IsAdmissibleTraj F Xobst x y T π ∧ trajCost ψ T π ≤ c := by
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.unifPos.exists_pos_le
  have hψ_cont := hψ.unifPos.continuous
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hψ_ge p)
  obtain ⟨B₀, hB⟩ := exists_forall_le_of_tendsto hc_lim
  obtain ⟨K, M, T, ψ₀, hK, hM0, hM, hT_nn, hψ₀_mono, hT_tend, hπ_mem⟩ :=
    admissible_seq_compact_data hF hψ.unifPos hx_lim hπ hB
  rcases hT_nn.eq_or_lt with rfl | hT_pos
  · have hy_eq_x : y = x := by
      have hdiff0 : Tendsto (fun k ↦ ‖y_seq (ψ₀ k) - x_seq (ψ₀ k)‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using hT_tend.const_mul M) (fun _ ↦ norm_nonneg _) fun k ↦
          norm_end_sub_start_le_of_mem_compact hM (hπ (ψ₀ k)).unconstrained (hπ_mem (ψ₀ k))
      have hdiff_lim : Tendsto (fun k ↦ ‖y_seq (ψ₀ k) - x_seq (ψ₀ k)‖) atTop (𝓝 ‖y - x‖) :=
        ((hy_lim.comp hψ₀_mono.tendsto_atTop).sub (hx_lim.comp hψ₀_mono.tendsto_atTop)).norm
      exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0))
    have hx_cl : x ∈ closure (freeSpace Xobst) :=
      isClosed_closure.mem_of_tendsto hx_lim
        (Eventually.of_forall fun n ↦ (hπ n).mem_closure_freeSpace_left)
    have hc_nn : 0 ≤ c := ge_of_tendsto hc_lim
      (Eventually.of_forall fun n ↦ trajCost_nonneg hψ_nn (hπ n).unconstrained.nonneg _)
    refine ⟨0, fun _ ↦ x, ?_, by simpa [trajCost_zero] using hc_nn⟩
    rw [hy_eq_x]
    exact isAdmissibleTraj_refl F Xobst hx_cl
  · obtain ⟨φ, γ_lim, hφ_mono, hadm_lim, hmem_lim, hT_sub, hT_pos', _, ha_unif⟩ :=
      exists_admissible_limit_pos hF hx_lim hy_lim hπ hK hπ_mem hT_pos hψ₀_mono hT_tend
    obtain ⟨v_lim, hv_lim, hrep_lim, hae_lim⟩ := hadm_lim.unconstrained.sol
    have ha_le : ∀ a ∈ Set.Ioo 0 T, trajCost ψ a γ_lim ≤ c := by
      intro a ⟨ha0, haT⟩
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      have hc_sub : Tendsto (fun k ↦ trajCost ψ (T_seq (φ k)) (π_seq (φ k))) atTop (𝓝 c) :=
        hc_lim.comp hφ_mono.tendsto_atTop
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hT_sub.eventually (Ioi_mem_nhds haT))
      obtain ⟨N₂, hN₂⟩ :=
        eventually_atTop.mp (hc_sub.eventually (Iio_mem_nhds (by linarith : c < c + ε)))
      let N : ℕ := max N₁ N₂
      let idx : ℕ → ℕ := fun j ↦ φ (j + N)
      let y_s : ℕ → ℝ → E := fun j ↦ π_seq (idx j)
      let v_s : ℕ → ℝ → E := fun j ↦ Classical.choose (hπ (idx j)).unconstrained.sol
      have hv_spec : ∀ j, IntervalIntegrable (v_s j) volume 0 (T_seq (idx j)) ∧
          (∀ t ∈ Set.Icc 0 (T_seq (idx j)), y_s j t = y_s j 0 + ∫ s in (0 : ℝ)..t, v_s j s) ∧
          (∀ᵐ t ∂(volume.restrict (Set.Icc 0 (T_seq (idx j)))),
            v_s j t ∈ F (y_s j t)) := fun j ↦
        Classical.choose_spec (hπ (idx j)).unconstrained.sol
      have hTa : ∀ j, a < T_seq (idx j) := fun j ↦
        hN₁ (j + N) ((le_max_left N₁ N₂).trans (Nat.le_add_left N j))
      have hsub : ∀ j, Set.Icc 0 a ⊆ Set.Icc 0 (T_seq (idx j)) := fun j ↦
        Set.Icc_subset_Icc_right (hTa j).le
      have hsub_u : ∀ j, Set.uIcc 0 a ⊆ Set.uIcc 0 (T_seq (idx j)) := fun j ↦ by
        rw [uIcc_of_le ha0.le, uIcc_of_le (hT_pos' (j + N)).le]; exact hsub j
      have hsubT : Set.Icc 0 a ⊆ Set.Icc 0 T := Set.Icc_subset_Icc_right haT.le
      have hsubT_u : Set.uIcc 0 a ⊆ Set.uIcc 0 T := by
        rw [uIcc_of_le ha0.le, uIcc_of_le hT_pos.le]; exact hsubT
      have hunif_s : TendstoUniformlyOn y_s γ_lim atTop (Set.Icc 0 a) := by
        rw [Metric.tendstoUniformlyOn_iff]
        intro δ hδ
        obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
          (Metric.tendstoUniformlyOn_iff.mp (ha_unif a ⟨ha0, haT⟩) δ hδ)
        exact eventually_atTop.mpr ⟨K₀, fun j hj t ht ↦
          hK₀ (j + N) (hj.trans (Nat.le_add_right j N)) t ht⟩
      have hcost_a : ∀ j, ∫ t in (0 : ℝ)..a, ψ (y_s j t, v_s j t) ≤ c + ε := fun j ↦ by
        have hcost_j : trajCost ψ (T_seq (idx j)) (y_s j) < c + ε :=
          hN₂ (j + N) ((le_max_right N₁ N₂).trans (Nat.le_add_left N j))
        have hmono := trajCost_mono hF hψ_cont hψ_nn (hπ (idx j)).unconstrained ha0.le
          (hTa j).le le_rfl
        rw [trajCost_eq_integral_vel_of_le ha0.le (hTa j).le (hv_spec j).1
          (hv_spec j).2.1 (hv_spec j).2.2] at hmono
        exact hmono.trans hcost_j.le
      have hton := ODE.integral_le_of_convexOn_tendstoUniformlyOn ha0 hM0 hK hψ_cont
        (fun z _ ↦ (hψ.convexOn z).subset (Set.subset_univ _) (convex_closedBall 0 M))
        (fun j t ht ↦ hπ_mem (idx j) t (hsub j ht))
        (fun t ht ↦ hmem_lim t (hsubT ht)) hunif_s
        (fun j ↦ (hv_spec j).1.mono_set (hsub_u j))
        (fun j t ht ↦ (hv_spec j).2.1 t (hsub j ht))
        (fun j ↦ by
          filter_upwards [ae_restrict_of_ae_restrict_of_subset (hsub j) (hv_spec j).2.2,
            ae_restrict_mem measurableSet_Icc] with t ht htmem
          exact hM (y_s j t) (hπ_mem (idx j) t (hsub j htmem)) (v_s j t) ht)
        (hv_lim.mono_set hsubT_u) (fun t ht ↦ hrep_lim t (hsubT ht)) hcost_a
      rwa [← trajCost_eq_integral_vel_of_le ha0.le haT.le hv_lim hrep_lim hae_lim] at hton
    have hcont_c := continuousOn_trajCost hF hψ_cont hadm_lim.unconstrained
    let a_seq : ℕ → ℝ := fun n ↦ T * ((n : ℝ) + 1) / ((n : ℝ) + 2)
    have ha_mem : ∀ n, a_seq n ∈ Set.Ioo 0 T := fun n ↦ by
      have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      refine ⟨by positivity, ?_⟩
      dsimp only [a_seq]
      rw [mul_div_assoc]
      exact mul_lt_of_lt_one_right hT_pos ((div_lt_one hpos).mpr (by linarith))
    have ha_tend : Tendsto a_seq atTop (𝓝 T) := by
      have hrat : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) atTop (𝓝 1) := by
        have heq : (fun n : ℕ ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)) =
            fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) := funext fun n ↦ by
          have hpos : ((n : ℝ) + 2) ≠ 0 := by positivity
          field_simp [hpos]; ring
        rw [heq]
        have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop hcast
        simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hdiv
      have hmul : (fun n : ℕ ↦ T * (((n : ℝ) + 1) / ((n : ℝ) + 2))) = a_seq :=
        funext fun n ↦ by dsimp only [a_seq]; ring
      rw [← hmul]
      simpa using hrat.const_mul T
    have hc_tend := (hcont_c T ⟨hT_pos.le, le_rfl⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a_seq ha_tend
        (Eventually.of_forall fun n ↦ ⟨(ha_mem n).1.le, (ha_mem n).2.le⟩))
    exact ⟨T, γ_lim, hadm_lim, le_of_tendsto hc_tend (Eventually.of_forall fun n ↦
      ha_le (a_seq n) (ha_mem n))⟩

/-- `prop:CostProperties(b)` under `IsStateOnlyRunningCost`: sequential limit of admissible
trajectories achieves exact cost equality `trajCost ψ T π = c`. -/
theorem exists_isAdmissibleTraj_cost_eq_of_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    {ψ : E × E → ℝ} (hψ : IsStateOnlyRunningCost ψ)
    {x_seq y_seq : ℕ → E} {x y : E}
    (hx_lim : Tendsto x_seq atTop (𝓝 x)) (hy_lim : Tendsto y_seq atTop (𝓝 y))
    {T_seq : ℕ → ℝ} {π_seq : ℕ → ℝ → E}
    (hπ : ∀ n, IsAdmissibleTraj F Xobst (x_seq n) (y_seq n) (T_seq n) (π_seq n))
    {c : ℝ} (hc_lim : Tendsto (fun n ↦ trajCost ψ (T_seq n) (π_seq n)) atTop (𝓝 c)) :
    ∃ T π, IsAdmissibleTraj F Xobst x y T π ∧ trajCost ψ T π = c := by
  have hψ_cont := hψ.unifPos.continuous
  obtain ⟨B₀, hB⟩ := exists_forall_le_of_tendsto hc_lim
  obtain ⟨K, M, T, ψ₀, hK, _, hM, hT_nn, hψ₀_mono, hT_tend, hπ_mem⟩ :=
    admissible_seq_compact_data hF hψ.unifPos hx_lim hπ hB
  let ψ₀_fn : E → ℝ := fun z ↦ ψ (z, 0)
  have hψ₀_cont : Continuous ψ₀_fn := hψ_cont.comp (continuous_id.prodMk continuous_const)
  have hcost_state : ∀ {T' : ℝ} {π' : ℝ → E}, 0 ≤ T' →
      trajCost ψ T' π' = ∫ t in (0 : ℝ)..T', ψ₀_fn (π' t) := by
    intro T' π' _
    rw [trajCost_def]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    exact hψ.stateOnly (π' t) (deriv π' t) 0
  rcases hT_nn.eq_or_lt with rfl | hT_pos
  · have hy_eq_x : y = x := by
      have hdiff0 : Tendsto (fun k ↦ ‖y_seq (ψ₀ k) - x_seq (ψ₀ k)‖) atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
          (by simpa [mul_zero] using hT_tend.const_mul M) (fun _ ↦ norm_nonneg _) fun k ↦
          norm_end_sub_start_le_of_mem_compact hM (hπ (ψ₀ k)).unconstrained (hπ_mem (ψ₀ k))
      have hdiff_lim : Tendsto (fun k ↦ ‖y_seq (ψ₀ k) - x_seq (ψ₀ k)‖) atTop (𝓝 ‖y - x‖) :=
        ((hy_lim.comp hψ₀_mono.tendsto_atTop).sub (hx_lim.comp hψ₀_mono.tendsto_atTop)).norm
      exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique hdiff_lim hdiff0))
    have hx_cl : x ∈ closure (freeSpace Xobst) :=
      isClosed_closure.mem_of_tendsto hx_lim
        (Eventually.of_forall fun n ↦ (hπ n).mem_closure_freeSpace_left)
    obtain ⟨Bψ, hBψ⟩ := hK.exists_bound_of_continuousOn hψ₀_cont.continuousOn
    have hcost0 : Tendsto (fun k ↦ trajCost ψ (T_seq (ψ₀ k)) (π_seq (ψ₀ k))) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa [mul_zero] using hT_tend.const_mul Bψ) (fun _ ↦ norm_nonneg _) fun k ↦ ?_
      rw [hcost_state (hπ (ψ₀ k)).unconstrained.nonneg]
      have hcont_ψ : ContinuousOn (fun t ↦ ψ₀_fn (π_seq (ψ₀ k) t))
          (Set.Icc 0 (T_seq (ψ₀ k))) :=
        hψ₀_cont.continuousOn.comp (hπ (ψ₀ k)).continuousOn (fun _ _ ↦ Set.mem_univ _)
      have hint_ψ : IntervalIntegrable (fun t ↦ ψ₀_fn (π_seq (ψ₀ k) t)) volume
          0 (T_seq (ψ₀ k)) :=
        hcont_ψ.intervalIntegrable_of_Icc (hπ (ψ₀ k)).unconstrained.nonneg
      have hle1 : ‖∫ s in (0 : ℝ)..(T_seq (ψ₀ k)), ψ₀_fn (π_seq (ψ₀ k) s)‖ ≤
          ∫ s in (0 : ℝ)..(T_seq (ψ₀ k)), ‖ψ₀_fn (π_seq (ψ₀ k) s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm (hπ (ψ₀ k)).unconstrained.nonneg
      have hle2 := intervalIntegral.integral_mono_on (hπ (ψ₀ k)).unconstrained.nonneg hint_ψ.norm
        intervalIntegrable_const fun t ht ↦ hBψ _ (hπ_mem (ψ₀ k) t ht)
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hle1.trans hle2
    have hc0 : c = 0 := tendsto_nhds_unique (hc_lim.comp hψ₀_mono.tendsto_atTop) hcost0
    refine ⟨0, fun _ ↦ x, ?_, by simp [trajCost_zero, hc0]⟩
    rw [hy_eq_x]
    exact isAdmissibleTraj_refl F Xobst hx_cl
  · obtain ⟨φ, γ_lim, hφ_mono, hadm_lim, hmem_lim, hT_sub, hT_pos', hrescaled, _⟩ :=
      exists_admissible_limit_pos hF hx_lim hy_lim hπ hK hπ_mem hT_pos hψ₀_mono hT_tend
    have hresc_eq : ∀ {T' : ℝ} {π' : ℝ → E}, 0 < T' →
        trajCost ψ T' π' = T' * ∫ s in (0 : ℝ)..1, ψ₀_fn (π' (s * T')) := by
      intro T' π' hT'
      rw [hcost_state hT'.le,
        intervalIntegral.integral_comp_mul_right (fun t ↦ ψ₀_fn (π' t)) hT'.ne',
        zero_mul, one_mul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT'.ne', one_mul]
    have huc := hK.uniformContinuousOn_of_continuous hψ₀_cont.continuousOn
    have hunif_cost : TendstoUniformlyOn (fun k s ↦ ψ₀_fn (π_seq (φ k) (s * T_seq (φ k))))
        (fun s ↦ ψ₀_fn (γ_lim (s * T))) atTop (Set.Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε hε
      obtain ⟨J, hJ⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hrescaled δ hδ_pos)
      refine eventually_atTop.mpr ⟨J, fun k hk s hs ↦ ?_⟩
      have h1 : γ_lim (s * T) ∈ K :=
        hmem_lim (s * T) ⟨mul_nonneg hs.1 hT_pos.le, mul_le_of_le_one_left hT_pos.le hs.2⟩
      have h2 : π_seq (φ k) (s * T_seq (φ k)) ∈ K :=
        hπ_mem (φ k) (s * T_seq (φ k))
          ⟨mul_nonneg hs.1 (hT_pos' k).le, mul_le_of_le_one_left (hT_pos' k).le hs.2⟩
      exact hδ_uc _ h1 _ h2 (hJ k hk s hs)
    have hint_lim : Tendsto (fun k ↦ ∫ s in (0 : ℝ)..1, ψ₀_fn (π_seq (φ k) (s * T_seq (φ k))))
        atTop (𝓝 (∫ s in (0 : ℝ)..1, ψ₀_fn (γ_lim (s * T)))) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨J, hJ⟩ := eventually_atTop.mp
        (Metric.tendstoUniformlyOn_iff.mp hunif_cost (ε / 2) (half_pos hε))
      refine eventually_atTop.mpr ⟨J, fun k hk ↦ ?_⟩
      have hk_cont : ContinuousOn (fun s ↦ ψ₀_fn (π_seq (φ k) (s * T_seq (φ k))))
          (Set.Icc 0 1) :=
        hψ₀_cont.continuousOn.comp ((hπ (φ k)).continuousOn.comp
          (continuousOn_id.mul continuousOn_const) fun s hs ↦
          ⟨mul_nonneg hs.1 (hT_pos' k).le, mul_le_of_le_one_left (hT_pos' k).le hs.2⟩)
          fun _ _ ↦ Set.mem_univ _
      have hl_cont : ContinuousOn (fun s ↦ ψ₀_fn (γ_lim (s * T))) (Set.Icc 0 1) :=
        hψ₀_cont.continuousOn.comp (hadm_lim.continuousOn.comp
          (continuousOn_id.mul continuousOn_const) fun s hs ↦
          ⟨mul_nonneg hs.1 hT_pos.le, mul_le_of_le_one_left hT_pos.le hs.2⟩)
          fun _ _ ↦ Set.mem_univ _
      have hsub_int := (hk_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one).sub
        (hl_cont.intervalIntegrable_of_Icc (μ := volume) zero_le_one)
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        (hk_cont.intervalIntegrable_of_Icc zero_le_one)
        (hl_cont.intervalIntegrable_of_Icc zero_le_one)]
      have hle1 : ‖∫ s in (0 : ℝ)..1,
          (ψ₀_fn (π_seq (φ k) (s * T_seq (φ k))) - ψ₀_fn (γ_lim (s * T)))‖ ≤
          ∫ s in (0 : ℝ)..1,
          ‖ψ₀_fn (π_seq (φ k) (s * T_seq (φ k))) - ψ₀_fn (γ_lim (s * T))‖ :=
        intervalIntegral.norm_integral_le_integral_norm zero_le_one
      have hle2 := intervalIntegral.integral_mono_on zero_le_one hsub_int.norm
        (intervalIntegrable_const (c := ε / 2)) fun s hs ↦ by
          have h := hJ k hk s hs
          rw [dist_comm, Real.dist_eq] at h
          simpa only [Real.norm_eq_abs] using h.le
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hle2
      exact (hle1.trans hle2).trans_lt (half_lt_self hε)
    have hcost_lim : Tendsto (fun k ↦ trajCost ψ (T_seq (φ k)) (π_seq (φ k))) atTop
        (𝓝 (trajCost ψ T γ_lim)) := by
      have hmul := hT_sub.mul hint_lim
      rw [← hresc_eq hT_pos] at hmul
      exact hmul.congr fun k ↦ (hresc_eq (hT_pos' k)).symm
    exact ⟨T, γ_lim, hadm_lim, tendsto_nhds_unique hcost_lim (hc_lim.comp hφ_mono.tendsto_atTop)⟩

end CostCompactness

/-! ## 2. Optimal Attainment, Lower Semicontinuity, and Closure (`prop:CostProperties(c),(e)`) -/

section AttainmentAndLSC

/-- `prop:CostProperties(c)` (part 1): whenever `costDist F Xobst ψ x y < ⊤`, an optimal
admissible trajectory from `x` to `y` exists under `HasConvexVelRunningCost`. -/
theorem exists_optimal_isAdmissibleTraj
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x y : E}
    (hfin : costDist F Xobst ψ x y < ⊤) :
    ∃ T π, IsAdmissibleTraj F Xobst x y T π ∧
      ENNReal.ofReal (trajCost ψ T π) = costDist F Xobst ψ x y := by
  let d : ℝ := (costDist F Xobst ψ x y).toReal
  have hd_eq : ENNReal.ofReal d = costDist F Xobst ψ x y := ENNReal.ofReal_toReal hfin.ne
  obtain ⟨c₀, hc₀, hge⟩ := hψ.unifPos.exists_pos_le
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hge p)
  have hex : ∀ n : ℕ, ∃ T : ℝ, ∃ π : ℝ → E,
      IsAdmissibleTraj F Xobst x y T π ∧ trajCost ψ T π < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos_d : 0 < d + 1 / ((n : ℝ) + 1) := by positivity
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : costDist F Xobst ψ x y < ENNReal.ofReal (d + 1 / ((n : ℝ) + 1)) := by
      rw [← hd_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_d).mpr (by linarith)
    obtain ⟨T, π, hπ, hc⟩ := exists_isAdmissibleTraj_of_costDist_lt hlt
    exact ⟨T, π, hπ, (ENNReal.ofReal_lt_ofReal_iff hpos_d).mp hc⟩
  choose T_seq π_seq hπ_seq hc_seq using hex
  have hc_ge : ∀ n, d ≤ trajCost ψ (T_seq n) (π_seq n) := fun n ↦ by
    have hle := costDist_le_of_isAdmissibleTraj (ψ := ψ) (hπ_seq n)
    rw [← hd_eq] at hle
    exact (ENNReal.ofReal_le_ofReal_iff
      (trajCost_nonneg hψ_nn (hπ_seq n).unconstrained.nonneg _)).mp hle
  have hc_lim : Tendsto (fun n ↦ trajCost ψ (T_seq n) (π_seq n)) atTop (𝓝 d) := by
    have hup : Tendsto (fun n : ℕ ↦ d + 1 / ((n : ℝ) + 1)) atTop (𝓝 d) := by
      have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcast
      simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hc_ge
      fun n ↦ (hc_seq n).le
  obtain ⟨T, π, hπ, hcost_le⟩ := exists_isAdmissibleTraj_cost_le_of_tendsto hF hψ
    (tendsto_const_nhds (x := x)) (tendsto_const_nhds (x := y)) hπ_seq hc_lim
  refine ⟨T, π, hπ, le_antisymm ?_ (costDist_le_of_isAdmissibleTraj hπ)⟩
  rw [← hd_eq]
  exact ENNReal.ofReal_le_ofReal hcost_le

/-- `prop:CostProperties(c)` (part 2): when `IsClosed Xobst`, `HasConvexVelRunningCost ψ`, and
`clearance F Xobst ψ x < ⊤`, the witness set `wit(x)` is nonempty. -/
theorem witnessSet_nonempty_of_clearance_lt_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x : E}
    (hclr : clearance F Xobst ψ x < ⊤) :
    (witnessSet F Xobst ψ x).Nonempty := by
  let d : ℝ := (clearance F Xobst ψ x).toReal
  have hd_eq : ENNReal.ofReal d = clearance F Xobst ψ x := ENNReal.ofReal_toReal hclr.ne
  obtain ⟨c₀, hc₀, hψ_ge⟩ := hψ.unifPos.exists_pos_le
  have hψ_nn : ∀ p, 0 ≤ ψ p := fun p ↦ hc₀.le.trans (hψ_ge p)
  have hex : ∀ n : ℕ, ∃ y : E, ∃ T : ℝ, ∃ π : ℝ → E, y ∈ Xobst ∧
      IsAdmissibleTraj F Xobst x y T π ∧
      trajCost ψ T π < d + 1 / ((n : ℝ) + 1) := by
    intro n
    have hpos_d : 0 < d + 1 / ((n : ℝ) + 1) := by positivity
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : clearance F Xobst ψ x < ENNReal.ofReal (d + 1 / ((n : ℝ) + 1)) := by
      rw [← hd_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_d).mpr (by linarith)
    rw [clearance_def, iInf_lt_iff] at hlt
    obtain ⟨⟨y, hy⟩, hy_dist⟩ := hlt
    obtain ⟨T, π, hπ, hcost⟩ := exists_isAdmissibleTraj_of_costDist_lt hy_dist
    exact ⟨y, T, π, hy, hπ, (ENNReal.ofReal_lt_ofReal_iff hpos_d).mp hcost⟩
  choose y_seq T_seq π_seq hq_mem hq_adm hq_cost using hex
  have hB_le : ∀ n, trajCost ψ (T_seq n) (π_seq n) ≤ d + 1 := fun n ↦
    (hq_cost n).le.trans (by
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      linarith)
  obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
  let R_y : ℝ := max 0 ((‖x‖ + c_g / γ) * Real.exp (γ * ((d + 1) / c₀)))
  have hy_ball : ∀ n, y_seq n ∈ Metric.closedBall (0 : E) R_y := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hTn : T_seq n ≤ (d + 1) / c₀ :=
      (hq_adm n).unconstrained.time_le_of_cost_le hF hψ.unifPos.continuous hc₀ hψ_ge (hB_le n)
    have hbd := (hq_adm n).unconstrained.norm_le_gronwall_of_linearGrowth hγ hc_g hlin (T_seq n)
      ⟨(hq_adm n).unconstrained.nonneg, le_rfl⟩
    rw [(hq_adm n).unconstrained.end_eq] at hbd
    have hexp : Real.exp (γ * T_seq n) ≤ Real.exp (γ * ((d + 1) / c₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTn hγ.le)
    have hpos : 0 ≤ ‖x‖ + c_g / γ := add_nonneg (norm_nonneg _) (div_nonneg hc_g.le hγ.le)
    exact (hbd.trans (mul_le_mul_of_nonneg_left hexp hpos)).trans (le_max_right _ _)
  obtain ⟨y, _, φ, hφ_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : E) R_y).isSeqCompact hy_ball
  have hy_Xobst : y ∈ Xobst :=
    hX.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hq_mem (φ k))
  have hc_ge : ∀ n, d ≤ trajCost ψ (T_seq n) (π_seq n) := fun n ↦ by
    have hle : clearance F Xobst ψ x ≤ costDist F Xobst ψ x (y_seq n) := by
      rw [clearance_def]; exact iInf_le (fun z : Xobst ↦ costDist F Xobst ψ x z) ⟨y_seq n, hq_mem n⟩
    have hle2 := hle.trans (costDist_le_of_isAdmissibleTraj (ψ := ψ) (hq_adm n))
    rw [← hd_eq] at hle2
    exact (ENNReal.ofReal_le_ofReal_iff
      (trajCost_nonneg hψ_nn (hq_adm n).unconstrained.nonneg _)).mp hle2
  have hc_lim : Tendsto (fun k ↦ trajCost ψ (T_seq (φ k)) (π_seq (φ k))) atTop (𝓝 d) := by
    have hup : Tendsto (fun k : ℕ ↦ d + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 d) := by
      have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcast
      simpa only [add_zero] using (tendsto_const_nhds (x := d)).add hdiv
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun k ↦ hc_ge (φ k)) (fun k ↦ (hq_cost (φ k)).le)
  obtain ⟨T, π, hπ, hcost_le⟩ := exists_isAdmissibleTraj_cost_le_of_tendsto hF hψ
    (tendsto_const_nhds (x := x)) hy_lim (fun k ↦ hq_adm (φ k)) hc_lim
  have hy_fr : y ∈ frontier Xobst := by
    have hmem_fr := hπ.mem_closure_freeSpace_right
    rw [freeSpace_def] at hmem_fr
    rw [frontier_eq_closure_inter_closure]
    exact ⟨subset_closure hy_Xobst, hmem_fr⟩
  have hdist_eq : costDist F Xobst ψ x y = clearance F Xobst ψ x := by
    refine le_antisymm ?_ ?_
    · calc costDist F Xobst ψ x y ≤ ENNReal.ofReal (trajCost ψ T π) :=
            costDist_le_of_isAdmissibleTraj hπ
        _ ≤ ENNReal.ofReal d := ENNReal.ofReal_le_ofReal hcost_le
        _ = clearance F Xobst ψ x := hd_eq
    · rw [clearance_def]; exact iInf_le (fun z : Xobst ↦ costDist F Xobst ψ x z) ⟨y, hy_Xobst⟩
  exact ⟨y, mem_witnessSet_iff.mpr ⟨hy_fr, hdist_eq⟩⟩

/-- Optimal admissible trajectory reaching any witness `y ∈ wit(x)` when `clr(x) < ⊤`. -/
theorem exists_optimal_isAdmissibleTraj_of_mem_witnessSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E}
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {x y : E}
    (hclr : clearance F Xobst ψ x < ⊤) (hy : y ∈ witnessSet F Xobst ψ x) :
    ∃ T π, IsAdmissibleTraj F Xobst x y T π ∧
      ENNReal.ofReal (trajCost ψ T π) = clearance F Xobst ψ x := by
  have hy_eq : costDist F Xobst ψ x y = clearance F Xobst ψ x := (mem_witnessSet_iff.mp hy).2
  obtain ⟨T, π, hπ, hcost⟩ := exists_optimal_isAdmissibleTraj hF hψ (hy_eq ▸ hclr)
  exact ⟨T, π, hπ, hcost.trans hy_eq⟩

/-- Joint lower semicontinuity of `(x, y) ↦ d_c(x, y)` under `HasConvexVelRunningCost`. -/
theorem lowerSemicontinuous_costDist
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) :
    LowerSemicontinuous (fun p : E × E ↦ costDist F Xobst ψ p.1 p.2) := by
  intro ⟨x, y⟩ r hr
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ p : E × E, p ∈ Metric.ball (x, y) (1 / ((n : ℝ) + 1)) ∧
      costDist F Xobst ψ p.1 p.2 ≤ r := fun n ↦ by
    by_contra hnone
    push Not at hnone
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds (x, y) (by positivity)) hnone)
  choose p hp_ball hp_le using hex
  have hr_top : r < ⊤ := hr.trans_le le_top
  let rR : ℝ := r.toReal
  have hrR_eq : ENNReal.ofReal rR = r := ENNReal.ofReal_toReal hr_top.ne
  have hex_traj : ∀ n : ℕ, ∃ T : ℝ, ∃ π : ℝ → E,
      IsAdmissibleTraj F Xobst (p n).1 (p n).2 T π ∧
      trajCost ψ T π < rR + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos_r : 0 < rR + 1 / ((n : ℝ) + 1) := by positivity
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : costDist F Xobst ψ (p n).1 (p n).2 < ENNReal.ofReal (rR + 1 / ((n : ℝ) + 1)) := by
      refine (hp_le n).trans_lt ?_
      rw [← hrR_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr (by linarith)
    obtain ⟨T, π, hπ, hcost⟩ := exists_isAdmissibleTraj_of_costDist_lt hlt
    exact ⟨T, π, hπ, (ENNReal.ofReal_lt_ofReal_iff hpos_r).mp hcost⟩
  choose T_seq π_seq hπ_seq hc_seq using hex_traj
  have hc_mem : ∀ n, trajCost ψ (T_seq n) (π_seq n) ∈ Set.Icc 0 (rR + 1) := fun n ↦ by
    obtain ⟨c₀, hc₀, hge⟩ := hψ.unifPos.exists_pos_le
    refine ⟨trajCost_nonneg (fun q ↦ hc₀.le.trans (hge q)) (hπ_seq n).unconstrained.nonneg _, ?_⟩
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (hc_seq n).le.trans (by linarith)
  obtain ⟨c, _, φ, hφ_mono, hc_lim⟩ := isCompact_Icc.isSeqCompact hc_mem
  have hc_le_r : c ≤ rR := by
    have hup : Tendsto (fun k : ℕ ↦ rR + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 rR) := by
      have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcast
      simpa only [add_zero] using (tendsto_const_nhds (x := rR)).add hdiv
    exact le_of_tendsto_of_tendsto hc_lim hup (Eventually.of_forall fun k ↦ (hc_seq (φ k)).le)
  have hp_tend : Tendsto p atTop (𝓝 (x, y)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hp_ball n).trans_le (by
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact (one_div_le_one_div_of_le (by positivity) h1).trans hN.le)⟩
  have hx_lim : Tendsto (fun k ↦ (p (φ k)).1) atTop (𝓝 x) :=
    (continuous_fst.continuousAt.tendsto.comp hp_tend).comp hφ_mono.tendsto_atTop
  have hy_lim : Tendsto (fun k ↦ (p (φ k)).2) atTop (𝓝 y) :=
    (continuous_snd.continuousAt.tendsto.comp hp_tend).comp hφ_mono.tendsto_atTop
  obtain ⟨T, π, hπ, hcost_le⟩ :=
    exists_isAdmissibleTraj_cost_le_of_tendsto hF hψ hx_lim hy_lim (fun k ↦ hπ_seq (φ k)) hc_lim
  have hle : costDist F Xobst ψ x y ≤ r := by
    calc costDist F Xobst ψ x y ≤ ENNReal.ofReal (trajCost ψ T π) :=
          costDist_le_of_isAdmissibleTraj hπ
      _ ≤ ENNReal.ofReal rR := ENNReal.ofReal_le_ofReal (hcost_le.trans hc_le_r)
      _ = r := hrR_eq
  exact (not_le.mpr hr) hle

/-- Filter lower semicontinuity inequality `d_c(x, y) ≤ liminf d_c(x_n, y_n)`. -/
theorem costDist_le_liminf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {α : Type*} {f : Filter α}
    {x_seq y_seq : α → E} {x y : E}
    (hx_lim : Tendsto x_seq f (𝓝 x)) (hy_lim : Tendsto y_seq f (𝓝 y)) :
    costDist F Xobst ψ x y ≤ Filter.liminf (fun a ↦ costDist F Xobst ψ (x_seq a) (y_seq a)) f := by
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  have hnhd := lowerSemicontinuous_costDist hF Xobst hψ (x, y) r' hr'
  have hle := Filter.le_liminf_of_le
    (h := ((hx_lim.prodMk_nhds hy_lim).eventually hnhd).mono fun _ h ↦ h.le)
  exact hrr'.trans_le hle

/-- Lower semicontinuity of `x ↦ clr(x)` when `IsClosed Xobst` and `HasConvexVelRunningCost ψ`. -/
theorem lowerSemicontinuous_clearance
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) :
    LowerSemicontinuous (clearance F Xobst ψ) := by
  intro x r hr
  by_contra hnot
  have hex : ∀ n : ℕ, ∃ z : E, z ∈ Metric.ball x (1 / ((n : ℝ) + 1)) ∧
      clearance F Xobst ψ z ≤ r := fun n ↦ by
    by_contra hnone
    push Not at hnone
    exact hnot (Filter.mem_of_superset (Metric.ball_mem_nhds x (by positivity)) hnone)
  choose z_seq hz_ball hz_le using hex
  have hr_top : r < ⊤ := hr.trans_le le_top
  let rR : ℝ := r.toReal
  have hrR_eq : ENNReal.ofReal rR = r := ENNReal.ofReal_toReal hr_top.ne
  have hex_y : ∀ n : ℕ, ∃ y : E, ∃ T : ℝ, ∃ π : ℝ → E, y ∈ Xobst ∧
      IsAdmissibleTraj F Xobst (z_seq n) y T π ∧
      trajCost ψ T π < rR + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hpos_r : 0 < rR + 1 / ((n : ℝ) + 1) := by positivity
    have hpos_inv : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hlt : clearance F Xobst ψ (z_seq n) < ENNReal.ofReal (rR + 1 / ((n : ℝ) + 1)) := by
      refine (hz_le n).trans_lt ?_
      rw [← hrR_eq]
      exact (ENNReal.ofReal_lt_ofReal_iff hpos_r).mpr (by linarith)
    rw [clearance_def, iInf_lt_iff] at hlt
    obtain ⟨⟨y, hy⟩, hy_dist⟩ := hlt
    obtain ⟨T, π, hπ, hcost⟩ := exists_isAdmissibleTraj_of_costDist_lt hy_dist
    exact ⟨y, T, π, hy, hπ, (ENNReal.ofReal_lt_ofReal_iff hpos_r).mp hcost⟩
  choose y_seq T_seq π_seq hq_mem hq_adm hq_cost using hex_y
  obtain ⟨c₀, hc₀, hge⟩ := hψ.unifPos.exists_pos_le
  have hz_tend : Tendsto z_seq atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    exact ⟨N, fun n hn ↦ (hz_ball n).trans_le (by
      have h1 : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hn 1
      exact (one_div_le_one_div_of_le (by positivity) h1).trans hN.le)⟩
  obtain ⟨Rz, hRz⟩ := exists_forall_le_of_tendsto hz_tend.norm
  obtain ⟨γ, c_g, hγ, hc_g, hlin⟩ := hF.linearGrowth
  let R_y : ℝ := max 0 ((max Rz 0 + c_g / γ) * Real.exp (γ * ((rR + 1) / c₀)))
  have hy_ball : ∀ n, y_seq n ∈ Metric.closedBall (0 : E) R_y := fun n ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hB_le : trajCost ψ (T_seq n) (π_seq n) ≤ rR + 1 :=
      (hq_cost n).le.trans (by
        have h1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
        linarith)
    have hTn : T_seq n ≤ (rR + 1) / c₀ :=
      (hq_adm n).unconstrained.time_le_of_cost_le hF hψ.unifPos.continuous hc₀ hge hB_le
    have hbd := (hq_adm n).unconstrained.norm_le_gronwall_of_linearGrowth hγ hc_g hlin (T_seq n)
      ⟨(hq_adm n).unconstrained.nonneg, le_rfl⟩
    rw [(hq_adm n).unconstrained.end_eq] at hbd
    have hrz : ‖z_seq n‖ ≤ max Rz 0 := (hRz n).trans (le_max_left _ _)
    have hexp : Real.exp (γ * T_seq n) ≤ Real.exp (γ * ((rR + 1) / c₀)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hTn hγ.le)
    have hpos1 : 0 ≤ ‖z_seq n‖ + c_g / γ := add_nonneg (norm_nonneg _) (div_nonneg hc_g.le hγ.le)
    have hpos2 : 0 ≤ max Rz 0 + c_g / γ := add_nonneg (le_max_right _ _) (div_nonneg hc_g.le hγ.le)
    calc ‖y_seq n‖ ≤ (‖z_seq n‖ + c_g / γ) * Real.exp (γ * T_seq n) := hbd
      _ ≤ (‖z_seq n‖ + c_g / γ) * Real.exp (γ * ((rR + 1) / c₀)) :=
          mul_le_mul_of_nonneg_left hexp hpos1
      _ ≤ (max Rz 0 + c_g / γ) * Real.exp (γ * ((rR + 1) / c₀)) :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ ≤ R_y := le_max_right _ _
  obtain ⟨y, _, φ₁, hφ₁_mono, hy_lim⟩ :=
    (isCompact_closedBall (0 : E) R_y).isSeqCompact hy_ball
  have hy_Xobst : y ∈ Xobst :=
    hX.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hq_mem (φ₁ k))
  have hc_mem : ∀ k, trajCost ψ (T_seq (φ₁ k)) (π_seq (φ₁ k)) ∈ Set.Icc 0 (rR + 1) := fun k ↦ by
    refine ⟨trajCost_nonneg (fun p ↦ hc₀.le.trans (hge p))
      (hq_adm (φ₁ k)).unconstrained.nonneg _, ?_⟩
    have h1 : 1 / (((φ₁ k : ℕ) : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact (hq_cost (φ₁ k)).le.trans (by linarith)
  obtain ⟨c, _, φ₂, hφ₂_mono, hc_lim⟩ := isCompact_Icc.isSeqCompact hc_mem
  let φ : ℕ → ℕ := fun k ↦ φ₁ (φ₂ k)
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hc_le_r : c ≤ rR := by
    have hup : Tendsto (fun k : ℕ ↦ rR + 1 / ((φ k : ℝ) + 1)) atTop (𝓝 rR) := by
      have hcast : Tendsto (fun k : ℕ ↦ (φ k : ℝ) + 1) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hcast
      simpa only [add_zero] using (tendsto_const_nhds (x := rR)).add hdiv
    exact le_of_tendsto_of_tendsto hc_lim hup (Eventually.of_forall fun k ↦ (hq_cost (φ k)).le)
  obtain ⟨T, π, hπ, hcost_le⟩ := exists_isAdmissibleTraj_cost_le_of_tendsto hF hψ
    (hz_tend.comp hφ_mono.tendsto_atTop) (hy_lim.comp hφ₂_mono.tendsto_atTop)
    (fun k ↦ hq_adm (φ k)) hc_lim
  have hle : clearance F Xobst ψ x ≤ r := by
    calc clearance F Xobst ψ x ≤ costDist F Xobst ψ x y := by
          rw [clearance_def]; exact iInf_le (fun w : Xobst ↦ costDist F Xobst ψ x w) ⟨y, hy_Xobst⟩
      _ ≤ ENNReal.ofReal (trajCost ψ T π) := costDist_le_of_isAdmissibleTraj hπ
      _ ≤ ENNReal.ofReal rR := ENNReal.ofReal_le_ofReal (hcost_le.trans hc_le_r)
      _ = r := hrR_eq
  exact (not_le.mpr hr) hle

/-- Filter lower semicontinuity inequality `clr(x) ≤ liminf clr(x_n)`. -/
theorem clearance_le_liminf
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) {Xobst : Set E} (hX : IsClosed Xobst)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) {α : Type*} {f : Filter α}
    {x_seq : α → E} {x : E} (hx_lim : Tendsto x_seq f (𝓝 x)) :
    clearance F Xobst ψ x ≤ Filter.liminf (fun a ↦ clearance F Xobst ψ (x_seq a)) f := by
  refine le_of_forall_lt fun r hr ↦ ?_
  obtain ⟨r', hrr', hr'⟩ := exists_between hr
  have hnhd := lowerSemicontinuous_clearance hF hX hψ x r' hr'
  have hle := Filter.le_liminf_of_le (h := (hx_lim.eventually hnhd).mono fun _ h ↦ h.le)
  exact hrr'.trans_le hle

/-- `prop:CostProperties(e)` for `forwardReach`: `closure (F_ρ(x)) ⊆ F_μ(x)` when `ρ < μ` and
`0 < μ`. -/
theorem closure_forwardReach_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) (x : E) {ρ μ : ℝ}
    (hρμ : ρ < μ) (hμ : 0 < μ) :
    closure (forwardReach F Xobst ψ x ρ) ⊆ forwardReach F Xobst ψ x μ := by
  have hlsc : LowerSemicontinuous (fun y ↦ costDist F Xobst ψ x y) :=
    (lowerSemicontinuous_costDist hF Xobst hψ).comp (continuous_const.prodMk continuous_id)
  have hcl : IsClosed {y : E | costDist F Xobst ψ x y ≤ ENNReal.ofReal ρ} :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc) (ENNReal.ofReal ρ)
  have hsub : forwardReach F Xobst ψ x ρ ⊆ {y : E | costDist F Xobst ψ x y ≤ ENNReal.ofReal ρ} :=
    fun y hy ↦ (mem_forwardReach_iff.mp hy).le
  refine (closure_minimal hsub hcl).trans fun y hy ↦ ?_
  rw [mem_forwardReach_iff]
  exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hμ).mpr hρμ)

/-- `prop:CostProperties(e)` for `reverseReach`: `closure (R_ρ(x)) ⊆ R_μ(x)` when `ρ < μ` and
`0 < μ`. -/
theorem closure_reverseReach_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) (x : E) {ρ μ : ℝ}
    (hρμ : ρ < μ) (hμ : 0 < μ) :
    closure (reverseReach F Xobst ψ x ρ) ⊆ reverseReach F Xobst ψ x μ := by
  have hlsc : LowerSemicontinuous (fun y ↦ costDist F Xobst ψ y x) :=
    (lowerSemicontinuous_costDist hF Xobst hψ).comp (continuous_id.prodMk continuous_const)
  have hcl : IsClosed {y : E | costDist F Xobst ψ y x ≤ ENNReal.ofReal ρ} :=
    (lowerSemicontinuous_iff_isClosed_preimage.mp hlsc) (ENNReal.ofReal ρ)
  have hsub : reverseReach F Xobst ψ x ρ ⊆ {y : E | costDist F Xobst ψ y x ≤ ENNReal.ofReal ρ} :=
    fun y hy ↦ (mem_reverseReach_iff.mp hy).le
  refine (closure_minimal hsub hcl).trans fun y hy ↦ ?_
  rw [mem_reverseReach_iff]
  exact hy.trans_lt ((ENNReal.ofReal_lt_ofReal_iff hμ).mpr hρμ)

/-- `prop:CostProperties(e)` for `costBall`: `closure (B_ρ(x)) ⊆ B_μ(x)` when `ρ < μ` and `0 < μ`.
-/
theorem closure_costBall_subset
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : StandingHypotheses F) (Xobst : Set E)
    {ψ : E × E → ℝ} (hψ : HasConvexVelRunningCost ψ) (x : E) {ρ μ : ℝ}
    (hρμ : ρ < μ) (hμ : 0 < μ) :
    closure (costBall F Xobst ψ x ρ) ⊆ costBall F Xobst ψ x μ := by
  rw [costBall_def, costBall_def, closure_union]
  exact Set.union_subset_union
    (closure_forwardReach_subset hF Xobst hψ x hρμ hμ)
    (closure_reverseReach_subset hF Xobst hψ x hρμ hμ)

end AttainmentAndLSC

end Papers.arxiv_2208_07488

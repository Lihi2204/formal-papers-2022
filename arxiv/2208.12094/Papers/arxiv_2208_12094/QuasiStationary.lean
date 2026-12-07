module

/- Source paper attribution (adapted work):
Manuel Berkemeier, Sebastian Peitz, "Multi-Objective Trust-Region Filter Method for Nonlinear
Constraints using Inexact Gradients", arXiv:2208.12094 (v2, 2023-04-19),
https://arxiv.org/abs/2208.12094. Copyright © 2022 Manuel Berkemeier, Sebastian Peitz.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), without warranties (CC BY 4.0 Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the authors or licensor is implied. -/

public import Papers.arxiv_2208_12094.Algorithm
import Papers.arxiv_2208_12094.FiniteFilter
import Papers.arxiv_2208_12094.InfiniteFilter
import Papers.arxiv_2208_12094.KKTConvergence

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Convergence to Quasi-Stationary Points and End-to-End KKT Convergence

Formalization of the successful-restoration convergence analysis and end-to-end KKT convergence
uniting both Criticality Routine outcomes (infinite Criticality Routine loop and finite Criticality
Routine runs with infinite or finite filter updates) from Manuel Berkemeier and Sebastian Peitz,
*Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using Inexact Gradients*
(`arXiv:2208.12094v2`):

- `convergence1` (Theorem 3, `.tex:3565-3607`, finite-CR successful-restoration branch): existence
  of a subsequence `{x_{φ r}}` converging to a feasible quasi-stationary limit point `xBar`, with
  `θ_{φ r} → 0`, `χ_{φ r} → 0`, `χ_{2, φ r} → 0`, `Δ_{φ r} → 0`, `n_{φ r} → 0`, and `C^2`
  problem data on an open neighborhood of `xBar`;
- `quasiStationary_of_infiniteCrit`: quasi-stationary limit and KKT transfer on the infinite
  Criticality Routine branch via `infinite_crit_routine` and
  `infinite_crit_routine_isMultiobjectiveKKT`;
- `quasiStationary_of_successful_restoration`: combined successful-restoration convergence uniting
  infinite Criticality Routine looping and finite Criticality Routine outer `TrustRegionFilterRun`
  executions;
- `isMultiobjectiveKKT_of_convergence1_subseq`, `convergence_to_kkt_of_hasMFCQ`, and
  `convergence_to_kkt_of_global_hasMFCQ`: end-to-end KKT convergence under `HasMFCQ`.

## Formalization Notes

The source theorem (Theorem 3, `.tex:3565-3607`) also mentions the alternative in which an external
restoration procedure `(R)` (`.tex:1461-1465`) fails by converging to an infeasible first-order
critical point of `θ`. Because the source leaves `(R)` and nonsmooth first-order criticality of
`θ` unspecified, assumes at `.tex:1471` that restoration always succeeds, and restricts its proof
(`.tex:3598-3607`) to the successful-restoration case, the formalization covers the
successful-restoration branch (both infinite Criticality Routine looping and outer
`TrustRegionFilterRun` traces).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section QuasiStationaryHelpers

private lemma continuousOn_infeasibility_compact {n K M P : ℕ}
    {prob : MultiobjectiveProblem n K M P} {S : Set (EuclideanSpace ℝ (Fin n))} {Lf Lg Lh : ℝ}
    (hcb : AssClosedBoundedSmooth prob S Lf Lg Lh)
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hx_mem : ∀ k, xSeq k ∈ S)
    {xBar : EuclideanSpace ℝ (Fin n)} {φ : ℕ → ℕ}
    (hx_lim : Tendsto (xSeq ∘ φ) atTop (𝓝 xBar))
    (hθ_lim : Tendsto (fun r ↦ prob.infeasibility (xSeq (φ r))) atTop (𝓝 0)) :
    prob.infeasibility xBar = 0 ∧ prob.IsFeasible xBar := by
  obtain ⟨Kset, hK_comp, hSK, hsm⟩ := (assClosedBoundedSmooth_iff ..).mp hcb
  have hxBar_K : xBar ∈ Kset :=
    hK_comp.isClosed.mem_of_tendsto hx_lim (Eventually.of_forall fun r ↦ hSK (hx_mem (φ r)))
  let hcbK : AssClosedBoundedSmooth prob Kset Lf Lg Lh :=
    (assClosedBoundedSmooth_iff ..).mpr ⟨Kset, hK_comp, subset_rfl, hsm⟩
  have hcont : ContinuousWithinAt prob.infeasibility Kset xBar :=
    hcbK.continuousOn_infeasibility xBar hxBar_K
  have hlim_val : Tendsto (fun r ↦ prob.infeasibility (xSeq (φ r))) atTop
      (𝓝 (prob.infeasibility xBar)) :=
    hcont.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
      (Eventually.of_forall fun r ↦ hSK (hx_mem (φ r))))
  have h0 : prob.infeasibility xBar = 0 := tendsto_nhds_unique hlim_val hθ_lim
  exact ⟨h0, (prob.infeasibility_eq_zero_iff xBar).mp h0⟩

end QuasiStationaryHelpers

/-! ### 1. Quasi-Stationary Convergence and End-to-End KKT Convergence -/

section MainConvergence

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P}
  {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)

private lemma exists_quasiStationary_subseq
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ r, φ r ∉ run.restoreIndices) ∧
      Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) := by
  by_cases hZ : run.filterIndices.Infinite
  · obtain ⟨φ, hφ_mono, _, hφ_nonR, hθ, hχ, hχTwo, hΔ⟩ :=
      infinite_filter_iterations_convergence run hcb hnorms hfl hhess hsd hnorm hZ
    exact ⟨φ, hφ_mono, hφ_nonR, hθ, hχ, hχTwo, hΔ⟩
  · have hZ_fin : run.filterIndices.Finite := Set.not_infinite.mp hZ
    obtain ⟨k₀, hk₀⟩ := run.exists_filterIndices_tail hZ_fin
    have hθ_lim := (finite_filter_iter_implies_feasibility run hcb hnorms hfl hZ_fin).1
    obtain ⟨⟨hχ_liminf, _⟩, hΔ_of_χ⟩ :=
      finite_filter_iterations_crit_min_convergence run hcb hnorms hfl hhess hsd hnorm hZ_fin
    have hχ_nn : ∀ᶠ k in atTop, 0 ≤ run.χ k :=
      (eventually_ge_atTop k₀).mono fun k hk ↦ run.chi_nonneg (hnorms.prob k) (hk₀ k hk).2.1
    have hχ_ub : ∃ B, ∀ᶠ k in atTop, run.χ k ≤ B :=
      ⟨1, Eventually.of_forall fun k ↦ by rw [run.χ_def, modCrit_apply]; exact min_le_left 1 _⟩
    have hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, k ≥ k₀ ∧ run.χ k < δ := by
      intro δ hδ N
      obtain ⟨k, hk_ge, hk_lt⟩ :=
        (liminf_eq_zero_iff_frequently_lt hχ_nn hχ_ub).mp hχ_liminf δ hδ (max N k₀)
      exact ⟨k, by omega, by omega, hk_lt⟩
    obtain ⟨φ, hφ_mono, hφ_ge, hφ_χ⟩ := exists_strictMono_tendsto_zero_of_frequently_lt_on
      (fun k hk ↦ run.chi_nonneg (hnorms.prob k) (hk₀ k hk).2.1) hfreq
    have hφ_nonR : ∀ r, φ r ∉ run.restoreIndices := fun r ↦ (hk₀ (φ r) (hφ_ge r)).2.1
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
    have hφ_χTwo : Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) :=
      squeeze_zero (fun r ↦ run.chiTwo_nonneg (hφ_nonR r))
        (fun r ↦ (run.chiTwo_equiv_chi hnorms (hφ_nonR r)).2)
        (by simpa only [Function.comp_def, mul_zero] using hφ_χ.const_mul c)
    exact ⟨φ, hφ_mono, hφ_nonR, hθ_lim.comp hφ_mono.tendsto_atTop, hφ_χ, hφ_χTwo,
      hΔ_of_χ hφ_mono.tendsto_atTop hφ_χ⟩

/-- **Outer convergence to a quasi-stationary point**: under the
standing assumptions (`AssClosedBoundedSmooth`, `IsUniformlyEquivNorms`,
`IsFullyLinearProblemModels`, `AssHessNormBounded`, `AssSufficientDecrease`, and
`NormalStepsBounded`), every outer run with finite Criticality Routine executions and successful
restorations possesses a subsequence `{x_{φ r}}` converging to a feasible quasi-stationary limit
point `xBar`, with `θ_{φ r} → 0`, `χ_{φ r} → 0`, `χ_{2, φ r} → 0`, `Δ_{φ r} → 0`, `n_{φ r} → 0`,
and `C^2` problem data on an open neighborhood of `xBar`. -/
theorem convergence1
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) :
    ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      (∀ r, φ r ∉ run.restoreIndices) ∧
      Tendsto (run.xSeq ∘ φ) atTop (𝓝 xBar) ∧
      prob.IsFeasible xBar ∧
      prob.infeasibility xBar = 0 ∧
      Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.nSeq ∘ φ) atTop (𝓝 0) ∧
      ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
        (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
        (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
        (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U) := by
  obtain ⟨φ, hφ_mono, hφ_nonR, hφ_θ, hφ_χ, hφ_χTwo, hφ_Δ⟩ :=
    exists_quasiStationary_subseq run hcb hnorms hfl hhess hsd hnorm
  obtain ⟨xBar, ψ, hψ_mono, hx_lim, U, hU_open, hxBar_U, hUf, hUg, hUh⟩ :=
    hcb.exists_convergent_subseq (fun r ↦ run.iterate_mem_covering (φ r))
  set σ : ℕ → ℕ := φ ∘ ψ
  have hσ_mono : StrictMono σ := hφ_mono.comp hψ_mono
  have hψ_top : Tendsto ψ atTop atTop := hψ_mono.tendsto_atTop
  have hσ_nonR : ∀ r, σ r ∉ run.restoreIndices := fun r ↦ hφ_nonR (ψ r)
  have hσ_θ : Tendsto (run.θ ∘ σ) atTop (𝓝 0) := hφ_θ.comp hψ_top
  have hσ_Δ : Tendsto (run.ΔSeq ∘ σ) atTop (𝓝 0) := hφ_Δ.comp hψ_top
  have hσ_θ_val : Tendsto (fun r ↦ prob.infeasibility (run.xSeq (σ r))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, run.θ_def] using hσ_θ
  obtain ⟨h0, hfeas⟩ :=
    continuousOn_infeasibility_compact hcb run.iterate_mem_covering hx_lim hσ_θ_val
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
  have hσ_n : Tendsto (run.nSeq ∘ σ) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun r ↦ ?_)
      (by simpa only [Function.comp_def, mul_zero] using (hσ_Δ.const_mul C.cDelta).const_mul c)
    calc ‖(run.nSeq ∘ σ) r‖ ≤ c * run.νTr (σ r) (run.nSeq (σ r)) :=
          (hnorms.tr (σ r)).norm_le_mul _
      _ ≤ c * (C.cDelta * run.ΔSeq (σ r)) := mul_le_mul_of_nonneg_left
          ((run.normalStep_compatible_Δ (hσ_nonR r)).le_mul C.hcDelta_pos.le
            (run.hΔ_pos (σ r)).le) hc_pos.le
  exact ⟨xBar, σ, hσ_mono, hσ_nonR, hx_lim, hfeas, h0, hσ_θ, hφ_χ.comp hψ_top,
    hφ_χTwo.comp hψ_top, hσ_Δ, hσ_n, U, hU_open, hxBar_U, hUf, hUh, hUg⟩

/-- **KKT transfer for any outer convergence subsequence**: if a subsequence `{σ r}` of
non-restoration iterations converges to a feasible limit `xBar` satisfying `HasMFCQ xBar`, with
`χ_{2, σ r} → 0`, `Δ_{σ r} → 0`, and `n_{σ r} → 0` under `IsFullyLinearProblemModels` and local
`C^2` smoothness near `xBar`, then `xBar` is a multi-objective KKT point of `prob`. -/
theorem isMultiobjectiveKKT_of_convergence1_subseq
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    {xBar : EuclideanSpace ℝ (Fin n)} {σ : ℕ → ℕ}
    (hσ_nonR : ∀ r, σ r ∉ run.restoreIndices)
    (hx_lim : Tendsto (run.xSeq ∘ σ) atTop (𝓝 xBar))
    (hfeas : prob.IsFeasible xBar)
    (hχTwo_lim : Tendsto (run.χTwo ∘ σ) atTop (𝓝 0))
    (hΔ_lim : Tendsto (run.ΔSeq ∘ σ) atTop (𝓝 0))
    (hn_lim : Tendsto (run.nSeq ∘ σ) atTop (𝓝 0))
    (hSmooth : ∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ xBar ∈ U ∧
      (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
      (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
      (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U))
    (hmfcq : prob.HasMFCQ xBar) :
    prob.IsMultiobjectiveKKT xBar := by
  have hxN_ball : ∀ r, run.xSeq (σ r) + run.nSeq (σ r) ∈
      trustRegionBall (run.νTr (σ r)) (run.xSeq (σ r)) (run.ΔSeq (σ r)) ∩ run.covering :=
    fun r ↦ by
      have hmem : run.xSeq (σ r) + run.nSeq (σ r) ∈
          trustRegionBall (run.νTr (σ r)) (run.xSeq (σ r)) (run.ΔSeq (σ r)) := by
        simpa only [mem_trustRegionBall_iff, add_sub_cancel_left] using
          (run.normalStep_compatible_Δ (hσ_nonR r)).le_radius C.hcDelta_pos.le
            C.hcDelta_lt_one.le (run.hΔ_pos (σ r)).le
      exact ⟨hmem, run.trustRegionBall_subset_covering (σ r) hmem⟩
  have hχTwo_eq : (fun r ↦ modCrit (critVal (run.mf (σ r)) (run.xSeq (σ r) + run.nSeq (σ r))
      (approxLinearizedFeasibleSet (run.mh (σ r)) (run.mg (σ r)) (run.xSeq (σ r)))
      (normTwoSeminorm n))) = run.χTwo ∘ σ := by
    ext r; rw [Function.comp_apply, run.χTwo_def, run.ωTwo_def, run.xN_def, run.linFeas_def]
  have hω_lim : Tendsto (fun r ↦ critVal (run.mf (σ r)) (run.xSeq (σ r) + run.nSeq (σ r))
      (approxLinearizedFeasibleSet (run.mh (σ r)) (run.mg (σ r)) (run.xSeq (σ r)))
      (normTwoSeminorm n)) atTop (𝓝 0) :=
    (tendsto_modCrit_zero_iff _).mpr (hχTwo_eq.symm ▸ hχTwo_lim)
  have hflσ := fun r ↦ (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 (σ r))
  exact kkt_of_inexact_quasiStationary_limit hSmooth (fun r ↦ run.iterate_mem_covering (σ r))
    hxN_ball (fun r ↦ (hflσ r).1) (fun r ↦ (hflσ r).2.1)
    (fun r ↦ (hflσ r).2.2.1) (fun r ↦ (run.hnonrestore_normal (σ r) (hσ_nonR r)).1.mem)
    hx_lim hn_lim hΔ_lim hfeas hω_lim hmfcq

/-- **End-to-end KKT convergence on finite-CR runs**: under all standing assumptions, `run` has a
subsequence `{x_{φ r}}` converging to a feasible quasi-stationary point `xBar` such that
`prob.HasMFCQ xBar → prob.IsMultiobjectiveKKT xBar`. -/
theorem convergence_to_kkt_of_hasMFCQ
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) :
    ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (run.xSeq ∘ φ) atTop (𝓝 xBar) ∧
      prob.IsFeasible xBar ∧
      Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) ∧
      (prob.HasMFCQ xBar → prob.IsMultiobjectiveKKT xBar) := by
  obtain ⟨xBar, φ, hφ_mono, hφ_nonR, hx_lim, hfeas, _, hθ_lim, hχ_lim, hχTwo_lim, hΔ_lim, hn_lim,
      hSmooth⟩ :=
    convergence1 run hcb hnorms hfl hhess hsd hnorm
  exact ⟨xBar, φ, hφ_mono, hx_lim, hfeas, hθ_lim, hχ_lim, hΔ_lim,
    fun hmfcq ↦ isMultiobjectiveKKT_of_convergence1_subseq run hfl hφ_nonR hx_lim hfeas
      hχTwo_lim hΔ_lim hn_lim hSmooth hmfcq⟩

/-- **Global-MFCQ specialization on finite-CR runs**: if MFCQ holds at every feasible point, then
`run` converges along a subsequence to a multi-objective KKT point of `prob`. -/
theorem convergence_to_kkt_of_global_hasMFCQ
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded)
    (hmfcq : ∀ x, prob.IsFeasible x → prob.HasMFCQ x) :
    ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
      StrictMono φ ∧
      Tendsto (run.xSeq ∘ φ) atTop (𝓝 xBar) ∧
      prob.IsFeasible xBar ∧
      prob.IsMultiobjectiveKKT xBar := by
  obtain ⟨xBar, φ, hφ_mono, hx_lim, hfeas, _, _, _, hkkt⟩ :=
    convergence_to_kkt_of_hasMFCQ run hcb hnorms hfl hhess hsd hnorm
  exact ⟨xBar, φ, hφ_mono, hx_lim, hfeas, hkkt (hmfcq xBar hfeas)⟩

/-- **Quasi-stationary and KKT convergence on the infinite Criticality Routine branch**: if the
Criticality Routine loops infinitely at `x` inside `S` under `AssClosedBoundedSmooth`, equivalent
norms, fully linear surrogates, and constraint interpolation, then `x` is feasible (`θ(x) = 0`),
`δ_j → 0`, `χ_j → 0`, `prob` is locally `C^2` near `x`, and `HasMFCQ x → IsMultiobjectiveKKT x`. -/
theorem quasiStationary_of_infiniteCrit
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {ΔBar : ℝ}
    {νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))}
    {c cProb Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (crit : CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb)
    (hcb : AssClosedBoundedSmooth prob S Lf Lg Lh)
    (hball : trustRegionBall νTr x ΔBar ⊆ S)
    (hνTr : IsEquivNorm c νTr) (hνProb : IsEquivNorm cProb νProb)
    (hfl_f : ∀ j : ℕ, IsFullyLinearVecOn prob.obj (crit.mf j) S x (crit.δ j) νTr
      ef edotF LhatF)
    (hfl_g : ∀ j : ℕ, IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr
      eg edotG LhatG)
    (hfl_h : ∀ j : ℕ, IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr
      eh edotH LhatH)
    (hint_g : ∀ j : ℕ, IsInterpolatingVecAt prob.ineqCon (crit.mg j) x)
    (hint_h : ∀ j : ℕ, IsInterpolatingVecAt prob.eqCon (crit.mh j) x) :
    prob.IsFeasible x ∧ prob.infeasibility x = 0 ∧
      Tendsto crit.δ atTop (𝓝 0) ∧ Tendsto crit.chi atTop (𝓝 0) ∧
      (∃ U : Set (EuclideanSpace ℝ (Fin n)), IsOpen U ∧ x ∈ U ∧
        (∀ l, ContDiffOn ℝ 2 (prob.obj l) U) ∧
        (∀ i, ContDiffOn ℝ 2 (prob.eqCon i) U) ∧
        (∀ j, ContDiffOn ℝ 2 (prob.ineqCon j) U)) ∧
      (prob.HasMFCQ x → prob.IsMultiobjectiveKKT x) := by
  have hxS : x ∈ S := hball (self_mem_trustRegionBall νTr x crit.hΔBar_pos.le)
  have hinf := infinite_crit_routine crit hνTr hνProb hxS hfl_g hfl_h hint_g hint_h
  have hfeas : prob.IsFeasible x := (prob.infeasibility_eq_zero_iff x).mp hinf.1
  have hSmooth := hcb.exists_open_contDiffOn hxS
  exact ⟨hfeas, hinf.1, hinf.2.1, hinf.2.2, hSmooth, fun hmfcq ↦
    infinite_crit_routine_isMultiobjectiveKKT crit hSmooth hball hνTr hνProb hfl_f hfl_g hfl_h
      hint_g hint_h hmfcq⟩

/-- **Unified successful-restoration convergence**: uniting the infinite Criticality Routine
branch (`.inl ⟨x, ΔBar, νTr, νProb, crit⟩`) and the finite-CR successful-restoration outer branch
(`.inr run`) under the standing assumptions, either `crit` stalls at a feasible point `x` with
`δ_j → 0`, `χ_j → 0`, and `HasMFCQ x → IsMultiobjectiveKKT x`, or `run` possesses a subsequence
`φ` outside `restoreIndices` converging to a feasible limit `xBar` along which `run.θ ∘ φ → 0`,
`run.χ ∘ φ → 0`, `run.χTwo ∘ φ → 0`, `run.ΔSeq ∘ φ → 0`, `run.nSeq ∘ φ → 0`, and
`HasMFCQ xBar → IsMultiobjectiveKKT xBar`. -/
theorem quasiStationary_of_successful_restoration
    {S : Set (EuclideanSpace ℝ (Fin n))}
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob S Lf Lg Lh)
    (exec :
      (Σ (x : EuclideanSpace ℝ (Fin n)) (ΔBar : ℝ)
         (νTr νProb : Seminorm ℝ (EuclideanSpace ℝ (Fin n))),
         CriticalityRoutineInfinite n K M P C x ΔBar νTr νProb) ⊕
      TrustRegionFilterRun n K M P prob C)
    (hExec : match exec with
      | .inl ⟨x, ΔBar, νTr, νProb, crit⟩ =>
          trustRegionBall νTr x ΔBar ⊆ S ∧
          IsEquivNorm c νTr ∧ IsEquivNorm c νProb ∧
          (∀ j : ℕ, IsFullyLinearVecOn prob.obj (crit.mf j) S x (crit.δ j) νTr
            ef edotF LhatF) ∧
          (∀ j : ℕ, IsFullyLinearVecOn prob.ineqCon (crit.mg j) S x (crit.δ j) νTr
            eg edotG LhatG) ∧
          (∀ j : ℕ, IsFullyLinearVecOn prob.eqCon (crit.mh j) S x (crit.δ j) νTr
            eh edotH LhatH) ∧
          (∀ j : ℕ, IsInterpolatingVecAt prob.ineqCon (crit.mg j) x) ∧
          (∀ j : ℕ, IsInterpolatingVecAt prob.eqCon (crit.mh j) x)
      | .inr run =>
          run.covering ⊆ S ∧
          IsUniformlyEquivNorms c run.νTr run.νProb ∧
          IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
            run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
            c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH ∧
          AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H ∧
          AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
            run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W ∧
          run.NormalStepsBounded) :
    match exec with
    | .inl ⟨x, _, _, _, crit⟩ =>
        prob.IsFeasible x ∧ prob.infeasibility x = 0 ∧
        Tendsto crit.δ atTop (𝓝 0) ∧ Tendsto crit.chi atTop (𝓝 0) ∧
        (prob.HasMFCQ x → prob.IsMultiobjectiveKKT x)
    | .inr run =>
        ∃ (xBar : EuclideanSpace ℝ (Fin n)) (φ : ℕ → ℕ),
          StrictMono φ ∧ (∀ r, φ r ∉ run.restoreIndices) ∧
          Tendsto (run.xSeq ∘ φ) atTop (𝓝 xBar) ∧
          prob.IsFeasible xBar ∧ prob.infeasibility xBar = 0 ∧
          Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
          Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
          Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) ∧
          Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) ∧
          Tendsto (run.nSeq ∘ φ) atTop (𝓝 0) ∧
          (prob.HasMFCQ xBar → prob.IsMultiobjectiveKKT xBar) := by
  cases exec with
  | inl critPack =>
    rcases critPack with ⟨x, ΔBar, νTr, νProb, crit⟩
    rcases hExec with
      ⟨hball, hνTr, hνProb, hfl_f, hfl_g, hfl_h, hint_g, hint_h⟩
    obtain ⟨hfeas, hθ0, hδ_lim, hχ_lim, _, hkkt⟩ :=
      quasiStationary_of_infiniteCrit crit hcb hball hνTr hνProb hfl_f hfl_g hfl_h hint_g hint_h
    exact ⟨hfeas, hθ0, hδ_lim, hχ_lim, hkkt⟩
  | inr run =>
    rcases hExec with ⟨hcov, hnorms, hfl, hhess, hsd, hnorm⟩
    obtain ⟨Kset, hK_comp, hSK, hsm⟩ := (assClosedBoundedSmooth_iff ..).mp hcb
    have hcbRun : AssClosedBoundedSmooth prob run.covering Lf Lg Lh :=
      (assClosedBoundedSmooth_iff ..).mpr ⟨Kset, hK_comp, hcov.trans hSK, hsm⟩
    obtain ⟨xBar, φ, hφ_mono, hφ_nonR, hx_lim, hfeas, hθ0, hθ_lim, hχ_lim, hχTwo_lim, hΔ_lim,
        hn_lim, hSmooth⟩ :=
      convergence1 run hcbRun hnorms hfl hhess hsd hnorm
    exact ⟨xBar, φ, hφ_mono, hφ_nonR, hx_lim, hfeas, hθ0, hθ_lim, hχ_lim, hχTwo_lim,
      hΔ_lim, hn_lim, fun hmfcq ↦ isMultiobjectiveKKT_of_convergence1_subseq run hfl hφ_nonR
        hx_lim hfeas hχTwo_lim hΔ_lim hn_lim hSmooth hmfcq⟩

end MainConvergence

end Papers.arxiv_2208_12094

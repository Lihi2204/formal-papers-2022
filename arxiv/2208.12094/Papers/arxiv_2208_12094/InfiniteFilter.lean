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

public import Papers.arxiv_2208_12094.DecreaseBounds

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Infinitely Many Filter Iterations

Formalization of the infinitely-many-filter-iterations convergence analysis from Manuel Berkemeier
and Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using
Inexact Gradients* (`arXiv:2208.12094v2`):

- `infinite_filter_iters_imply_feasibility`: constraint violation converges to `0`
  along `filterIndices`;
- `prop_infinite_filter_iters_imply_feasibility`: full sequence `run.θ k → 0`;
- `del_to_zero`: trust-region radius converges to `0` along
  `filterIndices`;
- `del_bounded` (Lemma 16, `.tex:3115-3138`, repaired with `(LB)` on rejected non-restoration
  predecessors): lower-bounded criticality forces a contradictory positive lower bound on radii;
- `infinite_filter_iterations_convergence`: unconditional non-restoration subsequence
  in `filterIndices ∪ {m | m + 1 ∈ restoreIndices ∧ m ∉ acceptIndices}` with `θ, χ, χ₂, Δ → 0`;
- `infinite_filter_iterations_convergence_of_lb_reject`: `{k_ℓ} ⊆ filterIndices` variant when
  `(LB)` holds at rejected predecessors.

## Formalization Notes

1. **Lower bound `(LB)` on unsuccessful predecessors**: because surrogate models may change
   after a rejected step, applying `non_restore_iteration` requires `(LB)` on rejected predecessors
   `m ∉ acceptIndices`. `del_bounded` and `infinite_filter_iterations_convergence_of_lb_reject`
   state this hypothesis explicitly (see `del_bounded_infinite_filter_counterexample`), while
   `infinite_filter_iterations_convergence` establishes unconditionally that a non-restoration
   subsequence in `filterIndices ∪ {m | m + 1 ∈ restoreIndices ∧ m ∉ acceptIndices}` satisfies
   `θ → 0`, `χ → 0`, `χ₂ → 0`, and `Δ → 0`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section InfiniteFilterHelpers

private lemma tendsto_κθ_rpow_zero {κθ ψ : ℝ} (hκθ : 0 < κθ) (hψ : 0 < ψ)
    {u : ℕ → ℝ} (hu0 : ∀ k, 0 ≤ u k) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ κθ * (u k) ^ ψ) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop] at hu ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hu ((ε / κθ) ^ (1 / ψ)) (Real.rpow_pos_of_pos (div_pos hε hκθ) _)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hlt : u k < (ε / κθ) ^ (1 / ψ) := by
    have hd := hN k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hu0 k)] at hd
  have hrpow := Real.rpow_lt_rpow (hu0 k) hlt hψ
  rw [← Real.rpow_mul (div_pos hε hκθ).le, one_div_mul_cancel hψ.ne', Real.rpow_one] at hrpow
  have hnn : 0 ≤ κθ * (u k) ^ ψ := mul_nonneg hκθ.le (Real.rpow_nonneg (hu0 k) _)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  exact (mul_lt_mul_of_pos_left hrpow hκθ).trans_eq (mul_div_cancel₀ ε hκθ.ne')

private lemma infFilter_setup {n K M P : ℕ} [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
    (run : TrustRegionFilterRun n K M P prob C)
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H) :
    0 < c ∧ 0 < H ∧ 0 < ef ∧ 0 < max edotG edotH ∧ ∃ cUbj > 0,
      0 < cUbθConst C c Lg Lh edotG edotH cUbj ∧
      ∀ k, (∀ l : Fin K, ‖gradient (run.mf k l) (run.xSeq k)‖ ≤ cUbj) ∧
           (∀ i : Fin M, ‖gradient (prob.eqCon i) (run.xSeq k)‖ ≤ cUbj) ∧
           (∀ j : Fin P, ‖gradient (prob.ineqCon j) (run.xSeq k)‖ ≤ cUbj) := by
  obtain ⟨cUbj, hcUbj_pos, hcUbj⟩ := bounded_model_gradients run hcb hfl
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
  have hH_pos : 0 < H := ((assHessNormBounded_iff ..).mp hhess).1
  have hfl0 := (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 0)
  have hef_pos : 0 < ef := ((isFullyLinearVecOn_def ..).mp hfl0.1).1
  have hedot_pos : 0 < max edotG edotH :=
    lt_of_lt_of_le ((isFullyLinearVecOn_def ..).mp hfl0.2.1).2.1 (le_max_left _ _)
  exact ⟨hc_pos, hH_pos, hef_pos, hedot_pos, cUbj, hcUbj_pos,
    cUbθConst_pos hc_pos hedot_pos hcUbj_pos.le,
    fun k ↦ ⟨fun l ↦ ((hcUbj k).1 l).2.1, fun i ↦ ((hcUbj k).2.2 i).1,
      fun j ↦ ((hcUbj k).2.1 j).1⟩⟩

end InfiniteFilterHelpers

/-! ### 1. Infinitely Many Filter Iterations -/

section InfiniteFilterIterations

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P}
  {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)

/-- **Filter-iteration feasibility**:
if infinitely many filter iterations occur under `AssClosedBoundedSmooth`, then the constraint
violation converges to `0` along `filterIndices`. -/
theorem infinite_filter_iters_imply_feasibility {Lf Lg Lh : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hZ : run.filterIndices.Infinite) :
    Tendsto (fun l ↦ run.θ (Nat.nth (· ∈ run.filterIndices) l)) atTop (𝓝 0) ∧
      Tendsto run.θ (atTop ⊓ principal run.filterIndices) (𝓝 0) :=
  ⟨tendsto_nth_filterIndices_zero C.hγθ_pos C.hγθ_lt_one
    (fun k ↦ by simpa only [run.θ_def] using prob.infeasibility_nonneg (run.xSeq k))
    (by simpa only [← run.θ_def] using hcb.exists_bound_infeasibility run.iterate_mem_covering)
    (by simpa only [← run.Φ_def] using hcb.exists_bounds_maxScalar run.iterate_mem_covering)
    (fun _ hk ↦ run.filterSeq_add hk) (fun _ hk ↦ run.filterSeq_keep hk)
    run.isAcceptablePair_seq hZ,
  tendsto_filterIndices_zero C.hγθ_pos C.hγθ_lt_one
    (fun k ↦ by simpa only [run.θ_def] using prob.infeasibility_nonneg (run.xSeq k))
    (by simpa only [← run.θ_def] using hcb.exists_bound_infeasibility run.iterate_mem_covering)
    (by simpa only [← run.Φ_def] using hcb.exists_bounds_maxScalar run.iterate_mem_covering)
    (fun _ hk ↦ run.filterSeq_add hk) (fun _ hk ↦ run.filterSeq_keep hk)
    run.isAcceptablePair_seq⟩

/-- **Full-sequence feasibility on infinite filter iterations**: if infinitely many filter
iterations
occur under `AssClosedBoundedSmooth`, then the full constraint-violation sequence `run.θ k`
converges to `0`. -/
theorem prop_infinite_filter_iters_imply_feasibility {Lf Lg Lh : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hZ : run.filterIndices.Infinite) :
    Tendsto run.θ atTop (𝓝 0) :=
  tendsto_zero_of_infinite_filterIndices C.hγθ_pos C.hγθ_lt_one C.hν₁_pos C.hκθ_pos C.hψ_pos
    (fun k ↦ by simpa only [run.θ_def] using prob.infeasibility_nonneg (run.xSeq k))
    (by simpa only [← run.θ_def] using hcb.exists_bound_infeasibility run.iterate_mem_covering)
    (by simpa only [← run.Φ_def] using hcb.exists_bounds_maxScalar run.iterate_mem_covering)
    (fun _ hk ↦ run.filterSeq_add hk) (fun _ hk ↦ run.filterSeq_keep hk)
    run.isAcceptablePair_seq hZ (fun _ hk ↦ run.nonFilter_step_eq_or_decrease hk)

private lemma not_subseq_filterIndices_bdd_below_radius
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
    (hZ : run.filterIndices.Infinite)
    {kSub : ℕ → ℕ} (hkSub_top : Tendsto kSub atTop atTop)
    (hkSub_inf : ({l : ℕ | kSub l ∈ run.filterIndices}).Infinite)
    {ΔMin : ℝ} (hΔMin_pos : 0 < ΔMin) (hΔMin : ∀ l, ΔMin ≤ run.ΔSeq (kSub l)) :
    False := by
  have hθ_lim := prop_infinite_filter_iters_imply_feasibility run hcb hZ
  have hθ_sub : Tendsto (fun l ↦ run.θ (kSub l)) atTop (𝓝 0) := hθ_lim.comp hkSub_top
  obtain ⟨hc_pos, hH_pos, _, _, cUbj, _, _, hgrad⟩ := infFilter_setup run hcb hnorms hfl hhess
  set z : ℝ := (1 / c) * min C.εχ (ΔMin / C.M)
  have hz_pos : 0 < z :=
    mul_pos (one_div_pos.mpr hc_pos) (lt_min C.hεχ_pos (div_pos hΔMin_pos C.hM_pos))
  set η : ℝ := C.cSd * z * min (z / C.W) ΔMin
  have hη_pos : 0 < η := mul_pos (mul_pos C.hcSd_pos hz_pos)
    (lt_min (div_pos hz_pos C.hW_pos) hΔMin_pos)
  have hev_nonR : ∀ᶠ l in atTop, run.θ (kSub l) ≤ C.δn ∧ kSub l ∉ run.restoreIndices := by
    let bMin : ℝ := C.cDelta * ΔMin * min 1 (C.cMu * ΔMin ^ C.μ)
    have hbMin_pos : 0 < bMin := mul_pos (mul_pos C.hcDelta_pos hΔMin_pos)
      (lt_min zero_lt_one (mul_pos C.hcMu_pos (Real.rpow_pos_of_pos hΔMin_pos C.μ)))
    have h1 := hθ_sub.eventually (Iic_mem_nhds C.hδn_pos)
    have hθ_mul : Tendsto (fun l ↦ C.cUbn * run.θ (kSub l)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hθ_sub.const_mul C.cUbn
    have h2 := hθ_mul.eventually (Iic_mem_nhds hbMin_pos)
    refine (h1.and h2).mono fun l ⟨hθδ, hθb⟩ ↦ ⟨hθδ, ?_⟩
    have hΔBar_ge : ΔMin ≤ run.ΔBarSeq (kSub l) :=
      (hΔMin l).trans (run.hΔ_le_ΔBar (kSub l))
    have hmono := compatible_bound_mono C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le
      hΔMin_pos.le hΔBar_ge
    exact run.not_mem_restoreIndices_of_θ_small hnorm hθδ (by linarith [hθb, hmono])
  have hev_χ : ∀ᶠ l in atTop, z ≤ run.χTwo (kSub l) := by
    let bα : ℝ := C.cDelta * (C.α * ΔMin) * min 1 (C.cMu * (C.α * ΔMin) ^ C.μ)
    have hα_pos : 0 < C.α * ΔMin := mul_pos C.hα_pos hΔMin_pos
    have hbα_pos : 0 < bα := mul_pos (mul_pos C.hcDelta_pos hα_pos)
      (lt_min zero_lt_one (mul_pos C.hcMu_pos (Real.rpow_pos_of_pos hα_pos C.μ)))
    have h1 := hθ_sub.eventually (Iio_mem_nhds C.hεθ_pos)
    have hθ_mul : Tendsto (fun l ↦ C.cUbn * run.θ (kSub l)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hθ_sub.const_mul C.cUbn
    have h2 := hθ_mul.eventually (Iic_mem_nhds hbα_pos)
    refine (hev_nonR.and (h1.and h2)).mono fun l ⟨⟨_, hlR⟩, hθε, hθα⟩ ↦ ?_
    have hΔα_ge : C.α * ΔMin ≤ C.α * run.ΔSeq (kSub l) :=
      mul_le_mul_of_nonneg_left (hΔMin l) C.hα_pos.le
    have hmono := compatible_bound_mono C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le
      hα_pos.le hΔα_ge
    have hχ_ge := run.min_εχ_div_M_le_χ_of_θ_small hnorm hlR hθε (by linarith [hθα, hmono])
    have hz_le_χ : min C.εχ (ΔMin / C.M) ≤ run.χ (kSub l) :=
      (min_le_min le_rfl (div_le_div_of_nonneg_right (hΔMin l) C.hM_pos.le)).trans hχ_ge
    exact (mul_le_mul_of_nonneg_left hz_le_χ (one_div_pos.mpr hc_pos).le).trans
      (run.chiTwo_equiv_chi hnorms hlR).1
  have hn_lim : Tendsto (fun l ↦ ‖run.nSeq (kSub l)‖) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa only [mul_zero] using (hθ_sub.const_mul C.cUbn).const_mul c)
    exact hev_nonR.mono fun l ⟨hθδ, hlR⟩ ↦ (hnorms.tr (kSub l)).norm_le_mul _ |>.trans
      (mul_le_mul_of_nonneg_left (run.normalStep_seminorm_le hnorm hlR hθδ) hc_pos.le)
  have hnorm_diff_lim : Tendsto
      (fun l ↦ |run.ΦModel (kSub l) (run.xSeq (kSub l)) - run.ΦModel (kSub l) (run.xN (kSub l))|)
      atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (by simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
        (hn_lim.const_mul cUbj).add ((hn_lim.pow 2).const_mul ((1 / 2 : ℝ) * H)))
    exact hev_nonR.mono fun l ⟨_, hlR⟩ ↦
      normal_step_decrease_ub run hhess (hgrad (kSub l)).1 hlR
  have hev_norm_half : ∀ᶠ l in atTop,
      |run.ΦModel (kSub l) (run.xSeq (kSub l)) - run.ΦModel (kSub l) (run.xN (kSub l))| ≤
        η / 2 :=
    hnorm_diff_lim.eventually (Iic_mem_nhds (half_pos hη_pos))
  have hev_θψ : ∀ᶠ l in atTop, C.κθ * (run.θ (kSub l)) ^ C.ψ < η / 2 :=
    (tendsto_κθ_rpow_zero C.hκθ_pos C.hψ_pos
      (fun l ↦ by simpa only [run.θ_def] using prob.infeasibility_nonneg (run.xSeq (kSub l)))
      hθ_sub).eventually (Iio_mem_nhds (half_pos hη_pos))
  have hev_all := (hev_nonR.and hev_χ).and (hev_norm_half.and hev_θψ)
  rw [eventually_atTop] at hev_all
  obtain ⟨N, hN⟩ := hev_all
  obtain ⟨l, hlZ, hlgt⟩ := hkSub_inf.exists_gt N
  obtain ⟨⟨⟨_, hlR⟩, hχ⟩, hndiff, hκψ⟩ := hN l hlgt.le
  have htang := hsd.modCrit_bound C.hW_ge_one C.hcSd_pos.le hlR
    (run.hnonrestore_normal (kSub l) hlR).1.mem (run.hΔ_pos (kSub l)).le
  dsimp only at htang
  rw [← run.xN_def, run.xN_add_smul_dSeq, ← run.linFeas_def, ← run.ωTwo_def, ← run.χTwo_def,
    ← run.ΦModel_def, ← run.ΦModel_def] at htang
  have hη_le : η ≤ C.cSd * run.χTwo (kSub l) * min (run.χTwo (kSub l) / C.W) (run.ΔSeq (kSub l)) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hχ C.hcSd_pos.le)
      (min_le_min (div_le_div_of_nonneg_right hχ C.hW_pos.le) (hΔMin l))
      (le_min (div_nonneg hz_pos.le C.hW_pos.le) hΔMin_pos.le)
      (mul_nonneg C.hcSd_pos.le (hz_pos.le.trans hχ))
  have hlA : kSub l ∈ run.acceptIndices := by
    by_contra hnotA; exact (run.hnonrestore_reject (kSub l) hlR hnotA).2.1 hlZ
  have hfilt := ((run.hnonrestore_accept (kSub l) hlA).2.1).mp hlZ
  simp only [← run.sSeq_def, ← run.xTrial_def, ← run.ΦModel_def, ← run.θ_def] at hfilt
  linarith [(abs_le.mp hndiff).1]

/-- **Radius convergence along infinite filter iterations**:
when `run.filterIndices` is infinite under the standing assumptions, any subsequence `{kSub l}`
containing infinitely many filter indices obeys `liminf_{l → ∞} Δ_{kSub l} = 0`, and in particular
`Δ_k → 0` along `filterIndices`. -/
theorem del_to_zero
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Infinite) :
    (∀ {kSub : ℕ → ℕ}, Tendsto kSub atTop atTop →
      ({l : ℕ | kSub l ∈ run.filterIndices}).Infinite →
      Filter.liminf (fun l ↦ run.ΔSeq (kSub l)) atTop = 0) ∧
    Tendsto run.ΔSeq (atTop ⊓ principal run.filterIndices) (𝓝 0) := by
  refine ⟨fun {kSub} hkSub_top hkSub_inf ↦ ?_, ?_⟩
  · refine (liminf_eq_zero_iff_frequently_lt
      (Eventually.of_forall fun l ↦ (run.hΔ_pos _).le)
      ⟨C.ΔMax, Eventually.of_forall fun l ↦ (run.hΔ_le_ΔBar _).trans (run.hΔBar_le_ΔMax _)⟩).mpr
      ?_
    by_contra hnot; push Not at hnot
    obtain ⟨ΔMin, hΔMin_pos, N, hN⟩ := hnot
    refine not_subseq_filterIndices_bdd_below_radius run hcb hnorms hfl hhess hsd hnorm hZ
      (kSub := fun l ↦ kSub (l + N)) (hkSub_top.comp (tendsto_add_atTop_nat N)) ?_
      hΔMin_pos (fun l ↦ hN (l + N) (Nat.le_add_left N l))
    rw [Set.infinite_iff_exists_gt]
    intro M
    obtain ⟨m, hmZ, hmgt⟩ := hkSub_inf.exists_gt (M + N)
    refine ⟨m - N, ?_, by omega⟩
    have hm_eq : m - N + N = m := by omega
    change kSub (m - N + N) ∈ run.filterIndices
    rwa [hm_eq]
  · rw [Metric.tendsto_nhds]
    by_contra hnot; rw [not_forall] at hnot
    obtain ⟨ΔMin, hnot⟩ := hnot
    rw [not_imp] at hnot
    obtain ⟨hΔMin_pos, hbad⟩ := hnot
    rw [Filter.eventually_inf_principal, eventually_atTop] at hbad
    push Not at hbad
    let ZBad : Set ℕ := {k ∈ run.filterIndices | ΔMin ≤ run.ΔSeq k}
    have hZBad_inf : ZBad.Infinite := by
      rw [Set.infinite_iff_exists_gt]
      intro N
      obtain ⟨k, hkN, hkZ, hk_bad⟩ := hbad (N + 1)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (run.hΔ_pos k).le] at hk_bad
      exact ⟨k, ⟨hkZ, by linarith⟩, by omega⟩
    let kSub : ℕ → ℕ := Nat.nth (· ∈ ZBad)
    have hZBad_pred : (Set.ofPred (· ∈ ZBad)).Infinite := by simpa [Set.ofPred] using hZBad_inf
    have hkSub_mono : StrictMono kSub := Nat.nth_strictMono hZBad_pred
    have hkSub_mem : ∀ l, kSub l ∈ ZBad := Nat.nth_mem_of_infinite hZBad_pred
    exact not_subseq_filterIndices_bdd_below_radius run hcb hnorms hfl hhess hsd hnorm hZ
      hkSub_mono.tendsto_atTop
      (Set.infinite_univ.mono fun l _ ↦ (hkSub_mem l).1)
      hΔMin_pos (fun l ↦ (hkSub_mem l).2)

private lemma infFilter_tail_step
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H cUbj ε : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Infinite)
    (hc : 0 < c) (hH : 0 < H) (hef : 0 < ef) (hcUbj : 0 < cUbj)
    (hcUbθ : 0 < cUbθConst C c Lg Lh edotG edotH cUbj) (hε : 0 < ε) (N : ℕ) :
    ∃ k m : ℕ, N ≤ m ∧ m + 1 = k ∧ k ∈ run.filterIndices ∧
      run.θ (m + 1) ≤ min (deltaTheta C (cUbθConst C c Lg Lh edotG edotH cUbj) ε) C.δn ∧
      run.ΔSeq (m + 1) ≤ min
        (deltaRestore C c cUbj H ef (cUbθConst C c Lg Lh edotG edotH cUbj) ε)
        (deltaF C c cUbj H (cUbθConst C c Lg Lh edotG edotH cUbj) ε) := by
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  have hθ_lim := prop_infinite_filter_iters_imply_feasibility run hcb hZ
  have hΔ_lim := (del_to_zero run hcb hnorms hfl hhess hsd hnorm hZ).2
  have hev_θ : ∀ᶠ k in atTop, run.θ k ≤ min (deltaTheta C cUbθ ε) C.δn :=
    hθ_lim.eventually (Iic_mem_nhds (lt_min (deltaTheta_pos hcUbθ hε) C.hδn_pos))
  have hev_Δ : ∀ᶠ k in atTop ⊓ principal run.filterIndices,
      run.ΔSeq k ≤ min (deltaRestore C c cUbj H ef cUbθ ε) (deltaF C c cUbj H cUbθ ε) :=
    hΔ_lim.eventually (Iic_mem_nhds (lt_min
      (deltaRestore_pos hc hcUbj hH hef hcUbθ hε)
      (deltaF_pos hc hcUbj hH hcUbθ hε)))
  rw [eventually_atTop] at hev_θ
  rw [eventually_inf_principal, eventually_atTop] at hev_Δ
  obtain ⟨N₁, hN₁⟩ := hev_θ
  obtain ⟨N₂, hN₂⟩ := hev_Δ
  obtain ⟨k, hkZ, hkgt⟩ := hZ.exists_gt (max N (max N₁ N₂) + 1)
  have hk_pos : 1 ≤ k := by omega
  set m := k - 1
  have hmk : m + 1 = k := Nat.sub_add_cancel hk_pos
  exact ⟨k, m, by omega, hmk, hkZ, hmk ▸ hN₁ k (by omega), hmk ▸ hN₂ k (by omega) hkZ⟩

/-- **Radius lower bound under criticality floor (Lemma 16, `.tex:3115-3138`, repaired with `(LB)`
on unsuccessful predecessors)**: if `run.filterIndices` is infinite and `ε < χ_{2,k}` on
`filterIndices ∪ acceptIndicesᶜ`, then the trust-region radius on `filterIndices` is bounded away
from zero (yielding a contradiction via `del_to_zero`). -/
theorem del_bounded
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H ε : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Infinite)
    (hε : 0 < ε) (hLB : ∀ k, (k ∈ run.filterIndices ∨ k ∉ run.acceptIndices) → ε < run.χTwo k) :
    ∃ ΔMin > 0, ∀ k ∈ run.filterIndices, ΔMin ≤ run.ΔSeq k := by
  exfalso
  obtain ⟨hc_pos, hH_pos, hef_pos, _, cUbj, hcUbj_pos, hcUbθ_pos, hgrad⟩ :=
    infFilter_setup run hcb hnorms hfl hhess
  obtain ⟨k, m, _, hmk, hkZ, hkθ, hkΔ⟩ := infFilter_tail_step run hcb hnorms hfl hhess hsd
    hnorm hZ hc_pos hH_pos hef_pos hcUbj_pos hcUbθ_pos hε 0
  have hm1_nonR : k ∉ run.restoreIndices := by
    rw [← hmk]
    exact non_restore_iteration run hcb.isProblemSmoothOn hnorms hfl hhess hsd hnorm
      (hgrad m).1 (hgrad m).2.1 (hgrad m).2.2 hcUbj_pos hε (fun hmA ↦ hLB m (Or.inr hmA))
      (hkΔ.trans (min_le_left _ _)) hkθ
  have hkA : k ∈ run.acceptIndices := by
    by_contra hnotA; exact (run.hnonrestore_reject k hm1_nonR hnotA).2.1 hkZ
  have hdec := model_dec_test_succeeds run hnorms hfl hhess hsd
    (hgrad k).1 (hgrad k).2.1 (hgrad k).2.2 hcUbj_pos hε hm1_nonR (hLB k (Or.inl hkZ))
    ((hmk ▸ hkΔ).trans (min_le_right _ _))
  have hfilt := ((run.hnonrestore_accept k hkA).2.1).mp hkZ
  simp only [← run.sSeq_def, ← run.xTrial_def, ← run.ΦModel_def, ← run.θ_def] at hfilt
  linarith

/-- **Subsequence convergence for infinitely many filter iterations
(Corollary 4, `.tex:3171-3196`, unconditional form)**: when
`run.filterIndices` is infinite under the standing assumptions, there exists a strictly increasing
subsequence `{φ r}` of non-restoration iterations in
`filterIndices ∪ {m | m + 1 ∈ restoreIndices ∧ m ∉ acceptIndices}` along which `θ → 0`,
`χ → 0`, `χ₂ → 0`, and `Δ → 0`. -/
theorem infinite_filter_iterations_convergence
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ r, φ r ∈ run.filterIndices ∨ (φ r + 1 ∈ run.restoreIndices ∧ φ r ∉ run.acceptIndices)) ∧
      (∀ r, φ r ∉ run.restoreIndices) ∧
      Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) := by
  let W : Set ℕ :=
    {k : ℕ | k ∉ run.restoreIndices ∧ (k ∈ run.filterIndices ∨
      (k + 1 ∈ run.restoreIndices ∧ k ∉ run.acceptIndices))}
  obtain ⟨hc_pos, hH_pos, hef_pos, _, cUbj, hcUbj_pos, hcUbθ_pos, hgrad⟩ :=
    infFilter_setup run hcb hnorms hfl hhess
  have hθ_lim := prop_infinite_filter_iters_imply_feasibility run hcb hZ
  have hΔ_lim := (del_to_zero run hcb hnorms hfl hhess hsd hnorm hZ).2
  have hfreq : ∀ δ > 0, ∀ N : ℕ, ∃ k ≥ N, k ∈ W ∧ run.χTwo k < δ := by
    by_contra hnot; push Not at hnot
    obtain ⟨δ, hδ_pos, N, hN⟩ := hnot
    set ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    obtain ⟨k, m, hmN, hmk, hkZ, hkθ, hkΔ⟩ := infFilter_tail_step run hcb hnorms hfl hhess hsd
      hnorm hZ hc_pos hH_pos hef_pos hcUbj_pos hcUbθ_pos hε_pos N
    by_cases hkR : k ∈ run.restoreIndices
    · have hm_nonR : m ∉ run.restoreIndices := fun hmR ↦
        (run.hrestore_step m hmR).2.2.2.1 (hmk ▸ hkR)
      have hLB_prev : m ∉ run.acceptIndices → ε < run.χTwo m := fun hmA ↦
        lt_of_lt_of_le (half_lt_self hδ_pos)
          (hN m hmN ⟨hm_nonR, Or.inr ⟨hmk ▸ hkR, hmA⟩⟩)
      exact (non_restore_iteration run hcb.isProblemSmoothOn hnorms hfl hhess hsd hnorm
        (hgrad m).1 (hgrad m).2.1 (hgrad m).2.2 hcUbj_pos hε_pos hLB_prev
        (hkΔ.trans (min_le_left _ _)) hkθ) (hmk ▸ hkR)
    · have hkA : k ∈ run.acceptIndices := by
        by_contra hnotA; exact (run.hnonrestore_reject k hkR hnotA).2.1 hkZ
      have hkW : k ∈ W := ⟨hkR, Or.inl hkZ⟩
      have hLB_k : ε < run.χTwo k := lt_of_lt_of_le (half_lt_self hδ_pos) (hN k (by omega) hkW)
      have hdec := model_dec_test_succeeds run hnorms hfl hhess hsd
        (hgrad k).1 (hgrad k).2.1 (hgrad k).2.2 hcUbj_pos hε_pos hkR hLB_k
        ((hmk ▸ hkΔ).trans (min_le_right _ _))
      have hfilt := ((run.hnonrestore_accept k hkA).2.1).mp hkZ
      simp only [← run.sSeq_def, ← run.xTrial_def, ← run.ΦModel_def, ← run.θ_def] at hfilt
      linarith
  obtain ⟨φ, hφ_mono, hφ_W, hφ_χTwo⟩ :=
    exists_strictMono_tendsto_zero_of_frequently_lt_on
      (fun k hkW ↦ run.chiTwo_nonneg hkW.1) hfreq
  have hφ_nonR : ∀ r, φ r ∉ run.restoreIndices := fun r ↦ (hφ_W r).1
  have hφ_χ : Tendsto (run.χ ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun r ↦ run.chi_nonneg (hnorms.prob _) (hφ_nonR r)) (fun r ↦ ?_)
      (by simpa only [mul_zero] using hφ_χTwo.const_mul c)
    have hle := (run.chiTwo_equiv_chi hnorms (hφ_nonR r)).1
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at hmul
  have hφ_Δ : Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    have hev : ∀ᶠ r in atTop ⊓ principal run.filterIndices, run.ΔSeq r < C.γ₀ * δ :=
      hΔ_lim.eventually (Iio_mem_nhds (mul_pos C.hγ₀_pos hδ))
    rw [eventually_inf_principal, eventually_atTop] at hev
    obtain ⟨N, hN⟩ := hev
    obtain ⟨R, hR⟩ := eventually_atTop.mp (hφ_mono.tendsto_atTop.eventually (eventually_ge_atTop N))
    refine ⟨R, fun r hr ↦ ?_⟩
    rw [Function.comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (run.hΔ_pos _).le]
    rcases (hφ_W r).2 with hkZ | ⟨hk1R, _⟩
    · exact (hN (φ r) (hR r hr) hkZ).trans
        (mul_lt_of_lt_one_left hδ C.hγ₀_lt_one)
    · have hk1Z : φ r + 1 ∈ run.filterIndices := run.hrestore_subset_filter hk1R
      have hRr : N ≤ φ r := hR r hr
      have hk1_lt : run.ΔSeq (φ r + 1) < C.γ₀ * δ := hN (φ r + 1) (by omega) hk1Z
      have hbar_eq : run.ΔSeq (φ r + 1) = run.ΔBarSeq (φ r + 1) := (run.hrestore_step _ hk1R).1
      have hdiv := run.Δ_le_ΔBar_next_div_γ₀ (hφ_nonR r)
      calc run.ΔSeq (φ r) ≤ run.ΔBarSeq (φ r + 1) / C.γ₀ := hdiv
        _ = run.ΔSeq (φ r + 1) / C.γ₀ := by rw [hbar_eq]
        _ < (C.γ₀ * δ) / C.γ₀ := div_lt_div_of_pos_right hk1_lt C.hγ₀_pos
        _ = δ := mul_div_cancel_left₀ δ C.hγ₀_pos.ne'
  exact ⟨φ, hφ_mono, fun r ↦ (hφ_W r).2, hφ_nonR,
    hθ_lim.comp hφ_mono.tendsto_atTop, hφ_χ, hφ_χTwo, hφ_Δ⟩

/-- **Infinite-filter convergence with
`(LB)` on rejected predecessors**: if `run.filterIndices` is infinite and unsuccessful
non-restoration steps satisfy `ε₀ < χ_{2,m}`, then the convergent quasi-stationary subsequence
lies entirely inside `run.filterIndices`. -/
theorem infinite_filter_iterations_convergence_of_lb_reject
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H ε₀ : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Infinite)
    (hε₀ : 0 < ε₀) (hLB_rej : ∀ m, m ∉ run.acceptIndices → ε₀ < run.χTwo m) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ r, φ r ∈ run.filterIndices) ∧
      (∀ r, φ r ∉ run.restoreIndices) ∧
      Tendsto (run.θ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χ ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.χTwo ∘ φ) atTop (𝓝 0) ∧
      Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) := by
  obtain ⟨hc_pos, hH_pos, hef_pos, _, cUbj, hcUbj_pos, hcUbθ_pos, hgrad⟩ :=
    infFilter_setup run hcb hnorms hfl hhess
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  have hθ_lim := prop_infinite_filter_iters_imply_feasibility run hcb hZ
  have hΔ_lim := (del_to_zero run hcb hnorms hfl hhess hsd hnorm hZ).2
  have hev_nonR : ∀ᶠ k in atTop ⊓ principal run.filterIndices, k ∉ run.restoreIndices := by
    have hθ_ev : ∀ᶠ k in atTop, run.θ k ≤ min (deltaTheta C cUbθ ε₀) C.δn :=
      hθ_lim.eventually (Iic_mem_nhds
        (lt_min (deltaTheta_pos (C := C) hcUbθ_pos hε₀) C.hδn_pos))
    have hΔ_ev : ∀ᶠ k in atTop ⊓ principal run.filterIndices,
        run.ΔSeq k ≤ deltaRestore C c cUbj H ef cUbθ ε₀ :=
      hΔ_lim.eventually (Iic_mem_nhds
        (deltaRestore_pos (C := C) hc_pos hcUbj_pos hH_pos hef_pos hcUbθ_pos hε₀))
    rw [eventually_atTop] at hθ_ev
    rw [eventually_inf_principal, eventually_atTop] at hΔ_ev ⊢
    obtain ⟨N₁, hN₁⟩ := hθ_ev
    obtain ⟨N₂, hN₂⟩ := hΔ_ev
    refine ⟨max N₁ N₂ + 1, fun k hk hkZ ↦ ?_⟩
    set m := k - 1
    have hmk : m + 1 = k := Nat.sub_add_cancel (by omega)
    rw [← hmk]
    exact non_restore_iteration run hcb.isProblemSmoothOn hnorms hfl hhess hsd hnorm
      (hgrad m).1 (hgrad m).2.1 (hgrad m).2.2 hcUbj_pos hε₀ (hLB_rej m)
      (hmk ▸ hN₂ k (by omega) hkZ) (hmk ▸ hN₁ k (by omega))
  rw [eventually_inf_principal, eventually_atTop] at hev_nonR
  obtain ⟨K_nonR, hK_nonR⟩ := hev_nonR
  have hfreq : ∀ δ > 0, ∀ N : ℕ,
      ∃ k ≥ N, (k ∈ run.filterIndices ∧ k ∉ run.restoreIndices) ∧ run.χTwo k < δ := by
    by_contra hnot; push Not at hnot
    obtain ⟨δ, hδ_pos, N, hN⟩ := hnot
    set ε : ℝ := min (δ / 2) ε₀
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) hε₀
    have hev_θ : ∀ᶠ k in atTop, run.θ k ≤ min (deltaTheta C cUbθ ε) C.δn :=
      hθ_lim.eventually (Iic_mem_nhds (lt_min (deltaTheta_pos hcUbθ_pos hε_pos) C.hδn_pos))
    have hev_Δ : ∀ᶠ k in atTop ⊓ principal run.filterIndices,
        run.ΔSeq k ≤ deltaF C c cUbj H cUbθ ε :=
      hΔ_lim.eventually (Iic_mem_nhds (deltaF_pos hc_pos hcUbj_pos hH_pos hcUbθ_pos hε_pos))
    rw [eventually_atTop] at hev_θ
    rw [eventually_inf_principal, eventually_atTop] at hev_Δ
    obtain ⟨N₁, hN₁⟩ := hev_θ
    obtain ⟨N₂, hN₂⟩ := hev_Δ
    obtain ⟨k, hkZ, hkgt⟩ := hZ.exists_gt (max N (max K_nonR (max N₁ N₂)))
    have hkR : k ∉ run.restoreIndices := hK_nonR k (by omega) hkZ
    have hkA : k ∈ run.acceptIndices := by
      by_contra hnotA; exact (run.hnonrestore_reject k hkR hnotA).2.1 hkZ
    have hLB_k : ε < run.χTwo k :=
      (min_le_left _ _).trans_lt ((half_lt_self hδ_pos).trans_le (hN k (by omega) ⟨hkZ, hkR⟩))
    have hdec := model_dec_test_succeeds run hnorms hfl hhess hsd
      (hgrad k).1 (hgrad k).2.1 (hgrad k).2.2 hcUbj_pos hε_pos hkR hLB_k (hN₂ k (by omega) hkZ)
    have hfilt := ((run.hnonrestore_accept k hkA).2.1).mp hkZ
    simp only [← run.sSeq_def, ← run.xTrial_def, ← run.ΦModel_def, ← run.θ_def] at hfilt
    linarith
  obtain ⟨φ, hφ_mono, hφ_mem, hφ_χTwo⟩ :=
    exists_strictMono_tendsto_zero_of_frequently_lt_on
      (fun k hkmem ↦ run.chiTwo_nonneg hkmem.2) hfreq
  have hφ_Z : ∀ r, φ r ∈ run.filterIndices := fun r ↦ (hφ_mem r).1
  have hφ_nonR : ∀ r, φ r ∉ run.restoreIndices := fun r ↦ (hφ_mem r).2
  have hφ_χ : Tendsto (run.χ ∘ φ) atTop (𝓝 0) := by
    refine squeeze_zero (fun r ↦ run.chi_nonneg (hnorms.prob _) (hφ_nonR r)) (fun r ↦ ?_)
      (by simpa only [mul_zero] using hφ_χTwo.const_mul c)
    have hle := (run.chiTwo_equiv_chi hnorms (hφ_nonR r)).1
    have hmul := mul_le_mul_of_nonneg_left hle hc_pos.le
    rwa [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at hmul
  have hφ_Δ : Tendsto (run.ΔSeq ∘ φ) atTop (𝓝 0) :=
    hΔ_lim.comp (tendsto_inf.mpr ⟨hφ_mono.tendsto_atTop,
      tendsto_principal.mpr (Eventually.of_forall hφ_Z)⟩)
  exact ⟨φ, hφ_mono, hφ_Z, hφ_nonR,
    hθ_lim.comp hφ_mono.tendsto_atTop, hφ_χ, hφ_χTwo, hφ_Δ⟩

end InfiniteFilterIterations

end Papers.arxiv_2208_12094

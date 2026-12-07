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
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Finitely Many Filter Iterations

Formalization of the finitely-many-filter-iterations convergence analysis from Manuel Berkemeier and
Sebastian Peitz, *Multi-Objective Trust-Region Filter Method for Nonlinear Constraints using
Inexact Gradients* (`arXiv:2208.12094v2`):

- `finite_filter_iter_implies_feasibility`: feasibility and asymptotic normal-step
  violation bounds;
- `finite_filter_iterations_bounded_radius`: lower-bounded criticality prevents
  trust-region radii from decaying to `0`;
- `finite_filter_iterations_radius_to_zero`: `liminf` of trust-region radii is `0`;
- `finite_filter_iterations_crit_min_convergence`: `liminf χ = 0` and
  `χ_{kSub l} → 0 → Δ_{kSub l} → 0`.

## Source adaptations

1. **Norm-equivalence factor `1 / c`**:
   converting between `χ_{2,k}` and `χ_k` introduces factor `1 / c` in `C.B * (ε / c)` inside the
   proof.
2. **Proof index shift**: on an
   unsuccessful step `j` between accepted steps `k < j ≤ k'`, `θ_j` equals the next accepted value
   `θ_{k'}` rather than `θ_k`.
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2208_12094

section FiniteFilterHelpers

private lemma accepted_nonFilter_Φ_decrease {n K M P : ℕ} [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
    (run : TrustRegionFilterRun n K M P prob C) {k : ℕ}
    (hkZ : k ∉ run.filterIndices) (hkA : k ∈ run.acceptIndices) :
    0 < run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) ∧
      C.ν₁ * (run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k)) ≤
        run.Φ k - run.Φ (k + 1) ∧
      C.ν₁ * C.κθ * (run.θ k) ^ C.ψ ≤ run.Φ k - run.Φ (k + 1) := by
  have hkR : k ∉ run.restoreIndices := fun h ↦ hkZ (run.hrestore_subset_filter h)
  have hacc := run.hnonrestore_accept k hkA
  have hmod_ge : C.κθ * (run.θ k) ^ C.ψ ≤
      run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) := by
    have hnot := mt hacc.2.1.mpr hkZ
    push Not at hnot
    simpa only [← run.θ_def, ← run.ΦModel_def, ← run.sSeq_def, ← run.xTrial_def] using hnot
  have hρ_ge : C.ν₁ ≤ (run.Φ k - run.Φ (k + 1)) /
      (run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k)) := by
    have hrat := ((run.hnonrestore_accept_iff k hkR).mp hkA).2
    have hx1 : prob.maxScalar (run.xSeq k + (run.nSeq k + run.σSeq k • run.dSeq k)) =
        run.Φ (k + 1) := by rw [← hacc.1, ← run.Φ_def]
    rw [hx1, ← run.Φ_def k, ← run.sSeq_def, ← run.xTrial_def, ← run.θ_def, ← run.ΦModel_def,
      ← run.ΦModel_def] at hrat
    exact hrat hmod_ge
  set D : ℝ := run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k)
  have hθ_nn : 0 ≤ run.θ k := by rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq k)
  have hD_nn : 0 ≤ D :=
    (mul_nonneg C.hκθ_pos.le (Real.rpow_nonneg hθ_nn C.ψ)).trans hmod_ge
  have hD_pos : 0 < D := lt_of_le_of_ne hD_nn fun hD0 ↦ by
    rw [← hD0, div_zero] at hρ_ge; linarith [C.hν₁_pos]
  have hnum_ge : C.ν₁ * D ≤ run.Φ k - run.Φ (k + 1) := (le_div_iff₀ hD_pos).mp hρ_ge
  refine ⟨hD_pos, hnum_ge, ?_⟩
  calc C.ν₁ * C.κθ * (run.θ k) ^ C.ψ = C.ν₁ * (C.κθ * (run.θ k) ^ C.ψ) := by ring
    _ ≤ C.ν₁ * D := mul_le_mul_of_nonneg_left hmod_ge C.hν₁_pos.le
    _ ≤ run.Φ k - run.Φ (k + 1) := hnum_ge

private lemma tendsto_Φ_step_diff_zero {n K M P : ℕ} [NeZero K]
    {prob : MultiobjectiveProblem n K M P} {C : AlgorithmConstants}
    (run : TrustRegionFilterRun n K M P prob C) {Lf Lg Lh : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    {k₀ : ℕ} (hk₀ : ∀ k ≥ k₀, k ∉ run.filterIndices) :
    Tendsto (fun k ↦ run.Φ k - run.Φ (k + 1)) atTop (𝓝 0) := by
  let g : ℕ → ℝ := fun m ↦ run.Φ (k₀ + m)
  have hg_anti : Antitone g := antitone_nat_of_succ_le fun m ↦ by
    change run.Φ (k₀ + m + 1) ≤ run.Φ (k₀ + m)
    rcases run.nonFilter_step_eq_or_decrease (hk₀ (k₀ + m) (Nat.le_add_right k₀ m)) with
      ⟨_, hEq⟩ | hdec
    · exact hEq.le
    · have hθ_nn : 0 ≤ run.θ (k₀ + m) := by
        rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq (k₀ + m))
      have hrhs : 0 ≤ C.ν₁ * C.κθ * (run.θ (k₀ + m)) ^ C.ψ :=
        mul_nonneg (mul_nonneg C.hν₁_pos.le C.hκθ_pos.le) (Real.rpow_nonneg hθ_nn C.ψ)
      linarith
  obtain ⟨fmin, _, hf_bd⟩ := hcb.exists_bounds_maxScalar run.iterate_mem_covering
  have hg_bdd : BddBelow (range g) := ⟨fmin, fun _ ⟨m, hm⟩ ↦ by
    rw [← hm]; change fmin ≤ run.Φ (k₀ + m); rw [run.Φ_def]; exact (hf_bd (k₀ + m)).1⟩
  have hg_lim := tendsto_atTop_ciInf hg_anti hg_bdd
  have hdiff : Tendsto (fun m ↦ g m - g (m + 1)) atTop (𝓝 (0 : ℝ)) := by
    simpa only [Function.comp_def, sub_self] using
      hg_lim.sub (hg_lim.comp (tendsto_add_atTop_nat 1))
  rw [Metric.tendsto_atTop] at hdiff ⊢
  intro ε hε
  obtain ⟨M, hM⟩ := hdiff ε hε
  refine ⟨k₀ + M, fun k hk ↦ ?_⟩
  have h := hM (k - k₀) (by omega)
  rwa [show g (k - k₀) = run.Φ k by simp [g, Nat.add_sub_of_le (by omega : k₀ ≤ k)],
    show g (k - k₀ + 1) = run.Φ (k + 1) by simp [g, show k₀ + (k - k₀ + 1) = k + 1 by omega]] at h

end FiniteFilterHelpers

/-! ### 1. Finitely Many Filter Iterations -/

section FiniteFilterIterations

variable {n K M P : ℕ} [NeZero K] {prob : MultiobjectiveProblem n K M P}
  {C : AlgorithmConstants} (run : TrustRegionFilterRun n K M P prob C)

/-- **Finite-filter feasibility**:
if `run.filterIndices` is finite under `AssClosedBoundedSmooth`, `IsUniformlyEquivNorms`, and
`IsFullyLinearProblemModels`, then `run.θ k → 0` and the normal-step constraint-violation bounds
hold for all sufficiently large `k`. -/
theorem finite_filter_iter_implies_feasibility
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hZ : run.filterIndices.Finite) :
    Tendsto run.θ atTop (𝓝 0) ∧
      ∃ cUbj > 0, ∀ᶠ k in atTop,
        run.θ k ≤ (accConst c edotG edotH * run.ΔSeq k + cUbj * c) * run.νTr k (run.nSeq k) ∧
        run.θ k ≤ (accConst c edotG edotH * run.ΔBarSeq k + cUbj * c) * run.νTr k (run.nSeq k) := by
  obtain ⟨cUbj, hcUbj_pos, hcUbj⟩ := bounded_model_gradients run hcb hfl
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
  obtain ⟨k₀, hk₀⟩ := run.exists_filterIndices_tail hZ
  have hθ_lim : Tendsto run.θ atTop (𝓝 0) := by
    by_cases hA : run.acceptIndices.Finite
    · obtain ⟨kA, hkA⟩ := exists_tail_outside_finite hA
      set k₁ := max k₀ kA
      have hΔBar_geom : ∀ r : ℕ, run.ΔBarSeq (k₁ + r) ≤ C.γ₁ ^ r * run.ΔBarSeq k₁ := by
        intro r
        induction r with
        | zero => simp
        | succ r ih =>
          have hge0 : k₁ ≤ k₁ + r := Nat.le_add_right k₁ r
          have hR := (hk₀ (k₁ + r) ((le_max_left k₀ kA).trans hge0)).2.1
          have hA_not := hkA (k₁ + r) ((le_max_right k₀ kA).trans hge0)
          have hstep : run.ΔBarSeq (k₁ + r + 1) ≤ C.γ₁ * run.ΔBarSeq (k₁ + r) :=
            (run.hnonrestore_reject (k₁ + r) hR hA_not).2.2.2.2.trans
              (mul_le_mul_of_nonneg_left (run.hΔ_le_ΔBar (k₁ + r)) C.hγ₁_pos.le)
          calc run.ΔBarSeq (k₁ + (r + 1)) = run.ΔBarSeq (k₁ + r + 1) := by ring_nf
            _ ≤ C.γ₁ * run.ΔBarSeq (k₁ + r) := hstep
            _ ≤ C.γ₁ * (C.γ₁ ^ r * run.ΔBarSeq k₁) := mul_le_mul_of_nonneg_left ih C.hγ₁_pos.le
            _ = C.γ₁ ^ (r + 1) * run.ΔBarSeq k₁ := by rw [pow_succ']; ring
      have hΔBar_lim : Tendsto run.ΔBarSeq atTop (𝓝 0) := by
        have hgeom : Tendsto (fun r ↦ C.γ₁ ^ r * run.ΔBarSeq k₁) atTop (𝓝 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one C.hγ₁_pos.le C.hγ₁_lt_one).mul_const _
        rw [Metric.tendsto_atTop] at hgeom ⊢
        intro ε hε
        obtain ⟨R, hR⟩ := hgeom ε hε
        refine ⟨k₁ + R, fun k hk ↦ ?_⟩
        have h1 := hR (k - k₁) (by omega)
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg C.hγ₁_pos.le _)
          (run.ΔBar_pos k₁).le)] at h1
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (run.ΔBar_pos k).le]
        have hbar_le : run.ΔBarSeq k ≤ C.γ₁ ^ (k - k₁) * run.ΔBarSeq k₁ := by
          simpa [Nat.add_sub_of_le (by omega : k₁ ≤ k)] using hΔBar_geom (k - k₁)
        exact hbar_le.trans_lt h1
      have hΔ_lim : Tendsto run.ΔSeq atTop (𝓝 0) :=
        squeeze_zero (fun k ↦ (run.hΔ_pos k).le) run.hΔ_le_ΔBar hΔBar_lim
      have hn_lim : Tendsto (fun k ↦ ‖run.nSeq k‖) atTop (𝓝 0) := by
        refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
          (by simpa only [mul_zero] using (hΔ_lim.const_mul C.cDelta).const_mul c)
        rw [eventually_atTop]
        refine ⟨k₀, fun k hk ↦ ?_⟩
        have hkR := (hk₀ k hk).2.1
        calc ‖run.nSeq k‖ ≤ c * run.νTr k (run.nSeq k) := (hnorms.tr k).norm_le_mul _
          _ ≤ c * (C.cDelta * run.ΔSeq k) := mul_le_mul_of_nonneg_left
              ((run.normalStep_compatible_Δ hkR).le_mul C.hcDelta_pos.le (run.hΔ_pos k).le)
              hc_pos.le
      have hlim_rhs : Tendsto
          (fun k ↦ accConst c edotG edotH * (run.ΔSeq k) ^ 2 + cUbj * ‖run.nSeq k‖)
          atTop (𝓝 0) := by
        simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
          ((hΔ_lim.pow 2).const_mul (accConst c edotG edotH)).add (hn_lim.const_mul cUbj)
      refine squeeze_zero'
        (Eventually.of_forall fun k ↦ by
          simpa only [run.θ_def] using prob.infeasibility_nonneg (run.xSeq k))
        ?_ hlim_rhs
      rw [eventually_atTop]
      exact ⟨k₀, fun k hk ↦ bound_on_constraint_violation1_finCrit run hnorms hfl hcUbj_pos.le
        (hk₀ k hk).2.1 (fun i ↦ ((hcUbj k).2.2 i).1) (fun j ↦ ((hcUbj k).2.1 j).1)⟩
    · have hA_inf : run.acceptIndices.Infinite := hA
      have hdiff_lim := tendsto_Φ_step_diff_zero run hcb (fun k hk ↦ (hk₀ k hk).1)
      rw [Metric.tendsto_atTop] at hdiff_lim ⊢
      intro ε hε
      have hbd_pos : 0 < C.ν₁ * C.κθ * ε ^ C.ψ :=
        mul_pos (mul_pos C.hν₁_pos C.hκθ_pos) (Real.rpow_pos_of_pos hε C.ψ)
      obtain ⟨N, hN⟩ := hdiff_lim (C.ν₁ * C.κθ * ε ^ C.ψ) hbd_pos
      refine ⟨max k₀ N, fun j hj ↦ ?_⟩
      have hex : ∃ m, j ≤ m ∧ m ∈ run.acceptIndices := by
        obtain ⟨m, hmA, hmgt⟩ := hA_inf.exists_gt j
        exact ⟨m, hmgt.le, hmA⟩
      classical
      let k' : ℕ := Nat.find hex
      have hk'_spec : j ≤ k' ∧ k' ∈ run.acceptIndices := Nat.find_spec hex
      have hθ_eq : run.θ j = run.θ k' := by
        have hstep : ∀ d : ℕ, j + d ≤ k' → run.θ (j + d) = run.θ j := fun d hd ↦ by
          induction d with
          | zero => rfl
          | succ d ih =>
            have hm_ge : k₀ ≤ j + d := by omega
            have hmR : j + d ∉ run.restoreIndices := (hk₀ (j + d) hm_ge).2.1
            have hmA : j + d ∉ run.acceptIndices := fun hmem ↦
              Nat.find_min hex (by omega) ⟨by omega, hmem⟩
            have hx := (run.hnonrestore_reject (j + d) hmR hmA).1
            calc run.θ (j + (d + 1)) = run.θ (j + d + 1) := by ring_nf
              _ = run.θ (j + d) := by rw [run.θ_def, run.θ_def, hx]
              _ = run.θ j := ih (by omega)
        exact (hstep (k' - j) (Nat.add_sub_of_le hk'_spec.1).le).symm.trans
          (congrArg run.θ (Nat.add_sub_of_le hk'_spec.1))
      have hk'_notZ : k' ∉ run.filterIndices := (hk₀ k' (by omega)).1
      have hdec := (accepted_nonFilter_Φ_decrease run hk'_notZ hk'_spec.2).2.2
      have hdiff_lt := hN k' (by omega)
      have hθ_k'_nn : 0 ≤ run.θ k' := by
        rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq k')
      have hdiff_nn : 0 ≤ run.Φ k' - run.Φ (k' + 1) :=
        (mul_nonneg (mul_nonneg C.hν₁_pos.le C.hκθ_pos.le)
          (Real.rpow_nonneg hθ_k'_nn C.ψ)).trans hdec
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hdiff_nn] at hdiff_lt
      have hrpow_lt : (run.θ k') ^ C.ψ < ε ^ C.ψ := by
        nlinarith [mul_pos C.hν₁_pos C.hκθ_pos]
      have hθk'_lt : run.θ k' < ε :=
        (Real.rpow_lt_rpow_iff hθ_k'_nn hε.le C.hψ_pos).mp hrpow_lt
      have hθ_j_nn : 0 ≤ run.θ j := by
        rw [run.θ_def]; exact prob.infeasibility_nonneg (run.xSeq j)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hθ_j_nn, hθ_eq]
      exact hθk'_lt
  refine ⟨hθ_lim, cUbj, hcUbj_pos, ?_⟩
  rw [eventually_atTop]
  exact ⟨k₀, fun k hk ↦ bound_on_constraint_violation1 run hnorms hfl hcUbj_pos.le
    (fun i ↦ ((hcUbj k).2.2 i).1) (fun j ↦ ((hcUbj k).2.1 j).1)
    (run.linFeas_def k ▸ (run.hnonrestore_normal k (hk₀ k hk).2.1).1.mem)⟩

/-- **Bounded trust-region radius under finitely many filter iterations**: if
`run.filterIndices` is finite and
`ε < χ_{2, k}` for all `k ≥ K₀`, then the trust-region radius `run.ΔSeq k` is bounded below by a
positive constant `ΔMin > 0` for all `k`. -/
theorem finite_filter_iterations_bounded_radius
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H ε : ℝ} {K₀ : ℕ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Finite)
    (hε : 0 < ε) (hLB : ∀ k ≥ K₀, ε < run.χTwo k) :
    ∃ ΔMin > 0, ∀ k : ℕ, ΔMin ≤ run.ΔSeq k := by
  obtain ⟨cUbj, hcUbj_pos, hcUbj⟩ := bounded_model_gradients run hcb hfl
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
  have hH_pos : 0 < H := ((assHessNormBounded_iff ..).mp hhess).1
  have hfl0 := (((isFullyLinearProblemModels_def ..).mp hfl).2.2.2 0)
  have hef_pos : 0 < ef := ((isFullyLinearVecOn_def ..).mp hfl0.1).1
  have hedot_pos : 0 < max edotG edotH :=
    lt_of_lt_of_le ((isFullyLinearVecOn_def ..).mp hfl0.2.1).2.1 (le_max_left _ _)
  set cUbθ := cUbθConst C c Lg Lh edotG edotH cUbj
  have hcUbθ_pos : 0 < cUbθ := cUbθConst_pos hc_pos hedot_pos hcUbj_pos.le
  obtain ⟨k₀, hk₀⟩ := run.exists_filterIndices_tail hZ
  have hθ_lim := (finite_filter_iter_implies_feasibility run hcb hnorms hfl hZ).1
  have hδθ_pos : 0 < deltaTheta C cUbθ ε := deltaTheta_pos hcUbθ_pos hε
  obtain ⟨Nθ, hNθ⟩ := eventually_atTop.mp
    (hθ_lim.eventually (Iic_mem_nhds (lt_min hδθ_pos C.hδn_pos)))
  set k₁ := max k₀ (max K₀ Nθ)
  have hk₁_tail : ∀ k ≥ k₁, k ∉ run.filterIndices ∧ k ∉ run.restoreIndices ∧
      run.filterSeq k = run.filterSeq k₁ := fun k hk ↦ by
    have h := hk₀ k ((le_max_left _ _).trans hk)
    have h₁ := hk₀ k₁ (le_max_left _ _)
    exact ⟨h.1, h.2.1, h.2.2.trans h₁.2.2.symm⟩
  let F : Finset (ℝ × ℝ) := run.filterSeq k₁
  obtain ⟨θF, hθF_pos, hθF_le⟩ : ∃ θF : ℝ, 0 < θF ∧ ∀ p ∈ F, θF ≤ p.1 := by
    by_cases hF : F.Nonempty
    · refine ⟨(F.image Prod.fst).min' (hF.image Prod.fst), ?_, fun p hp ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)⟩
      rw [Finset.lt_min'_iff]
      rintro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨p, hpF, rfl⟩ := hx
      obtain ⟨i, hiZ, _, rfl⟩ := run.mem_filterSeq_of_mem_filterIndices hpF
      exact run.infeasibility_pos_of_mem_filterIndices hnorm hsd hnorms hiZ
    · exact ⟨1, zero_lt_one, fun p hp ↦ False.elim (hF ⟨p, hp⟩)⟩
  set δρ := deltaRho C c cUbj H ef ε
  have hδρ_pos : 0 < δρ := deltaRho_pos hc_pos hcUbj_pos hH_pos hef_pos hε
  set δs : ℝ := min δρ (min (Real.sqrt ((1 - C.γθ) * θF / cUbθ))
    (min (run.ΔSeq k₁) (C.B * (ε / c))))
  have hsqrt_pos : 0 < Real.sqrt ((1 - C.γθ) * θF / cUbθ) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos C.hone_sub_γθ_pos hθF_pos) hcUbθ_pos)
  have hBε_pos : 0 < C.B * (ε / c) := mul_pos C.hB_pos (div_pos hε hc_pos)
  have hδs_pos : 0 < δs := lt_min hδρ_pos (lt_min hsqrt_pos (lt_min (run.hΔ_pos k₁) hBε_pos))
  have hge_tail : ∀ k ≥ k₁, C.γ₀ * δs < run.ΔSeq k := by
    by_contra hnot; push Not at hnot
    obtain ⟨j₀, hj₀_ge, hj₀_le⟩ := hnot
    have hex : ∃ j, k₁ ≤ j ∧ run.ΔSeq j ≤ C.γ₀ * δs := ⟨j₀, hj₀_ge, hj₀_le⟩
    classical
    let j : ℕ := Nat.find hex
    have hj_spec : k₁ ≤ j ∧ run.ΔSeq j ≤ C.γ₀ * δs := Nat.find_spec hex
    have hjk₁ : k₁ < j := by
      rcases eq_or_lt_of_le hj_spec.1 with heq | hlt
      · exfalso
        rw [← heq] at hj_spec
        have h1 : run.ΔSeq k₁ ≤ C.γ₀ * run.ΔSeq k₁ :=
          hj_spec.2.trans (mul_le_mul_of_nonneg_left
            ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) C.hγ₀_pos.le)
        have h2 : C.γ₀ * run.ΔSeq k₁ < run.ΔSeq k₁ :=
          mul_lt_of_lt_one_left (run.hΔ_pos k₁) C.hγ₀_lt_one
        linarith
      · exact hlt
    set m := j - 1
    have hmj : m + 1 = j := Nat.sub_add_cancel (by omega)
    have hm_ge : k₁ ≤ m := by omega
    have hm_gt : C.γ₀ * δs < run.ΔSeq m := by
      by_contra hle; push Not at hle
      exact Nat.find_min hex (by omega : m < j) ⟨hm_ge, hle⟩
    have hj_nonR : j ∉ run.restoreIndices := (hk₁_tail j hj_spec.1).2.1
    have hm_nonR : m ∉ run.restoreIndices := (hk₁_tail m hm_ge).2.1
    have hj_Bε : run.ΔSeq j < C.B * (ε / c) :=
      hj_spec.2.trans_lt ((mul_le_mul_of_nonneg_left
        ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
        C.hγ₀_pos.le).trans_lt (mul_lt_of_lt_one_left hBε_pos C.hγ₀_lt_one))
    have hj_χ : C.B * (ε / c) ≤ C.B * run.χ j := by
      have hLBj : ε < run.χTwo j := hLB j (by omega)
      have hchi := (run.chiTwo_equiv_chi hnorms hj_nonR).2
      have hdiv : ε / c < run.χ j := (div_lt_iff₀ hc_pos).mpr (by linarith)
      exact mul_le_mul_of_nonneg_left hdiv.le C.hB_pos.le
    have hj_crit : min (C.B * run.χ j) (run.ΔBarSeq j) ≤ run.ΔSeq j := by
      simpa only [← run.χ_def, ← run.ω_def, ← run.xN_def, ← run.linFeas_def] using
        run.hnonrestore_crit_radius j hj_nonR
    have hγm_le_j : C.γ₀ * run.ΔSeq m ≤ run.ΔSeq j := by
      rcases min_le_iff.mp hj_crit with hχ | hbar
      · exfalso; linarith
      · exact (hmk_le run hm_nonR hmj).trans hbar
    have hm_δs : run.ΔSeq m ≤ δs := by
      have hmul : C.γ₀ * run.ΔSeq m ≤ C.γ₀ * δs := hγm_le_j.trans hj_spec.2
      exact (mul_le_mul_iff_right₀ C.hγ₀_pos).mp hmul
    have hm_ρ : run.ΔSeq m ≤ δρ := hm_δs.trans (min_le_left _ _)
    have hm_θ : run.θ m ≤ min (deltaTheta C cUbθ ε) C.δn := hNθ m (by omega)
    have hm_LB : ε < run.χTwo m := hLB m (by omega)
    have hm_succ := success_when_crit_bounded run hnorms hfl hhess hsd
      (fun l ↦ ((hcUbj m).1 l).2.1) hcUbj_pos hε hm_nonR hm_LB hm_ρ
    have hm_filt := small_radius_small_constraint_ensure_filter_acceptance run hnorms hfl hhess hsd
      (fun l ↦ ((hcUbj m).1 l).2.1) (fun i ↦ ((hcUbj m).2.2 i).1)
      (fun l ↦ ((hcUbj m).2.1 l).1) hcUbj_pos hε hm_nonR hm_LB hm_ρ
      (hm_θ.trans (min_le_left _ _))
    have hm_θ_trial : prob.infeasibility (run.xTrial m) ≤ (1 - C.γθ) * θF := by
      have hbd := (bound_on_constraint_violation2 run hcb.isProblemSmoothOn hnorms hfl
        hcUbj_pos.le hm_nonR (fun i ↦ ((hcUbj m).2.2 i).1)
        (fun l ↦ ((hcUbj m).2.1 l).1)).2
      have hsq : (run.ΔSeq m) ^ 2 ≤ (1 - C.γθ) * θF / cUbθ := by
        have hle := hm_δs.trans ((min_le_right _ _).trans (min_le_left _ _))
        have hpow := pow_le_pow_left₀ (run.hΔ_pos m).le hle 2
        rwa [Real.sq_sqrt (div_pos (mul_pos C.hone_sub_γθ_pos hθF_pos) hcUbθ_pos).le] at hpow
      calc prob.infeasibility (run.xTrial m) ≤ cUbθ * (run.ΔSeq m) ^ 2 := hbd
        _ ≤ cUbθ * ((1 - C.γθ) * θF / cUbθ) := mul_le_mul_of_nonneg_left hsq hcUbθ_pos.le
        _ = (1 - C.γθ) * θF := mul_div_cancel₀ _ hcUbθ_pos.ne'
    have hm_acc : m ∈ run.acceptIndices := by
      rw [run.hnonrestore_accept_iff m hm_nonR]
      refine ⟨?_, fun _ ↦ C.hν₁_le_ν₀.trans (by
        simpa only [run.ρ_def, run.xTrial_def, run.sSeq_def] using hm_succ.1)⟩
      rw [isAcceptablePair_insert_iff]
      refine ⟨Or.inr (by
        rw [← run.sSeq_def, ← run.xTrial_def, ← run.Φ_def, ← run.θ_def]
        linarith [hm_filt]), ?_⟩
      rw [isAcceptablePair_def]
      intro p hp
      rw [(hk₁_tail m hm_ge).2.2] at hp
      exact Or.inl (by
        rw [← run.sSeq_def, ← run.xTrial_def]
        exact hm_θ_trial.trans (mul_le_mul_of_nonneg_left (hθF_le p hp) C.hone_sub_γθ_pos.le))
    have hm_bar : run.ΔSeq m ≤ run.ΔBarSeq j := by
      rw [← hmj]
      exact ((run.hnonrestore_accept m hm_acc).2.2.2.2.2 (by
        simpa only [run.ρ_def, run.xTrial_def, run.sSeq_def] using hm_succ.1)).1
    have hj_bar : run.ΔBarSeq j ≤ run.ΔSeq j := by
      rcases min_le_iff.mp hj_crit with hχ | hbar
      · exfalso; linarith
      · exact hbar
    linarith
  let S₀ : Finset ℕ := Finset.range (k₁ + 1)
  have hS₀_ne : S₀.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ k₁)⟩
  have hS₀_pos : 0 < S₀.inf' hS₀_ne run.ΔSeq :=
    (Finset.lt_inf'_iff hS₀_ne).mpr fun i _ ↦ run.hΔ_pos i
  refine ⟨min (C.γ₀ * δs) (S₀.inf' hS₀_ne run.ΔSeq),
    lt_min (mul_pos C.hγ₀_pos hδs_pos) hS₀_pos, fun k ↦ ?_⟩
  by_cases hk : k₁ ≤ k
  · exact (min_le_left _ _).trans (hge_tail k hk).le
  · have hmem : k ∈ S₀ := Finset.mem_range.mpr (by omega)
    exact (min_le_right _ _).trans (Finset.inf'_le run.ΔSeq hmem)
where
  hmk_le (run : TrustRegionFilterRun n K M P prob C) {m j : ℕ}
      (hmR : m ∉ run.restoreIndices) (hmj : m + 1 = j) :
      C.γ₀ * run.ΔSeq m ≤ run.ΔBarSeq j := by
    rw [← hmj]; exact run.γ₀_mul_Δ_le_ΔBar_succ hmR

/-- **Finite-filter radius liminf**:
if `run.filterIndices` is finite under the standing assumptions, then
`Filter.liminf run.ΔSeq atTop = 0`. -/
theorem finite_filter_iterations_radius_to_zero
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Finite) :
    Filter.liminf run.ΔSeq atTop = 0 := by
  refine (liminf_eq_zero_iff_frequently_lt
    (Eventually.of_forall fun k ↦ (run.hΔ_pos k).le)
    ⟨C.ΔMax, Eventually.of_forall fun k ↦ (run.hΔ_le_ΔBar k).trans (run.hΔBar_le_ΔMax k)⟩).mpr ?_
  by_contra hnot; push Not at hnot
  obtain ⟨ΔMin, hΔMin_pos, N, hN⟩ := hnot
  obtain ⟨k₀, hk₀⟩ := run.exists_filterIndices_tail hZ
  by_cases hA : run.acceptIndices.Finite
  · obtain ⟨kA, hkA⟩ := exists_tail_outside_finite hA
    set k₁ := max N (max k₀ kA)
    have hΔBar_geom : ∀ r : ℕ, run.ΔBarSeq (k₁ + r) ≤ C.γ₁ ^ r * run.ΔBarSeq k₁ := fun r ↦ by
      induction r with
      | zero => simp
      | succ r ih =>
        have hR := (hk₀ (k₁ + r) (by omega)).2.1
        have hA_not := hkA (k₁ + r) (by omega)
        have hstep := (run.hnonrestore_reject (k₁ + r) hR hA_not).2.2.2.2.trans
          (mul_le_mul_of_nonneg_left (run.hΔ_le_ΔBar (k₁ + r)) C.hγ₁_pos.le)
        calc run.ΔBarSeq (k₁ + (r + 1)) = run.ΔBarSeq (k₁ + r + 1) := by ring_nf
          _ ≤ C.γ₁ * run.ΔBarSeq (k₁ + r) := hstep
          _ ≤ C.γ₁ * (C.γ₁ ^ r * run.ΔBarSeq k₁) := mul_le_mul_of_nonneg_left ih C.hγ₁_pos.le
          _ = C.γ₁ ^ (r + 1) * run.ΔBarSeq k₁ := by rw [pow_succ']; ring
    have hgeom : Tendsto (fun r ↦ C.γ₁ ^ r * run.ΔBarSeq k₁) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one C.hγ₁_pos.le C.hγ₁_lt_one).mul_const _
    obtain ⟨r, hr⟩ := eventually_atTop.mp (hgeom.eventually (Iio_mem_nhds hΔMin_pos))
    have hge := (hN (k₁ + r) (by omega)).trans (run.hΔ_le_ΔBar (k₁ + r))
    linarith [hΔBar_geom r, hr r le_rfl]
  · have hA_inf : run.acceptIndices.Infinite := hA
    obtain ⟨cUbj, _, hcUbj⟩ := bounded_model_gradients run hcb hfl
    have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
    have hθ_lim := (finite_filter_iter_implies_feasibility run hcb hnorms hfl hZ).1
    have hΦ_diff := tendsto_Φ_step_diff_zero run hcb (fun k hk ↦ (hk₀ k hk).1)
    set z : ℝ := (1 / c) * min C.εχ (ΔMin / C.M)
    have hz_pos : 0 < z :=
      mul_pos (one_div_pos.mpr hc_pos) (lt_min C.hεχ_pos (div_pos hΔMin_pos C.hM_pos))
    set η : ℝ := C.cSd * z * min (z / C.W) ΔMin
    have hη_pos : 0 < η :=
      mul_pos (mul_pos C.hcSd_pos hz_pos) (lt_min (div_pos hz_pos C.hW_pos) hΔMin_pos)
    let bα : ℝ := C.cDelta * (C.α * ΔMin) * min 1 (C.cMu * (C.α * ΔMin) ^ C.μ)
    have hα_pos : 0 < C.α * ΔMin := mul_pos C.hα_pos hΔMin_pos
    have hbα_pos : 0 < bα := mul_pos (mul_pos C.hcDelta_pos hα_pos)
      (lt_min zero_lt_one (mul_pos C.hcMu_pos (Real.rpow_pos_of_pos hα_pos C.μ)))
    have hθ_mul : Tendsto (fun k ↦ C.cUbn * run.θ k) atTop (𝓝 0) := by
      simpa only [mul_zero] using hθ_lim.const_mul C.cUbn
    have hev_θ : ∀ᶠ k in atTop,
        run.θ k ≤ C.δn ∧ run.θ k < C.εθ ∧ C.cUbn * run.θ k ≤ bα :=
      (hθ_lim.eventually (Iic_mem_nhds C.hδn_pos)).and
        ((hθ_lim.eventually (Iio_mem_nhds C.hεθ_pos)).and
          (hθ_mul.eventually (Iic_mem_nhds hbα_pos)))
    have hn_lim : Tendsto (fun k ↦ ‖run.nSeq k‖) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
        (by simpa only [mul_zero] using (hθ_lim.const_mul C.cUbn).const_mul c)
      refine ((eventually_ge_atTop k₀).and hev_θ).mono fun k ⟨hk, hθδ, _, _⟩ ↦ ?_
      exact (hnorms.tr k).norm_le_mul _ |>.trans (mul_le_mul_of_nonneg_left
        (run.normalStep_seminorm_le hnorm (hk₀ k hk).2.1 hθδ) hc_pos.le)
    have hnorm_diff : Tendsto
        (fun k ↦ |run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xN k)|) atTop (𝓝 0) := by
      have hH_pos : 0 < H := ((assHessNormBounded_iff ..).mp hhess).1
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
        (by simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
          (hn_lim.const_mul cUbj).add ((hn_lim.pow 2).const_mul ((1 / 2 : ℝ) * H)))
      exact (eventually_ge_atTop k₀).mono fun k hk ↦
        normal_step_decrease_ub run hhess (fun j ↦ ((hcUbj k).1 j).2.1) (hk₀ k hk).2.1
    have hev_all :=
      ((eventually_ge_atTop (max N k₀)).and hev_θ).and
      ((hnorm_diff.eventually (Iic_mem_nhds (half_pos hη_pos))).and
        (hΦ_diff.eventually (Iio_mem_nhds (mul_pos C.hν₁_pos (half_pos hη_pos)))))
    rw [eventually_atTop] at hev_all
    obtain ⟨M₀, hM₀⟩ := hev_all
    obtain ⟨k, hkA, hkgt⟩ := hA_inf.exists_gt M₀
    obtain ⟨⟨hkge, hθδ, hθε, hθα⟩, hndiff, hΦlt⟩ := hM₀ k hkgt.le
    have hkR : k ∉ run.restoreIndices := (hk₀ k (by omega)).2.1
    have hkZ : k ∉ run.filterIndices := (hk₀ k (by omega)).1
    have hΔk : ΔMin ≤ run.ΔSeq k := hN k (by omega)
    have hmono := compatible_bound_mono C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le hα_pos.le
      (mul_le_mul_of_nonneg_left hΔk C.hα_pos.le)
    have hχ_ge := run.min_εχ_div_M_le_χ_of_θ_small hnorm hkR hθε (by linarith [hθα, hmono])
    have hz_le_χTwo : z ≤ run.χTwo k :=
      (mul_le_mul_of_nonneg_left
        ((min_le_min le_rfl (div_le_div_of_nonneg_right hΔk C.hM_pos.le)).trans hχ_ge)
        (one_div_pos.mpr hc_pos).le).trans (run.chiTwo_equiv_chi hnorms hkR).1
    have htang := hsd.modCrit_bound C.hW_ge_one C.hcSd_pos.le hkR
      (run.hnonrestore_normal k hkR).1.mem (run.hΔ_pos k).le
    dsimp only at htang
    rw [← run.xN_def, run.xN_add_smul_dSeq, ← run.linFeas_def, ← run.ωTwo_def, ← run.χTwo_def,
      ← run.ΦModel_def, ← run.ΦModel_def] at htang
    have hη_le : η ≤ C.cSd * run.χTwo k * min (run.χTwo k / C.W) (run.ΔSeq k) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hz_le_χTwo C.hcSd_pos.le)
        (min_le_min (div_le_div_of_nonneg_right hz_le_χTwo C.hW_pos.le) hΔk)
        (le_min (div_nonneg hz_pos.le C.hW_pos.le) hΔMin_pos.le)
        (mul_nonneg C.hcSd_pos.le (hz_pos.le.trans hz_le_χTwo))
    have hacc := accepted_nonFilter_Φ_decrease run hkZ hkA
    have hmodel_ge : η / 2 ≤ run.ΦModel k (run.xSeq k) - run.ΦModel k (run.xTrial k) := by
      linarith [(abs_le.mp hndiff).1]
    have hν₁_ge : C.ν₁ * (η / 2) ≤ run.Φ k - run.Φ (k + 1) :=
      (mul_le_mul_of_nonneg_left hmodel_ge C.hν₁_pos.le).trans hacc.2.1
    linarith

/-- **Finite-filter criticality convergence**: if `run.filterIndices` is finite
under the standing assumptions, then `Filter.liminf run.χ atTop = 0`,
`Filter.liminf run.χTwo atTop = 0`, and along any subsequence `{kSub l}` with `χ_{kSub l} → 0` it
holds that `Δ_{kSub l} → 0`. -/
theorem finite_filter_iterations_crit_min_convergence
    {c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH H : ℝ}
    (hcb : AssClosedBoundedSmooth prob run.covering Lf Lg Lh)
    (hnorms : IsUniformlyEquivNorms c run.νTr run.νProb)
    (hfl : IsFullyLinearProblemModels prob.obj prob.ineqCon prob.eqCon
      run.mf run.mg run.mh run.covering run.xSeq run.ΔSeq run.νTr
      c Lf Lg Lh ef edotF LhatF eg edotG LhatG eh edotH LhatH)
    (hhess : AssHessNormBounded run.mf run.xSeq run.ΔSeq run.νTr H)
    (hsd : AssSufficientDecrease run.mf run.mg run.mh run.xSeq run.nSeq run.dSeq
      run.σSeq run.ΔSeq run.restoreIndices C.cSd C.W)
    (hnorm : run.NormalStepsBounded) (hZ : run.filterIndices.Finite) :
    (Filter.liminf run.χ atTop = 0 ∧ Filter.liminf run.χTwo atTop = 0) ∧
      ∀ {kSub : ℕ → ℕ}, Tendsto kSub atTop atTop → Tendsto (run.χ ∘ kSub) atTop (𝓝 0) →
        Tendsto (run.ΔSeq ∘ kSub) atTop (𝓝 0) := by
  obtain ⟨k₀, hk₀⟩ := run.exists_filterIndices_tail hZ
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hnorms.one_le
  have hχTwo_nn : ∀ᶠ k in atTop, 0 ≤ run.χTwo k :=
    (eventually_ge_atTop k₀).mono fun k hk ↦ run.chiTwo_nonneg (hk₀ k hk).2.1
  have hχTwo_ub : ∃ B, ∀ᶠ k in atTop, run.χTwo k ≤ B :=
    ⟨1, Eventually.of_forall fun k ↦ by rw [run.χTwo_def, modCrit_apply]; exact min_le_left 1 _⟩
  have hχTwo_liminf : Filter.liminf run.χTwo atTop = 0 := by
    refine (liminf_eq_zero_iff_frequently_lt hχTwo_nn hχTwo_ub).mpr ?_
    by_contra hnot; push Not at hnot
    obtain ⟨ε, hε_pos, K₀, hK₀⟩ := hnot
    obtain ⟨ΔMin, hΔMin_pos, hΔMin⟩ := finite_filter_iterations_bounded_radius run hcb hnorms hfl
      hhess hsd hnorm hZ (half_pos hε_pos) (fun k hk ↦ (half_lt_self hε_pos).trans_le (hK₀ k hk))
    have hlim_Δ := finite_filter_iterations_radius_to_zero run hcb hnorms hfl hhess hsd hnorm hZ
    have hge : ΔMin ≤ Filter.liminf run.ΔSeq atTop := by
      have hbdd : IsBoundedUnder (· ≤ ·) atTop run.ΔSeq :=
        ⟨C.ΔMax, eventually_map.mpr (Eventually.of_forall fun k ↦
          (run.hΔ_le_ΔBar k).trans (run.hΔBar_le_ΔMax k))⟩
      exact le_liminf_of_le hbdd.isCoboundedUnder_ge (Eventually.of_forall hΔMin)
    linarith
  have hχ_nn : ∀ᶠ k in atTop, 0 ≤ run.χ k :=
    (eventually_ge_atTop k₀).mono fun k hk ↦ run.chi_nonneg (hnorms.prob k) (hk₀ k hk).2.1
  have hχ_ub : ∃ B, ∀ᶠ k in atTop, run.χ k ≤ B :=
    ⟨1, Eventually.of_forall fun k ↦ by rw [run.χ_def, modCrit_apply]; exact min_le_left 1 _⟩
  have hχ_liminf : Filter.liminf run.χ atTop = 0 := by
    refine (liminf_eq_zero_iff_frequently_lt hχ_nn hχ_ub).mpr ?_
    intro δ hδ N
    have hfreqTwo := (liminf_eq_zero_iff_frequently_lt hχTwo_nn hχTwo_ub).mp
      hχTwo_liminf (δ / c) (div_pos hδ hc_pos) (max N k₀)
    obtain ⟨k, hk_ge, hk_lt⟩ := hfreqTwo
    have hle := (run.chiTwo_equiv_chi hnorms (hk₀ k (by omega)).2.1).1
    have hmul : run.χ k ≤ c * run.χTwo k := by
      have := mul_le_mul_of_nonneg_left hle hc_pos.le
      rwa [← mul_assoc, mul_one_div_cancel hc_pos.ne', one_mul] at this
    exact ⟨k, by omega, hmul.trans_lt ((mul_lt_mul_of_pos_left hk_lt hc_pos).trans_eq
      (mul_div_cancel₀ δ hc_pos.ne'))⟩
  refine ⟨⟨hχ_liminf, hχTwo_liminf⟩, fun {kSub} hkSub_top hkSub_χ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  by_contra hnot; push Not at hnot
  obtain ⟨ΔMin, hΔMin_pos, hbad⟩ := hnot
  have hθ_lim := (finite_filter_iter_implies_feasibility run hcb hnorms hfl hZ).1
  have hθ_sub : Tendsto (fun l ↦ run.θ (kSub l)) atTop (𝓝 0) := hθ_lim.comp hkSub_top
  let bα : ℝ := C.cDelta * (C.α * ΔMin) * min 1 (C.cMu * (C.α * ΔMin) ^ C.μ)
  have hα_pos : 0 < C.α * ΔMin := mul_pos C.hα_pos hΔMin_pos
  have hbα_pos : 0 < bα := mul_pos (mul_pos C.hcDelta_pos hα_pos)
    (lt_min zero_lt_one (mul_pos C.hcMu_pos (Real.rpow_pos_of_pos hα_pos C.μ)))
  have hthresh_pos : 0 < min C.εχ (ΔMin / C.M) := lt_min C.hεχ_pos (div_pos hΔMin_pos C.hM_pos)
  have hθ_mul : Tendsto (fun l ↦ C.cUbn * run.θ (kSub l)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hθ_sub.const_mul C.cUbn
  have hev : ∀ᶠ l in atTop,
      k₀ ≤ kSub l ∧ run.θ (kSub l) < C.εθ ∧ C.cUbn * run.θ (kSub l) ≤ bα ∧
        run.χ (kSub l) < min C.εχ (ΔMin / C.M) :=
    (hkSub_top.eventually (eventually_ge_atTop k₀)).and
      ((hθ_sub.eventually (Iio_mem_nhds C.hεθ_pos)).and
        ((hθ_mul.eventually (Iic_mem_nhds hbα_pos)).and
          (hkSub_χ.eventually (Iio_mem_nhds hthresh_pos))))
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨l, hlN, hΔ_bad⟩ := hbad N
  rw [Real.dist_eq, sub_zero, Function.comp_apply, abs_of_nonneg (run.hΔ_pos _).le] at hΔ_bad
  obtain ⟨hlk₀, hθε, hθα, hχlt⟩ := hN l hlN
  have hlR : kSub l ∉ run.restoreIndices := (hk₀ (kSub l) hlk₀).2.1
  have hΔ_ge : ΔMin ≤ run.ΔSeq (kSub l) := by linarith
  have hmono := compatible_bound_mono C.hcDelta_pos.le C.hcMu_pos.le C.hμ_pos.le hα_pos.le
    (mul_le_mul_of_nonneg_left hΔ_ge C.hα_pos.le)
  have hχ_ge := run.min_εχ_div_M_le_χ_of_θ_small hnorm hlR hθε (by linarith [hθα, hmono])
  have hmin_le : min C.εχ (ΔMin / C.M) ≤ run.χ (kSub l) :=
    (min_le_min le_rfl (div_le_div_of_nonneg_right hΔ_ge C.hM_pos.le)).trans hχ_ge
  linarith

end FiniteFilterIterations

end Papers.arxiv_2208_12094

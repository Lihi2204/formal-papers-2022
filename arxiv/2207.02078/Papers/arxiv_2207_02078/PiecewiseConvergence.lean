module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor McMeel and Panos Parpas,
   "Uncertainty quantification for subgradient descent, with applications to relaxations of
   discrete problems", arXiv:2207.02078 (v1), https://arxiv.org/abs/2207.02078. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2207_02078.Convergence
public import Papers.arxiv_2207_02078.PiecewiseConstant

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete

/-!
# Piecewise-Constant Restarted Subgradient Convergence

Subspace closedness and completeness, fixed-partition RSG convergence, `optVal`-level
piecewise-constant approximation bounds, and overall piecewise-constant Restarted Subgradient (RSG)
convergence for McMeel and Parpas (`arXiv:2207.02078v1`, Section 5.3). Counterexamples for
`\label{lem::PC_OptimumConvergence}` appear in
`Papers.arxiv_2207_02078.PiecewiseConvergenceCounterexamples`, and stochastic overall
counterexamples and the continuous-domain `[0, 1]` joint witness appear in
`Papers.arxiv_2207_02078.PiecewiseConvergenceWitness`.

## Main declarations

- `Papers.arxiv_2207_02078.isClosed_piecewiseConstSubspace`,
  `Papers.arxiv_2207_02078.instCompleteSpacePiecewiseConstSubspace`,
  `Papers.arxiv_2207_02078.piecewiseConstSubspace_insertBreakpoint_le`,
  `Papers.arxiv_2207_02078.isClosed_aeMem_lp`,
  `Papers.arxiv_2207_02078.convex_aeMem_lp`
- `Papers.arxiv_2207_02078.pc_fixed_det`,
  `Papers.arxiv_2207_02078.pc_fixed_expectedObj_det`,
  `Papers.arxiv_2207_02078.pc_fixed_stoch_repaired`
- `Papers.arxiv_2207_02078.isL2Lipschitz_of_lipOn_Icc`,
  `Papers.arxiv_2207_02078.optVal_piecewiseConstSubspace_sub_le_of_lipschitz`
- `Papers.arxiv_2207_02078.insertBreakpointChain`,
  `Papers.arxiv_2207_02078.isFiner_insertBreakpointChain`,
  `Papers.arxiv_2207_02078.monotone_piecewiseConstSubspace_of_isFiner`,
  `Papers.arxiv_2207_02078.pc_overall_conv_fixed_inner_det`,
  `Papers.arxiv_2207_02078.pc_overall_conv_expectedObj_of_maxCellLength`,
  `Papers.arxiv_2207_02078.pc_overall_conv_varying_inner_det`,
  `Papers.arxiv_2207_02078.pc_overall_conv_fixed_inner_stoch_repaired`

## Source correspondence

Anchored to `UQSubTex.tex` (`arXiv:2207.02078v1`):
- Section 5.3: `isClosed_piecewiseConstSubspace`,
  `instCompleteSpacePiecewiseConstSubspace`, `piecewiseConstSubspace_insertBreakpoint_le`,
  `insertBreakpointChain`, `isFiner_insertBreakpointChain`.
- Section 5.3 (`\label{lem::PC_Fixed}`, lines 521–523): `pc_fixed_det`,
  `pc_fixed_expectedObj_det`, `pc_fixed_stoch_repaired`.
- Section 5.3 (`\label{lem::PC_OptimumConvergence}`, lines 544–552):
  `optVal_piecewiseConstSubspace_sub_le_of_lipschitz`.
- Section 5.3 (`\label{lem::PC_OverallConv}`, lines 567–571):
  `pc_overall_conv_fixed_inner_det`, `pc_overall_conv_expectedObj_of_maxCellLength`,
  `pc_overall_conv_varying_inner_det`, `pc_overall_conv_fixed_inner_stoch_repaired`.

## Formalization Notes

- Section 5.3 (`\label{lem::PC_OptimumConvergence}`, lines 544–552): adding `M`-Lipschitzness of
  `x*(θ)` in `θ` and `maxCellLength P ≤ δ` yields the repaired `O(δ)` bounds
  (`optVal_piecewiseConstSubspace_sub_le_of_lipschitz`,
  `pc_overall_conv_expectedObj_of_maxCellLength`); counterexamples to the literal claim appear in
  `PiecewiseConvergenceCounterexamples`.
- Section 5.3 (`\label{lem::PC_Fixed}`, lines 521–523; `\label{lem::PC_OverallConv}`,
  lines 567–571): sound convergence holds in the deterministic regime (`pc_fixed_det`,
  `pc_overall_conv_fixed_inner_det`, `pc_overall_conv_varying_inner_det`) and in the multi-stage
  stochastic regime when `t` is scaled by `2 * ε₀ / ε` under Assumption 1
  (`pc_fixed_stoch_repaired`, `pc_overall_conv_fixed_inner_stoch_repaired`).
-/

public section

noncomputable section

namespace Papers.arxiv_2207_02078

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace Topology

section SubspaceCompleteness

private lemma exists_seq_tendsto_ae_of_tendsto_Lp {E : Type*} [NormedAddCommGroup E]
    {μ : Measure ℝ} {u : ℕ → Lp E 2 μ} {x : Lp E 2 μ} (hlim : Tendsto u atTop (𝓝 x)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ θ ∂μ, Tendsto (fun k ↦ u (φ k) θ) atTop (𝓝 (x θ)) := by
  have heLp : Tendsto (fun k ↦ eLpNorm ((u k : ℝ → E) - (x : ℝ → E)) 2 μ) atTop (𝓝 0) :=
    (Lp.tendsto_Lp_iff_tendsto_eLpNorm' u x).mp hlim
  have hm : TendstoInMeasure μ (fun k θ ↦ (u k : Lp E 2 μ) θ) atTop (x : ℝ → E) :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) heLp
  exact hm.exists_seq_tendsto_ae

/-- The submodule `piecewiseConstSubspace μ P E` is norm-closed in `Lp E 2 μ`. -/
theorem isClosed_piecewiseConstSubspace (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsClosed (piecewiseConstSubspace μ P E : Set (Lp E 2 μ)) := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  obtain ⟨φ, _, h_ae⟩ := exists_seq_tendsto_ae_of_tendsto_Lp hlim
  intro i
  let s : Set ℝ := Set.Ioo (boundaryPt P i.castSucc) (boundaryPt P i.succ)
  let ν : Measure ℝ := μ.restrict s
  by_cases hν : ν = 0
  · refine ⟨0, ?_⟩
    change ∀ᵐ θ ∂ν, x θ = 0
    simp [hν]
  · have : (ae ν).NeBot := MeasureTheory.ae_neBot.mpr hν
    let hφ : ∀ k, ∃ c : E, ∀ᵐ θ ∂ν, u (φ k) θ = c := fun k ↦ hu (φ k) i
    let c : ℕ → E := fun k ↦ Classical.choose (hφ k)
    have hc : ∀ k, ∀ᵐ θ ∂ν, u (φ k) θ = c k := fun k ↦ Classical.choose_spec (hφ k)
    have hcomb : ∀ᵐ θ ∂ν,
        (∀ k, u (φ k) θ = c k) ∧ Tendsto (fun k ↦ u (φ k) θ) atTop (𝓝 (x θ)) :=
      (ae_all_iff.mpr hc).and (ae_restrict_of_ae h_ae)
    obtain ⟨θ₀, hθ₀_eq, hθ₀_lim⟩ := hcomb.exists
    have hc_eq₀ : (fun k ↦ u (φ k) θ₀) = c := funext hθ₀_eq
    have hc_lim : Tendsto c atTop (𝓝 (x θ₀)) := hc_eq₀ ▸ hθ₀_lim
    refine ⟨x θ₀, ?_⟩
    filter_upwards [hcomb] with θ ⟨hθ_eq, hθ_lim⟩
    have hc_eq : (fun k ↦ u (φ k) θ) = c := funext hθ_eq
    exact tendsto_nhds_unique hθ_lim (hc_eq ▸ hc_lim)

/-- When `E` is completeSpace, `piecewiseConstSubspace μ P E` is a completeSpace subspace of `Lp
E 2 μ`. -/
instance instCompleteSpacePiecewiseConstSubspace
    {μ : Measure ℝ} {a b : ℝ} {n : ℕ} {P : IntervalPartition a b n}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] :
    CompleteSpace (piecewiseConstSubspace μ P E) :=
  (isClosed_piecewiseConstSubspace μ P E).completeSpace_coe

/-- Inserting a breakpoint enlarges the piecewise-constant `L²(μ)` subspace whenever `a ≤ b`. -/
theorem piecewiseConstSubspace_insertBreakpoint_le (μ : Measure ℝ) {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hab : a ≤ b) (θ' : ℝ) (hθ' : θ' ∈ Set.Icc a b) :
    piecewiseConstSubspace μ P E ≤ piecewiseConstSubspace μ (insertBreakpoint P θ' hθ') E :=
  piecewiseConstSubspace_mono μ (isFiner_insertBreakpoint P hab θ' hθ')

/-- Almost-everywhere membership in a closed subset `K_pt ⊆ E` defines a closed set in `Lp E 2 μ`.
-/
theorem isClosed_aeMem_lp (μ : Measure ℝ) {E : Type*} [NormedAddCommGroup E]
    {K_pt : Set E} (hK : IsClosed K_pt) :
    IsClosed {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} := by
  refine IsSeqClosed.isClosed fun u x hu hlim ↦ ?_
  obtain ⟨φ, _, h_ae⟩ := exists_seq_tendsto_ae_of_tendsto_Lp hlim
  have hall : ∀ᵐ θ ∂μ, ∀ k, u (φ k) θ ∈ K_pt := ae_all_iff.mpr fun k ↦ hu (φ k)
  filter_upwards [hall, h_ae] with θ hmem htend
  exact hK.mem_of_tendsto htend (Eventually.of_forall hmem)

/-- Almost-everywhere membership in a convex subset `K_pt ⊆ E` defines a convex set in `Lp E 2 μ`.
-/
theorem convex_aeMem_lp (μ : Measure ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K_pt : Set E} (hK : Convex ℝ K_pt) :
    Convex ℝ {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} := by
  intro x hx y hy r s hr hs hrs
  filter_upwards [hx, hy, Lp.coeFn_add (r • x) (s • y), Lp.coeFn_smul r x, Lp.coeFn_smul s y]
    with θ hxθ hyθ hadd hrx hsy
  have hpt : (r • x + s • y : Lp E 2 μ) θ = r • x θ + s • y θ := by
    rw [hadd, Pi.add_apply, hrx, hsy, Pi.smul_apply, Pi.smul_apply]
  rw [hpt]
  exact hK hxθ hyθ hr hs hrs

end SubspaceCompleteness

section FixedPartitionConvergence

/-- **Fixed-partition deterministic RSG convergence**: on the closed convex truncated domain
`Ω ∩ piecewiseConstSubspace μ P E`, running `K = rsgStages ε₀ α ε` stages of
`t ≥ α ^ 2 * G ^ 2 / ρ ^ 2` deterministic subgradient steps achieves optimality gap `≤ 2 * ε`. -/
theorem pc_fixed_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {μ : Measure ℝ} {a b : ℝ} {n : ℕ} (P : IntervalPartition a b n)
    {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (hne : (truncConstraint Ω (piecewiseConstSubspace μ P E)).Nonempty)
    {F : Lp E 2 μ → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hopt : (optSet F (truncConstraint Ω (piecewiseConstSubspace μ P E))).Nonempty)
    {α ε₀ G ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (piecewiseConstSubspace μ P E)) ε)
    {gSel : Lp E 2 μ → Lp E 2 μ} {x₀ : Lp E 2 μ} {t : ℕ}
    (hx₀ : x₀ ∈ truncConstraint Ω (piecewiseConstSubspace μ P E))
    (hx₀_bound : F x₀ - optVal F (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ P E),
      gSel x ∈ subdiffOn F (truncConstraint Ω (piecewiseConstSubspace μ P E)) x)
    (hg_norm : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ P E), ‖gSel x‖ ≤ G) :
    F (detRsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
      (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G gSel x₀ t
      (rsgStages ε₀ α ε)) - optVal F (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤ 2 * ε :=
  subgradient_fixed_level_det hne (isComplete_truncConstraint hclosed)
    (convex_truncConstraint hconvΩ) hF_cont hF_conv hopt hα hε₀ hG hε hρ hρ_le hx₀ hx₀_bound ht
    hg_sub hg_norm

/-- Specialization of `pc_fixed_det` to the expected objective `expectedObj μ f` under a
probability measure `μ`, `L²`-Lipschitzness, and pointwise convexity. -/
theorem pc_fixed_expectedObj_det {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ] {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω)
    (hconvΩ : Convex ℝ Ω)
    (hne : (truncConstraint Ω (piecewiseConstSubspace μ P E)).Nonempty)
    {f : E → ℝ → ℝ} {L : ℝ} (hlip : IsL2Lipschitz μ f L)
    (hconv : ∀ᵐ θ ∂μ, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ)
    (hopt : (optSet (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E))).Nonempty)
    {α ε₀ G ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hρ_le : ρ ≤ rhoEps (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) ε)
    {gSel : Lp E 2 μ → Lp E 2 μ} {x₀ : Lp E 2 μ} {t : ℕ}
    (hx₀ : x₀ ∈ truncConstraint Ω (piecewiseConstSubspace μ P E))
    (hx₀_bound : expectedObj μ f x₀ -
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤ ε₀)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t : ℝ))
    (hg_sub : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ P E),
      gSel x ∈ subdiffOn (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) x)
    (hg_norm : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ P E), ‖gSel x‖ ≤ G) :
    expectedObj μ f (detRsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
      (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G gSel x₀ t
      (rsgStages ε₀ α ε)) -
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤ 2 * ε :=
  pc_fixed_det P hclosed hconvΩ hne (continuous_expectedObj_of_isL2Lipschitz hlip hint)
    (convexOn_univ_expectedObj hconv hint) hopt hα hε₀ hG hε hρ hρ_le hx₀ hx₀_bound ht hg_sub
    hg_norm

/-- **Repaired multi-stage stochastic fixed-partition RSG convergence**: on
`Ω ∩ piecewiseConstSubspace μ P E` with uniform initial optimality bound `ε₀`, choosing
`t ≥ 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε)` achieves expected optimality gap
`≤ 2 * ε`. -/
theorem pc_fixed_stoch_repaired {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb} {PProb : Measure ΩProb}
    [IsProbabilityMeasure PProb] (ℱ : ℕ → Filtration ℕ mΩ) {μ : Measure ℝ} {a b : ℝ} {n : ℕ}
    (P : IntervalPartition a b n) {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω)
    (hconvΩ : Convex ℝ Ω) (hne : (truncConstraint Ω (piecewiseConstSubspace μ P E)).Nonempty)
    {F : Lp E 2 μ → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' truncConstraint Ω (piecewiseConstSubspace μ P E)))
    (hopt : (optSet F (truncConstraint Ω (piecewiseConstSubspace μ P E))).Nonempty)
    {α ε₀ G Vnoise ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + Vnoise ^ 2)
    (hε : 0 < ε) (hρ : 0 < ρ)
    (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (piecewiseConstSubspace μ P E)) ε)
    (hbound : ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ P E),
      F x - optVal F (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤ ε₀)
    {gEst : ℕ → ℕ → Lp E 2 μ → ΩProb → Lp E 2 μ} {x₀ : ΩProb → Lp E 2 μ} {t : ℕ}
    (hx₀_mem : ∀ ω, x₀ ω ∈ truncConstraint Ω (piecewiseConstSubspace μ P E))
    (hx₀_meas : StronglyMeasurable[ℱ 0 0] x₀)
    (hℱ_link : ∀ k < rsgStages ε₀ α ε, ℱ k t ≤ ℱ (k + 1) 0)
    (ht : 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε) ≤ (t : ℝ))
    (hg_meas : ∀ k < rsgStages ε₀ α ε, ∀ s < t, StronglyMeasurable[ℱ k (s + 1)]
      (fun ω ↦ gEst k s (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          gEst x₀ t k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α ε, ∀ s < t, MemLp
      (fun ω ↦ gEst k s (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          gEst x₀ t k) s ω) ω) 2 PProb)
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ s < t, ∀ᵐ ω ∂PProb,
      PProb[fun ω' ↦ gEst k s (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          gEst x₀ t k) s ω') ω' | ℱ k s] ω ∈
        subdiffOn F (truncConstraint Ω (piecewiseConstSubspace μ P E))
          (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
            (rsgStepSize ε₀ α G Vnoise k) (gEst k)
            (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
              (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
              gEst x₀ t k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α ε, ∀ s < t,
      PProb[fun ω' ↦ ‖gEst k s (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          gEst x₀ t k) s ω') ω'‖ ^ 2 | ℱ k s] ≤ᵐ[PProb] fun _ ↦ G ^ 2 + Vnoise ^ 2) :
    ∫ ω, (F (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ P E)) hne
      (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise gEst x₀ t
      (rsgStages ε₀ α ε) ω) -
      optVal F (truncConstraint Ω (piecewiseConstSubspace μ P E))) ∂PProb ≤ 2 * ε :=
  subgradient_fixed_level_stoch_repaired ℱ hne (isComplete_truncConstraint hclosed)
    (convex_truncConstraint hconvΩ) hF_cont hF_conv hbdd hopt hα hε₀ hGV hε hρ hρ_le hbound
    hx₀_mem hx₀_meas hℱ_link ht hg_meas hg_L2 hg_sub hg_mom

end FixedPartitionConvergence

section OptValApproximation

/-- Pointwise `L`-Lipschitzness on `[a, b]` together with support `μ [a, b]ᶜ = 0` and
integrability induces `IsL2Lipschitz μ f L`. -/
theorem isL2Lipschitz_of_lipOn_Icc {E : Type*} [NormedAddCommGroup E] (μ : Measure ℝ)
    {a b : ℝ} (hsupp : μ (Set.Icc a b)ᶜ = 0) {f : E → ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf_lip : ∀ θ ∈ Set.Icc a b, ∀ u v : E, |f u θ - f v θ| ≤ L * ‖u - v‖)
    (hint : ∀ x : Lp E 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ) :
    IsL2Lipschitz μ f L := by
  refine ⟨hL, fun x₁ x₂ ↦ ?_⟩
  have hmeas : AEStronglyMeasurable (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) μ :=
    (hint x₁).aestronglyMeasurable.sub (hint x₂).aestronglyMeasurable
  have hpt : ∀ᵐ θ ∂μ, ‖f (x₁ θ) θ - f (x₂ θ) θ‖ ≤ L * ‖(x₁ - x₂ : Lp E 2 μ) θ‖ := by
    filter_upwards [ae_iff.mpr hsupp, Lp.coeFn_sub x₁ x₂] with θ hθ hsub
    rw [Real.norm_eq_abs, hsub, Pi.sub_apply]
    exact hf_lip θ hθ (x₁ θ) (x₂ θ)
  have hmem : MemLp (fun θ ↦ f (x₁ θ) θ - f (x₂ θ) θ) 2 μ := by
    refine (((Lp.memLp (x₁ - x₂)).norm).const_mul L).mono' hmeas ?_
    filter_upwards [hpt] with θ hθ
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hL (norm_nonneg _))] using hθ
  have hnrm_mem := (Lp.memLp (x₁ - x₂)).norm
  let nrm : Lp ℝ 2 μ := hnrm_mem.toLp (fun θ ↦ ‖(x₁ - x₂ : Lp E 2 μ) θ‖)
  have hnrm_norm : ‖nrm‖ = ‖x₁ - x₂‖ := by
    rw [Lp.norm_def, Lp.norm_def, eLpNorm_congr_ae hnrm_mem.coeFn_toLp,
      eLpNorm_norm _ (Lp.aestronglyMeasurable (x₁ - x₂))]
  have hnrm_sq : (fun θ ↦ ⟪(nrm : Lp ℝ 2 μ) θ, (nrm : Lp ℝ 2 μ) θ⟫_ℝ) =ᵐ[μ]
      fun θ ↦ ‖(x₁ - x₂ : Lp E 2 μ) θ‖ ^ 2 := by
    filter_upwards [hnrm_mem.coeFn_toLp] with θ hθ
    rw [hθ, RCLike.inner_apply, conj_trivial, sq]
  have hint_rhs : Integrable (fun θ ↦ L ^ 2 * ‖(x₁ - x₂ : Lp E 2 μ) θ‖ ^ 2) μ :=
    ((L2.integrable_inner (𝕜 := ℝ) nrm nrm).congr hnrm_sq).const_mul (L ^ 2)
  have hsq_ae : (fun θ ↦ (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2) ≤ᵐ[μ]
      fun θ ↦ L ^ 2 * ‖(x₁ - x₂ : Lp E 2 μ) θ‖ ^ 2 := by
    filter_upwards [hpt] with θ hθ
    have h1 : |f (x₁ θ) θ - f (x₂ θ) θ| ^ 2 ≤ (L * ‖(x₁ - x₂ : Lp E 2 μ) θ‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) (by simpa [Real.norm_eq_abs] using hθ) 2
    simpa [sq_abs, mul_pow] using h1
  have hnorm_sq : ‖x₁ - x₂‖ ^ 2 = ∫ θ, ‖(x₁ - x₂ : Lp E 2 μ) θ‖ ^ 2 ∂μ := by
    rw [← hnrm_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae hnrm_sq
  refine ⟨hmem, ?_⟩
  calc ∫ θ, (f (x₁ θ) θ - f (x₂ θ) θ) ^ 2 ∂μ
      ≤ ∫ θ, L ^ 2 * ‖(x₁ - x₂ : Lp E 2 μ) θ‖ ^ 2 ∂μ :=
        integral_mono_ae hmem.integrable_sq hint_rhs hsq_ae
    _ = L ^ 2 * ‖x₁ - x₂‖ ^ 2 := by rw [integral_const_mul, hnorm_sq]

/-- **`optVal`-level piecewise-constant approximation bound**: under a probability measure `μ`
supported on `[a, b]`, if `f` is `L`-Lipschitz in `u` on `[a, b]` and the pointwise minimizer curve
`xStar : ℝ → E` is `M`-Lipschitz on `[a, b]`, then for any partition `P` with
`maxCellLength P ≤ δ`, the constrained piecewise-constant feasible set is nonempty, `expectedObj`
attains its minimum on `Ω = {x | ∀ᵐ θ ∂μ, x θ ∈ K_pt}`, and
`0 ≤ optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) -`
`optVal (expectedObj μ f) Ω ≤ L * M * δ`. -/
theorem optVal_piecewiseConstSubspace_sub_le_of_lipschitz
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a ≤ b)
    (hsupp : μ (Set.Icc a b)ᶜ = 0) {K_pt : Set E}
    {f : E → ℝ → ℝ} {L M δ : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_lip : ∀ θ ∈ Set.Icc a b, ∀ u v : E, |f u θ - f v θ| ≤ L * ‖u - v‖)
    (hint : ∀ x : Lp E 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ)
    {xStar : ℝ → E} (hxStar_memLp : MemLp xStar 2 μ)
    (hxStar_lip : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, ‖xStar θ₁ - xStar θ₂‖ ≤ M * |θ₁ - θ₂|)
    (hxStar_mem : ∀ θ ∈ Set.Icc a b, xStar θ ∈ K_pt)
    (hxStar_min : ∀ θ ∈ Set.Icc a b, ∀ u ∈ K_pt, f (xStar θ) θ ≤ f u θ)
    {n : ℕ} (P : IntervalPartition a b n) (hδ : maxCellLength P ≤ δ) :
    let Ω : Set (Lp E 2 μ) := {x | ∀ᵐ θ ∂μ, x θ ∈ K_pt}
    (truncConstraint Ω (piecewiseConstSubspace μ P E)).Nonempty ∧
      BddBelow (expectedObj μ f '' Ω) ∧
      (optSet (expectedObj μ f) Ω).Nonempty ∧
      0 ≤ optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) -
        optVal (expectedObj μ f) Ω ∧
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) -
        optVal (expectedObj μ f) Ω ≤ L * M * δ := by
  intro Ω
  let xPC : ℝ → E := fun θ ↦
    ((Set.Icc a b)ᶜ).indicator (fun _ ↦ xStar a) θ +
      ∑ i : Fin (n + 1), (cell P i).indicator (fun _ ↦ xStar (boundaryPt P i.castSucc)) θ
  have hxPC_meas : StronglyMeasurable xPC :=
    (stronglyMeasurable_const.indicator measurableSet_Icc.compl).add
      (Finset.stronglyMeasurable_fun_sum Finset.univ fun i _ ↦
        stronglyMeasurable_const.indicator (measurableSet_cell P i))
  let B : ℝ := ‖xStar a‖ + ∑ i : Fin (n + 1), ‖xStar (boundaryPt P i.castSucc)‖
  have hxPC_memLp : MemLp xPC 2 μ :=
    MemLp.of_bound hxPC_meas.aestronglyMeasurable B (Eventually.of_forall fun θ ↦
      (norm_add_le _ _).trans (add_le_add (norm_indicator_le_norm_self _ _)
        ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦
          norm_indicator_le_norm_self _ _))))
  let xPC_lp : Lp E 2 μ := hxPC_memLp.toLp xPC
  have hxPC_cell : ∀ {i : Fin (n + 1)} {θ : ℝ}, θ ∈ cell P i →
      xPC θ = xStar (boundaryPt P i.castSucc) := by
    intro i θ hθ
    have h1 : ((Set.Icc a b)ᶜ).indicator (fun _ ↦ xStar a) θ = 0 :=
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (cell_subset_Icc P hab i hθ)) _
    have h2 : ∑ j : Fin (n + 1), (cell P j).indicator
        (fun _ ↦ xStar (boundaryPt P j.castSucc)) θ = xStar (boundaryPt P i.castSucc) := by
      rw [Finset.sum_eq_single i]
      · simp [Set.indicator_of_mem hθ]
      · intro j _ hji
        simp [Set.indicator_of_notMem
          (fun hj ↦ Set.disjoint_left.mp (pairwise_disjoint_cell P hab hji) hj hθ)]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    simp only [xPC, h1, h2, zero_add]
  have hxPC_mem_K : ∀ θ, xPC θ ∈ K_pt := by
    intro θ; by_cases hθ : θ ∈ Set.Icc a b
    · obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cell_eq_Icc P hab).symm ▸ hθ)
      rw [hxPC_cell hi]; exact hxStar_mem _ (boundaryPt_mem_Icc P hab i.castSucc)
    · have h2 : ∑ j : Fin (n + 1), (cell P j).indicator
          (fun _ ↦ xStar (boundaryPt P j.castSucc)) θ = 0 :=
        Finset.sum_eq_zero fun j _ ↦
          Set.indicator_of_notMem (fun hj ↦ hθ (cell_subset_Icc P hab j hj)) _
      simp only [xPC, Set.indicator_of_mem (Set.mem_compl hθ), h2, add_zero]
      exact hxStar_mem a ⟨le_rfl, hab⟩
  have hxPC_lp_Ω : xPC_lp ∈ Ω := by
    filter_upwards [hxPC_memLp.coeFn_toLp] with θ hθ; rw [hθ]; exact hxPC_mem_K θ
  have hxPC_lp_V : xPC_lp ∈ piecewiseConstSubspace μ P E := fun i ↦ by
    refine ⟨xStar (boundaryPt P i.castSucc), ?_⟩
    filter_upwards [ae_restrict_of_ae hxPC_memLp.coeFn_toLp, ae_restrict_mem measurableSet_Ioo]
      with θ hθ hIoo
    rw [hθ, hxPC_cell (Ioo_subset_cell P i hIoo)]
  have hne_trunc : (truncConstraint Ω (piecewiseConstSubspace μ P E)).Nonempty :=
    ⟨xPC_lp, mem_truncConstraint_iff.mpr ⟨hxPC_lp_Ω, hxPC_lp_V⟩⟩
  have hIcc_ae : ∀ᵐ θ ∂μ, θ ∈ Set.Icc a b := ae_iff.mpr hsupp
  let xStar_lp : Lp E 2 μ := hxStar_memLp.toLp xStar
  have hxStar_lp_Ω : xStar_lp ∈ Ω := by
    filter_upwards [hxStar_memLp.coeFn_toLp, hIcc_ae] with θ hθ hIcc
    rw [hθ]; exact hxStar_mem θ hIcc
  have hxStar_opt := mem_optSet_expectedObj_of_ae_min hxStar_lp_Ω (fun y _ ↦ hint y) fun y hy ↦ by
    filter_upwards [hxStar_memLp.coeFn_toLp, hIcc_ae, hy] with θ hθ hIcc hyθ
    rw [hθ]; exact hxStar_min θ hIcc (y θ) hyθ
  have hbdd : BddBelow (expectedObj μ f '' Ω) := hxStar_opt.1
  have hopt_le : optVal (expectedObj μ f) Ω ≤
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) :=
    le_csInf ⟨expectedObj μ f xPC_lp, mem_image_of_mem _
      (mem_truncConstraint_iff.mpr ⟨hxPC_lp_Ω, hxPC_lp_V⟩)⟩
      (forall_mem_image.mpr fun _ hz ↦ optVal_le_of_mem hbdd (mem_truncConstraint_iff.mp hz).1)
  have htrunc_le :
      optVal (expectedObj μ f) (truncConstraint Ω (piecewiseConstSubspace μ P E)) ≤
        expectedObj μ f xPC_lp :=
    optVal_le_of_mem (hbdd.mono (image_mono fun _ hx ↦ (mem_truncConstraint_iff.mp hx).1))
      (mem_truncConstraint_iff.mpr ⟨hxPC_lp_Ω, hxPC_lp_V⟩)
  have hgap_ae : ∀ᵐ θ ∂μ, f (xPC_lp θ) θ - f (xStar_lp θ) θ ≤ L * M * δ := by
    filter_upwards [hxPC_memLp.coeFn_toLp, hxStar_memLp.coeFn_toLp, hIcc_ae]
      with θ hθ1 hθ2 hIcc
    rw [hθ1, hθ2]
    obtain ⟨i, hi⟩ := mem_iUnion.mp ((iUnion_cell_eq_Icc P hab).symm ▸ hIcc)
    rw [hxPC_cell hi]
    have hbd := cell_subset_Icc_boundary P i hi
    have habs : |boundaryPt P i.castSucc - θ| ≤ δ := by
      have hlen : |boundaryPt P i.castSucc - θ| ≤ cellLength P i := by
        rw [cellLength_def, abs_le]; constructor <;> linarith [hbd.1, hbd.2]
      exact hlen.trans ((cellLength_le_maxCellLength P i).trans hδ)
    have hnorm : ‖xStar (boundaryPt P i.castSucc) - xStar θ‖ ≤ M * δ :=
      (hxStar_lip _ (boundaryPt_mem_Icc P hab i.castSucc) θ hIcc).trans
        (mul_le_mul_of_nonneg_left habs hM)
    exact ((le_abs_self _).trans (hf_lip θ hIcc (xStar (boundaryPt P i.castSucc))
      (xStar θ))).trans ((mul_le_mul_of_nonneg_left hnorm hL).trans_eq (by ring))
  have hgap_int : expectedObj μ f xPC_lp - expectedObj μ f xStar_lp ≤ L * M * δ := by
    rw [expectedObj_def, expectedObj_def, ← integral_sub (hint xPC_lp) (hint xStar_lp)]
    simpa [integral_const] using integral_mono_ae ((hint xPC_lp).sub (hint xStar_lp))
      (integrable_const (L * M * δ)) hgap_ae
  refine ⟨hne_trunc, hbdd, ⟨xStar_lp, hxStar_opt.2⟩, sub_nonneg.mpr hopt_le, ?_⟩
  linarith [hxStar_opt.2.2]

end OptValApproximation

section OverallPiecewiseConvergence

/-- Partition sequence obtained by iteratively inserting breakpoints `θ' i ∈ [a, b]` into an
initial partition `P₀`. -/
@[expose] def insertBreakpointChain {a b : ℝ} {n₀ : ℕ} (P₀ : IntervalPartition a b n₀)
    (θ' : ℕ → ℝ) (hθ' : ∀ i, θ' i ∈ Set.Icc a b) :
    ∀ i : ℕ, IntervalPartition a b (n₀ + i)
  | 0 => P₀
  | i + 1 => insertBreakpoint (insertBreakpointChain P₀ θ' hθ' i) (θ' i) (hθ' i)

/-- Unfolding lemma for `insertBreakpointChain` at `0`. -/
@[simp]
theorem insertBreakpointChain_zero {a b : ℝ} {n₀ : ℕ} (P₀ : IntervalPartition a b n₀)
    (θ' : ℕ → ℝ) (hθ' : ∀ i, θ' i ∈ Set.Icc a b) :
    insertBreakpointChain P₀ θ' hθ' 0 = P₀ := rfl

/-- Unfolding lemma for `insertBreakpointChain` at `i + 1`. -/
@[simp]
theorem insertBreakpointChain_succ {a b : ℝ} {n₀ : ℕ} (P₀ : IntervalPartition a b n₀)
    (θ' : ℕ → ℝ) (hθ' : ∀ i, θ' i ∈ Set.Icc a b) (i : ℕ) :
    insertBreakpointChain P₀ θ' hθ' (i + 1) =
      insertBreakpoint (insertBreakpointChain P₀ θ' hθ' i) (θ' i) (hθ' i) := rfl

/-- Each step of `insertBreakpointChain` produces a finer partition whenever `a ≤ b`. -/
theorem isFiner_insertBreakpointChain {a b : ℝ} {n₀ : ℕ} (P₀ : IntervalPartition a b n₀)
    (hab : a ≤ b) (θ' : ℕ → ℝ) (hθ' : ∀ i, θ' i ∈ Set.Icc a b) (i : ℕ) :
    IsFiner (insertBreakpointChain P₀ θ' hθ' (i + 1))
      (insertBreakpointChain P₀ θ' hθ' i) :=
  isFiner_insertBreakpoint _ hab (θ' i) (hθ' i)

/-- Any chain of partitions refined at every step induces a monotone sequence of piecewise-constant
`L²(μ)` subspaces. -/
theorem monotone_piecewiseConstSubspace_of_isFiner {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (μ : Measure ℝ) {a b : ℝ} {numPts : ℕ → ℕ}
    (P : ∀ i, IntervalPartition a b (numPts i)) (hfiner : ∀ i, IsFiner (P (i + 1)) (P i)) :
    Monotone (fun i ↦ piecewiseConstSubspace μ (P i) E) :=
  monotone_nat_of_le_succ fun i ↦ piecewiseConstSubspace_mono μ (hfiner i)

/-- **Deterministic overall piecewise-constant RSG convergence** with a fixed partition `P i` per
outer loop: when the truncation gap at outer loop `iStar` satisfies `≤ ε₁ ≤ ε` and
`t iStar ≥ α ^ 2 * G ^ 2 / ρ ^ 2`, outer loop `iStar + 1` achieves `F x - optVal F Ω ≤ 2 * ε + ε₁`
and `≤ 3 * ε`. -/
theorem pc_overall_conv_fixed_inner_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure ℝ} {a b : ℝ} {numPts : ℕ → ℕ}
    (P : ∀ i, IntervalPartition a b (numPts i)) (hfiner : ∀ i, IsFiner (P (i + 1)) (P i))
    {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)).Nonempty)
    {F : Lp E 2 μ → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ i, (optSet F (truncConstraint Ω (piecewiseConstSubspace μ (P i) E))).Nonempty)
    {α ε₀ G ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    {gSel : ℕ → Lp E 2 μ → Lp E 2 μ} {x₀ : Lp E 2 μ} {t : ℕ → ℕ}
    (hx₀ : x₀ ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) E))
    (hg_sub : ∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) E),
      gSel i x ∈ subdiffOn F (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)) x)
    (hg_norm : ∀ i, ∀ x ∈ truncConstraint Ω (piecewiseConstSubspace μ (P i) E), ‖gSel i x‖ ≤ G)
    (iStar : ℕ)
    (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) ε)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) -
      optVal F Ω ≤ ε₁) (hε₁ : ε₁ ≤ ε) :
    let innerLoop := fun i xPrev ↦
      detRsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)) (hneV i)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G (gSel i) xPrev
        (t i) (rsgStages ε₀ α ε)
    F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 2 * ε + ε₁ ∧
      F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 3 * ε :=
  mainresult_fixed_inner_det hclosed hconvΩ (fun i ↦ piecewiseConstSubspace μ (P i) E)
    (monotone_piecewiseConstSubspace_of_isFiner μ P hfiner) hneV hF_cont hF_conv hbdd hoptV hα
    hε₀ hG hε hρ hbound hx₀ hg_sub hg_norm iStar hρ_le ht hε₁_le hε₁

/-- **Combined deterministic overall piecewise-constant RSG convergence** for Lipschitz expected
objectives: once `L * M * maxCellLength (P iStar) ≤ ε`, outer loop `iStar + 1` achieves
`expectedObj μ f x - optVal (expectedObj μ f) Ω ≤ 2 * ε + L * M * maxCellLength (P iStar) ≤ 3 * ε`.
-/
theorem pc_overall_conv_expectedObj_of_maxCellLength {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {a b : ℝ} (hab : a ≤ b) (hsupp : μ (Set.Icc a b)ᶜ = 0)
    {numPts : ℕ → ℕ} (P : ∀ i, IntervalPartition a b (numPts i))
    (hfiner : ∀ i, IsFiner (P (i + 1)) (P i))
    {K_pt : Set E} (hK_closed : IsClosed K_pt) (hK_conv : Convex ℝ K_pt)
    {f : E → ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hf_lip : ∀ θ ∈ Set.Icc a b, ∀ u v : E, |f u θ - f v θ| ≤ L * ‖u - v‖)
    (hconv : ∀ᵐ θ ∂μ, ConvexOn ℝ univ (fun u ↦ f u θ))
    (hint : ∀ x : Lp E 2 μ, Integrable (fun θ ↦ f (x θ) θ) μ)
    {xStar : ℝ → E} (hxStar_memLp : MemLp xStar 2 μ)
    (hxStar_lip : ∀ θ₁ ∈ Set.Icc a b, ∀ θ₂ ∈ Set.Icc a b, ‖xStar θ₁ - xStar θ₂‖ ≤ M * |θ₁ - θ₂|)
    (hxStar_mem : ∀ θ ∈ Set.Icc a b, xStar θ ∈ K_pt)
    (hxStar_min : ∀ θ ∈ Set.Icc a b, ∀ u ∈ K_pt, f (xStar θ) θ ≤ f u θ)
    (hoptV : ∀ i, (optSet (expectedObj μ f) (truncConstraint
      {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} (piecewiseConstSubspace μ (P i) E))).Nonempty)
    {α ε₀ G ε ρ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hbound : ∀ x ∈ ({x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt}),
      expectedObj μ f x - optVal (expectedObj μ f) {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} ≤ ε₀)
    {gSel : ℕ → Lp E 2 μ → Lp E 2 μ} {x₀ : Lp E 2 μ} {t : ℕ → ℕ}
    (hx₀ : x₀ ∈ truncConstraint {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt}
      (piecewiseConstSubspace μ (P 0) E))
    (hg_sub : ∀ i, ∀ x ∈ truncConstraint {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt}
      (piecewiseConstSubspace μ (P i) E),
      gSel i x ∈ subdiffOn (expectedObj μ f) (truncConstraint
        {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} (piecewiseConstSubspace μ (P i) E)) x)
    (hg_norm : ∀ i, ∀ x ∈ truncConstraint {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt}
      (piecewiseConstSubspace μ (P i) E), ‖gSel i x‖ ≤ G)
    (iStar : ℕ)
    (hρ_le : ρ ≤ rhoEps (expectedObj μ f) (truncConstraint
      {x : Lp E 2 μ | ∀ᵐ θ ∂μ, x θ ∈ K_pt} (piecewiseConstSubspace μ (P iStar) E)) ε)
    (ht : α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t iStar : ℝ))
    (hcell : L * M * maxCellLength (P iStar) ≤ ε) :
    let Ω : Set (Lp E 2 μ) := {x | ∀ᵐ θ ∂μ, x θ ∈ K_pt}
    let hclosed := isClosed_aeMem_lp μ hK_closed
    let hconvΩ := convex_aeMem_lp μ hK_conv
    let hneV := fun i ↦ (optVal_piecewiseConstSubspace_sub_le_of_lipschitz μ hab hsupp hL hM
      hf_lip hint hxStar_memLp hxStar_lip hxStar_mem hxStar_min (P i) le_rfl).1
    let innerLoop := fun i xPrev ↦
      detRsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)) (hneV i)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G (gSel i) xPrev
        (t i) (rsgStages ε₀ α ε)
    expectedObj μ f (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal (expectedObj μ f) Ω ≤
        2 * ε + L * M * maxCellLength (P iStar) ∧
      expectedObj μ f (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal (expectedObj μ f) Ω ≤
        3 * ε := by
  intro Ω hclosed hconvΩ hneV innerLoop
  have hbridge := optVal_piecewiseConstSubspace_sub_le_of_lipschitz μ hab hsupp hL hM hf_lip hint
    hxStar_memLp hxStar_lip hxStar_mem hxStar_min (P iStar) le_rfl
  have hlip := isL2Lipschitz_of_lipOn_Icc μ hsupp hL hf_lip hint
  exact pc_overall_conv_fixed_inner_det P hfiner hclosed hconvΩ hneV
    (continuous_expectedObj_of_isL2Lipschitz hlip hint) (convexOn_univ_expectedObj hconv hint)
    hbridge.2.1 hoptV hα hε₀ hG hε hρ hbound hx₀ hg_sub hg_norm iStar hρ_le ht hbridge.2.2.2.2
    hcell

/-- **Deterministic overall piecewise-constant RSG convergence with varying partitions per inner
stage**: when inner loop `i` sweeps monotonically over `k ↦ P (i * K + k)` with
`t iStar ≥ 4 * α ^ 2 * G ^ 2 / ρ ^ 2`, outer loop `iStar + 1` achieves
`F x - optVal F Ω ≤ 2 * ε + ε₁` and `≤ 3 * ε`. -/
theorem pc_overall_conv_varying_inner_det {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : Measure ℝ} {a b : ℝ} {numPts : ℕ → ℕ}
    (P : ∀ m, IntervalPartition a b (numPts m)) (hfiner : ∀ m, IsFiner (P (m + 1)) (P m))
    {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (hneV : ∀ m, (truncConstraint Ω (piecewiseConstSubspace μ (P m) E)).Nonempty)
    {F : Lp E 2 μ → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ m, (optSet F (truncConstraint Ω (piecewiseConstSubspace μ (P m) E))).Nonempty)
    {α ε₀ G ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hG : 0 < G) (hε : 0 < ε) (hρ : 0 < ρ)
    (hε₁ : ε₁ ≤ ε) (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    {gSel : ℕ → ℕ → Lp E 2 μ → Lp E 2 μ} {x₀ : Lp E 2 μ} {t : ℕ → ℕ}
    (hx₀ : x₀ ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) E))
    (hg_sub : ∀ i k, ∀ x ∈ truncConstraint Ω
      (piecewiseConstSubspace μ (P (i * rsgStages ε₀ α ε + k)) E),
      gSel i k x ∈ subdiffOn F (truncConstraint Ω
        (piecewiseConstSubspace μ (P (i * rsgStages ε₀ α ε + k)) E)) x)
    (hg_norm : ∀ i k, ∀ x ∈ truncConstraint Ω
      (piecewiseConstSubspace μ (P (i * rsgStages ε₀ α ε + k)) E), ‖gSel i k x‖ ≤ G)
    (iStar : ℕ)
    (hρ_le : ∀ k < rsgStages ε₀ α ε, ρ ≤ rhoEps F (truncConstraint Ω
      (piecewiseConstSubspace μ (P (iStar * rsgStages ε₀ α ε + k)) E)) ε)
    (ht : 4 * α ^ 2 * G ^ 2 / ρ ^ 2 ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω
      (piecewiseConstSubspace μ (P (iStar * rsgStages ε₀ α ε)) E)) - optVal F Ω ≤ ε₁) :
    let K := rsgStages ε₀ α ε
    let innerLoop := fun i xPrev ↦
      detRsgSeqLoop (fun k ↦ truncConstraint Ω (piecewiseConstSubspace μ (P (i * K + k)) E))
        (fun k ↦ hneV (i * K + k)) (fun _ ↦ isComplete_truncConstraint hclosed)
        (fun _ ↦ convex_truncConstraint hconvΩ) α ε₀ G (gSel i) xPrev (t i) K
    F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 2 * ε + ε₁ ∧
      F (outerRsgLoop innerLoop x₀ (iStar + 1)) - optVal F Ω ≤ 3 * ε :=
  mainresult_varying_inner hclosed hconvΩ (fun m ↦ piecewiseConstSubspace μ (P m) E)
    (monotone_piecewiseConstSubspace_of_isFiner μ P hfiner) hneV hF_cont hF_conv hbdd hoptV hα
    hε₀ hG hε hρ hε₁ hbound hx₀ hg_sub hg_norm iStar hρ_le ht hε₁_le

/-- **Repaired stochastic overall piecewise-constant RSG convergence** with fixed partition `P i`
per outer loop and `t iStar ≥ 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε)`. -/
theorem pc_overall_conv_fixed_inner_stoch_repaired {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {ΩProb : Type*} {mΩ : MeasurableSpace ΩProb}
    {PProb : Measure ΩProb} [IsProbabilityMeasure PProb] (ℱ : ℕ → ℕ → Filtration ℕ mΩ)
    {μ : Measure ℝ} {a b : ℝ} {numPts : ℕ → ℕ} (P : ∀ i, IntervalPartition a b (numPts i))
    (hfiner : ∀ i, IsFiner (P (i + 1)) (P i))
    {Ω : Set (Lp E 2 μ)} (hclosed : IsClosed Ω) (hconvΩ : Convex ℝ Ω)
    (hneV : ∀ i, (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)).Nonempty)
    {F : Lp E 2 μ → ℝ} (hF_cont : Continuous F) (hF_conv : ConvexOn ℝ univ F)
    (hbdd : BddBelow (F '' Ω))
    (hoptV : ∀ i, (optSet F (truncConstraint Ω (piecewiseConstSubspace μ (P i) E))).Nonempty)
    {α ε₀ G Vnoise ε ρ ε₁ : ℝ} (hα : 1 < α) (hε₀ : 0 < ε₀) (hGV : 0 < G ^ 2 + Vnoise ^ 2)
    (hε : 0 < ε) (hρ : 0 < ρ) (hbound : ∀ x ∈ Ω, F x - optVal F Ω ≤ ε₀)
    (gEst : ℕ → ℕ → ℕ → Lp E 2 μ → ΩProb → Lp E 2 μ) (x₀ : ΩProb → Lp E 2 μ) (t : ℕ → ℕ)
    (hx₀_mem : ∀ ω, x₀ ω ∈ truncConstraint Ω (piecewiseConstSubspace μ (P 0) E))
    (hx₀_meas : StronglyMeasurable[ℱ 0 0 0] x₀)
    (hℱ_inner : ∀ i, ∀ k < rsgStages ε₀ α ε, ℱ i k (t i) ≤ ℱ i (k + 1) 0)
    (hℱ_outer : ∀ i, ℱ i (rsgStages ε₀ α ε) 0 ≤ ℱ (i + 1) 0 0) (iStar : ℕ)
    (hg_meas : ∀ i ≤ iStar, ∀ k < rsgStages ε₀ α ε, ∀ s < t i, StronglyMeasurable[ℱ i k (s + 1)]
      (fun ω ↦ gEst i k s (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ (P i) E))
        (hneV i) (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst i k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)) (hneV i)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst i) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω
            (piecewiseConstSubspace μ (P j) E)) (hneV j) (isComplete_truncConstraint hclosed)
            (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst j) xPrev (t j)
            (rsgStages ε₀ α ε)) x₀ i) (t i) k) s ω) ω))
    (hg_L2 : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar, MemLp
      (fun ω ↦ gEst iStar k s (sgTrajectory
        (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω
            (piecewiseConstSubspace μ (P j) E)) (hneV j) (isComplete_truncConstraint hclosed)
            (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst j) xPrev (t j)
            (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω) ω) 2 PProb)
    (hg_sub : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar, ∀ᵐ ω ∂PProb,
      PProb[fun ω' ↦ gEst iStar k s (sgTrajectory
        (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω
            (piecewiseConstSubspace μ (P j) E)) (hneV j) (isComplete_truncConstraint hclosed)
            (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst j) xPrev (t j)
            (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω') ω' | ℱ iStar k s] ω ∈
        subdiffOn F (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E))
          (sgTrajectory (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
            (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
            (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
            (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
              (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
              (gEst iStar) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω
                (piecewiseConstSubspace μ (P j) E)) (hneV j) (isComplete_truncConstraint hclosed)
                (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst j) xPrev (t j)
                (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω))
    (hg_mom : ∀ k < rsgStages ε₀ α ε, ∀ s < t iStar,
      PProb[fun ω' ↦ ‖gEst iStar k s (sgTrajectory
        (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ)
        (rsgStepSize ε₀ α G Vnoise k) (gEst iStar k)
        (rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) (hneV iStar)
          (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
          (gEst iStar) (outerRsgLoop (fun j xPrev ↦ rsgFixedLoop (truncConstraint Ω
            (piecewiseConstSubspace μ (P j) E)) (hneV j) (isComplete_truncConstraint hclosed)
            (convex_truncConstraint hconvΩ) α ε₀ G Vnoise (gEst j) xPrev (t j)
            (rsgStages ε₀ α ε)) x₀ iStar) (t iStar) k) s ω') ω'‖ ^ 2 | ℱ iStar k s] ≤ᵐ[PProb]
        fun _ ↦ G ^ 2 + Vnoise ^ 2)
    (hρ_le : ρ ≤ rhoEps F (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) ε)
    (ht : 2 * α ^ 2 * ε₀ * (G ^ 2 + Vnoise ^ 2) / (ρ ^ 2 * ε) ≤ (t iStar : ℝ))
    (hε₁_le : optVal F (truncConstraint Ω (piecewiseConstSubspace μ (P iStar) E)) -
      optVal F Ω ≤ ε₁) (hε₁ : ε₁ ≤ ε) :
    let innerLoop := fun i xPrev ↦
      rsgFixedLoop (truncConstraint Ω (piecewiseConstSubspace μ (P i) E)) (hneV i)
        (isComplete_truncConstraint hclosed) (convex_truncConstraint hconvΩ) α ε₀ G Vnoise
        (gEst i) xPrev (t i) (rsgStages ε₀ α ε)
    ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) ∂PProb ≤ 2 * ε + ε₁ ∧
      ∫ ω, (F (outerRsgLoop innerLoop x₀ (iStar + 1) ω) - optVal F Ω) ∂PProb ≤ 3 * ε :=
  mainresult_fixed_inner_stoch_repaired ℱ hclosed hconvΩ
    (fun i ↦ piecewiseConstSubspace μ (P i) E)
    (monotone_piecewiseConstSubspace_of_isFiner μ P hfiner) hneV hF_cont hF_conv hbdd hoptV hα
    hε₀ hGV hε hρ hbound gEst x₀ t hx₀_mem hx₀_meas hℱ_inner hℱ_outer iStar hg_meas hg_L2
    hg_sub hg_mom hρ_le ht hε₁_le hε₁

end OverallPiecewiseConvergence

end Papers.arxiv_2207_02078

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2205_01093.IntegralSubdiff

import PaperLib.Analysis.BoundedVariation.Polygonal.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.Lp.Subtype

/-!
# Penalty Reduction, Dual Isomorphism, and Terminal Penalty Gradient

Formalization of Section 3 (`Remark 1`, `Remark 2`, eqs. `\label{3.1}`) and Section 4
(`Formula 16'`, `Theorem 3`, eq. `\label{17}`) of A. V. Fominyh, *The Subdifferential Descent
Method in a Nonsmooth Variational Problem* (`arXiv:2205.01093`):

1. **Density of $C_n[0, T]$ and $P_n[0, T]$ and dual representation (`Remark 1`, lines 265–271)**:
   piecewise linear approximation shows $C_n[0, T]$ and $P_n[0, T]$ are dense in $L_2^n[0, T]$ and
   $C_n[0, T] \times P_n[0, T]$ is dense in $L_2^{2n}[0, T]$, uniquely extending every
   $L_2$-bounded linear functional on $C_n[0, T] \times P_n[0, T]$ to $L_2^{2n}[0, T]$.
2. **Penalty functionals and boundary-condition reductions (`Remark 2`, eqs. `\label{3.1}`,
lines 241–275)**: `psiPenalty`, `phiPenalty`, `reducedPenaltyFunctional`,
   `decoupledPenaltyFunctional`, exact agreement with `bolzaFunctional` on feasible trajectories,
   and the free-endpoint and derivative-independent reductions.
3. **Terminal penalty Gateaux gradient (line 284)**: `gradPsi`, `hasDirDerivRight_psiPenalty`,
   and `isFuncSubdiffAt_psiPenalty`.

## Main declarations

* `Papers.arxiv_2205_01093.dense_piecewiseC1_in_L2Single`,
  `Papers.arxiv_2205_01093.dense_piecewiseContinuous_in_L2Single`,
  `Papers.arxiv_2205_01093.dense_product_in_L2Space`,
  `Papers.arxiv_2205_01093.remark_one_dual_extension`.
* `Papers.arxiv_2205_01093.psiPenalty`, `Papers.arxiv_2205_01093.phiPenalty`,
  `Papers.arxiv_2205_01093.reducedPenaltyFunctional`,
  `Papers.arxiv_2205_01093.decoupledPenaltyFunctional`,
  `Papers.arxiv_2205_01093.freeEndpointPenaltyFunctional`,
  `Papers.arxiv_2205_01093.decoupledPenaltyFunctional_eq_bolza_of_feasible`,
  `Papers.arxiv_2205_01093.min_bolzaNoDeriv_unconstrained_of_boundary`,
  `Papers.arxiv_2205_01093.min_bolzaNoDeriv_unconstrained_of_initial`,
  `Papers.arxiv_2205_01093.remark_two_free_endpoint`.
* `Papers.arxiv_2205_01093.gradPsi`, `Papers.arxiv_2205_01093.memLp_gradPsi`,
  `Papers.arxiv_2205_01093.hasDirDerivRight_psiPenalty`,
  `Papers.arxiv_2205_01093.isFuncSubdiffAt_psiPenalty`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 3, eqs. `\label{3.1}`, `Remark 1`, `Remark 2` (lines 241–275):
    `psiPenalty`, `phiPenalty`, `reducedPenaltyFunctional`, `decoupledPenaltyFunctional`,
    `freeEndpointPenaltyFunctional`, `dense_piecewiseC1_in_L2Single`,
    `dense_piecewiseContinuous_in_L2Single`, `dense_product_in_L2Space`,
    `remark_one_dual_extension`, `decoupledPenaltyFunctional_eq_bolza_of_feasible`,
    `min_bolzaNoDeriv_unconstrained_of_boundary`, `min_bolzaNoDeriv_unconstrained_of_initial`,
    `remark_two_free_endpoint`.
  - Section 4, terminal penalty gradient (line 284):
    `gradPsi`, `memLp_gradPsi`, `hasDirDerivRight_psiPenalty`, `isFuncSubdiffAt_psiPenalty`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace Pointwise

namespace Papers.arxiv_2205_01093

/-! ### `Remark 1`: Density of $C_n[0, T]$ and $P_n[0, T]$ and dual representation -/

private lemma isPiecewiseC1On_piecewiseLinear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (P : IntervalSubdivision 0 T) (γ : ℝ → E) :
    TauCeti.IsPiecewiseC1On (P.piecewiseLinear γ) 0 T := by
  let p : Finset ℝ := (Finset.univ.image P.pts).filter (· ∈ Set.Ioo 0 T)
  refine TauCeti.IsPiecewiseC1On.of_breakpoints ?_ p ?_ fun c d hcd hdisj ↦ ?_
  · rw [Set.uIcc_of_le P.hab]
    exact P.continuousOn_piecewiseLinear γ
  · intro x hx
    rw [min_eq_left P.hab, max_eq_right P.hab]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
  · rcases lt_trichotomy c d with hcd_lt | rfl | hcd_lt
    · rw [Set.uIcc_of_le P.hab] at hcd
      let m : ℝ := (c + d) / 2
      have hm_Ioo : m ∈ Set.Ioo c d := ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hc0 : 0 ≤ c := (hcd ⟨le_rfl, hcd_lt.le⟩).1
      have hdT : d ≤ T := (hcd ⟨hcd_lt.le, le_rfl⟩).2
      have hm_Icc : m ∈ Set.Icc 0 T := hcd (Set.Ioo_subset_Icc_self hm_Ioo)
      obtain ⟨i, hi⟩ := P.exists_mem_Icc hm_Icc
      have hnot_in : ∀ j : Fin (P.n + 1), P.pts j ∉ Set.Ioo c d := by
        intro j hmem
        apply Set.disjoint_left.mp hdisj _ hmem
        refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨?_, ?_⟩)
        · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
        · exact ⟨hc0.trans_lt hmem.1, hmem.2.trans_le hdT⟩
      have hc_ge : P.pts i.castSucc ≤ c := by
        by_contra hlt
        rw [not_le] at hlt
        exact hnot_in i.castSucc ⟨hlt, lt_of_le_of_lt hi.1 hm_Ioo.2⟩
      have hd_le : d ≤ P.pts i.succ := by
        by_contra hlt
        rw [not_le] at hlt
        exact hnot_in i.succ ⟨lt_of_lt_of_le hm_Ioo.1 hi.2, hlt⟩
      have hsub_cell : Set.Icc c d ⊆ Set.Icc (P.pts i.castSucc) (P.pts i.succ) := fun s hs ↦
        ⟨hc_ge.trans hs.1, hs.2.trans hd_le⟩
      have hcd_eq : Set.EqOn
          (fun s ↦ ((s - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
            (γ (P.pts i.succ) - γ (P.pts i.castSucc)) + γ (P.pts i.castSucc))
          (P.piecewiseLinear γ) (Set.Icc c d) := fun s hs ↦ by
        rw [P.piecewiseLinear_eq_lineMap γ i (hsub_cell hs)]
        exact (AffineMap.lineMap_apply_module' (γ (P.pts i.castSucc)) (γ (P.pts i.succ))
          ((s - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc))).symm
      have hcontDiff : ContDiff ℝ 1
          (fun s : ℝ ↦ ((s - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) •
            (γ (P.pts i.succ) - γ (P.pts i.castSucc)) + γ (P.pts i.castSucc)) := by
        have hlin : ContDiff ℝ 1
            (fun s : ℝ ↦ (s - P.pts i.castSucc) / (P.pts i.succ - P.pts i.castSucc)) :=
          (contDiff_id.sub contDiff_const).div_const _
        have hsmul : ContDiff ℝ 1
            (fun s : ℝ ↦ s • (γ (P.pts i.succ) - γ (P.pts i.castSucc))) :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight
            (γ (P.pts i.succ) - γ (P.pts i.castSucc))).contDiff.of_le le_top
        exact (hsmul.comp hlin).add contDiff_const
      exact hcontDiff.contDiffOn.congr fun s hs ↦ (hcd_eq hs).symm
    · rw [Set.Icc_self]
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact contDiffWithinAt_singleton
    · rw [Set.Icc_eq_empty (not_le.mpr hcd_lt)]
      exact fun _ hx ↦ False.elim hx

/-- **`Remark 1` (density of $C_n[0, T]$ in $L_2^n[0, T]$, lines 267–269)**: for $T > 0$, the
continuous piecewise-$C^1$ trajectories $C_n[0, T]$ form a dense subset of $L_2^n[0, T]$. -/
theorem dense_piecewiseC1_in_L2Single {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Dense {V : L2Single n T |
      ∃ (x : ℝ → Eucl n) (hx : TauCeti.IsPiecewiseC1On x 0 T),
        V = ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).memLp 2).toLp x} := by
  rw [Metric.dense_iff]
  intro V ε hε
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hdense_cont :
      DenseRange (BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ :
        BoundedContinuousFunction ℝ (Eucl n) →L[ℝ] L2Single n T) :=
    BoundedContinuousFunction.toLp_denseRange (Eucl n) (intervalMeasure T) ℝ (by norm_num)
  obtain ⟨g, hg_dist⟩ := Metric.denseRange_iff.mp hdense_cont V (ε / 2) (half_pos hε)
  have hg_unif : UniformContinuousOn g (Set.Icc 0 T) :=
    isCompact_Icc.uniformContinuousOn_of_continuous g.continuous.continuousOn
  let denom : ℝ := Real.sqrt T + 1
  have hdenom_pos : 0 < denom := by positivity
  let η : ℝ := (ε / 2) / denom
  have hη_pos : 0 < η := div_pos (half_pos hε) hdenom_pos
  obtain ⟨δ, hδ_pos, hδ_spec⟩ := Metric.uniformContinuousOn_iff.mp hg_unif η hη_pos
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  let P : IntervalSubdivision 0 T := IntervalSubdivision.uniform hT.le (N + 1) (Nat.succ_pos N)
  let x : ℝ → Eucl n := P.piecewiseLinear g
  have hx_c1 : TauCeti.IsPiecewiseC1On x 0 T := isPiecewiseC1On_piecewiseLinear P g
  have hx_pc : IsPiecewiseContinuousOn T x := isPiecewiseContinuousOn_of_isPiecewiseC1On hx_c1
  have hx_lp : MemLp x 2 (intervalMeasure T) := hx_pc.memLp 2
  refine ⟨hx_lp.toLp x, ?_, ?_⟩
  · have hmesh_lt : P.mesh < δ := by
      rw [IntervalSubdivision.mesh_uniform, sub_zero, Nat.cast_add, Nat.cast_one,
        div_lt_iff₀ hN1_pos]
      rw [div_lt_iff₀ hδ_pos] at hN
      nlinarith
    have hx_close : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖x t - g t‖ ≤ η := by
      intro t ht
      let i := P.cellIdx t
      have hi : t ∈ Set.Icc (P.pts i.castSucc) (P.pts i.succ) := P.mem_Icc_cellIdx ht
      have hlen : P.pts i.succ - P.pts i.castSucc ≤ P.mesh := IntervalSubdivision.sub_le_mesh P i
      have hd₁ : dist (P.pts i.castSucc) t < δ := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hi.1)]
        linarith [hi.2]
      have hd₂ : dist (P.pts i.succ) t < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hi.2)]
        linarith [hi.1]
      have h_left_ball : g (P.pts i.castSucc) ∈ Metric.closedBall (g t) η := by
        rw [Metric.mem_closedBall]
        exact (hδ_spec (P.pts i.castSucc) (P.pts_mem_Icc i.castSucc) t ht hd₁).le
      have h_right_ball : g (P.pts i.succ) ∈ Metric.closedBall (g t) η := by
        rw [Metric.mem_closedBall]
        exact (hδ_spec (P.pts i.succ) (P.pts_mem_Icc i.succ) t ht hd₂).le
      have hxt : x t ∈ Metric.closedBall (g t) η := by
        dsimp only [x]
        rw [IntervalSubdivision.piecewiseLinear_eq_lineMap P g i hi]
        exact (convex_closedBall (g t) η).lineMap_mem h_left_ball h_right_ball
          (P.subintervalRatio_mem_Icc i hi)
      simpa [dist_eq_norm] using hxt
    have hg_pc : IsPiecewiseContinuousOn T (g : ℝ → Eucl n) :=
      IsPiecewiseContinuousOn.of_continuousOn g.continuous.continuousOn
    have hdiff_sq :
        ‖hx_lp.toLp x - BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g‖ ^ 2 ≤
          (ε / 2) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h_ae1 := hx_lp.coeFn_toLp
      have h_ae2 := BoundedContinuousFunction.coeFn_toLp (p := 2) (μ := intervalMeasure T)
        (𝕜 := ℝ) g
      have h_sub := Lp.coeFn_sub (hx_lp.toLp x)
        (BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g)
      have h_int_eq : (∫ t,
          ⟪(hx_lp.toLp x - BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g) t,
            (hx_lp.toLp x - BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g) t⟫_ℝ
          ∂(intervalMeasure T)) =
          ∫ t in Set.Icc 0 T, ‖x t - g t‖ ^ 2 := by
        rw [← intervalMeasure_def]
        refine integral_congr_ae ?_
        filter_upwards [h_sub, h_ae1, h_ae2] with t hsub h1 h2
        rw [hsub, Pi.sub_apply, real_inner_self_eq_norm_sq, h1, h2]
      rw [h_int_eq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      have h_int_sq : IntervalIntegrable (fun t ↦ ‖x t - g t‖ ^ 2) volume 0 T := by
        rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le]
        have h_mem2 := (hx_pc.sub hg_pc).memLp 2
        have h_int_icc : Integrable (fun t ↦ ‖x t - g t‖ ^ (2 : ℝ≥0∞).toReal) (intervalMeasure T) :=
          h_mem2.integrable_norm_rpow (by norm_num) (by norm_num)
        rw [intervalMeasure_def] at h_int_icc
        simpa using MeasureTheory.IntegrableOn.mono_set h_int_icc Set.Ioc_subset_Icc_self
      calc
        ∫ t in (0 : ℝ)..T, ‖x t - g t‖ ^ 2 ≤ ∫ _ in (0 : ℝ)..T, η ^ 2 :=
          intervalIntegral.integral_mono_on hT.le h_int_sq intervalIntegrable_const
            fun t ht ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_close t ht) 2
        _ = T * η ^ 2 := by simp [intervalIntegral.integral_const]
        _ ≤ (ε / 2) ^ 2 := by
          have hT_le : T ≤ denom ^ 2 := by
            dsimp only [denom]
            nlinarith [Real.sq_sqrt hT.le, Real.sqrt_nonneg T]
          have hη_eq : η * denom = ε / 2 := div_mul_cancel₀ _ hdenom_pos.ne'
          calc
            T * η ^ 2 ≤ denom ^ 2 * η ^ 2 :=
              mul_le_mul_of_nonneg_right hT_le (sq_nonneg _)
            _ = (η * denom) ^ 2 := by ring
            _ = (ε / 2) ^ 2 := by rw [hη_eq]
    have hdiff_le :
        dist (hx_lp.toLp x) (BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g) ≤ ε / 2 := by
      rw [dist_eq_norm]
      nlinarith [norm_nonneg (hx_lp.toLp x -
        BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g), half_pos hε]
    rw [Metric.mem_ball]
    calc
      dist (hx_lp.toLp x) V ≤
          dist (hx_lp.toLp x) (BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g) +
            dist (BoundedContinuousFunction.toLp 2 (intervalMeasure T) ℝ g) V := dist_triangle _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hdiff_le (by rwa [dist_comm])
      _ = ε := add_halves ε
  · exact ⟨x, hx_c1, rfl⟩

/-- **`Remark 1` (density of $P_n[0, T]$ in $L_2^n[0, T]$, lines 267–269)**: for $T > 0$, the
piecewise continuous and bounded functions $P_n[0, T]$ form a dense subset of $L_2^n[0, T]$. -/
theorem dense_piecewiseContinuous_in_L2Single {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Dense {V : L2Single n T |
      ∃ (z : ℝ → Eucl n) (hz : IsPiecewiseContinuousOn T z), V = (hz.memLp 2).toLp z} := by
  refine (dense_piecewiseC1_in_L2Single hT).mono ?_
  rintro V ⟨x, hx, rfl⟩
  exact ⟨x, isPiecewiseContinuousOn_of_isPiecewiseC1On hx, rfl⟩

/-- **`Remark 1` (density of $C_n[0, T] \times P_n[0, T]$ in $L_2^{2n}[0, T]$, lines 267–269)**:
for $T > 0$, pairs $(x, z) \in C_n[0, T] \times P_n[0, T]$ embed densely into $L_2^{2n}[0, T]$. -/
theorem dense_product_in_L2Space {n : ℕ} {T : ℝ} (hT : 0 < T) :
    Dense {V : L2Space n T |
      ∃ (x z : ℝ → Eucl n) (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z),
        V = toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2)} := by
  rw [Metric.dense_iff]
  intro V ε hε
  let V₁_fn : ℝ → Eucl n := fun t ↦ statePart ((V : ℝ → StateDeriv n) t)
  let V₂_fn : ℝ → Eucl n := fun t ↦ derivPart ((V : ℝ → StateDeriv n) t)
  have hV_memLp : MemLp (V : ℝ → StateDeriv n) 2 (intervalMeasure T) := Lp.memLp V
  have hV₁_memLp : MemLp V₁_fn 2 (intervalMeasure T) := by
    have hae : AEStronglyMeasurable V₁_fn (intervalMeasure T) := by
      have hcont : Continuous (statePart (n := n)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        exact (continuous_apply (Fin.castAdd n i)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (n + n) ↦ ℝ))
      exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V)
    refine (eLpNorm_mono_ae hae (Eventually.of_forall fun t ↦ ?_)).trans_lt hV_memLp
    have hsq : ‖V₁_fn t‖ ^ 2 ≤ ‖(V : ℝ → StateDeriv n) t‖ ^ 2 := by
      have heq := norm_sq_pairStateDeriv (V₁_fn t) (V₂_fn t)
      rw [pairStateDeriv_statePart_derivPart] at heq
      linarith [sq_nonneg ‖V₂_fn t‖]
    nlinarith [norm_nonneg (V₁_fn t), norm_nonneg ((V : ℝ → StateDeriv n) t)]
  have hV₂_memLp : MemLp V₂_fn 2 (intervalMeasure T) := by
    have hae : AEStronglyMeasurable V₂_fn (intervalMeasure T) := by
      have hcont : Continuous (derivPart (n := n)) := by
        refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
        exact (continuous_apply (Fin.natAdd n i)).comp
          (PiLp.continuous_ofLp 2 (fun _ : Fin (n + n) ↦ ℝ))
      exact hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable V)
    refine (eLpNorm_mono_ae hae (Eventually.of_forall fun t ↦ ?_)).trans_lt hV_memLp
    have hsq : ‖V₂_fn t‖ ^ 2 ≤ ‖(V : ℝ → StateDeriv n) t‖ ^ 2 := by
      have heq := norm_sq_pairStateDeriv (V₁_fn t) (V₂_fn t)
      rw [pairStateDeriv_statePart_derivPart] at heq
      linarith [sq_nonneg ‖V₁_fn t‖]
    nlinarith [norm_nonneg (V₂_fn t), norm_nonneg ((V : ℝ → StateDeriv n) t)]
  obtain ⟨_, hx_dist, x, hx, rfl⟩ := Metric.dense_iff.mp (dense_piecewiseC1_in_L2Single hT)
    (hV₁_memLp.toLp V₁_fn) (ε / 2) (half_pos hε)
  obtain ⟨_, hz_dist, z, hz, rfl⟩ := Metric.dense_iff.mp
    (dense_piecewiseContinuous_in_L2Single hT) (hV₂_memLp.toLp V₂_fn) (ε / 2) (half_pos hε)
  let hx_pc := isPiecewiseContinuousOn_of_isPiecewiseC1On hx
  let hxz : MemLp (fun t ↦ pairStateDeriv (x t) (z t)) 2 (intervalMeasure T) :=
    (hx_pc.pair hz).memLp 2
  refine ⟨toLpProd hxz, ?_, ⟨x, z, hx, hz, rfl⟩⟩
  have hx_sq : ‖(hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hx_dist
    exact pow_lt_pow_left₀ hx_dist (norm_nonneg _) (by norm_num)
  have hz_sq : ‖(hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn‖ ^ 2 < (ε / 2) ^ 2 := by
    rw [Metric.mem_ball, dist_eq_norm] at hz_dist
    exact pow_lt_pow_left₀ hz_dist (norm_nonneg _) (by norm_num)
  have h_tot_sq : ‖toLpProd hxz - V‖ ^ 2 < ε ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    have h_sub := Lp.coeFn_sub (toLpProd hxz) V
    have h_coe := hxz.coeFn_toLp
    have h_eq1 : (∫ t, ⟪(toLpProd hxz - V) t, (toLpProd hxz - V) t⟫_ℝ ∂(intervalMeasure T)) =
        (∫ t, ⟪((hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn) t,
          ((hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn) t⟫_ℝ ∂(intervalMeasure T)) +
        (∫ t, ⟪((hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn) t,
          ((hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn) t⟫_ℝ ∂(intervalMeasure T)) := by
      have hi₁ : Integrable
          (fun t ↦ ⟪((hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn) t,
            ((hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn) t⟫_ℝ)
          (intervalMeasure T) := by
        have hmem := Lp.memLp ((hx_pc.memLp 2).toLp x - hV₁_memLp.toLp V₁_fn)
        simpa [real_inner_self_eq_norm_sq] using
          hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hi₂ : Integrable
          (fun t ↦ ⟪((hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn) t,
            ((hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn) t⟫_ℝ)
          (intervalMeasure T) := by
        have hmem := Lp.memLp ((hz.memLp 2).toLp z - hV₂_memLp.toLp V₂_fn)
        simpa [real_inner_self_eq_norm_sq] using
          hmem.integrable_norm_rpow (by norm_num) (by norm_num)
      rw [← integral_add hi₁ hi₂]
      refine integral_congr_ae ?_
      have h_sub1 := Lp.coeFn_sub ((hx_pc.memLp 2).toLp x) (hV₁_memLp.toLp V₁_fn)
      have h_sub2 := Lp.coeFn_sub ((hz.memLp 2).toLp z) (hV₂_memLp.toLp V₂_fn)
      have hx_coe := (hx_pc.memLp 2).coeFn_toLp
      have hv1_coe := hV₁_memLp.coeFn_toLp
      have hz_coe := (hz.memLp 2).coeFn_toLp
      have hv2_coe := hV₂_memLp.coeFn_toLp
      filter_upwards [h_sub, h_coe, h_sub1, h_sub2, hx_coe, hv1_coe, hz_coe, hv2_coe]
        with t hs hct hs1 hs2 hxc hv1c hzc hv2c
      rw [hs, Pi.sub_apply, toLpProd_def, hct, hs1, Pi.sub_apply, hxc, hv1c,
        hs2, Pi.sub_apply, hzc, hv2c, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
      have hpair_sub : pairStateDeriv (x t) (z t) - (V : ℝ → StateDeriv n) t =
          pairStateDeriv (x t - V₁_fn t) (z t - V₂_fn t) := by
        have hV_eq : (V : ℝ → StateDeriv n) t = pairStateDeriv (V₁_fn t) (V₂_fn t) :=
          (pairStateDeriv_statePart_derivPart ((V : ℝ → StateDeriv n) t)).symm
        rw [hV_eq, sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg,
          ← neg_one_smul ℝ (V₁_fn t), ← neg_one_smul ℝ (V₂_fn t),
          ← neg_one_smul ℝ (pairStateDeriv (V₁_fn t) (V₂_fn t)),
          ← pairStateDeriv_smul, ← pairStateDeriv_add]
      rw [hpair_sub, norm_sq_pairStateDeriv]
    rw [h_eq1, ← L2.inner_def, real_inner_self_eq_norm_sq,
      ← L2.inner_def, real_inner_self_eq_norm_sq]
    nlinarith [sq_nonneg (ε / 2)]
  rw [Metric.mem_ball, dist_eq_norm]
  nlinarith [norm_nonneg (toLpProd hxz - V), hε]

/-- **`Remark 1` (isometric dual representation on $(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L_2})$,
lines 267–271)**: every linear functional $\ell$ on $C_n[0, T] \times P_n[0, T]$ that is bounded
with respect to the $L_2^{2n}[0, T]$ norm is uniquely represented by an element $v^* \in
L_2^{2n}[0, T]$ via $\ell(x, z) = \int_0^T \langle v^*(t), (x(t), z(t)) \rangle\,dt$. -/
theorem remark_one_dual_extension {n : ℕ} {T : ℝ} (hT : 0 < T)
    (ℓ : (ℝ → StateDeriv n) → ℝ)
    (h_add : ∀ x₁ z₁ x₂ z₂ : ℝ → Eucl n,
      TauCeti.IsPiecewiseC1On x₁ 0 T → IsPiecewiseContinuousOn T z₁ →
      TauCeti.IsPiecewiseC1On x₂ 0 T → IsPiecewiseContinuousOn T z₂ →
      ℓ (fun t ↦ pairStateDeriv ((x₁ + x₂) t) ((z₁ + z₂) t)) =
        ℓ (fun t ↦ pairStateDeriv (x₁ t) (z₁ t)) +
          ℓ (fun t ↦ pairStateDeriv (x₂ t) (z₂ t)))
    (h_smul : ∀ (c : ℝ) (x z : ℝ → Eucl n),
      TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
      ℓ (fun t ↦ pairStateDeriv ((c • x) t) ((c • z) t)) =
        c * ℓ (fun t ↦ pairStateDeriv (x t) (z t)))
    (h_bdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x z : ℝ → Eucl n)
      (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z),
      |ℓ (fun t ↦ pairStateDeriv (x t) (z t))| ≤
        C * ‖toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2)‖) :
    ∃! v_star : L2Space n T, ∀ (x z : ℝ → Eucl n),
      TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
      ℓ (fun t ↦ pairStateDeriv (x t) (z t)) =
        l2InnerProd T v_star (fun t ↦ pairStateDeriv (x t) (z t)) := by
  classical
  obtain ⟨C, _, hC_bound⟩ := h_bdd
  have hℓ_sub : ∀ x₁ z₁ x₂ z₂ : ℝ → Eucl n,
      TauCeti.IsPiecewiseC1On x₁ 0 T → IsPiecewiseContinuousOn T z₁ →
      TauCeti.IsPiecewiseC1On x₂ 0 T → IsPiecewiseContinuousOn T z₂ →
      ℓ (fun t ↦ pairStateDeriv ((x₁ - x₂) t) ((z₁ - z₂) t)) =
        ℓ (fun t ↦ pairStateDeriv (x₁ t) (z₁ t)) -
          ℓ (fun t ↦ pairStateDeriv (x₂ t) (z₂ t)) := by
    intro x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂
    have hneg : ℓ (fun t ↦ pairStateDeriv (((-1 : ℝ) • x₂) t) (((-1 : ℝ) • z₂) t)) =
        -ℓ (fun t ↦ pairStateDeriv (x₂ t) (z₂ t)) := by
      simpa using h_smul (-1 : ℝ) x₂ z₂ hx₂ hz₂
    have h1 := h_add x₁ z₁ ((-1 : ℝ) • x₂) ((-1 : ℝ) • z₂) hx₁ hz₁
      ((hx₂.const_smul (-1 : ℝ)).congr fun _ _ ↦ rfl) (hz₂.smul (-1))
    have heq : (fun t ↦ pairStateDeriv ((x₁ - x₂) t) ((z₁ - z₂) t)) =
        fun t ↦ pairStateDeriv ((x₁ + (-1 : ℝ) • x₂) t) ((z₁ + (-1 : ℝ) • z₂) t) := by
      funext t
      simp [sub_eq_add_neg]
    rw [heq, h1, hneg, sub_eq_add_neg]
  let S_set : Set (L2Space n T) := {V : L2Space n T |
    ∃ (x z : ℝ → Eucl n) (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z),
      V = toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2)}
  have htoLp_add : ∀ {x₁ z₁ x₂ z₂ : ℝ → Eucl n}
      (hx₁ : TauCeti.IsPiecewiseC1On x₁ 0 T) (hz₁ : IsPiecewiseContinuousOn T z₁)
      (hx₂ : TauCeti.IsPiecewiseC1On x₂ 0 T) (hz₂ : IsPiecewiseContinuousOn T z₂),
      toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
          ((hx₁.add hx₂).congr fun _ _ ↦ rfl)).pair (hz₁.add hz₂)).memLp 2) =
        toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2) +
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2) := by
    intro x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂
    ext
    have h1 : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
        ((hx₁.add hx₂).congr fun _ _ ↦ rfl)).pair (hz₁.add hz₂)).memLp 2) =ᵐ[intervalMeasure T]
        fun t ↦ pairStateDeriv ((x₁ + x₂) t) ((z₁ + z₂) t) :=
      ((isPiecewiseContinuousOn_of_isPiecewiseC1On
        ((hx₁.add hx₂).congr fun _ _ ↦ rfl)).pair (hz₁.add hz₂)).memLp 2 |>.coeFn_toLp
    have h2 := Lp.coeFn_add
      (toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2))
      (toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2))
    have h3 : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2)
        =ᵐ[intervalMeasure T] fun t ↦ pairStateDeriv (x₁ t) (z₁ t) :=
      ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2 |>.coeFn_toLp
    have h4 : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2)
        =ᵐ[intervalMeasure T] fun t ↦ pairStateDeriv (x₂ t) (z₂ t) :=
      ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2 |>.coeFn_toLp
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    simp only [Pi.add_apply] at ht2 ⊢
    rw [ht1, ht2, ht3, ht4]
    simp only [Pi.add_apply, pairStateDeriv_add]
  have htoLp_smul : ∀ (c : ℝ) {x z : ℝ → Eucl n}
      (hx : TauCeti.IsPiecewiseC1On x 0 T) (hz : IsPiecewiseContinuousOn T z),
      toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
          ((hx.const_smul c).congr fun _ _ ↦ rfl)).pair (hz.smul c)).memLp 2) =
        c • toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2) := by
    intro c x z hx hz
    ext
    have h1 : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
        ((hx.const_smul c).congr fun _ _ ↦ rfl)).pair (hz.smul c)).memLp 2) =ᵐ[intervalMeasure T]
        fun t ↦ pairStateDeriv ((c • x) t) ((c • z) t) :=
      ((isPiecewiseContinuousOn_of_isPiecewiseC1On
        ((hx.const_smul c).congr fun _ _ ↦ rfl)).pair (hz.smul c)).memLp 2 |>.coeFn_toLp
    have h2 := Lp.coeFn_smul c
      (toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2))
    have h3 : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2)
        =ᵐ[intervalMeasure T] fun t ↦ pairStateDeriv (x t) (z t) :=
      ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2 |>.coeFn_toLp
    filter_upwards [h1, h2, h3] with t ht1 ht2 ht3
    simp only [Pi.smul_apply] at ht2 ⊢
    rw [ht1, ht2, ht3]
    simp only [Pi.smul_apply, pairStateDeriv_smul]
  have htoLp_sub : ∀ {x₁ z₁ x₂ z₂ : ℝ → Eucl n}
      (hx₁ : TauCeti.IsPiecewiseC1On x₁ 0 T) (hz₁ : IsPiecewiseContinuousOn T z₁)
      (hx₂ : TauCeti.IsPiecewiseC1On x₂ 0 T) (hz₂ : IsPiecewiseContinuousOn T z₂),
      toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
          (hx₁.sub hx₂)).pair (hz₁.sub hz₂)).memLp 2) =
        toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2) -
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2) := by
    intro x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂
    ext
    have h1 := ((isPiecewiseContinuousOn_of_isPiecewiseC1On (hx₁.sub hx₂)).pair
      (hz₁.sub hz₂)).memLp 2 |>.coeFn_toLp
    have h2 := Lp.coeFn_sub
      (toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2))
      (toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2))
    have h3 := ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2 |>.coeFn_toLp
    have h4 := ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2 |>.coeFn_toLp
    filter_upwards [h1, h2, h3, h4] with t ht1 ht2 ht3 ht4
    simp only [Pi.sub_apply] at ht1 ht2 ⊢
    rw [toLpProd_def, ht1, ht2, toLpProd_def, ht3, toLpProd_def, ht4, sub_eq_add_neg,
      sub_eq_add_neg, sub_eq_add_neg, ← neg_one_smul ℝ (x₂ t), ← neg_one_smul ℝ (z₂ t),
      ← neg_one_smul ℝ (pairStateDeriv (x₂ t) (z₂ t)), ← pairStateDeriv_smul,
      ← pairStateDeriv_add]
  have h_well_def : ∀ {x₁ z₁ x₂ z₂ : ℝ → Eucl n}
      (hx₁ : TauCeti.IsPiecewiseC1On x₁ 0 T) (hz₁ : IsPiecewiseContinuousOn T z₁)
      (hx₂ : TauCeti.IsPiecewiseC1On x₂ 0 T) (hz₂ : IsPiecewiseContinuousOn T z₂),
      toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₁).pair hz₁).memLp 2) =
        toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx₂).pair hz₂).memLp 2) →
      ℓ (fun t ↦ pairStateDeriv (x₁ t) (z₁ t)) = ℓ (fun t ↦ pairStateDeriv (x₂ t) (z₂ t)) := by
    intro x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂ heq
    have hx_sub : TauCeti.IsPiecewiseC1On (fun t ↦ x₁ t - x₂ t) 0 T := hx₁.sub hx₂
    have hdiff_lp : toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx_sub).pair
        (hz₁.sub hz₂)).memLp 2) = 0 := by
      rw [htoLp_sub hx₁ hz₁ hx₂ hz₂, heq, sub_self]
    have hbound_diff := hC_bound (fun t ↦ x₁ t - x₂ t) (z₁ - z₂) hx_sub (hz₁.sub hz₂)
    rw [hdiff_lp, norm_zero, mul_zero, abs_nonpos_iff] at hbound_diff
    have heq_fn : (fun t ↦ pairStateDeriv ((x₁ - x₂) t) ((z₁ - z₂) t)) =
        fun t ↦ pairStateDeriv (x₁ t - x₂ t) ((z₁ - z₂) t) := rfl
    have hsub_val := hℓ_sub x₁ z₁ x₂ z₂ hx₁ hz₁ hx₂ hz₂
    rw [heq_fn, hbound_diff] at hsub_val
    linarith
  let S : Submodule ℝ (L2Space n T) := {
    carrier := S_set
    zero_mem' := ⟨0, 0, isPiecewiseC1On_zero (E := Eucl n) T,
      isPiecewiseContinuousOn_zero (E := Eucl n) T, by
      rw [Lp.ext_iff, toLpProd_def]
      have h1 := ((isPiecewiseContinuousOn_of_isPiecewiseC1On
        (isPiecewiseC1On_zero (E := Eucl n) T)).pair
        (isPiecewiseContinuousOn_zero (E := Eucl n) T)).memLp 2 |>.coeFn_toLp
      have h2 := Lp.coeFn_zero (StateDeriv n) 2 (intervalMeasure T)
      filter_upwards [h1, h2] with t ht1 ht2
      simp only [Pi.zero_apply] at ht2
      rw [ht2, ht1]
      have h0 := pairStateDeriv_add (0 : Eucl n) 0 0 0
      rw [add_zero] at h0
      simp only [Pi.zero_apply]
      exact (add_left_cancel (a := pairStateDeriv (0 : Eucl n) 0)
        (by rw [add_zero]; exact h0.symm)).symm⟩
    add_mem' := by
      rintro _ _ ⟨x₁, z₁, hx₁, hz₁, rfl⟩ ⟨x₂, z₂, hx₂, hz₂, rfl⟩
      exact ⟨x₁ + x₂, z₁ + z₂, (hx₁.add hx₂).congr fun _ _ ↦ rfl, hz₁.add hz₂,
        (htoLp_add hx₁ hz₁ hx₂ hz₂).symm⟩
    smul_mem' := by
      rintro c _ ⟨x, z, hx, hz, rfl⟩
      exact ⟨c • x, c • z, (hx.const_smul c).congr fun _ _ ↦ rfl, hz.smul c,
        (htoLp_smul c hx hz).symm⟩
  }
  let ℓ₀ : S →ₗ[ℝ] ℝ := {
    toFun := fun u ↦
      let x := Classical.choose u.2
      let z := Classical.choose (Classical.choose_spec u.2)
      ℓ (fun t ↦ pairStateDeriv (x t) (z t))
    map_add' := by
      intro u v
      let xu := Classical.choose u.2
      let zu := Classical.choose (Classical.choose_spec u.2)
      let hxu := Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))
      let hzu := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec u.2)))
      have hu_eq : (u : L2Space n T) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec u.2)))
      let xv := Classical.choose v.2
      let zv := Classical.choose (Classical.choose_spec v.2)
      let hxv := Classical.choose (Classical.choose_spec (Classical.choose_spec v.2))
      let hzv := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec v.2)))
      have hv_eq : (v : L2Space n T) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxv).pair hzv).memLp 2) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec v.2)))
      let xuv := Classical.choose (u + v).2
      let zuv := Classical.choose (Classical.choose_spec (u + v).2)
      let hxuv := Classical.choose (Classical.choose_spec (Classical.choose_spec (u + v).2))
      let hzuv := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (u + v).2)))
      have huv_eq : ((u + v : S) : L2Space n T) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxuv).pair hzuv).memLp 2) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (u + v).2)))
      have hlp_eq :
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxuv).pair hzuv).memLp 2) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
            ((hxu.add hxv).congr fun _ _ ↦ rfl)).pair (hzu.add hzv)).memLp 2) := by
        calc
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxuv).pair hzuv).memLp 2) =
              ((u + v : S) : L2Space n T) := huv_eq.symm
          _ = (u : L2Space n T) + (v : L2Space n T) := rfl
          _ = toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) +
                toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxv).pair hzv).memLp 2) :=
              congrArg₂ (· + ·) hu_eq hv_eq
          _ = toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
                ((hxu.add hxv).congr fun _ _ ↦ rfl)).pair (hzu.add hzv)).memLp 2) :=
              (htoLp_add hxu hzu hxv hzv).symm
      rw [h_well_def hxuv hzuv ((hxu.add hxv).congr fun _ _ ↦ rfl) (hzu.add hzv) hlp_eq]
      exact h_add xu zu xv zv hxu hzu hxv hzv
    map_smul' := by
      intro c u
      let xu := Classical.choose u.2
      let zu := Classical.choose (Classical.choose_spec u.2)
      let hxu := Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))
      let hzu := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec u.2)))
      have hu_eq : (u : L2Space n T) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec u.2)))
      let xcu := Classical.choose (c • u).2
      let zcu := Classical.choose (Classical.choose_spec (c • u).2)
      let hxcu := Classical.choose (Classical.choose_spec (Classical.choose_spec (c • u).2))
      let hzcu := Classical.choose (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec (c • u).2)))
      have hcu_eq : ((c • u : S) : L2Space n T) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxcu).pair hzcu).memLp 2) :=
        Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
          (Classical.choose_spec (c • u).2)))
      have hlp_eq :
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxcu).pair hzcu).memLp 2) =
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
            ((hxu.const_smul c).congr fun _ _ ↦ rfl)).pair (hzu.smul c)).memLp 2) := by
        calc
          toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxcu).pair hzcu).memLp 2) =
              ((c • u : S) : L2Space n T) := hcu_eq.symm
          _ = c • (u : L2Space n T) := rfl
          _ = c • toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) :=
              congrArg (c • ·) hu_eq
          _ = toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On
                ((hxu.const_smul c).congr fun _ _ ↦ rfl)).pair (hzu.smul c)).memLp 2) :=
              (htoLp_smul c hxu hzu).symm
      simp only [RingHom.id_apply, smul_eq_mul]
      rw [h_well_def hxcu hzcu ((hxu.const_smul c).congr fun _ _ ↦ rfl) (hzu.smul c) hlp_eq]
      exact h_smul c xu zu hxu hzu
  }
  have hℓ₀_val : ∀ (x z : ℝ → Eucl n) (hx : TauCeti.IsPiecewiseC1On x 0 T)
      (hz : IsPiecewiseContinuousOn T z),
      ℓ₀ ⟨toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2),
        ⟨x, z, hx, hz, rfl⟩⟩ = ℓ (fun t ↦ pairStateDeriv (x t) (z t)) := by
    intro x z hx hz
    let u : S := ⟨toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2),
      ⟨x, z, hx, hz, rfl⟩⟩
    let xu := Classical.choose u.2
    let zu := Classical.choose (Classical.choose_spec u.2)
    let hxu := Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))
    let hzu := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec u.2)))
    have hu_eq : (u : L2Space n T) =
        toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec u.2)))
    exact h_well_def hxu hzu hx hz hu_eq.symm
  let f₀ : S →L[ℝ] ℝ := ℓ₀.mkContinuous C fun u ↦ by
    let xu := Classical.choose u.2
    let zu := Classical.choose (Classical.choose_spec u.2)
    let hxu := Classical.choose (Classical.choose_spec (Classical.choose_spec u.2))
    let hzu := Classical.choose (Classical.choose_spec (Classical.choose_spec
      (Classical.choose_spec u.2)))
    have hu_eq : (u : L2Space n T) =
        toLpProd (((isPiecewiseContinuousOn_of_isPiecewiseC1On hxu).pair hzu).memLp 2) :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
        (Classical.choose_spec u.2)))
    rw [Real.norm_eq_abs]
    change |ℓ₀ u| ≤ C * ‖(u : L2Space n T)‖
    rw [hu_eq]
    exact hC_bound xu zu hxu hzu
  obtain ⟨f, hf_ext, _⟩ := exists_extension_norm_eq S f₀
  let v_star : L2Space n T := (InnerProductSpace.toDual ℝ (L2Space n T)).symm f
  refine ⟨v_star, fun x z hx hz ↦ ?_, fun v' hv' ↦ ?_⟩
  · have hlp := ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2
    rw [← rieszFunctional_toLpProd_eq hT.le v_star hlp, rieszFunctional_def,
      LinearIsometryEquiv.apply_symm_apply, hf_ext ⟨toLpProd hlp, ⟨x, z, hx, hz, rfl⟩⟩,
      LinearMap.mkContinuous_apply, hℓ₀_val x z hx hz]
  · have h_agree : Set.EqOn (rieszFunctional v') (rieszFunctional v_star) S_set := by
      rintro _ ⟨x, z, hx, hz, rfl⟩
      have hlp := ((isPiecewiseContinuousOn_of_isPiecewiseC1On hx).pair hz).memLp 2
      rw [rieszFunctional_toLpProd_eq hT.le v' hlp, rieszFunctional_toLpProd_eq hT.le v_star hlp,
        ← hv' x z hx hz, ← rieszFunctional_toLpProd_eq hT.le v_star hlp, rieszFunctional_def,
        LinearIsometryEquiv.apply_symm_apply, hf_ext ⟨toLpProd hlp, ⟨x, z, hx, hz, rfl⟩⟩,
        LinearMap.mkContinuous_apply, hℓ₀_val x z hx hz]
    have h_riesz_eq : rieszFunctional v' = rieszFunctional v_star :=
      ContinuousLinearMap.ext_on ((dense_product_in_L2Space hT).mono Submodule.subset_span) h_agree
    exact (InnerProductSpace.toDual ℝ (L2Space n T)).injective h_riesz_eq

/-! ### Section 3: Penalty functionals and `Remark 2` -/

/-- Terminal-state quadratic penalty functional $\psi(z) = \frac{1}{2} \|x_0 + \int_0^T z(t)\,dt
- x_T\|^2$ (eqs. `\label{3.1}` and `\label{7}`). -/
@[expose] noncomputable def psiPenalty {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) : ℝ :=
  (1 / 2 : ℝ) * ‖x₀ + (∫ t in (0 : ℝ)..T, z t) - xT‖ ^ 2

/-- Definitional characterization of `psiPenalty`. -/
lemma psiPenalty_def {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) :
    psiPenalty T x₀ xT z = (1 / 2 : ℝ) * ‖x₀ + (∫ t in (0 : ℝ)..T, z t) - xT‖ ^ 2 :=
  rfl

/-- `psiPenalty` is always nonnegative. -/
lemma psiPenalty_nonneg {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) :
    0 ≤ psiPenalty T x₀ xT z := by
  rw [psiPenalty_def]
  positivity

/-- Differential-relation quadratic penalty functional $\varphi(x, z) = \frac{1}{2} \int_0^T
\|x(t) - x_0 - \int_0^t z(\tau)\,d\tau\|^2\,dt$ (eq. `\label{7}`). -/
@[expose] noncomputable def phiPenalty {n : ℕ} (T : ℝ) (x₀ : Eucl n) (x z : ℝ → Eucl n) : ℝ :=
  (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2

/-- Definitional characterization of `phiPenalty`. -/
lemma phiPenalty_def {n : ℕ} (T : ℝ) (x₀ : Eucl n) (x z : ℝ → Eucl n) :
    phiPenalty T x₀ x z =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2 :=
  rfl

/-- `phiPenalty` is nonnegative for $0 \le T$. -/
lemma phiPenalty_nonneg {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ : Eucl n) (x z : ℝ → Eucl n) :
    0 ≤ phiPenalty T x₀ x z := by
  rw [phiPenalty_def]
  refine mul_nonneg (by positivity) ?_
  exact intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _

/-- Reduced penalty functional $\overline{I}(z) = \overline{J}(x_0 + \int_0^\cdot z(\tau)\,d\tau)
+ \lambda \psi(z)$ on $P_n[0, T]$ (eq. `\label{3.1}`). -/
@[expose] noncomputable def reducedPenaltyFunctional {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x₀ xT : Eucl n) (lam : ℝ) (z : ℝ → Eucl n) : ℝ :=
  bolzaFunctional T f (primitiveOf z x₀) z + lam * psiPenalty T x₀ xT z

/-- Definitional characterization of `reducedPenaltyFunctional`. -/
lemma reducedPenaltyFunctional_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x₀ xT : Eucl n) (lam : ℝ) (z : ℝ → Eucl n) :
    reducedPenaltyFunctional T f x₀ xT lam z =
      bolzaFunctional T f (primitiveOf z x₀) z + lam * psiPenalty T x₀ xT z :=
  rfl

/-- Decoupled penalty functional $I(x, z) = J(x, z) + \lambda \psi(z) + \lambda \varphi(x, z)$
on $C_n[0, T] \times P_n[0, T]$ (eq. `\label{7}`). -/
@[expose] noncomputable def decoupledPenaltyFunctional {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x₀ xT : Eucl n) (lam : ℝ) (x z : ℝ → Eucl n) : ℝ :=
  integralFunctional T f (fun t ↦ pairStateDeriv (x t) (z t)) +
    lam * psiPenalty T x₀ xT z + lam * phiPenalty T x₀ x z

/-- Definitional characterization of `decoupledPenaltyFunctional`. -/
lemma decoupledPenaltyFunctional_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x₀ xT : Eucl n) (lam : ℝ) (x z : ℝ → Eucl n) :
    decoupledPenaltyFunctional T f x₀ xT lam x z =
      integralFunctional T f (fun t ↦ pairStateDeriv (x t) (z t)) +
        lam * psiPenalty T x₀ xT z + lam * phiPenalty T x₀ x z :=
  rfl

/-- On any feasible pair $(x, z)$ satisfying $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ and
$x(T) = x_T$, both penalty terms $\psi(z)$ and $\varphi(x, z)$ vanish and $I(x, z)$ coincides
with the original Bolza objective $\overline{J}(x)$ (eqs. `\label{1}`). -/
theorem decoupledPenaltyFunctional_eq_bolza_of_feasible {n : ℕ} (T : ℝ)
    (f : StateDeriv n → ℝ → ℝ) (x₀ xT : Eucl n) (lam : ℝ) {x z : ℝ → Eucl n}
    (hprim : x = primitiveOf z x₀) (hend : x T = xT) :
    psiPenalty T x₀ xT z = 0 ∧ phiPenalty T x₀ x z = 0 ∧
      decoupledPenaltyFunctional T f x₀ xT lam x z = bolzaFunctional T f x z := by
  have hpsi : psiPenalty T x₀ xT z = 0 := by
    rw [psiPenalty_def]
    have hT_val : x₀ + (∫ t in (0 : ℝ)..T, z t) = xT := by
      rw [← primitiveOf_def, ← hprim, hend]
    rw [hT_val, sub_self, norm_zero]
    ring
  have hphi : phiPenalty T x₀ x z = 0 := by
    rw [phiPenalty_def]
    have hzero : (fun t ↦ ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) = fun _ ↦ 0 := by
      funext t
      have ht : x t = x₀ + ∫ τ in (0 : ℝ)..t, z τ := by rw [hprim, primitiveOf_def]
      rw [ht, add_sub_cancel_left, sub_self, norm_zero]
      ring
    rw [hzero, intervalIntegral.integral_zero, mul_zero]
  refine ⟨hpsi, hphi, ?_⟩
  rw [decoupledPenaltyFunctional_def, hpsi, hphi, integralFunctional_def, bolzaFunctional_def]
  ring

/-- Free right-endpoint decoupled penalty functional $I_{\mathrm{free}}(x, z) = J(x, z) +
\lambda \varphi(x, z)$ with $\psi(z) \equiv 0$ identically (`Remark 2`, line 274). -/
@[expose] noncomputable def freeEndpointPenaltyFunctional {n : ℕ} (T : ℝ)
    (f : StateDeriv n → ℝ → ℝ) (x₀ : Eucl n) (lam : ℝ) (x z : ℝ → Eucl n) : ℝ :=
  integralFunctional T f (fun t ↦ pairStateDeriv (x t) (z t)) + lam * phiPenalty T x₀ x z

/-- Definitional characterization of `freeEndpointPenaltyFunctional`. -/
lemma freeEndpointPenaltyFunctional_def {n : ℕ} (T : ℝ) (f : StateDeriv n → ℝ → ℝ)
    (x₀ : Eucl n) (lam : ℝ) (x z : ℝ → Eucl n) :
    freeEndpointPenaltyFunctional T f x₀ lam x z =
      integralFunctional T f (fun t ↦ pairStateDeriv (x t) (z t)) + lam * phiPenalty T x₀ x z :=
  rfl

/-- Along any $x \in C_n[0, T]$ with $x(0) = x_0$ ($0 \le T$), the differential-relation penalty
vanishes at $(x, \dot{x})$: $\varphi(x, \dot{x}) = 0$. -/
lemma phiPenalty_self_deriv_eq_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {x₀ : Eucl n}
    {x : ℝ → Eucl n} (hx : TauCeti.IsPiecewiseC1On x 0 T) (hx0 : x 0 = x₀) :
    phiPenalty T x₀ x (deriv x) = 0 := by
  rw [phiPenalty_def]
  have hzero : Set.EqOn (fun t ↦ ‖x t - x₀ - ∫ τ in (0 : ℝ)..t, deriv x τ‖ ^ 2)
      (fun _ ↦ (0 : ℝ)) (Set.uIcc 0 T) := by
    intro t ht
    rw [Set.uIcc_of_le hT] at ht
    have hftc := eq_add_intervalIntegral_of_isPiecewiseC1On hT hx ht
    rw [hx0] at hftc
    dsimp only
    rw [hftc, add_sub_cancel_left, sub_self, norm_zero]
    ring
  rw [intervalIntegral.integral_congr hzero, intervalIntegral.integral_zero, mul_zero]

/-- Along any $x \in C_n[0, T]$ with $x(0) = x_0$ and $x(T) = x_T$ ($0 \le T$), the terminal
penalty vanishes at $\dot{x}$: $\psi(\dot{x}) = 0$. -/
lemma psiPenalty_self_deriv_eq_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {x₀ xT : Eucl n}
    {x : ℝ → Eucl n} (hx : TauCeti.IsPiecewiseC1On x 0 T)
    (hbc : HasBoundaryConditions T x₀ xT x) :
    psiPenalty T x₀ xT (deriv x) = 0 := by
  rw [psiPenalty_def]
  have hftc := eq_add_intervalIntegral_of_isPiecewiseC1On hT hx ⟨hT, le_rfl⟩
  rw [hbc.1, hbc.2] at hftc
  rw [← hftc, sub_self, norm_zero]
  ring

private lemma isPiecewiseC1On_linear_ramp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (u v : E) :
    TauCeti.IsPiecewiseC1On
      (fun t ↦ ((b - t) / (b - a)) • u + ((t - a) / (b - a)) • v) a b := by
  refine TauCeti.IsPiecewiseC1On.of_contDiffOn ?_
  have hc1 : ContDiff ℝ 1 (fun t : ℝ ↦ (b - t) / (b - a)) :=
    (contDiff_const.sub contDiff_id).div_const (b - a)
  have hc2 : ContDiff ℝ 1 (fun t : ℝ ↦ (t - a) / (b - a)) :=
    (contDiff_id.sub contDiff_const).div_const (b - a)
  exact ((hc1.smul contDiff_const).add (hc2.smul contDiff_const)).contDiffOn

/-- Boundary-layer perturbation lemma for **`Remark 2`**: when $f(x, y, t) = f_0(x, t)$ is
continuous and independent of $\dot{x}$, any function $x^*$ achieving $\int_0^T f_0(x^*(t), t)\,dt
\le \int_0^T f_0(x(t), t)\,dt$ over all $x \in C_n[0, T]$ obeying `\label{2}` minimizes
$\int_0^T f_0(x(t), t)\,dt$ unconditionally over all $x \in C_n[0, T]$. -/
theorem min_bolzaNoDeriv_unconstrained_of_boundary {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x₀ xT : Eucl n) {f₀ : Eucl n → ℝ → ℝ} (hf₀_cont : Continuous (Function.uncurry f₀))
    {xStar : ℝ → Eucl n}
    (hmin_bc : ∀ x : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T →
      HasBoundaryConditions T x₀ xT x →
      ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (x t) t) :
    ∀ x : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T →
      ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (x t) t := by
  intro x hx
  by_contra hlt
  push Not at hlt
  set Δ : ℝ := (∫ t in (0 : ℝ)..T, f₀ (xStar t) t) - ∫ t in (0 : ℝ)..T, f₀ (x t) t
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  have hx_cont : ContinuousOn x (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using hx.continuousOn
  obtain ⟨Rx, hRx⟩ := isCompact_Icc.bddAbove_image hx_cont.norm
  let R : ℝ := max Rx (max ‖x₀‖ ‖xT‖)
  have hR_x₀ : ‖x₀‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hR_xT : ‖xT‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hR_x : ∀ t ∈ Set.Icc 0 T, ‖x t‖ ≤ R := fun t ht ↦
    (hRx ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hcomp_prod : IsCompact (Metric.closedBall (0 : Eucl n) R ×ˢ Set.Icc (0 : ℝ) T) :=
    (isCompact_closedBall (0 : Eucl n) R).prod isCompact_Icc
  obtain ⟨M, hM⟩ := hcomp_prod.bddAbove_image hf₀_cont.abs.continuousOn
  let Mpos : ℝ := max M 0
  have hM_bound : ∀ y : Eucl n, ∀ t ∈ Set.Icc 0 T, ‖y‖ ≤ R → |f₀ y t| ≤ Mpos := by
    intro y t ht hy
    have hmem : (y, t) ∈ Metric.closedBall (0 : Eucl n) R ×ˢ Set.Icc (0 : ℝ) T :=
      ⟨Metric.mem_closedBall.mpr (by simpa [dist_zero_right] using hy), ht⟩
    exact (hM ⟨(y, t), hmem, rfl⟩).trans (le_max_left _ _)
  let ε : ℝ := min (T / 4) (Δ / (8 * (Mpos + 1)))
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos hΔ (by positivity))
  have hε_le_T4 : ε ≤ T / 4 := min_le_left _ _
  have hε_lt_sub : ε < T - ε := by linarith
  have hMε : 4 * Mpos * ε < Δ := by
    have h1 : ε ≤ Δ / (8 * (Mpos + 1)) := min_le_right _ _
    have h2 : ε * (8 * (Mpos + 1)) ≤ Δ := (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  let rL : ℝ → Eucl n := fun t ↦ ((ε - t) / ε) • x₀ + (t / ε) • x ε
  let rR : ℝ → Eucl n := fun t ↦ ((T - t) / ε) • x (T - ε) + ((t - (T - ε)) / ε) • xT
  let xMid : ℝ → Eucl n := fun t ↦ if t ≤ ε then rL t else x t
  let xEps : ℝ → Eucl n := fun t ↦ if t ≤ T - ε then xMid t else rR t
  have hrL_c1 : TauCeti.IsPiecewiseC1On rL 0 ε := by
    simpa [rL, sub_zero] using isPiecewiseC1On_linear_ramp 0 ε x₀ (x ε)
  have hrR_c1 : TauCeti.IsPiecewiseC1On rR (T - ε) T := by
    have hEq : rR = fun t ↦
        ((T - t) / (T - (T - ε))) • x (T - ε) + ((t - (T - ε)) / (T - (T - ε))) • xT := by
      funext t
      have hden : T - (T - ε) = ε := by ring
      rw [hden]
    rw [hEq]
    exact isPiecewiseC1On_linear_ramp (T - ε) T (x (T - ε)) xT
  have hx_eps_T : TauCeti.IsPiecewiseC1On x ε (T - ε) :=
    hx.mono (by
      rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε_lt_sub.le]
      exact Set.Icc_subset_Icc hε_pos.le (by linarith))
  have hxMid_c1 : TauCeti.IsPiecewiseC1On xMid 0 (T - ε) := by
    refine hrL_c1.if_le hx_eps_T hε_pos.le hε_lt_sub.le ?_
    simp [rL, hε_pos.ne']
  have hxEps_c1 : TauCeti.IsPiecewiseC1On xEps 0 T := by
    refine hxMid_c1.if_le hrR_c1 (by linarith) (by linarith) ?_
    have hnot : ¬ (T - ε ≤ ε) := not_le.mpr hε_lt_sub
    simp [xMid, rR, hnot, hε_pos.ne']
  have hxEps_bc : HasBoundaryConditions T x₀ xT xEps := by
    refine ⟨?_, ?_⟩
    · have h0_le1 : (0 : ℝ) ≤ T - ε := by linarith
      have h0_le2 : (0 : ℝ) ≤ ε := hε_pos.le
      simp [xEps, xMid, rL, h0_le1, h0_le2, hε_pos.ne']
    · have hnot : ¬ (T ≤ T - ε) := not_le.mpr (by linarith)
      simp [xEps, rR, hnot, hε_pos.ne']
  have hxEps_cont : ContinuousOn xEps (Set.Icc 0 T) := by
    simpa [Set.uIcc_of_le hT.le] using hxEps_c1.continuousOn
  have hxEps_norm : ∀ t ∈ Set.Icc 0 T, ‖xEps t‖ ≤ R := by
    intro t ht
    by_cases ht1 : t ≤ ε
    · have hlt2 : t ≤ T - ε := ht1.trans hε_lt_sub.le
      have hxEps_eq : xEps t = rL t := by simp [xEps, xMid, hlt2, ht1]
      rw [hxEps_eq]
      have hε_mem : ε ∈ Set.Icc 0 T := ⟨hε_pos.le, by linarith⟩
      have h1 : 0 ≤ (ε - t) / ε := div_nonneg (sub_nonneg.mpr ht1) hε_pos.le
      have h2 : 0 ≤ t / ε := div_nonneg ht.1 hε_pos.le
      have hsum : (ε - t) / ε + t / ε = 1 := by field_simp [hε_pos.ne']; ring
      calc
        ‖rL t‖ ≤ ‖((ε - t) / ε) • x₀‖ + ‖(t / ε) • x ε‖ := norm_add_le _ _
        _ = (ε - t) / ε * ‖x₀‖ + t / ε * ‖x ε‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
        _ ≤ (ε - t) / ε * R + t / ε * R :=
          add_le_add (mul_le_mul_of_nonneg_left hR_x₀ h1)
            (mul_le_mul_of_nonneg_left (hR_x ε hε_mem) h2)
        _ = R := by rw [← add_mul, hsum, one_mul]
    · by_cases ht2 : t ≤ T - ε
      · have hxEps_eq : xEps t = x t := by simp [xEps, xMid, ht2, ht1]
        rw [hxEps_eq]
        exact hR_x t ht
      · have hxEps_eq : xEps t = rR t := by simp [xEps, ht2]
        rw [hxEps_eq]
        have hTε_mem : T - ε ∈ Set.Icc 0 T := ⟨by linarith, by linarith⟩
        have ht2_gt : T - ε < t := lt_of_not_ge ht2
        have h1 : 0 ≤ (T - t) / ε := div_nonneg (sub_nonneg.mpr ht.2) hε_pos.le
        have h2 : 0 ≤ (t - (T - ε)) / ε := div_nonneg (sub_nonneg.mpr ht2_gt.le) hε_pos.le
        have hsum : (T - t) / ε + (t - (T - ε)) / ε = 1 := by field_simp [hε_pos.ne']; ring
        calc
          ‖rR t‖ ≤ ‖((T - t) / ε) • x (T - ε)‖ + ‖((t - (T - ε)) / ε) • xT‖ := norm_add_le _ _
          _ = (T - t) / ε * ‖x (T - ε)‖ + (t - (T - ε)) / ε * ‖xT‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1, Real.norm_of_nonneg h2]
          _ ≤ (T - t) / ε * R + (t - (T - ε)) / ε * R :=
            add_le_add (mul_le_mul_of_nonneg_left (hR_x (T - ε) hTε_mem) h1)
              (mul_le_mul_of_nonneg_left hR_xT h2)
          _ = R := by rw [← add_mul, hsum, one_mul]
  have hint_x : IntervalIntegrable (fun t ↦ f₀ (x t) t) volume 0 T := by
    have hc : ContinuousOn (fun t ↦ f₀ (x t) t) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact hf₀_cont.comp_continuousOn (hx_cont.prodMk continuousOn_id)
    exact hc.intervalIntegrable
  have hint_xEps : IntervalIntegrable (fun t ↦ f₀ (xEps t) t) volume 0 T := by
    have hc : ContinuousOn (fun t ↦ f₀ (xEps t) t) (Set.uIcc 0 T) := by
      rw [Set.uIcc_of_le hT.le]
      exact hf₀_cont.comp_continuousOn (hxEps_cont.prodMk continuousOn_id)
    exact hc.intervalIntegrable
  have hint_x_0ε : IntervalIntegrable (fun t ↦ f₀ (x t) t) volume 0 ε :=
    hint_x.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε_pos.le]
                        exact Set.Icc_subset_Icc_right (by linarith))
  have hint_x_mid : IntervalIntegrable (fun t ↦ f₀ (x t) t) volume ε (T - ε) :=
    hint_x.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε_lt_sub.le]
                        exact Set.Icc_subset_Icc hε_pos.le (by linarith))
  have hint_x_0R : IntervalIntegrable (fun t ↦ f₀ (x t) t) volume 0 (T - ε) :=
    hint_x.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (by linarith)]
                        exact Set.Icc_subset_Icc_right (by linarith))
  have hint_x_RT : IntervalIntegrable (fun t ↦ f₀ (x t) t) volume (T - ε) T :=
    hint_x.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (by linarith)]
                        exact Set.Icc_subset_Icc_left (by linarith))
  have hint_xEps_0ε : IntervalIntegrable (fun t ↦ f₀ (xEps t) t) volume 0 ε :=
    hint_xEps.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε_pos.le]
                           exact Set.Icc_subset_Icc_right (by linarith))
  have hint_xEps_mid : IntervalIntegrable (fun t ↦ f₀ (xEps t) t) volume ε (T - ε) :=
    hint_xEps.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le hε_lt_sub.le]
                           exact Set.Icc_subset_Icc hε_pos.le (by linarith))
  have hint_xEps_0R : IntervalIntegrable (fun t ↦ f₀ (xEps t) t) volume 0 (T - ε) :=
    hint_xEps.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (by linarith)]
                           exact Set.Icc_subset_Icc_right (by linarith))
  have hint_xEps_RT : IntervalIntegrable (fun t ↦ f₀ (xEps t) t) volume (T - ε) T :=
    hint_xEps.mono_set (by rw [Set.uIcc_of_le hT.le, Set.uIcc_of_le (by linarith)]
                           exact Set.Icc_subset_Icc_left (by linarith))
  have hsplit_x : ∫ t in (0 : ℝ)..T, f₀ (x t) t =
      (∫ t in (0 : ℝ)..ε, f₀ (x t) t) + (∫ t in ε..(T - ε), f₀ (x t) t) +
        (∫ t in (T - ε)..T, f₀ (x t) t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_x_0ε hint_x_mid
    have h2 := intervalIntegral.integral_add_adjacent_intervals hint_x_0R hint_x_RT
    linarith
  have hsplit_xEps : ∫ t in (0 : ℝ)..T, f₀ (xEps t) t =
      (∫ t in (0 : ℝ)..ε, f₀ (xEps t) t) + (∫ t in ε..(T - ε), f₀ (xEps t) t) +
        (∫ t in (T - ε)..T, f₀ (xEps t) t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals hint_xEps_0ε hint_xEps_mid
    have h2 := intervalIntegral.integral_add_adjacent_intervals hint_xEps_0R hint_xEps_RT
    linarith
  have hmid_eq : ∫ t in ε..(T - ε), f₀ (xEps t) t = ∫ t in ε..(T - ε), f₀ (x t) t := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hε_lt_sub.le] at ht
    by_cases ht_eq : t ≤ ε
    · have ht_ε : t = ε := le_antisymm ht_eq ht.1
      subst ht_ε
      simp [xEps, xMid, hε_lt_sub.le, rL, hε_pos.ne']
    · simp [xEps, xMid, ht.2, ht_eq]
  have hL_diff : (∫ t in (0 : ℝ)..ε, f₀ (xEps t) t) - (∫ t in (0 : ℝ)..ε, f₀ (x t) t) ≤
      2 * Mpos * ε := by
    have hsub := (intervalIntegral.integral_sub hint_xEps_0ε hint_x_0ε).symm
    rw [hsub]
    have hle : ∫ t in (0 : ℝ)..ε, (f₀ (xEps t) t - f₀ (x t) t) ≤
        ∫ _t in (0 : ℝ)..ε, (2 * Mpos : ℝ) := by
      refine intervalIntegral.integral_mono_on hε_pos.le (hint_xEps_0ε.sub hint_x_0ε)
        intervalIntegrable_const fun t ht ↦ ?_
      have ht_T : t ∈ Set.Icc 0 T := ⟨ht.1, ht.2.trans (by linarith)⟩
      have h1 := (abs_le.mp (hM_bound (xEps t) t ht_T (hxEps_norm t ht_T))).2
      have h2 := (abs_le.mp (hM_bound (x t) t ht_T (hR_x t ht_T))).1
      linarith
    have hconst : ∫ _t in (0 : ℝ)..ε, (2 * Mpos : ℝ) = 2 * Mpos * ε := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    exact hle.trans_eq hconst
  have hR_diff : (∫ t in (T - ε)..T, f₀ (xEps t) t) - (∫ t in (T - ε)..T, f₀ (x t) t) ≤
      2 * Mpos * ε := by
    have hsub := (intervalIntegral.integral_sub hint_xEps_RT hint_x_RT).symm
    rw [hsub]
    have hle : ∫ t in (T - ε)..T, (f₀ (xEps t) t - f₀ (x t) t) ≤
        ∫ _t in (T - ε)..T, (2 * Mpos : ℝ) := by
      refine intervalIntegral.integral_mono_on (by linarith) (hint_xEps_RT.sub hint_x_RT)
        intervalIntegrable_const fun t ht ↦ ?_
      have ht_T : t ∈ Set.Icc 0 T := ⟨by linarith [ht.1], ht.2⟩
      have h1 := (abs_le.mp (hM_bound (xEps t) t ht_T (hxEps_norm t ht_T))).2
      have h2 := (abs_le.mp (hM_bound (x t) t ht_T (hR_x t ht_T))).1
      linarith
    have hconst : ∫ _t in (T - ε)..T, (2 * Mpos : ℝ) = 2 * Mpos * ε := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      ring
    exact hle.trans_eq hconst
  have h_le_star : ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (xEps t) t :=
    hmin_bc xEps hxEps_c1 hxEps_bc
  dsimp only [Δ] at hMε
  linarith

/-- Unconditional minimality corollary of `min_bolzaNoDeriv_unconstrained_of_boundary` for
free-right-endpoint problems ($x(0) = x_0$). -/
theorem min_bolzaNoDeriv_unconstrained_of_initial {n : ℕ} {T : ℝ} (hT : 0 < T)
    (x₀ : Eucl n) {f₀ : Eucl n → ℝ → ℝ} (hf₀_cont : Continuous (Function.uncurry f₀))
    {xStar : ℝ → Eucl n}
    (hmin_init : ∀ x : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ →
      ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (x t) t) :
    ∀ x : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T →
      ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (x t) t :=
  min_bolzaNoDeriv_unconstrained_of_boundary hT x₀ 0 hf₀_cont
    (fun x hx hbc ↦ hmin_init x hx hbc.1)

/-- **`Remark 2` (free right endpoint, $\psi \equiv 0$, line 274)**:
1. Omitting the terminal penalty $\psi \equiv 0$ yields `freeEndpointPenaltyFunctional`, which
   agrees with `bolzaFunctional` along any $x(t) = x_0 + \int_0^t z(\tau)\,d\tau$ regardless of
   its right endpoint $x(T)$.
2. When $f(x, y, t) = f_0(x, t)$ is continuous and independent of $y = \dot{x}$, any free-endpoint
   minimizer $x^* \in C_n[0, T]$ with $x^*(0) = x_0$ produces a pair $(x^*, \dot{x}^*)$ that
   minimizes `freeEndpointPenaltyFunctional` unconditionally over all $C_n[0, T] \times P_n[0, T]$
   for every $\lambda \ge 0$ (with $\varphi(x^*, \dot{x}^*) = 0$). -/
theorem remark_two_free_endpoint {n : ℕ} {T : ℝ} (hT : 0 < T) (x₀ : Eucl n) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    (∀ (f : StateDeriv n → ℝ → ℝ) (z : ℝ → Eucl n),
      phiPenalty T x₀ (primitiveOf z x₀) z = 0 ∧
        freeEndpointPenaltyFunctional T f x₀ lam (primitiveOf z x₀) z =
          bolzaFunctional T f (primitiveOf z x₀) z) ∧
    (∀ (f₀ : Eucl n → ℝ → ℝ), Continuous (Function.uncurry f₀) →
      ∀ (xStar : ℝ → Eucl n), TauCeti.IsPiecewiseC1On xStar 0 T → xStar 0 = x₀ →
      (∀ x : ℝ → Eucl n, TauCeti.IsPiecewiseC1On x 0 T → x 0 = x₀ →
        ∫ t in (0 : ℝ)..T, f₀ (xStar t) t ≤ ∫ t in (0 : ℝ)..T, f₀ (x t) t) →
      phiPenalty T x₀ xStar (deriv xStar) = 0 ∧
        ∀ (x z : ℝ → Eucl n), TauCeti.IsPiecewiseC1On x 0 T → IsPiecewiseContinuousOn T z →
          freeEndpointPenaltyFunctional T (fun w t ↦ f₀ (statePart w) t) x₀ lam xStar
            (deriv xStar) ≤
          freeEndpointPenaltyFunctional T (fun w t ↦ f₀ (statePart w) t) x₀ lam x z) := by
  refine ⟨fun f z ↦ ?_, fun f₀ hf₀_cont xStar hxStar hx0 hmin_init ↦ ?_⟩
  · have hphi : phiPenalty T x₀ (primitiveOf z x₀) z = 0 := by
      rw [phiPenalty_def]
      have hzero : (fun t ↦ ‖primitiveOf z x₀ t - x₀ - ∫ τ in (0 : ℝ)..t, z τ‖ ^ 2) =
          fun _ ↦ 0 := by
        funext t
        rw [primitiveOf_def, add_sub_cancel_left, sub_self, norm_zero]
        ring
      rw [hzero, intervalIntegral.integral_zero, mul_zero]
    refine ⟨hphi, ?_⟩
    rw [freeEndpointPenaltyFunctional_def, hphi, mul_zero, add_zero, integralFunctional_def,
      bolzaFunctional_def]
  · have hphiStar := phiPenalty_self_deriv_eq_zero hT.le hxStar hx0
    have huncond := min_bolzaNoDeriv_unconstrained_of_initial hT x₀ hf₀_cont hmin_init
    refine ⟨hphiStar, fun x z hx _ ↦ ?_⟩
    rw [freeEndpointPenaltyFunctional_def, freeEndpointPenaltyFunctional_def, hphiStar, mul_zero,
      add_zero]
    have hphi_nn : 0 ≤ lam * phiPenalty T x₀ x z :=
      mul_nonneg hlam (phiPenalty_nonneg hT.le x₀ x z)
    have hint_eq : ∀ u v : ℝ → Eucl n,
        integralFunctional T (fun w t ↦ f₀ (statePart w) t) (fun t ↦ pairStateDeriv (u t) (v t)) =
          ∫ t in (0 : ℝ)..T, f₀ (u t) t := fun u v ↦ by
      rw [integralFunctional_def]
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      simp
    rw [hint_eq, hint_eq]
    exact (huncond x hx).trans (le_add_of_nonneg_right hphi_nn)

/-! ### Section 4: Gateaux gradients, sum rule `\label{16'}`, and `Theorem 3` -/

/-- Gateaux gradient $\nabla \psi(z)(t) = (0, x_0 + \int_0^T z(\tau)\,d\tau - x_T) \in
\mathbb{R}^{2n}$ of the terminal penalty functional $\psi$ (line 284). -/
@[expose] noncomputable def gradPsi {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) (_t : ℝ) :
    StateDeriv n :=
  pairStateDeriv 0 (x₀ + (∫ τ in (0 : ℝ)..T, z τ) - xT)

/-- Definitional characterization of `gradPsi`. -/
lemma gradPsi_def {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) (t : ℝ) :
    gradPsi T x₀ xT z t = pairStateDeriv 0 (x₀ + (∫ τ in (0 : ℝ)..T, z τ) - xT) :=
  rfl

/-- `gradPsi` belongs to $L_2^{2n}[0, T]$. -/
lemma memLp_gradPsi {n : ℕ} (T : ℝ) (x₀ xT : Eucl n) (z : ℝ → Eucl n) :
    MemLp (gradPsi T x₀ xT z) 2 (intervalMeasure T) :=
  ((isPiecewiseContinuousOn_zero T).pair (.of_continuousOn continuousOn_const)).memLp 2

/-- Right-hand directional derivative of $\xi \mapsto \psi(\mathrm{derivPart} \circ \xi)$
(line 284). -/
theorem hasDirDerivRight_psiPenalty {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ xT : Eucl n)
    {z : ℝ → Eucl n} (hz : IsPiecewiseContinuousOn T z)
    {ξ g : ℝ → StateDeriv n} (hξz : (fun t ↦ derivPart (ξ t)) = z)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    HasDirDerivRight (fun η ↦ psiPenalty T x₀ xT (fun t ↦ derivPart (η t))) ξ g
      (l2InnerProd T (gradPsi T x₀ xT z) g) := by
  let h₂ : ℝ → Eucl n := fun t ↦ derivPart (g t)
  let eT : Eucl n := x₀ + (∫ τ in (0 : ℝ)..T, z τ) - xT
  let Ih₂ : Eucl n := ∫ τ in (0 : ℝ)..T, h₂ τ
  have hint_z : IntervalIntegrable z volume 0 T := hz.intervalIntegrable hT
  have hint_h₂ : IntervalIntegrable h₂ volume 0 T := hgz.intervalIntegrable hT
  have h_inner_eq : l2InnerProd T (gradPsi T x₀ xT z) g = ⟪eT, Ih₂⟫_ℝ := by
    rw [l2InnerProd_def]
    have hpt : (fun t ↦ ⟪gradPsi T x₀ xT z t, g t⟫_ℝ) = fun t ↦ ⟪eT, h₂ t⟫_ℝ := by
      funext t
      rw [gradPsi_def, ← pairStateDeriv_statePart_derivPart (g t), inner_pairStateDeriv,
        inner_zero_left, zero_add]
    rw [hpt]
    exact ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ eT) hint_h₂
  rw [h_inner_eq, hasDirDerivRight_def]
  have h_quot : ∀ α : ℝ, α ≠ 0 →
      (psiPenalty T x₀ xT (fun t ↦ derivPart ((ξ + α • g) t)) -
        psiPenalty T x₀ xT (fun t ↦ derivPart (ξ t))) / α =
      ⟪eT, Ih₂⟫_ℝ + (1 / 2 : ℝ) * α * ‖Ih₂‖ ^ 2 := by
    intro α hα
    have h_deriv_sum : (fun t ↦ derivPart ((ξ + α • g) t)) = fun t ↦ z t + α • h₂ t := by
      funext t
      have h_lin : derivPart ((ξ + α • g) t) = derivPart (ξ t) + α • derivPart (g t) := by
        have h1 := pairStateDeriv_add (statePart (ξ t)) (derivPart (ξ t))
          (α • statePart (g t)) (α • derivPart (g t))
        rw [pairStateDeriv_statePart_derivPart, pairStateDeriv_smul,
          pairStateDeriv_statePart_derivPart] at h1
        have h2 := congrArg derivPart h1
        simpa using h2.symm
      rw [h_lin, congrFun hξz t]
    rw [psiPenalty_def, psiPenalty_def, h_deriv_sum, hξz,
      intervalIntegral.integral_add (f := z) (g := fun t ↦ α • h₂ t) hint_z
        ((hgz.smul α).intervalIntegrable hT),
      intervalIntegral.integral_smul]
    have h_vec : x₀ + ((∫ τ in (0 : ℝ)..T, z τ) + α • Ih₂) - xT = eT + α • Ih₂ := by
      dsimp only [eT]
      abel
    rw [h_vec, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm Ih₂ eT]
    simp only [real_inner_self_eq_norm_sq]
    field_simp [hα]
    ring
  have hev : (fun α : ℝ ↦
      (psiPenalty T x₀ xT (fun t ↦ derivPart ((ξ + α • g) t)) -
        psiPenalty T x₀ xT (fun t ↦ derivPart (ξ t))) / α) =ᶠ[𝓝[>] (0 : ℝ)]
      fun α : ℝ ↦ ⟪eT, Ih₂⟫_ℝ + (1 / 2 : ℝ) * α * ‖Ih₂‖ ^ 2 :=
    eventuallyEq_nhdsWithin_of_eqOn fun α (hα : (0 : ℝ) < α) ↦ h_quot α hα.ne'
  rw [Filter.tendsto_congr' hev]
  have hlim : Tendsto (fun α : ℝ ↦ ⟪eT, Ih₂⟫_ℝ + (1 / 2 : ℝ) * α * ‖Ih₂‖ ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (⟪eT, Ih₂⟫_ℝ + (1 / 2 : ℝ) * 0 * ‖Ih₂‖ ^ 2)) :=
    (tendsto_const_nhds.add ((tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds)).mono_left
      nhdsWithin_le_nhds
  simpa using hlim

/-- Functional subdifferentiability of $\xi \mapsto \psi(\mathrm{derivPart} \circ \xi)$
with singleton subdifferential $\{\nabla \psi(z)\}$ (line 284). -/
theorem isFuncSubdiffAt_psiPenalty {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (x₀ xT : Eucl n)
    {z : ℝ → Eucl n} (hz : IsPiecewiseContinuousOn T z)
    {ξ : ℝ → StateDeriv n} (hξz : (fun t ↦ derivPart (ξ t)) = z) :
    IsFuncSubdiffAt T (fun η ↦ psiPenalty T x₀ xT (fun t ↦ derivPart (η t))) ξ
      {toLpProd (memLp_gradPsi T x₀ xT z)} := by
  have hgrad := memLp_gradPsi T x₀ xT z
  refine ⟨singleton_nonempty _, convex_singleton _,
    isCompact_singleton.image (toWeakSpaceCLM ℝ (L2Space n T)).continuous, fun g _ hgz ↦ ?_⟩
  have hsup : sSup ((fun v : L2Space n T ↦ l2InnerProd T v g) '' ({toLpProd hgrad})) =
      l2InnerProd T (gradPsi T x₀ xT z) g := by
    rw [Set.image_singleton, csSup_singleton, l2InnerProd_def, l2InnerProd_def]
    refine intervalIntegral.integral_congr_ae ?_
    have h_coe := (ae_restrict_iff' measurableSet_Icc).mp hgrad.coeFn_toLp
    filter_upwards [h_coe] with t ht ht_Ioc
    rw [Set.uIoc_of_le hT] at ht_Ioc
    rw [toLpProd_def, ht (Set.Ioc_subset_Icc_self ht_Ioc)]
  rw [hsup]
  exact hasDirDerivRight_psiPenalty hT x₀ xT hz hξz hgz


end Papers.arxiv_2205_01093

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Sonntag, Sebastian Peitz, "Fast
   Multiobjective Gradient Methods with Nesterov Acceleration via Inertial Gradient-like
   Systems", arXiv:2207.12707, https://arxiv.org/abs/2207.12707. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.BarbalatSplit
public import PaperLib.Optimization.FirstOrder.InertialOpial
public import Papers.arxiv_2207_12707.Defs

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Asymptotic Analysis of Continuous-Time Inertial Multiobjective Trajectories

This module formalizes the infinite-dimensional continuous-time asymptotic convergence analysis of
the inertial multiobjective gradient-like system `(IMOG')` / `(CP)` on arbitrary real Hilbert
spaces under standard Lean axioms, without any finite-dimensionality restriction:

* Component Lyapunov energy dissipation for both classical twice-differentiable solutions and
  general Carathéodory solutions of `(CP)`.
* Asymptotic component energy limits, `L² ∩ L^∞` velocity bounds, `L^∞` acceleration bounds,
  vanishing velocity norm `‖x'(t)‖ → 0`, asymptotic objective convergence `J (x t) i → E_inf i`,
  and sequential vanishing of minimum-norm convex gradient hull projections
  `metricProj (gradHull J (x (t_k))) 0 → 0`.
* Weak-strong demiclosedness of the convex gradient hull mapping `x ↦ gradHull J x` for smooth
  convex multiobjective problems on arbitrary real Hilbert spaces.
* Continuous-time Opial weak convergence, nonemptiness and weak cluster-point invariance of the
  asymptotic sublevel target set `opialTargetSet`, second-order dissipative differential
  inequality convergence, and weak trajectory convergence `x(t) ⇀ x_inf` to Pareto critical and
  weakly Pareto optimal solutions.

## Main definitions and results

* `Papers.arxiv_2207_12707.imogEnergy_deriv_le_of_isClassicalCPSolution`,
  `antitoneOn_imogEnergy_of_isClassicalCPSolution`, `imogEnergy_ae_deriv_le_of_isCPSolution`,
  `antitoneOn_imogEnergy`: dissipative energy derivative inequality and monotonicity on `[0, +∞)`.
* `Papers.arxiv_2207_12707.exists_tendsto_imogEnergy_of_isCPSolution`,
  `memLp_vel_two_and_top_of_isCPSolution`, `memLp_acc_top_and_tendsto_vel_zero_of_isCPSolution`,
  `exists_seq_tendsto_metricProj_gradHull_zero_of_isCPSolution`,
  `energy_and_velocity_estimates_of_isCPSolution`,
  `energy_and_velocity_estimates_of_isClassicalCPSolution`: asymptotic energy and derivative
  estimates.
* `Papers.arxiv_2207_12707.zero_mem_gradHull_and_isParetoCritical_of_tendsto_toWeakSpace`,
  `zero_mem_gradHull_and_isParetoCritical_of_contDiff_tendsto_toWeakSpace`: weak-strong
  demiclosedness of `gradHull` and Pareto criticality of weak limits.
* `Papers.arxiv_2207_12707.opialTargetSet`, `continuous_opial_weak_convergence`,
  `mem_opialTargetSet_of_tendsto_toWeakSpace`, `nonempty_opialTargetSet_of_isCPSolution`,
  `exists_tendsto_of_dissipative_second_order_ineq`,
  `exists_tendsto_of_classical_dissipative_second_order_ineq`: Opial target set and Lyapunov tools.
* `Papers.arxiv_2207_12707.tendsto_toWeakSpace_paretoCritical_of_isCPSolution`,
  `tendsto_toWeakSpace_paretoCritical_of_isClassicalCPSolution`: weak trajectory convergence to
  Pareto critical and weakly Pareto optimal points.

## Source correspondence

* Section 4, Proposition 4.1, Proposition 4.2, Lemma 4.3, Lemma 4.4 (Opial's Lemma), Proposition
  4.5, Lemma 4.6,
  and Theorem 4.7 in `paper_arXiv.tex`
  (`arXiv:2207.12707`).
-/

public section

namespace Papers.arxiv_2207_12707

open Bornology Filter MeasureTheory Set
open scoped InnerProductSpace Pointwise Topology ENNReal

/-! ### Internal trajectory, calculus, and convex subgradient helpers -/

section PreHilbertHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma derivWithin_Ici_eq_of_hasDerivWithinAt {f v : ℝ → H}
    (hv : ∀ t ≥ 0, HasDerivWithinAt f (v t) (Set.Ici 0) t) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin f (Set.Ici 0) t = v t :=
  (hv t ht).derivWithin (uniqueDiffOn_Ici 0 t ht)

private lemma continuousOn_vel_of_rep {v₀ : H} {v a : ℝ → H}
    (hrep : ∀ T > 0, IntervalIntegrable a volume 0 T ∧
      ∀ t ∈ Set.Icc 0 T, v t = v₀ + ∫ s in (0 : ℝ)..t, a s) :
    ContinuousOn v (Set.Ici 0) := by
  intro t ht
  have hT : 0 < t + 1 := by linarith [mem_Ici.mp ht]
  obtain ⟨ha_int, hrep_T⟩ := hrep (t + 1) hT
  have hac : ODE.IsAbsolutelyContinuousOn v 0 (t + 1) := by
    rw [ODE.isAbsolutelyContinuousOn_iff]
    have hv0 : v 0 = v₀ := by simpa using hrep_T 0 ⟨le_rfl, hT.le⟩
    exact ⟨a, ha_int, fun s hs ↦ hv0.symm ▸ hrep_T s hs⟩
  have hcont_Icc : ContinuousOn v (Set.Icc 0 (t + 1)) := hac.continuousOn hT.le
  have hnhds : Set.Icc 0 (t + 1) ∈ 𝓝[Set.Ici 0] t :=
    mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr
      ⟨Set.Iio (t + 1), Iio_mem_nhds (by linarith), fun s hs ↦ ⟨hs.2, hs.1.le⟩⟩
  exact (hcont_Icc t ⟨ht, by linarith⟩).mono_of_mem_nhdsWithin hnhds

private lemma continuousOn_state_of_hasDerivWithinAt {x v : ℝ → H}
    (hx : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t) :
    ContinuousOn x (Set.Ici 0) :=
  fun t ht ↦ (hx t ht).continuousWithinAt

private lemma hasDerivAt_half_norm_sq {f : ℝ → H} {df : H} {t : ℝ} (hf : HasDerivAt f df t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖f s‖ ^ 2) ⟪f t, df⟫_ℝ t := by
  have hinner : HasDerivAt (fun s ↦ ⟪f s, f s⟫_ℝ) (⟪f t, df⟫_ℝ + ⟪df, f t⟫_ℝ) t :=
    hf.inner ℝ hf
  have hfun : (fun s ↦ (1 / 2 : ℝ) * ‖f s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪f s, f s⟫_ℝ := by
    ext s; rw [real_inner_self_eq_norm_sq]
  rw [hfun]
  convert hinner.const_mul (1 / 2 : ℝ) using 1
  rw [real_inner_comm df (f t)]
  ring

private lemma absolutelyContinuousOnInterval_of_dist_le {g Ψ : ℝ → ℝ} {s t : ℝ}
    (hΨ : AbsolutelyContinuousOnInterval Ψ s t)
    (hdom : ∀ x ∈ uIcc s t, ∀ y ∈ uIcc s t, dist (g x) (g y) ≤ dist (Ψ x) (Ψ y)) :
    AbsolutelyContinuousOnInterval g s t := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hΨ
    (Filter.Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
  filter_upwards [Filter.mem_inf_of_right (Filter.mem_principal_self _)] with E hE
  exact Finset.sum_le_sum fun k hk ↦ hdom _ (hE.1 k hk).1 _ (hE.1 k hk).2

omit [InnerProductSpace ℝ H] in
private lemma aestronglyMeasurable_Ici_of_intervalIntegrable {a : ℝ → H}
    (ha : ∀ T > 0, IntervalIntegrable a volume 0 T) :
    AEStronglyMeasurable a (volume.restrict (Set.Ici 0)) := by
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hcov : Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ioc (0 : ℝ) ((n : ℝ) + 1) := by
    ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ht ↦ ?_, fun ⟨n, hn, _⟩ ↦ hn⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, ht, hn.le.trans (by linarith)⟩
  rw [hcov]
  refine aestronglyMeasurable_iUnion_iff.mpr fun n ↦ ?_
  have hn0 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hn0.le).mp (ha _ hn0)).aestronglyMeasurable

omit [InnerProductSpace ℝ H] in
private lemma tendsto_sum_finset {κ : Type*} (s : Finset κ) {f : κ → ℕ → H} {g : κ → H}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma inner_tendsto_of_strong_of_weak {u w : ℕ → H} {uStar wStar : H}
    (hu : Tendsto u atTop (𝓝 uStar))
    (hw : Tendsto (fun k ↦ toWeakSpace ℝ H (w k)) atTop (𝓝 (toWeakSpace ℝ H wStar))) :
    Tendsto (fun k ↦ ⟪u k, w k⟫_ℝ) atTop (𝓝 ⟪uStar, wStar⟫_ℝ) := by
  obtain ⟨C, hC⟩ := hw.isBounded_range_of_toWeakSpace.exists_norm_le
  set M : ℝ := max C 0
  have hw_le : ∀ k : ℕ, ‖w k‖ ≤ M := fun k ↦
    (by simpa using hC (w k) (mem_range_self k) : ‖w k‖ ≤ C).trans (le_max_left C 0)
  have h1 : Tendsto (fun k ↦ ⟪u k - uStar, w k⟫_ℝ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k ↦ ‖u k - uStar‖ * M) atTop (𝓝 0) := by
      simpa using
        (tendsto_zero_iff_norm_tendsto_zero.mp (tendsto_sub_nhds_zero_iff.mpr hu)).mul_const M
    refine squeeze_zero_norm (fun k ↦ ?_) h0
    calc ‖⟪u k - uStar, w k⟫_ℝ‖ ≤ ‖u k - uStar‖ * ‖w k‖ := norm_inner_le_norm _ _
      _ ≤ ‖u k - uStar‖ * M := mul_le_mul_of_nonneg_left (hw_le k) (norm_nonneg _)
  have h2 : Tendsto (fun k ↦ ⟪uStar, w k⟫_ℝ) atTop (𝓝 ⟪uStar, wStar⟫_ℝ) :=
    (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw) (innerSL ℝ uStar)
  simpa only [inner_sub_left, sub_add_cancel, zero_add] using h1.add h2

end PreHilbertHelpers

section ContinuousAsymptotics

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasDerivAt_comp_gradient {f : H → ℝ} {x : ℝ → H} {dx : H} {t : ℝ}
    (hf : DifferentiableAt ℝ f (x t)) (hx : HasDerivAt x dx t) :
    HasDerivAt (fun s ↦ f (x s)) ⟪gradient f (x t), dx⟫_ℝ t := by
  have hc := hf.hasGradientAt.hasFDerivAt.comp_hasDerivAt t hx
  rwa [InnerProductSpace.toDual_apply_apply] at hc

private lemma hasDerivAt_imogEnergy_pointwise {J : H → ι → ℝ} {i : ι} {x v : ℝ → H}
    {dv : H} {t : ℝ} (hdiff : DifferentiableAt ℝ (fun y ↦ J y i) (x t))
    (hx : HasDerivAt x (v t) t) (hv : HasDerivAt v dv t) :
    HasDerivAt (imogEnergy J i x v) (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, dv⟫_ℝ) t := by
  rw [imogEnergy_def]
  exact (hasDerivAt_comp_gradient hdiff hx).add (hasDerivAt_half_norm_sq hv)

private lemma inner_gradient_add_acc_le_neg_mul_norm_sq [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} (hα : 0 < α) {u v a : H}
    (heq : a + α • v + Optimization.metricProj (gradHull J u) (-a) = 0) (i : ι) :
    ⟪gradient (fun y ↦ J y i) u, v⟫_ℝ + ⟪v, a⟫_ℝ ≤ -α * ‖v‖ ^ 2 := by
  set p : H := Optimization.metricProj (gradHull J u) (-a)
  have hvi := Optimization.inner_sub_metricProj_le_zero (nonempty_gradHull J u)
    (isClosed_gradHull J u) (convex_gradHull J u) (-a) (gradient_mem_gradHull J u i)
  have hp_eq : p = -(a + α • v) := eq_neg_of_add_eq_zero_right heq
  have hsub1 : -a - p = α • v := by rw [hp_eq]; abel
  have hsub2 : gradient (fun y ↦ J y i) u - p = gradient (fun y ↦ J y i) u + a + α • v := by
    rw [hp_eq]; abel
  rw [hsub1, hsub2, real_inner_smul_left, inner_add_right, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm (gradient (fun y ↦ J y i) u) v] at hvi
  have hnonpos : ⟪gradient (fun y ↦ J y i) u, v⟫_ℝ + ⟪v, a⟫_ℝ + α * ‖v‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hvi hα
  linarith

private lemma convex_subgradient_ineq {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (x y : H) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  have hseg : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := fun t ↦ by
    simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • (y - x))) ⟪gradient f x, y - x⟫_ℝ 0 := by
    simpa using hasDerivAt_comp_gradient (by simpa using hdiff x) (hseg 0)
  have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (x + t • (y - x)) - f x)) (𝓝[>] 0)
      (𝓝 ⟪gradient f x, y - x⟫_ℝ) := by
    simpa [smul_eq_mul] using hcomp.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (f (x + t • (y - x)) - f x) ≤ f y - f x := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hpt : (1 - t) • x + t • y = x + t • (y - x) := by module
    have hle := hconv.2 (Set.mem_univ x) (Set.mem_univ y) (sub_nonneg.mpr ht.2.le) ht.1.le
      (sub_add_cancel 1 t)
    rw [hpt] at hle
    simp only [smul_eq_mul] at hle
    have hmul : t * (t⁻¹ * (f (x + t • (y - x)) - f x)) ≤ t * (f y - f x) := by
      rw [mul_inv_cancel_left₀ ht.1.ne']; linarith
    exact le_of_mul_le_mul_left hmul ht.1
  linarith [le_of_tendsto hslope hev]

private lemma inner_gradient_sub_nonneg_of_convexOn {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hdiff : Differentiable ℝ f) (x y : H) :
    0 ≤ ⟪gradient f y - gradient f x, y - x⟫_ℝ := by
  have h1 := convex_subgradient_ineq hconv hdiff x y
  have h2 := convex_subgradient_ineq hconv hdiff y x
  have h3 : ⟪gradient f y, x - y⟫_ℝ = -⟪gradient f y, y - x⟫_ℝ := by
    rw [← neg_sub y x, inner_neg_right]
  rw [inner_sub_left]; linarith

/-! ### Proposition 4.1: Dissipative Lyapunov energy property -/

/-- Classical dissipative energy inequality: along any twice-differentiable solution of `(CP)` with
damping `0 < α` and differentiable objective components, for every `t > 0` the component energy
`imogEnergy J i x (derivWithin x (Set.Ici 0))` is differentiable at `t` with derivative bounded
above by `-α * ‖derivWithin x (Set.Ici 0) t‖ ^ 2`. -/
theorem imogEnergy_deriv_le_of_isClassicalCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    (hsol : IsClassicalCPSolution J α x₀ v₀ x) (i : ι) {t : ℝ} (ht : 0 < t) :
    let v := derivWithin x (Set.Ici 0)
    HasDerivAt (imogEnergy J i x v)
      (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, deriv v t⟫_ℝ) t ∧
      deriv (imogEnergy J i x v) t ≤ -α * ‖v t‖ ^ 2 := by
  intro v
  obtain ⟨_, v₁, a₁, _, _, _, hx_within, hx_deriv, _, hv₁_deriv, heq⟩ :=
    isClassicalCPSolution_iff.mp hsol
  have hv_eq_Ici : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  have hv_nhds : v =ᶠ[𝓝 t] v₁ :=
    Filter.eventuallyEq_iff_exists_mem.mpr ⟨Set.Ioi 0, Ioi_mem_nhds ht, fun s hs ↦ hv_eq_Ici hs.le⟩
  have hv_t : v t = v₁ t := hv_eq_Ici ht.le
  have hv_deriv_t : HasDerivAt v (a₁ t) t := (hv₁_deriv t ht).congr_of_eventuallyEq hv_nhds
  have ha_t : deriv v t = a₁ t := hv_deriv_t.deriv
  have hE_deriv : HasDerivAt (imogEnergy J i x v)
      (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, deriv v t⟫_ℝ) t := by
    rw [ha_t]
    exact hasDerivAt_imogEnergy_pointwise (hdiff i (x t)) (hv_t ▸ hx_deriv t ht) hv_deriv_t
  refine ⟨hE_deriv, ?_⟩
  rw [hE_deriv.deriv, ha_t, hv_t]
  exact inner_gradient_add_acc_le_neg_mul_norm_sq hα (heq t ht) i

/-- Monotonicity of the component energy along any classical solution of `(CP)` with `0 < α`. -/
theorem antitoneOn_imogEnergy_of_isClassicalCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    (hsol : IsClassicalCPSolution J α x₀ v₀ x) (i : ι) :
    AntitoneOn (imogEnergy J i x (derivWithin x (Set.Ici 0))) (Set.Ici 0) := by
  set v := derivWithin x (Set.Ici 0)
  obtain ⟨_, v₁, _, _, hv₁_cont, _, hx_within, _, _, _, _⟩ :=
    isClassicalCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  have hv_cont : ContinuousOn v (Set.Ici 0) := hv₁_cont.congr hv_eq
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_state_of_hasDerivWithinAt hx_within
  have hE_cont : ContinuousOn (imogEnergy J i x v) (Set.Ici 0) := by
    rw [imogEnergy_def]
    exact ((hdiff i).continuous.comp_continuousOn hx_cont).add
      (continuousOn_const.mul (hv_cont.norm.pow 2))
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hE_cont (fun t ht ↦ ?_) (fun t ht ↦ ?_)
  · rw [interior_Ici] at ht
    exact (imogEnergy_deriv_le_of_isClassicalCPSolution hα hdiff hsol i ht).1.differentiableAt
      |>.differentiableWithinAt
  · rw [interior_Ici] at ht
    have hle := (imogEnergy_deriv_le_of_isClassicalCPSolution hα hdiff hsol i ht).2
    linarith [mul_nonneg hα.le (sq_nonneg ‖v t‖)]

private lemma ae_Ioi_hasDerivAt_vel_and_cp_eq {J : H → ι → ℝ} {α : ℝ} {x v v₁ a₁ : ℝ → H}
    (hv_eq : EqOn v v₁ (Set.Ici 0))
    (hae_Ioi : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      HasDerivAt v₁ (a₁ t) t ∧
        a₁ t + α • v₁ t + Optimization.metricProj (gradHull J (x t)) (-a₁ t) = 0) :
    ∀ᵐ t ∂volume.restrict (Set.Ioi 0), 0 < t ∧ HasDerivAt v (a₁ t) t ∧ v t = v₁ t ∧
      a₁ t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t) = 0 := by
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_Ioi ⊢
  filter_upwards [hae_Ioi] with t ht ht_pos
  rcases ht ht_pos with ⟨hv₁_d, heq_t⟩
  have hv_nhds : v =ᶠ[𝓝 t] v₁ :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Set.Ioi 0, Ioi_mem_nhds ht_pos, fun s hs ↦ hv_eq hs.le⟩
  have hv_t : v t = v₁ t := hv_eq ht_pos.le
  exact ⟨ht_pos, hv₁_d.congr_of_eventuallyEq hv_nhds, hv_t, hv_t.symm ▸ heq_t⟩

/-- Carathéodory dissipative energy property: along any `IsCPSolution` with `0 < α`, differentiable
objectives, and continuous coordinate gradients, each component energy
`imogEnergy J i x (derivWithin x (Set.Ici 0))` is locally absolutely continuous on `[0, +∞)`,
satisfies the dissipative derivative bound almost everywhere on `(0, +∞)`, and obeys the integral
dissipation inequality `E_i(t) - E_i(s) ≤ -α * ∫ τ in s..t, ‖v τ‖ ^ 2` for `0 ≤ s ≤ t`. -/
theorem imogEnergy_ae_deriv_le_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    (hgrad_cont : ∀ i, Continuous (gradient (fun y ↦ J y i)))
    (hsol : IsCPSolution J α x₀ v₀ x) (i : ι) :
    let v := derivWithin x (Set.Ici 0)
    (∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval (imogEnergy J i x v) a b) ∧
      (∀ᵐ t ∂volume.restrict (Set.Ioi 0),
        HasDerivAt (imogEnergy J i x v)
          (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, deriv v t⟫_ℝ) t ∧
          deriv (imogEnergy J i x v) t ≤ -α * ‖v t‖ ^ 2) ∧
      ∀ s t, 0 ≤ s → s ≤ t →
        imogEnergy J i x v t - imogEnergy J i x v s ≤ -α * ∫ τ in s..t, ‖v τ‖ ^ 2 := by
  intro v
  obtain ⟨_, v₁, a₁, _, hx_within, hx_deriv, hrep, hae_Ioi⟩ := isCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  have hv_cont : ContinuousOn v (Set.Ici 0) := (continuousOn_vel_of_rep hrep).congr hv_eq
  have hx_cont : ContinuousOn x (Set.Ici 0) := continuousOn_state_of_hasDerivWithinAt hx_within
  have hac_energy : ∀ s t, 0 ≤ s → s ≤ t →
      AbsolutelyContinuousOnInterval (imogEnergy J i x v) s t := by
    intro s t hs hst
    have hsub : uIcc s t ⊆ Set.Ici 0 := by
      rw [uIcc_of_le hst]; exact fun r hr ↦ hs.trans hr.1
    have hJ_cont : ContinuousOn (fun r ↦ J (x r) i) (uIcc s t) :=
      ((hdiff i).continuous.comp_continuousOn hx_cont).mono hsub
    have hdJ_cont : ContinuousOn (fun r ↦ ⟪gradient (fun y ↦ J y i) (x r), v r⟫_ℝ) (uIcc s t) :=
      ContinuousOn.inner ((hgrad_cont i).comp_continuousOn (hx_cont.mono hsub))
        (hv_cont.mono hsub)
    have hJ_ac : AbsolutelyContinuousOnInterval (fun r ↦ J (x r) i) s t := by
      refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable (s := ∅)
        hJ_cont countable_empty (fun r hr ↦ ?_) hdJ_cont.intervalIntegrable
      rw [min_eq_left hst] at hr
      have hr_pos : 0 < r := hs.trans_lt hr.1.1
      exact hasDerivAt_comp_gradient (hdiff i (x r)) (hv_eq hr_pos.le ▸ hx_deriv r hr_pos)
    have hT : 0 < t + 1 := by linarith
    obtain ⟨ha₁_int, hrep_T⟩ := hrep (t + 1) hT
    obtain ⟨M_v, hM_v_nn, hM_v⟩ : ∃ M_v ≥ 0, ∀ r ∈ Set.Icc s t, ‖v r‖ ≤ M_v := by
      obtain ⟨C, hC⟩ := (isCompact_Icc.image_of_continuousOn
        (hv_cont.mono (uIcc_of_le hst ▸ hsub))).isBounded.exists_norm_le
      refine ⟨max C 0, le_max_right _ _, fun r hr ↦ ?_⟩
      have h1 : ‖v r‖ ≤ C := by simpa using hC (v r) ⟨r, hr, rfl⟩
      exact h1.trans (le_max_left _ _)
    have hΨ_int : IntervalIntegrable (fun u ↦ M_v * ‖a₁ u‖) volume s t := by
      have ha_st : IntervalIntegrable a₁ volume s t :=
        ha₁_int.mono_set (by
          rw [uIcc_of_le hst, uIcc_of_le hT.le]
          exact fun u hu ↦ ⟨hs.trans hu.1, hu.2.trans (by linarith)⟩)
      exact ha_st.norm.const_mul M_v
    let Ψ : ℝ → ℝ := fun r ↦ ∫ u in s..r, M_v * ‖a₁ u‖
    have hΨ_ac : AbsolutelyContinuousOnInterval Ψ s t :=
      hΨ_int.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    have hkin_bound : ∀ r₁ ∈ Set.Icc s t, ∀ r₂ ∈ Set.Icc s t, r₁ ≤ r₂ →
        dist ((1 / 2 : ℝ) * ‖v r₁‖ ^ 2) ((1 / 2 : ℝ) * ‖v r₂‖ ^ 2) ≤ dist (Ψ r₁) (Ψ r₂) := by
      intro r₁ hr₁ r₂ hr₂ hr12
      have hr₁0 : 0 ≤ r₁ := hs.trans hr₁.1
      have hr₂0 : 0 ≤ r₂ := hs.trans hr₂.1
      have hint1 : IntervalIntegrable a₁ volume 0 r₁ :=
        ha₁_int.mono_set (by
          rw [uIcc_of_le hr₁0, uIcc_of_le hT.le]
          exact fun u hu ↦ ⟨hu.1, hu.2.trans (hr₁.2.trans (by linarith))⟩)
      have hint12 : IntervalIntegrable a₁ volume r₁ r₂ :=
        ha₁_int.mono_set (by
          rw [uIcc_of_le hr12, uIcc_of_le hT.le]
          exact fun u hu ↦ ⟨hr₁0.trans hu.1, hu.2.trans (hr₂.2.trans (by linarith))⟩)
      have hv_diff : v r₂ - v r₁ = ∫ u in r₁..r₂, a₁ u := by
        rw [hv_eq hr₁0, hv_eq hr₂0, hrep_T r₁ ⟨hr₁0, hr₁.2.trans (by linarith)⟩,
          hrep_T r₂ ⟨hr₂0, hr₂.2.trans (by linarith)⟩, add_sub_add_left_eq_sub]
        exact sub_eq_iff_eq_add'.mpr
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint12).symm
      have hΨ_diff : Ψ r₂ - Ψ r₁ = ∫ u in r₁..r₂, M_v * ‖a₁ u‖ := by
        have hΨ1 : IntervalIntegrable (fun u ↦ M_v * ‖a₁ u‖) volume s r₁ :=
          hΨ_int.mono_set (by
            rw [uIcc_of_le hr₁.1, uIcc_of_le hst]
            exact fun u hu ↦ ⟨hu.1, hu.2.trans hr₁.2⟩)
        have hΨ12 : IntervalIntegrable (fun u ↦ M_v * ‖a₁ u‖) volume r₁ r₂ :=
          hΨ_int.mono_set (by
            rw [uIcc_of_le hr12, uIcc_of_le hst]
            exact fun u hu ↦ ⟨hr₁.1.trans hu.1, hu.2.trans hr₂.2⟩)
        exact sub_eq_iff_eq_add'.mpr
          (intervalIntegral.integral_add_adjacent_intervals hΨ1 hΨ12).symm
      have hdist_kin : dist ((1 / 2 : ℝ) * ‖v r₁‖ ^ 2) ((1 / 2 : ℝ) * ‖v r₂‖ ^ 2) ≤
          M_v * ‖v r₂ - v r₁‖ := by
        rw [Real.dist_eq]
        have hsq : |(1 / 2 : ℝ) * ‖v r₁‖ ^ 2 - (1 / 2 : ℝ) * ‖v r₂‖ ^ 2| =
            (1 / 2 : ℝ) * (‖v r₁‖ + ‖v r₂‖) * |‖v r₁‖ - ‖v r₂‖| := by
          have hfac : (1 / 2 : ℝ) * ‖v r₁‖ ^ 2 - (1 / 2 : ℝ) * ‖v r₂‖ ^ 2 =
              ((1 / 2 : ℝ) * (‖v r₁‖ + ‖v r₂‖)) * (‖v r₁‖ - ‖v r₂‖) := by ring
          rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
        rw [hsq]
        have hsum_le : (1 / 2 : ℝ) * (‖v r₁‖ + ‖v r₂‖) ≤ M_v := by
          linarith [hM_v r₁ hr₁, hM_v r₂ hr₂]
        have hdiff_le : |‖v r₁‖ - ‖v r₂‖| ≤ ‖v r₂ - v r₁‖ := by
          rw [norm_sub_rev]; exact abs_norm_sub_norm_le (v r₁) (v r₂)
        exact mul_le_mul hsum_le hdiff_le (abs_nonneg _) hM_v_nn
      have hint_le : M_v * ‖v r₂ - v r₁‖ ≤ Ψ r₂ - Ψ r₁ := by
        rw [hv_diff, hΨ_diff, intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.norm_integral_le_integral_norm hr12) hM_v_nn
      exact (hdist_kin.trans hint_le).trans
        (by rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _)
    have hkin_ac : AbsolutelyContinuousOnInterval (fun r ↦ (1 / 2 : ℝ) * ‖v r‖ ^ 2) s t := by
      refine absolutelyContinuousOnInterval_of_dist_le hΨ_ac fun r₁ hr₁ r₂ hr₂ ↦ ?_
      rw [uIcc_of_le hst] at hr₁ hr₂
      rcases le_total r₁ r₂ with h12 | h21
      · exact hkin_bound r₁ hr₁ r₂ hr₂ h12
      · rw [dist_comm, dist_comm (Ψ r₁)]
        exact hkin_bound r₂ hr₂ r₁ hr₁ h21
    rw [imogEnergy_def]
    exact hJ_ac.add hkin_ac
  have hae_dissip : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      HasDerivAt (imogEnergy J i x v)
        (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, deriv v t⟫_ℝ) t ∧
        deriv (imogEnergy J i x v) t ≤ -α * ‖v t‖ ^ 2 := by
    filter_upwards [ae_Ioi_hasDerivAt_vel_and_cp_eq hv_eq hae_Ioi] with
      t ⟨ht_pos, hv_d, hv_t, heq_t⟩
    have ha_t : deriv v t = a₁ t := hv_d.deriv
    have hEd : HasDerivAt (imogEnergy J i x v)
        (⟪gradient (fun y ↦ J y i) (x t), v t⟫_ℝ + ⟪v t, deriv v t⟫_ℝ) t := by
      rw [ha_t]
      exact hasDerivAt_imogEnergy_pointwise (hdiff i (x t)) (hv_t ▸ hx_deriv t ht_pos) hv_d
    refine ⟨hEd, ?_⟩
    rw [hEd.deriv, ha_t]
    exact inner_gradient_add_acc_le_neg_mul_norm_sq hα heq_t i
  refine ⟨hac_energy, hae_dissip, fun s t hs hst ↦ ?_⟩
  have hE_ac := hac_energy s t hs hst
  have hae_unres : ∀ᵐ τ, τ ∈ uIoc s t →
      HasDerivAt (imogEnergy J i x v)
        (⟪gradient (fun y ↦ J y i) (x τ), v τ⟫_ℝ + ⟪v τ, deriv v τ⟫_ℝ) τ ∧
        deriv (imogEnergy J i x v) τ ≤ -α * ‖v τ‖ ^ 2 := by
    have hae_open := (ae_restrict_iff' measurableSet_Ioi).mp hae_dissip
    filter_upwards [hae_open] with τ hτ hmem
    rw [uIoc_of_le hst] at hmem
    exact hτ (hs.trans_lt hmem.1)
  have hae_deriv : ∀ᵐ τ, τ ∈ uIoc s t →
      HasDerivAt (imogEnergy J i x v)
        (⟪gradient (fun y ↦ J y i) (x τ), v τ⟫_ℝ + ⟪v τ, deriv v τ⟫_ℝ) τ :=
    hae_unres.mono fun τ hτ hmem ↦ (hτ hmem).1
  have hftc := hE_ac.integral_eq_sub_of_ae_hasDerivAt hae_deriv
  have hv_sq_int : IntervalIntegrable (fun τ ↦ -α * ‖v τ‖ ^ 2) volume s t := by
    have hsub : uIcc s t ⊆ Set.Ici 0 := by rw [uIcc_of_le hst]; exact fun r hr ↦ hs.trans hr.1
    exact (continuousOn_const.mul ((hv_cont.mono hsub).norm.pow 2)).intervalIntegrable
  have hae_le_Ioc : ∀ᵐ τ ∂volume.restrict (Set.Ioc s t),
      ⟪gradient (fun y ↦ J y i) (x τ), v τ⟫_ℝ + ⟪v τ, deriv v τ⟫_ℝ ≤ -α * ‖v τ‖ ^ 2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [hae_unres] with τ hτ hmem
    have h := hτ (by rwa [uIoc_of_le hst])
    exact h.1.deriv ▸ h.2
  have hae_le_Icc : ∀ᵐ τ ∂volume.restrict (Set.Icc s t),
      ⟪gradient (fun y ↦ J y i) (x τ), v τ⟫_ℝ + ⟪v τ, deriv v τ⟫_ℝ ≤ -α * ‖v τ‖ ^ 2 := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [← hftc, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_ae_restrict hst
    (hE_ac.intervalIntegrable_of_ae_hasDerivAt hae_deriv) hv_sq_int hae_le_Icc

/-- Monotonicity of the component energy `imogEnergy J i x (derivWithin x (Set.Ici 0))` on
`[0, +∞)` along any Carathéodory solution of `(CP)` with `0 < α` and `HasBoundedSetLipschitzGrad J`.
-/
theorem antitoneOn_imogEnergy [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (i : ι) :
    AntitoneOn (imogEnergy J i x (derivWithin x (Set.Ici 0))) (Set.Ici 0) := by
  intro s hs t ht hst
  have hdec := (imogEnergy_ae_deriv_le_of_isCPSolution hα
    (hasBoundedSetLipschitzGrad_iff.mp hJ).1 hJ.continuous_gradient hsol i).2.2 s t hs hst
  have hint_nn : 0 ≤ ∫ τ in s..t, ‖derivWithin x (Set.Ici 0) τ‖ ^ 2 :=
    intervalIntegral.integral_nonneg hst fun _ _ ↦ sq_nonneg _
  linarith [mul_nonneg hα.le hint_nn]

/-! ### Proposition 4.2: Asymptotic energy and velocity estimates -/

/-- Existence of a finite asymptotic limit `E_inf` for every component energy along a bounded
solution of `(CP)` under bounded-set Lipschitz gradients. -/
theorem exists_tendsto_imogEnergy_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) (i : ι) :
    ∃ E_inf : ℝ, Tendsto (imogEnergy J i x (derivWithin x (Set.Ici 0))) atTop (𝓝 E_inf) := by
  set v := derivWithin x (Set.Ici 0)
  set E := imogEnergy J i x v
  have hanti : AntitoneOn E (Set.Ici 0) := antitoneOn_imogEnergy hα hJ hsol i
  obtain ⟨C_J, hC_J⟩ := (hJ.isBounded_image_of_isBounded hbdd i).exists_norm_le
  have hlow : ∀ t ≥ 0, -C_J ≤ E t := fun t ht ↦ by
    have hmem : J (x t) i ∈ (fun y ↦ J y i) '' (x '' Set.Ici 0) := ⟨x t, ⟨t, ht, rfl⟩, rfl⟩
    have habs : |J (x t) i| ≤ C_J := by simpa using hC_J _ hmem
    have hJ_le : -C_J ≤ J (x t) i := neg_le_of_abs_le habs
    have hE_eq : E t = J (x t) i + (1 / 2 : ℝ) * ‖v t‖ ^ 2 := imogEnergy_apply J i x v t
    linarith [sq_nonneg ‖v t‖]
  let g : ℝ → ℝ := fun t ↦ E (max t 0)
  have hg_anti : Antitone g := fun t₁ t₂ ht12 ↦
    hanti (le_max_right t₁ 0) (le_max_right t₂ 0) (max_le_max_right 0 ht12)
  have hg_bdd : BddBelow (Set.range g) :=
    ⟨-C_J, by rintro _ ⟨t, rfl⟩; exact hlow _ (le_max_right _ _)⟩
  refine ⟨⨅ t, g t, (tendsto_atTop_ciInf hg_anti hg_bdd).congr' ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  simp [g, max_eq_left ht]

/-- `L² ∩ L^∞` velocity regularity on `[0, +∞)` along any bounded solution of `(CP)` with `0 < α`
and bounded-set Lipschitz gradients. -/
theorem memLp_vel_two_and_top_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    let v := derivWithin x (Set.Ici 0)
    MemLp v 2 (volume.restrict (Set.Ici 0)) ∧
      MemLp v ∞ (volume.restrict (Set.Ici 0)) ∧
      IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Ici 0) volume ∧
      ∃ M_v ≥ 0, ∀ t ≥ 0, ‖v t‖ ≤ M_v := by
  intro v
  obtain ⟨_, v₁, _, _, hx_within, _, hrep, _⟩ := isCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  have hv_cont : ContinuousOn v (Set.Ici 0) := (continuousOn_vel_of_rep hrep).congr hv_eq
  have hv_aesm : AEStronglyMeasurable v (volume.restrict (Set.Ici 0)) :=
    hv_cont.aestronglyMeasurable measurableSet_Ici
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨C_J, hC_J⟩ := (hJ.isBounded_image_of_isBounded hbdd i₀).exists_norm_le
  have hJ_low : ∀ t ≥ 0, -C_J ≤ J (x t) i₀ := fun t ht ↦
    neg_le_of_abs_le (by simpa using hC_J _ ⟨x t, ⟨t, ht, rfl⟩, rfl⟩)
  have hdissip := (imogEnergy_ae_deriv_le_of_isCPSolution hα
    (hasBoundedSetLipschitzGrad_iff.mp hJ).1 hJ.continuous_gradient hsol i₀).2.2
  set B : ℝ := max (imogEnergy J i₀ x v 0 + C_J) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  set M_v : ℝ := Real.sqrt (2 * B)
  have hM_v_nn : 0 ≤ M_v := Real.sqrt_nonneg _
  have hv_bound : ∀ t ≥ 0, ‖v t‖ ≤ M_v := fun t ht ↦ by
    have hanti := antitoneOn_imogEnergy hα hJ hsol i₀ (le_rfl : (0 : ℝ) ≤ 0) ht ht
    have hE_t := imogEnergy_apply J i₀ x v t
    have hsq_le : ‖v t‖ ^ 2 ≤ 2 * B := by
      have h1 : imogEnergy J i₀ x v 0 + C_J ≤ B := le_max_left _ _
      linarith [hJ_low t ht]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_sq (norm_nonneg _)] at hsqrt
  have hmem_top : MemLp v ∞ (volume.restrict (Set.Ici 0)) :=
    MeasureTheory.memLp_top_of_bound hv_aesm M_v
      (ae_restrict_of_forall_mem measurableSet_Ici fun t ht ↦ hv_bound t ht)
  have hv_sq_int : IntegrableOn (fun t ↦ ‖v t‖ ^ 2) (Set.Ici 0) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    have hv_ii : ∀ n : ℕ, IntervalIntegrable (fun t ↦ ‖v t‖ ^ 2) volume 0 (n : ℝ) := fun n ↦
      ((hv_cont.mono (fun _ hτ ↦ hτ.1 : Set.Icc (0 : ℝ) (n : ℝ) ⊆ Set.Ici 0)).norm.pow 2)
        |>.intervalIntegrable_of_Icc (Nat.cast_nonneg n)
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (α⁻¹ * B) 0
      (b := fun n : ℕ ↦ (n : ℝ)) (l := atTop)
      (fun n ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg n)).mp (hv_ii n))
      tendsto_natCast_atTop_atTop (Filter.Eventually.of_forall fun n ↦ ?_)
    have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hnorm_eq : (∫ τ in (0 : ℝ)..(n : ℝ), ‖‖v τ‖ ^ 2‖) = ∫ τ in (0 : ℝ)..(n : ℝ), ‖v τ‖ ^ 2 :=
      intervalIntegral.integral_congr fun τ _ ↦ Real.norm_of_nonneg (sq_nonneg _)
    rw [hnorm_eq]
    have hd := hdissip 0 n le_rfl hn
    have hlow_n : -C_J ≤ imogEnergy J i₀ x v n := by
      rw [imogEnergy_apply]; linarith [hJ_low n hn, sq_nonneg ‖v n‖]
    have hB1 : imogEnergy J i₀ x v 0 + C_J ≤ B := le_max_left _ _
    have hα_mul : α * ∫ τ in (0 : ℝ)..(n : ℝ), ‖v τ‖ ^ 2 ≤ B := by linarith
    exact (le_inv_mul_iff₀ hα).mpr hα_mul
  have hmem_two : MemLp v 2 (volume.restrict (Set.Ici 0)) := by
    refine (MeasureTheory.integrable_norm_rpow_iff hv_aesm (by norm_num) (by norm_num)).mp ?_
    simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hv_sq_int.integrable
  exact ⟨hmem_two, hmem_top, hv_sq_int, M_v, hM_v_nn, hv_bound⟩

private lemma uniform_gradHull_bound_of_isBounded [Finite ι] {J : H → ι → ℝ}
    (hJ : HasBoundedSetLipschitzGrad J) {x : ℝ → H} (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    ∃ M_g ≥ 0, ∀ t ≥ 0, ∀ ξ ∈ gradHull J (x t), ‖ξ‖ ≤ M_g := by
  cases nonempty_fintype ι
  rcases isEmpty_or_nonempty ι with hEmpty | hne
  · refine ⟨0, le_rfl, fun t _ ξ hξ ↦ ?_⟩
    rw [gradHull_apply] at hξ
    simp [Set.range_eq_empty] at hξ
  · obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : H)
    set R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right R 0
    have hsub : x '' Set.Ici 0 ⊆ Metric.closedBall (0 : H) R' :=
      hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
    obtain ⟨L, hL_nn, hLip⟩ :=
      (hasBoundedSetLipschitzGrad_iff.mp hJ).2 (Metric.closedBall (0 : H) R')
        Metric.isBounded_closedBall
    set G₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun i ↦ ‖gradient (fun y ↦ J y i) 0‖
    obtain ⟨i₀⟩ := hne
    have hG₀_nn : 0 ≤ G₀ := (norm_nonneg (gradient (fun y ↦ J y i₀) 0)).trans
      (Finset.le_sup' (fun i ↦ ‖gradient (fun y ↦ J y i) 0‖) (Finset.mem_univ i₀))
    refine ⟨G₀ + L * R', by positivity, fun t ht ξ hξ ↦ ?_⟩
    obtain ⟨θ, hθ, rfl⟩ := mem_gradHull_iff_simplex.mp hξ
    have hθ_u := mem_unitSimplex_iff.mp hθ
    have hx_mem : x t ∈ Metric.closedBall (0 : H) R' := hsub ⟨t, ht, rfl⟩
    have h0_mem : (0 : H) ∈ Metric.closedBall (0 : H) R' := Metric.mem_closedBall_self hR'_nn
    have hcoord : ∀ i : ι, ‖gradient (fun y ↦ J y i) (x t)‖ ≤ G₀ + L * R' := fun i ↦ by
      have hlip_i := hLip i (x t) hx_mem 0 h0_mem
      rw [sub_zero] at hlip_i
      have hx_norm : ‖x t‖ ≤ R' := by simpa [dist_zero_right] using hx_mem
      have hG_i : ‖gradient (fun y ↦ J y i) 0‖ ≤ G₀ :=
        Finset.le_sup' (fun j ↦ ‖gradient (fun y ↦ J y j) 0‖) (Finset.mem_univ i)
      calc ‖gradient (fun y ↦ J y i) (x t)‖
          ≤ ‖gradient (fun y ↦ J y i) 0‖ +
              ‖gradient (fun y ↦ J y i) (x t) - gradient (fun y ↦ J y i) 0‖ :=
            norm_le_insert' _ _
        _ ≤ G₀ + L * ‖x t‖ := by linarith
        _ ≤ G₀ + L * R' := by gcongr
    calc ‖∑ i, θ i • gradient (fun y ↦ J y i) (x t)‖
        ≤ ∑ i, ‖θ i • gradient (fun y ↦ J y i) (x t)‖ := norm_sum_le _ _
      _ = ∑ i, θ i * ‖gradient (fun y ↦ J y i) (x t)‖ := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [norm_smul, Real.norm_of_nonneg (hθ_u.1 i)]
      _ ≤ ∑ i, θ i * (G₀ + L * R') :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord i) (hθ_u.1 i)
      _ = G₀ + L * R' := by rw [← Finset.sum_mul, hθ_u.2, one_mul]

private lemma exists_acc_bound_and_lipschitz_vel [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    let v := derivWithin x (Set.Ici 0)
    (∃ M_a ≥ 0, (∀ᵐ t ∂volume.restrict (Set.Ici 0), ‖deriv v t‖ ≤ M_a) ∧
      LipschitzOnWith (Real.toNNReal M_a) v (Set.Ici 0)) ∧
      MemLp (deriv v) ∞ (volume.restrict (Set.Ici 0)) := by
  intro v
  obtain ⟨_, _, _, M_v, hM_v_nn, hv_bound⟩ := memLp_vel_two_and_top_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨M_g, hM_g_nn, hg_bound⟩ := uniform_gradHull_bound_of_isBounded hJ hbdd
  obtain ⟨_, v₁, a₁, _, hx_within, _, hrep, hae_Ioi⟩ := isCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  set M_a : ℝ := α * M_v + M_g
  have hM_a_nn : 0 ≤ M_a := by positivity
  have ha₁_aesm : AEStronglyMeasurable a₁ (volume.restrict (Set.Ici 0)) :=
    aestronglyMeasurable_Ici_of_intervalIntegrable fun T hT ↦ (hrep T hT).1
  have hae_eq_and_bound : ∀ᵐ t ∂volume.restrict (Set.Ioi 0),
      deriv v t = a₁ t ∧ ‖a₁ t‖ ≤ M_a := by
    filter_upwards [ae_Ioi_hasDerivAt_vel_and_cp_eq hv_eq hae_Ioi] with
      t ⟨ht_pos, hv_d, _, heq_t⟩
    have hp_mem : Optimization.metricProj (gradHull J (x t)) (-a₁ t) ∈ gradHull J (x t) :=
      Optimization.metricProj_mem (nonempty_gradHull J (x t)) (isClosed_gradHull J (x t))
        (convex_gradHull J (x t)) (-a₁ t)
    have ha_eq_neg : a₁ t = -(α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)) := by
      calc a₁ t = (a₁ t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)) -
            (α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)) := by abel
        _ = -(α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)) := by
            rw [heq_t, zero_sub]
    have ha_le : ‖a₁ t‖ ≤ M_a := by
      rw [ha_eq_neg, norm_neg]
      calc ‖α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)‖
          ≤ ‖α • v t‖ + ‖Optimization.metricProj (gradHull J (x t)) (-a₁ t)‖ := norm_add_le _ _
        _ = α * ‖v t‖ + ‖Optimization.metricProj (gradHull J (x t)) (-a₁ t)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hα.le]
        _ ≤ α * M_v + M_g := add_le_add
            (mul_le_mul_of_nonneg_left (hv_bound t ht_pos.le) hα.le) (hg_bound t ht_pos.le _ hp_mem)
    exact ⟨hv_d.deriv, ha_le⟩
  have hae_Ici : ∀ᵐ t ∂volume.restrict (Set.Ici 0), deriv v t = a₁ t ∧ ‖a₁ t‖ ≤ M_a := by
    rwa [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hdv_aesm : AEStronglyMeasurable (deriv v) (volume.restrict (Set.Ici 0)) :=
    ha₁_aesm.congr (hae_Ici.mono fun _ h ↦ h.1.symm)
  have hdv_bound : ∀ᵐ t ∂volume.restrict (Set.Ici 0), ‖deriv v t‖ ≤ M_a :=
    hae_Ici.mono fun _ h ↦ h.1 ▸ h.2
  have hmem_top : MemLp (deriv v) ∞ (volume.restrict (Set.Ici 0)) :=
    MeasureTheory.memLp_top_of_bound hdv_aesm M_a hdv_bound
  have hlip_v : LipschitzOnWith (Real.toNNReal M_a) v (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    have hle_ordered : ∀ r₁ ∈ Set.Ici (0 : ℝ), ∀ r₂ ∈ Set.Ici (0 : ℝ), r₁ ≤ r₂ →
        dist (v r₁) (v r₂) ≤ M_a * (r₂ - r₁) := by
      intro r₁ hr₁ r₂ hr₂ hr12
      have hT : 0 < r₂ + 1 := by linarith [mem_Ici.mp hr₂]
      obtain ⟨ha₁_int, hrep_T⟩ := hrep (r₂ + 1) hT
      have hint1 : IntervalIntegrable a₁ volume 0 r₁ :=
        ha₁_int.mono_set (by
          rw [uIcc_of_le hr₁, uIcc_of_le hT.le]
          exact fun u hu ↦ ⟨hu.1, hu.2.trans (hr12.trans (by linarith))⟩)
      have hint12 : IntervalIntegrable a₁ volume r₁ r₂ :=
        ha₁_int.mono_set (by
          rw [uIcc_of_le hr12, uIcc_of_le hT.le]
          exact fun u hu ↦ ⟨hr₁.trans hu.1, hu.2.trans (by linarith)⟩)
      have hv_diff : v r₂ - v r₁ = ∫ u in r₁..r₂, a₁ u := by
        rw [hv_eq hr₁, hv_eq hr₂, hrep_T r₁ ⟨hr₁, hr12.trans (by linarith)⟩,
          hrep_T r₂ ⟨hr₂, by linarith⟩, add_sub_add_left_eq_sub]
        exact sub_eq_iff_eq_add'.mpr
          (intervalIntegral.integral_add_adjacent_intervals hint1 hint12).symm
      have hae_sub : ∀ᵐ u ∂volume.restrict (Set.Icc r₁ r₂), ‖a₁ u‖ ≤ M_a :=
        (ae_restrict_of_ae_restrict_of_subset
          (fun u (hu : u ∈ Set.Icc r₁ r₂) ↦ hr₁.trans hu.1) hae_Ici).mono fun _ h ↦ h.2
      rw [dist_eq_norm, norm_sub_rev, hv_diff]
      calc ‖∫ u in r₁..r₂, a₁ u‖
          ≤ ∫ u in r₁..r₂, ‖a₁ u‖ := intervalIntegral.norm_integral_le_integral_norm hr12
        _ ≤ ∫ _ in r₁..r₂, M_a := intervalIntegral.integral_mono_ae_restrict hr12
            hint12.norm intervalIntegrable_const hae_sub
        _ = M_a * (r₂ - r₁) := by simp [mul_comm]
    rw [Real.coe_toNNReal M_a hM_a_nn, Real.dist_eq]
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hle_ordered s hs t ht hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hle_ordered t ht s hs hts
  exact ⟨⟨M_a, hM_a_nn, hdv_bound, hlip_v⟩, hmem_top⟩

/-- `L^∞` acceleration bound, vanishing velocity norm `‖x'(t)‖ → 0`, and asymptotic objective
convergence `J (x t) i → E_inf` along any bounded solution of `(CP)` with `0 < α` and bounded-set
Lipschitz gradients. -/
theorem memLp_acc_top_and_tendsto_vel_zero_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    let v := derivWithin x (Set.Ici 0)
    MemLp (deriv v) ∞ (volume.restrict (Set.Ici 0)) ∧
      Tendsto (fun t ↦ ‖v t‖) atTop (𝓝 0) ∧
      ∀ (i : ι) {E_inf : ℝ}, Tendsto (imogEnergy J i x v) atTop (𝓝 E_inf) →
        Tendsto (fun t ↦ J (x t) i) atTop (𝓝 E_inf) := by
  intro v
  obtain ⟨_, _, hv_sq_int, M_v, hM_v_nn, hv_bound⟩ :=
    memLp_vel_two_and_top_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨⟨M_a, hM_a_nn, _, hlip_v⟩, hmem_acc⟩ :=
    exists_acc_bound_and_lipschitz_vel hα hJ hsol hbdd
  have hlip_sq : LipschitzOnWith (Real.toNNReal (2 * M_v * M_a)) (fun t ↦ ‖v t‖ ^ 2)
      (Set.Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.coe_toNNReal (2 * M_v * M_a) (by positivity), Real.dist_eq]
    have hfac : |‖v s‖ ^ 2 - ‖v t‖ ^ 2| = (‖v s‖ + ‖v t‖) * |‖v s‖ - ‖v t‖| := by
      have h1 : ‖v s‖ ^ 2 - ‖v t‖ ^ 2 = (‖v s‖ + ‖v t‖) * (‖v s‖ - ‖v t‖) := by ring
      rw [h1, abs_mul, abs_of_nonneg (by positivity)]
    rw [hfac]
    have hsum_le : ‖v s‖ + ‖v t‖ ≤ 2 * M_v := by linarith [hv_bound s hs, hv_bound t ht]
    have hdiff_le : |‖v s‖ - ‖v t‖| ≤ M_a * dist s t := by
      have hv_dist := hlip_v.dist_le_mul s hs t ht
      rw [Real.coe_toNNReal M_a hM_a_nn, dist_eq_norm] at hv_dist
      exact (abs_norm_sub_norm_le (v s) (v t)).trans hv_dist
    calc (‖v s‖ + ‖v t‖) * |‖v s‖ - ‖v t‖|
        ≤ (2 * M_v) * (M_a * dist s t) :=
          mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
      _ = 2 * M_v * M_a * dist s t := by ring
  have hv_sq_zero : Tendsto (fun t ↦ ‖v t‖ ^ 2) atTop (𝓝 0) :=
    ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn hv_sq_int hlip_sq.uniformContinuousOn
  have hv_zero : Tendsto (fun t ↦ ‖v t‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hv_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (v t))
  refine ⟨hmem_acc, hv_zero, fun i {E_inf} hE_lim ↦ ?_⟩
  have hkin_zero : Tendsto (fun t ↦ (1 / 2 : ℝ) * ‖v t‖ ^ 2) atTop (𝓝 0) := by
    simpa using hv_sq_zero.const_mul (1 / 2 : ℝ)
  simpa only [imogEnergy_apply, add_sub_cancel_right, sub_zero] using hE_lim.sub hkin_zero

/-- Existence of a strictly increasing unbounded time sequence `(t_seq k)` along which the
minimum-norm element `metricProj (gradHull J (x (t_seq k))) 0` converges strongly to `0`. -/
theorem exists_seq_tendsto_metricProj_gradHull_zero_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    ∃ t_seq : ℕ → ℝ, StrictMono t_seq ∧ (∀ k, 0 ≤ t_seq k) ∧ Tendsto t_seq atTop atTop ∧
      Tendsto (fun k ↦ Optimization.metricProj (gradHull J (x (t_seq k))) 0) atTop (𝓝 0) := by
  cases nonempty_fintype ι
  set v := derivWithin x (Set.Ici 0)
  set p : ℝ → H := fun t ↦ Optimization.metricProj (gradHull J (x t)) 0
  obtain ⟨_, hv_zero, _⟩ := memLp_acc_top_and_tendsto_vel_zero_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨_, v₁, a₁, _, hx_within, hx_deriv, hrep, hae_Ioi⟩ := isCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : H)
  set R' : ℝ := max R 0
  have hsub_ball : x '' Set.Ici 0 ⊆ Metric.closedBall (0 : H) R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  obtain ⟨L, hL_nn, hLip⟩ :=
    (hasBoundedSetLipschitzGrad_iff.mp hJ).2 (Metric.closedBall (0 : H) R')
      Metric.isBounded_closedBall
  have h_inf_zero : ∀ T ≥ 0, ∀ M > 0, ∃ t ≥ T, ‖p t‖ < M := by
    intro T hT M hM
    by_contra! hge
    set L' : ℝ := max L 1
    have hL'_pos : 0 < L' := lt_of_lt_of_le zero_lt_one (le_max_right L 1)
    set ε : ℝ := min ((M / 8) / L') (min ((M / 8) / α) (M / 16))
    have hε_pos : 0 < ε := by positivity
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp ((tendsto_order.mp hv_zero).2 ε hε_pos)
    set t : ℝ := max (max T 1) T₁
    have ht_T : T ≤ t := (le_max_left T 1).trans (le_max_left _ _)
    have ht_one : 1 ≤ t := (le_max_right T 1).trans (le_max_left _ _)
    have ht_pos : 0 < t := zero_lt_one.trans_le ht_one
    have ht_T₁ : T₁ ≤ t := le_max_right _ _
    have hp_norm_ge : M ≤ ‖p t‖ := hge t ht_T
    have hp_pos : 0 < ‖p t‖ := hM.trans_le hp_norm_ge
    set w : H := (‖p t‖)⁻¹ • p t
    have hw_norm : ‖w‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp_pos.le), inv_mul_cancel₀ hp_pos.ne']
    have hw_t : ∀ ξ ∈ gradHull J (x t), M ≤ ⟪ξ, w⟫_ℝ := fun ξ hξ ↦ by
      have hvi := Optimization.inner_sub_metricProj_le_zero (nonempty_gradHull J (x t))
        (isClosed_gradHull J (x t)) (convex_gradHull J (x t)) 0 hξ
      rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq,
        neg_sub, sub_nonpos, real_inner_comm ξ (p t)] at hvi
      have hmul := mul_le_mul_of_nonneg_left hvi (inv_nonneg.mpr hp_pos.le)
      have hlhs : (‖p t‖)⁻¹ * ‖p t‖ ^ 2 = ‖p t‖ := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hp_pos.ne', one_mul]
      rw [hlhs, ← real_inner_smul_right] at hmul
      exact hp_norm_ge.trans hmul
    have hx_diff_le : ∀ s ∈ Set.Icc t (t + 1), ‖x s - x t‖ ≤ (M / 8) / L' := by
      intro s hs
      have hcont_x : ContinuousOn x (Set.Icc t s) :=
        (continuousOn_state_of_hasDerivWithinAt hx_within).mono
          fun u hu ↦ show 0 ≤ u from ht_pos.le.trans hu.1
      have hv_int_ts : IntervalIntegrable v volume t s :=
        (((continuousOn_vel_of_rep hrep).congr hv_eq).mono
          fun u hu ↦ by
            rw [uIcc_of_le hs.1] at hu
            exact show 0 ≤ u from ht_pos.le.trans hu.1).intervalIntegrable
      have hftc_x : ∫ u in t..s, v u = x s - x t :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 hcont_x
          (fun u hu ↦ by
            have hu_pos : 0 < u := ht_pos.trans hu.1
            have hu_mem : u ∈ Set.Ici (0 : ℝ) := hu_pos.le
            exact hv_eq hu_mem ▸ hx_deriv u hu_pos) hv_int_ts
      rw [← hftc_x]
      have h_eps_1 : ε ≤ (M / 8) / L' := min_le_left _ _
      calc ‖∫ u in t..s, v u‖
          ≤ ∫ u in t..s, ‖v u‖ := intervalIntegral.norm_integral_le_integral_norm hs.1
        _ ≤ ∫ _ in t..s, (M / 8) / L' := by
            refine intervalIntegral.integral_mono_on hs.1 hv_int_ts.norm intervalIntegrable_const
              fun u hu ↦ ?_
            exact (hT₁ u (ht_T₁.trans hu.1)).le.trans h_eps_1
        _ = (s - t) * ((M / 8) / L') := by simp; ring
        _ ≤ 1 * ((M / 8) / L') :=
            mul_le_mul_of_nonneg_right (by linarith [hs.2]) (by positivity)
        _ = (M / 8) / L' := one_mul _
    have h_inner_s : ∀ s ∈ Set.Icc t (t + 1), ∀ ξ_s ∈ gradHull J (x s),
        M / 4 ≤ ⟪ξ_s + α • v s, w⟫_ℝ := by
      intro s hs ξ_s hξ_s
      obtain ⟨θ, hθ, rfl⟩ := mem_gradHull_iff_simplex.mp hξ_s
      have hθ_u := mem_unitSimplex_iff.mp hθ
      set ξ_t : H := ∑ i, θ i • gradient (fun y ↦ J y i) (x t)
      have hξ_t_mem : ξ_t ∈ gradHull J (x t) := mem_gradHull_iff_simplex.mpr ⟨θ, hθ, rfl⟩
      have hxs_ball : x s ∈ Metric.closedBall (0 : H) R' :=
        hsub_ball ⟨s, ht_pos.le.trans hs.1, rfl⟩
      have hxt_ball : x t ∈ Metric.closedBall (0 : H) R' := hsub_ball ⟨t, ht_pos.le, rfl⟩
      have hgrad_diff : ∀ i : ι,
          ‖gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t)‖ ≤ M / 8 := fun i ↦ by
        calc ‖gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t)‖
            ≤ L * ‖x s - x t‖ := hLip i (x s) hxs_ball (x t) hxt_ball
          _ ≤ L' * ((M / 8) / L') := mul_le_mul (le_max_left L 1) (hx_diff_le s hs)
              (norm_nonneg _) hL'_pos.le
          _ = M / 8 := mul_div_cancel₀ _ hL'_pos.ne'
      set d_s : H := (∑ i, θ i • gradient (fun y ↦ J y i) (x s)) - ξ_t
      have hξ_diff : ‖d_s‖ ≤ M / 8 := by
        have hsub_sum : d_s =
            ∑ i, θ i • (gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t)) := by
          simp only [d_s, ξ_t, ← Finset.sum_sub_distrib, smul_sub]
        rw [hsub_sum]
        calc ‖∑ i, θ i • (gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t))‖
            ≤ ∑ i, ‖θ i • (gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t))‖ :=
              norm_sum_le _ _
          _ = ∑ i, θ i * ‖gradient (fun y ↦ J y i) (x s) - gradient (fun y ↦ J y i) (x t)‖ := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [norm_smul, Real.norm_of_nonneg (hθ_u.1 i)]
          _ ≤ ∑ i, θ i * (M / 8) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hgrad_diff i) (hθ_u.1 i)
          _ = M / 8 := by rw [← Finset.sum_mul, hθ_u.2, one_mul]
      have hv_s_lt : ‖α • v s‖ ≤ M / 8 := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        have hvs : ‖v s‖ ≤ (M / 8) / α := (hT₁ s (ht_T₁.trans hs.1)).le.trans
          ((min_le_right _ _).trans (min_le_left _ _))
        exact (mul_le_mul_of_nonneg_left hvs hα.le).trans_eq (mul_div_cancel₀ _ hα.ne')
      have hcs1 : -‖d_s‖ ≤ ⟪d_s, w⟫_ℝ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm d_s w)
        rwa [hw_norm, mul_one] at h
      have hcs2 : -‖α • v s‖ ≤ ⟪α • v s, w⟫_ℝ := by
        have h := neg_le_of_abs_le (abs_real_inner_le_norm (α • v s) w)
        rwa [hw_norm, mul_one] at h
      have hsplit : ⟪(∑ i, θ i • gradient (fun y ↦ J y i) (x s)) + α • v s, w⟫_ℝ =
          ⟪ξ_t, w⟫_ℝ + ⟪d_s, w⟫_ℝ + ⟪α • v s, w⟫_ℝ := by
        rw [← inner_add_left, ← inner_add_left]
        congr 1; simp only [d_s]; abel
      linarith [hw_t ξ_t hξ_t_mem]
    have hT_big : 0 < t + 2 := by linarith
    obtain ⟨ha₁_int_big, hrep_big⟩ := hrep (t + 2) hT_big
    have ha₁_int_t1 : IntervalIntegrable a₁ volume t (t + 1) :=
      ha₁_int_big.mono_set (by
        rw [uIcc_of_le (by linarith : t ≤ t + 1), uIcc_of_le hT_big.le]
        exact fun u hu ↦ ⟨ht_pos.le.trans hu.1, hu.2.trans (by linarith)⟩)
    have hv_diff_t1 : v t - v (t + 1) = ∫ s in t..(t + 1), -a₁ s := by
      have hint1 : IntervalIntegrable a₁ volume 0 t :=
        ha₁_int_big.mono_set (by
          rw [uIcc_of_le ht_pos.le, uIcc_of_le hT_big.le]
          exact fun u hu ↦ ⟨hu.1, hu.2.trans (by linarith)⟩)
      have hv_sub : v (t + 1) - v t = ∫ s in t..(t + 1), a₁ s := by
        have ht1_mem : t + 1 ∈ Set.Ici (0 : ℝ) := by change 0 ≤ t + 1; linarith [ht_pos]
        rw [hv_eq ht_pos.le, hv_eq ht1_mem, hrep_big t ⟨ht_pos.le, by linarith⟩,
          hrep_big (t + 1) ⟨ht1_mem, by linarith⟩, add_sub_add_left_eq_sub]
        exact sub_eq_iff_eq_add'.mpr
          (intervalIntegral.integral_add_adjacent_intervals hint1 ha₁_int_t1).symm
      rw [intervalIntegral.integral_neg, ← hv_sub]; abel
    have hae_acc_w : ∀ᵐ s ∂volume.restrict (Set.Icc t (t + 1)), M / 4 ≤ ⟪-a₁ s, w⟫_ℝ := by
      have hae_sub : ∀ᵐ s ∂volume.restrict (Set.Icc t (t + 1)),
          s ∈ Set.Icc t (t + 1) ∧
          a₁ s + α • v₁ s + Optimization.metricProj (gradHull J (x s)) (-a₁ s) = 0 := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hae_open := (ae_restrict_iff' measurableSet_Ioi).mp hae_Ioi
        filter_upwards [hae_open] with s hs hmem
        exact ⟨hmem, (hs (ht_pos.trans_le hmem.1)).2⟩
      filter_upwards [hae_sub] with s ⟨hs_mem, heq_s⟩
      have hneg_a : -a₁ s = Optimization.metricProj (gradHull J (x s)) (-a₁ s) + α • v s := by
        rw [hv_eq (ht_pos.le.trans hs_mem.1)]
        calc -a₁ s = (Optimization.metricProj (gradHull J (x s)) (-a₁ s) + α • v₁ s) -
              (a₁ s + α • v₁ s + Optimization.metricProj (gradHull J (x s)) (-a₁ s)) := by abel
          _ = Optimization.metricProj (gradHull J (x s)) (-a₁ s) + α • v₁ s := by
              rw [heq_s, sub_zero]
      rw [hneg_a]
      exact h_inner_s s hs_mem _ (Optimization.metricProj_mem (nonempty_gradHull J (x s))
        (isClosed_gradHull J (x s)) (convex_gradHull J (x s)) (-a₁ s))
    have hint_inner_eq : ⟪v t - v (t + 1), w⟫_ℝ = ∫ s in t..(t + 1), ⟪-a₁ s, w⟫_ℝ := by
      rw [hv_diff_t1, real_inner_comm]
      have hclm := (innerSL ℝ w).intervalIntegral_comp_comm ha₁_int_t1.neg (a := t) (b := t + 1)
      simpa only [Pi.neg_apply, innerSL_apply_apply, real_inner_comm w] using hclm.symm
    have hint_ge : M / 4 ≤ ⟪v t - v (t + 1), w⟫_ℝ := by
      rw [hint_inner_eq]
      have hint_w : IntervalIntegrable (fun s ↦ ⟪-a₁ s, w⟫_ℝ) volume t (t + 1) :=
        IntervalIntegrable.congr
          (fun s _ ↦ by simp [Pi.neg_apply, innerSL_apply_apply, real_inner_comm])
          ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr
            ((innerSL ℝ w).integrable_comp
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mp ha₁_int_t1.neg)))
      have hmono := intervalIntegral.integral_mono_ae_restrict (by linarith : t ≤ t + 1)
        intervalIntegrable_const hint_w hae_acc_w
      simpa using hmono
    have hnorm_upper : ⟪v t - v (t + 1), w⟫_ℝ < M / 8 := by
      have hcs : ⟪v t - v (t + 1), w⟫_ℝ ≤ ‖v t - v (t + 1)‖ := by
        have h := real_inner_le_norm (v t - v (t + 1)) w
        rwa [hw_norm, mul_one] at h
      have hvt : ‖v t‖ < M / 16 := (hT₁ t ht_T₁).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
      have hvt1 : ‖v (t + 1)‖ < M / 16 := (hT₁ (t + 1) (by linarith)).trans_le
        ((min_le_right _ _).trans (min_le_right _ _))
      have htri : ‖v t - v (t + 1)‖ ≤ ‖v t‖ + ‖v (t + 1)‖ := norm_sub_le _ _
      linarith
    linarith
  choose next_t hnext_ge hnext_lt using fun (T : {r : ℝ // 0 ≤ r}) (k : ℕ) ↦
    h_inf_zero T.1 T.2 (1 / ((k : ℝ) + 1)) (by positivity)
  let t_rec : ℕ → {r : ℝ // 0 ≤ r} :=
    Nat.rec ⟨next_t ⟨0, le_rfl⟩ 0, hnext_ge ⟨0, le_rfl⟩ 0⟩
      fun k prev ↦
        ⟨next_t ⟨prev.1 + 1, by linarith [prev.2]⟩ (k + 1),
          by linarith [prev.2, hnext_ge ⟨prev.1 + 1, by linarith [prev.2]⟩ (k + 1)]⟩
  refine ⟨fun k ↦ (t_rec k).1, ?_, fun k ↦ (t_rec k).2, ?_, ?_⟩
  · refine strictMono_nat_of_lt_succ fun k ↦ ?_
    have hge_succ : (t_rec k).1 + 1 ≤ (t_rec (k + 1)).1 :=
      hnext_ge ⟨(t_rec k).1 + 1, by linarith [(t_rec k).2]⟩ (k + 1)
    linarith
  · have hge_nat : ∀ k : ℕ, (k : ℝ) ≤ (t_rec k).1 := by
      intro k; induction k with
      | zero => simpa using (t_rec 0).2
      | succ k ih =>
          have hge_succ : (t_rec k).1 + 1 ≤ (t_rec (k + 1)).1 :=
            hnext_ge ⟨(t_rec k).1 + 1, by linarith [(t_rec k).2]⟩ (k + 1)
          push_cast; linarith
    exact tendsto_atTop_mono hge_nat tendsto_natCast_atTop_atTop
  · rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_lt : ∀ k : ℕ, ‖p (t_rec k).1‖ ≤ 1 / ((k : ℝ) + 1) := by
      intro k; cases k with
      | zero => exact (hnext_lt ⟨0, le_rfl⟩ 0).le
      | succ k => exact (hnext_lt ⟨(t_rec k).1 + 1, by linarith [(t_rec k).2]⟩ (k + 1)).le
    exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_lt tendsto_one_div_add_atTop_nhds_zero_nat

/-- Combined asymptotic energy, derivative, objective, and convex-projection estimates along any
bounded Carathéodory solution of `(CP)` with `0 < α` and bounded-set Lipschitz gradients. -/
theorem energy_and_velocity_estimates_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    let v := derivWithin x (Set.Ici 0)
    ∃ E_inf : ι → ℝ,
      (∀ i, Tendsto (imogEnergy J i x v) atTop (𝓝 (E_inf i))) ∧
      (MemLp v 2 (volume.restrict (Set.Ici 0)) ∧ MemLp v ∞ (volume.restrict (Set.Ici 0))) ∧
      (MemLp (deriv v) ∞ (volume.restrict (Set.Ici 0)) ∧
        Tendsto (fun t ↦ ‖v t‖) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun t ↦ J (x t) i) atTop (𝓝 (E_inf i))) ∧
      ∃ t_seq : ℕ → ℝ, StrictMono t_seq ∧ (∀ k, 0 ≤ t_seq k) ∧ Tendsto t_seq atTop atTop ∧
        Tendsto (fun k ↦ Optimization.metricProj (gradHull J (x (t_seq k))) 0) atTop (𝓝 0) := by
  intro v
  choose E_inf hE_inf using fun i ↦ exists_tendsto_imogEnergy_of_isCPSolution hα hJ hsol hbdd i
  obtain ⟨hv2, hv_top, _, _⟩ := memLp_vel_two_and_top_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨ha_top, hv_zero, hJ_lim⟩ :=
    memLp_acc_top_and_tendsto_vel_zero_of_isCPSolution hα hJ hsol hbdd
  exact ⟨E_inf, hE_inf, ⟨hv2, hv_top⟩, ⟨ha_top, hv_zero, fun i ↦ hJ_lim i (hE_inf i)⟩,
    exists_seq_tendsto_metricProj_gradHull_zero_of_isCPSolution hα hJ hsol hbdd⟩

/-- Classical `(CP)` specialization of `energy_and_velocity_estimates_of_isCPSolution`. -/
theorem energy_and_velocity_estimates_of_isClassicalCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsClassicalCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    let v := derivWithin x (Set.Ici 0)
    ∃ E_inf : ι → ℝ,
      (∀ i, Tendsto (imogEnergy J i x v) atTop (𝓝 (E_inf i))) ∧
      (MemLp v 2 (volume.restrict (Set.Ici 0)) ∧ MemLp v ∞ (volume.restrict (Set.Ici 0))) ∧
      (MemLp (deriv v) ∞ (volume.restrict (Set.Ici 0)) ∧
        Tendsto (fun t ↦ ‖v t‖) atTop (𝓝 0) ∧
        ∀ i, Tendsto (fun t ↦ J (x t) i) atTop (𝓝 (E_inf i))) ∧
      ∃ t_seq : ℕ → ℝ, StrictMono t_seq ∧ (∀ k, 0 ≤ t_seq k) ∧ Tendsto t_seq atTop atTop ∧
        Tendsto (fun k ↦ Optimization.metricProj (gradHull J (x (t_seq k))) 0) atTop (𝓝 0) :=
  energy_and_velocity_estimates_of_isCPSolution hα hJ hsol.isCPSolution hbdd

/-! ### Lemma 4.3: Weak-strong demiclosedness of `gradHull` -/

/-- Weak-strong demiclosedness of the convex gradient hull mapping `x ↦ gradHull J x` for convex
differentiable multiobjective problems on a real Hilbert space: if `x_seq` converges weakly to
`x_inf` and `g_seq k ∈ gradHull J (x_seq k)` converges strongly to `0`, then `0 ∈ gradHull J x_inf`
and `x_inf` is Pareto critical. -/
theorem zero_mem_gradHull_and_isParetoCritical_of_tendsto_toWeakSpace [Fintype ι]
    {J : H → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    {x_seq g_seq : ℕ → H} {x_inf : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x_seq k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)))
    (hg_mem : ∀ k, g_seq k ∈ gradHull J (x_seq k))
    (hg_zero : Tendsto g_seq atTop (𝓝 0)) :
    (0 : H) ∈ gradHull J x_inf ∧ Multiobjective.IsParetoCritical J x_inf := by
  choose θ hθ_mem hg_eq using fun k ↦ mem_gradHull_iff_simplex.mp (hg_mem k)
  obtain ⟨θStar, hθStar_mem, φ, hφ_mono, hθ_lim⟩ :=
    (isCompact_unitSimplex ι).tendsto_subseq hθ_mem
  have hminty : ∀ y : H,
      0 ≤ ⟪∑ i, θStar i • gradient (fun z ↦ J z i) y, y - x_inf⟫_ℝ := fun y ↦ by
    have hstep : ∀ n : ℕ, 0 ≤
        ⟪(∑ i, θ (φ n) i • gradient (fun z ↦ J z i) y) - g_seq (φ n), y - x_seq (φ n)⟫_ℝ := by
      intro n
      have hexp : (∑ i, θ (φ n) i • gradient (fun z ↦ J z i) y) - g_seq (φ n) =
          ∑ i, θ (φ n) i •
            (gradient (fun z ↦ J z i) y - gradient (fun z ↦ J z i) (x_seq (φ n))) := by
        rw [hg_eq (φ n), ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm
      rw [hexp, sum_inner]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [real_inner_smul_left]
      exact mul_nonneg ((mem_unitSimplex_iff.mp (hθ_mem (φ n))).1 i)
        (inner_gradient_sub_nonneg_of_convexOn (hconv i) (hdiff i) (x_seq (φ n)) y)
    have hu_strong : Tendsto
        (fun n ↦ (∑ i, θ (φ n) i • gradient (fun z ↦ J z i) y) - g_seq (φ n))
        atTop (𝓝 (∑ i, θStar i • gradient (fun z ↦ J z i) y)) := by
      have hsum_lim : Tendsto (fun n ↦ ∑ i, θ (φ n) i • gradient (fun z ↦ J z i) y)
          atTop (𝓝 (∑ i, θStar i • gradient (fun z ↦ J z i) y)) :=
        tendsto_sum_finset Finset.univ fun i _ ↦ (tendsto_pi_nhds.mp hθ_lim i).smul_const _
      have hg_sub : Tendsto (fun n ↦ g_seq (φ n)) atTop (𝓝 0) :=
        hg_zero.comp hφ_mono.tendsto_atTop
      simpa only [sub_zero] using hsum_lim.sub hg_sub
    have hw_weak : Tendsto (fun n ↦ toWeakSpace ℝ H (y - x_seq (φ n)))
        atTop (𝓝 (toWeakSpace ℝ H (y - x_inf))) := by
      rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
      intro f
      have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp
        (hx.comp hφ_mono.tendsto_atTop)) f
      simpa only [map_sub] using tendsto_const_nhds.sub hf
    exact ge_of_tendsto (inner_tendsto_of_strong_of_weak hu_strong hw_weak)
      (Filter.Eventually.of_forall hstep)
  let F : H → ℝ := fun y ↦ ∑ i, θStar i * J y i
  have hF_deriv_ray : ∀ (p d : H) (t : ℝ),
      HasDerivAt (fun s : ℝ ↦ F (p + s • d))
        ⟪∑ i, θStar i • gradient (fun u ↦ J u i) (p + t • d), d⟫_ℝ t := by
    intro p d t
    have hseg : HasDerivAt (fun s : ℝ ↦ p + s • d) d t := by
      simpa using ((hasDerivAt_id t).smul_const d).const_add p
    have hsum : HasDerivAt (fun s : ℝ ↦ ∑ i, θStar i * J (p + s • d) i)
        (∑ i, θStar i * ⟪gradient (fun u ↦ J u i) (p + t • d), d⟫_ℝ) t :=
      HasDerivAt.fun_sum fun i _ ↦
        (hasDerivAt_comp_gradient (hdiff i (p + t • d)) hseg).const_mul (θStar i)
    convert hsum using 1
    rw [sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
  have hF_min : ∀ z : H, F x_inf ≤ F z := fun z ↦ by
    let ψ : ℝ → ℝ := fun t ↦ F (x_inf + t • (z - x_inf))
    have hψ_d : ∀ t : ℝ, HasDerivAt ψ
        ⟪∑ i, θStar i • gradient (fun u ↦ J u i) (x_inf + t • (z - x_inf)), z - x_inf⟫_ℝ t :=
      hF_deriv_ray x_inf (z - x_inf)
    have hmono : MonotoneOn ψ (Set.Icc 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
        (fun t _ ↦ (hψ_d t).continuousAt.continuousWithinAt)
        (fun t _ ↦ (hψ_d t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Icc] at ht
      rw [(hψ_d t).deriv]
      have hm := hminty (x_inf + t • (z - x_inf))
      rw [add_sub_cancel_left, real_inner_smul_right] at hm
      exact nonneg_of_mul_nonneg_right hm ht.1
    have h01 : ψ 0 ≤ ψ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    simpa [ψ] using h01
  set g_inf : H := ∑ i, θStar i • gradient (fun u ↦ J u i) x_inf
  let ϕ : ℝ → ℝ := fun s ↦ F (x_inf + s • (-g_inf))
  have hϕ_min : IsLocalMin ϕ 0 := Filter.Eventually.of_forall fun s ↦ by
    dsimp [ϕ]; simpa using hF_min (x_inf + s • (-g_inf))
  have hϕ_d0 : HasDerivAt ϕ (-‖g_inf‖ ^ 2) 0 := by
    convert hF_deriv_ray x_inf (-g_inf) 0 using 1
    rw [zero_smul, add_zero, inner_neg_right, real_inner_self_eq_norm_sq]
  have hg_sq_zero : -‖g_inf‖ ^ 2 = 0 := hϕ_d0.deriv ▸ hϕ_min.deriv_eq_zero
  have hg_inf_zero : g_inf = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (neg_eq_zero.mp hg_sq_zero))
  have hzero_mem : (0 : H) ∈ gradHull J x_inf :=
    mem_gradHull_iff_simplex.mpr ⟨θStar, hθStar_mem, hg_inf_zero.symm⟩
  exact ⟨hzero_mem, zero_mem_gradHull_iff_isParetoCritical.mp hzero_mem⟩

/-- Continuously differentiable specialization of
`zero_mem_gradHull_and_isParetoCritical_of_tendsto_toWeakSpace`. -/
theorem zero_mem_gradHull_and_isParetoCritical_of_contDiff_tendsto_toWeakSpace [Fintype ι]
    {J : H → ι → ℝ} (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hc1 : ∀ i, ContDiff ℝ 1 (fun y ↦ J y i))
    {x_seq g_seq : ℕ → H} {x_inf : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x_seq k)) atTop (𝓝 (toWeakSpace ℝ H x_inf)))
    (hg_mem : ∀ k, g_seq k ∈ gradHull J (x_seq k))
    (hg_zero : Tendsto g_seq atTop (𝓝 0)) :
    (0 : H) ∈ gradHull J x_inf ∧ Multiobjective.IsParetoCritical J x_inf :=
  zero_mem_gradHull_and_isParetoCritical_of_tendsto_toWeakSpace hconv
    (fun i ↦ (hc1 i).differentiable one_ne_zero) hx hg_mem hg_zero

/-! ### Lemma 4.4, Proposition 4.5, and Lemma 4.6: Opial target set and differential inequality -/

/-- Continuous-time Opial weak convergence principle on a real Hilbert space: if `S ⊆ H` is
nonempty, every weak sequential cluster point of `x` along divergent time sequences lies in `S`,
and `‖x t - z‖` converges as `t → +∞` for every `z ∈ S`, then `x(t)` converges weakly as
`t → +∞` to a unique point `x_inf ∈ S`. -/
theorem continuous_opial_weak_convergence
    {S : Set H} (hS : S.Nonempty) {x : ℝ → H}
    (hcluster : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S)
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l)) :
    ∃! x_inf : H, x_inf ∈ S ∧
      Tendsto (fun t : ℝ ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) :=
  Optimization.opial_tendsto_toWeakSpace_atTop_of_tendsto_norm_sub hS hlim hcluster

/-- The asymptotic componentwise sublevel target set `S = {z : H | ∀ i, J z i ≤ E_inf i}`
associated with the asymptotic energy vector `E_inf` of `(CP)`. -/
def opialTargetSet {U ι : Type*} (J : U → ι → ℝ) (E_inf : ι → ℝ) : Set U :=
  {z : U | ∀ i, J z i ≤ E_inf i}

/-- Definitional equality for `opialTargetSet`. -/
theorem opialTargetSet_def {U ι : Type*} (J : U → ι → ℝ) (E_inf : ι → ℝ) :
    opialTargetSet J E_inf = {z : U | ∀ i, J z i ≤ E_inf i} := by rfl

/-- Membership characterization for `opialTargetSet`. -/
@[simp, grind =] theorem mem_opialTargetSet_iff {U ι : Type*} {J : U → ι → ℝ} {E_inf : ι → ℝ}
    {z : U} : z ∈ opialTargetSet J E_inf ↔ ∀ i, J z i ≤ E_inf i := by rfl

omit [CompleteSpace H] in
/-- Weak sequential cluster-point inclusion in `opialTargetSet`: for convex differentiable
objectives whose values along `x(t)` converge to `E_inf`, every weak sequential cluster point of
`x` along `t_seq → +∞` belongs to `opialTargetSet J E_inf`. -/
theorem mem_opialTargetSet_of_tendsto_toWeakSpace
    {J : H → ι → ℝ} {E_inf : ι → ℝ} {x : ℝ → H}
    (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hdiff : ∀ i, Differentiable ℝ (fun y ↦ J y i))
    (hJ_lim : ∀ i, Tendsto (fun t ↦ J (x t) i) atTop (𝓝 (E_inf i)))
    {t_seq : ℕ → ℝ} (ht_seq : Tendsto t_seq atTop atTop) {z : H}
    (hz : Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z))) :
    z ∈ opialTargetSet J E_inf := by
  rw [mem_opialTargetSet_iff]
  intro i
  let f_w : WeakSpace ℝ H → ℝ := fun u ↦ J ((toWeakSpace ℝ H).symm u) i
  have hlsc_w : LowerSemicontinuous f_w :=
    QuasiconvexOn.lowerSemicontinuous_comp_toWeakSpace_symm (hconv i).quasiconvexOn
      (hdiff i).continuous.lowerSemicontinuous
  by_contra! hgt
  let c : ℝ := (J z i + E_inf i) / 2
  have hc_lt : c < f_w (toWeakSpace ℝ H z) := by
    dsimp [f_w, c]; rw [LinearEquiv.symm_apply_apply]; linarith
  have hev_gt : ∀ᶠ k in atTop, c < J (x (t_seq k)) i := by
    have hopen : {u : WeakSpace ℝ H | c < f_w u} ∈ 𝓝 (toWeakSpace ℝ H z) :=
      (hlsc_w.isOpen_preimage c).mem_nhds hc_lt
    filter_upwards [hz.eventually hopen] with k hk
    simpa [f_w] using hk
  have hc_gt : E_inf i < c := by dsimp [c]; linarith
  have hev_lt : ∀ᶠ k in atTop, J (x (t_seq k)) i < c :=
    ((hJ_lim i).comp ht_seq).eventually (Iio_mem_nhds hc_gt)
  obtain ⟨k, hk1, hk2⟩ := (hev_gt.and hev_lt).exists
  exact lt_irrefl c (hk1.trans hk2)

/-- Nonemptiness and weak sequential cluster-point invariance of `opialTargetSet J E_inf` along any
bounded solution of `(CP)` with `0 < α`, convex objectives, and bounded-set Lipschitz gradients. -/
theorem nonempty_opialTargetSet_of_isCPSolution [Finite ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H} {E_inf : ι → ℝ}
    (hα : 0 < α) (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0))
    (hE_lim : ∀ i, Tendsto (imogEnergy J i x (derivWithin x (Set.Ici 0))) atTop (𝓝 (E_inf i))) :
    (∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ opialTargetSet J E_inf) ∧
      (opialTargetSet J E_inf).Nonempty := by
  obtain ⟨_, _, hJ_lim⟩ := memLp_acc_top_and_tendsto_vel_zero_of_isCPSolution hα hJ hsol hbdd
  have hcluster : ∀ t_seq : ℕ → ℝ, Tendsto t_seq atTop atTop → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (t_seq k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      z ∈ opialTargetSet J E_inf :=
    fun t_seq ht_seq z hz ↦
      mem_opialTargetSet_of_tendsto_toWeakSpace hconv (hasBoundedSetLipschitzGrad_iff.mp hJ).1
        (fun i ↦ hJ_lim i (hE_lim i)) ht_seq hz
  have hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) :=
    TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' (x '' Set.Ici 0))) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl hbdd
  obtain ⟨z₀, φ, hφ_mono, hz₀_lim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp
      (u := fun n : ℕ ↦ x (n : ℝ)) fun n ↦ ⟨(n : ℝ), Nat.cast_nonneg n, rfl⟩
  have hz₀_mem : z₀ ∈ opialTargetSet J E_inf :=
    hcluster (fun n ↦ (φ n : ℝ)) (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop)
      z₀ hz₀_lim
  exact ⟨hcluster, ⟨z₀, hz₀_mem⟩⟩

/-- Second-order dissipative scalar differential inequality convergence: if `h : ℝ → ℝ` is
nonnegative on `[0, +∞)` with derivative `h'` everywhere on `[0, +∞)`, `h'` is locally absolutely
continuous on `[0, +∞)`, `g` is integrable on `[0, +∞)`, and `α * h' t + deriv h' t ≤ g t` almost
everywhere on `[0, +∞)` with `0 < α`, then `h t` converges to a finite real limit as `t → +∞`. -/
theorem exists_tendsto_of_dissipative_second_order_ineq
    {h h' g : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (h_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hderiv : ∀ t ≥ 0, HasDerivAt h (h' t) t)
    (hac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h' a b)
    (hg : IntegrableOn g (Set.Ici 0))
    (hineq : ∀ᵐ t ∂volume.restrict (Set.Ici 0), α * h' t + deriv h' t ≤ g t) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  Optimization.exists_tendsto_of_ae_add_deriv_le_integrableOn hα
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact h_nn t ht⟩ hderiv hac hg hineq

/-- Classical twice-differentiable second-order dissipative scalar differential inequality
convergence: if `h : ℝ → ℝ` is nonnegative on `[0, +∞)` with continuous second derivative `h''` and
`α * h' t + h'' t ≤ g t` for all `t ≥ 0`, where `g` is integrable on `[0, +∞)` and `0 < α`, then
`h t` converges to a finite real limit as `t → +∞`. -/
theorem exists_tendsto_of_classical_dissipative_second_order_ineq
    {h h' h'' g : ℝ → ℝ} {α : ℝ}
    (hα : 0 < α) (h_nn : ∀ t ≥ 0, 0 ≤ h t)
    (hderiv : ∀ t ≥ 0, HasDerivAt h (h' t) t)
    (hderiv2 : ∀ t ≥ 0, HasDerivAt h' (h'' t) t)
    (hcont2 : ContinuousOn h'' (Set.Ici 0))
    (hg : IntegrableOn g (Set.Ici 0))
    (hineq : ∀ t ≥ 0, α * h' t + h'' t ≤ g t) :
    ∃ l : ℝ, Tendsto h atTop (𝓝 l) :=
  Optimization.exists_tendsto_of_add_deriv_le_integrableOn hα
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact h_nn t ht⟩ hderiv hderiv2 hcont2 hg hineq

/-! ### Theorem 4.7: Weak trajectory convergence to Pareto critical points -/

omit [CompleteSpace H] in
private lemma c1_extension_hasDerivAt {x₀ v₀ : H} {x v : ℝ → H}
    (hx0 : x 0 = x₀) (hv0 : v 0 = v₀)
    (hx_within : ∀ t ≥ 0, HasDerivWithinAt x (v t) (Set.Ici 0) t)
    (hx_deriv : ∀ t > 0, HasDerivAt x (v t) t) :
    let x_ext : ℝ → H := fun t ↦ if 0 ≤ t then x t else x₀ + t • v₀
    (∀ t ≥ 0, x_ext t = x t) ∧ ∀ t ≥ 0, HasDerivAt x_ext (v t) t := by
  intro x_ext
  have heq_Ici : EqOn x_ext x (Set.Ici 0) := fun t ht ↦ by simp [x_ext, mem_Ici.mp ht]
  refine ⟨fun t ht ↦ heq_Ici ht, fun t ht ↦ ?_⟩
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [hv0]
    have hright : HasDerivWithinAt x_ext v₀ (Set.Ici 0) 0 :=
      (hv0 ▸ hx_within 0 le_rfl).congr heq_Ici (by simp [x_ext, hx0])
    have hleft : HasDerivWithinAt x_ext v₀ (Set.Iic 0) 0 := by
      have hlin : HasDerivWithinAt (fun s : ℝ ↦ x₀ + s • v₀) v₀ (Set.Iic 0) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).smul_const v₀).const_add x₀).hasDerivWithinAt
      refine hlin.congr (fun s hs ↦ ?_) (by simp [x_ext, hx0])
      rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hs_neg
      · simp [x_ext, hx0]
      · simp [x_ext, not_le.mpr hs_neg]
    have hunion : Set.Ici (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
      ext s; simp only [Set.mem_union, Set.mem_Ici, Set.mem_Iic, Set.mem_univ, iff_true]
      exact le_total 0 s
    exact hasDerivWithinAt_univ.mp (hunion ▸ hright.union hleft)
  · have hnhds : x_ext =ᶠ[𝓝 t] x :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Set.Ioi 0, Ioi_mem_nhds ht_pos, fun s hs ↦ heq_Ici hs.le⟩
    exact (hx_deriv t ht_pos).congr_of_eventuallyEq hnhds

/-- **Main continuous-time weak convergence theorem**: for convex multiobjective optimization
problems with bounded-set Lipschitz gradients on an arbitrary real Hilbert space `H`, every
bounded Carathéodory solution `x` of `(CP)` with `0 < α` converges weakly as `t → +∞` to a Pareto
critical (and hence globally weakly Pareto optimal) point `x_inf : H`. -/
theorem tendsto_toWeakSpace_paretoCritical_of_isCPSolution [Fintype ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) := by
  have hdiff := (hasBoundedSetLipschitzGrad_iff.mp hJ).1
  set v := derivWithin x (Set.Ici 0)
  obtain ⟨E_inf, hE_inf, _, _, t_seq, _, _, ht_seq_top, hp_seq_zero⟩ :=
    energy_and_velocity_estimates_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨_, _, hv_sq_int, M_v, hM_v_nn, hv_bound⟩ :=
    memLp_vel_two_and_top_of_isCPSolution hα hJ hsol hbdd
  obtain ⟨⟨M_a, hM_a_nn, _, hlip_v⟩, _⟩ :=
    exists_acc_bound_and_lipschitz_vel hα hJ hsol hbdd
  obtain ⟨hcluster, hS_ne⟩ := nonempty_opialTargetSet_of_isCPSolution hα hconv hJ hsol hbdd hE_inf
  obtain ⟨hx0, v₁, a₁, hv₁0, hx_within, hx_deriv, _, hae_Ioi⟩ := isCPSolution_iff.mp hsol
  have hv_eq : EqOn v v₁ (Set.Ici 0) :=
    fun s hs ↦ derivWithin_Ici_eq_of_hasDerivWithinAt hx_within hs
  have hv0 : v 0 = v₀ := (hv_eq le_rfl).trans hv₁0
  obtain ⟨hx_ext_eq, hx_ext_deriv⟩ := c1_extension_hasDerivAt hx0 hv0
    (fun t ht ↦ hv_eq ht ▸ hx_within t ht) (fun t ht ↦ hv_eq ht.le ▸ hx_deriv t ht)
  set x_ext : ℝ → H := fun t ↦ if 0 ≤ t then x t else x₀ + t • v₀
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : H)
  set R' : ℝ := max R 0
  have hx_norm_le : ∀ t ≥ 0, ‖x t‖ ≤ R' := fun t ht ↦ by
    have hm : x t ∈ Metric.closedBall (0 : H) R' :=
      Metric.closedBall_subset_closedBall (le_max_left R 0) (hR ⟨t, ht, rfl⟩)
    simpa [dist_zero_right] using hm
  have hE_ge_lim : ∀ (i : ι), ∀ t ≥ 0, E_inf i ≤ imogEnergy J i x v t := fun i t ht ↦ by
    have hanti := antitoneOn_imogEnergy hα hJ hsol i
    exact le_of_tendsto (hE_inf i)
      ((eventually_ge_atTop t).mono fun s hts ↦ hanti ht (ht.trans hts) hts)
  have hanchor_lim : ∀ z ∈ opialTargetSet J E_inf,
      ∃ l : ℝ, Tendsto (fun t : ℝ ↦ ‖x t - z‖) atTop (𝓝 l) := by
    intro z hz
    rw [mem_opialTargetSet_iff] at hz
    let h_z : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * ‖x_ext t - z‖ ^ 2
    let h_z' : ℝ → ℝ := fun t ↦ ⟪x_ext t - z, v t⟫_ℝ
    have hh_z_nn : ∀ t ≥ 0, 0 ≤ h_z t := fun _ _ ↦ by dsimp [h_z]; positivity
    have hh_z_deriv : ∀ t ≥ 0, HasDerivAt h_z (h_z' t) t := fun t ht ↦
      hasDerivAt_half_norm_sq ((hx_ext_deriv t ht).sub_const z)
    set R_z : ℝ := R' + ‖z‖
    have hR_z_nn : 0 ≤ R_z := add_nonneg (le_max_right R 0) (norm_nonneg z)
    have hx_sub_z_le : ∀ t ≥ 0, ‖x_ext t - z‖ ≤ R_z := fun t ht ↦ by
      rw [hx_ext_eq t ht]
      exact (norm_sub_le (x t) z).trans (add_le_add_left (hx_norm_le t ht) _)
    have hlip_x_ext : LipschitzOnWith (Real.toNNReal M_v) (fun t ↦ x_ext t - z) (Set.Ici 0) := by
      refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
      rw [Real.coe_toNNReal M_v hM_v_nn, dist_eq_norm, Real.dist_eq]
      have hmvt : ‖(x_ext s - z) - (x_ext t - z)‖ ≤ M_v * ‖s - t‖ :=
        Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun u hu ↦ ((hx_ext_deriv u hu).sub_const z).hasDerivWithinAt)
          (fun u hu ↦ hv_bound u hu) (convex_Ici 0) ht hs
      rwa [Real.norm_eq_abs] at hmvt
    have hh_z'_ac : ∀ a b, 0 ≤ a → a ≤ b → AbsolutelyContinuousOnInterval h_z' a b := by
      intro a b ha hab
      set K_lip : ℝ := M_v * M_v + R_z * M_a
      have hlip_inner : LipschitzOnWith (Real.toNNReal K_lip) h_z' (uIcc a b) := by
        refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
        rw [uIcc_of_le hab] at hs ht
        have hs0 : 0 ≤ s := ha.trans hs.1
        have ht0 : 0 ≤ t := ha.trans ht.1
        rw [Real.coe_toNNReal K_lip (by positivity), Real.dist_eq]
        have hdecomp : h_z' s - h_z' t =
            ⟪(x_ext s - z) - (x_ext t - z), v s⟫_ℝ + ⟪x_ext t - z, v s - v t⟫_ℝ := by
          dsimp only [h_z']
          rw [inner_sub_left (x_ext s - z) (x_ext t - z) (v s),
            inner_sub_right (x_ext t - z) (v s) (v t)]
          ring
        have h1 : |⟪(x_ext s - z) - (x_ext t - z), v s⟫_ℝ| ≤ M_v * M_v * dist s t := by
          have hd := hlip_x_ext.dist_le_mul s hs0 t ht0
          rw [Real.coe_toNNReal M_v hM_v_nn, dist_eq_norm] at hd
          calc |⟪(x_ext s - z) - (x_ext t - z), v s⟫_ℝ|
              ≤ ‖(x_ext s - z) - (x_ext t - z)‖ * ‖v s‖ := abs_real_inner_le_norm _ _
            _ ≤ (M_v * dist s t) * M_v :=
                mul_le_mul hd (hv_bound s hs0) (norm_nonneg _) (by positivity)
            _ = M_v * M_v * dist s t := by ring
        have h2 : |⟪x_ext t - z, v s - v t⟫_ℝ| ≤ R_z * M_a * dist s t := by
          have hd := hlip_v.dist_le_mul s hs0 t ht0
          rw [Real.coe_toNNReal M_a hM_a_nn, dist_eq_norm] at hd
          calc |⟪x_ext t - z, v s - v t⟫_ℝ|
              ≤ ‖x_ext t - z‖ * ‖v s - v t‖ := abs_real_inner_le_norm _ _
            _ ≤ R_z * (M_a * dist s t) :=
                mul_le_mul (hx_sub_z_le t ht0) hd (norm_nonneg _) hR_z_nn
            _ = R_z * M_a * dist s t := by ring
        rw [hdecomp]
        exact (abs_add_le _ _).trans (by dsimp [K_lip]; linarith)
      exact hlip_inner.absolutelyContinuousOnInterval
    have hg_int : IntegrableOn (fun t ↦ (3 / 2 : ℝ) * ‖v t‖ ^ 2) (Set.Ici 0) :=
      hv_sq_int.const_mul (3 / 2 : ℝ)
    have hineq_ae : ∀ᵐ t ∂volume.restrict (Set.Ici 0),
        α * h_z' t + deriv h_z' t ≤ (3 / 2 : ℝ) * ‖v t‖ ^ 2 := by
      rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
      filter_upwards [ae_Ioi_hasDerivAt_vel_and_cp_eq hv_eq hae_Ioi] with
        t ⟨ht_pos, hv_d, _, heq_t⟩
      have hh'_d : HasDerivAt h_z' (⟪x_ext t - z, a₁ t⟫_ℝ + ⟪v t, v t⟫_ℝ) t := by
        simpa [h_z'] using ((hx_ext_deriv t ht_pos.le).sub_const z).inner ℝ hv_d
      rw [hh'_d.deriv, real_inner_self_eq_norm_sq, hx_ext_eq t ht_pos.le]
      dsimp only [h_z']
      rw [hx_ext_eq t ht_pos.le]
      have hcomb_eq : α * ⟪x t - z, v t⟫_ℝ + (⟪x t - z, a₁ t⟫_ℝ + ‖v t‖ ^ 2) =
          ⟪a₁ t + α • v t, x t - z⟫_ℝ + ‖v t‖ ^ 2 := by
        rw [inner_add_left, real_inner_smul_left,
          real_inner_comm (v t) (x t - z), real_inner_comm (a₁ t) (x t - z)]
        ring
      rw [hcomb_eq]
      have hp_mem : Optimization.metricProj (gradHull J (x t)) (-a₁ t) ∈ gradHull J (x t) :=
        Optimization.metricProj_mem (nonempty_gradHull J (x t)) (isClosed_gradHull J (x t))
          (convex_gradHull J (x t)) (-a₁ t)
      obtain ⟨θ, hθ, hp_sum⟩ := mem_gradHull_iff_simplex.mp hp_mem
      have hθ_u := mem_unitSimplex_iff.mp hθ
      have ha_add_v : a₁ t + α • v t = -∑ i, θ i • gradient (fun y ↦ J y i) (x t) := by
        rw [← hp_sum]
        calc a₁ t + α • v t =
              (a₁ t + α • v t + Optimization.metricProj (gradHull J (x t)) (-a₁ t)) -
                Optimization.metricProj (gradHull J (x t)) (-a₁ t) := by abel
          _ = -Optimization.metricProj (gradHull J (x t)) (-a₁ t) := by rw [heq_t, zero_sub]
      have heq1 : ⟪a₁ t + α • v t, x t - z⟫_ℝ =
          ∑ i, θ i * ⟪gradient (fun y ↦ J y i) (x t), z - x t⟫_ℝ := by
        rw [ha_add_v, inner_neg_left, ← inner_neg_right, neg_sub, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ real_inner_smul_left _ _ _
      have hcoord_le : ∀ i : ι,
          ⟪gradient (fun y ↦ J y i) (x t), z - x t⟫_ℝ ≤ (1 / 2 : ℝ) * ‖v t‖ ^ 2 := fun i ↦ by
        have hsub_grad := convex_subgradient_ineq (hconv i) (hdiff i) (x t) z
        have hz_le := hz i
        have hE_le := hE_ge_lim i t ht_pos.le
        rw [imogEnergy_apply] at hE_le
        linarith
      have hsum_le : ∑ i, θ i * ⟪gradient (fun y ↦ J y i) (x t), z - x t⟫_ℝ ≤
          (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by
        calc ∑ i, θ i * ⟪gradient (fun y ↦ J y i) (x t), z - x t⟫_ℝ
            ≤ ∑ i, θ i * ((1 / 2 : ℝ) * ‖v t‖ ^ 2) :=
              Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcoord_le i) (hθ_u.1 i)
          _ = (1 / 2 : ℝ) * ‖v t‖ ^ 2 := by rw [← Finset.sum_mul, hθ_u.2, one_mul]
      linarith [heq1]
    obtain ⟨l_h, hl_h⟩ := exists_tendsto_of_dissipative_second_order_ineq hα hh_z_nn hh_z_deriv
      hh_z'_ac hg_int hineq_ae
    refine ⟨Real.sqrt (2 * l_h), ?_⟩
    have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (2 * h_z t)) atTop (𝓝 (Real.sqrt (2 * l_h))) :=
      (Real.continuous_sqrt.tendsto (2 * l_h)).comp (hl_h.const_mul 2)
    refine hsqrt_lim.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    dsimp only [h_z]
    rw [hx_ext_eq t ht, ← mul_assoc, (by norm_num : (2 : ℝ) * (1 / 2) = 1), one_mul,
      Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨x_inf, ⟨_, hx_weak⟩, _⟩ := continuous_opial_weak_convergence hS_ne hcluster hanchor_lim
  have hpc : Multiobjective.IsParetoCritical J x_inf :=
    (zero_mem_gradHull_and_isParetoCritical_of_tendsto_toWeakSpace hconv hdiff
      (hx_weak.comp ht_seq_top)
      (fun k ↦ Optimization.metricProj_mem (nonempty_gradHull J (x (t_seq k)))
        (isClosed_gradHull J (x (t_seq k))) (convex_gradHull J (x (t_seq k))) 0)
      hp_seq_zero).2
  have hwep : Multiobjective.IsWeaklyEfficient Set.univ J x_inf :=
    (Multiobjective.isWeaklyEfficient_univ_iff_isParetoCritical_of_convex hconv
      fun i ↦ hdiff i x_inf).mpr hpc
  exact ⟨x_inf, hpc, hwep, hx_weak⟩

/-- Classical twice-differentiable specialization of
`tendsto_toWeakSpace_paretoCritical_of_isCPSolution`. -/
theorem tendsto_toWeakSpace_paretoCritical_of_isClassicalCPSolution [Fintype ι] [Nonempty ι]
    {J : H → ι → ℝ} {α : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hα : 0 < α) (hconv : ∀ i, ConvexOn ℝ Set.univ (fun y ↦ J y i))
    (hJ : HasBoundedSetLipschitzGrad J)
    (hsol : IsClassicalCPSolution J α x₀ v₀ x) (hbdd : Bornology.IsBounded (x '' Set.Ici 0)) :
    ∃ x_inf : H, Multiobjective.IsParetoCritical J x_inf ∧
      Multiobjective.IsWeaklyEfficient Set.univ J x_inf ∧
      Tendsto (fun t ↦ toWeakSpace ℝ H (x t)) atTop (𝓝 (toWeakSpace ℝ H x_inf)) :=
  tendsto_toWeakSpace_paretoCritical_of_isCPSolution hα hconv hJ hsol.isCPSolution hbdd

end ContinuousAsymptotics

end Papers.arxiv_2207_12707

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiří Benedikt, Petr Girg, Lukáš Kotrla,
   Peter Takáč, "On the strong comparison principle for degenerate elliptic problems with
   convection", arXiv:2202.00106 (v1), https://arxiv.org/abs/2202.00106, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126267. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2202_00106.InteriorMeeting
public import Papers.arxiv_2202_00106.ConvectionCounterexample

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Constant Convection Comparison Principle, Shooting Method, and Boundary Meeting Repair

This module formalizes the constant-convection shooting method and global comparison principle
for one-dimensional degenerate $p$-Laplacian Dirichlet problems ($p > 2$) with constant
convection velocity $b(x) \equiv b_0$ and vanishing reaction $\varphi \equiv 0$, under standard
Lean axioms. It also establishes a verified disproof and sharp boundary-meeting repair for the
derivative-vanishing claim at interior coincidence points, together with concrete instantiations
in the negative-, positive-, and zero-drift regimes.

## Main declarations

* `Papers.«arxiv-2202.00106».flux_add_const_drift_sub_eq_intervalIntegral`,
  `Papers.«arxiv-2202.00106».shooting_flux_diff_eq`:
  integrated constant-drift conservation law and shooting-method flux difference identity
  from a zero-slope meeting point $x_0 \in (-1, 1)$.
* `Papers.«arxiv-2202.00106».shooting_eq_left_of_nonpos_drift`,
  `Papers.«arxiv-2202.00106».shooting_eq_right_of_nonneg_drift`:
  leftward ($b_0 \le 0$) and rightward ($b_0 \ge 0$) propagation of coincidence $u = v$ and
  almost-everywhere source equality $f = g$ from a zero-slope meeting point.
* `Papers.«arxiv-2202.00106».thm_constant_convection_alternatives`:
  unconditional first-derivative tangency and one-sided coincidence/source-equality alternatives
  at any interior coincidence point $x_0 \in (-1, 1)$ with $u(x_0) = v(x_0)$.
* `Papers.«arxiv-2202.00106».thm_constant_convection_scp_repaired`,
  `Papers.«arxiv-2202.00106».constant_convection_comparison_sets_of_boundary_meeting`:
  sharp repaired comparison principle at a boundary meeting point
  $x_0 \in P_0 \cap \overline{P}_1$, yielding $u'(x_0) = v'(x_0) = 0$, both drift alternatives,
  and the exact interval dichotomy for $P_0$ and $P_1$.
* `Papers.«arxiv-2202.00106».constant_zero_drift_global_scp`:
  global strong comparison principle $0 \le u(x) < v(x)$ on $(-1, 1)$ when $b_0 = 0$ under
  `HypothesisH0` alone.
* `Papers.«arxiv-2202.00106».erratum_3_interior_coincidence_deriv_nonzero`,
  `Papers.«arxiv-2202.00106».erratum_3_not_unqualified_zero_deriv`,
  `Papers.«arxiv-2202.00106».erratum_3_interior_coincidence_deriv_nonzero_four`:
  genuine `TauCeti.W1p` counterexamples at $x_0 = -3/4 \in (-1, -1/2)$ showing that
  $u'(x_0) = v'(x_0) = 2 \ne 0$ when $x_0$ lies in the interior of $P_0$.
* `Papers.«arxiv-2202.00106».rem_constant_convection_girg`,
  `Papers.«arxiv-2202.00106».rem_constant_convection_girg_reflected`,
  `Papers.«arxiv-2202.00106».zero_drift_global_scp_witness`:
  concrete instantiations on genuine `TauCeti.W1p` Dirichlet weak solutions in the negative-,
  positive-, and zero-drift regimes.

## Source correspondence

* Constant-convection model `\eqref{eqs:SCP:b_0}`, shooting identity `\eqref{diff:SCP:b_0}`,
  and Theorem `\label{thm-b_0-Hopf's_SCP}` in `arXiv:2202.00106v1` (§3.3, lines 2539–2840).
* Remark `\label{rem-b_0-Hopf's_SCP}` in `arXiv:2202.00106v1` (§3.3, lines 2619–2632).
-/

public section

namespace Papers.arxiv_2202_00106

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal Topology

/-! ### Private integration and comparison helpers -/

private lemma integrableOn_unitIoo_of_memLp_top {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1))) :
    IntegrableOn f (Set.Ioo (-1) 1) volume := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo (-1 : ℝ) 1)) :=
    Real.isFiniteMeasure_restrict_Ioo (-1) 1
  exact hf.integrable le_top

private lemma intervalIntegrable_unitIcc_of_memLp_top {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    {s t : ℝ} (hs : s ∈ Set.Icc (-1) 1) (ht : t ∈ Set.Icc (-1) 1) :
    IntervalIntegrable f volume s t := by
  have hle : (-1 : ℝ) ≤ 1 := by norm_num
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le hle).mpr
    (integrableOn_unitIoo_of_memLp_top hf)).mono_set
    (Set.uIcc_subset_uIcc (Set.uIcc_of_le hle ▸ hs) (Set.uIcc_of_le hle ▸ ht))

private lemma strictComparisonSet_nonempty_of_hypothesisH0 {p : ℝ} {b f g u v : ℝ → ℝ}
    (hp : 2 < p) (hM : HypothesisM b (fun _ _ ↦ 0)) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p b (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p b (fun _ _ ↦ 0) g v) :
    (strictComparisonSet u v).Nonempty := by
  obtain ⟨hf, hg, hfg0, hpos⟩ := hypothesisH0_iff.mp hH0
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := hfg0.mono fun _ h ↦ h.2
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  rcases Set.eq_empty_or_nonempty (strictComparisonSet u v) with hempty | hne
  · exfalso
    have hae : f =ᵐ[volume.restrict (Set.Ioo (-1) 1)] g :=
      (prop_interval_scp_empty hp hM hf hg hfg (isWeakSolution_iff.mpr hu_sol)
        (isWeakSolution_iff.mpr hv_sol) (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1])
        hempty).2.2
    have hnull : volume {x ∈ Set.Ioo (-1) 1 | f x < g x} = 0 := by
      have hsub : {x ∈ Set.Ioo (-1) 1 | f x < g x} ⊆ {x | ¬ f x = g x} ∩ Set.Ioo (-1) 1 :=
        fun _ ⟨hxIoo, hlt⟩ ↦ ⟨hlt.ne, hxIoo⟩
      have hae0 : volume ({x | ¬ f x = g x} ∩ Set.Ioo (-1) 1) = 0 := by
        rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ioo] at hae
        exact hae
      exact measure_mono_null hsub hae0
    exact hpos.ne' hnull
  · exact hne

/-! ### Shooting-method integral identities and one-sided propagation -/

/-- Integrated constant-drift conservation law on $[-1, 1]$: for a weak solution $u$ of
$-(|u'|^{p-2} u')' - b_0 u' = f$ with constant drift $b_0$ and $f \in L^\infty(-1, 1)$,
the combined flux $|u'|^{p-2} u' + b_0 u$ changes between any $x_0, x \in [-1, 1]$ by
$-\int_{x_0}^x f(s)\,\mathrm{d}s$. -/
theorem flux_add_const_drift_sub_eq_intervalIntegral {p b₀ : ℝ} {f u : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hu : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Icc (-1) 1) (hx : x ∈ Set.Icc (-1) 1) :
    (pLaplaceFlux p (derivWithin u (Set.Icc (-1) 1) x) + b₀ * u x) -
        (pLaplaceFlux p (derivWithin u (Set.Icc (-1) 1) x₀) + b₀ * u x₀) =
      -∫ s in x₀..x, f s := by
  have hu_sol : IsWeakSolutionOn (-1) 1 p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u :=
    isWeakSolution_iff.mp hu
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    hu_sol.contDiffOn continuousOn_const continuousOn_const hf
  have hdu_cont : ContinuousOn (derivWithin u (Set.Icc (-1) 1)) (Set.Icc (-1) 1) :=
    hu_c1.continuousOn_derivWithin (uniqueDiffOn_Icc (by norm_num)) le_rfl
  have hflux := hu_sol.flux_sub_eq_intervalIntegral continuousOn_const continuousOn_const hf hx₀ hx
  have hdu_ii : IntervalIntegrable (derivWithin u (Set.Icc (-1) 1)) volume x₀ x :=
    (hdu_cont.mono (Set.uIcc_subset_Icc hx₀ hx)).intervalIntegrable
  have hbdu_ii : IntervalIntegrable (fun s ↦ -b₀ * derivWithin u (Set.Icc (-1) 1) s) volume x₀ x :=
    hdu_ii.const_mul (-b₀)
  have hf_ii : IntervalIntegrable f volume x₀ x :=
    intervalIntegrable_unitIcc_of_memLp_top hf hx₀ hx
  have hftc : (∫ s in x₀..x, derivWithin u (Set.Icc (-1) 1) s) = u x - u x₀ := by
    refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable u
      (derivWithin u (Set.Icc (-1) 1)) Set.countable_empty
      (hu_c1.continuousOn.mono (Set.uIcc_subset_Icc hx₀ hx)) (fun s hs ↦ ?_) hdu_ii
    have hs_Ioo : s ∈ Set.Ioo (-1) 1 :=
      ⟨(le_min hx₀.1 hx.1).trans_lt hs.1.1, hs.1.2.trans_le (max_le hx₀.2 hx.2)⟩
    have hdiff := (hu_c1.differentiableOn one_ne_zero s (Set.Ioo_subset_Icc_self hs_Ioo))
    exact hdiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hs_Ioo.1 hs_Ioo.2)
  have hsplit : (∫ s in x₀..x, (-b₀ * derivWithin u (Set.Icc (-1) 1) s + 0 - f s)) =
      -b₀ * (u x - u x₀) - ∫ s in x₀..x, f s := by
    have hcongr : (∫ s in x₀..x, (-b₀ * derivWithin u (Set.Icc (-1) 1) s + 0 - f s)) =
        ∫ s in x₀..x, (-b₀ * derivWithin u (Set.Icc (-1) 1) s - f s) :=
      intervalIntegral.integral_congr fun s _ ↦ by ring
    rw [hcongr, intervalIntegral.integral_sub hbdu_ii hf_ii,
      intervalIntegral.integral_const_mul, hftc]
  rw [hsplit] at hflux
  linarith

/-- Shooting-method flux difference equation from a zero-slope meeting point $x_0 \in (-1, 1)$:
if $u$ and $v$ solve the constant-convection equation with velocity $b_0$ and sources
$f, g \in L^\infty(-1, 1)$, and $u(x_0) = v(x_0)$ with $u'(x_0) = v'(x_0) = 0$, then for every
$x \in [-1, 1]$, $|v'(x)|^{p-2} v'(x) - |u'(x)|^{p-2} u'(x) =
-b_0 (v(x) - u(x)) - \int_{x_0}^x (g(s) - f(s))\,\mathrm{d}s$. -/
theorem shooting_flux_diff_eq {p b₀ : ℝ} {f g u v : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hu : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    {x₀ x : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1) 1)
    (hmeet : u x₀ = v x₀) (hdu : deriv u x₀ = 0) (hdv : deriv v x₀ = 0)
    (hx : x ∈ Set.Icc (-1) 1) :
    pLaplaceFlux p (derivWithin v (Set.Icc (-1) 1) x) -
        pLaplaceFlux p (derivWithin u (Set.Icc (-1) 1) x) =
      -b₀ * (v x - u x) - ∫ s in x₀..x, (g s - f s) := by
  have hx₀_Icc : x₀ ∈ Set.Icc (-1) 1 := Set.Ioo_subset_Icc_self hx₀
  have hcons_u := flux_add_const_drift_sub_eq_intervalIntegral hf hu hx₀_Icc hx
  have hcons_v := flux_add_const_drift_sub_eq_intervalIntegral hg hv hx₀_Icc hx
  have hdu0 : derivWithin u (Set.Icc (-1) 1) x₀ = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2), hdu]
  have hdv0 : derivWithin v (Set.Icc (-1) 1) x₀ = 0 := by
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx₀.1 hx₀.2), hdv]
  rw [hdu0, pLaplaceFlux_zero, zero_add] at hcons_u
  rw [hdv0, pLaplaceFlux_zero, zero_add] at hcons_v
  have hf_ii : IntervalIntegrable f volume x₀ x :=
    intervalIntegrable_unitIcc_of_memLp_top hf hx₀_Icc hx
  have hg_ii : IntervalIntegrable g volume x₀ x :=
    intervalIntegrable_unitIcc_of_memLp_top hg hx₀_Icc hx
  rw [intervalIntegral.integral_sub hg_ii hf_ii, hmeet] at *
  linarith

/-- Leftward shooting propagation for nonpositive constant drift $b_0 \le 0$: if $p > 2$ and
Dirichlet weak solutions $u, v$ with $f \le g$ a.e. meet at $x_0 \in (-1, 1)$ with
$u'(x_0) = v'(x_0) = 0$, then $u = v$ on $(-1, x_0]$ and $f = g$ a.e. on $(-1, x_0)$. -/
theorem shooting_eq_left_of_nonpos_drift {p b₀ : ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hb₀ : b₀ ≤ 0)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1) 1)
    (hmeet : u x₀ = v x₀) (hdu : deriv u x₀ = 0) (hdv : deriv v x₀ = 0) :
    (∀ x ∈ Set.Ioc (-1) x₀, u x = v x) ∧ f =ᵐ[volume.restrict (Set.Ioo (-1) x₀)] g := by
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  have hu_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u := isWeakSolution_iff.mpr hu_sol
  have hv_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v := isWeakSolution_iff.mpr hv_sol
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp (hypothesisM_const_zero b₀) hf hg hfg hu_w hv_w
      (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1])
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    hu_sol.contDiffOn continuousOn_const continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn continuousOn_const continuousOn_const hg
  have hsub_Icc : Set.Icc (-1) x₀ ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc le_rfl hx₀.2.le
  have hderiv_nonneg : ∀ x ∈ interior (Set.Icc (-1) x₀), 0 ≤ deriv (fun t ↦ v t - u t) x := by
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hx_Icc : x ∈ Set.Icc (-1) 1 := Set.Ioo_subset_Icc_self hx_Ioo
    have hdiff := shooting_flux_diff_eq hf hg hu_w hv_w hx₀ hmeet hdu hdv hx_Icc
    have hdrift_nonneg : 0 ≤ -b₀ * (v x - u x) :=
      mul_nonneg (neg_nonneg.mpr hb₀) (sub_nonneg.mpr (hle x hx_Icc))
    have hint_nonneg : 0 ≤ -∫ s in x₀..x, (g s - f s) := by
      rw [← intervalIntegral.integral_symm, intervalIntegral.integral_of_le hx.2.le,
        integral_Ioc_eq_integral_Ioo]
      refine integral_nonneg_of_ae ?_
      have hfg_sub : f ≤ᵐ[volume.restrict (Set.Ioo x x₀)] g :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo hx.1.le hx₀.2.le) hfg
      exact hfg_sub.mono fun s hs ↦ sub_nonneg.mpr hs
    have hflux_le : pLaplaceFlux p (derivWithin u (Set.Icc (-1) 1) x) ≤
        pLaplaceFlux p (derivWithin v (Set.Icc (-1) 1) x) := by linarith
    have hdw_le : derivWithin u (Set.Icc (-1) 1) x ≤ derivWithin v (Set.Icc (-1) 1) x :=
      (strictMono_pLaplaceFlux (by linarith : 1 < p)).le_iff_le.mp hflux_le
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)] at hdw_le
    rw [deriv_fun_sub (hv_sol.differentiableAt continuousOn_const continuousOn_const hg hx_Ioo)
      (hu_sol.differentiableAt continuousOn_const continuousOn_const hf hx_Ioo)]
    linarith
  have hmono : MonotoneOn (fun t ↦ v t - u t) (Set.Icc (-1) x₀) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (-1) x₀)
      ((hv_c1.continuousOn.sub hu_c1.continuousOn).mono hsub_Icc) ?_ hderiv_nonneg
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hdv_at := hv_sol.differentiableAt continuousOn_const continuousOn_const hg hx_Ioo
    have hdu_at := hu_sol.differentiableAt continuousOn_const continuousOn_const hf hx_Ioo
    exact (hdv_at.sub hdu_at).differentiableWithinAt
  have heq_Ioc : ∀ x ∈ Set.Ioc (-1) x₀, u x = v x := by
    intro x hx
    have h1 := hmono (Set.left_mem_Icc.mpr hx₀.1.le) ⟨hx.1.le, hx.2⟩ hx.1.le
    have h2 := hmono ⟨hx.1.le, hx.2⟩ (Set.right_mem_Icc.mpr hx₀.1.le) hx.2
    dsimp only at h1 h2
    linarith [hu_m1, hv_m1, hmeet]
  refine ⟨heq_Ioc, ?_⟩
  have hsub_Ioo : Set.Ioo (-1) x₀ ⊆ Set.Ioo (-1) 1 := Set.Ioo_subset_Ioo le_rfl hx₀.2.le
  exact (hu_sol.mono_Icc le_rfl hx₀.1 hx₀.2.le).source_ae_eq_of_eqOn
    (hv_sol.mono_Icc le_rfl hx₀.1 hx₀.2.le)
    (hf.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
    (hg.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
    (fun x hx ↦ heq_Ioc x ⟨hx.1, hx.2.le⟩)

/-- Rightward shooting propagation for nonnegative constant drift $b_0 \ge 0$: if $p > 2$ and
Dirichlet weak solutions $u, v$ with $f \le g$ a.e. meet at $x_0 \in (-1, 1)$ with
$u'(x_0) = v'(x_0) = 0$, then $u = v$ on $[x_0, 1)$ and $f = g$ a.e. on $(x_0, 1)$. -/
theorem shooting_eq_right_of_nonneg_drift {p b₀ : ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hb₀ : 0 ≤ b₀)
    (hf : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hg : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)))
    (hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (-1) 1)
    (hmeet : u x₀ = v x₀) (hdu : deriv u x₀ = 0) (hdv : deriv v x₀ = 0) :
    (∀ x ∈ Set.Ico x₀ 1, u x = v x) ∧ f =ᵐ[volume.restrict (Set.Ioo x₀ 1)] g := by
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  have hu_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u := isWeakSolution_iff.mpr hu_sol
  have hv_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v := isWeakSolution_iff.mpr hv_sol
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp (hypothesisM_const_zero b₀) hf hg hfg hu_w hv_w
      (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1])
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    hu_sol.contDiffOn continuousOn_const continuousOn_const hf
  have hv_c1 : ContDiffOn ℝ 1 v (Set.Icc (-1) 1) :=
    hv_sol.contDiffOn continuousOn_const continuousOn_const hg
  have hsub_Icc : Set.Icc x₀ 1 ⊆ Set.Icc (-1) 1 := Set.Icc_subset_Icc hx₀.1.le le_rfl
  have hderiv_nonpos : ∀ x ∈ interior (Set.Icc x₀ 1), deriv (fun t ↦ v t - u t) x ≤ 0 := by
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hx_Icc : x ∈ Set.Icc (-1) 1 := Set.Ioo_subset_Icc_self hx_Ioo
    have hdiff := shooting_flux_diff_eq hf hg hu_w hv_w hx₀ hmeet hdu hdv hx_Icc
    have hdrift_nonpos : -b₀ * (v x - u x) ≤ 0 := by
      have hprod : 0 ≤ b₀ * (v x - u x) := mul_nonneg hb₀ (sub_nonneg.mpr (hle x hx_Icc))
      linarith
    have hint_nonneg : 0 ≤ ∫ s in x₀..x, (g s - f s) := by
      rw [intervalIntegral.integral_of_le hx.1.le, integral_Ioc_eq_integral_Ioo]
      refine integral_nonneg_of_ae ?_
      have hfg_sub : f ≤ᵐ[volume.restrict (Set.Ioo x₀ x)] g :=
        ae_restrict_of_ae_restrict_of_subset (Set.Ioo_subset_Ioo hx₀.1.le hx.2.le) hfg
      exact hfg_sub.mono fun s hs ↦ sub_nonneg.mpr hs
    have hflux_le : pLaplaceFlux p (derivWithin v (Set.Icc (-1) 1) x) ≤
        pLaplaceFlux p (derivWithin u (Set.Icc (-1) 1) x) := by linarith
    have hdw_le : derivWithin v (Set.Icc (-1) 1) x ≤ derivWithin u (Set.Icc (-1) 1) x :=
      (strictMono_pLaplaceFlux (by linarith : 1 < p)).le_iff_le.mp hflux_le
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2),
      derivWithin_of_mem_nhds (Icc_mem_nhds hx_Ioo.1 hx_Ioo.2)] at hdw_le
    rw [deriv_fun_sub (hv_sol.differentiableAt continuousOn_const continuousOn_const hg hx_Ioo)
      (hu_sol.differentiableAt continuousOn_const continuousOn_const hf hx_Ioo)]
    linarith
  have hanti : AntitoneOn (fun t ↦ v t - u t) (Set.Icc x₀ 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc x₀ 1)
      ((hv_c1.continuousOn.sub hu_c1.continuousOn).mono hsub_Icc) ?_ hderiv_nonpos
    intro x hx
    rw [interior_Icc] at hx
    have hx_Ioo : x ∈ Set.Ioo (-1) 1 := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hdv_at := hv_sol.differentiableAt continuousOn_const continuousOn_const hg hx_Ioo
    have hdu_at := hu_sol.differentiableAt continuousOn_const continuousOn_const hf hx_Ioo
    exact (hdv_at.sub hdu_at).differentiableWithinAt
  have heq_Ico : ∀ x ∈ Set.Ico x₀ 1, u x = v x := by
    intro x hx
    have h1 := hanti (Set.left_mem_Icc.mpr hx₀.2.le) ⟨hx.1, hx.2.le⟩ hx.1
    have h2 := hanti ⟨hx.1, hx.2.le⟩ (Set.right_mem_Icc.mpr hx₀.2.le) hx.2.le
    dsimp only at h1 h2
    linarith [hu_p1, hv_p1, hmeet]
  refine ⟨heq_Ico, ?_⟩
  have hsub_Ioo : Set.Ioo x₀ 1 ⊆ Set.Ioo (-1) 1 := Set.Ioo_subset_Ioo hx₀.1.le le_rfl
  exact (hu_sol.mono_Icc hx₀.1.le hx₀.2 le_rfl).source_ae_eq_of_eqOn
    (hv_sol.mono_Icc hx₀.1.le hx₀.2 le_rfl)
    (hf.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
    (hg.mono_measure (Measure.restrict_mono hsub_Ioo le_rfl))
    (fun x hx ↦ heq_Ico x ⟨hx.1.le, hx.2⟩)

/-! ### Constant-convection comparison principle and zero-drift corollary -/

private lemma const_drift_interval_endpoints {p b₀ : ℝ} {f g u v : ℝ → ℝ} {x₀ : ℝ}
    (hp : 2 < p) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    (hx₀ : x₀ ∈ Set.Ioo (-1) 1) (hmeet : u x₀ = v x₀) :
    ∃ a_neg a_pos : ℝ,
      -1 ≤ a_neg ∧ a_neg < a_pos ∧ a_pos ≤ 1 ∧
      strictComparisonSet u v = Set.Ioo a_neg a_pos ∧
      (b₀ ≤ 0 → a_pos = 1 ∧ x₀ ≤ a_neg ∧ -1 < a_neg) ∧
      (0 ≤ b₀ → a_neg = -1 ∧ a_pos ≤ x₀ ∧ a_pos < 1) ∧
      (-1 < a_neg → (∀ x ∈ Set.Ioc (-1) a_neg, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioc (-1) a_neg)] g ∧
        deriv u a_neg = 0 ∧ deriv v a_neg = 0) ∧
      (a_pos < 1 → (∀ x ∈ Set.Ico a_pos 1, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ico a_pos 1)] g ∧
        deriv u a_pos = 0 ∧ deriv v a_pos = 0) := by
  obtain ⟨hf, hg, hfg0, _⟩ := hypothesisH0_iff.mp hH0
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := hfg0.mono fun _ h ↦ h.2
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  have hu_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u := isWeakSolution_iff.mpr hu_sol
  have hv_w : IsWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v := isWeakSolution_iff.mpr hv_sol
  have hM : HypothesisM (fun _ ↦ b₀) (fun _ _ ↦ 0) := hypothesisM_const_zero b₀
  have hP1 : (strictComparisonSet u v).Nonempty :=
    strictComparisonSet_nonempty_of_hypothesisH0 hp hM hH0 hu hv
  obtain ⟨a_neg, a_pos, ha_neg_ge, ha_lt, ha_pos_le, hP1_eq, _, hleft_law, hright_law, _⟩ :=
    prop_interval_scp_nonempty hp hM hf hg hfg hu_w hv_w
      (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1]) hP1
  have hx₀_out : x₀ ≤ a_neg ∨ a_pos ≤ x₀ := by
    by_contra h
    push Not at h
    have hx₀_P1 : x₀ ∈ strictComparisonSet u v := hP1_eq.symm ▸ h
    exact (mem_strictComparisonSet_iff.mp hx₀_P1).2.ne hmeet
  refine ⟨a_neg, a_pos, ha_neg_ge, ha_lt, ha_pos_le, hP1_eq, ?_, ?_, hleft_law, hright_law⟩
  · intro hb₀
    have ha_pos_eq : a_pos = 1 := by
      by_contra hne
      have ha_pos_lt : a_pos < 1 := lt_of_le_of_ne ha_pos_le hne
      obtain ⟨h_eq_r, _, hdu_r, hdv_r⟩ := hright_law ha_pos_lt
      have ha_pos_Ioo : a_pos ∈ Set.Ioo (-1) 1 := ⟨ha_neg_ge.trans_lt ha_lt, ha_pos_lt⟩
      have hshoot := (shooting_eq_left_of_nonpos_drift hp hb₀ hf hg hfg hu hv ha_pos_Ioo
        (h_eq_r a_pos (Set.left_mem_Ico.mpr ha_pos_lt)) hdu_r hdv_r).1
      set m : ℝ := (a_neg + a_pos) / 2 with hm
      have hm_P1 : m ∈ strictComparisonSet u v := by
        rw [hP1_eq]
        exact ⟨by linarith [hm], by linarith [hm]⟩
      have hm_eq : u m = v m := hshoot m ⟨by linarith [hm], by linarith [hm]⟩
      exact (mem_strictComparisonSet_iff.mp hm_P1).2.ne hm_eq
    have hx₀_le : x₀ ≤ a_neg := hx₀_out.resolve_right (by linarith [hx₀.2, ha_pos_eq])
    exact ⟨ha_pos_eq, hx₀_le, hx₀.1.trans_le hx₀_le⟩
  · intro hb₀
    have ha_neg_eq : a_neg = -1 := by
      by_contra hne
      have ha_neg_gt : -1 < a_neg := lt_of_le_of_ne ha_neg_ge (Ne.symm hne)
      obtain ⟨h_eq_l, _, hdu_l, hdv_l⟩ := hleft_law ha_neg_gt
      have ha_neg_Ioo : a_neg ∈ Set.Ioo (-1) 1 := ⟨ha_neg_gt, ha_lt.trans_le ha_pos_le⟩
      have hshoot := (shooting_eq_right_of_nonneg_drift hp hb₀ hf hg hfg hu hv ha_neg_Ioo
        (h_eq_l a_neg (Set.right_mem_Ioc.mpr ha_neg_gt)) hdu_l hdv_l).1
      set m : ℝ := (a_neg + a_pos) / 2 with hm
      have hm_P1 : m ∈ strictComparisonSet u v := by
        rw [hP1_eq]
        exact ⟨by linarith [hm], by linarith [hm]⟩
      have hm_eq : u m = v m := hshoot m ⟨by linarith [hm], by linarith [hm]⟩
      exact (mem_strictComparisonSet_iff.mp hm_P1).2.ne hm_eq
    have ha_pos_le_x₀ : a_pos ≤ x₀ := hx₀_out.resolve_left (by linarith [hx₀.1, ha_neg_eq])
    exact ⟨ha_neg_eq, ha_pos_le_x₀, ha_pos_le_x₀.trans_lt hx₀.2⟩

/-- Unconditional constant-convection comparison alternatives at an arbitrary interior
coincidence point $x_0 \in (-1, 1)$: for $p > 2$, constant drift $b_0$, zero reaction, and
sources satisfying `HypothesisH0`, any interior point $x_0$ with $u(x_0) = v(x_0)$ satisfies
$u'(x_0) = v'(x_0)$, together with leftward coincidence on $(-1, x_0]$ when $b_0 \le 0$ and
rightward coincidence on $[x_0, 1)$ when $b_0 \ge 0$. -/
theorem thm_constant_convection_alternatives {p b₀ : ℝ} {f g u v : ℝ → ℝ} {x₀ : ℝ}
    (hp : 2 < p) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    (hx₀ : x₀ ∈ Set.Ioo (-1) 1) (hmeet : u x₀ = v x₀) :
    deriv u x₀ = deriv v x₀ ∧
      (b₀ ≤ 0 → (∀ x ∈ Set.Ioc (-1) x₀, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioo (-1) x₀)] g) ∧
      (0 ≤ b₀ → (∀ x ∈ Set.Ico x₀ 1, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioo x₀ 1)] g) := by
  obtain ⟨hf, hg, hfg0, _⟩ := hypothesisH0_iff.mp hH0
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g := hfg0.mono fun _ h ↦ h.2
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  have hle : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp (hypothesisM_const_zero b₀) hf hg hfg (isWeakSolution_iff.mpr hu_sol)
      (isWeakSolution_iff.mpr hv_sol) (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1])
  have hderiv_eq : deriv u x₀ = deriv v x₀ :=
    deriv_eq_of_mem_coincidenceSet hle
      (hu_sol.differentiableAt continuousOn_const continuousOn_const hf hx₀)
      (hv_sol.differentiableAt continuousOn_const continuousOn_const hg hx₀)
      (mem_coincidenceSet_iff.mpr ⟨hx₀, hmeet⟩)
  obtain ⟨a_neg, a_pos, _, _, _, _, hnonpos, hnonneg, hleft_law, hright_law⟩ :=
    const_drift_interval_endpoints hp hH0 hu hv hx₀ hmeet
  refine ⟨hderiv_eq, fun hb₀ ↦ ?_, fun hb₀ ↦ ?_⟩
  · obtain ⟨_, hx₀_le, ha_neg_gt⟩ := hnonpos hb₀
    obtain ⟨h_eq_l, h_ae_l, _, _⟩ := hleft_law ha_neg_gt
    refine ⟨fun x hx ↦ h_eq_l x ⟨hx.1, hx.2.trans hx₀_le⟩, ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ioc_self.trans (Set.Ioc_subset_Ioc_right hx₀_le)) h_ae_l
  · obtain ⟨_, ha_pos_le_x₀, ha_pos_lt⟩ := hnonneg hb₀
    obtain ⟨h_eq_r, h_ae_r, _, _⟩ := hright_law ha_pos_lt
    refine ⟨fun x hx ↦ h_eq_r x ⟨ha_pos_le_x₀.trans hx.1, hx.2⟩, ?_⟩
    exact ae_restrict_of_ae_restrict_of_subset
      (Set.Ioo_subset_Ico_self.trans (Set.Ico_subset_Ico_left ha_pos_le_x₀)) h_ae_r

/-- Sharp repaired constant-convection comparison principle at a boundary meeting point
$x_0 \in P_0 \cap \overline{P}_1$: under $p > 2$, constant drift $b_0$, zero reaction, and
`HypothesisH0`, both derivatives vanish ($u'(x_0) = v'(x_0) = 0$) and both drift alternatives
hold. -/
theorem thm_constant_convection_scp_repaired {p b₀ : ℝ} {f g u v : ℝ → ℝ} {x₀ : ℝ}
    (hp : 2 < p) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v)) :
    deriv u x₀ = 0 ∧ deriv v x₀ = 0 ∧
      (b₀ ≤ 0 → (∀ x ∈ Set.Ioc (-1) x₀, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioo (-1) x₀)] g) ∧
      (0 ≤ b₀ → (∀ x ∈ Set.Ico x₀ 1, u x = v x) ∧
        f =ᵐ[volume.restrict (Set.Ioo x₀ 1)] g) := by
  obtain ⟨hx₀_Ioo, hmeet⟩ := mem_coincidenceSet_iff.mp hx₀.1
  obtain ⟨a_neg, a_pos, _, ha_lt, _, hP1_eq, _, _, hleft_law, hright_law⟩ :=
    const_drift_interval_endpoints hp hH0 hu hv hx₀_Ioo hmeet
  have hx₀_Icc : x₀ ∈ Set.Icc a_neg a_pos := by
    have hcl := hx₀.2
    rw [hP1_eq, closure_Ioo ha_lt.ne] at hcl
    exact hcl
  have hx₀_not_Ioo : x₀ ∉ Set.Ioo a_neg a_pos := by
    rw [← hP1_eq, mem_strictComparisonSet_iff]
    intro h
    exact h.2.ne hmeet
  have hderiv_zero : deriv u x₀ = 0 ∧ deriv v x₀ = 0 := by
    rcases hx₀_Icc.1.eq_or_lt with hxa | hgt
    · rw [← hxa]
      obtain ⟨_, _, hdu, hdv⟩ := hleft_law (hxa.symm ▸ hx₀_Ioo.1)
      exact ⟨hdu, hdv⟩
    · rcases hx₀_Icc.2.eq_or_lt with hxa | hlt
      · rw [hxa]
        obtain ⟨_, _, hdu, hdv⟩ := hright_law (hxa ▸ hx₀_Ioo.2)
        exact ⟨hdu, hdv⟩
      · exact (hx₀_not_Ioo ⟨hgt, hlt⟩).elim
  obtain ⟨_, halt1, halt2⟩ := thm_constant_convection_alternatives hp hH0 hu hv hx₀_Ioo hmeet
  exact ⟨hderiv_zero.1, hderiv_zero.2, halt1, halt2⟩

/-- Exact comparison-set dichotomy at a boundary meeting point $x_0 \in P_0 \cap \overline{P}_1$
for constant drift $b_0$: $P_0 = (-1, x_0]$ and $P_1 = (x_0, 1)$ when $b_0 \le 0$, whereas
$P_0 = [x_0, 1)$ and $P_1 = (-1, x_0)$ when $b_0 \ge 0$. -/
theorem constant_convection_comparison_sets_of_boundary_meeting {p b₀ : ℝ} {f g u v : ℝ → ℝ}
    {x₀ : ℝ} (hp : 2 < p) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v)
    (hx₀ : x₀ ∈ coincidenceSet u v ∩ closure (strictComparisonSet u v)) :
    (b₀ ≤ 0 → strictComparisonSet u v = Set.Ioo x₀ 1 ∧ coincidenceSet u v = Set.Ioc (-1) x₀) ∧
      (0 ≤ b₀ → strictComparisonSet u v = Set.Ioo (-1) x₀ ∧ coincidenceSet u v = Set.Ico x₀ 1) := by
  obtain ⟨hx₀_Ioo, hmeet⟩ := mem_coincidenceSet_iff.mp hx₀.1
  obtain ⟨a_neg, a_pos, _, ha_lt, _, hP1_eq, hnonpos, hnonneg, hleft_law, hright_law⟩ :=
    const_drift_interval_endpoints hp hH0 hu hv hx₀_Ioo hmeet
  have hx₀_Icc : x₀ ∈ Set.Icc a_neg a_pos := by
    have hcl := hx₀.2
    rw [hP1_eq, closure_Ioo ha_lt.ne] at hcl
    exact hcl
  refine ⟨fun hb₀ ↦ ?_, fun hb₀ ↦ ?_⟩
  · obtain ⟨ha_pos_eq, hx₀_le, ha_neg_gt⟩ := hnonpos hb₀
    have ha_neg_eq : a_neg = x₀ := le_antisymm hx₀_Icc.1 hx₀_le
    obtain ⟨h_eq_l, _, _, _⟩ := hleft_law ha_neg_gt
    rw [ha_neg_eq, ha_pos_eq] at hP1_eq
    refine ⟨hP1_eq, ?_⟩
    ext x
    rw [mem_coincidenceSet_iff, Set.mem_Ioc]
    refine ⟨fun ⟨hx, hux⟩ ↦ ⟨hx.1, ?_⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨h1, h2.trans_lt hx₀_Ioo.2⟩, h_eq_l x ⟨h1, h2.trans hx₀_le⟩⟩⟩
    by_contra hgt
    push Not at hgt
    have hm : x ∈ strictComparisonSet u v := hP1_eq.symm ▸ ⟨hgt, hx.2⟩
    exact (mem_strictComparisonSet_iff.mp hm).2.ne hux
  · obtain ⟨ha_neg_eq, ha_pos_le, ha_pos_lt⟩ := hnonneg hb₀
    have ha_pos_eq : a_pos = x₀ := le_antisymm ha_pos_le hx₀_Icc.2
    obtain ⟨h_eq_r, _, _, _⟩ := hright_law ha_pos_lt
    rw [ha_neg_eq, ha_pos_eq] at hP1_eq
    refine ⟨hP1_eq, ?_⟩
    ext x
    rw [mem_coincidenceSet_iff, Set.mem_Ico]
    refine ⟨fun ⟨hx, hux⟩ ↦ ⟨?_, hx.2⟩, fun ⟨h1, h2⟩ ↦
      ⟨⟨hx₀_Ioo.1.trans_le h1, h2⟩, h_eq_r x ⟨ha_pos_le.trans h1, h2⟩⟩⟩
    by_contra hlt
    push Not at hlt
    have hm : x ∈ strictComparisonSet u v := hP1_eq.symm ▸ ⟨hx.1, hlt⟩
    exact (mem_strictComparisonSet_iff.mp hm).2.ne hux

/-- Global strong comparison principle for vanishing convection velocity $b_0 = 0$: under
$p > 2$, zero reaction, and `HypothesisH0` alone (without boundary source-separation hypotheses),
the interior coincidence set is empty and $0 \le u(x) < v(x)$ holds for every $x \in (-1, 1)$. -/
theorem constant_zero_drift_global_scp {p : ℝ} {f g u v : ℝ → ℝ}
    (hp : 2 < p) (hH0 : HypothesisH0 f g)
    (hu : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) f u)
    (hv : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) g v) :
    coincidenceSet u v = ∅ ∧ ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ u x ∧ u x < v x := by
  obtain ⟨hf, hg, hfg0, _⟩ := hypothesisH0_iff.mp hH0
  have h0f : (fun _ ↦ (0 : ℝ)) ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] f :=
    hfg0.mono fun _ h ↦ h.1
  have hfg : f ≤ᵐ[volume.restrict (Set.Ioo (-1) 1)] g :=
    hfg0.mono fun _ h ↦ h.2
  obtain ⟨hu_sol, hu_m1, hu_p1⟩ := isDirichletWeakSolution_iff.mp hu
  obtain ⟨hv_sol, hv_m1, hv_p1⟩ := isDirichletWeakSolution_iff.mp hv
  have hM : HypothesisM (fun _ ↦ (0 : ℝ)) (fun _ _ ↦ 0) := hypothesisM_const_zero 0
  have h0u : ∀ x ∈ Set.Icc (-1) 1, 0 ≤ u x :=
    prop_weak_comparison hp hM (memLp_const 0) hf h0f
      (isWeakSolution_iff.mpr (isDirichletWeakSolution_iff.mp
        (IsWeakSolution.zero_solution (by linarith : 1 < p) (fun _ ↦ 0))).1)
      (isWeakSolution_iff.mpr hu_sol) (by rw [hu_m1]) (by rw [hu_p1])
  have huv : ∀ x ∈ Set.Icc (-1) 1, u x ≤ v x :=
    prop_weak_comparison hp hM hf hg hfg
      (isWeakSolution_iff.mpr hu_sol) (isWeakSolution_iff.mpr hv_sol)
      (by rw [hu_m1, hv_m1]) (by rw [hu_p1, hv_p1])
  have hempty : coincidenceSet u v = ∅ := by
    by_contra hne
    obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hne
    obtain ⟨hx₀_Ioo, hmeet⟩ := mem_coincidenceSet_iff.mp hx₀
    obtain ⟨_, halt1, halt2⟩ := thm_constant_convection_alternatives hp hH0 hu hv hx₀_Ioo hmeet
    have heq_all : ∀ x ∈ Set.Ioo (-1) 1, u x = v x := fun x hx ↦ by
      rcases le_total x x₀ with hle | hge
      · exact (halt1 le_rfl).1 x ⟨hx.1, hle⟩
      · exact (halt2 le_rfl).1 x ⟨hge, hx.2⟩
    obtain ⟨y, hy⟩ := strictComparisonSet_nonempty_of_hypothesisH0 hp hM hH0 hu hv
    obtain ⟨hy_Ioo, hlt⟩ := mem_strictComparisonSet_iff.mp hy
    exact hlt.ne (heq_all y hy_Ioo)
  refine ⟨hempty, fun x hx ↦ ⟨h0u x (Set.Ioo_subset_Icc_self hx), ?_⟩⟩
  refine lt_of_le_of_ne (huv x (Set.Ioo_subset_Icc_self hx)) ?_
  intro hux
  have hmem : x ∈ coincidenceSet u v := mem_coincidenceSet_iff.mpr ⟨hx, hux⟩
  rw [hempty] at hmem
  exact hmem

/-! ### Verified counterexample to unqualified zero derivative at interior coincidence points -/

/-- Counterexample on genuine `TauCeti.W1p` Dirichlet weak solutions for every $p > 2$:
at the interior coincidence point $x_0 = -3/4 \in (-1, -1/2)$, `girgU p` and `girgV p` satisfy
all hypotheses of the constant-convection comparison theorem (`HypothesisH0`, constant drift
`girgDrift p`, homogeneous Dirichlet boundary values, and $u(-3/4) = v(-3/4)$), yet
$x_0 \notin \overline{P}_1$ and $u'(-3/4) = v'(-3/4) = 2 \ne 0$. -/
theorem erratum_3_interior_coincidence_deriv_nonzero {p : ℝ} (hp : 2 < p) :
    HypothesisH0 (girgSourceF p) (girgSourceG p) ∧
      IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceF p) (girgU p) ∧
      IsDirichletWeakSolution p (fun _ ↦ girgDrift p) (fun _ _ ↦ 0) (girgSourceG p) (girgV p) ∧
      (-3 / 4 : ℝ) ∈ Set.Ioo (-1) 1 ∧
      girgU p (-3 / 4) = girgV p (-3 / 4) ∧
      (-3 / 4 : ℝ) ∉ closure (strictComparisonSet (girgU p) (girgV p)) ∧
      deriv (girgU p) (-3 / 4) = 2 ∧ deriv (girgV p) (-3 / 4) = 2 ∧
      deriv (girgU p) (-3 / 4) ≠ 0 ∧ deriv (girgV p) (-3 / 4) ≠ 0 := by
  refine ⟨hypothesisH0_girgSource hp, isDirichletWeakSolution_girgU hp,
    isDirichletWeakSolution_girgV hp, by norm_num, ?_, ?_,
    deriv_girgU_neg_three_quarters p, deriv_girgV_neg_three_quarters p, ?_, ?_⟩
  · rw [girgU_neg_three_quarters, girgV_neg_three_quarters]
  · rw [strictComparisonSet_girgU_girgV hp, closure_Ioo (by norm_num)]
    norm_num
  · rw [deriv_girgU_neg_three_quarters]; norm_num
  · rw [deriv_girgV_neg_three_quarters]; norm_num

/-- Explicit refutation of the unqualified derivative-vanishing statement for every $p > 2$:
assuming only $x_0 \in (-1, 1)$ and $u(x_0) = v(x_0)$ does not imply $u'(x_0) = v'(x_0) = 0$. -/
theorem erratum_3_not_unqualified_zero_deriv {p : ℝ} (hp : 2 < p) :
    ¬ ∀ (b₀ : ℝ) (f g u v : ℝ → ℝ) (x₀ : ℝ),
      HypothesisH0 f g →
      IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) f u →
      IsDirichletWeakSolution p (fun _ ↦ b₀) (fun _ _ ↦ 0) g v →
      x₀ ∈ Set.Ioo (-1) 1 →
      u x₀ = v x₀ →
      deriv u x₀ = 0 ∧ deriv v x₀ = 0 := by
  intro hall
  obtain ⟨hH0, hu, hv, hx₀, hmeet, _, _, _, hdu_ne, _⟩ :=
    erratum_3_interior_coincidence_deriv_nonzero hp
  exact hdu_ne (hall (girgDrift p) (girgSourceF p) (girgSourceG p) (girgU p) (girgV p)
    (-3 / 4) hH0 hu hv hx₀ hmeet).1

/-- Concrete quartic ($p = 4$) specialization of the interior-coincidence nonzero-derivative
counterexample at $x_0 = -3/4$. -/
theorem erratum_3_interior_coincidence_deriv_nonzero_four :
    HypothesisH0 (girgSourceF 4) (girgSourceG 4) ∧
      IsDirichletWeakSolution 4 (fun _ ↦ girgDrift 4) (fun _ _ ↦ 0) (girgSourceF 4) (girgU 4) ∧
      IsDirichletWeakSolution 4 (fun _ ↦ girgDrift 4) (fun _ _ ↦ 0) (girgSourceG 4) (girgV 4) ∧
      (-3 / 4 : ℝ) ∈ Set.Ioo (-1) 1 ∧
      girgU 4 (-3 / 4) = girgV 4 (-3 / 4) ∧
      (-3 / 4 : ℝ) ∉ closure (strictComparisonSet (girgU 4) (girgV 4)) ∧
      deriv (girgU 4) (-3 / 4) = 2 ∧ deriv (girgV 4) (-3 / 4) = 2 ∧
      deriv (girgU 4) (-3 / 4) ≠ 0 ∧ deriv (girgV 4) (-3 / 4) ≠ 0 :=
  erratum_3_interior_coincidence_deriv_nonzero (by norm_num)

/-! ### Concrete instantiations in negative-, positive-, and zero-drift regimes -/

/-- Instantiation of the repaired constant-convection comparison principle (negative-drift
alternative) on the explicit constant-convection pair `girgU p`, `girgV p` with drift
`girgDrift p < 0` at the boundary meeting point $x_0 = -1/2 \in P_0 \cap \overline{P}_1$. -/
theorem rem_constant_convection_girg {p : ℝ} (hp : 2 < p) :
    girgDrift p < 0 ∧
      (-1 / 2 : ℝ) ∈
        coincidenceSet (girgU p) (girgV p) ∩ closure (strictComparisonSet (girgU p) (girgV p)) ∧
      deriv (girgU p) (-1 / 2) = 0 ∧
      deriv (girgV p) (-1 / 2) = 0 ∧
      (∀ x ∈ Set.Ioc (-1) (-1 / 2), girgU p x = girgV p x) ∧
      girgSourceF p =ᵐ[volume.restrict (Set.Ioo (-1) (-1 / 2))] girgSourceG p := by
  have hmem : (-1 / 2 : ℝ) ∈
      coincidenceSet (girgU p) (girgV p) ∩ closure (strictComparisonSet (girgU p) (girgV p)) := by
    refine ⟨?_, ?_⟩
    · rw [coincidenceSet_girgU_girgV hp]
      norm_num
    · rw [strictComparisonSet_girgU_girgV hp, closure_Ioo (by norm_num)]
      norm_num
  obtain ⟨hdu, hdv, halt1, _⟩ := thm_constant_convection_scp_repaired hp
    (hypothesisH0_girgSource hp) (isDirichletWeakSolution_girgU hp)
    (isDirichletWeakSolution_girgV hp) hmem
  obtain ⟨heq, hae⟩ := halt1 (girgDrift_neg hp).le
  exact ⟨girgDrift_neg hp, hmem, hdu, hdv, heq, hae⟩

/-- Reflected instantiation of the repaired constant-convection comparison principle
(positive-drift alternative) on $x \mapsto \mathrm{girgU}(p, -x)$ and
$x \mapsto \mathrm{girgV}(p, -x)$ with constant drift $-\mathrm{girgDrift}(p) > 0$ at the
boundary meeting point $x_0 = 1/2$. -/
theorem rem_constant_convection_girg_reflected {p : ℝ} (hp : 2 < p) :
    0 < -girgDrift p ∧
      (1 / 2 : ℝ) ∈
        coincidenceSet (fun x ↦ girgU p (-x)) (fun x ↦ girgV p (-x)) ∩
          closure (strictComparisonSet (fun x ↦ girgU p (-x)) (fun x ↦ girgV p (-x))) ∧
      deriv (fun x ↦ girgU p (-x)) (1 / 2) = 0 ∧
      deriv (fun x ↦ girgV p (-x)) (1 / 2) = 0 ∧
      (∀ x ∈ Set.Ico (1 / 2) 1, girgU p (-x) = girgV p (-x)) ∧
      (fun x ↦ girgSourceF p (-x)) =ᵐ[volume.restrict (Set.Ioo (1 / 2) 1)]
        (fun x ↦ girgSourceG p (-x)) := by
  let uR : ℝ → ℝ := fun x ↦ girgU p (-x)
  let vR : ℝ → ℝ := fun x ↦ girgV p (-x)
  let fR : ℝ → ℝ := fun x ↦ girgSourceF p (-x)
  let gR : ℝ → ℝ := fun x ↦ girgSourceG p (-x)
  let e : ℝ ≃ₗᵢ[ℝ] ℝ := LinearIsometryEquiv.neg ℝ
  have he : ∀ x : ℝ, e x = -x := fun _ ↦ rfl
  have huR : IsDirichletWeakSolution p (fun _ ↦ -girgDrift p) (fun _ _ ↦ 0) fR uR :=
    (isDirichletWeakSolution_girgU hp).comp_neg
  have hvR : IsDirichletWeakSolution p (fun _ ↦ -girgDrift p) (fun _ _ ↦ 0) gR vR :=
    (isDirichletWeakSolution_girgV hp).comp_neg
  have hmp : MeasurePreserving e
      (volume.restrict (Set.Ioo (-1 : ℝ) 1)) (volume.restrict (Set.Ioo (-1 : ℝ) 1)) := by
    have hpre : Set.Ioo (-1 : ℝ) 1 = e ⁻¹' Set.Ioo (-1 : ℝ) 1 := by
      ext x
      simp only [Set.mem_preimage, he, Set.mem_Ioo]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    conv_lhs => rw [hpre]
    exact e.measurePreserving.restrict_preimage measurableSet_Ioo
  obtain ⟨hf, hg, hfg0, hpos⟩ := hypothesisH0_iff.mp (hypothesisH0_girgSource hp)
  have hH0R : HypothesisH0 fR gR := by
    rw [hypothesisH0_iff]
    refine ⟨hf.comp_measurePreserving hmp, hg.comp_measurePreserving hmp,
      hmp.quasiMeasurePreserving.ae hfg0, ?_⟩
    have hset : {x ∈ Set.Ioo (-1 : ℝ) 1 | fR x < gR x} =
        e ⁻¹' {x ∈ Set.Ioo (-1 : ℝ) 1 | girgSourceF p x < girgSourceG p x} := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, he, Set.mem_Ioo, fR, gR]
      exact ⟨fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨by linarith, by linarith⟩, hlt⟩,
        fun ⟨⟨h1, h2⟩, hlt⟩ ↦ ⟨⟨by linarith, by linarith⟩, hlt⟩⟩
    rw [hset, e.measurePreserving.measure_preimage_emb e.toHomeomorph.measurableEmbedding]
    exact hpos
  have hP0R : coincidenceSet uR vR = Set.Ico (1 / 2) 1 := by
    ext x
    rw [mem_coincidenceSet_iff, Set.mem_Ico]
    have hmem_neg : -x ∈ coincidenceSet (girgU p) (girgV p) ↔ -x ∈ Set.Ioc (-1) (-1 / 2) := by
      rw [coincidenceSet_girgU_girgV hp]
    rw [mem_coincidenceSet_iff, Set.mem_Ioo, Set.mem_Ioc] at hmem_neg
    constructor
    · intro ⟨⟨h1, h2⟩, heq⟩
      have h := hmem_neg.mp ⟨⟨by linarith, by linarith⟩, heq⟩
      exact ⟨by linarith, h2⟩
    · intro ⟨h1, h2⟩
      have h := hmem_neg.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith, h2⟩, h.2⟩
  have hP1R : strictComparisonSet uR vR = Set.Ioo (-1) (1 / 2) := by
    ext x
    rw [mem_strictComparisonSet_iff, Set.mem_Ioo]
    have hmem_neg : -x ∈ strictComparisonSet (girgU p) (girgV p) ↔ -x ∈ Set.Ioo (-1 / 2) 1 := by
      rw [strictComparisonSet_girgU_girgV hp]
    rw [mem_strictComparisonSet_iff, Set.mem_Ioo, Set.mem_Ioo] at hmem_neg
    constructor
    · intro ⟨⟨h1, h2⟩, hlt⟩
      have h := hmem_neg.mp ⟨⟨by linarith, by linarith⟩, hlt⟩
      exact ⟨h1, by linarith⟩
    · intro ⟨h1, h2⟩
      have h := hmem_neg.mpr ⟨by linarith, by linarith⟩
      exact ⟨⟨h1, by linarith⟩, h.2⟩
  have hmem : (1 / 2 : ℝ) ∈ coincidenceSet uR vR ∩ closure (strictComparisonSet uR vR) := by
    rw [hP0R, hP1R, closure_Ioo (by norm_num)]
    constructor <;> norm_num
  have hb_pos : 0 < -girgDrift p := neg_pos.mpr (girgDrift_neg hp)
  obtain ⟨hdu, hdv, _, halt2⟩ := thm_constant_convection_scp_repaired hp hH0R huR hvR hmem
  obtain ⟨heq, hae⟩ := halt2 hb_pos.le
  exact ⟨hb_pos, hmem, hdu, hdv, heq, hae⟩

private lemma isDirichletWeakSolution_zero_drift_parabola {p c : ℝ} (hp : 2 < p) (hc : 0 < c) :
    IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0)
      (fun x ↦ (2 * c) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)) (fun x ↦ c * (1 - x ^ 2)) := by
  let f : ℝ → ℝ := fun x ↦ (2 * c) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)
  let u : ℝ → ℝ := fun x ↦ c * (1 - x ^ 2)
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hf_memLp : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
    (hf_cont.continuousOn (s := Set.Icc (-1) 1)).memLp_restrict_of_subset_isCompact (μ := volume)
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤
  have hu_c1 : ContDiffOn ℝ 1 u (Set.Icc (-1) 1) :=
    (contDiff_const.mul (contDiff_const.sub (contDiff_id.pow 2))).contDiffOn
  have hdu : ∀ t : ℝ, deriv u t = -(2 * c) * t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ c * ((1 : ℝ) - s * s))
        (c * (0 - (1 * t + t * 1))) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).mul (hasDerivAt_id t))).const_mul c
    have hd : HasDerivAt u (-(2 * c) * t) t := by
      have hueq : u = fun s : ℝ ↦ c * ((1 : ℝ) - s * s) := funext fun s ↦ by dsimp only [u]; ring
      rw [hueq, show -(2 * c) * t = c * (0 - (1 * t + t * 1)) by ring]
      exact h1
    exact hd.deriv
  have hu_sol : IsWeakSolutionOn (-1) 1 p (fun _ ↦ 0) (fun _ _ ↦ 0) f u := by
    refine isWeakSolutionOn_of_hasDerivAt_off_countable (by norm_num) (by linarith : 1 < p)
      continuousOn_const continuousOn_const hf_memLp hu_c1 Set.countable_empty fun x _ ↦ ?_
    have h2c : 0 < 2 * c := by positivity
    have hflux_eq : (fun t ↦ pLaplaceFlux p (deriv u t)) =
        fun t ↦ -((2 * c) ^ (p - 1)) * pLaplaceFlux p t := by
      funext t
      rw [hdu t, pLaplaceFlux_apply, pLaplaceFlux_apply, show -(2 * c) * t = -((2 * c) * t) by ring,
        abs_neg, abs_mul, abs_of_pos h2c, Real.mul_rpow h2c.le (abs_nonneg t),
        show p - 1 = (p - 2) + 1 by ring, Real.rpow_add h2c, Real.rpow_one]
      ring
    rw [hflux_eq]
    have hd := (hasDerivAt_pLaplaceFlux hp x).const_mul (-((2 * c) ^ (p - 1)))
    convert hd using 1
    dsimp only [f]
    ring
  exact isDirichletWeakSolution_iff.mpr ⟨hu_sol, by ring, by ring⟩

/-- Concrete non-degenerate instantiation of `constant_zero_drift_global_scp` for every $p > 2$:
the strictly positive Dirichlet profiles $u(x) = 1 - x^2$ and $v(x) = 2(1 - x^2)$ solve the
zero-drift problem with sources $f(x) = 2^{p-1}(p-1)|x|^{p-2}$ and
$g(x) = 4^{p-1}(p-1)|x|^{p-2}$ satisfying `HypothesisH0`, yielding $P_0 = \emptyset$ and
$0 \le u(x) < v(x)$ on $(-1, 1)$. -/
theorem zero_drift_global_scp_witness {p : ℝ} (hp : 2 < p) :
    HypothesisH0 (fun x ↦ (2 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2))
        (fun x ↦ (4 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)) ∧
      IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun x ↦ (2 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)) (fun x ↦ 1 - x ^ 2) ∧
      IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun x ↦ (4 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)) (fun x ↦ 2 * (1 - x ^ 2)) ∧
      coincidenceSet (fun x ↦ 1 - x ^ 2) (fun x ↦ 2 * (1 - x ^ 2)) = ∅ ∧
      ∀ x ∈ Set.Ioo (-1) 1, 0 ≤ (1 - x ^ 2 : ℝ) ∧ (1 - x ^ 2 : ℝ) < 2 * (1 - x ^ 2) := by
  let f : ℝ → ℝ := fun x ↦ (2 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)
  let g : ℝ → ℝ := fun x ↦ (4 : ℝ) ^ (p - 1) * (p - 1) * |x| ^ (p - 2)
  let u : ℝ → ℝ := fun x ↦ 1 - x ^ 2
  let v : ℝ → ℝ := fun x ↦ 2 * (1 - x ^ 2)
  have hf_cont : Continuous f :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hg_cont : Continuous g :=
    continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
  have hf_memLp : MemLp f ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
    (hf_cont.continuousOn (s := Set.Icc (-1) 1)).memLp_restrict_of_subset_isCompact (μ := volume)
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤
  have hg_memLp : MemLp g ⊤ (volume.restrict (Set.Ioo (-1) 1)) :=
    (hg_cont.continuousOn (s := Set.Icc (-1) 1)).memLp_restrict_of_subset_isCompact (μ := volume)
      isCompact_Icc measurableSet_Ioo Set.Ioo_subset_Icc_self ⊤
  have hH0 : HypothesisH0 f g := by
    rw [hypothesisH0_iff]
    refine ⟨hf_memLp, hg_memLp, Filter.Eventually.of_forall fun x ↦ ⟨?_, ?_⟩, ?_⟩
    · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _) (by linarith))
        (Real.rpow_nonneg (abs_nonneg x) _)
    · exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow zero_le_two (by norm_num) (by linarith))
          (by linarith)) (Real.rpow_nonneg (abs_nonneg x) _)
    · have hsub : Set.Ioo (0 : ℝ) 1 ⊆ {x ∈ Set.Ioo (-1) 1 | f x < g x} := by
        intro x ⟨h0, h1⟩
        refine ⟨⟨by linarith, h1⟩, ?_⟩
        exact mul_lt_mul_of_pos_right
          (mul_lt_mul_of_pos_right (Real.rpow_lt_rpow zero_le_two (by norm_num) (by linarith))
            (by linarith)) (Real.rpow_pos_of_pos (abs_pos.mpr h0.ne') _)
      have hvol : (0 : ℝ≥0∞) < volume (Set.Ioo (0 : ℝ) 1) := by
        rw [Real.volume_Ioo]
        norm_num
      exact hvol.trans_le (measure_mono hsub)
  have hu : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) f u := by
    have h := isDirichletWeakSolution_zero_drift_parabola hp one_pos
    simpa [f, u] using h
  have hv : IsDirichletWeakSolution p (fun _ ↦ 0) (fun _ _ ↦ 0) g v := by
    have h := isDirichletWeakSolution_zero_drift_parabola hp two_pos
    have h4 : (2 * 2 : ℝ) = 4 := by norm_num
    simpa [g, v, h4] using h
  obtain ⟨hempty, hstrict⟩ := constant_zero_drift_global_scp hp hH0 hu hv
  exact ⟨hH0, hu, hv, hempty, hstrict⟩

end Papers.arxiv_2202_00106

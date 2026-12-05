module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry E. Pelinovsky, Bjorn de Rijk,
   "Extinction of multiple shocks in the modular Burgers equation", arXiv:2205.06467 (2022-06-16),
   https://arxiv.org/abs/2205.06467, DOI: https://doi.org/10.1007/s11071-022-07873-x. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
public import Papers.arxiv_2205_06467.ExcessProfile
public import Papers.arxiv_2205_06467.InitialData
public import Papers.arxiv_2205_06467.OddInterfaceDynamics

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Topology.Algebra.IsUniformGroup.Basic

/-!
# Excess Mass Balance and Finite-Time Coalescence of Odd Three-Interface Shocks

This module formalizes Subsection 3.1 of
Pelinovsky and de Rijk (`arXiv:2205.06467`), establishing the moving-boundary Leibniz identity for
the truncated excess mass $M_R(t)$, the uniform-limit differential inequality
$M'(t) = -1 - z_x(t, 0) \le -1$ for $M(t) = \int_0^\infty (1 - u(t, x))\,\mathrm{d}x$, the upper
bound `\eqref{time-estimate}`, and finite-time coalescence of interfaces on both $[0, M(0)]$ and
$[0, \infty)$.

## Main declarations

- `Papers.arxiv_2205_06467.excessMass`, `Papers.arxiv_2205_06467.truncatedExcessMass`,
  `Papers.arxiv_2205_06467.excessMass_nonneg`: excess mass functionals on $(0, \infty)$ and
  $(0, R)$.
- `Papers.arxiv_2205_06467.hasDerivAt_truncatedExcessMass`,
  `Papers.arxiv_2205_06467.hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn`,
  `Papers.arxiv_2205_06467.deriv_excessMass_le_neg_one`: finite-$R$ moving-boundary Leibniz
  split cancelling $\pm z(t, \xi(t))\,\xi'(t)$ and uniform-limit passage yielding
  $M'(t) = -1 - z_x(t, 0) \le -1$.
- `Papers.arxiv_2205_06467.excessMass_le_initial_sub`,
  `Papers.arxiv_2205_06467.excessMass_lt_initial_sub_of_pos_origin_deriv`,
  `Papers.arxiv_2205_06467.time_estimate_ineq`,
  `Papers.arxiv_2205_06467.initialShockData_time_estimate_at_zero`,
  `Papers.arxiv_2205_06467.finiteTime_coalescence_on_Icc`,
  `Papers.arxiv_2205_06467.finiteTime_coalescence`,
  `Papers.arxiv_2205_06467.finiteTime_coalescence_strict_on_Icc`,
  `Papers.arxiv_2205_06467.finiteTime_coalescence_strict`,
  `Papers.arxiv_2205_06467.finiteTime_coalescence_strict_witness`,
  `Papers.arxiv_2205_06467.odd_bvp_finiteTime_coalescence_on_Icc`,
  `Papers.arxiv_2205_06467.odd_bvp_finiteTime_coalescence`: integrated bound
  $M(t) \le M(0) - t$, `\eqref{time-estimate}`, $t = 0$ connection to `extinctionTimeBound`,
  bounded-horizon $[0, M(0)]$ and global $[0, \infty)$ finite-time interface coalescence with
  $t_0 \in (0, M(0))$, and unconditional non-vacuity witness.

## Source correspondence

`MBevaporation7.tex`:
- Subsection 3.1 (`\label{sec-4.1}`, lines 236–267): `excessMass`,
  `truncatedExcessMass`, `hasDerivAt_truncatedExcessMass`,
  `hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn`, `deriv_excessMass_le_neg_one`,
  `excessMass_le_initial_sub`, `excessMass_lt_initial_sub_of_pos_origin_deriv`,
  `time_estimate_ineq`, `initialShockData_time_estimate_at_zero`,
  `finiteTime_coalescence_on_Icc`, `finiteTime_coalescence`,
  `finiteTime_coalescence_strict_on_Icc`, `finiteTime_coalescence_strict`,
  `finiteTime_coalescence_strict_witness`, `odd_bvp_finiteTime_coalescence_on_Icc`,
  `odd_bvp_finiteTime_coalescence`.

## Formalization notes

See `Papers/arxiv_2205_06467/README.md` (`## Formalization Notes`) for the sign discrepancy in
the displayed PDE for $z(t, x) = 1 - u(t, x)$ in Subsection 3.1 (`MBevaporation7.tex`, line 235)
of `arXiv:2205.06467` (updated 2022-06-16), formalized in `Papers.arxiv_2205_06467.ExcessProfile`.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_06467

open Filter intervalIntegral MeasureTheory Set Topology

section ExcessMassAndCoalescence

private lemma eventually_eventually_nhds_of_Ioo_coal {p : ℝ → Prop} {a b : ℝ}
    (h : ∀ y ∈ Ioo a b, p y) :
    ∀ y ∈ Ioo a b, ∀ᶠ z in 𝓝 y, p z := fun y hy ↦ by
  filter_upwards [Ioo_mem_nhds hy.1 hy.2] with z hz
  exact h z hz

/-- Total excess mass $M(t) = \int_0^\infty (1 - u(t, x))\,\mathrm{d}x$ on $(0, \infty)$. -/
def excessMass (u : ℝ → ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ioi 0, excessProfile u t x

theorem excessMass_def (u : ℝ → ℝ → ℝ) (t : ℝ) :
    excessMass u t = ∫ x in Ioi 0, excessProfile u t x := by rfl

@[simp, grind =]
theorem excessMass_apply (u : ℝ → ℝ → ℝ) (t : ℝ) :
    excessMass u t = ∫ x in Ioi 0, excessProfile u t x := by rfl

/-- Truncated finite-horizon excess mass $M_R(t) = \int_0^R (1 - u(t, x))\,\mathrm{d}x$. -/
def truncatedExcessMass (u : ℝ → ℝ → ℝ) (R t : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..R, excessProfile u t x

theorem truncatedExcessMass_def (u : ℝ → ℝ → ℝ) (R t : ℝ) :
    truncatedExcessMass u R t = ∫ x in (0 : ℝ)..R, excessProfile u t x := by rfl

@[simp, grind =]
theorem truncatedExcessMass_apply (u : ℝ → ℝ → ℝ) (R t : ℝ) :
    truncatedExcessMass u R t = ∫ x in (0 : ℝ)..R, excessProfile u t x := by rfl

/-- Nonnegativity of $M(t)$ when $z(t, x) \ge 0$ for all $x > 0$. -/
theorem excessMass_nonneg {u : ℝ → ℝ → ℝ} {t : ℝ}
    (hz : ∀ x ∈ Ioi (0 : ℝ), 0 ≤ excessProfile u t x) :
    0 ≤ excessMass u t := by
  rw [excessMass_def]
  exact setIntegral_nonneg measurableSet_Ioi hz

/-- Finite-$R$ moving-boundary Leibniz identity of Subsection 3.1: splitting
$\int_0^R z(s, y)\,\mathrm{d}y = \int_0^{\xi(s)} z(s, y)\,\mathrm{d}y +
\int_{\xi(s)}^R z(s, y)\,\mathrm{d}y$ cancels the moving-interface terms $\pm z(t, \xi(t))\,\xi'(t)$
and yields $\frac{\mathrm{d}}{\mathrm{d}t} \int_0^R z(t, y)\,\mathrm{d}y =
-1 - z_x(t, 0) + z(t, R) + z_x(t, R)$ for every $R > \xi(t) > 0$. -/
theorem hasDerivAt_truncatedExcessMass {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {I : Set ℝ} {t ξ' R : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ : HasDerivAt ξ ξ' t)
    (hξ_pos : 0 < ξ t) (hR : ξ t < R)
    (hu_zero_0 : u t 0 = 0) (hu_zero_ξ : u t (ξ t) = 0)
    (hneg : ∀ x ∈ Ioo 0 (ξ t), u t x < 0)
    (hpos : ∀ x ∈ Ioo (ξ t) R, 0 < u t x)
    (huxx_diff_left : ∀ x ∈ Ioo 0 (ξ t), DifferentiableAt ℝ (deriv (u t)) x)
    (huxx_diff_right : ∀ x ∈ Ioo (ξ t) R, DifferentiableAt ℝ (deriv (u t)) x)
    (hpde_left : ∀ x ∈ Ioo 0 (ξ t), modularBurgersResidual u t x = 0)
    (hpde_right : ∀ x ∈ Ioo (ξ t) R, modularBurgersResidual u t x = 0) :
    HasDerivAt (truncatedExcessMass u R)
      (-1 - deriv (excessProfile u t) 0 + excessProfile u t R + deriv (excessProfile u t) R) t := by
  obtain ⟨hu_cont, hut_cont, hux_cont, hd_time, hd_space⟩ :=
    contDiffOn_time_space_derivs hI hu_c1
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI t ht
  have hδ_pos : 0 < r / 2 := half_pos hr_pos
  have hsub_I : Icc (t - r / 2) (t + r / 2) ⊆ I := fun s hs ↦ hr_sub (Metric.mem_ball.mpr
    (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hs.1, hs.2]))
  have h0R : (0 : ℝ) ≤ R := hξ_pos.le.trans hR.le
  have hξ_mem : ∀ᶠ s in 𝓝 t, ξ s ∈ Icc 0 R :=
    hξ.continuousAt.eventually (Icc_mem_nhds hξ_pos hR)
  let z := excessProfile u
  let F : ℝ → ℝ → ℝ := fun x s ↦ z s x
  let Ft : ℝ → ℝ → ℝ := fun x s ↦ deriv (fun τ ↦ z τ x) s
  have hF_cont : ContinuousOn (Function.uncurry F) (Icc 0 R ×ˢ Icc (t - r / 2) (t + r / 2)) := by
    have hu_comp : ContinuousOn (fun p : ℝ × ℝ ↦ u p.2 p.1)
        (Icc 0 R ×ˢ Icc (t - r / 2) (t + r / 2)) :=
      hu_cont.comp (continuousOn_snd.prodMk continuousOn_fst) fun p hp ↦ ⟨hsub_I hp.2, mem_univ p.1⟩
    exact ((continuousOn_const (c := (1 : ℝ))).sub hu_comp).congr fun p _ ↦
      excessProfile_def u p.2 p.1
  have hFt_cont : ContinuousOn (Function.uncurry Ft) (Icc 0 R ×ˢ Icc (t - r / 2) (t + r / 2)) := by
    have hut_comp : ContinuousOn (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ u τ p.1) p.2)
        (Icc 0 R ×ˢ Icc (t - r / 2) (t + r / 2)) :=
      hut_cont.comp (continuousOn_snd.prodMk continuousOn_fst)
        fun p hp ↦ ⟨hsub_I hp.2, mem_univ p.1⟩
    have hft_eq : Function.uncurry Ft = fun p : ℝ × ℝ ↦ -deriv (fun τ ↦ u τ p.1) p.2 := by
      ext ⟨x, s⟩
      exact deriv_excessProfile_time u s x
    rw [hft_eq]
    exact hut_comp.neg
  have hF_deriv : ∀ x ∈ Icc (0 : ℝ) R, ∀ s ∈ Icc (t - r / 2) (t + r / 2),
      HasDerivAt (fun τ ↦ F x τ) (Ft x s) s := fun x _ s hs ↦ by
    have hd := hd_time s (hsub_I hs) x
    have hfn : (fun τ ↦ F x τ) = fun τ ↦ 1 - u τ x := funext fun τ ↦ excessProfile_def u τ x
    rw [hfn]
    exact ((hasDerivAt_const s (1 : ℝ)).sub hd).congr_deriv
      (by dsimp [Ft, z]; rw [deriv_excessProfile_time u s x]; ring)
  have hd_left := intervalIntegral.hasDerivAt_integral_upper_of_continuousOn hδ_pos
    hF_cont hFt_cont hF_deriv ⟨le_rfl, h0R⟩ hξ_mem hξ
  have hd_right := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn hδ_pos
    hF_cont hFt_cont hF_deriv ⟨h0R, le_rfl⟩ hξ_mem hξ
  have hsplit : (fun s ↦ truncatedExcessMass u R s) =ᶠ[𝓝 t]
      fun s ↦ (∫ x in (0 : ℝ)..(ξ s), F x s) + ∫ x in (ξ s)..R, F x s := by
    have hnear : ∀ᶠ s in 𝓝 t, s ∈ Icc (t - r / 2) (t + r / 2) :=
      Icc_mem_nhds (by linarith) (by linarith)
    filter_upwards [hnear, hξ_mem] with s hs hξs
    rw [truncatedExcessMass_apply]
    have hslice : ContinuousOn (fun x ↦ F x s) (Icc 0 R) :=
      hF_cont.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hs⟩
    have hi1 : IntervalIntegrable (fun x ↦ F x s) volume 0 (ξ s) :=
      (hslice.mono (uIcc_subset_Icc ⟨le_rfl, h0R⟩ hξs)).intervalIntegrable
    have hi2 : IntervalIntegrable (fun x ↦ F x s) volume (ξ s) R :=
      (hslice.mono (uIcc_subset_Icc hξs ⟨h0R, le_rfl⟩)).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
  have hd_sum := (hd_left.add hd_right).congr_of_eventuallyEq hsplit
  have hzt_sl : ContinuousOn (fun x ↦ Ft x t) (Icc 0 R) :=
    hFt_cont.comp (continuousOn_id.prodMk continuousOn_const)
      fun x hx ↦ ⟨hx, ⟨by linarith, by linarith⟩⟩
  have hz_sl : ContinuousOn (z t) (Icc 0 R) :=
    ((continuousOn_const (c := (1 : ℝ))).sub (hu_cont.comp
      (continuousOn_const.prodMk continuousOn_id) fun x _ ↦ ⟨ht, mem_univ x⟩)).congr
      fun x _ ↦ excessProfile_def u t x
  have hzx_sl : ContinuousOn (deriv (z t)) (Icc 0 R) :=
    ((hux_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun x _ ↦ ⟨ht, mem_univ x⟩).neg).congr fun x _ ↦ by
      dsimp only [z, Function.comp_apply, Function.uncurry_apply_pair]
      exact deriv_excessProfile_space u t x
  have hleft_int : (∫ x in (0 : ℝ)..(ξ t), Ft x t) =
      (deriv (z t) (ξ t) - z t (ξ t)) - (deriv (z t) 0 - z t 0) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hξ_pos.le
      (hzx_sl.sub hz_sl |>.mono (Icc_subset_Icc_right hR.le)) (fun x hx ↦ ?_)
      ((hzt_sl.mono (Icc_subset_Icc_right hR.le)).intervalIntegrable_of_Icc hξ_pos.le)
    have hzx_at : HasDerivAt (deriv (z t)) (-deriv (deriv (u t)) x) x := by
      have hfn : deriv (z t) = -deriv (u t) := funext fun y ↦ deriv_excessProfile_space u t y
      rw [hfn]
      exact (huxx_diff_left x hx).hasDerivAt.neg
    have hz_at : HasDerivAt (z t) (deriv (z t) x) x := by
      have hfn : z t = fun y ↦ 1 - u t y := funext fun y ↦ excessProfile_def u t y
      have hd_z : deriv (z t) x = -deriv (u t) x := deriv_excessProfile_space u t x
      rw [hd_z, hfn]
      exact ((hasDerivAt_const x (1 : ℝ)).sub (hd_space t ht x)).congr_deriv (by ring)
    have hpde_x := excessProfile_pde_of_eventually_neg
      (eventually_eventually_nhds_of_Ioo_coal hneg x hx) (hpde_left x hx)
    refine (hzx_at.sub hz_at).congr_deriv ?_
    rw [← deriv2_excessProfile_space u t x]
    exact hpde_x.symm
  have hright_int : (∫ x in (ξ t)..R, Ft x t) =
      (deriv (z t) R + z t R) - (deriv (z t) (ξ t) + z t (ξ t)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le
      (hzx_sl.add hz_sl |>.mono (Icc_subset_Icc_left hξ_pos.le)) (fun x hx ↦ ?_)
      ((hzt_sl.mono (Icc_subset_Icc_left hξ_pos.le)).intervalIntegrable_of_Icc hR.le)
    have hzx_at : HasDerivAt (deriv (z t)) (-deriv (deriv (u t)) x) x := by
      have hfn : deriv (z t) = -deriv (u t) := funext fun y ↦ deriv_excessProfile_space u t y
      rw [hfn]
      exact (huxx_diff_right x hx).hasDerivAt.neg
    have hz_at : HasDerivAt (z t) (deriv (z t) x) x := by
      have hfn : z t = fun y ↦ 1 - u t y := funext fun y ↦ excessProfile_def u t y
      have hd_z : deriv (z t) x = -deriv (u t) x := deriv_excessProfile_space u t x
      rw [hd_z, hfn]
      exact ((hasDerivAt_const x (1 : ℝ)).sub (hd_space t ht x)).congr_deriv (by ring)
    have hpde_x := excessProfile_pde_of_eventually_pos
      (eventually_eventually_nhds_of_Ioo_coal hpos x hx) (hpde_right x hx)
    refine (hzx_at.add hz_at).congr_deriv ?_
    rw [← deriv2_excessProfile_space u t x]
    exact hpde_x.symm
  have hz0 : z t 0 = 1 := by simp [z, hu_zero_0]
  have hzξ : z t (ξ t) = 1 := by simp [z, hu_zero_ξ]
  refine hd_sum.congr_deriv ?_
  rw [hleft_int, hright_int, hz0, hzξ]
  ring

/-- Uniform-limit mass derivative of Subsection 3.1: when $z(s, R) + z_x(s, R) \to 0$ locally
uniformly in $s \in I$ as $R \to +\infty$ and $z(s, \cdot)$ is integrable on $(0, \infty)$,
$\frac{\mathrm{d}}{\mathrm{d}s} M(s) = -1 - z_x(s, 0)$ for every $s \in I$. -/
theorem hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ I)
    (hξ_pos : ∀ s ∈ I, 0 < ξ s)
    (hu_zero_0 : ∀ s ∈ I, u s 0 = 0)
    (hu_zero_ξ : ∀ s ∈ I, u s (ξ s) = 0)
    (hneg : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (hpos : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), 0 < u s x)
    (huxx_diff_left : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (huxx_diff_right : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde_left : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0)
    (hpde_right : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), modularBurgersResidual u s x = 0)
    (hint : ∀ s ∈ I, IntegrableOn (excessProfile u s) (Ioi 0))
    (hunif : TendstoLocallyUniformlyOn
      (fun R s ↦ excessProfile u s R + deriv (excessProfile u s) R) (fun _ ↦ 0) atTop I) :
    HasDerivAt (excessMass u) (-1 - deriv (excessProfile u t) 0) t := by
  have hξ_cont : ContinuousAt ξ t :=
    (hξ_diff.continuousOn t ht).continuousAt (hI.mem_nhds ht)
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hI t ht
  obtain ⟨r₂, hr₂_pos, hr₂_bound⟩ := Metric.continuousAt_iff.mp hξ_cont 1 one_pos
  let U : Set ℝ := Metric.ball t (min r₁ r₂)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_sub : U ⊆ I := fun s hs ↦
    hr₁_sub (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_left _ _))
  have htU : t ∈ U := Metric.mem_ball_self (lt_min hr₁_pos hr₂_pos)
  let R₀ : ℝ := ξ t + 1
  have hξ_lt_R₀ : ∀ s ∈ U, ξ s < R₀ := fun s hs ↦ by
    have hdist : dist (ξ s) (ξ t) < 1 :=
      hr₂_bound (lt_of_lt_of_le (Metric.mem_ball.mp hs) (min_le_right _ _))
    rw [Real.dist_eq, abs_lt] at hdist
    linarith
  let f : ℝ → ℝ → ℝ := fun R s ↦ truncatedExcessMass u R s
  let f' : ℝ → ℝ → ℝ := fun R s ↦
    -1 - deriv (excessProfile u s) 0 + (excessProfile u s R + deriv (excessProfile u s) R)
  let g' : ℝ → ℝ := fun s ↦ -1 - deriv (excessProfile u s) 0
  have hg'_unif : TendstoLocallyUniformlyOn (fun (_ : ℝ) s ↦ g' s) g' atTop U :=
    fun _ hu _ _ ↦ ⟨U, self_mem_nhdsWithin, Filter.Eventually.of_forall fun _ _ _ ↦
      refl_mem_uniformity hu⟩
  have hf'_unif : TendstoLocallyUniformlyOn f' g' atTop U := by
    have hadd := TendstoLocallyUniformlyOn.add hg'_unif (hunif.mono hU_sub)
    refine hadd.congr_right fun s _ ↦ ?_
    dsimp [g']
    ring
  have hf_deriv : ∀ᶠ R in atTop, ∀ s ∈ U, HasDerivAt (f R) (f' R s) s := by
    filter_upwards [eventually_gt_atTop R₀] with R hR s hs
    have hsI : s ∈ I := hU_sub hs
    have hs_deriv := (hξ_diff s hsI).differentiableAt (hI.mem_nhds hsI) |>.hasDerivAt
    have h := hasDerivAt_truncatedExcessMass hI hsI hu_c1 hs_deriv (hξ_pos s hsI)
      ((hξ_lt_R₀ s hs).trans hR) (hu_zero_0 s hsI) (hu_zero_ξ s hsI) (hneg s hsI)
      (fun x hx ↦ hpos s hsI x hx.1) (huxx_diff_left s hsI)
      (fun x hx ↦ huxx_diff_right s hsI x hx.1) (hpde_left s hsI)
      (fun x hx ↦ hpde_right s hsI x hx.1)
    exact h.congr_deriv (by dsimp [f']; ring)
  have hfg : ∀ s ∈ U, Tendsto (fun R ↦ f R s) atTop (𝓝 (excessMass u s)) := fun s hs ↦ by
    simpa [f, truncatedExcessMass_def, excessMass_def] using
      intervalIntegral_tendsto_integral_Ioi (0 : ℝ) (hint s (hU_sub hs)) tendsto_id
  exact hasDerivAt_of_tendstoLocallyUniformlyOn hU_open hf'_unif hf_deriv hfg htU

/-- Differential inequality $M'(t) = -1 - z_x(t, 0) \le -1$ under the hypotheses of
`hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn`. -/
theorem deriv_excessMass_le_neg_one {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : IsOpen I) (ht : t ∈ I)
    (hu_c1 : ContDiffOn ℝ 1 (Function.uncurry u) (I ×ˢ univ))
    (hξ_diff : DifferentiableOn ℝ ξ I)
    (hξ_pos : ∀ s ∈ I, 0 < ξ s)
    (hu_zero_0 : ∀ s ∈ I, u s 0 = 0)
    (hu_zero_ξ : ∀ s ∈ I, u s (ξ s) = 0)
    (hneg : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (hpos : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), 0 < u s x)
    (huxx_diff_left : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (huxx_diff_right : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde_left : ∀ s ∈ I, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0)
    (hpde_right : ∀ s ∈ I, ∀ x ∈ Ioi (ξ s), modularBurgersResidual u s x = 0)
    (hint : ∀ s ∈ I, IntegrableOn (excessProfile u s) (Ioi 0))
    (hunif : TendstoLocallyUniformlyOn
      (fun R s ↦ excessProfile u s R + deriv (excessProfile u s) R) (fun _ ↦ 0) atTop I) :
    deriv (excessMass u) t ≤ -1 := by
  have hd := hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn hI ht hu_c1 hξ_diff hξ_pos
    hu_zero_0 hu_zero_ξ hneg hpos huxx_diff_left huxx_diff_right hpde_left hpde_right hint hunif
  obtain ⟨_, _, _, _, hd_space⟩ := contDiffOn_time_space_derivs hI hu_c1
  have hu0_nonpos : deriv (u t) 0 ≤ 0 := odd_bvp_origin_deriv_nonpos (hξ_pos t ht)
    (hu_zero_0 t ht) (hneg t ht) (hd_space t ht 0).differentiableAt
  rw [hd.deriv, deriv_excessProfile_space]
  linarith

private lemma antitoneOn_excessMass_add_id {u : ℝ → ℝ → ℝ} {a b : ℝ}
    (hM_cont : ContinuousOn (excessMass u) (Icc a b))
    (hM_deriv : ∀ s ∈ Ioo a b, HasDerivAt (excessMass u) (-1 - deriv (excessProfile u s) 0) s)
    (hzx_nonneg : ∀ s ∈ Ioo a b, 0 ≤ deriv (excessProfile u s) 0) :
    AntitoneOn (fun s ↦ excessMass u s + s) (Icc a b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (hM_cont.add continuousOn_id)
    (fun s hs ↦ ?_) (fun s hs ↦ ?_)
  · rw [interior_Icc] at hs
    exact ((hM_deriv s hs).add (hasDerivAt_id s)).differentiableAt.differentiableWithinAt
  · rw [interior_Icc] at hs
    have hd : HasDerivAt (fun τ ↦ excessMass u τ + τ)
        ((-1 - deriv (excessProfile u s) 0) + 1) s :=
      (hM_deriv s hs).add (hasDerivAt_id s)
    rw [hd.deriv]
    linarith [hzx_nonneg s hs]

/-- Integrated excess-mass inequality $M(t) \le M(0) - t$ on $[0, t]$ whenever $M$ is continuous on
$[0, t]$ and satisfies $M'(s) = -1 - z_x(s, 0)$ with $z_x(s, 0) \ge 0$ on $(0, t)$. -/
theorem excessMass_le_initial_sub {u : ℝ → ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hM_cont : ContinuousOn (excessMass u) (Icc 0 t))
    (hM_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (excessMass u) (-1 - deriv (excessProfile u s) 0) s)
    (hzx_nonneg : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (excessProfile u s) 0) :
    excessMass u t ≤ excessMass u 0 - t := by
  have hanti := antitoneOn_excessMass_add_id hM_cont hM_deriv hzx_nonneg
  have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  linarith

/-- Strict integrated excess-mass inequality $M(t) < M(0) - t$ when additionally $z_x(s_0, 0) > 0$
(equivalently $u_x(s_0, 0) < 0$) at some $s_0 \in (0, t)$, together with `ContinuousAt` of
`s ↦ deriv (excessProfile u s) 0` at $s_0$. -/
theorem excessMass_lt_initial_sub_of_pos_origin_deriv {u : ℝ → ℝ → ℝ} {t s₀ : ℝ}
    (ht : 0 ≤ t) (hs₀ : s₀ ∈ Ioo 0 t)
    (hM_cont : ContinuousOn (excessMass u) (Icc 0 t))
    (hM_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt (excessMass u) (-1 - deriv (excessProfile u s) 0) s)
    (hzx_nonneg : ∀ s ∈ Ioo 0 t, 0 ≤ deriv (excessProfile u s) 0)
    (hzx_pos : 0 < deriv (excessProfile u s₀) 0)
    (hzx_cont : ContinuousAt (fun s ↦ deriv (excessProfile u s) 0) s₀) :
    excessMass u t < excessMass u 0 - t := by
  obtain ⟨r, hr_pos, hr_pos_val⟩ := Metric.continuousAt_iff.mp hzx_cont
    (deriv (excessProfile u s₀) 0 / 2) (half_pos hzx_pos)
  let δ := min r (min s₀ (t - s₀)) / 2
  have hs₀_pos : 0 < s₀ := hs₀.1
  have hts₀_pos : 0 < t - s₀ := sub_pos.mpr hs₀.2
  have hδ_pos : 0 < δ := by positivity
  let a := s₀ - δ
  let b := s₀ + δ
  have hmin_r : min r (min s₀ (t - s₀)) ≤ r := min_le_left _ _
  have hmin_s : min r (min s₀ (t - s₀)) ≤ s₀ := (min_le_right _ _).trans (min_le_left _ _)
  have hmin_ts : min r (min s₀ (t - s₀)) ≤ t - s₀ := (min_le_right _ _).trans (min_le_right _ _)
  have ha0 : 0 < a := by dsimp [a, δ]; linarith
  have hbt : b < t := by dsimp [b, δ]; linarith
  have hab : a < b := by dsimp [a, b]; linarith
  let F : ℝ → ℝ := fun s ↦ excessMass u s + s
  have hF_anti : AntitoneOn F (Icc 0 t) :=
    antitoneOn_excessMass_add_id hM_cont hM_deriv hzx_nonneg
  have hF_diff_ab : ∀ s ∈ Ioo a b, HasDerivAt F (-deriv (excessProfile u s) 0) s := fun s hs ↦ by
    have hs_mem : s ∈ Ioo 0 t := ⟨ha0.trans hs.1, hs.2.trans hbt⟩
    exact ((hM_deriv s hs_mem).add (hasDerivAt_id s)).congr_deriv (by ring)
  obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun s ↦ -deriv (excessProfile u s) 0)
    hab ((hM_cont.add continuousOn_id).mono (Icc_subset_Icc ha0.le hbt.le)) hF_diff_ab
  have hc_dist : dist c s₀ < r := by
    rw [Real.dist_eq, abs_lt]
    have hδ_lt_r : δ < r := by dsimp [δ]; linarith
    constructor <;> linarith [hc.1, hc.2]
  have hc_pos : 0 < deriv (excessProfile u c) 0 := by
    have hd := hr_pos_val hc_dist
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hFab : F b < F a := by
    have hdiv : (F b - F a) / (b - a) < 0 := by rw [← hc_eq]; linarith
    have hsub_neg : F b - F a < 0 := (div_neg_iff.mp hdiv).elim
      (fun h ↦ False.elim (by linarith [h.2])) (fun h ↦ h.1)
    linarith
  have hF_0a : F a ≤ F 0 := hF_anti ⟨le_rfl, ht⟩ ⟨ha0.le, hab.le.trans hbt.le⟩ ha0.le
  have hF_bt : F t ≤ F b := hF_anti ⟨ha0.le.trans hab.le, hbt.le⟩ ⟨ht, le_rfl⟩ hbt.le
  have hFt0 : F t < F 0 := hF_bt.trans_lt (hFab.trans_le hF_0a)
  dsimp [F] at hFt0
  linarith

/-- Inequality `\eqref{time-estimate}`:
$0 < \xi(t) \le \int_0^{\xi(t)} z(t, x)\,\mathrm{d}x \le M(t) \le M(0) - t$. -/
theorem time_estimate_ineq {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {t : ℝ}
    (hξ_pos : 0 < ξ t)
    (hu_nonpos : ∀ x ∈ Ioc 0 (ξ t), u t x ≤ 0)
    (hz_nonneg : ∀ x ∈ Ioi (ξ t), 0 ≤ excessProfile u t x)
    (hint : IntegrableOn (excessProfile u t) (Ioi 0))
    (hM_le : excessMass u t ≤ excessMass u 0 - t) :
    0 < ξ t ∧
      ξ t ≤ (∫ x in Ioc 0 (ξ t), excessProfile u t x) ∧
      (∫ x in Ioc 0 (ξ t), excessProfile u t x) ≤ excessMass u t ∧
      excessMass u t ≤ excessMass u 0 - t := by
  have hint_Ioc : IntegrableOn (excessProfile u t) (Ioc 0 (ξ t)) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint_Ioi : IntegrableOn (excessProfile u t) (Ioi (ξ t)) :=
    hint.mono_set (Ioi_subset_Ioi hξ_pos.le)
  have h1 : ξ t ≤ ∫ x in Ioc 0 (ξ t), excessProfile u t x := by
    have hconst : (∫ _ in Ioc (0 : ℝ) (ξ t), (1 : ℝ)) = ξ t := by
      rw [← intervalIntegral.integral_of_le hξ_pos.le]
      simp
    have hone_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 (ξ t)) :=
      integrableOn_const (by simp [Real.volume_Ioc])
    calc ξ t = ∫ _ in Ioc (0 : ℝ) (ξ t), (1 : ℝ) := hconst.symm
      _ ≤ ∫ x in Ioc 0 (ξ t), excessProfile u t x := by
        refine setIntegral_mono_on hone_int hint_Ioc measurableSet_Ioc fun x hx ↦ ?_
        rw [excessProfile_def]
        linarith [hu_nonpos x hx]
  have h2 : (∫ x in Ioc 0 (ξ t), excessProfile u t x) ≤ excessMass u t := by
    have hdisj : Disjoint (Ioc (0 : ℝ) (ξ t)) (Ioi (ξ t)) :=
      disjoint_iff_inf_le.mpr fun x hx ↦ hx.2.not_ge hx.1.2
    have hsplit : excessMass u t =
        (∫ x in Ioc 0 (ξ t), excessProfile u t x) + ∫ x in Ioi (ξ t), excessProfile u t x := by
      rw [excessMass_def, ← Ioc_union_Ioi_eq_Ioi hξ_pos.le,
        setIntegral_union hdisj measurableSet_Ioi hint_Ioc hint_Ioi]
    have htail_nonneg : 0 ≤ ∫ x in Ioi (ξ t), excessProfile u t x :=
      setIntegral_nonneg measurableSet_Ioi hz_nonneg
    linarith
  exact ⟨hξ_pos, h1, h2, hM_le⟩

/-- Concrete $t = 0$ check of `\eqref{time-estimate}` on `initialShockData α` ($\alpha > 0$):
$0 < 1 < \int_0^1 (1 - u_0(\alpha, x))\,\mathrm{d}x < T(\alpha) = M(0)$. -/
theorem initialShockData_time_estimate_at_zero {u : ℝ → ℝ → ℝ} {α : ℝ} (hα : 0 < α)
    (hu0 : u 0 = initialShockData α) :
    0 < (1 : ℝ) ∧
      (1 : ℝ) < (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) ∧
      (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) < excessMass u 0 ∧
      excessMass u 0 = extinctionTimeBound α := by
  have hz_eq : excessProfile u 0 = fun x ↦ 1 - initialShockData α x := by
    ext x; rw [excessProfile_def, hu0]
  have hM0 : excessMass u 0 = extinctionTimeBound α := by
    rw [excessMass_def, hz_eq]
    exact integral_one_sub_initialShockData_eq hα
  have hint : IntegrableOn (excessProfile u 0) (Ioi 0) := by
    rw [hz_eq]
    exact integrableOn_one_sub_initialShockData hα
  have hint_left : IntegrableOn (excessProfile u 0) (Ioc 0 1) :=
    hint.mono_set Ioc_subset_Ioi_self
  have hint_right : IntegrableOn (excessProfile u 0) (Ioi 1) :=
    hint.mono_set (Ioi_subset_Ioi zero_le_one)
  have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
    disjoint_iff_inf_le.mpr fun x hx ↦ hx.2.not_ge hx.1.2
  have hsplit : excessMass u 0 =
      (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) + ∫ x in Ioi (1 : ℝ), excessProfile u 0 x := by
    rw [excessMass_def, ← Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union hdisj measurableSet_Ioi hint_left hint_right]
  have htail_pos : 0 < ∫ x in Ioi (1 : ℝ), excessProfile u 0 x := by
    rw [hz_eq]
    have hcongr : (∫ x in Ioi (1 : ℝ), (1 - initialShockData α x)) =
        ∫ x in Ioi (1 : ℝ), Real.exp (-α * (x ^ 2 - 1)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun x (hx : 1 < x) ↦ ?_
      rw [initialShockData_of_one_le hx.le, initGaussianTail_def]
      ring
    rw [hcongr]
    have hcont : ContinuousOn (fun x ↦ Real.exp (-α * (x ^ 2 - 1))) (Icc (1 : ℝ) 2) := by
      fun_prop
    have hint_sub : IntegrableOn (fun x ↦ Real.exp (-α * (x ^ 2 - 1))) (Ioi 1) := by
      have h0 := (integrableOn_one_sub_initialShockData hα).mono_set (Ioi_subset_Ioi zero_le_one)
      refine h0.congr_fun (fun x (hx : 1 < x) ↦ ?_) measurableSet_Ioi
      dsimp only
      rw [initialShockData_of_one_le hx.le, initGaussianTail_def]
      ring
    have hle : (∫ x in Ioc (1 : ℝ) 2, Real.exp (-α * (x ^ 2 - 1))) ≤
        ∫ x in Ioi (1 : ℝ), Real.exp (-α * (x ^ 2 - 1)) := by
      refine setIntegral_mono_set hint_sub (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        (ae_of_all _ fun _ hx ↦ hx.1)
    have hsub_pos : 0 < ∫ x in Ioc (1 : ℝ) 2, Real.exp (-α * (x ^ 2 - 1)) := by
      rw [← intervalIntegral.integral_of_le one_le_two]
      exact intervalIntegral.integral_pos one_lt_two hcont
        (fun x _ ↦ (Real.exp_pos _).le) ⟨(3 / 2 : ℝ), by norm_num, Real.exp_pos _⟩
    exact hsub_pos.trans_le hle
  have h1_lt : (1 : ℝ) < ∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x := by
    have hsub : (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) - (1 : ℝ) =
        ∫ x in Ioc (0 : ℝ) 1, (-initialShockData α x) := by
      have hconst : (∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ)) = 1 := by
        rw [← intervalIntegral.integral_of_le zero_le_one]
        simp
      have hone_int : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioc 0 1) :=
        integrableOn_const (by simp [Real.volume_Ioc])
      calc (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) - (1 : ℝ)
          = (∫ x in Ioc (0 : ℝ) 1, excessProfile u 0 x) - ∫ _ in Ioc (0 : ℝ) 1, (1 : ℝ) := by
            rw [hconst]
        _ = ∫ x in Ioc (0 : ℝ) 1, (excessProfile u 0 x - 1) :=
            (integral_sub hint_left hone_int).symm
        _ = ∫ x in Ioc (0 : ℝ) 1, (-initialShockData α x) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
            rw [hz_eq]
            ring
    have hpos_diff : 0 < ∫ x in Ioc (0 : ℝ) 1, (-initialShockData α x) := by
      rw [← intervalIntegral.integral_of_le zero_le_one]
      have hcont : ContinuousOn (fun x ↦ -initialShockData α x) (Icc 0 1) :=
        (contDiff_initialShockData α).continuous.neg.continuousOn
      refine intervalIntegral.integral_pos zero_lt_one hcont (fun x (hx : x ∈ Ioc 0 1) ↦ ?_)
        ⟨(1 / 2 : ℝ), by norm_num, by
          linarith [initialShockData_neg_of_mem_Ioo hα (x := 1 / 2) (by norm_num)]⟩
      rcases hx.2.eq_or_lt with h1 | hx1
      · simp [h1]
      · linarith [initialShockData_neg_of_mem_Ioo hα ⟨hx.1, hx1⟩]
    linarith
  exact ⟨one_pos, h1_lt, by linarith, hM0⟩

/-- Bounded-horizon finite-time coalescence of interfaces on $[0, M_0]$: if $\xi$ is continuous on
$[0, M_0]$ with $\xi(0) > 0$ and obeys $\xi(t) \le M_0 - t$ as long as $\xi > 0$ on $[0, t]$, then
there exists a first coalescence time $t_0 \in (0, M_0]$ with $\xi(t) > 0$ on $[0, t_0)$,
$\xi(t_0) = 0$, and $\xi(t) \to 0$ as $t \to t_0^-$. -/
theorem finiteTime_coalescence_on_Icc {ξ : ℝ → ℝ} {M₀ : ℝ}
    (hM₀ : 0 ≤ M₀)
    (hξ_cont : ContinuousOn ξ (Icc 0 M₀)) (hξ_pos0 : 0 < ξ 0)
    (hbound : ∀ t ∈ Icc 0 M₀, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t) :
    ∃ t₀ ∈ Ioc 0 M₀,
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
  let S : Set ℝ := { t ∈ Icc 0 M₀ | ξ t ≤ 0 }
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [not_nonempty_iff_eq_empty] at h_empty
    have hpos_all : ∀ s ∈ Icc 0 M₀, 0 < ξ s := fun s hs ↦ by
      by_contra hle
      have hmem : s ∈ S := ⟨hs, not_lt.mp hle⟩
      rw [h_empty] at hmem
      exact hmem
    have hboundM₀ := hbound M₀ ⟨hM₀, le_rfl⟩ hpos_all
    have hposM₀ := hpos_all M₀ ⟨hM₀, le_rfl⟩
    linarith
  have hS_bdd : BddBelow S := ⟨0, fun t ht ↦ ht.1.1⟩
  have hS_closed : IsClosed S :=
    hξ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₀ := sInf S
  have ht₀_mem : t₀ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₀_pos : 0 < t₀ := by
    rcases ht₀_mem.1.1.eq_or_lt with h0 | hlt
    · exfalso
      have hle0 := ht₀_mem.2
      rw [← h0] at hle0
      linarith
    · exact hlt
  have hpos_before : ∀ t ∈ Ico 0 t₀, 0 < ξ t := fun t ht ↦ by
    by_contra hle
    have hmem : t ∈ S := ⟨⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩, not_lt.mp hle⟩
    exact absurd (csInf_le hS_bdd hmem) (not_le.mpr ht.2)
  have hξ_t₀_zero : ξ t₀ = 0 := by
    have hlim : Tendsto ξ (𝓝[Ico 0 t₀] t₀) (𝓝 (ξ t₀)) :=
      (hξ_cont t₀ ht₀_mem.1).mono_left
        (nhdsWithin_mono t₀ fun _ ht ↦ ⟨ht.1, ht.2.le.trans ht₀_mem.1.2⟩)
    have hne_bot : (𝓝[Ico 0 t₀] t₀).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico ht₀_pos.ne]
      exact ⟨ht₀_pos.le, le_rfl⟩
    have hge0 : 0 ≤ ξ t₀ := ge_of_tendsto hlim
      (eventually_nhdsWithin_of_forall fun t ht ↦ (hpos_before t ht).le)
    linarith [ht₀_mem.2]
  have hlim_lt : Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
    rw [← hξ_t₀_zero]
    refine (hξ_cont t₀ ht₀_mem.1).mono_left (nhdsWithin_le_iff.mpr ?_)
    filter_upwards [Ioo_mem_nhdsLT ht₀_pos] with t ht
    exact ⟨ht.1.le, ht.2.le.trans ht₀_mem.1.2⟩
  exact ⟨t₀, ⟨ht₀_pos, ht₀_mem.1.2⟩, hpos_before, hξ_t₀_zero, hlim_lt⟩

/-- Finite-time coalescence of interfaces: if $\xi$ is continuous on $[0, \infty)$ with $\xi(0) > 0$
and obeys the `\eqref{time-estimate}` upper bound $\xi(t) \le M(0) - t$ as long as $\xi > 0$ on
$[0, t]$, then there exists a first coalescence time $t_0 \in (0, M(0)]$ with $\xi(t) > 0$ on
$[0, t_0)$, $\xi(t_0) = 0$, and $\xi(t) \to 0$ as $t \to t_0^-$. -/
theorem finiteTime_coalescence {ξ : ℝ → ℝ} {M₀ : ℝ}
    (hξ_cont : ContinuousOn ξ (Ici 0)) (hξ_pos0 : 0 < ξ 0)
    (hbound : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t) :
    ∃ t₀ ∈ Ioc 0 M₀,
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
  have hM₀ : 0 ≤ M₀ := by linarith [hbound 0 le_rfl (fun s hs ↦ by
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simpa [hs0] using hξ_pos0)]
  exact finiteTime_coalescence_on_Icc hM₀ (hξ_cont.mono Icc_subset_Ici_self) hξ_pos0
    fun t ht hpos ↦ hbound t ht.1 hpos

/-- Bounded-horizon strict upper bound $t_0 \in (0, M_0)$ for finite-time coalescence whenever $\xi$
satisfies `\eqref{time-estimate}` on $[0, M_0]$ and incurs a strict deficit $c > 0$ relative to
$M_0 - t$ on $[T_1, M_0]$ for some $T_1 \in [0, M_0)$. -/
theorem finiteTime_coalescence_strict_on_Icc {ξ : ℝ → ℝ} {M₀ c T₁ : ℝ}
    (hξ_cont : ContinuousOn ξ (Icc 0 M₀)) (hξ_pos0 : 0 < ξ 0)
    (hc : 0 < c) (hT₁ : 0 ≤ T₁) (hT₁_lt_M₀ : T₁ < M₀)
    (hbound : ∀ t ∈ Icc 0 M₀, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t)
    (hstrict : (∀ s ∈ Icc 0 T₁, 0 < ξ s) →
      ∀ t ∈ Icc T₁ M₀, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - c - t) :
    ∃ t₀ ∈ Ioo 0 M₀,
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, hpos_before, hξ_t₀_zero, hlim_lt⟩ :=
    finiteTime_coalescence_on_Icc (hT₁.trans hT₁_lt_M₀.le) hξ_cont hξ_pos0 hbound
  have ht₀_lt : t₀ < M₀ := by
    by_cases hle : t₀ ≤ T₁
    · exact hle.trans_lt hT₁_lt_M₀
    · have hT₁_lt : T₁ < t₀ := lt_of_not_ge hle
      have hpos_T₁ : ∀ s ∈ Icc 0 T₁, 0 < ξ s :=
        fun s hs ↦ hpos_before s ⟨hs.1, hs.2.trans_lt hT₁_lt⟩
      have hstrict_T₁ := hstrict hpos_T₁
      have hlim : Tendsto (fun t : ℝ ↦ M₀ - c - t) (𝓝[Ico T₁ t₀] t₀) (𝓝 (M₀ - c - t₀)) :=
        ((continuous_const.sub continuous_id).tendsto t₀).mono_left nhdsWithin_le_nhds
      have hne_bot : (𝓝[Ico T₁ t₀] t₀).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hT₁_lt.ne]
        exact ⟨hT₁_lt.le, le_rfl⟩
      have hge0 : 0 ≤ M₀ - c - t₀ := ge_of_tendsto hlim
        (eventually_nhdsWithin_of_forall fun t ht ↦ by
          have hbt := hstrict_T₁ t ⟨ht.1, ht.2.le.trans ht₀_le⟩
            (fun s hs ↦ hpos_before s ⟨hs.1, hs.2.trans_lt ht.2⟩)
          exact (hpos_before t ⟨hT₁.trans ht.1, ht.2⟩).le.trans hbt)
      linarith
  exact ⟨t₀, ⟨ht₀_pos, ht₀_lt⟩, hpos_before, hξ_t₀_zero, hlim_lt⟩

/-- Strict upper bound $t_0 \in (0, M(0))$ for finite-time coalescence whenever $\xi$ satisfies
`\eqref{time-estimate}` and incurs a strict deficit $c > 0$ relative to $M(0) - t$ from some
$T_1 \in [0, M(0))$ onward (for instance when $u_x(s_0, 0) < 0$ at some $s_0 \in (0, t_0)$). -/
theorem finiteTime_coalescence_strict {ξ : ℝ → ℝ} {M₀ c T₁ : ℝ}
    (hξ_cont : ContinuousOn ξ (Ici 0)) (hξ_pos0 : 0 < ξ 0)
    (hc : 0 < c) (hT₁ : 0 ≤ T₁) (hT₁_lt_M₀ : T₁ < M₀)
    (hbound : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t)
    (hstrict : (∀ s ∈ Icc 0 T₁, 0 < ξ s) →
      ∀ t ≥ T₁, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - c - t) :
    ∃ t₀ ∈ Ioo 0 M₀,
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) :=
  finiteTime_coalescence_strict_on_Icc (hξ_cont.mono Icc_subset_Ici_self) hξ_pos0
    hc hT₁ hT₁_lt_M₀ (fun t ht hpos ↦ hbound t ht.1 hpos)
    (fun hT₁_pos t ht hpos ↦ hstrict hT₁_pos t ht.1 hpos)

/-- Unconditional non-vacuity witness for `finiteTime_coalescence_strict` and
`finiteTime_coalescence_strict_on_Icc`. -/
theorem finiteTime_coalescence_strict_witness :
    let ξ : ℝ → ℝ := fun t ↦ 1 - (3 / 2 : ℝ) * t
    let M₀ : ℝ := 1
    let c : ℝ := 1 / 4
    let T₁ : ℝ := 1 / 2
    ContinuousOn ξ (Ici 0) ∧ 0 < ξ 0 ∧ 0 < c ∧ 0 ≤ T₁ ∧ T₁ < M₀ ∧
      (∀ t ≥ 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t) ∧
      ((∀ s ∈ Icc 0 T₁, 0 < ξ s) →
        ∀ t ≥ T₁, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - c - t) ∧
      (∃ t₀ ∈ Ioo 0 M₀,
        (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0)) := by
  intro ξ M₀ c T₁
  have hcont : ContinuousOn ξ (Ici 0) :=
    (continuous_const.sub (continuous_const.mul continuous_id)).continuousOn
  have hpos0 : 0 < ξ 0 := by norm_num [ξ]
  have hbound : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - t := fun t ht _ ↦ by
    dsimp [ξ, M₀]; linarith
  have hstrict : (∀ s ∈ Icc 0 T₁, 0 < ξ s) →
      ∀ t ≥ T₁, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ M₀ - c - t := fun _ t ht _ ↦ by
    dsimp [ξ, M₀, c, T₁] at *; linarith
  exact ⟨hcont, hpos0, by norm_num [c], by norm_num [T₁], by norm_num [T₁, M₀], hbound, hstrict,
    finiteTime_coalescence_strict hcont hpos0 (by norm_num [c]) (by norm_num [T₁])
      (by norm_num [T₁, M₀]) hbound hstrict⟩

private lemma odd_bvp_coalescence_bounds {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ} {Tmax : ℝ}
    (hξ_cont : ContinuousOn ξ (Icc 0 Tmax))
    (hbound0 : (∀ s ∈ Icc 0 0, 0 < ξ s) → ξ 0 ≤ excessMass u 0 - 0)
    (hu_c1 : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ))
    (hξ_diff : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → DifferentiableOn ℝ ξ (Ioo 0 T))
    (hM_cont : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → ContinuousOn (excessMass u) (Icc 0 T))
    (hu_zero_0 : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hu_zero_ξ : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, u s (ξ s) = 0)
    (hneg : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (hpos : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 < u s x)
    (hz_nonneg : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 ≤ excessProfile u s x)
    (huxx_diff_left : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (huxx_diff_right : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde_left : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0)
    (hpde_right : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), modularBurgersResidual u s x = 0)
    (hint : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, IntegrableOn (excessProfile u s) (Ioi 0))
    (hunif : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      TendstoLocallyUniformlyOn
        (fun R s ↦ excessProfile u s R + deriv (excessProfile u s) R)
        (fun _ ↦ 0) atTop (Ioo 0 T)) :
    (∀ t ∈ Icc 0 Tmax, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ excessMass u 0 - t) ∧
      ∀ T₁ ∈ Ioo 0 Tmax, (∀ s ∈ Icc 0 T₁, 0 < ξ s) →
        ∃ c > 0, ∀ t ∈ Icc T₁ Tmax, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ excessMass u 0 - c - t := by
  have hM_deriv_on : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T,
      HasDerivAt (excessMass u) (-1 - deriv (excessProfile u s) 0) s :=
    fun T hT hξ_T s hs ↦
      hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn isOpen_Ioo hs (hu_c1 T hT hξ_T)
        (hξ_diff T hT hξ_T) (fun τ hτ ↦ hξ_T τ ⟨hτ.1.le, hτ.2.le⟩)
        (hu_zero_0 T hT hξ_T) (hu_zero_ξ T hT hξ_T)
        (hneg T hT hξ_T) (hpos T hT hξ_T)
        (huxx_diff_left T hT hξ_T) (huxx_diff_right T hT hξ_T)
        (hpde_left T hT hξ_T) (hpde_right T hT hξ_T)
        (hint T hT hξ_T) (hunif T hT hξ_T)
  have hzx_nonneg_on : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T,
      0 ≤ deriv (excessProfile u s) 0 := fun T hT hξ_T s hs ↦ by
    obtain ⟨_, _, _, _, hd_space⟩ := contDiffOn_time_space_derivs isOpen_Ioo (hu_c1 T hT hξ_T)
    rw [deriv_excessProfile_space]
    linarith [odd_bvp_origin_deriv_nonpos (hξ_T s ⟨hs.1.le, hs.2.le⟩)
      (hu_zero_0 T hT hξ_T s hs) (hneg T hT hξ_T s hs)
      (hd_space s hs 0).differentiableAt]
  have hM_sub_pos : ∀ t ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 t, 0 < ξ s) →
      excessMass u t ≤ excessMass u 0 - t := fun t ht hξ_pos ↦
    excessMass_le_initial_sub ht.1.le (hM_cont t ht hξ_pos)
      (hM_deriv_on t ht hξ_pos) (hzx_nonneg_on t ht hξ_pos)
  have hbound_Ioo : ∀ T ∈ Ioc 0 Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ t ∈ Ioo 0 T, ξ t ≤ excessMass u 0 - t := by
    intro T hT hξ_T t ht
    have hu_nonpos_t : ∀ x ∈ Ioc 0 (ξ t), u t x ≤ 0 := fun x hx ↦ by
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact (hu_zero_ξ T hT hξ_T t ht).le
      · exact (hneg T hT hξ_T t ht x ⟨hx.1, hlt⟩).le
    have hM_le : excessMass u t ≤ excessMass u 0 - t :=
      excessMass_le_initial_sub ht.1.le ((hM_cont T hT hξ_T).mono (Icc_subset_Icc_right ht.2.le))
        (fun s hs ↦ hM_deriv_on T hT hξ_T s ⟨hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ hzx_nonneg_on T hT hξ_T s ⟨hs.1, hs.2.trans ht.2⟩)
    have hineq := time_estimate_ineq (hξ_T t ⟨ht.1.le, ht.2.le⟩) hu_nonpos_t
      (hz_nonneg T hT hξ_T t ht) (hint T hT hξ_T t ht) hM_le
    linarith [hineq.2.1, hineq.2.2.1, hineq.2.2.2]
  have hbound : ∀ t ∈ Icc 0 Tmax, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ excessMass u 0 - t := by
    intro t ht hξ_pos
    rcases ht.1.eq_or_lt with rfl | hpos_t
    · exact hbound0 hξ_pos
    · have ht_mem : t ∈ Ioc 0 Tmax := ⟨hpos_t, ht.2⟩
      have hlim_l : Tendsto ξ (𝓝[Ioo 0 t] t) (𝓝 (ξ t)) :=
        (hξ_cont t ht).mono_left (nhdsWithin_mono t fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans ht.2⟩)
      have hlim_r : Tendsto (fun s : ℝ ↦ excessMass u 0 - s) (𝓝[Ioo 0 t] t)
          (𝓝 (excessMass u 0 - t)) :=
        ((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
      have hne_bot : (𝓝[Ioo 0 t] t).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hpos_t.ne]
        exact ⟨hpos_t.le, le_rfl⟩
      refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact hbound_Ioo t ht_mem hξ_pos s hs
  refine ⟨hbound, fun T₁ hT₁ hξ_T₁ ↦ ?_⟩
  let τ := T₁ / 2
  have hτ_mem : τ ∈ Ioo 0 T₁ := ⟨half_pos hT₁.1, half_lt_self hT₁.1⟩
  have hT₁_mem : T₁ ∈ Ioc 0 Tmax := ⟨hT₁.1, hT₁.2.le⟩
  have hu_deriv_neg : deriv (u τ) 0 < 0 :=
    odd_bvp_origin_deriv_neg hτ_mem (hu_c1 T₁ hT₁_mem hξ_T₁)
      (hξ_cont.mono (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right hT₁.2.le)))
      (fun s hs ↦ hξ_T₁ s ⟨hs.1.le, hs.2.le⟩)
      (hu_zero_0 T₁ hT₁_mem hξ_T₁) (hneg T₁ hT₁_mem hξ_T₁)
      (huxx_diff_left T₁ hT₁_mem hξ_T₁) (hpde_left T₁ hT₁_mem hξ_T₁)
  have hzx_pos_τ : 0 < deriv (excessProfile u τ) 0 := by
    rw [deriv_excessProfile_space]; linarith
  obtain ⟨_, _, hux_cont_T₁, _, _⟩ :=
    contDiffOn_time_space_derivs isOpen_Ioo (hu_c1 T₁ hT₁_mem hξ_T₁)
  have hzx_cont_τ : ContinuousAt (fun s ↦ deriv (excessProfile u s) 0) τ := by
    have hcont_on : ContinuousOn (fun s ↦ deriv (excessProfile u s) 0) (Ioo 0 T₁) :=
      ((hux_cont_T₁.comp (continuousOn_id.prodMk continuousOn_const)
        fun s hs ↦ ⟨hs, mem_univ 0⟩).neg).congr fun s _ ↦ deriv_excessProfile_space u s 0
    exact (hcont_on τ hτ_mem).continuousAt (Ioo_mem_nhds hτ_mem.1 hτ_mem.2)
  have hM_strict : excessMass u T₁ < excessMass u 0 - T₁ :=
    excessMass_lt_initial_sub_of_pos_origin_deriv hT₁.1.le hτ_mem (hM_cont T₁ hT₁_mem hξ_T₁)
      (hM_deriv_on T₁ hT₁_mem hξ_T₁) (hzx_nonneg_on T₁ hT₁_mem hξ_T₁) hzx_pos_τ hzx_cont_τ
  let c := (excessMass u 0 - T₁) - excessMass u T₁
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hbound_strict_Ioo : ∀ T ∈ Ioc T₁ Tmax, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ t ∈ Ioo T₁ T, ξ t ≤ excessMass u 0 - c - t := by
    intro T hT hξ_T t ht
    have hT_mem : T ∈ Ioc 0 Tmax := ⟨hT₁.1.trans hT.1, hT.2⟩
    have hanti : AntitoneOn (fun s ↦ excessMass u s + s) (Icc T₁ t) :=
      antitoneOn_excessMass_add_id
        ((hM_cont T hT_mem hξ_T).mono (Icc_subset_Icc hT₁.1.le ht.2.le))
        (fun s hs ↦ hM_deriv_on T hT_mem hξ_T s ⟨hT₁.1.trans hs.1, hs.2.trans ht.2⟩)
        (fun s hs ↦ hzx_nonneg_on T hT_mem hξ_T s ⟨hT₁.1.trans hs.1, hs.2.trans ht.2⟩)
    have hM_t_le : excessMass u t ≤ excessMass u 0 - c - t := by
      have hle := hanti ⟨le_rfl, ht.1.le⟩ ⟨ht.1.le, le_rfl⟩ ht.1.le
      dsimp [c]
      linarith
    have ht_mem_T : t ∈ Ioo 0 T := ⟨hT₁.1.trans ht.1, ht.2⟩
    have hu_nonpos_t : ∀ x ∈ Ioc 0 (ξ t), u t x ≤ 0 := fun x hx ↦ by
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact (hu_zero_ξ T hT_mem hξ_T t ht_mem_T).le
      · exact (hneg T hT_mem hξ_T t ht_mem_T x ⟨hx.1, hlt⟩).le
    have hineq := time_estimate_ineq (hξ_T t ⟨ht_mem_T.1.le, ht_mem_T.2.le⟩) hu_nonpos_t
      (hz_nonneg T hT_mem hξ_T t ht_mem_T) (hint T hT_mem hξ_T t ht_mem_T)
      (by linarith : excessMass u t ≤ excessMass u 0 - t)
    linarith [hineq.2.1, hineq.2.2.1, hM_t_le]
  refine ⟨c, hc_pos, fun t ht hξ_t ↦ ?_⟩
  rcases ht.1.eq_or_lt with hT₁_eq | hT₁_lt
  · rw [← hT₁_eq]
    have hlim_l : Tendsto ξ (𝓝[Ioo 0 T₁] T₁) (𝓝 (ξ T₁)) :=
      (hξ_cont T₁ ⟨hT₁.1.le, hT₁.2.le⟩).mono_left
        (nhdsWithin_mono T₁ fun _ hx ↦ ⟨hx.1.le, hx.2.le.trans hT₁.2.le⟩)
    have hne_bot : (𝓝[Ioo 0 T₁] T₁).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT₁.1.ne]
      exact ⟨hT₁.1.le, le_rfl⟩
    have hM_sub_T₁ : excessMass u T₁ ≤ excessMass u 0 - T₁ := hM_sub_pos T₁ hT₁_mem hξ_T₁
    have hξ_T₁_le : ξ T₁ ≤ excessMass u T₁ := by
      have h_ineq : ∀ x ∈ Ioo 0 T₁, ξ x ≤ excessMass u x := fun x hx ↦ by
        have hu_nonpos_x : ∀ y ∈ Ioc 0 (ξ x), u x y ≤ 0 := fun y hy ↦ by
          rcases hy.2.eq_or_lt with rfl | hlt
          · exact (hu_zero_ξ T₁ hT₁_mem hξ_T₁ x hx).le
          · exact (hneg T₁ hT₁_mem hξ_T₁ x hx y ⟨hy.1, hlt⟩).le
        have hM_x_le : excessMass u x ≤ excessMass u 0 - x :=
          excessMass_le_initial_sub hx.1.le
            ((hM_cont T₁ hT₁_mem hξ_T₁).mono (Icc_subset_Icc_right hx.2.le))
            (fun s hs ↦ hM_deriv_on T₁ hT₁_mem hξ_T₁ s ⟨hs.1, hs.2.trans hx.2⟩)
            (fun s hs ↦ hzx_nonneg_on T₁ hT₁_mem hξ_T₁ s ⟨hs.1, hs.2.trans hx.2⟩)
        have hi := time_estimate_ineq (hξ_T₁ x ⟨hx.1.le, hx.2.le⟩) hu_nonpos_x
          (hz_nonneg T₁ hT₁_mem hξ_T₁ x hx) (hint T₁ hT₁_mem hξ_T₁ x hx) hM_x_le
        exact hi.2.1.trans hi.2.2.1
      have hlim_M : Tendsto (excessMass u) (𝓝[Ioo 0 T₁] T₁) (𝓝 (excessMass u T₁)) :=
        (hM_cont T₁ hT₁_mem hξ_T₁ T₁ ⟨hT₁.1.le, le_rfl⟩).mono_left
          (nhdsWithin_mono T₁ fun _ hx ↦ ⟨hx.1.le, hx.2.le⟩)
      exact le_of_tendsto_of_tendsto hlim_l hlim_M
        (eventually_nhdsWithin_of_forall fun x hx ↦ h_ineq x hx)
    dsimp [c]
    linarith
  · have ht_mem : t ∈ Ioc T₁ Tmax := ⟨hT₁_lt, ht.2⟩
    have hlim_l : Tendsto ξ (𝓝[Ioo T₁ t] t) (𝓝 (ξ t)) :=
      (hξ_cont t ⟨hT₁.1.le.trans ht.1, ht.2⟩).mono_left
        (nhdsWithin_mono t fun _ hx ↦ ⟨hT₁.1.le.trans hx.1.le, hx.2.le.trans ht.2⟩)
    have hlim_r : Tendsto (fun s : ℝ ↦ excessMass u 0 - c - s) (𝓝[Ioo T₁ t] t)
        (𝓝 (excessMass u 0 - c - t)) :=
      ((continuous_const.sub continuous_id).tendsto t).mono_left nhdsWithin_le_nhds
    have hne_bot : (𝓝[Ioo T₁ t] t).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hT₁_lt.ne]
      exact ⟨hT₁_lt.le, le_rfl⟩
    refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hbound_strict_Ioo t ht_mem hξ_t s hs

/-- Bounded-horizon PDE finite-time coalescence theorem of Subsection 3.1: for any continuous
interface curve $\xi$ on $[0, M(0)]$ with
$\xi(0) > 0$ associated with a classical solution $u$ of the odd three-interface BVP
`\eqref{num-Burg}`–`\eqref{num-interface}` on pre-coalescence subintervals $[0, T] \subseteq
[0, M(0)]$, there exists a first coalescence time $t_0 \in (0, M(0))$ with $\xi > 0$ on
$[0, t_0)$, $\xi(t_0) = 0$, and $\xi(t) \to 0$ as $t \to t_0^-$. -/
theorem odd_bvp_finiteTime_coalescence_on_Icc {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (hξ_cont : ContinuousOn ξ (Icc 0 (excessMass u 0))) (hξ_pos0 : 0 < ξ 0)
    (hu_nonpos0 : ∀ x ∈ Ioc 0 (ξ 0), u 0 x ≤ 0)
    (hz_nonneg0 : ∀ x ∈ Ioi (ξ 0), 0 ≤ excessProfile u 0 x)
    (hint0 : IntegrableOn (excessProfile u 0) (Ioi 0))
    (hu_c1 : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ))
    (hξ_diff : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      DifferentiableOn ℝ ξ (Ioo 0 T))
    (hM_cont : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ContinuousOn (excessMass u) (Icc 0 T))
    (hu_zero_0 : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hu_zero_ξ : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, u s (ξ s) = 0)
    (hneg : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (hpos : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 < u s x)
    (hz_nonneg : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 ≤ excessProfile u s x)
    (huxx_diff_left : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (huxx_diff_right : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde_left : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0)
    (hpde_right : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), modularBurgersResidual u s x = 0)
    (hint : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, IntegrableOn (excessProfile u s) (Ioi 0))
    (hunif : ∀ T ∈ Ioc 0 (excessMass u 0), (∀ s ∈ Icc 0 T, 0 < ξ s) →
      TendstoLocallyUniformlyOn
        (fun R s ↦ excessProfile u s R + deriv (excessProfile u s) R)
        (fun _ ↦ 0) atTop (Ioo 0 T)) :
    ∃ t₀ ∈ Ioo 0 (excessMass u 0),
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
  have hineq0 := time_estimate_ineq hξ_pos0 hu_nonpos0 hz_nonneg0 hint0
    (by linarith : excessMass u 0 ≤ excessMass u 0 - 0)
  have hM₀_pos : 0 < excessMass u 0 := by linarith [hineq0.1, hineq0.2.1, hineq0.2.2.1]
  have hbound0 : (∀ s ∈ Icc 0 0, 0 < ξ s) → ξ 0 ≤ excessMass u 0 - 0 := fun _ ↦ by
    linarith [hineq0.2.1, hineq0.2.2.1]
  obtain ⟨hbound, hstrict_ex⟩ := odd_bvp_coalescence_bounds hξ_cont hbound0
    hu_c1 hξ_diff hM_cont hu_zero_0 hu_zero_ξ hneg hpos hz_nonneg
    huxx_diff_left huxx_diff_right hpde_left hpde_right hint hunif
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, hpos_before, _, _⟩ :=
    finiteTime_coalescence_on_Icc hM₀_pos.le hξ_cont hξ_pos0 hbound
  let T₁ := t₀ / 2
  have hT₁_mem : T₁ ∈ Ioo 0 (excessMass u 0) :=
    ⟨half_pos ht₀_pos, (half_lt_self ht₀_pos).trans_le ht₀_le⟩
  have hξ_T₁ : ∀ s ∈ Icc 0 T₁, 0 < ξ s :=
    fun s hs ↦ hpos_before s ⟨hs.1, hs.2.trans_lt (half_lt_self ht₀_pos)⟩
  obtain ⟨c, hc_pos, hstrict⟩ := hstrict_ex T₁ hT₁_mem hξ_T₁
  exact finiteTime_coalescence_strict_on_Icc hξ_cont hξ_pos0 hc_pos hT₁_mem.1.le hT₁_mem.2
    hbound (fun _ ↦ hstrict)

/-- End-to-end PDE finite-time coalescence theorem of Subsection 3.1: for any continuous
interface curve $\xi$ on $[0, \infty)$ with
$\xi(0) > 0$ associated with a classical solution $u$ of the odd three-interface BVP
`\eqref{num-Burg}`–`\eqref{num-interface}` (with nonnegative integrable excess $z = 1 - u$,
continuous excess mass $M$, and locally uniform tail decay $z(s, R) + z_x(s, R) \to 0$ as
$R \to +\infty$ on every pre-coalescence interval), there exists a first coalescence time
$t_0 \in (0, M(0))$ with $\xi > 0$ on $[0, t_0)$, $\xi(t_0) = 0$, and $\xi(t) \to 0$ as
$t \to t_0^-$. -/
theorem odd_bvp_finiteTime_coalescence {u : ℝ → ℝ → ℝ} {ξ : ℝ → ℝ}
    (hξ_cont : ContinuousOn ξ (Ici 0)) (hξ_pos0 : 0 < ξ 0)
    (hu_c1 : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ContDiffOn ℝ 1 (Function.uncurry u) (Ioo 0 T ×ˢ univ))
    (hξ_diff : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → DifferentiableOn ℝ ξ (Ioo 0 T))
    (hM_cont : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ContinuousOn (excessMass u) (Icc 0 T))
    (hu_zero_0 : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, u s 0 = 0)
    (hu_zero_ξ : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, u s (ξ s) = 0)
    (hneg : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), u s x < 0)
    (hpos : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 < u s x)
    (hz_nonneg : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), 0 ≤ excessProfile u s x)
    (huxx_diff_left : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (huxx_diff_right : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), DifferentiableAt ℝ (deriv (u s)) x)
    (hpde_left : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioo 0 (ξ s), modularBurgersResidual u s x = 0)
    (hpde_right : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, ∀ x ∈ Ioi (ξ s), modularBurgersResidual u s x = 0)
    (hint : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      ∀ s ∈ Ioo 0 T, IntegrableOn (excessProfile u s) (Ioi 0))
    (hunif : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) →
      TendstoLocallyUniformlyOn
        (fun R s ↦ excessProfile u s R + deriv (excessProfile u s) R)
        (fun _ ↦ 0) atTop (Ioo 0 T)) :
    ∃ t₀ ∈ Ioo 0 (excessMass u 0),
      (∀ t ∈ Ico 0 t₀, 0 < ξ t) ∧ ξ t₀ = 0 ∧ Tendsto ξ (𝓝[<] t₀) (𝓝 0) := by
  have hM_deriv_on : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T,
      HasDerivAt (excessMass u) (-1 - deriv (excessProfile u s) 0) s :=
    fun T hT_pos hξ_T s hs ↦
      hasDerivAt_excessMass_of_tendstoLocallyUniformlyOn isOpen_Ioo hs (hu_c1 T hT_pos hξ_T)
        (hξ_diff T hT_pos hξ_T) (fun τ hτ ↦ hξ_T τ ⟨hτ.1.le, hτ.2.le⟩)
        (hu_zero_0 T hT_pos hξ_T) (hu_zero_ξ T hT_pos hξ_T)
        (hneg T hT_pos hξ_T) (hpos T hT_pos hξ_T)
        (huxx_diff_left T hT_pos hξ_T) (huxx_diff_right T hT_pos hξ_T)
        (hpde_left T hT_pos hξ_T) (hpde_right T hT_pos hξ_T)
        (hint T hT_pos hξ_T) (hunif T hT_pos hξ_T)
  have hzx_nonneg_on : ∀ T > 0, (∀ s ∈ Icc 0 T, 0 < ξ s) → ∀ s ∈ Ioo 0 T,
      0 ≤ deriv (excessProfile u s) 0 := fun T hT_pos hξ_T s hs ↦ by
    obtain ⟨_, _, _, _, hd_space⟩ := contDiffOn_time_space_derivs isOpen_Ioo (hu_c1 T hT_pos hξ_T)
    rw [deriv_excessProfile_space]
    linarith [odd_bvp_origin_deriv_nonpos (hξ_T s ⟨hs.1.le, hs.2.le⟩)
      (hu_zero_0 T hT_pos hξ_T s hs) (hneg T hT_pos hξ_T s hs)
      (hd_space s hs 0).differentiableAt]
  have hbound_pos : ∀ t > 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ excessMass u 0 - t := by
    intro t ht hξ_pos
    obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hξ_cont t ht.le)
      (ξ t) (hξ_pos t ⟨ht.le, le_rfl⟩)
    let T := t + δ / 2
    have hT_pos : 0 < T := by dsimp [T]; linarith
    have hξ_T : ∀ s ∈ Icc 0 T, 0 < ξ s := fun s hs ↦ by
      by_cases hst : s ≤ t
      · exact hξ_pos s ⟨hs.1, hst⟩
      · have hdist : dist s t < δ := by
          rw [Real.dist_eq, abs_of_pos (by linarith)]
          dsimp [T] at hs; linarith [hs.2]
        have hξ_dist := hδ_ball hs.1 hdist
        rw [Real.dist_eq, abs_lt] at hξ_dist
        linarith
    have ht_mem : t ∈ Ioo 0 T := ⟨ht, by dsimp [T]; linarith⟩
    have hM_le : excessMass u t ≤ excessMass u 0 - t := excessMass_le_initial_sub ht.le
      ((hM_cont T hT_pos hξ_T).mono (Icc_subset_Icc_right ht_mem.2.le))
      (fun s hs ↦ hM_deriv_on T hT_pos hξ_T s ⟨hs.1, hs.2.trans ht_mem.2⟩)
      (fun s hs ↦ hzx_nonneg_on T hT_pos hξ_T s ⟨hs.1, hs.2.trans ht_mem.2⟩)
    have hu_nonpos_t : ∀ x ∈ Ioc 0 (ξ t), u t x ≤ 0 := fun x hx ↦ by
      rcases hx.2.eq_or_lt with rfl | hlt
      · exact (hu_zero_ξ T hT_pos hξ_T t ht_mem).le
      · exact (hneg T hT_pos hξ_T t ht_mem x ⟨hx.1, hlt⟩).le
    have hineq := time_estimate_ineq (hξ_pos t ⟨ht.le, le_rfl⟩) hu_nonpos_t
      (hz_nonneg T hT_pos hξ_T t ht_mem) (hint T hT_pos hξ_T t ht_mem) hM_le
    linarith [hineq.2.1, hineq.2.2.1, hineq.2.2.2]
  have hbound : ∀ t ≥ 0, (∀ s ∈ Icc 0 t, 0 < ξ s) → ξ t ≤ excessMass u 0 - t := by
    intro t ht hξ_pos
    rcases ht.eq_or_lt with rfl | hpos_t
    · obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousWithinAt_iff.mp (hξ_cont 0 le_rfl)
        (ξ 0) hξ_pos0
      have hξ_small : ∀ s ∈ Icc 0 (δ / 2), 0 < ξ s := fun s hs ↦ by
        have hdist : dist s 0 < δ := by
          rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; linarith [hs.2]
        have hξ_dist := hδ_ball hs.1 hdist
        rw [Real.dist_eq, abs_lt] at hξ_dist
        linarith
      have hlim_l : Tendsto ξ (𝓝[>] 0) (𝓝 (ξ 0)) :=
        (hξ_cont 0 le_rfl).mono_left (nhdsWithin_mono 0 fun _ hx ↦ (mem_Ioi.mp hx).le)
      have hlim_r : Tendsto (fun s : ℝ ↦ excessMass u 0 - s) (𝓝[>] 0)
          (𝓝 (excessMass u 0 - 0)) :=
        ((continuous_const.sub continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds
      refine le_of_tendsto_of_tendsto hlim_l hlim_r ?_
      filter_upwards [Ioo_mem_nhdsGT (half_pos hδ)] with s hs
      exact hbound_pos s hs.1 (fun τ hτ ↦ hξ_small τ ⟨hτ.1, hτ.2.trans hs.2.le⟩)
    · exact hbound_pos t hpos_t hξ_pos
  obtain ⟨t₀, ⟨ht₀_pos, ht₀_le⟩, hpos_before, _, _⟩ :=
    finiteTime_coalescence hξ_cont hξ_pos0 hbound
  let T₁ := t₀ / 2
  have hT₁_mem : T₁ ∈ Ioo 0 (excessMass u 0) :=
    ⟨half_pos ht₀_pos, (half_lt_self ht₀_pos).trans_le ht₀_le⟩
  have hξ_T₁ : ∀ s ∈ Icc 0 T₁, 0 < ξ s :=
    fun s hs ↦ hpos_before s ⟨hs.1, hs.2.trans_lt (half_lt_self ht₀_pos)⟩
  obtain ⟨_, hstrict_ex⟩ := odd_bvp_coalescence_bounds (hξ_cont.mono Icc_subset_Ici_self)
    (fun _ ↦ hbound 0 le_rfl (fun s hs ↦ by
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      simpa [hs0] using hξ_pos0))
    (fun S hS ↦ hu_c1 S hS.1) (fun S hS ↦ hξ_diff S hS.1) (fun S hS ↦ hM_cont S hS.1)
    (fun S hS ↦ hu_zero_0 S hS.1) (fun S hS ↦ hu_zero_ξ S hS.1) (fun S hS ↦ hneg S hS.1)
    (fun S hS ↦ hpos S hS.1) (fun S hS ↦ hz_nonneg S hS.1)
    (fun S hS ↦ huxx_diff_left S hS.1) (fun S hS ↦ huxx_diff_right S hS.1)
    (fun S hS ↦ hpde_left S hS.1) (fun S hS ↦ hpde_right S hS.1)
    (fun S hS ↦ hint S hS.1) (fun S hS ↦ hunif S hS.1)
  obtain ⟨c, hc_pos, hstrict⟩ := hstrict_ex T₁ hT₁_mem hξ_T₁
  refine finiteTime_coalescence_strict hξ_cont hξ_pos0 hc_pos hT₁_mem.1.le hT₁_mem.2
    hbound (fun _ t ht hξ_t ↦ ?_)
  by_cases hle : t ≤ excessMass u 0
  · exact hstrict t ⟨ht, hle⟩ hξ_t
  · have hpos_t : 0 < t := hT₁_mem.1.trans_le ht
    have hle_t : ξ t ≤ excessMass u 0 - t := hbound t hpos_t.le hξ_t
    have hξ_t_pos : 0 < ξ t := hξ_t t ⟨hpos_t.le, le_rfl⟩
    exfalso
    linarith

end ExcessMassAndCoalescence

end Papers.arxiv_2205_06467

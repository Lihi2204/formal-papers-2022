module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cenk Demir, Shumon Koga, Miroslav Krstic,
   "Neuron Growth Output-Feedback Control by PDE Backstepping", arXiv:2203.16733,
   https://arxiv.org/abs/2203.16733. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Topology.UniformSpace.UniformConvergence

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic

/-!
# Observer Backstepping Kernels for Neuron Growth Output-Feedback Control

This module constructs the observer PDE backstepping inverse and direct kernels $P, Q$ and the
observer gain $p_1(x, l) = D P(x, l)$ on $\mathbb{R}^2$ via a global four-parameter Goursat
integral equation solved by a Bielecki-weighted Neumann series, proved under standard Lean axioms.

## Main declarations

* `goursatInit`, `goursatOp`, `goursatTerm`, `goursatKernel`: four-parameter Goursat solver on
  $\mathbb{R}^2$ with Bielecki-weighted geometric convergence (`goursatTerm_bielecki_bound`),
  uniform convergence on compact boxes (`tendstoUniformlyOn_goursatKernel`), $C^2$ regularity
  (`contDiff_goursatKernel`), integral equation (`goursatKernel_eq_integral`), PDE
  (`goursatKernel_pde`), axis and diagonal data (`goursatKernel_axis`,
  `goursatKernel_diag_deriv`), and global $C^2$ uniqueness (`goursatKernel_unique`).

## Source correspondence

* `BIB_CDC21.tex` (Section 3, kernel PDE analysis by successive
  approximations): –.

## Source discrepancy notes

* In Section 3, the characteristic PDE coefficient is written `\lambda / (8D)`
  and the diagonal condition `\frac{a}{2D} G(\xi, \xi)`; in characteristic coordinates
  `(\xi, \eta) = (y + x, y - x)` for `P(x, y) = e^{\frac{a}{2D}(x - y)} G(y + x, y - x)`, the
  exact PDE is `G_{\xi\eta} = \frac{\lambda}{4D} G` with diagonal condition
  `G_\xi(\eta, \eta) - G_\eta(\eta, \eta) = -\frac{a}{2D} G(\eta, \eta)`.
-/

@[expose] public section

namespace Papers.arxiv_2203_16733

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

/-! ### 1. Planar Smoothness and Parametric Integral Helpers -/

private lemma contDiff_one_of_slice_hasDerivAt {f fx fy : ℝ × ℝ → ℝ}
    (hfx : ∀ p, HasDerivAt (fun x ↦ f (x, p.2)) (fx p) p.1)
    (hfy : ∀ p, HasDerivAt (fun y ↦ f (p.1, y)) (fy p) p.2)
    (hfx_cont : Continuous fx) (hfy_cont : Continuous fy) : ContDiff ℝ 1 f := by
  have hfderiv : ∀ p : ℝ × ℝ, HasFDerivAt f
      (fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    intro ⟨x₀, y₀⟩
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun h : ℝ × ℝ ↦
        f (x₀ + h.1, y₀ + h.2) - f (x₀, y₀ + h.2) - fx (x₀, y₀) * h.1) =o[𝓝 (0 : ℝ × ℝ)] id := by
      rw [Asymptotics.isLittleO_iff]
      intro ε hε
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hfx_cont.continuousAt (x := (x₀, y₀)))
        ε hε
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hδ] with h hh
      have hh_norm : ‖h‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
      let g : ℝ → ℝ := fun t ↦ f (t, y₀ + h.2) - fx (x₀, y₀) * t
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g)
        (f' := fun t ↦ fx (t, y₀ + h.2) - fx (x₀, y₀))
        (fun t _ ↦ by
          simpa [g] using ((hfx (t, y₀ + h.2)).fun_sub
            ((hasDerivAt_id' t).const_mul (fx (x₀, y₀)))).hasDerivWithinAt)
        (fun t ht ↦ by
          have hx_dist : dist (t, y₀ + h.2) (x₀, y₀) < δ := max_lt
            (by
              rw [Real.dist_eq]
              refine (abs_sub_left_of_mem_uIcc ht).trans_lt ?_
              rw [add_sub_cancel_left]
              exact (norm_fst_le h).trans_lt hh_norm)
            (by simpa [Real.dist_eq] using (norm_snd_le h).trans_lt hh_norm)
          exact (hball hx_dist).le)
        (convex_uIcc x₀ (x₀ + h.1)) left_mem_uIcc right_mem_uIcc
      have heq : g (x₀ + h.1) - g x₀ =
          f (x₀ + h.1, y₀ + h.2) - f (x₀, y₀ + h.2) - fx (x₀, y₀) * h.1 := by simp [g]; ring
      rw [heq] at hmvt
      exact hmvt.trans (mul_le_mul_of_nonneg_left
        (by simpa [Real.norm_eq_abs] using norm_fst_le h) hε.le)
    have h2 : (fun h : ℝ × ℝ ↦ f (x₀, y₀ + h.2) - f (x₀, y₀) - fy (x₀, y₀) * h.2)
        =o[𝓝 (0 : ℝ × ℝ)] id := by
      have ho := (hasDerivAt_iff_isLittleO_nhds_zero.mp (hfy (x₀, y₀))).comp_tendsto
        (continuous_snd.tendsto (0 : ℝ × ℝ))
      have hO : (Prod.snd : ℝ × ℝ → ℝ) =O[𝓝 (0 : ℝ × ℝ)] id :=
        Asymptotics.isBigO_iff.mpr ⟨1, Eventually.of_forall fun h ↦ by
          simpa using norm_snd_le h⟩
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using ho.trans_isBigO hO
    refine (h1.add h2).congr (fun h ↦ ?_) (fun _ ↦ rfl)
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_eq_mul]
    rw [show (x₀, y₀) + h = (x₀ + h.1, y₀ + h.2) from Prod.ext rfl rfl]
    ring
  refine contDiff_one_iff_fderiv.mpr ⟨fun p ↦ (hfderiv p).differentiableAt, ?_⟩
  rw [show fderiv ℝ f = fun p ↦
      fx p • ContinuousLinearMap.fst ℝ ℝ ℝ + fy p • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun p ↦ (hfderiv p).fderiv]
  exact (hfx_cont.smul continuous_const).add (hfy_cont.smul continuous_const)

private lemma contDiff_two_of_contDiff_one_partials {f : ℝ × ℝ → ℝ} (hf1 : ContDiff ℝ 1 f)
    (hfst : ContDiff ℝ 1 (partialFst f)) (hsnd : ContDiff ℝ 1 (partialSnd f)) :
    ContDiff ℝ 2 f := by
  rw [show (2 : WithTop ℕ∞) = ((1 : ℕ∞) : WithTop ℕ∞) + 1 by rfl, contDiff_succ_iff_fderiv]
  refine ⟨hf1.differentiable one_ne_zero, fun h ↦ absurd h WithTop.coe_ne_top, ?_⟩
  rw [show fderiv ℝ f = fun p ↦
      partialFst f p • ContinuousLinearMap.fst ℝ ℝ ℝ +
        partialSnd f p • ContinuousLinearMap.snd ℝ ℝ ℝ from
    funext fun p ↦ (hf1.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ (mem_univ p)).fderiv]
  exact (hfst.smul contDiff_const).add (hsnd.smul contDiff_const)

private lemma continuous_integral_var {X : Type*} [TopologicalSpace X] {F : X → ℝ → ℝ}
    {r u : X → ℝ} (hF : Continuous (Function.uncurry F)) (hr : Continuous r) (hu : Continuous u) :
    Continuous fun p ↦ ∫ s in r p..u p, F p s := by
  have h1 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) hF hu
  have h2 := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (μ := volume) (a₀ := (0 : ℝ)) hF hr
  refine (continuous_sub.comp (h1.prodMk h2)).congr fun p ↦ ?_
  have hHp : Continuous (fun s ↦ F p s) := hF.comp (continuous_const.prodMk continuous_id)
  dsimp only [Function.comp_apply]
  exact (eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hHp.intervalIntegrable 0 (r p)) (hHp.intervalIntegrable (r p) (u p)))).symm

private lemma abs_integral_exp_abs_le {Λ : ℝ} (hΛ : 0 < Λ) (τ : ℝ) :
    |∫ s in (0 : ℝ)..τ, Real.exp (Λ * |s|)| ≤ Real.exp (Λ * |τ|) / Λ := by
  rcases le_total 0 τ with hτ | hτ
  · have heq : (∫ s in (0 : ℝ)..τ, Real.exp (Λ * |s|)) = ∫ s in (0 : ℝ)..τ, Real.exp (Λ * s) :=
      intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ] at hs; rw [abs_of_nonneg hs.1]
    have hd : ∀ s ∈ uIcc 0 τ, HasDerivAt (fun x ↦ Real.exp (Λ * x) / Λ) (Real.exp (Λ * s)) s :=
      fun s _ ↦ ((((hasDerivAt_id' s).const_mul Λ).exp).div_const Λ).congr_deriv
        (by simp only [mul_one]; field_simp [hΛ.ne'])
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 τ),
      mul_zero, Real.exp_zero, ← sub_div, abs_of_nonneg (div_nonneg (sub_nonneg.mpr
        (Real.one_le_exp (mul_nonneg hΛ.le hτ))) hΛ.le), abs_of_nonneg hτ]
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hΛ.le
  · have heq : (∫ s in (0 : ℝ)..τ, Real.exp (Λ * |s|)) =
        -(∫ s in τ..(0 : ℝ), Real.exp (-Λ * s)) := by
      rw [intervalIntegral.integral_symm τ 0, neg_inj]
      exact intervalIntegral.integral_congr fun s hs ↦ by
        rw [uIcc_of_le hτ] at hs; rw [abs_of_nonpos hs.2]; ring_nf
    have hd : ∀ s ∈ uIcc τ 0,
        HasDerivAt (fun x ↦ -(Real.exp (-Λ * x) / Λ)) (Real.exp (-Λ * s)) s :=
      fun s _ ↦ ((((hasDerivAt_id' s).const_mul (-Λ)).exp).div_const Λ).fun_neg.congr_deriv
        (by simp only [mul_one]; field_simp [hΛ.ne'])
    rw [heq, abs_neg, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable τ 0),
      mul_zero, Real.exp_zero, neg_sub_neg, ← sub_div,
      abs_of_nonneg (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by nlinarith))) hΛ.le),
      abs_of_nonpos hτ, show Λ * -τ = -Λ * τ by ring]
    exact div_le_div_of_nonneg_right (sub_le_self _ zero_le_one) hΛ.le

private lemma hasSum_intervalIntegral_of_le_geom {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    {a b B : ℝ} (hcont : ∀ n, ContinuousOn (f n) (uIcc a b))
    (hle : ∀ n, ∀ t ∈ uIcc a b, |f n t| ≤ B * (1 / 2 : ℝ) ^ n)
    (hsum : ∀ t ∈ uIcc a b, HasSum (fun n ↦ f n t) (g t)) :
    HasSum (fun n ↦ ∫ t in a..b, f n t) (∫ t in a..b, g t) :=
  intervalIntegral.hasSum_integral_of_dominated_convergence (fun n _ ↦ B * (1 / 2 : ℝ) ^ n)
    (fun n ↦ ((hcont n).mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (fun n ↦ ae_of_all _ fun t ht ↦ by
      simpa [Real.norm_eq_abs] using hle n t (uIoc_subset_uIcc ht))
    (ae_of_all _ fun _ _ ↦ summable_geometric_two.mul_left B)
    (continuous_const.intervalIntegrable a b)
    (ae_of_all _ fun t ht ↦ hsum t (uIoc_subset_uIcc ht))

/-! ### 2. General Four-Parameter Goursat Solver -/

/-- Initial term $G_0(\xi, \eta)$ of the four-parameter Goursat Neumann series on $\mathbb{R}^2$. -/
noncomputable def goursatInit (c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (-μ₀ * p.2) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..p.2, Real.exp (μ₀ * τ)) +
    c₀ * (p.1 - p.2)

/-- Definitional unfolding of `goursatInit`. -/
theorem goursatInit_def (c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    goursatInit c₀ μ₀ γ₁ p =
      Real.exp (-μ₀ * p.2) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..p.2, Real.exp (μ₀ * τ)) +
        c₀ * (p.1 - p.2) := rfl

/-- Pointwise evaluation formula for `goursatInit`. -/
@[simp, grind =]
theorem goursatInit_apply (c₀ μ₀ γ₁ ξ η : ℝ) :
    goursatInit c₀ μ₀ γ₁ (ξ, η) =
      Real.exp (-μ₀ * η) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ)) +
        c₀ * (ξ - η) := rfl

/-- Integral operator $F[G](\xi, \eta)$ of the four-parameter Goursat equation on $\mathbb{R}^2$. -/
noncomputable def goursatOp (c μ₀ : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * c * Real.exp (-μ₀ * p.2) *
      (∫ τ in (0 : ℝ)..p.2, Real.exp (μ₀ * τ) * (∫ s in (0 : ℝ)..τ, G (τ, s))) +
    c * ∫ τ in p.2..p.1, ∫ s in (0 : ℝ)..p.2, G (τ, s)

/-- Definitional unfolding of `goursatOp`. -/
theorem goursatOp_def (c μ₀ : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    goursatOp c μ₀ G p =
      2 * c * Real.exp (-μ₀ * p.2) *
          (∫ τ in (0 : ℝ)..p.2, Real.exp (μ₀ * τ) * (∫ s in (0 : ℝ)..τ, G (τ, s))) +
        c * ∫ τ in p.2..p.1, ∫ s in (0 : ℝ)..p.2, G (τ, s) := rfl

/-- Pointwise evaluation formula for `goursatOp`. -/
@[simp, grind =]
theorem goursatOp_apply (c μ₀ : ℝ) (G : ℝ × ℝ → ℝ) (ξ η : ℝ) :
    goursatOp c μ₀ G (ξ, η) =
      2 * c * Real.exp (-μ₀ * η) *
          (∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * (∫ s in (0 : ℝ)..τ, G (τ, s))) +
        c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, G (τ, s) := rfl

/-- The $n$-th successive approximation $G_n$ for the four-parameter Goursat problem. -/
noncomputable def goursatTerm (c c₀ μ₀ γ₁ : ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => goursatInit c₀ μ₀ γ₁
  | n + 1 => goursatOp c μ₀ (goursatTerm c c₀ μ₀ γ₁ n)

/-- Global four-parameter Goursat kernel $G(\xi, \eta) = \sum_{n=0}^{\infty} G_n(\xi, \eta)$. -/
noncomputable def goursatKernel (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, goursatTerm c c₀ μ₀ γ₁ n p

/-- Definitional unfolding of `goursatKernel`. -/
theorem goursatKernel_def (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    goursatKernel c c₀ μ₀ γ₁ p = ∑' n : ℕ, goursatTerm c c₀ μ₀ γ₁ n p := rfl

private lemma continuous_goursatInit (c₀ μ₀ γ₁ : ℝ) : Continuous (goursatInit c₀ μ₀ γ₁) := by
  have hint : Continuous fun η : ℝ ↦ ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) :=
    continuous_integral_var (F := fun (_ : ℝ) τ ↦ Real.exp (μ₀ * τ))
      (Real.continuous_exp.comp (continuous_const.mul continuous_snd))
      continuous_const continuous_id
  unfold goursatInit
  exact ((Real.continuous_exp.comp (continuous_const.mul continuous_snd)).mul
    (continuous_const.add (continuous_const.mul (hint.comp continuous_snd)))).add
      (continuous_const.mul (continuous_fst.sub continuous_snd))

private lemma continuous_goursatOp {c μ₀ : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (goursatOp c μ₀ G) := by
  have h1 : Continuous fun τ : ℝ ↦ Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_integral_var (F := fun τ s ↦ G (τ, s)) hG continuous_const continuous_id)
  have h2 : Continuous fun p : ℝ × ℝ ↦
      ∫ τ in (0 : ℝ)..p.2, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) :=
    continuous_integral_var (F := fun (_ : ℝ × ℝ) τ ↦
      Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s))
      (h1.comp continuous_snd) continuous_const continuous_snd
  have h3 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, ∫ s in (0 : ℝ)..p.2, G (τ, s) :=
    continuous_integral_var (F := fun (p : ℝ × ℝ) τ ↦ ∫ s in (0 : ℝ)..p.2, G (τ, s))
      (continuous_integral_var (F := fun (q : (ℝ × ℝ) × ℝ) s ↦ G (q.2, s))
        (hG.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        continuous_const (continuous_snd.comp continuous_fst))
      continuous_snd continuous_fst
  unfold goursatOp
  exact ((continuous_const.mul (Real.continuous_exp.comp
    (continuous_const.mul continuous_snd))).mul h2).add (continuous_const.mul h3)

private lemma continuous_goursatTerm (c c₀ μ₀ γ₁ : ℝ) (n : ℕ) :
    Continuous (goursatTerm c c₀ μ₀ γ₁ n) := by
  induction n with
  | zero => exact continuous_goursatInit c₀ μ₀ γ₁
  | succ n ih => exact continuous_goursatOp ih

private lemma goursatOp_bielecki_bound (c μ₀ : ℝ) {R M : ℝ} (hR : 0 < R) (hM : 0 ≤ M)
    {H : ℝ × ℝ → ℝ} (_hH : Continuous H)
    (hbound : ∀ ξ ∈ Icc (-R) R, ∀ η ∈ Icc (-R) R,
      |H (ξ, η)| ≤ M * Real.exp ((4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1) * |η|))
    {ξ η : ℝ} (hξ : ξ ∈ Icc (-R) R) (hη : η ∈ Icc (-R) R) :
    |goursatOp c μ₀ H (ξ, η)| ≤
      (1 / 2 : ℝ) * M * Real.exp ((4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1) * |η|) := by
  set Λ : ℝ := 4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1
  have hΛ : 0 < Λ := by positivity
  have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hbox_inner : ∀ τ ∈ Icc (-R) R, ∀ u ∈ Icc (-R) R,
      |∫ s in (0 : ℝ)..u, H (τ, s)| ≤ M * (Real.exp (Λ * |u|) / Λ) := by
    intro τ hτ u hu
    have hint_exp : IntervalIntegrable (fun s ↦ M * Real.exp (Λ * |s|)) volume 0 u :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_abs))).intervalIntegrable 0 u
    have hnorm := intervalIntegral.norm_integral_le_abs_of_norm_le (f := fun s ↦ H (τ, s))
      ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun s hs ↦
        hbound τ hτ s (uIcc_subset_Icc h0R hu (uIoc_subset_uIcc hs)))) hint_exp
    rw [Real.norm_eq_abs, intervalIntegral.integral_const_mul, abs_mul, abs_of_nonneg hM] at hnorm
    exact hnorm.trans (mul_le_mul_of_nonneg_left (abs_integral_exp_abs_le hΛ u) hM)
  have hterm1 : |2 * c * Real.exp (-μ₀ * η) *
      ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, H (τ, s)| ≤
      2 * |c| * Real.exp (2 * |μ₀| * R) * R * (M * (Real.exp (Λ * |η|) / Λ)) := by
    have hpt1 : ∀ τ ∈ Ι 0 η, ‖Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, H (τ, s)‖ ≤
        Real.exp (|μ₀| * R) * (M * (Real.exp (Λ * |η|) / Λ)) := fun τ hτ ↦ by
      have hτR := uIcc_subset_Icc h0R hη (uIoc_subset_uIcc hτ)
      have hτ_le : |τ| ≤ |η| := abs_le.mpr (uIcc_subset_Icc
        ⟨neg_nonpos.mpr (abs_nonneg η), abs_nonneg η⟩ ⟨neg_abs_le η, le_abs_self η⟩
        (uIoc_subset_uIcc hτ))
      have he1 : Real.exp (μ₀ * τ) ≤ Real.exp (|μ₀| * R) := Real.exp_le_exp.mpr
        ((le_abs_self _).trans (by rw [abs_mul]; gcongr; exact abs_le.mpr hτR))
      have he2 : Real.exp (Λ * |τ|) ≤ Real.exp (Λ * |η|) := Real.exp_le_exp.mpr (by gcongr)
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul he1 ((hbox_inner τ hτR τ hτR).trans (by gcongr)) (abs_nonneg _)
        (Real.exp_pos _).le
    have hnorm1 := intervalIntegral.norm_integral_le_of_norm_le_const hpt1
    rw [Real.norm_eq_abs, sub_zero] at hnorm1
    have hmul : Real.exp (-μ₀ * η) * Real.exp (|μ₀| * R) ≤ Real.exp (2 * |μ₀| * R) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have h1 : -μ₀ * η ≤ |μ₀| * R := (le_abs_self _).trans
        (by rw [abs_mul, abs_neg]; gcongr; exact abs_le.mpr hη)
      linarith
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos (Real.exp_pos _)]
    calc 2 * |c| * Real.exp (-μ₀ * η) *
          |∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, H (τ, s)|
        ≤ 2 * |c| * Real.exp (-μ₀ * η) *
            (Real.exp (|μ₀| * R) * (M * (Real.exp (Λ * |η|) / Λ)) * |η|) := by gcongr
      _ = 2 * |c| * (Real.exp (-μ₀ * η) * Real.exp (|μ₀| * R)) * |η| *
            (M * (Real.exp (Λ * |η|) / Λ)) := by ring
      _ ≤ 2 * |c| * Real.exp (2 * |μ₀| * R) * R * (M * (Real.exp (Λ * |η|) / Λ)) := by
          gcongr; exact abs_le.mpr hη
  have hterm2 : |c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, H (τ, s)| ≤
      2 * |c| * R * (M * (Real.exp (Λ * |η|) / Λ)) := by
    have hnorm2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := η) (b := ξ)
      (f := fun τ ↦ ∫ s in (0 : ℝ)..η, H (τ, s))
      (fun τ hτ ↦ (Real.norm_eq_abs _).trans_le
        (hbox_inner τ (uIcc_subset_Icc hη hξ (uIoc_subset_uIcc hτ)) η hη))
    have hlen : |ξ - η| ≤ 2 * R :=
      (abs_sub ξ η).trans (by linarith [abs_le.mpr hξ, abs_le.mpr hη])
    rw [Real.norm_eq_abs] at hnorm2
    rw [abs_mul]
    calc |c| * |∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, H (τ, s)|
        ≤ |c| * (M * (Real.exp (Λ * |η|) / Λ) * |ξ - η|) := by gcongr
      _ ≤ |c| * (M * (Real.exp (Λ * |η|) / Λ) * (2 * R)) := by gcongr
      _ = 2 * |c| * R * (M * (Real.exp (Λ * |η|) / Λ)) := by ring
  have hcoef : 2 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R / Λ ≤ 1 / 2 := by
    rw [div_le_iff₀ hΛ]; dsimp [Λ]; linarith
  calc |goursatOp c μ₀ H (ξ, η)|
      ≤ |2 * c * Real.exp (-μ₀ * η) *
            ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, H (τ, s)| +
          |c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, H (τ, s)| := abs_add_le _ _
    _ ≤ 2 * |c| * Real.exp (2 * |μ₀| * R) * R * (M * (Real.exp (Λ * |η|) / Λ)) +
          2 * |c| * R * (M * (Real.exp (Λ * |η|) / Λ)) := add_le_add hterm1 hterm2
    _ = (2 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R / Λ) * M * Real.exp (Λ * |η|) := by ring
    _ ≤ (1 / 2 : ℝ) * M * Real.exp (Λ * |η|) := by gcongr

/-- Bielecki-weighted geometric estimate on `[-R, R] × [-R, R]` (`R > 0`) for the Goursat
successive approximations `goursatTerm`. -/
theorem goursatTerm_bielecki_bound (c c₀ μ₀ γ₁ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ M₀ : ℝ, 0 ≤ M₀ ∧ ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, ∀ η ∈ Icc (-R) R,
      |goursatTerm c c₀ μ₀ γ₁ n (ξ, η)| ≤
        M₀ * (1 / 2 : ℝ) ^ n *
          Real.exp ((4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1) * |η|) := by
  have hK : IsCompact (Icc (-R) R ×ˢ Icc (-R) R) := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (continuous_goursatInit c₀ μ₀ γ₁).continuousOn
  set M₀ : ℝ := max M 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  set Λ : ℝ := 4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1
  have hΛ : 0 < Λ := by positivity
  refine ⟨M₀, hM₀, fun n ↦ ?_⟩
  induction n with
  | zero =>
    intro ξ hξ η hη
    have hbase : |goursatTerm c c₀ μ₀ γ₁ 0 (ξ, η)| ≤ M₀ :=
      calc |goursatTerm c c₀ μ₀ γ₁ 0 (ξ, η)| = ‖goursatInit c₀ μ₀ γ₁ (ξ, η)‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ M := hM (ξ, η) ⟨hξ, hη⟩
        _ ≤ M₀ := le_max_left _ _
    have hexp : 1 ≤ Real.exp (Λ * |η|) := Real.one_le_exp (mul_nonneg hΛ.le (abs_nonneg _))
    simpa using hbase.trans (le_mul_of_one_le_right hM₀ hexp)
  | succ n ih =>
    intro ξ hξ η hη
    have hstep := goursatOp_bielecki_bound c μ₀ (R := R) (M := M₀ * (1 / 2 : ℝ) ^ n) hR
      (mul_nonneg hM₀ (by positivity)) (continuous_goursatTerm c c₀ μ₀ γ₁ n)
      (fun x hx y hy ↦ by dsimp [Λ] at ih; exact (ih x hx y hy).trans_eq (by ring)) hξ hη
    dsimp [Λ] at hstep ⊢
    rw [goursatTerm]
    exact hstep.trans_eq (by ring)

private lemma goursatTerm_box_bound (c c₀ μ₀ γ₁ : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ p ∈ Icc (-R) R ×ˢ Icc (-R) R,
      ‖goursatTerm c c₀ μ₀ γ₁ n p‖ ≤ C * (1 / 2 : ℝ) ^ n := by
  obtain ⟨M₀, hM₀, hle⟩ := goursatTerm_bielecki_bound c c₀ μ₀ γ₁ hR
  set Λ : ℝ := 4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1
  have hΛ : 0 < Λ := by positivity
  refine ⟨M₀ * Real.exp (Λ * R), mul_nonneg hM₀ (Real.exp_pos _).le, fun n ⟨ξ, η⟩ ⟨hξ, hη⟩ ↦ ?_⟩
  have hexp : Real.exp (Λ * |η|) ≤ Real.exp (Λ * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hη) hΛ.le)
  rw [Real.norm_eq_abs]
  calc |goursatTerm c c₀ μ₀ γ₁ n (ξ, η)|
      ≤ M₀ * (1 / 2 : ℝ) ^ n * Real.exp (Λ * |η|) := hle n ξ hξ η hη
    _ ≤ M₀ * (1 / 2 : ℝ) ^ n * Real.exp (Λ * R) := by gcongr
    _ = M₀ * Real.exp (Λ * R) * (1 / 2 : ℝ) ^ n := by ring

/-- The Neumann partial sums of `goursatKernel` converge uniformly on every box `[-R, R] × [-R, R]`
(`R > 0`). -/
theorem tendstoUniformlyOn_goursatKernel (c c₀ μ₀ γ₁ : ℝ) {R : ℝ} (hR : 0 < R) :
    TendstoUniformlyOn (fun N p ↦ ∑ n ∈ Finset.range N, goursatTerm c c₀ μ₀ γ₁ n p)
      (goursatKernel c c₀ μ₀ γ₁) atTop (Icc (-R) R ×ˢ Icc (-R) R) := by
  obtain ⟨C, _, hC⟩ := goursatTerm_box_bound c c₀ μ₀ γ₁ hR
  exact tendstoUniformlyOn_tsum_nat (summable_geometric_two.mul_left C) hC

/-- Continuity of `goursatKernel` on all of `ℝ × ℝ`. -/
theorem continuous_goursatKernel (c c₀ μ₀ γ₁ : ℝ) : Continuous (goursatKernel c c₀ μ₀ γ₁) := by
  rw [continuous_iff_continuousAt]
  intro ⟨ξ, η⟩
  set R : ℝ := max |ξ| |η| + 1
  obtain ⟨C, _, hC⟩ := goursatTerm_box_bound c c₀ μ₀ γ₁ (by positivity : 0 < R)
  have hcontOn := continuousOn_tsum (fun n ↦ (continuous_goursatTerm c c₀ μ₀ γ₁ n).continuousOn)
    (summable_geometric_two.mul_left C) hC
  refine hcontOn.continuousAt ?_
  rw [nhds_prod_eq]
  exact Filter.prod_mem_prod
    (Icc_mem_nhds (by dsimp [R]; linarith [neg_le_abs ξ, le_max_left |ξ| |η|])
      (by dsimp [R]; linarith [le_abs_self ξ, le_max_left |ξ| |η|]))
    (Icc_mem_nhds (by dsimp [R]; linarith [neg_le_abs η, le_max_right |ξ| |η|])
      (by dsimp [R]; linarith [le_abs_self η, le_max_right |ξ| |η|]))

private lemma summable_goursatTerm (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    Summable fun n ↦ goursatTerm c c₀ μ₀ γ₁ n p := by
  set R : ℝ := max |p.1| |p.2| + 1
  obtain ⟨C, _, hC⟩ := goursatTerm_box_bound c c₀ μ₀ γ₁ (by positivity : 0 < R)
  exact Summable.of_norm_bounded (summable_geometric_two.mul_left C) fun n ↦ hC n p
    ⟨abs_le.mp (by linarith [le_max_left |p.1| |p.2|]),
     abs_le.mp (by linarith [le_max_right |p.1| |p.2|])⟩

/-- Fixed-point integral equation `G = G₀ + F[G]` satisfied by `goursatKernel` everywhere on
`ℝ × ℝ`. -/
theorem goursatKernel_eq_integral (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    goursatKernel c c₀ μ₀ γ₁ p =
      goursatInit c₀ μ₀ γ₁ p + goursatOp c μ₀ (goursatKernel c c₀ μ₀ γ₁) p := by
  rcases p with ⟨ξ, η⟩
  set R : ℝ := max |ξ| |η| + 1
  have hR : 0 < R := by positivity
  obtain ⟨C, _, hC⟩ := goursatTerm_box_bound c c₀ μ₀ γ₁ hR
  have h0R : (0 : ℝ) ∈ Icc (-R) R := ⟨by linarith, hR.le⟩
  have hξR : ξ ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_left |ξ| |η|])
  have hηR : η ∈ Icc (-R) R := abs_le.mp (by linarith [le_max_right |ξ| |η|])
  have hbox : ∀ x ∈ Icc (-R) R, ∀ y ∈ Icc (-R) R,
      HasSum (fun n ↦ goursatTerm c c₀ μ₀ γ₁ n (x, y)) (goursatKernel c c₀ μ₀ γ₁ (x, y)) :=
    fun x _ y _ ↦ (summable_goursatTerm c c₀ μ₀ γ₁ (x, y)).hasSum
  have hinner : ∀ τ ∈ Icc (-R) R,
      HasSum (fun n ↦ ∫ s in (0 : ℝ)..τ, goursatTerm c c₀ μ₀ γ₁ n (τ, s))
        (∫ s in (0 : ℝ)..τ, goursatKernel c c₀ μ₀ γ₁ (τ, s)) := fun τ hτ ↦
    hasSum_intervalIntegral_of_le_geom
      (fun n ↦ ((continuous_goursatTerm c c₀ μ₀ γ₁ n).comp
        (continuous_const.prodMk continuous_id)).continuousOn)
      (fun n s hs ↦ by simpa [Real.norm_eq_abs] using hC n (τ, s) ⟨hτ, uIcc_subset_Icc h0R hτ hs⟩)
      (fun s hs ↦ hbox τ hτ s (uIcc_subset_Icc h0R hτ hs))
  have houter1 : HasSum (fun n ↦ ∫ τ in (0 : ℝ)..η,
        Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, goursatTerm c c₀ μ₀ γ₁ n (τ, s))
      (∫ τ in (0 : ℝ)..η,
        Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, goursatKernel c c₀ μ₀ γ₁ (τ, s)) := by
    refine hasSum_intervalIntegral_of_le_geom (B := Real.exp (|μ₀| * R) * (C * R))
      ?_ ?_ (fun τ hτ ↦ (hinner τ (uIcc_subset_Icc h0R hηR hτ)).mul_left _)
    · intro n
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_integral_var (F := fun τ s ↦ goursatTerm c c₀ μ₀ γ₁ n (τ, s))
          (continuous_goursatTerm c c₀ μ₀ γ₁ n) continuous_const continuous_id)).continuousOn
    · intro n τ hτ
      have hτR := uIcc_subset_Icc h0R hηR hτ
      have hexp : Real.exp (μ₀ * τ) ≤ Real.exp (|μ₀| * R) := Real.exp_le_exp.mpr
        ((le_abs_self (μ₀ * τ)).trans
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.mpr hτR) (abs_nonneg μ₀)))
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := τ)
        fun s hs ↦ hC n (τ, s) ⟨hτR, uIcc_subset_Icc h0R hτR (uIoc_subset_uIcc hs)⟩
      rw [Real.norm_eq_abs, sub_zero] at h1
      rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      calc Real.exp (μ₀ * τ) * |∫ s in (0 : ℝ)..τ, goursatTerm c c₀ μ₀ γ₁ n (τ, s)|
          ≤ Real.exp (|μ₀| * R) * (C * (1 / 2 : ℝ) ^ n * |τ|) :=
            mul_le_mul hexp h1 (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ Real.exp (|μ₀| * R) * (C * (1 / 2 : ℝ) ^ n * R) := by gcongr; exact abs_le.mpr hτR
        _ = Real.exp (|μ₀| * R) * (C * R) * (1 / 2 : ℝ) ^ n := by ring
  have houter2 : HasSum (fun n ↦ ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, goursatTerm c c₀ μ₀ γ₁ n (τ, s))
      (∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, goursatKernel c c₀ μ₀ γ₁ (τ, s)) := by
    refine hasSum_intervalIntegral_of_le_geom (B := C * R) ?_ ?_
      fun τ hτ ↦ hasSum_intervalIntegral_of_le_geom
        (fun n ↦ ((continuous_goursatTerm c c₀ μ₀ γ₁ n).comp
          (continuous_const.prodMk continuous_id)).continuousOn)
        (fun n s hs ↦ by
          rw [← Real.norm_eq_abs]
          exact hC n (τ, s) (Set.mem_prod.mpr
            ⟨uIcc_subset_Icc hηR hξR hτ, uIcc_subset_Icc h0R hηR hs⟩))
        (fun s hs ↦ hbox τ (uIcc_subset_Icc hηR hξR hτ) s (uIcc_subset_Icc h0R hηR hs))
    · intro n
      exact (continuous_integral_var (F := fun τ s ↦ goursatTerm c c₀ μ₀ γ₁ n (τ, s))
        (continuous_goursatTerm c c₀ μ₀ γ₁ n) continuous_const continuous_const).continuousOn
    · intro n τ hτ
      have hτR := uIcc_subset_Icc hηR hξR hτ
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := η)
        fun s hs ↦ hC n (τ, s) ⟨hτR, uIcc_subset_Icc h0R hηR (uIoc_subset_uIcc hs)⟩
      rw [Real.norm_eq_abs, sub_zero] at h1
      calc |∫ s in (0 : ℝ)..η, goursatTerm c c₀ μ₀ γ₁ n (τ, s)|
          ≤ C * (1 / 2 : ℝ) ^ n * |η| := h1
        _ ≤ C * (1 / 2 : ℝ) ^ n * R := by gcongr; exact abs_le.mpr hηR
        _ = C * R * (1 / 2 : ℝ) ^ n := by ring
  have hF_hasSum : HasSum (fun n ↦ goursatOp c μ₀ (goursatTerm c c₀ μ₀ γ₁ n) (ξ, η))
      (goursatOp c μ₀ (goursatKernel c c₀ μ₀ γ₁) (ξ, η)) := by
    simpa [goursatOp_apply] using (houter1.mul_left (2 * c * Real.exp (-μ₀ * η))).add
      (houter2.mul_left c)
  rw [goursatKernel_def, (summable_goursatTerm c c₀ μ₀ γ₁ (ξ, η)).tsum_eq_zero_add]
  exact congrArg (goursatInit c₀ μ₀ γ₁ (ξ, η) + ·) hF_hasSum.tsum_eq

private noncomputable def goursatDx (c c₀ : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c₀ + c * ∫ s in (0 : ℝ)..p.2, G (p.1, s)

private noncomputable def goursatDy (c c₀ μ₀ : ℝ) (G : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -μ₀ * G (p.2, p.2) + c₀ + c * (∫ s in (0 : ℝ)..p.2, G (p.2, s)) +
    c * ∫ τ in p.2..p.1, G (τ, p.2)

private lemma continuous_goursatDx {c c₀ : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (goursatDx c c₀ G) :=
  continuous_const.add (continuous_const.mul
    (continuous_integral_var (F := fun (p : ℝ × ℝ) s ↦ G (p.1, s))
      (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      continuous_const continuous_snd))

private lemma continuous_goursatDy {c c₀ μ₀ : ℝ} {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    Continuous (goursatDy c c₀ μ₀ G) :=
  (((continuous_const.mul (hG.comp (continuous_snd.prodMk continuous_snd))).add
      continuous_const).add
    (continuous_const.mul (continuous_integral_var (F := fun (p : ℝ × ℝ) s ↦ G (p.2, s))
      (hG.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
      continuous_const continuous_snd))).add
    (continuous_const.mul (continuous_integral_var (F := fun (p : ℝ × ℝ) τ ↦ G (τ, p.2))
      (hG.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
      continuous_snd continuous_fst))

private lemma hasDerivAt_goursatKernel_fst (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun ξ ↦ goursatKernel c c₀ μ₀ γ₁ (ξ, p.2))
      (goursatDx c c₀ (goursatKernel c c₀ μ₀ γ₁) p) p.1 := by
  rcases p with ⟨ξ₀, η⟩
  set G := goursatKernel c c₀ μ₀ γ₁
  have hG : Continuous G := continuous_goursatKernel c c₀ μ₀ γ₁
  have heq : (fun ξ ↦ G (ξ, η)) = fun ξ ↦
      (Real.exp (-μ₀ * η) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ)) +
        c₀ * (ξ - η)) +
      (2 * c * Real.exp (-μ₀ * η) *
        (∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)) +
      c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, G (τ, s)) := by
    ext ξ; dsimp [G]; rw [goursatKernel_eq_integral, goursatInit_apply, goursatOp_apply]
  rw [heq]
  have hcont_I : Continuous fun τ ↦ ∫ s in (0 : ℝ)..η, G (τ, s) :=
    continuous_integral_var (F := fun τ s ↦ G (τ, s)) hG continuous_const continuous_const
  have hint := intervalIntegral.integral_hasDerivAt_right (hcont_I.intervalIntegrable η ξ₀)
    (hcont_I.stronglyMeasurableAtFilter volume (𝓝 ξ₀)) hcont_I.continuousAt
  have hlin := ((hasDerivAt_const ξ₀ (Real.exp (-μ₀ * η) * (γ₁ + 2 * c₀ *
    ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ)))).add
    (((hasDerivAt_id' ξ₀).sub_const η).const_mul c₀)).add
    ((hasDerivAt_const ξ₀ (2 * c * Real.exp (-μ₀ * η) *
      ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s))).add
      (hint.const_mul c))
  refine hlin.congr_deriv ?_
  dsimp [goursatDx, G]; ring

private lemma hasDerivAt_goursatKernel_snd (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    HasDerivAt (fun η ↦ goursatKernel c c₀ μ₀ γ₁ (p.1, η))
      (goursatDy c c₀ μ₀ (goursatKernel c c₀ μ₀ γ₁) p) p.2 := by
  rcases p with ⟨ξ, η₀⟩
  set G := goursatKernel c c₀ μ₀ γ₁
  have hG : Continuous G := continuous_goursatKernel c c₀ μ₀ γ₁
  set A : ℝ → ℝ := fun η ↦
    Real.exp (-μ₀ * η) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ))
  set B : ℝ → ℝ := fun η ↦
    2 * c * Real.exp (-μ₀ * η) *
      ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)
  have hexp_mul : Real.exp (-μ₀ * η₀) * Real.exp (μ₀ * η₀) = 1 := by
    rw [← Real.exp_add, show -μ₀ * η₀ + μ₀ * η₀ = 0 by ring, Real.exp_zero]
  have hA : HasDerivAt A (-μ₀ * A η₀ + 2 * c₀) η₀ := by
    have hexp : HasDerivAt (fun η ↦ Real.exp (-μ₀ * η)) (-μ₀ * Real.exp (-μ₀ * η₀)) η₀ := by
      simpa [mul_comm] using ((hasDerivAt_id' η₀).const_mul (-μ₀)).exp
    have hc_exp : Continuous fun τ : ℝ ↦ Real.exp (μ₀ * τ) :=
      Real.continuous_exp.comp (continuous_const.mul continuous_id)
    have hint := intervalIntegral.integral_hasDerivAt_right (hc_exp.intervalIntegrable 0 η₀)
      (hc_exp.stronglyMeasurableAtFilter volume (𝓝 η₀)) hc_exp.continuousAt
    refine (hexp.mul ((hasDerivAt_const η₀ γ₁).add (hint.const_mul (2 * c₀)))).congr_deriv ?_
    dsimp [A]
    calc -μ₀ * Real.exp (-μ₀ * η₀) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..η₀, Real.exp (μ₀ * τ)) +
          Real.exp (-μ₀ * η₀) * (0 + 2 * c₀ * Real.exp (μ₀ * η₀))
        = -μ₀ * (Real.exp (-μ₀ * η₀) * (γ₁ + 2 * c₀ * ∫ τ in (0 : ℝ)..η₀, Real.exp (μ₀ * τ))) +
          2 * c₀ * (Real.exp (-μ₀ * η₀) * Real.exp (μ₀ * η₀)) := by ring
      _ = _ := by rw [hexp_mul, mul_one]
  have hB : HasDerivAt B (-μ₀ * B η₀ + 2 * c * ∫ s in (0 : ℝ)..η₀, G (η₀, s)) η₀ := by
    have hexp : HasDerivAt (fun η ↦ 2 * c * Real.exp (-μ₀ * η))
        (-μ₀ * (2 * c * Real.exp (-μ₀ * η₀))) η₀ := by
      simpa [mul_comm, mul_assoc, mul_left_comm] using
        (((hasDerivAt_id' η₀).const_mul (-μ₀)).exp).const_mul (2 * c)
    have hc_b : Continuous fun τ : ℝ ↦ Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_integral_var (F := fun τ s ↦ G (τ, s)) hG continuous_const continuous_id)
    have hint := intervalIntegral.integral_hasDerivAt_right (hc_b.intervalIntegrable 0 η₀)
      (hc_b.stronglyMeasurableAtFilter volume (𝓝 η₀)) hc_b.continuousAt
    refine (hexp.mul hint).congr_deriv ?_
    dsimp [B]
    calc -μ₀ * (2 * c * Real.exp (-μ₀ * η₀)) *
            (∫ τ in (0 : ℝ)..η₀, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)) +
          2 * c * Real.exp (-μ₀ * η₀) * (Real.exp (μ₀ * η₀) * ∫ s in (0 : ℝ)..η₀, G (η₀, s))
        = -μ₀ * (2 * c * Real.exp (-μ₀ * η₀) *
            ∫ τ in (0 : ℝ)..η₀, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)) +
          2 * c * (Real.exp (-μ₀ * η₀) * Real.exp (μ₀ * η₀)) *
            ∫ s in (0 : ℝ)..η₀, G (η₀, s) := by ring
      _ = _ := by rw [hexp_mul, mul_one]
  have hC : HasDerivAt (fun η ↦ c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, G (τ, s))
      (c * (-(∫ s in (0 : ℝ)..η₀, G (η₀, s)) + ∫ τ in η₀..ξ, G (τ, η₀))) η₀ := by
    set R : ℝ := max |ξ| |η₀| + 2
    have hF_cont : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, G (p.1, s)) :=
      continuous_integral_var (F := fun (p : ℝ × ℝ) s ↦ G (p.1, s))
        (hG.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        continuous_const continuous_snd
    have hleib := intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
      (F := fun τ η ↦ ∫ s in (0 : ℝ)..η, G (τ, s)) (Ft := fun τ η ↦ G (τ, η)) (A := -R) (B := R)
      one_pos hF_cont.continuousOn hG.continuousOn
      (fun τ _ η _ ↦ by
        have hGτ : Continuous fun s ↦ G (τ, s) := hG.comp (continuous_const.prodMk continuous_id)
        exact intervalIntegral.integral_hasDerivAt_right (hGτ.intervalIntegrable 0 η)
          (hGτ.stronglyMeasurableAtFilter volume (𝓝 η)) hGτ.continuousAt)
      (abs_le.mp (by dsimp [R]; linarith [le_max_left |ξ| |η₀|]))
      (Icc_mem_nhds (by dsimp [R]; linarith [le_max_right |ξ| |η₀|, neg_le_abs η₀])
        (by dsimp [R]; linarith [le_max_right |ξ| |η₀|, le_abs_self η₀]))
      (hasDerivAt_id' η₀)
    simpa [mul_one] using hleib.const_mul c
  have hAB : A η₀ + B η₀ = G (η₀, η₀) := by
    dsimp [A, B, G]; rw [goursatKernel_eq_integral, goursatInit_apply, goursatOp_apply]; simp
  have hfun : (fun η ↦ G (ξ, η)) =
      fun η ↦ A η + c₀ * (ξ - η) + B η + c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, G (τ, s) := by
    ext η; dsimp [A, B, G]; rw [goursatKernel_eq_integral, goursatInit_apply, goursatOp_apply]; ring
  rw [hfun]
  refine ((((hA.add (((hasDerivAt_const η₀ ξ).sub (hasDerivAt_id' η₀)).const_mul c₀)).add
    hB).add hC)).congr_deriv ?_
  dsimp [goursatDy]
  rw [← hAB]; ring

/-- Twice continuous differentiability (`C²`) of `goursatKernel` on all of `ℝ × ℝ`. -/
theorem contDiff_goursatKernel (c c₀ μ₀ γ₁ : ℝ) :
    ContDiff ℝ 2 (goursatKernel c c₀ μ₀ γ₁) := by
  set G := goursatKernel c c₀ μ₀ γ₁
  have hG1 : ContDiff ℝ 1 G := contDiff_one_of_slice_hasDerivAt
    (hasDerivAt_goursatKernel_fst c c₀ μ₀ γ₁) (hasDerivAt_goursatKernel_snd c c₀ μ₀ γ₁)
    (continuous_goursatDx (continuous_goursatKernel c c₀ μ₀ γ₁))
    (continuous_goursatDy (continuous_goursatKernel c c₀ μ₀ γ₁))
  have hG : Continuous G := hG1.continuous
  have hfst_eq : partialFst G = goursatDx c c₀ G :=
    funext fun p ↦ (hasDerivAt_goursatKernel_fst c c₀ μ₀ γ₁ p).deriv
  have hsnd_eq : partialSnd G = goursatDy c c₀ μ₀ G :=
    funext fun p ↦ (hasDerivAt_goursatKernel_snd c c₀ μ₀ γ₁ p).deriv
  have hfst_cont : Continuous (partialFst G) := hfst_eq ▸ continuous_goursatDx hG
  have hsnd_cont : Continuous (partialSnd G) := hsnd_eq ▸ continuous_goursatDy hG
  have hfst_dx_cont : Continuous fun p : ℝ × ℝ ↦ c * ∫ s in (0 : ℝ)..p.2, partialFst G (p.1, s) :=
    (continuous_const (y := c)).mul (continuous_integral_var
      (F := fun (p : ℝ × ℝ) s ↦ partialFst G (p.1, s))
      (hfst_cont.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
      continuous_const continuous_snd)
  have hfst_dy_cont : Continuous fun p : ℝ × ℝ ↦ c * G p := (continuous_const (y := c)).mul hG
  have hfst1 : ContDiff ℝ 1 (partialFst G) := by
    refine contDiff_one_of_slice_hasDerivAt
      (fx := fun p ↦ c * ∫ s in (0 : ℝ)..p.2, partialFst G (p.1, s))
      (fy := fun p ↦ c * G p) (fun ⟨ξ₀, η⟩ ↦ ?_) (fun ⟨ξ, η₀⟩ ↦ ?_) hfst_dx_cont hfst_dy_cont
    · have heq : (fun x ↦ partialFst G (x, η)) = fun x ↦ c₀ + c * ∫ s in (0 : ℝ)..η, G (x, s) :=
        funext fun x ↦ by rw [hfst_eq]; rfl
      rw [heq]
      have hparam := (TauCeti.hasDerivAt_intervalIntegral_of_contDiffOn isOpen_univ
        hG1.contDiffOn (subset_univ _ : {ξ₀} ×ˢ uIcc (0 : ℝ) η ⊆ univ)).2
      rw [intervalIntegral.integral_congr fun s _ ↦
        (hG1.contDiffOn.partialFst_eq_fderiv isOpen_univ le_rfl (mem_univ (ξ₀, s))).symm] at hparam
      refine ((hasDerivAt_const ξ₀ c₀).add (hparam.const_mul c)).congr_deriv (zero_add _)
    · have heq : (fun y ↦ partialFst G (ξ, y)) = fun y ↦ c₀ + c * ∫ s in (0 : ℝ)..y, G (ξ, s) :=
        funext fun y ↦ by rw [hfst_eq]; rfl
      rw [heq]
      have hGξ : Continuous fun s ↦ G (ξ, s) := hG.comp (continuous_const.prodMk continuous_id)
      have hint := intervalIntegral.integral_hasDerivAt_right (hGξ.intervalIntegrable 0 η₀)
        (hGξ.stronglyMeasurableAtFilter volume (𝓝 η₀)) hGξ.continuousAt
      exact (hint.const_mul c).const_add c₀
  have hsnd_dy_cont : Continuous fun p : ℝ × ℝ ↦
      -μ₀ * (partialFst G (p.2, p.2) + partialSnd G (p.2, p.2)) +
        c * (∫ s in (0 : ℝ)..p.2, partialFst G (p.2, s)) +
        c * ∫ τ in p.2..p.1, partialSnd G (τ, p.2) := by
    have hc1 : Continuous fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, partialFst G (p.2, s) :=
      continuous_integral_var (F := fun (p : ℝ × ℝ) s ↦ partialFst G (p.2, s))
        (hfst_cont.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
        (continuous_const (y := (0 : ℝ))) continuous_snd
    have hc2 : Continuous fun p : ℝ × ℝ ↦ ∫ τ in p.2..p.1, partialSnd G (τ, p.2) :=
      continuous_integral_var (F := fun (p : ℝ × ℝ) τ ↦ partialSnd G (τ, p.2))
        (hsnd_cont.comp (continuous_snd.prodMk (continuous_snd.comp continuous_fst)))
        continuous_snd continuous_fst
    have hc0 : Continuous fun p : ℝ × ℝ ↦ partialFst G (p.2, p.2) + partialSnd G (p.2, p.2) :=
      continuous_add.comp ((hfst_cont.comp (continuous_snd.prodMk continuous_snd)).prodMk
        (hsnd_cont.comp (continuous_snd.prodMk continuous_snd)))
    have hm0 : Continuous fun p : ℝ × ℝ ↦
        -μ₀ * (partialFst G (p.2, p.2) + partialSnd G (p.2, p.2)) :=
      continuous_mul.comp ((continuous_const (y := -μ₀)).prodMk hc0)
    have hm1 : Continuous fun p : ℝ × ℝ ↦ c * (∫ s in (0 : ℝ)..p.2, partialFst G (p.2, s)) :=
      continuous_mul.comp ((continuous_const (y := c)).prodMk hc1)
    have hm2 : Continuous fun p : ℝ × ℝ ↦ c * ∫ τ in p.2..p.1, partialSnd G (τ, p.2) :=
      continuous_mul.comp ((continuous_const (y := c)).prodMk hc2)
    exact continuous_add.comp ((continuous_add.comp (hm0.prodMk hm1)).prodMk hm2)
  have hsnd1 : ContDiff ℝ 1 (partialSnd G) := by
    refine contDiff_one_of_slice_hasDerivAt (fx := fun p ↦ c * G p)
      (fy := fun p ↦
        -μ₀ * (partialFst G (p.2, p.2) + partialSnd G (p.2, p.2)) +
          c * (∫ s in (0 : ℝ)..p.2, partialFst G (p.2, s)) +
          c * ∫ τ in p.2..p.1, partialSnd G (τ, p.2))
      (fun ⟨ξ₀, η⟩ ↦ ?_) (fun ⟨ξ, η₀⟩ ↦ ?_) hfst_dy_cont hsnd_dy_cont
    · have heq : (fun x ↦ partialSnd G (x, η)) = fun x ↦
          (-μ₀ * G (η, η) + c₀ + c * ∫ s in (0 : ℝ)..η, G (η, s)) +
            c * ∫ τ in η..x, G (τ, η) := by
        ext x; rw [hsnd_eq]; dsimp [goursatDy]
      rw [heq]
      have hGη : Continuous fun τ ↦ G (τ, η) := hG.comp (continuous_id.prodMk continuous_const)
      have hint := intervalIntegral.integral_hasDerivAt_right (hGη.intervalIntegrable η ξ₀)
        (hGη.stronglyMeasurableAtFilter volume (𝓝 ξ₀)) hGη.continuousAt
      exact (hint.const_mul c).const_add (-μ₀ * G (η, η) + c₀ + c * ∫ s in (0 : ℝ)..η, G (η, s))
    · have heq : (fun y ↦ partialSnd G (ξ, y)) = fun y ↦
          (-μ₀ * G (y, y) + c₀ + c * (∫ s in (0 : ℝ)..y, G (y, s))) +
            c * ∫ τ in y..ξ, G (τ, y) := by
        ext y; rw [hsnd_eq]; dsimp [goursatDy]
      rw [heq]
      have hdiag := (hasDerivAt_comp_curve isOpen_univ hG1.contDiffOn (mem_univ (η₀, η₀))
        (hasDerivAt_id' η₀) (hasDerivAt_id' η₀)).const_mul (-μ₀)
      set R : ℝ := max |ξ| |η₀| + 2
      have hR_pos : 0 < R := by dsimp [R]; positivity
      have hmem : ∀ᶠ η in 𝓝 η₀, η ∈ Icc (-R) R := Icc_mem_nhds
        (by dsimp [R]; linarith [le_max_right |ξ| |η₀|, neg_le_abs η₀])
        (by dsimp [R]; linarith [le_max_right |ξ| |η₀|, le_abs_self η₀])
      have hI1 := (intervalIntegral.hasDerivAt_integral_upper_of_continuousOn
        (F := fun s η ↦ G (η, s)) (Ft := fun s η ↦ partialFst G (η, s))
        (a := (0 : ℝ)) (A := -R) (B := R)
        one_pos (hG.comp (continuous_snd.prodMk continuous_fst)).continuousOn
        (hfst_cont.comp (continuous_snd.prodMk continuous_fst)).continuousOn
        (fun s _ η _ ↦ (hG1.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
          (mem_univ (η, s))).hasDerivAt_fst.congr_deriv (by simp))
        ⟨by linarith, hR_pos.le⟩ hmem (hasDerivAt_id' η₀)).const_mul c
      have hI2 := (intervalIntegral.hasDerivAt_integral_lower_of_continuousOn
        (F := fun τ η ↦ G (τ, η)) (Ft := fun τ η ↦ partialSnd G (τ, η)) (A := -R) (B := R)
        one_pos hG.continuousOn hsnd_cont.continuousOn
        (fun τ _ η _ ↦ (hG1.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
          (mem_univ (τ, η))).hasDerivAt_snd.congr_deriv (by simp))
        (abs_le.mp (by dsimp [R]; linarith [le_max_left |ξ| |η₀|])) hmem
        (hasDerivAt_id' η₀)).const_mul c
      refine (((hdiag.fun_add (hasDerivAt_const η₀ c₀)).fun_add hI1).fun_add hI2).congr_deriv ?_
      simp only [smul_eq_mul, mul_one]; ring
  exact contDiff_two_of_contDiff_one_partials hG1 hfst1 hsnd1

/-- `goursatKernel` solves the characteristic PDE `∂_η ∂_ξ G = c * G` everywhere on `ℝ × ℝ`. -/
theorem goursatKernel_pde (c c₀ μ₀ γ₁ : ℝ) (p : ℝ × ℝ) :
    partialSnd (partialFst (goursatKernel c c₀ μ₀ γ₁)) p =
      c * goursatKernel c c₀ μ₀ γ₁ p := by
  set G := goursatKernel c c₀ μ₀ γ₁
  have hfst : partialFst G = goursatDx c c₀ G :=
    funext fun q ↦ (hasDerivAt_goursatKernel_fst c c₀ μ₀ γ₁ q).deriv
  rw [partialSnd_def, hfst]
  have hG : Continuous fun s ↦ G (p.1, s) :=
    (continuous_goursatKernel c c₀ μ₀ γ₁).comp (continuous_const.prodMk continuous_id)
  have hint := intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable 0 p.2)
    (hG.stronglyMeasurableAtFilter volume (𝓝 p.2)) hG.continuousAt
  exact ((hint.const_mul c).const_add c₀).deriv.trans (by simp [G])

/-- `goursatKernel` satisfies the characteristic axis condition `G (ξ, 0) = c₀ * ξ + γ₁`. -/
@[simp]
theorem goursatKernel_axis (c c₀ μ₀ γ₁ ξ : ℝ) :
    goursatKernel c c₀ μ₀ γ₁ (ξ, 0) = c₀ * ξ + γ₁ := by
  rw [goursatKernel_eq_integral, goursatInit_apply, goursatOp_apply]; simp; ring

/-- `goursatKernel` satisfies `∂_ξ G (η, η) - ∂_η G (η, η) = μ₀ * G (η, η)`. -/
theorem goursatKernel_diag_deriv (c c₀ μ₀ γ₁ η : ℝ) :
    partialFst (goursatKernel c c₀ μ₀ γ₁) (η, η) -
        partialSnd (goursatKernel c c₀ μ₀ γ₁) (η, η) =
      μ₀ * goursatKernel c c₀ μ₀ γ₁ (η, η) := by
  rw [partialFst_def, partialSnd_def, (hasDerivAt_goursatKernel_fst c c₀ μ₀ γ₁ (η, η)).deriv,
    (hasDerivAt_goursatKernel_snd c c₀ μ₀ γ₁ (η, η)).deriv]
  simp [goursatDx, goursatDy]

/-- Global $C^2$ uniqueness for the four-parameter Goursat problem on $\mathbb{R}^2$. -/
theorem goursatKernel_unique {c μ₀ : ℝ} {G : ℝ × ℝ → ℝ} (hG : ContDiff ℝ 2 G)
    (hpde : ∀ p, partialSnd (partialFst G) p = c * G p)
    (haxis : ∀ ξ, G (ξ, 0) = 0)
    (hdiag : ∀ η, partialFst G (η, η) - partialSnd G (η, η) = μ₀ * G (η, η))
    (p : ℝ × ℝ) : G p = 0 := by
  have hG1 : ContDiff ℝ 1 G := hG.of_le (by norm_num)
  have hGx1 : ContDiff ℝ 1 (partialFst G) :=
    contDiffOn_univ.mp (hG.contDiffOn.partialFst isOpen_univ)
  have hGx0 : ∀ ξ : ℝ, partialFst G (ξ, 0) = 0 := fun ξ ↦ by
    simpa [partialFst_def] using congrArg (fun f : ℝ → ℝ ↦ deriv f ξ) (funext haxis)
  have hGx_eq : ∀ ξ η : ℝ, partialFst G (ξ, η) = c * ∫ s in (0 : ℝ)..η, G (ξ, s) := by
    intro ξ η
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := η)
      (f := fun y ↦ partialFst G (ξ, y)) (f' := fun y ↦ c * G (ξ, y))
      (fun s _ ↦ by
        have hd := (hGx1.differentiable one_ne_zero (ξ, s)).hasFDerivAt.hasDerivAt_snd
        dsimp only at hd
        refine hd.congr_deriv ?_
        rw [← hGx1.contDiffOn.partialSnd_eq_fderiv isOpen_univ le_rfl (mem_univ (ξ, s))]
        exact hpde (ξ, s))
      ((continuous_const.mul (hG.continuous.comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable 0 η)
    rw [hGx0 ξ, sub_zero, intervalIntegral.integral_const_mul] at hftc
    exact hftc.symm
  have hdiag_eq : ∀ η : ℝ, G (η, η) = 2 * c * Real.exp (-μ₀ * η) *
      ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) := by
    intro η
    set φ : ℝ → ℝ := fun τ ↦ Real.exp (μ₀ * τ) * G (τ, τ)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := η)
      (f := φ) (f' := fun τ ↦ 2 * c * Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s))
      (fun τ _ ↦ by
        have hexp : HasDerivAt (fun t ↦ Real.exp (μ₀ * t)) (μ₀ * Real.exp (μ₀ * τ)) τ := by
          simpa [mul_comm] using ((hasDerivAt_id' τ).const_mul μ₀).exp
        have hdc := hasDerivAt_comp_curve isOpen_univ hG1.contDiffOn (mem_univ (τ, τ))
          (hasDerivAt_id' τ) (hasDerivAt_id' τ)
        refine (hexp.mul hdc).congr_deriv ?_
        simp only [smul_eq_mul, one_mul]
        have hsum : μ₀ * G (τ, τ) + (partialFst G (τ, τ) + partialSnd G (τ, τ)) =
            2 * partialFst G (τ, τ) := by linarith [hdiag τ]
        calc μ₀ * Real.exp (μ₀ * τ) * G (τ, τ) +
              Real.exp (μ₀ * τ) * (partialFst G (τ, τ) + partialSnd G (τ, τ))
            = Real.exp (μ₀ * τ) * (μ₀ * G (τ, τ) + (partialFst G (τ, τ) + partialSnd G (τ, τ))) :=
              by ring
          _ = Real.exp (μ₀ * τ) * (2 * partialFst G (τ, τ)) := by rw [hsum]
          _ = 2 * c * Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) := by
              rw [hGx_eq τ τ]; ring)
      (((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))).mul
        (continuous_integral_var (F := fun τ s ↦ G (τ, s)) hG.continuous continuous_const
          continuous_id)).intervalIntegrable 0 η)
    have hφ0 : φ 0 = 0 := by simp [φ, haxis 0]
    rw [hφ0, sub_zero, show (∫ τ in (0 : ℝ)..η,
        2 * c * Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)) =
      2 * c * ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) from by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun _ _ ↦ by ring] at hftc
    have hmul := congrArg (Real.exp (-μ₀ * η) * ·) hftc
    dsimp [φ] at hmul
    rw [← mul_assoc (Real.exp (-μ₀ * η)) (Real.exp (μ₀ * η)) (G (η, η)), ← Real.exp_add,
      show -μ₀ * η + μ₀ * η = 0 by ring, Real.exp_zero, one_mul] at hmul
    calc G (η, η) = Real.exp (-μ₀ * η) * (2 * c *
            ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s)) := hmul.symm
      _ = 2 * c * Real.exp (-μ₀ * η) *
            ∫ τ in (0 : ℝ)..η, Real.exp (μ₀ * τ) * ∫ s in (0 : ℝ)..τ, G (τ, s) := by ring
  have hfixed : ∀ q : ℝ × ℝ, G q = goursatOp c μ₀ G q := fun ⟨ξ, η⟩ ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := η) (b := ξ)
      (f := fun x ↦ G (x, η)) (f' := fun τ ↦ partialFst G (τ, η))
      (fun τ _ ↦ (hG1.contDiffOn.hasFDerivAt_of_partial_real isOpen_univ
        (mem_univ (τ, η))).hasDerivAt_fst.congr_deriv (by simp))
      ((hGx1.continuous.comp (continuous_id.prodMk continuous_const)).intervalIntegrable η ξ)
    have hrhs : (∫ τ in η..ξ, partialFst G (τ, η)) =
        c * ∫ τ in η..ξ, ∫ s in (0 : ℝ)..η, G (τ, s) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ ↦ hGx_eq τ η
    rw [hrhs] at hftc
    rw [goursatOp_apply, ← hdiag_eq η]; linarith [hftc]
  set R : ℝ := max |p.1| |p.2| + 1
  have hR : 0 < R := by positivity
  set Λ : ℝ := 4 * |c| * (Real.exp (2 * |μ₀| * R) + 1) * R + 1
  have hΛ : 0 < Λ := by positivity
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hG.continuous.continuousOn (s := Icc (-R) R ×ˢ Icc (-R) R))
  set M' : ℝ := max M 0
  have hiter : ∀ n : ℕ, ∀ ξ ∈ Icc (-R) R, ∀ η ∈ Icc (-R) R,
      |G (ξ, η)| ≤ M' * (1 / 2 : ℝ) ^ n * Real.exp (Λ * |η|) := by
    intro n
    induction n with
    | zero =>
      intro ξ hξ η hη
      have h0 : |G (ξ, η)| ≤ M := by simpa [Real.norm_eq_abs] using hM (ξ, η) ⟨hξ, hη⟩
      have h1 : |G (ξ, η)| ≤ M' := h0.trans (le_max_left _ _)
      simpa using h1.trans (le_mul_of_one_le_right (le_max_right _ _)
        (Real.one_le_exp (mul_nonneg hΛ.le (abs_nonneg _))))
    | succ n ih =>
      intro ξ hξ η hη
      rw [hfixed (ξ, η)]
      have hstep := goursatOp_bielecki_bound c μ₀ (M := M' * (1 / 2 : ℝ) ^ n) hR
        (mul_nonneg (le_max_right _ _) (by positivity)) hG.continuous
        (fun x hx y hy ↦ by dsimp [Λ] at ih; exact (ih x hx y hy).trans_eq (by ring)) hξ hη
      dsimp [Λ] at hstep ⊢
      exact hstep.trans_eq (by ring)
  have hpR : p.1 ∈ Icc (-R) R ∧ p.2 ∈ Icc (-R) R :=
    ⟨abs_le.mp (by linarith [le_max_left |p.1| |p.2|]),
     abs_le.mp (by linarith [le_max_right |p.1| |p.2|])⟩
  have htend : Tendsto (fun n : ℕ ↦ M' * Real.exp (Λ * R) * (1 / 2 : ℝ) ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (M' * Real.exp (Λ * R))
  refine abs_nonpos_iff.mp (ge_of_tendsto htend (Eventually.of_forall fun n ↦ ?_))
  have hexp : Real.exp (Λ * |p.2|) ≤ Real.exp (Λ * R) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (abs_le.mpr hpR.2) hΛ.le)
  calc |G p| ≤ M' * (1 / 2 : ℝ) ^ n * Real.exp (Λ * |p.2|) := hiter n p.1 hpR.1 p.2 hpR.2
    _ ≤ M' * (1 / 2 : ℝ) ^ n * Real.exp (Λ * R) := by gcongr
    _ = M' * Real.exp (Λ * R) * (1 / 2 : ℝ) ^ n := by ring

end Papers.arxiv_2203_16733

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: N. A. Larkin, "Global Regular Solutions for
   the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains",
   arXiv:2203.14739v1, https://arxiv.org/abs/2203.14739. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.ODE.VariableGronwall
public import PaperLib.Analysis.PDE.BoxSteklov
public import TauCeti.Analysis.PDE.Spectrum.Interval

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Auxiliary Analytic and Sobolev Lemmas for the Multi-dimensional Kuramoto–Sivashinsky System

This module formalizes the four auxiliary lemmas of Section 2 of N. A. Larkin, *Global Regular
Solutions for the Multi-dimensional Kuramoto-Sivashinsky Equation posed on Smooth Domains*
(`arXiv:2203.14739v1`), backed by `PaperLib.Analysis.ODE.VariableGronwall` and
`PaperLib.Analysis.PDE.BoxSteklov`:

1. **One-dimensional Steklov inequality** (`steklov_oneDim`, `steklov_intervalDomain`):
   for $L > 0$ and $v \in H^1_0(0, L)$,
   $(\pi^2 / L^2) \|v\|_{L^2}^2 \le \|v_x\|_{L^2}^2$, established both on the 1D coordinate box
   and on `TauCeti.PDE.intervalDomain 0 L`.
2. **Variable-coefficient differential Grönwall inequality**
   (`gronwall_le_mul_exp_add_integral`, `gronwall_le_mul_exp_integral`,
   `gronwall_eq_zero_on_Icc`): proves the repaired variation-of-constants inequality
   with the backward kernel $\exp(\int_s^t a(r)\,dr)$ under the paper's exact hypotheses
   (integrable $a, b$ of arbitrary sign, everywhere differentiable $u$, with no continuity
   assumption on $a, b$ and no a priori absolute continuity assumption on $u$).
   (See `ODE.eq_zero_on_Icc_of_ae_deriv_le_mul` and
   `ODE.exists_hasDerivAt_eq_mul_add_strictly_exceeding_initial_kernel` in
   `PaperLib.Analysis.ODE.VariableGronwall` for the $L^1$ a.e. zero-uniqueness lemma and
   the counterexample refuting the misprinted initial-anchored kernel
   $\exp(\int_{t_0}^s a(r)\,dr)$.)
3. **$H^4 \cap H^1_0 \hookrightarrow C_0$ supremum estimate for $2 \le n \le 7$**
   (`sobolev_h4_sup_bound`, `sobolev_h4_sSup_bound`): on a smooth bounded domain
   $\Omega \subset \mathbb{R}^n$ ($2 \le n \le 7$), extracts a continuous linear embedding
   $T : W^{4,2}(\Omega) \to_L C_0(\mathbb{R}^n)$ extending $v \in W^{4,2}(\Omega)$ a.e. on
   $\Omega$ with $|T v(x)| \le C \|v\|_{W^{4,2}(\Omega)}$ and $\sup_{\Omega} |T v| \le C \|v\|$.
4. **ODE subsolution barrier lemma** (`ode_subsolution_le_initial`,
   `ode_subsolution_lt_initial_of_nonneg`, `ode_subsolution_lt_initial`): if $f$ is continuous and
   nonnegative on $[0, \infty)$, satisfies $f'(t) + (\alpha - k f(t)^m) f(t) \le 0$ on $(0, \infty)$
   with $k > 0$ and $\alpha - k f(0)^m > 0$, then $f(t) \le f(0)$ for all $t \ge 0$, and
   $f(t) < f(0)$ for all $t > 0$ whenever $f(0) > 0$.

## Main declarations

* `Papers.arxiv_2203_14739.steklov_oneDim`, `Papers.arxiv_2203_14739.steklov_intervalDomain`
* `Papers.arxiv_2203_14739.gronwall_le_mul_exp_add_integral`,
  `Papers.arxiv_2203_14739.gronwall_le_mul_exp_integral`,
  `Papers.arxiv_2203_14739.gronwall_eq_zero_on_Icc`,
  `Papers.arxiv_2203_14739.gronwall_initial_kernel_counterexample`
* `Papers.arxiv_2203_14739.sobolev_h4_sup_bound`,
  `Papers.arxiv_2203_14739.sobolev_h4_sSup_bound`
* `Papers.arxiv_2203_14739.ode_subsolution_le_initial`,
  `Papers.arxiv_2203_14739.ode_subsolution_lt_initial_of_nonneg`,
  `Papers.arxiv_2203_14739.ode_subsolution_lt_initial`

## Source correspondence

* Source file: `main.tex` (Section 2).
* : `steklov_oneDim`, `steklov_intervalDomain`.
* : `gronwall_le_mul_exp_add_integral`, `gronwall_le_mul_exp_integral`,
  `gronwall_eq_zero_on_Icc`, `gronwall_initial_kernel_counterexample`.
* Friedman $H^4 \cap H^1_0 \hookrightarrow C_0$ supremum estimate: `sobolev_h4_sup_bound`,
  `sobolev_h4_sSup_bound`.
* : `ode_subsolution_le_initial`, `ode_subsolution_lt_initial_of_nonneg`,
  `ode_subsolution_lt_initial`.

## Formalization notes

* In  (`(2.4)`), the displayed integral kernel prints
  $\exp(\int_{t_0}^s a(r)\,dr)$ instead of the backward kernel $\exp(\int_s^t a(r)\,dr)$.
  The printed formula fails even for $a \equiv 1$, $b(s) = e^{-s}$, $u(t) = \sinh t$ on $[0, 1]$
  (`gronwall_initial_kernel_counterexample`); `gronwall_le_mul_exp_add_integral` proves the
  repaired statement with the backward kernel.
-/

public section

noncomputable section

namespace Papers.arxiv_2203_14739

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace Real Topology ZeroAtInfty

/-! ### 1. One-dimensional Steklov inequality -/

section OneDimSteklov

/-- **One-dimensional Steklov inequality** on the open box `(0, L)`: for `L > 0` and every
`v ∈ H¹₀(0, L)`, `(π² / L²) * ‖v‖_{L²}² ≤ ‖∇v‖_{L²}²`. -/
theorem steklov_oneDim {L : ℝ} (hL : 0 < L)
    (v : TauCeti.W1p0 volume (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ L)) 2) :
    (π ^ 2 / L ^ 2) *
        ‖TauCeti.W1p.value (v : TauCeti.W1p volume
          (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ L)) 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume
        (TauCeti.PDE.openBox (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ L)) 2)‖ ^ 2 := by
  have h := PDE.boxSteklovConst_mul_norm_value_sq_le (n := 1) zero_lt_one
    (l₀ := fun _ : Fin 1 ↦ (0 : ℝ)) (l₁ := fun _ ↦ L) (fun _ ↦ hL) (le_refl _) v
  have hc : PDE.boxSteklovConst (fun _ : Fin 1 ↦ (0 : ℝ)) (fun _ ↦ L) =
      π ^ 2 / L ^ 2 := by
    rw [PDE.boxSteklovConst_def, Fin.sum_univ_one, sub_zero, div_pow]
  rwa [hc] at h

/-- **One-dimensional Steklov inequality** on `TauCeti.PDE.intervalDomain 0 L`: for `L > 0` and
every `v ∈ H¹₀(0, L)`, `(π² / L²) * ‖v‖_{L²}² ≤ ‖∇v‖_{L²}²`. -/
theorem steklov_intervalDomain {L : ℝ} (hL : 0 < L)
    (v : TauCeti.W1p0 volume (TauCeti.PDE.intervalDomain 0 L) 2) :
    (π ^ 2 / L ^ 2) *
        ‖TauCeti.W1p.value (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain 0 L) 2)‖ ^ 2 ≤
      ‖TauCeti.W1p.gradient (v : TauCeti.W1p volume (TauCeti.PDE.intervalDomain 0 L) 2)‖ ^ 2 := by
  have h := (TauCeti.PDE.isGreatest_mul_norm_value_sq_le_energyFormH1_intervalDomain hL).1 v
  rw [TauCeti.PDE.energyFormH1_one_zero_zero_eq_inner, real_inner_self_eq_norm_sq,
    sub_zero, div_pow] at h
  exact h

end OneDimSteklov

/-! ### 2. Variable-coefficient differential Grönwall inequality -/

section VariableGronwall

private lemma mul_exp_integral_bound {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u a b : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁) {t : ℝ} (hmem : t ∈ Icc t₀ t₁)
    (hle : u t * Real.exp (-(∫ s in t₀..t, a s)) ≤
      u t₀ + ∫ s in t₀..t, Real.exp (-(∫ r in t₀..s, a r)) * b s) :
    u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
      ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, a s
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (A t)).le
  have hlhs : Real.exp (A t) * (u t * Real.exp (-A t)) = u t := by
    rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hrhs_int : Real.exp (A t) * ∫ s in t₀..t, Real.exp (-A s) * b s =
      ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have ht_u : t ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hmem
    have hs_u : s ∈ uIcc t₀ t₁ := uIcc_subset_uIcc left_mem_uIcc ht_u hs
    have hsub : A t - A s = ∫ r in s..t, a r :=
      intervalIntegral.integral_interval_sub_left
        (haInt.mono_set (uIcc_subset_uIcc_left ht_u))
        (haInt.mono_set (uIcc_subset_uIcc_left hs_u))
    rw [← mul_assoc, ← Real.exp_add, ← sub_eq_add_neg, hsub]
  rw [hlhs, mul_add, hrhs_int, mul_comm (Real.exp (A t)) (u t₀)] at hmul
  exact hmul

private lemma locally_nonincreasing_imp_le {t₀ t : ℝ} (htt : t₀ ≤ t) {F : ℝ → ℝ}
    (hF_cont : ContinuousOn F (Icc t₀ t))
    (hF_loc : ∀ s ∈ Ico t₀ t, ∃ δ > 0, ∀ y ∈ Ioo s (s + δ), y ≤ t → F y ≤ F s) :
    F t ≤ F t₀ := by
  let S : Set ℝ := {r ∈ Icc t₀ t | F r ≤ F t₀}
  have hS_ne : S.Nonempty := ⟨t₀, left_mem_Icc.mpr htt, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hr ↦ hr.1.2⟩
  have hS_closed : IsClosed S := by
    have hpre : S = (Icc t₀ t) ∩ F ⁻¹' Iic (F t₀) := rfl
    rw [hpre]
    exact hF_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let c : ℝ := sSup S
  have hc_mem : c ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  rcases eq_or_lt_of_le hc_mem.1.2 with hct | hclt
  · rw [← hct]
    exact hc_mem.2
  · exfalso
    obtain ⟨δ, hδ, hloc⟩ := hF_loc c ⟨hc_mem.1.1, hclt⟩
    let y : ℝ := min t (c + δ / 2)
    have hcy : c < y := lt_min hclt (by linarith)
    have hy_oo : y ∈ Ioo c (c + δ) := ⟨hcy, (min_le_right _ _).trans_lt (by linarith)⟩
    have hy_le : y ≤ t := min_le_left _ _
    have hy_mem : y ∈ S := ⟨⟨hc_mem.1.1.trans hcy.le, hy_le⟩, (hloc y hy_oo hy_le).trans hc_mem.2⟩
    exact hcy.not_ge (le_csSup hS_bdd hy_mem)

private lemma gronwall_antitone_aux {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁) (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hud : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, u' t ≤ a t * u t + b t)
    {t : ℝ} (hmem : t ∈ Icc t₀ t₁) :
    u t * Real.exp (-(∫ s in t₀..t, a s)) -
        ∫ s in t₀..t, Real.exp (-(∫ r in t₀..s, a r)) * b s ≤
      u t₀ := by
  let A : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, a s
  have hA_cont : ContinuousOn A (Icc t₀ t₁) := by
    simpa only [A, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' haInt left_mem_uIcc
  have hexp_cont : ContinuousOn (fun r ↦ Real.exp (-A r)) (Icc t₀ t₁) :=
    Real.continuous_exp.comp_continuousOn hA_cont.neg
  let g : ℝ → ℝ := fun r ↦ Real.exp (-A r) * b r
  have hg_int : IntervalIntegrable g volume t₀ t₁ :=
    hbInt.continuousOn_mul (by rwa [uIcc_of_le ht])
  let B : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, g s
  have hB_cont : ContinuousOn B (Icc t₀ t₁) := by
    simpa only [B, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hg_int left_mem_uIcc
  let G : ℝ → ℝ := fun r ↦ u r * Real.exp (-A r) - B r
  have hu_cont : ContinuousOn u (Icc t₀ t₁) :=
    fun r hr ↦ (hud r hr).continuousAt.continuousWithinAt
  have hG_cont : ContinuousOn G (Icc t₀ t₁) := (hu_cont.mul hexp_cont).sub hB_cont
  have hGt₀ : G t₀ = u t₀ := by
    simp [G, A, B]
  rw [← hGt₀]
  rcases eq_or_lt_of_le hmem.1 with rfl | hlt
  · exact le_rfl
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hu_cont.abs).bddAbove
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn hA_cont.abs).bddAbove
  let M₁ : ℝ := max 1 M₀
  let R : ℝ := max 0 R₀
  have hM₁_ge : 1 ≤ M₁ := le_max_left _ _
  have hR_nn : 0 ≤ R := le_max_left _ _
  have hu_bd : ∀ r ∈ Icc t₀ t₁, |u r| ≤ M₁ := fun r hr ↦
    (hM₀ ⟨r, hr, rfl⟩).trans (le_max_right _ _)
  have hA_bd : ∀ r ∈ Icc t₀ t₁, |A r| ≤ R := fun r hr ↦
    (hR₀ ⟨r, hr, rfl⟩).trans (le_max_right _ _)
  have hexpR_ge : 1 ≤ Real.exp R := Real.one_le_exp hR_nn
  let C : ℝ := M₁ * Real.exp R
  have hC_ge : 1 ≤ C := one_le_mul_of_one_le_of_one_le hM₁_ge hexpR_ge
  have hC_nn : 0 ≤ C := zero_le_one.trans hC_ge
  have hexp_bd : ∀ r ∈ Icc t₀ t₁, Real.exp (-A r) ≤ Real.exp R := fun r hr ↦
    Real.exp_le_exp.mpr ((neg_le_abs (A r)).trans (hA_bd r hr))
  have hexp_lip : ∀ s ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁,
      |Real.exp (-A y) - Real.exp (-A s)| ≤ Real.exp R * |A y - A s| := by
    intro s hs y hy
    have hmv := (convex_Iic R).norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp)
      (f' := Real.exp) (fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr hx)
      ((neg_le_abs (A s)).trans (hA_bd s hs))
      ((neg_le_abs (A y)).trans (hA_bd y hy))
    simpa only [Real.norm_eq_abs, neg_sub_neg, abs_sub_comm (A s) (A y)] using hmv
  have hG_diff : ∀ s ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁, s ≤ y →
      G y - G s ≤ C * |u y - u s| + ∫ r in s..y, C * (|a r| + |b r|) := by
    intro s hs y hy hsy
    have hs_u : s ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hs
    have hy_u : y ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ hy
    have ha_sy : IntervalIntegrable a volume s y :=
      haInt.mono_set (uIcc_subset_uIcc hs_u hy_u)
    have hg_sy : IntervalIntegrable g volume s y :=
      hg_int.mono_set (uIcc_subset_uIcc hs_u hy_u)
    have hb_sy : IntervalIntegrable b volume s y :=
      hbInt.mono_set (uIcc_subset_uIcc hs_u hy_u)
    have hA_sub : A y - A s = ∫ r in s..y, a r :=
      intervalIntegral.integral_interval_sub_left
        (haInt.mono_set (uIcc_subset_uIcc_left hy_u))
        (haInt.mono_set (uIcc_subset_uIcc_left hs_u))
    have hB_sub : B y - B s = ∫ r in s..y, g r :=
      intervalIntegral.integral_interval_sub_left
        (hg_int.mono_set (uIcc_subset_uIcc_left hy_u))
        (hg_int.mono_set (uIcc_subset_uIcc_left hs_u))
    have hterm1 : (u y - u s) * Real.exp (-A y) ≤ C * |u y - u s| := by
      have h1 : (u y - u s) * Real.exp (-A y) ≤ |u y - u s| * Real.exp (-A y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) (Real.exp_pos _).le
      have h2 : Real.exp (-A y) ≤ C :=
        (hexp_bd y hy).trans (le_mul_of_one_le_left (Real.exp_pos _).le hM₁_ge)
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (abs_nonneg _)).trans (by rw [mul_comm]))
    have hterm2 : u s * (Real.exp (-A y) - Real.exp (-A s)) ≤ C * ∫ r in s..y, |a r| := by
      have h1 : u s * (Real.exp (-A y) - Real.exp (-A s)) ≤
          |u s| * |Real.exp (-A y) - Real.exp (-A s)| :=
        (le_abs_self _).trans (by rw [abs_mul])
      have h2 : |u s| * |Real.exp (-A y) - Real.exp (-A s)| ≤ M₁ * (Real.exp R * |A y - A s|) :=
        mul_le_mul (hu_bd s hs) (hexp_lip s hs y hy) (abs_nonneg _) (zero_le_one.trans hM₁_ge)
      have h3 : |A y - A s| ≤ ∫ r in s..y, |a r| := by
        rw [hA_sub]
        exact intervalIntegral.abs_integral_le_integral_abs hsy
      calc u s * (Real.exp (-A y) - Real.exp (-A s))
          ≤ M₁ * (Real.exp R * |A y - A s|) := h1.trans h2
        _ = C * |A y - A s| := by simp [C, mul_assoc]
        _ ≤ C * ∫ r in s..y, |a r| := mul_le_mul_of_nonneg_left h3 hC_nn
    have hterm3 : -(B y - B s) ≤ C * ∫ r in s..y, |b r| := by
      have h1 : -(B y - B s) ≤ |B y - B s| := neg_le_abs _
      have h2 : |B y - B s| ≤ ∫ r in s..y, |g r| := by
        rw [hB_sub]
        exact intervalIntegral.abs_integral_le_integral_abs hsy
      have h3 : ∫ r in s..y, |g r| ≤ ∫ r in s..y, Real.exp R * |b r| := by
        refine intervalIntegral.integral_mono_on hsy hg_sy.abs (hb_sy.abs.const_mul _) ?_
        intro r hr
        have hr_cc : r ∈ Icc t₀ t₁ := ⟨hs.1.trans hr.1, hr.2.trans hy.2⟩
        dsimp only [g]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_right (hexp_bd r hr_cc) (abs_nonneg _)
      have h4 : (∫ r in s..y, Real.exp R * |b r|) ≤ C * ∫ r in s..y, |b r| := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (Real.exp_pos _).le hM₁_ge)
          (intervalIntegral.integral_nonneg hsy fun _ _ ↦ abs_nonneg _)
      exact h1.trans (h2.trans (h3.trans h4))
    have hsplit : G y - G s = (u y - u s) * Real.exp (-A y) +
        u s * (Real.exp (-A y) - Real.exp (-A s)) - (B y - B s) := by
      dsimp only [G]; ring
    have hint_comb : C * (∫ r in s..y, |a r|) + C * (∫ r in s..y, |b r|) =
        ∫ r in s..y, C * (|a r| + |b r|) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (ha_sy.abs.const_mul C) (hb_sy.abs.const_mul C)]
      refine intervalIntegral.integral_congr fun r _ ↦ by ring
    linarith
  have hab_int : Integrable ((Icc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|))) volume := by
    have h1 : IntervalIntegrable (fun r ↦ C * (|a r| + |b r|)) volume t₀ t :=
      ((haInt.abs.add hbInt.abs).const_mul C).mono_set
        (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hmem))
    have h2 : IntegrableOn (fun r ↦ C * (|a r| + |b r|)) (Icc t₀ t) volume :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mp h1
    exact h2.integrable_indicator measurableSet_Icc
  let N : Set ℝ := {s ∈ Ico t₀ t | ¬ (HasDerivAt A (a s) s ∧ HasDerivAt B (g s) s)}
  have hN_vol : volume N = 0 := by
    have hN_ae : ∀ᵐ s, s ∉ N := by
      filter_upwards [haInt.ae_hasDerivAt_integral, hg_int.ae_hasDerivAt_integral]
        with s hsA hsB hsN
      have hs_cc : s ∈ uIcc t₀ t₁ := uIcc_of_le ht ▸ ⟨hsN.1.1, hsN.1.2.le.trans hmem.2⟩
      exact hsN.2 ⟨hsA hs_cc t₀ left_mem_uIcc, hsB hs_cc t₀ left_mem_uIcc⟩
    have hN_eq : {s | ¬ s ∉ N} = N := by ext s; simp
    rw [← hN_eq]
    exact ae_iff.mp hN_ae
  let N_part : ℕ → Set ℝ := fun m ↦ {s ∈ N | C * (|u' s| + 1) ≤ (m + 1 : ℝ)}
  have hN_sub : ∀ m, N_part m ⊆ N := fun m _ hs ↦ hs.1
  have hN_cover : ∀ s ∈ N, ∃ m : ℕ, s ∈ N_part m := by
    intro s hs
    obtain ⟨m, hm⟩ := exists_nat_ge (C * (|u' s| + 1))
    exact ⟨m, hs, hm.trans (by exact_mod_cast Nat.le_succ m)⟩
  suffices hε_bound : ∀ ε : ℝ, 0 < ε → G t ≤ G t₀ + ε * (t - t₀ + 2) by
    by_contra! hgt
    let d : ℝ := G t - G t₀
    have hd : 0 < d := sub_pos.mpr hgt
    let ε : ℝ := d / (2 * (t - t₀ + 2))
    have hpos_den : 0 < t - t₀ + 2 := by linarith
    have hε : 0 < ε := div_pos hd (by positivity)
    have h1 := hε_bound ε hε
    have h2 : ε * (t - t₀ + 2) = d / 2 := by
      dsimp only [ε]; field_simp
    linarith
  intro ε hε
  have htend :=
    hab_int.tendsto_setIntegral_nhds_zero (l := Filter.comap volume (𝓝 0)) tendsto_comap
  rw [Metric.tendsto_nhds] at htend
  have hmem_comap : ∀ᶠ S : Set ℝ in Filter.comap volume (𝓝 0),
      dist (∫ x in S, (Icc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x) 0 < ε :=
    htend ε hε
  obtain ⟨V, hV_nhds, hV_imp⟩ := Filter.mem_comap.mp hmem_comap
  obtain ⟨η, hη_pos, hη_sub⟩ := ENNReal.nhds_zero_basis.mem_iff.mp hV_nhds
  let η₁ : ℝ≥0∞ := min η 1
  have hη₁_pos : 0 < η₁ := lt_min hη_pos one_pos
  have hη₁_lt_top : η₁ < ⊤ := (min_le_right η 1).trans_lt ENNReal.one_lt_top
  let δ₀ : ℝ := min ε (η₁.toReal / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min hε (half_pos (ENNReal.toReal_pos hη₁_pos.ne' hη₁_lt_top.ne))
  have hδ₀_le_ε : δ₀ ≤ ε := min_le_left _ _
  have hδ₀_lt_η : ENNReal.ofReal δ₀ < η := by
    have hη_pos_real : 0 < η₁.toReal := ENNReal.toReal_pos hη₁_pos.ne' hη₁_lt_top.ne
    have h1 : δ₀ < η₁.toReal := (min_le_right _ _).trans_lt (half_lt_self hη_pos_real)
    have h2 : ENNReal.ofReal δ₀ < ENNReal.ofReal η₁.toReal :=
      (ENNReal.ofReal_lt_ofReal_iff hη_pos_real).mpr h1
    rw [ENNReal.ofReal_toReal hη₁_lt_top.ne] at h2
    exact h2.trans_le (min_le_left _ _)
  have hcover_exists : ∀ m : ℕ, ∃ U_m : Set ℝ, N_part m ⊆ U_m ∧ IsOpen U_m ∧
      volume U_m < ENNReal.ofReal (δ₀ / ((m + 1 : ℝ) * 2 ^ (m + 1))) := by
    intro m
    have hvol0 : volume (N_part m) = 0 := measure_mono_null (hN_sub m) hN_vol
    have hpos : 0 < ENNReal.ofReal (δ₀ / ((m + 1 : ℝ) * 2 ^ (m + 1))) :=
      ENNReal.ofReal_pos.mpr (by positivity)
    exact (N_part m).exists_isOpen_lt_of_lt _ (hvol0 ▸ hpos)
  choose U hU_sub hU_open hU_vol using hcover_exists
  let U_all : Set ℝ := ⋃ m : ℕ, U m
  have hU_all_open : IsOpen U_all := isOpen_iUnion hU_open
  have hU_vol_lt_top : ∀ m : ℕ, volume (U m) < ⊤ :=
    fun m ↦ (hU_vol m).trans ENNReal.ofReal_lt_top
  have hU_real_bd : ∀ m : ℕ, (m + 1 : ℝ) * volume.real (U m) ≤ δ₀ * (1 / 2 : ℝ) ^ (m + 1) := by
    intro m
    have h1 : volume.real (U m) < δ₀ / ((m + 1 : ℝ) * 2 ^ (m + 1)) :=
      ENNReal.toReal_lt_of_lt_ofReal (hU_vol m)
    have hm1 : (0 : ℝ) < m + 1 := by positivity
    calc (m + 1 : ℝ) * volume.real (U m)
        ≤ (m + 1 : ℝ) * (δ₀ / ((m + 1 : ℝ) * 2 ^ (m + 1))) :=
          mul_le_mul_of_nonneg_left h1.le hm1.le
      _ = δ₀ * (1 / 2 : ℝ) ^ (m + 1) := by
          have hm1_ne : (m + 1 : ℝ) ≠ 0 := hm1.ne'
          field_simp [hm1_ne]
          simp [one_div, inv_pow]
  have hgeom_summable : Summable (fun m : ℕ ↦ δ₀ * (1 / 2 : ℝ) ^ (m + 1)) := by
    have hs : Summable (fun m : ℕ ↦ (1 / 2 : ℝ) ^ m) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ, mul_assoc] using (hs.mul_right (1 / 2 : ℝ)).mul_left δ₀
  have hgeom_tsum : (∑' m : ℕ, δ₀ * (1 / 2 : ℝ) ^ (m + 1)) = δ₀ := by
    have h1 : (∑' m : ℕ, (1 / 2 : ℝ) ^ m) = 2 := by
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num
    have h2 : (∑' m : ℕ, δ₀ * (1 / 2 : ℝ) ^ (m + 1)) =
        δ₀ * ((1 / 2 : ℝ) * ∑' m : ℕ, (1 / 2 : ℝ) ^ m) := by
      simp_rw [pow_succ, mul_comm ((1 / 2 : ℝ) ^ _) (1 / 2 : ℝ), ← mul_assoc, tsum_mul_left]
    rw [h2, h1]
    norm_num
  have hU_all_vol : volume U_all < η := by
    have h1 : volume U_all ≤ ∑' m : ℕ, volume (U m) := measure_iUnion_le U
    have h2 : (∑' m : ℕ, volume (U m)) ≤
        ∑' m : ℕ, ENNReal.ofReal (δ₀ * (1 / 2 : ℝ) ^ (m + 1)) := by
      refine _root_.tsum_le_tsum fun m ↦ ?_
      have hle : δ₀ / ((m + 1 : ℝ) * 2 ^ (m + 1)) ≤ δ₀ * (1 / 2 : ℝ) ^ (m + 1) := by
        have hm1 : (1 : ℝ) ≤ m + 1 := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)
        rw [div_eq_mul_inv, mul_inv, ← mul_assoc]
        have hinv : ((m + 1 : ℝ)⁻¹) ≤ 1 := inv_le_one_of_one_le₀ hm1
        calc δ₀ * (m + 1 : ℝ)⁻¹ * (2 ^ (m + 1))⁻¹
            ≤ δ₀ * 1 * (2 ^ (m + 1))⁻¹ := by
              gcongr
          _ = δ₀ * (1 / 2 : ℝ) ^ (m + 1) := by simp [one_div, inv_pow]
      exact (hU_vol m).le.trans (ENNReal.ofReal_le_ofReal hle)
    have h3 : (∑' m : ℕ, ENNReal.ofReal (δ₀ * (1 / 2 : ℝ) ^ (m + 1))) = ENNReal.ofReal δ₀ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ by positivity) hgeom_summable, hgeom_tsum]
    exact (h1.trans (h2.trans h3.le)).trans_lt hδ₀_lt_η
  have hW_int_lt_ε :
      ∫ x in U_all, (Icc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x < ε := by
    have hdist :
        dist (∫ x in U_all, (Icc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x) 0 < ε :=
      hV_imp (hη_sub hU_all_vol)
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  let φ : ℕ → ℝ → ℝ := fun m r ↦ (m + 1 : ℝ) * volume.real (U m ∩ Ioo t₀ r)
  have hφ_summable_bd : Summable (fun m : ℕ ↦ (m + 1 : ℝ) * volume.real (U m)) :=
    Summable.of_nonneg_of_le (fun m ↦ mul_nonneg (by positivity) measureReal_nonneg)
      hU_real_bd hgeom_summable
  have hφ_bd : ∀ m r, ‖φ m r‖ ≤ (m + 1 : ℝ) * volume.real (U m) := fun m r ↦ by
    dsimp only [φ]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) measureReal_nonneg)]
    exact mul_le_mul_of_nonneg_left
      (measureReal_mono inter_subset_left (hU_vol_lt_top m).ne) (by positivity)
  have hφ_cont : ∀ m, Continuous (φ m) := fun m ↦ by
    refine Continuous.const_mul ?_ (m + 1 : ℝ)
    refine Metric.continuous_iff.mpr fun r₁ ε' hε' ↦ ⟨ε', hε', fun r₂ hr₂ ↦ ?_⟩
    rw [Real.dist_eq] at hr₂ ⊢
    have hdiff_le : ∀ x y : ℝ, x ≤ y →
        volume.real (U m ∩ Ioo t₀ y) - volume.real (U m ∩ Ioo t₀ x) ≤ y - x := by
      intro x y hxy
      have hsub : U m ∩ Ioo t₀ x ⊆ U m ∩ Ioo t₀ y :=
        inter_subset_inter_right _ (Ioo_subset_Ioo_right hxy)
      have hsdiff : (U m ∩ Ioo t₀ y) \ (U m ∩ Ioo t₀ x) ⊆ Ico x y := by
        intro z ⟨hz1, hz2⟩
        have hz_not : ¬ (t₀ < z ∧ z < x) := fun hzx ↦ hz2 ⟨hz1.1, hzx⟩
        have hzx : x ≤ z := by
          by_contra! hlt_x
          exact hz_not ⟨hz1.2.1, hlt_x⟩
        exact ⟨hzx, hz1.2.2⟩
      have hfin : volume (U m ∩ Ioo t₀ x) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne
      have hfin_y : volume (U m ∩ Ioo t₀ y) ≠ ⊤ :=
        ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne
      have hmeas_x : MeasurableSet (U m ∩ Ioo t₀ x) :=
        (hU_open m).measurableSet.inter measurableSet_Ioo
      have hsub_eq : volume.real (U m ∩ Ioo t₀ y) - volume.real (U m ∩ Ioo t₀ x) =
          volume.real ((U m ∩ Ioo t₀ y) \ (U m ∩ Ioo t₀ x)) := by
        rw [Measure.real, Measure.real, Measure.real,
          measure_sdiff hsub hmeas_x.nullMeasurableSet hfin,
          ENNReal.toReal_sub_of_le (measure_mono hsub) hfin_y]
      rw [hsub_eq]
      calc volume.real ((U m ∩ Ioo t₀ y) \ (U m ∩ Ioo t₀ x))
          ≤ volume.real (Ico x y) := measureReal_mono hsdiff (by simp [Real.volume_Ico])
        _ = y - x := by
            rw [Measure.real, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hxy)]
    rcases le_total r₁ r₂ with h12 | h21
    · have h0 : 0 ≤ volume.real (U m ∩ Ioo t₀ r₂) - volume.real (U m ∩ Ioo t₀ r₁) :=
        sub_nonneg.mpr (measureReal_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right h12))
          ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne)
      rw [abs_of_nonneg h0]
      rw [abs_of_nonneg (sub_nonneg.mpr h12)] at hr₂
      exact (hdiff_le r₁ r₂ h12).trans_lt hr₂
    · have h0 : 0 ≤ volume.real (U m ∩ Ioo t₀ r₁) - volume.real (U m ∩ Ioo t₀ r₂) :=
        sub_nonneg.mpr (measureReal_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right h21))
          ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne)
      rw [abs_sub_comm, abs_of_nonneg h0]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h21)] at hr₂
      exact (hdiff_le r₂ r₁ h21).trans_lt hr₂
  let Φ : ℝ → ℝ := fun r ↦ ∑' m : ℕ, φ m r
  have hΦ_cont : Continuous Φ := continuous_tsum hφ_cont hφ_summable_bd hφ_bd
  have hΦ_summable : ∀ r, Summable (fun m ↦ φ m r) := fun r ↦
    Summable.of_norm_bounded hφ_summable_bd fun m ↦ hφ_bd m r
  have hΦ_mono : Monotone Φ := fun r₁ r₂ hr ↦
    (hΦ_summable r₁).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
      (measureReal_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right hr))
        ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne)
      (by positivity)) (hΦ_summable r₂)
  have hΦ_t₀ : Φ t₀ = 0 := by simp [Φ, φ]
  have hΦ_t_le : Φ t ≤ ε := by
    calc Φ t ≤ ∑' m : ℕ, (m + 1 : ℝ) * volume.real (U m) :=
          (hΦ_summable t).tsum_le_tsum (fun m ↦ mul_le_mul_of_nonneg_left
            (measureReal_mono inter_subset_left (hU_vol_lt_top m).ne) (by positivity))
            hφ_summable_bd
      _ ≤ ∑' m : ℕ, δ₀ * (1 / 2 : ℝ) ^ (m + 1) :=
          hφ_summable_bd.tsum_le_tsum hU_real_bd hgeom_summable
      _ = δ₀ := hgeom_tsum
      _ ≤ ε := hδ₀_le_ε
  let w : ℝ → ℝ := U_all.indicator (fun s ↦ C * (|a s| + |b s|))
  have hw_int : IntervalIntegrable w volume t₀ t₁ := by
    have hab_int' : IntervalIntegrable (fun s ↦ C * (|a s| + |b s|)) volume t₀ t₁ :=
      (haInt.abs.add hbInt.abs).const_mul C
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hab_int' ⊢
    exact hab_int'.indicator hU_all_open.measurableSet
  let W : ℝ → ℝ := fun r ↦ ∫ s in t₀..r, w s
  have hW_cont : ContinuousOn W (Icc t₀ t₁) := by
    simpa only [W, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hw_int left_mem_uIcc
  have hW_t₀ : W t₀ = 0 := by simp [W]
  have hW_mono : ∀ r₁ ∈ Icc t₀ t₁, ∀ r₂ ∈ Icc t₀ t₁, r₁ ≤ r₂ → W r₁ ≤ W r₂ := by
    intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hsub : W r₂ - W r₁ = ∫ s in r₁..r₂, w s :=
      intervalIntegral.integral_interval_sub_left
        (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hr₂)))
        (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hr₁)))
    have hnn : 0 ≤ ∫ s in r₁..r₂, w s := intervalIntegral.integral_nonneg hr₁₂ fun s _ ↦ by
      dsimp only [w]
      exact Set.indicator_nonneg
        (fun _ _ ↦ mul_nonneg hC_nn (add_nonneg (abs_nonneg _) (abs_nonneg _))) s
    linarith
  have hW_t_le : W t ≤ ε := by
    have h1 : W t = ∫ x in Ioc t₀ t, w x := intervalIntegral.integral_of_le hlt.le
    have h2 : (∫ x in Ioc t₀ t, w x) =
        ∫ x in U_all, (Ioc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x := by
      rw [← integral_indicator hU_all_open.measurableSet, ← integral_indicator measurableSet_Ioc]
      congr 1; ext x
      simp only [w, Set.indicator_indicator, inter_comm]
    have h3 : ∫ x in U_all, (Ioc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x ≤
        ∫ x in U_all, (Icc t₀ t).indicator (fun r ↦ C * (|a r| + |b r|)) x := by
      refine integral_mono ?_ hab_int.integrableOn fun x ↦ ?_
      · have hint_oc : IntegrableOn (fun r ↦ C * (|a r| + |b r|)) (Ioc t₀ t) volume :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hlt.le).mp
            (((haInt.abs.add hbInt.abs).const_mul C).mono_set
              (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hmem)))
        exact (hint_oc.integrable_indicator measurableSet_Ioc).integrableOn
      · exact Set.indicator_le_indicator_of_subset Ioc_subset_Icc_self
          (fun _ ↦ mul_nonneg hC_nn (add_nonneg (abs_nonneg _) (abs_nonneg _))) x
    linarith [h1, h2, h3, hW_int_lt_ε]
  let F : ℝ → ℝ := fun r ↦ G r - ε * (r - t₀) - Φ r - W r
  have hF_cont : ContinuousOn F (Icc t₀ t) :=
    (((hG_cont.mono (Icc_subset_Icc_right hmem.2)).sub
      ((continuous_const.mul (continuous_id.sub continuous_const)).continuousOn)).sub
      hΦ_cont.continuousOn).sub (hW_cont.mono (Icc_subset_Icc_right hmem.2))
  have hF_loc : ∀ s ∈ Ico t₀ t, ∃ δ > 0, ∀ y ∈ Ioo s (s + δ), y ≤ t → F y ≤ F s := by
    intro s hs
    have hs_cc : s ∈ Icc t₀ t₁ := ⟨hs.1, hs.2.le.trans hmem.2⟩
    by_cases hsN : s ∈ N
    · obtain ⟨m, hsm⟩ := hN_cover s hsN
      have hsU : s ∈ U m := hU_sub m hsm
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp (hU_open m) s hsU
      have hderiv := (hud s hs_cc).isLittleO
      have hlin := hderiv.bound (show (0 : ℝ) < 1 by norm_num)
      rw [Metric.eventually_nhds_iff] at hlin
      obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := hlin
      refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun y hy hyt ↦ ?_⟩
      have hy_cc : y ∈ Icc t₀ t₁ := ⟨hs.1.trans hy.1.le, hyt.trans hmem.2⟩
      have hy_ball1 : y ∈ Metric.ball s δ₁ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2, min_le_left δ₁ δ₂]
      have hy_ball2 : dist y s < δ₂ := by
        rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2, min_le_right δ₁ δ₂]
      have hy_u : |u y - u s| ≤ (|u' s| + 1) * (y - s) := by
        have hb := hδ₂_sub hy_ball2
        rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, one_mul,
          abs_of_pos (sub_pos.mpr hy.1)] at hb
        have htri : |u y - u s| ≤ |u y - u s - (y - s) * u' s| + |(y - s) * u' s| := by
          have := abs_add_le (u y - u s - (y - s) * u' s) ((y - s) * u' s)
          simpa [sub_add_cancel] using this
        rw [abs_mul, abs_of_pos (sub_pos.mpr hy.1)] at htri
        linarith
      have hG_step : G y - G s ≤ (m + 1 : ℝ) * (y - s) + ∫ r in s..y, C * (|a r| + |b r|) := by
        have hgd := hG_diff s hs_cc y hy_cc hy.1.le
        have hm_bd : C * |u y - u s| ≤ (m + 1 : ℝ) * (y - s) := by
          calc C * |u y - u s| ≤ C * ((|u' s| + 1) * (y - s)) :=
                mul_le_mul_of_nonneg_left hy_u hC_nn
            _ = (C * (|u' s| + 1)) * (y - s) := by ring
            _ ≤ (m + 1 : ℝ) * (y - s) :=
                mul_le_mul_of_nonneg_right hsm.2 (sub_pos.mpr hy.1).le
        linarith
      have hsub_Um : Ioo s y ⊆ U m := fun z hz ↦ hδ₁_sub (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hz.1)]
        linarith [hz.2, hy.2, min_le_left δ₁ δ₂])
      have hΦ_step : (m + 1 : ℝ) * (y - s) ≤ Φ y - Φ s := by
        have hterm_le : (m + 1 : ℝ) * (y - s) ≤ φ m y - φ m s := by
          have hdisj : Disjoint (U m ∩ Ioo t₀ s) (Ioo s y) :=
            Set.disjoint_left.mpr fun z hz1 hz2 ↦ hz1.2.2.not_ge hz2.1.le
          have hunion : U m ∩ Ioo t₀ s ∪ Ioo s y ⊆ U m ∩ Ioo t₀ y := by
            rintro z (⟨hzU, hzt₀, hzs⟩ | ⟨hzs, hzy⟩)
            · exact ⟨hzU, hzt₀, hzs.trans hy.1⟩
            · exact ⟨hsub_Um ⟨hzs, hzy⟩, hs.1.trans_lt hzs, hzy⟩
          have hfin_s : volume (U m ∩ Ioo t₀ s) ≠ ⊤ :=
            ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne
          have hfin_u : volume (U m ∩ Ioo t₀ y) ≠ ⊤ :=
            ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top m)).ne
          have hfin_oo : volume (Ioo s y) ≠ ⊤ := by
            simp [Real.volume_Ioo]
          have hadd : volume.real (U m ∩ Ioo t₀ s) + volume.real (Ioo s y) ≤
              volume.real (U m ∩ Ioo t₀ y) := by
            rw [Measure.real, Measure.real, ← ENNReal.toReal_add hfin_s hfin_oo,
              ← measure_union hdisj measurableSet_Ioo]
            exact measureReal_mono hunion hfin_u
          have hvol_oo : volume.real (Ioo s y) = y - s := by
            rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_pos.mpr hy.1).le]
          dsimp only [φ]
          linarith [mul_le_mul_of_nonneg_left (by linarith : y - s ≤ volume.real (U m ∩ Ioo t₀ y) -
            volume.real (U m ∩ Ioo t₀ s)) (show (0 : ℝ) ≤ m + 1 by positivity)]
        have hdiff_tsum : Φ y - Φ s = ∑' k : ℕ, (φ k y - φ k s) :=
          ((hΦ_summable y).tsum_sub (hΦ_summable s)).symm
        have hnn_term : ∀ k : ℕ, 0 ≤ φ k y - φ k s := fun k ↦ by
          dsimp only [φ]
          have hfin : volume (U k ∩ Ioo t₀ y) ≠ ⊤ :=
            ((measure_mono inter_subset_left).trans_lt (hU_vol_lt_top k)).ne
          exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left
            (measureReal_mono (inter_subset_inter_right _ (Ioo_subset_Ioo_right hy.1.le)) hfin)
            (by positivity))
        rw [hdiff_tsum]
        exact hterm_le.trans (((hΦ_summable y).sub (hΦ_summable s)).le_tsum m fun k _ ↦ hnn_term k)
      have hW_step : W y - W s = ∫ r in s..y, C * (|a r| + |b r|) := by
        have hsub : W y - W s = ∫ r in s..y, w r :=
          intervalIntegral.integral_interval_sub_left
            (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hy_cc)))
            (hw_int.mono_set (uIcc_subset_uIcc_left (uIcc_of_le ht ▸ hs_cc)))
        rw [hsub]
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [Measure.ae_ne volume y] with r hry hmem_r
        rw [uIoc_of_le hy.1.le] at hmem_r
        have hr_oo : r ∈ Ioo s y := ⟨hmem_r.1, lt_of_le_of_ne hmem_r.2 hry⟩
        have hr_U : r ∈ U_all := Set.mem_iUnion.mpr ⟨m, hsub_Um hr_oo⟩
        exact Set.indicator_of_mem hr_U _
      dsimp only [F]
      have heps_step : 0 ≤ ε * (y - t₀) - ε * (s - t₀) := by nlinarith [hy.1]
      linarith
    · have hs_derivs : HasDerivAt A (a s) s ∧ HasDerivAt B (g s) s := by
        by_contra hnot
        exact hsN ⟨hs, hnot⟩
      let H : ℝ → ℝ := fun r ↦ G r - ε * (r - t₀)
      let dH : ℝ := (u' s - a s * u s - b s) * Real.exp (-A s) - ε
      have hH_deriv : HasDerivAt H dH s := by
        have hG_deriv : HasDerivAt G ((u' s - a s * u s - b s) * Real.exp (-A s)) s :=
          ((((hud s hs_cc).mul hs_derivs.1.neg.exp).sub hs_derivs.2).congr_deriv
            (by dsimp [g]; ring))
        have hlin_deriv : HasDerivAt (fun r ↦ ε * (r - t₀)) ε s := by
          simpa using ((hasDerivAt_id s).sub_const t₀).const_mul ε
        exact hG_deriv.sub hlin_deriv
      have hdH_neg : dH < 0 := by
        have h1 : u' s - a s * u s - b s ≤ 0 := by linarith [hineq s hs_cc]
        have h2 : (u' s - a s * u s - b s) * Real.exp (-A s) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg h1 (Real.exp_pos _).le
        linarith
      have hslope := (hasDerivAt_iff_tendsto_slope.mp hH_deriv).mono_left (nhdsGT_le_nhdsNE s)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
        Metric.mem_nhdsWithin_iff.mp (hslope (Iio_mem_nhds hdH_neg))
      refine ⟨δ, hδ_pos, fun y hy hyt ↦ ?_⟩
      have hy_ball : y ∈ Metric.ball s δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy.1)]
        linarith [hy.2]
      have hsl : slope H s y < 0 := hδ_sub ⟨hy_ball, hy.1⟩
      rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hy.1), zero_mul] at hsl
      have hy_cc : y ∈ Icc t₀ t₁ := ⟨hs.1.trans hy.1.le, hyt.trans hmem.2⟩
      have hΦ_le : Φ s ≤ Φ y := hΦ_mono hy.1.le
      have hW_le : W s ≤ W y := hW_mono s hs_cc y hy_cc hy.1.le
      dsimp only [F]
      change H y - Φ y - W y ≤ H s - Φ s - W s
      linarith
  have hFt := locally_nonincreasing_imp_le hlt.le hF_cont hF_loc
  have hFt₀ : F t₀ = G t₀ := by simp [F, hΦ_t₀, hW_t₀]
  rw [hFt₀] at hFt
  dsimp only [F] at hFt
  calc G t = (G t - ε * (t - t₀) - Φ t - W t) + ε * (t - t₀) + Φ t + W t := by ring
    _ ≤ G t₀ + ε * (t - t₀) + ε + ε := by linarith [hFt, hΦ_t_le, hW_t_le]
    _ = G t₀ + ε * (t - t₀ + 2) := by ring

/-- **Repaired variable-coefficient differential Grönwall inequality**:
if `a` and `b` are interval integrable on `[t₀, t₁]` (with no continuity assumption and `a` of any
sign), `u` is everywhere differentiable on `[t₀, t₁]` with `HasDerivAt u (u' t) t`, and
`u' t ≤ a t * u t + b t` for all `t ∈ [t₀, t₁]`, then for all `t ∈ [t₀, t₁]`,
`u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) + ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s`. -/
theorem gronwall_le_mul_exp_add_integral
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a b : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hbInt : IntervalIntegrable b volume t₀ t₁)
    (hud : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, u' t ≤ a t * u t + b t) :
    ∀ t ∈ Icc t₀ t₁,
      u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) +
        ∫ s in t₀..t, Real.exp (∫ r in s..t, a r) * b s := by
  intro t hmem
  exact mul_exp_integral_bound (t := t) ht haInt hmem
    (sub_le_iff_le_add.mp (gronwall_antitone_aux ht haInt hbInt hud hineq hmem))

/-- **Homogeneous variable-coefficient differential Grönwall inequality**:
if `a` is interval integrable on `[t₀, t₁]` and `u' t ≤ a t * u t` on `[t₀, t₁]`, then
`u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s)` for all `t ∈ [t₀, t₁]`. -/
theorem gronwall_le_mul_exp_integral
    {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {u u' a : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hud : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, u' t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t ≤ u t₀ * Real.exp (∫ s in t₀..t, a s) := fun t hmem ↦ by
  simpa only [mul_zero, intervalIntegral.integral_zero, add_zero] using
    gronwall_le_mul_exp_add_integral (b := fun _ ↦ 0) ht haInt intervalIntegrable_const hud
      (fun s hs ↦ by simpa only [add_zero] using hineq s hs) t hmem

/-- **Zero-uniqueness from the everywhere-differentiable variable-coefficient Grönwall bound**:
if `u` is nonnegative on `[t₀, t₁]`, `u t₀ = 0`, and `u' t ≤ a t * u t` on `[t₀, t₁]` with
`IntervalIntegrable a volume t₀ t₁`, then `u t = 0` for all `t ∈ [t₀, t₁]`. -/
theorem gronwall_eq_zero_on_Icc
    {t₀ t₁ : ℝ} {u u' a : ℝ → ℝ}
    (haInt : IntervalIntegrable a volume t₀ t₁)
    (hu₀ : u t₀ = 0)
    (hunn : ∀ t ∈ Icc t₀ t₁, 0 ≤ u t)
    (hud : ∀ t ∈ Icc t₀ t₁, HasDerivAt u (u' t) t)
    (hineq : ∀ t ∈ Icc t₀ t₁, u' t ≤ a t * u t) :
    ∀ t ∈ Icc t₀ t₁, u t = 0 := fun t hmem ↦ by
  have hle := gronwall_le_mul_exp_integral (hmem.1.trans hmem.2) haInt hud hineq t hmem
  rw [hu₀, zero_mul] at hle
  exact le_antisymm hle (hunn t hmem)

/-- **Counterexample refuting the misprinted initial-anchored kernel in Lemma 2.2 (`(2.4)`)**:
on `[0, 1]`, taking `a _ := 1`, `b s := Real.exp (-s)`, and `u t := Real.sinh t`, we have
`u 0 = 0` and `HasDerivAt u (a t * u t + b t) t` everywhere on `[0, 1]`, whereas the
initial-anchored expression `u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +`
`∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s` evaluates to
`1 < Real.sinh 1 = u 1`. -/
theorem gronwall_initial_kernel_counterexample :
    ∃ u a b : ℝ → ℝ,
      ContinuousOn u (Icc 0 1) ∧ ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧
      u 0 = 0 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt u (a t * u t + b t) t) ∧
      u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s = 1 ∧
      1 < u 1 ∧
      u 0 * Real.exp (∫ s in (0 : ℝ)..1, a s) +
        ∫ s in (0 : ℝ)..1, Real.exp (∫ r in (0 : ℝ)..s, a r) * b s < u 1 :=
  ODE.exists_hasDerivAt_eq_mul_add_strictly_exceeding_initial_kernel

end VariableGronwall

/-! ### 3. Sobolev $H^4 \cap H^1_0 \hookrightarrow C_0$ supremum estimate for $2 \le n \le 7$ -/

section SobolevH4Supremum

/-- **$H^4 \cap H^1_0 \hookrightarrow C_0$ pointwise supremum bound** in spatial dimensions
$2 \le n \le 7$ on a smooth bounded domain $\Omega \subset \mathbb{R}^n$: there exist a continuous
linear representative operator $T : W^{4,2}(\Omega) \to_L C_0(\mathbb{R}^n)$ and a constant
$C \ge 0$ such that $T v$ agrees with $v$ a.e. on $\Omega$ and
$|T v(x)| \le C \|v\|_{W^{4,2}(\Omega)}$
for every $x \in \Omega$ whenever $v \in H^1_0(\Omega)$. -/
theorem sobolev_h4_sup_bound {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (T : TauCeti.Wkp volume Ω 2 4 →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ),
      0 ≤ C ∧
      ∀ v : TauCeti.Wkp volume Ω 2 4,
        (TauCeti.Wkp.value 4 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          T v ∧
        (TauCeti.Wkp.firstOrder 3 v ∈ TauCeti.w1p0Submodule volume Ω 2 →
          ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), |T v x| ≤ C * ‖v‖) := by
  obtain ⟨T, C, hC, hT⟩ :=
    PDE.exists_zeroAtInfty_sup_bound_wkp hn hΩ (m := 4) (by omega)
  exact ⟨T, C, hC, fun v ↦ ⟨(hT v).1, fun _ x _ ↦ (hT v).2 x⟩⟩

/-- **$H^4 \cap H^1_0 \hookrightarrow C_0$ supremum-norm estimate** in spatial dimensions
$2 \le n \le 7$ on a smooth bounded domain $\Omega \subset \mathbb{R}^n$: packages the pointwise
estimate `sobolev_h4_sup_bound` as $\sup_{x \in \Omega} |T v(x)| \le C \|v\|_{W^{4,2}(\Omega)}$. -/
theorem sobolev_h4_sSup_bound {n : ℕ} (hn : 2 ≤ n) (hn7 : n ≤ 7)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (T : TauCeti.Wkp volume Ω 2 4 →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ)) (C : ℝ),
      0 ≤ C ∧
      ∀ v : TauCeti.Wkp volume Ω 2 4,
        (TauCeti.Wkp.value 4 v : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[volume.restrict (Ω : Set _)]
          T v ∧
        (TauCeti.Wkp.firstOrder 3 v ∈ TauCeti.w1p0Submodule volume Ω 2 →
          sSup ((fun x ↦ |T v x|) '' (Ω : Set (EuclideanSpace ℝ (Fin n)))) ≤ C * ‖v‖) := by
  obtain ⟨T, C, hC, hT⟩ := sobolev_h4_sup_bound hn hn7 hΩ
  refine ⟨T, C, hC, fun v ↦ ⟨(hT v).1, fun hmem ↦ ?_⟩⟩
  by_cases hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty
  · exact csSup_le (hne.image _) (by rintro _ ⟨x, hx, rfl⟩; exact (hT v).2 hmem x hx)
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, Real.sSup_empty]
    exact mul_nonneg hC (norm_nonneg v)

end SobolevH4Supremum

/-! ### 4. ODE subsolution barrier lemma -/

section SubsolutionBarrier

/-- **Nonnegative ODE subsolution barrier bound**:
if `f` is continuous and nonnegative on `[0, ∞)`, `f' t + (α - k * (f t) ^ m) * f t ≤ 0` on
`(0, ∞)`, and `0 < α - k * (f 0) ^ m`, then `f t ≤ f 0` for all `t ≥ 0`. -/
theorem ode_subsolution_le_initial {f f' : ℝ → ℝ} {α k : ℝ} {m : ℕ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hineq : ∀ t > 0, f' t + (α - k * (f t) ^ m) * f t ≤ 0)
    (h0 : 0 < α - k * (f 0) ^ m) :
    ∀ t ≥ 0, f t ≤ f 0 := by
  intro t ht
  by_contra! hlt
  let S : Set ℝ := {s ∈ Icc 0 t | f s ≤ f 0}
  have hS_ne : S.Nonempty := ⟨0, left_mem_Icc.mpr ht, le_rfl⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hf_cont.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hs₀_lt : s₀ < t := by
    rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt'
    · exfalso; linarith [heq ▸ hs₀_mem.2]
    · exact hlt'
  have hgt_after : ∀ s ∈ Ioc s₀ t, f 0 < f s := by
    intro s hs
    by_contra! hle
    have hs_mem : s ∈ S := ⟨⟨hs₀_mem.1.1.trans hs.1.le, hs.2⟩, hle⟩
    exact hs.1.not_ge (le_csSup hS_bdd hs_mem)
  have hs₀_eq : f s₀ = f 0 := by
    have htend_f : Tendsto f (𝓝[>] s₀) (𝓝 (f s₀)) :=
      (hf_cont.continuousWithinAt hs₀_mem.1.1).tendsto.mono_left
        (nhdsWithin_mono s₀ fun _ hz ↦ hs₀_mem.1.1.trans hz.le)
    have hge : f 0 ≤ f s₀ := by
      refine ge_of_tendsto htend_f ?_
      filter_upwards [Ioo_mem_nhdsGT hs₀_lt] with s hs
      exact (hgt_after s ⟨hs.1, hs.2.le⟩).le
    exact le_antisymm hs₀_mem.2 hge
  let g : ℝ → ℝ := fun s ↦ α - k * (f s) ^ m
  have hg_cont : ContinuousOn g (Ici 0) :=
    continuousOn_const.sub (continuousOn_const.mul (hf_cont.pow m))
  have hgs₀ : 0 < g s₀ := by
    dsimp only [g]; rwa [hs₀_eq]
  have hcont_at : Tendsto g (𝓝[≥] s₀) (𝓝 (g s₀)) :=
    (hg_cont.continuousWithinAt hs₀_mem.1.1).tendsto.mono_left
      (nhdsWithin_mono s₀ fun _ hz ↦ hs₀_mem.1.1.trans hz)
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.mem_nhdsWithin_iff.mp (hcont_at (Ioi_mem_nhds hgs₀))
  let t₂ : ℝ := min t (s₀ + δ / 2)
  have hs₀_lt_t₂ : s₀ < t₂ := lt_min hs₀_lt (by linarith)
  have hanti : AntitoneOn f (Icc s₀ t₂) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t₂)
      (hf_cont.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hs₀_mem.1.1)))
      (f' := f') ?_ ?_
    · intro s hs
      rw [interior_Icc] at hs
      exact (hf' s (hs₀_mem.1.1.trans_lt hs.1)).hasDerivWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hs_pos : 0 < s := hs₀_mem.1.1.trans_lt hs.1
      have hs_ball : s ∈ Metric.ball s₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs.1)]
        linarith [hs.2, min_le_right t (s₀ + δ / 2)]
      have hs_g : 0 < g s := hδ_sub ⟨hs_ball, hs.1.le⟩
      have hs_f : 0 ≤ f s := hf_nn s hs_pos.le
      have hmul : 0 ≤ g s * f s := mul_nonneg hs_g.le hs_f
      have hineq_s := hineq s hs_pos
      dsimp only [g] at hmul
      linarith
  have ht₂_le : f t₂ ≤ f s₀ :=
    hanti (left_mem_Icc.mpr hs₀_lt_t₂.le) (right_mem_Icc.mpr hs₀_lt_t₂.le) hs₀_lt_t₂.le
  have ht₂_gt : f 0 < f t₂ := hgt_after t₂ ⟨hs₀_lt_t₂, min_le_left _ _⟩
  linarith

/-- **Strict ODE subsolution decay below a positive initial value**:
under the hypotheses of `ode_subsolution_le_initial` with `0 < k` and `0 < f 0`,
`f t < f 0` for every `t > 0`. -/
theorem ode_subsolution_lt_initial_of_nonneg {f f' : ℝ → ℝ} {α k : ℝ} {m : ℕ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_nn : ∀ t ≥ 0, 0 ≤ f t)
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hineq : ∀ t > 0, f' t + (α - k * (f t) ^ m) * f t ≤ 0)
    (h0 : 0 < α - k * (f 0) ^ m) (hk : 0 < k) (hf0 : 0 < f 0) :
    ∀ t > 0, f t < f 0 := by
  have hle : ∀ t ≥ 0, f t ≤ f 0 := ode_subsolution_le_initial hf_cont hf_nn hf' hineq h0
  let c : ℝ := α - k * (f 0) ^ m
  intro t ht
  have hbound : f t ≤ f 0 * Real.exp (-c * (t - 0)) := by
    refine ODE.le_mul_exp_sub_of_hasDerivAt_le_const_mul ht.le
      (hf_cont.mono Icc_subset_Ici_self) (fun s hs ↦ hf' s hs.1) (fun s hs ↦ ?_) t
      (right_mem_Icc.mpr ht.le)
    have hfs_nn : 0 ≤ f s := hf_nn s hs.1.le
    have hfs_le : f s ≤ f 0 := hle s hs.1.le
    have hpow : (f s) ^ m ≤ (f 0) ^ m := pow_le_pow_left₀ hfs_nn hfs_le m
    have hc_le : c ≤ α - k * (f s) ^ m := by
      dsimp only [c]
      linarith [mul_le_mul_of_nonneg_left hpow hk.le]
    have hmul : c * f s ≤ (α - k * (f s) ^ m) * f s := mul_le_mul_of_nonneg_right hc_le hfs_nn
    linarith [hineq s hs.1]
  have hexp : Real.exp (-c * (t - 0)) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  nlinarith

/-- **Strict ODE subsolution barrier lemma** for a positive continuous function `f`:
if `f' t + (α - k * (f t) ^ m) * f t ≤ 0` for all `t > 0` with `k > 0` and `α - k * (f 0) ^ m > 0`,
then `f t < f 0` for all `t > 0`. -/
theorem ode_subsolution_lt_initial {f f' : ℝ → ℝ} {α k : ℝ} {m : ℕ}
    (hf_cont : ContinuousOn f (Ici 0)) (hf_pos : ∀ t ≥ 0, 0 < f t)
    (hf' : ∀ t > 0, HasDerivAt f (f' t) t)
    (hineq : ∀ t > 0, f' t + (α - k * (f t) ^ m) * f t ≤ 0)
    (h0 : 0 < α - k * (f 0) ^ m) (hk : 0 < k) :
    ∀ t > 0, f t < f 0 :=
  ode_subsolution_lt_initial_of_nonneg hf_cont (fun t ht ↦ (hf_pos t ht).le) hf' hineq h0 hk
    (hf_pos 0 le_rfl)

end SubsolutionBarrier

end Papers.arxiv_2203_14739

end
end

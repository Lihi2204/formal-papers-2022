module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Qi, "An efficient numerical algorithm
   for the moment neural activation", arXiv:2212.01480 (v1), https://arxiv.org/abs/2212.01480.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_01480.Asymptotics
public import Papers.arxiv_2212_01480.MomentActivation

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Weak Fluctuation Regime of the Moment Neural Activation

Analytical weak-fluctuation limits ($\bar{\sigma} \to 0^+$) of the mean firing rate $\mu$,
Fano factor $\sigma^2 / \mu$, firing standard deviation $\sigma$, and linear response coefficient
$\chi$, together with counterexamples resolving the threshold boundary
($\bar{\mu} = V_{\mathrm{th}} L$) discrepancy in `fast_maf.tex` Eq. `eq:heaviside`.

## Main declarations

- `Papers.«arxiv-2212.01480».weakFluctFiringRateLimit`,
  `Papers.«arxiv-2212.01480».weakFluctFiringRateLimit_def`,
  `Papers.«arxiv-2212.01480».weakFluctLinearResponseLimit`,
  `Papers.«arxiv-2212.01480».weakFluctLinearResponseLimit_def`: piecewise weak-fluctuation limit
  functions of $\mu$ and $\chi$ as $\bar{\sigma} \to 0^+$.
- `Papers.«arxiv-2212.01480».tendsto_firingRate_weakFluct_of_lt`,
  `Papers.«arxiv-2212.01480».tendsto_firingRate_weakFluct_of_gt`,
  `Papers.«arxiv-2212.01480».tendsto_firingRate_weakFluct`: weak-fluctuation limit of $\mu$
  (`fast_maf.tex` Eq. `eq:mu_sigma_zero`).
- `Papers.«arxiv-2212.01480».tendsto_fanoFactor_weakFluct_of_lt`,
  `Papers.«arxiv-2212.01480».tendsto_fanoFactor_weakFluct_of_gt`,
  `Papers.«arxiv-2212.01480».tendsto_fanoFactor_weakFluct_at_threshold`,
  `Papers.«arxiv-2212.01480».not_tendsto_fanoFactor_at_threshold_of_admissible`,
  `Papers.«arxiv-2212.01480».not_tendsto_fanoFactor_at_threshold`: corrected weak-fluctuation
  limit of $\sigma^2 / \mu$ and counterexamples at $\bar{\mu} = V_{\mathrm{th}} L$
  (`fast_maf.tex` Eq. `eq:heaviside`).
- `Papers.«arxiv-2212.01480».tendsto_firingStd_weakFluct`: vanishing of $\sigma$ as
  $\bar{\sigma} \to 0^+$.
- `Papers.«arxiv-2212.01480».tendsto_linearResponse_weakFluct_of_lt`,
  `Papers.«arxiv-2212.01480».tendsto_linearResponse_weakFluct_of_gt`,
  `Papers.«arxiv-2212.01480».tendsto_linearResponse_weakFluct`: weak-fluctuation limit of $\chi$
  (`fast_maf.tex` Section 3.2).

## Source correspondence

- `algorithms/fast_maf.tex` (`arXiv:2212.01480v1`):
  - `\label{eq:mu_sigma_zero}`: `weakFluctFiringRateLimit`, `tendsto_firingRate_weakFluct_of_lt`,
    `tendsto_firingRate_weakFluct_of_gt`, `tendsto_firingRate_weakFluct`.
  - `\label{eq:heaviside}`: `tendsto_fanoFactor_weakFluct_of_lt`,
    `tendsto_fanoFactor_weakFluct_of_gt`, `tendsto_fanoFactor_weakFluct_at_threshold`,
    `not_tendsto_fanoFactor_at_threshold_of_admissible`,
    `not_tendsto_fanoFactor_at_threshold`.
  - Section 3.2 display equation for $\lim_{\bar{\sigma}\to 0}\sigma$:
    `tendsto_firingStd_weakFluct`.
  - Section 3.2 display equation for $\lim_{\bar{\sigma}\to 0}\chi$:
    `weakFluctLinearResponseLimit`, `tendsto_linearResponse_weakFluct_of_lt`,
    `tendsto_linearResponse_weakFluct_of_gt`, `tendsto_linearResponse_weakFluct`.

## Formalization notes

- At the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$, `fast_maf.tex` Eq. `eq:heaviside`
  claims $\lim_{\bar{\sigma}\to 0} \sigma^2 / \mu = 1$ (under $\bar{\mu} \le V_{\mathrm{th}} L$).
  In fact, at $\bar{\mu} = V_{\mathrm{th}} L$ one has $I_{\mathrm{ub}} = 0$ and
  $I_{\mathrm{lb}} \to -\infty$, so $\mathbb{E}[T] \to +\infty$ while
  $\mathrm{Var}[T] \to \frac{8}{L^2} H(0) \in (0, \infty)$, yielding
  $\lim_{\bar{\sigma}\to 0^+} \sigma^2 / \mu = 0$ (`tendsto_fanoFactor_weakFluct_at_threshold`,
  with counterexamples `not_tendsto_fanoFactor_at_threshold_of_admissible` and
  `not_tendsto_fanoFactor_at_threshold` on `paperLIFNeuron`).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2212_01480

/-! ### Shared asymptotic helper lemmas for `erfi`, `dawsonG`, `dawsonIntG`, and `dawsonIntH` -/

private theorem tendsto_congr_lim {α β : Type*} [TopologicalSpace β] {f : α → β} {l : Filter α}
    {a b : β} (h : Tendsto f l (𝓝 a)) (hab : a = b) : Tendsto f l (𝓝 b) := by
  rwa [← hab]

private theorem erfi_ge_exp_div {x : ℝ} (hx : 1 ≤ x) :
    2 / (Real.sqrt Real.pi * Real.exp 2) * (Real.exp (x ^ 2) / x) ≤ Real.erfi x := by
  have hx_pos : 0 < x := by linarith
  have hsub : 0 ≤ x - 1 / x := by
    have : 1 / x ≤ 1 := div_le_one_of_le₀ hx hx_pos.le
    linarith
  have hle : x - 1 / x ≤ x := by linarith [div_pos one_pos hx_pos]
  have hint :
      (1 / x) * Real.exp (x ^ 2 - 2) ≤ ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable
        (μ := volume) 0 (x - 1 / x))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable
        (μ := volume) (x - 1 / x) x)
    have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(x - 1 / x), Real.exp (t ^ 2) :=
      intervalIntegral.integral_nonneg hsub fun _ _ ↦ (Real.exp_pos _).le
    have htail : (1 / x) * Real.exp (x ^ 2 - 2) ≤
        ∫ t in (x - 1 / x)..x, Real.exp (t ^ 2) := by
      have hconst : ∫ _ in (x - 1 / x)..x, Real.exp (x ^ 2 - 2) =
          (1 / x) * Real.exp (x ^ 2 - 2) := by
        simp [sub_sub_cancel]
      rw [← hconst]
      refine intervalIntegral.integral_mono_on hle
        (continuous_const.intervalIntegrable (μ := volume) _ _)
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable _ _) ?_
      intro t ht
      refine Real.exp_le_exp.mpr ?_
      have hsq1 : (x - 1 / x) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hsub ht.1 2
      have hsq2 : x ^ 2 - 2 ≤ (x - 1 / x) ^ 2 := by
        have hcross : x * (1 / x) = 1 := mul_one_div_cancel hx_pos.ne'
        have hsq_nn : 0 ≤ (1 / x) ^ 2 := sq_nonneg _
        nlinarith
      linarith
    linarith
  rw [Real.erfi_def]
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp2 : Real.exp (x ^ 2 - 2) = Real.exp (x ^ 2) / Real.exp 2 := Real.exp_sub _ _
  calc
    2 / (Real.sqrt Real.pi * Real.exp 2) * (Real.exp (x ^ 2) / x)
      = (2 / Real.sqrt Real.pi) * ((1 / x) * (Real.exp (x ^ 2) / Real.exp 2)) := by ring
    _ = (2 / Real.sqrt Real.pi) * ((1 / x) * Real.exp (x ^ 2 - 2)) := by rw [hexp2]
    _ ≤ (2 / Real.sqrt Real.pi) * ∫ t in (0 : ℝ)..x, Real.exp (t ^ 2) := by gcongr

private theorem tendsto_dawsonIntG_div_erfi_atTop :
    Tendsto (fun x : ℝ ↦ dawsonIntG x / (Real.pi / 2 * Real.erfi x)) atTop (𝓝 1) := by
  have heq : ∀ᶠ x : ℝ in atTop,
      1 + (2 / Real.pi) * (dawsonIntG (-x) / Real.erfi x) =
        dawsonIntG x / (Real.pi / 2 * Real.erfi x) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have herfi_ne : Real.erfi x ≠ 0 := (Real.erfi_pos hx).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [dawsonIntG_pos_eq x]
    field_simp [herfi_ne, hpi_ne]
  refine Tendsto.congr' heq ?_
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
    (tendsto_dawsonIntG_neg_div_erfi_atTop.const_mul (2 / Real.pi))

private theorem tendsto_erfi_div_erfi_of_sub_atTop {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l atTop) (hdiff : Tendsto (fun s : ℝ ↦ f s - g s) l atTop)
    (hg_le : ∀ᶠ s : ℝ in l, g s ≤ f s) :
    Tendsto (fun s : ℝ ↦ Real.erfi (max (g s) 0) / Real.erfi (f s)) l (𝓝 0) := by
  refine squeeze_zero_norm' ?_
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)) |>.comp hdiff)
  filter_upwards [hf.eventually (eventually_ge_atTop (2 : ℝ)),
    hdiff.eventually (eventually_ge_atTop (1 : ℝ)), hg_le] with s hfs hd1 hgf
  have hfs_pos : 0 < f s := by linarith
  have herfi_f_pos : 0 < Real.erfi (f s) := Real.erfi_pos hfs_pos
  have herfi_g_nonneg : 0 ≤ Real.erfi (max (g s) 0) := by
    rcases le_or_gt (g s) 0 with hgs | hgs
    · rw [max_eq_right hgs, Real.erfi_def]; simp
    · rw [max_eq_left hgs.le]; exact (Real.erfi_pos hgs).le
  rw [Real.norm_of_nonneg (div_nonneg herfi_g_nonneg herfi_f_pos.le)]
  rcases le_or_gt (g s) 0 with hgs | hgs
  · rw [max_eq_right hgs, Real.erfi_def]
    simp only [intervalIntegral.integral_same, mul_zero, zero_div]
    dsimp only [Function.comp_def]
    positivity
  · rw [max_eq_left hgs.le]
    set a := g s
    set b := f s
    set δ := b - a
    have hδ : 1 ≤ δ := hd1
    have hδ_pos : 0 < δ := lt_of_lt_of_le zero_lt_one hδ
    have ha : 0 < a := hgs
    have hab : a ≤ b := hgf
    have hnum : Real.erfi a ≤ (2 / Real.sqrt Real.pi) * (a * Real.exp (a ^ 2)) := by
      rw [Real.erfi_def]
      have hint : ∫ t in (0 : ℝ)..a, Real.exp (t ^ 2) ≤ a * Real.exp (a ^ 2) := by
        have hconst : ∫ _ in (0 : ℝ)..a, Real.exp (a ^ 2) = a * Real.exp (a ^ 2) := by simp
        rw [← hconst]
        refine intervalIntegral.integral_mono_on ha.le
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable
            (μ := volume) 0 a)
          (continuous_const.intervalIntegrable (μ := volume) _ _) ?_
        intro t ht
        exact Real.exp_le_exp.mpr (pow_le_pow_left₀ ht.1 ht.2 2)
      have hpi_nonneg : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
      gcongr
    have hden : (2 / Real.sqrt Real.pi) * ((δ / 2) * Real.exp ((a + δ / 2) ^ 2)) ≤ Real.erfi b := by
      rw [Real.erfi_def]
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable
          (μ := volume) 0 (a + δ / 2))
        ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable
          (μ := volume) (a + δ / 2) b)
      have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..(a + δ / 2), Real.exp (t ^ 2) :=
        intervalIntegral.integral_nonneg (by positivity) fun _ _ ↦ (Real.exp_pos _).le
      have htail : (δ / 2) * Real.exp ((a + δ / 2) ^ 2) ≤
          ∫ t in (a + δ / 2)..b, Real.exp (t ^ 2) := by
        have hb_eq : b - (a + δ / 2) = δ / 2 := by dsimp [δ]; ring
        have hconst : ∫ _ in (a + δ / 2)..b, Real.exp ((a + δ / 2) ^ 2) =
            (δ / 2) * Real.exp ((a + δ / 2) ^ 2) := by simp [hb_eq]
        rw [← hconst]
        refine intervalIntegral.integral_mono_on (by dsimp [δ]; linarith)
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (t ^ 2)).intervalIntegrable _ _) ?_
        intro t ht
        exact Real.exp_le_exp.mpr (pow_le_pow_left₀ (by positivity) ht.1 2)
      have hpi_nonneg : 0 ≤ 2 / Real.sqrt Real.pi := by positivity
      gcongr; linarith
    have hexp_mul : Real.exp ((a + δ / 2) ^ 2) =
        Real.exp (a ^ 2) * Real.exp (a * δ + δ ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; ring
    have hpoly : a * δ + δ ^ 2 / 4 ≤ Real.exp (a * δ + δ ^ 2 / 4) := by
      linarith [Real.add_one_le_exp (a * δ + δ ^ 2 / 4)]
    have hpi_pos : 0 < 2 / Real.sqrt Real.pi := by positivity
    dsimp only [Function.comp_def]
    calc
      Real.erfi a / Real.erfi b
        ≤ ((2 / Real.sqrt Real.pi) * (a * Real.exp (a ^ 2))) /
            ((2 / Real.sqrt Real.pi) * ((δ / 2) * Real.exp ((a + δ / 2) ^ 2))) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = (2 * a) / (δ * Real.exp (a * δ + δ ^ 2 / 4)) := by
            rw [hexp_mul]
            field_simp [hpi_pos.ne', (Real.exp_pos (a ^ 2)).ne', hδ_pos.ne',
              (Real.exp_pos (a * δ + δ ^ 2 / 4)).ne']
      _ ≤ (2 * a) / (δ * (a * δ + δ ^ 2 / 4)) := by gcongr
      _ ≤ (2 * a) / (δ * (a * δ)) := by gcongr; linarith [sq_nonneg δ]
      _ = 2 / δ ^ 2 := by field_simp [ha.ne', hδ_pos.ne']

private theorem dawsonG_ge_sqrt_pi_div_two_of_nonneg {u : ℝ} (hu : 0 ≤ u) :
    Real.sqrt Real.pi / 2 ≤ dawsonG u := by
  rw [dawsonG_eq_erfc]
  have herfc : 1 ≤ TauCeti.Real.erfc (-u) := by
    rw [TauCeti.Real.erfc_neg]
    rcases eq_or_lt_of_le hu with rfl | hpos
    · rw [TauCeti.Real.erfc_zero]; norm_num
    · linarith [TauCeti.Real.strictAnti_erfc hpos, TauCeti.Real.erfc_zero]
  have hexp : 1 ≤ Real.exp (u ^ 2) := Real.one_le_exp (sq_nonneg u)
  calc
    Real.sqrt Real.pi / 2 = (Real.sqrt Real.pi / 2) * 1 * 1 := by ring
    _ ≤ (Real.sqrt Real.pi / 2) * Real.exp (u ^ 2) * TauCeti.Real.erfc (-u) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity)) herfc zero_le_one (by positivity)

private theorem dawsonIntG_ge_const_mul_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    Real.sqrt Real.pi / 2 * x ≤ dawsonIntG x := by
  rw [dawsonIntG_def]
  have hconst : ∫ _ in (0 : ℝ)..x, Real.sqrt Real.pi / 2 = Real.sqrt Real.pi / 2 * x := by
    simp; ring
  rw [← hconst]
  refine intervalIntegral.integral_mono_on hx
    (continuous_const.intervalIntegrable (μ := volume) _ _)
    (continuous_dawsonG.intervalIntegrable 0 x) fun u hu ↦
    dawsonG_ge_sqrt_pi_div_two_of_nonneg hu.1

private theorem tendsto_dawsonIntG_diff_atTop {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l atTop) (hdiff : Tendsto (fun s : ℝ ↦ f s - g s) l atTop)
    (hg_le : ∀ᶠ s : ℝ in l, g s ≤ f s) :
    Tendsto (fun s : ℝ ↦ dawsonIntG (f s) - dawsonIntG (g s)) l atTop := by
  have hge : ∀ᶠ s : ℝ in l,
      Real.sqrt Real.pi / 2 * min (f s) (f s - g s) ≤ dawsonIntG (f s) - dawsonIntG (g s) := by
    filter_upwards [hf.eventually (eventually_ge_atTop (0 : ℝ)), hg_le] with s hfs hgf
    rcases le_or_gt (g s) 0 with hgs | hgs
    · have hG_nonpos : dawsonIntG (g s) ≤ 0 := by
        rcases eq_or_lt_of_le hgs with h0 | hneg
        · rw [h0, dawsonIntG_zero]
        · rw [← dawsonIntG_zero]
          exact (strictMono_dawsonIntG hneg).le
      have hmin : min (f s) (f s - g s) ≤ f s := min_le_left _ _
      have hpi : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
      linarith [dawsonIntG_ge_const_mul_of_nonneg hfs, mul_le_mul_of_nonneg_left hmin hpi]
    · have hsplit := intervalIntegral.integral_add_adjacent_intervals
        (continuous_dawsonG.intervalIntegrable (μ := volume) 0 (g s))
        (continuous_dawsonG.intervalIntegrable (μ := volume) (g s) (f s))
      have hsub_eq : dawsonIntG (f s) - dawsonIntG (g s) = ∫ u in (g s)..(f s), dawsonG u := by
        rw [dawsonIntG_def, dawsonIntG_def, ← hsplit]; ring
      rw [hsub_eq]
      have hconst : ∫ _ in (g s)..(f s), Real.sqrt Real.pi / 2 =
          Real.sqrt Real.pi / 2 * (f s - g s) := by simp; ring
      have hle_int : Real.sqrt Real.pi / 2 * (f s - g s) ≤ ∫ u in (g s)..(f s), dawsonG u := by
        rw [← hconst]
        refine intervalIntegral.integral_mono_on hgf
          (continuous_const.intervalIntegrable (μ := volume) _ _)
          (continuous_dawsonG.intervalIntegrable _ _) fun u hu ↦
          dawsonG_ge_sqrt_pi_div_two_of_nonneg (le_trans hgs.le hu.1)
      have hmin : min (f s) (f s - g s) ≤ f s - g s := min_le_right _ _
      have hpi : 0 ≤ Real.sqrt Real.pi / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left hmin hpi]
  refine tendsto_atTop_mono' l hge ?_
  refine Tendsto.const_mul_atTop (by positivity) (tendsto_atTop.mpr fun B ↦ ?_)
  filter_upwards [hf.eventually (eventually_ge_atTop B),
    hdiff.eventually (eventually_ge_atTop B)] with s h1 h2
  exact le_min h1 h2

private theorem tendsto_dawsonIntG_sub_div_erfi_atTop {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l atTop) (hdiff : Tendsto (fun s : ℝ ↦ f s - g s) l atTop)
    (hg_le : ∀ᶠ s : ℝ in l, g s ≤ f s)
    (hg_dom : ∀ᶠ s : ℝ in l, -g s ≤ Real.exp ((f s) ^ 2 / 2)) :
    Tendsto (fun s : ℝ ↦ (dawsonIntG (f s) - dawsonIntG (g s)) / (Real.pi / 2 * Real.erfi (f s)))
      l (𝓝 1) := by
  have h1 : Tendsto (fun s : ℝ ↦ dawsonIntG (f s) / (Real.pi / 2 * Real.erfi (f s)))
      l (𝓝 1) := tendsto_dawsonIntG_div_erfi_atTop.comp hf
  have h2 : Tendsto (fun s : ℝ ↦ dawsonIntG (g s) / (Real.pi / 2 * Real.erfi (f s)))
      l (𝓝 0) := by
    have hpoly_lim : Tendsto
        (fun x : ℝ ↦ (Real.exp 2 / 2) * (x / Real.exp (x ^ 2 / 2)))
        atTop (𝓝 0) := by
      have hsub : Tendsto (fun x : ℝ ↦ x / Real.exp (x ^ 2 / 2)) atTop (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (by positivity)]
        have hexp : 1 + x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
          linarith [Real.add_one_le_exp (x ^ 2 / 2)]
        have hpos : 0 < x ^ 2 / 2 := by positivity
        calc
          x / Real.exp (x ^ 2 / 2) ≤ x / (x ^ 2 / 2) := by
            gcongr; linarith
          _ = 2 / x := by field_simp [hx.ne']
      simpa using hsub.const_mul (Real.exp 2 / 2)
    have hdom0 : Tendsto
        (fun s : ℝ ↦
          Real.erfi (max (g s) 0) / Real.erfi (f s) +
            (Real.exp 2 / 2) * (f s / Real.exp ((f s) ^ 2 / 2)))
        l (𝓝 0) := by
      simpa using (tendsto_erfi_div_erfi_of_sub_atTop hf hdiff hg_le).add (hpoly_lim.comp hf)
    refine squeeze_zero_norm' ?_ hdom0
    filter_upwards [hf.eventually (eventually_ge_atTop (1 : ℝ)), hg_le, hg_dom] with s hfs hgf hgd
    have hfs_pos : 0 < f s := by linarith
    have herfi_f_pos : 0 < Real.erfi (f s) := Real.erfi_pos hfs_pos
    have hpi_pos : 0 < Real.pi / 2 := half_pos Real.pi_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hpi_pos herfi_f_pos)]
    rcases le_or_gt (g s) 0 with hgs | hgs
    · have hG_abs : |dawsonIntG (g s)| ≤ Real.sqrt Real.pi / 2 * (-g s) := by
        rw [dawsonIntG_def, ← Real.norm_eq_abs, intervalIntegral.integral_of_ge hgs, norm_neg]
        calc
          ‖∫ u in Set.Ioc (g s) 0, dawsonG u‖
            ≤ ∫ _ in Set.Ioc (g s) 0, Real.sqrt Real.pi / 2 :=
              norm_integral_le_of_norm_le (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (by
                filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
                rw [Real.norm_of_nonneg (dawsonG_pos u).le]
                exact dawsonG_le_sqrt_pi_div_two hu.2)
          _ = Real.sqrt Real.pi / 2 * (-g s) := by
              simp [Real.volume_real_Ioc_of_le hgs, mul_comm]
      have herfi_den := erfi_ge_exp_div hfs
      have hexp_split : Real.exp ((f s) ^ 2) =
          Real.exp ((f s) ^ 2 / 2) * Real.exp ((f s) ^ 2 / 2) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsqrt_pi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hpi_eq : Real.pi = Real.sqrt Real.pi * Real.sqrt Real.pi :=
        (Real.mul_self_sqrt Real.pi_pos.le).symm
      have hterm2_le : |dawsonIntG (g s)| / (Real.pi / 2 * Real.erfi (f s)) ≤
          (Real.exp 2 / 2) * (f s / Real.exp ((f s) ^ 2 / 2)) := by
        calc
          |dawsonIntG (g s)| / (Real.pi / 2 * Real.erfi (f s))
            ≤ (Real.sqrt Real.pi / 2 * Real.exp ((f s) ^ 2 / 2)) /
                (Real.pi / 2 * (2 / (Real.sqrt Real.pi * Real.exp 2) *
                  (Real.exp ((f s) ^ 2) / f s))) := by
              exact div_le_div₀ (by positivity)
                (hG_abs.trans (mul_le_mul_of_nonneg_left hgd (by positivity)))
                (by positivity) (mul_le_mul_of_nonneg_left herfi_den hpi_pos.le)
          _ = ((Real.sqrt Real.pi * Real.sqrt Real.pi) / Real.pi) *
                (Real.exp 2 / 2) * (f s / Real.exp ((f s) ^ 2 / 2)) := by
              rw [hexp_split]
              field_simp [hsqrt_pi_ne, Real.pi_pos.ne', (Real.exp_pos 2).ne',
                (Real.exp_pos ((f s) ^ 2 / 2)).ne', hfs_pos.ne']
          _ = (Real.exp 2 / 2) * (f s / Real.exp ((f s) ^ 2 / 2)) := by
              rw [← hpi_eq, div_self Real.pi_pos.ne', one_mul]
      have herfi_nn : 0 ≤ Real.erfi (max (g s) 0) / Real.erfi (f s) := by
        rw [max_eq_right hgs, Real.erfi_def]; simp
      linarith
    · have hG_pos : 0 < dawsonIntG (g s) := by
        rw [← dawsonIntG_zero]; exact strictMono_dawsonIntG hgs
      have hG_le : dawsonIntG (g s) ≤ Real.pi / 2 * Real.erfi (g s) := by
        rw [dawsonIntG_pos_eq (g s)]
        have hneg_le : dawsonIntG (-g s) ≤ 0 := by
          rw [← dawsonIntG_zero]; exact (strictMono_dawsonIntG (neg_lt_zero.mpr hgs)).le
        linarith
      rw [abs_of_pos hG_pos, max_eq_left hgs.le]
      have hterm1_le : dawsonIntG (g s) / (Real.pi / 2 * Real.erfi (f s)) ≤
          Real.erfi (g s) / Real.erfi (f s) := by
        calc
          dawsonIntG (g s) / (Real.pi / 2 * Real.erfi (f s))
            ≤ (Real.pi / 2 * Real.erfi (g s)) / (Real.pi / 2 * Real.erfi (f s)) := by gcongr
          _ = Real.erfi (g s) / Real.erfi (f s) :=
              mul_div_mul_left _ _ hpi_pos.ne'
      have hterm2_nn :
          0 ≤ (Real.exp 2 / 2) * (f s / Real.exp ((f s) ^ 2 / 2)) := by
        positivity
      linarith
  have heq : (fun s : ℝ ↦
      (dawsonIntG (f s) - dawsonIntG (g s)) / (Real.pi / 2 * Real.erfi (f s))) =
      fun s : ℝ ↦
        dawsonIntG (f s) / (Real.pi / 2 * Real.erfi (f s)) -
          dawsonIntG (g s) / (Real.pi / 2 * Real.erfi (f s)) := by
    ext s; ring
  rw [heq]; simpa using h1.sub h2

private theorem tendsto_dawsonIntH_sub_div_sq_erfi_atTop {l : Filter ℝ} {f g : ℝ → ℝ}
    (hf : Tendsto f l atTop) (hdiff : Tendsto (fun s : ℝ ↦ f s - g s) l atTop)
    (hg_le : ∀ᶠ s : ℝ in l, g s ≤ f s) :
    Tendsto
      (fun s : ℝ ↦
        (dawsonIntH (f s) - dawsonIntH (g s)) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2))
      l (𝓝 1) := by
  have h1 : Tendsto
      (fun s : ℝ ↦ dawsonIntH (f s) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2))
      l (𝓝 1) := tendsto_dawsonIntH_div_sq_erfi_atTop.comp hf
  have h2 : Tendsto
      (fun s : ℝ ↦ dawsonIntH (g s) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2))
      l (𝓝 0) := by
    obtain ⟨X₀, hX₀⟩ := eventually_atTop.mp
      ((tendsto_order.1 tendsto_dawsonIntH_div_sq_erfi_atTop).2 2 (by norm_num))
    let X₁ : ℝ := max X₀ 1
    let C : ℝ := max (dawsonIntH X₁) 2
    have hH_bound : ∀ x : ℝ,
        dawsonIntH x ≤ C * (1 + Real.pi ^ 2 / 8 * (Real.erfi (max x 0)) ^ 2) := by
      intro x
      rcases le_total x X₁ with hxX | hXx
      · have hle1 : dawsonIntH x ≤ dawsonIntH X₁ := strictMono_dawsonIntH.monotone hxX
        have hC : dawsonIntH X₁ ≤ C := le_max_left _ _
        have hpos : 0 ≤ Real.pi ^ 2 / 8 * (Real.erfi (max x 0)) ^ 2 := by positivity
        nlinarith [show 0 ≤ C by positivity]
      · have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hXx
        have hxmax : max x 0 = x := max_eq_left (by linarith)
        rw [hxmax]
        have hden_pos : 0 < Real.pi ^ 2 / 8 * (Real.erfi x) ^ 2 := by
          have := Real.erfi_pos (by linarith : 0 < x); positivity
        have hlt := (div_lt_iff₀ hden_pos).mp (hX₀ x (le_trans (le_max_left _ _) hXx))
        have hC : (2 : ℝ) ≤ C := le_max_right _ _
        nlinarith
    have hlim_rhs : Tendsto
        (fun s : ℝ ↦
          C / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2) +
            C * (Real.erfi (max (g s) 0) / Real.erfi (f s)) ^ 2) l (𝓝 0) := by
      have ha : Tendsto (fun s : ℝ ↦ C / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2))
          l (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by positivity)
            ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (Real.tendsto_erfi_atTop.comp hf)))
      have hb : Tendsto (fun s : ℝ ↦ C * (Real.erfi (max (g s) 0) / Real.erfi (f s)) ^ 2)
          l (𝓝 0) := by
        simpa using ((tendsto_erfi_div_erfi_of_sub_atTop hf hdiff hg_le).pow 2).const_mul C
      simpa using ha.add hb
    refine squeeze_zero_norm' ?_ hlim_rhs
    filter_upwards [hf.eventually (eventually_gt_atTop (0 : ℝ))] with s hfs
    have hden_pos : 0 < Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2 := by
      have := Real.erfi_pos hfs; positivity
    have herfi_f_ne : Real.erfi (f s) ≠ 0 := (Real.erfi_pos hfs).ne'
    have hpi_ne : Real.pi ^ 2 / 8 ≠ 0 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg (dawsonIntH_pos _).le hden_pos.le)]
    calc
      dawsonIntH (g s) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2)
        ≤ (C * (1 + Real.pi ^ 2 / 8 * (Real.erfi (max (g s) 0)) ^ 2)) /
            (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2) := by gcongr; exact hH_bound (g s)
      _ = C / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2) +
            C * (Real.erfi (max (g s) 0) / Real.erfi (f s)) ^ 2 := by
            field_simp [hpi_ne, herfi_f_ne]
  have heq : (fun s : ℝ ↦
      (dawsonIntH (f s) - dawsonIntH (g s)) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2)) =
      fun s : ℝ ↦
        dawsonIntH (f s) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2) -
          dawsonIntH (g s) / (Real.pi ^ 2 / 8 * (Real.erfi (f s)) ^ 2) := by
    ext s; ring
  rw [heq]; simpa using h1.sub h2

/-! ### Weak fluctuation limit definitions (`fast_maf.tex` Section 3.2) -/

/-- Analytical weak-fluctuation limit $\lim_{\bar{\sigma} \to 0^+} \mu(\bar{\mu}, \bar{\sigma})$
(`fast_maf.tex` Eq. `eq:mu_sigma_zero`, generalized to arbitrary reset potential
$V_{\mathrm{res}}$). -/
@[expose] def weakFluctFiringRateLimit (p : LIFNeuron) (m : ℝ) : ℝ :=
  if m ≤ p.Vth * p.L then
    0
  else
    1 / (p.Tref - (1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)))

/-- Unfolding lemma for `weakFluctFiringRateLimit`. -/
theorem weakFluctFiringRateLimit_def (p : LIFNeuron) (m : ℝ) :
    weakFluctFiringRateLimit p m =
      if m ≤ p.Vth * p.L then 0
      else 1 / (p.Tref - (1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L))) := rfl

/-- Analytical weak-fluctuation limit $\lim_{\bar{\sigma} \to 0^+} \chi(\bar{\mu}, \bar{\sigma})$
(`fast_maf.tex` Section 3.2, generalized to arbitrary reset potential $V_{\mathrm{res}}$). -/
@[expose] def weakFluctLinearResponseLimit (p : LIFNeuron) (m : ℝ) : ℝ :=
  if m ≤ p.Vth * p.L then
    0
  else
    Real.sqrt (2 / p.L) *
      Real.sqrt (weakFluctFiringRateLimit p m *
        ((p.Vth - p.Vres) * p.L / (2 * m - (p.Vth + p.Vres) * p.L)))

/-- Unfolding lemma for `weakFluctLinearResponseLimit`. -/
theorem weakFluctLinearResponseLimit_def (p : LIFNeuron) (m : ℝ) :
    weakFluctLinearResponseLimit p m =
      if m ≤ p.Vth * p.L then 0
      else Real.sqrt (2 / p.L) *
        Real.sqrt (weakFluctFiringRateLimit p m *
          ((p.Vth - p.Vres) * p.L / (2 * m - (p.Vth + p.Vres) * p.L))) := rfl

/-- Specialization of `weakFluctFiringRateLimit` when `p.Vres = 0`, matching `fast_maf.tex`
Eq. `eq:mu_sigma_zero` verbatim. -/
theorem weakFluctFiringRateLimit_eq_of_vres_zero {p : LIFNeuron} (hp : p.Admissible)
    {m : ℝ} (hv : p.Vres = 0) (hm : p.Vth * p.L < m) :
    weakFluctFiringRateLimit p m =
      1 / (p.Tref - (1 / p.L) * Real.log (1 - p.Vth * p.L / m)) := by
  rw [weakFluctFiringRateLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte, hv, zero_mul, sub_zero]
  have hm_pos : 0 < m := by
    have : 0 < p.Vth := by linarith [hp.2.1]
    nlinarith [hp.1]
  have heq : (m - p.Vth * p.L) / m = 1 - p.Vth * p.L / m := by
    field_simp [hm_pos.ne']
  rw [heq]

/-- Specialization of `weakFluctLinearResponseLimit` when `p.Vres = 0`, matching `fast_maf.tex`
Section 3.2 verbatim. -/
theorem weakFluctLinearResponseLimit_eq_of_vres_zero {p : LIFNeuron} (hp : p.Admissible)
    {m : ℝ} (hv : p.Vres = 0) (hm : p.Vth * p.L < m) :
    weakFluctLinearResponseLimit p m =
      Real.sqrt (2 / p.L) *
        (1 / (Real.sqrt (p.Tref - (1 / p.L) * Real.log (1 - p.Vth * p.L / m)) *
          Real.sqrt (2 * m / (p.Vth * p.L) - 1))) := by
  have hmu := weakFluctFiringRateLimit_eq_of_vres_zero hp hv hm
  rw [weakFluctLinearResponseLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte, hmu, hv, sub_zero, add_zero]
  have hL : 0 < p.L := hp.1
  have hV : 0 < p.Vth := by linarith [hp.2.1]
  have hVL : 0 < p.Vth * p.L := mul_pos hV hL
  have hm_pos : 0 < m := by linarith
  have hquot : p.Vth * p.L / (2 * m - p.Vth * p.L) =
      1 / (2 * m / (p.Vth * p.L) - 1) := by
    have h2 : 2 * m - p.Vth * p.L ≠ 0 := by linarith
    have h3 : 2 * m / (p.Vth * p.L) - 1 = (2 * m - p.Vth * p.L) / (p.Vth * p.L) := by
      field_simp [hVL.ne']
    rw [h3, one_div_div]
  rw [hquot]
  have hlog_neg : Real.log (1 - p.Vth * p.L / m) < 0 := by
    apply Real.log_neg
    · rw [sub_pos, div_lt_one hm_pos]; exact hm
    · rw [sub_lt_self_iff]; positivity
  have hden_pos : 0 < p.Tref - (1 / p.L) * Real.log (1 - p.Vth * p.L / m) := by
    have : 0 < (1 / p.L) * (-Real.log (1 - p.Vth * p.L / m)) :=
      mul_pos (one_div_pos.mpr hL) (neg_pos.mpr hlog_neg)
    linarith [hp.2.2]
  have hfac_pos : 0 < 2 * m / (p.Vth * p.L) - 1 := by
    rw [sub_pos, lt_div_iff₀ hVL]; linarith
  rw [one_div_mul_one_div, Real.sqrt_div zero_le_one, Real.sqrt_one,
    Real.sqrt_mul hden_pos.le]

/-! ### Integration-bound limits as `s → 0+` -/

private theorem tendsto_sqrt_mul_nhdsGT_zero {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ Real.sqrt p.L * s) (𝓝[>] 0) (𝓝[>] 0) := by
  have h0 : Tendsto (fun s : ℝ ↦ Real.sqrt p.L * s) (𝓝[>] 0) (𝓝 0) := by
    have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := continuous_id.continuousWithinAt
    simpa using hid.const_mul (Real.sqrt p.L)
  refine tendsto_nhdsWithin_iff.mpr ⟨h0, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact mul_pos (Real.sqrt_pos.mpr hp.1) hs

private theorem tendsto_upperBound_atTop_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atTop := by
  have hnum : 0 < p.Vth * p.L - m := sub_pos.mpr hm
  have heq : (fun s : ℝ ↦ upperBound p m s) =
      fun s : ℝ ↦ (p.Vth * p.L - m) * (Real.sqrt p.L * s)⁻¹ := by
    ext s; simp [upperBound_def, div_eq_mul_inv]
  rw [heq]
  exact Tendsto.const_mul_atTop hnum
    (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_nhdsGT_zero hp))

private theorem tendsto_upperBound_sub_lowerBound_atTop {p : LIFNeuron} (hp : p.Admissible)
    (m : ℝ) :
    Tendsto (fun s : ℝ ↦ upperBound p m s - lowerBound p m s) (𝓝[>] 0) atTop := by
  have hdiff : ∀ s : ℝ, upperBound p m s - lowerBound p m s =
      ((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := fun s ↦ by
    rw [upperBound_def, lowerBound_def]
    have hsqrt_ne : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
    have hsq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hp.1.le
    calc
      (p.Vth * p.L - m) / (Real.sqrt p.L * s) - (p.Vres * p.L - m) / (Real.sqrt p.L * s)
        = ((p.Vth - p.Vres) * p.L) / (Real.sqrt p.L * s) := by ring
      _ = ((p.Vth - p.Vres) * Real.sqrt p.L ^ 2) / (Real.sqrt p.L * s) := by rw [hsq]
      _ = ((p.Vth - p.Vres) * Real.sqrt p.L) * s⁻¹ := by
          field_simp [hsqrt_ne]
  rw [funext hdiff]
  have hc : 0 < (p.Vth - p.Vres) * Real.sqrt p.L :=
    mul_pos (sub_pos.mpr hp.2.1) (Real.sqrt_pos.mpr hp.1)
  exact Tendsto.const_mul_atTop hc tendsto_inv_nhdsGT_zero

private theorem tendsto_upperBound_atBot_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atBot := by
  have hneg : Tendsto (fun s : ℝ ↦ -(upperBound p m s)) (𝓝[>] 0) atTop := by
    have hnum : 0 < m - p.Vth * p.L := sub_pos.mpr hm
    have heq : (fun s : ℝ ↦ -(upperBound p m s)) =
        fun s : ℝ ↦ (m - p.Vth * p.L) * (Real.sqrt p.L * s)⁻¹ := by
      ext s; simp [upperBound_def, div_eq_mul_inv]; ring
    rw [heq]
    exact Tendsto.const_mul_atTop hnum
      (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_nhdsGT_zero hp))
  exact (tendsto_neg_atTop_atBot.comp hneg).congr fun s ↦ neg_neg _

private theorem tendsto_lowerBound_atBot_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vres * p.L < m) :
    Tendsto (fun s : ℝ ↦ lowerBound p m s) (𝓝[>] 0) atBot := by
  have hneg : Tendsto (fun s : ℝ ↦ -(lowerBound p m s)) (𝓝[>] 0) atTop := by
    have hnum : 0 < m - p.Vres * p.L := sub_pos.mpr hm
    have heq : (fun s : ℝ ↦ -(lowerBound p m s)) =
        fun s : ℝ ↦ (m - p.Vres * p.L) * (Real.sqrt p.L * s)⁻¹ := by
      ext s; simp [lowerBound_def, div_eq_mul_inv]; ring
    rw [heq]
    exact Tendsto.const_mul_atTop hnum
      (tendsto_inv_nhdsGT_zero.comp (tendsto_sqrt_mul_nhdsGT_zero hp))
  exact (tendsto_neg_atTop_atBot.comp hneg).congr fun s ↦ neg_neg _

/-! ### Weak fluctuation limit of mean firing rate $\mu$ (`fast_maf.tex` Eq. `eq:mu_sigma_zero`) -/

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, the mean firing rate vanishes as $\bar{\sigma} \to 0^+$. -/
theorem tendsto_firingRate_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ firingRate p m s) (𝓝[>] 0) (𝓝 0) := by
  have hg_le : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), lowerBound p m s ≤ upperBound p m s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lowerBound_lt_upperBound hp m hs).le
  have hG_top : Tendsto (fun s : ℝ ↦ dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))
      (𝓝[>] 0) atTop :=
    tendsto_dawsonIntG_diff_atTop (tendsto_upperBound_atTop_of_lt hp hm)
      (tendsto_upperBound_sub_lowerBound_atTop hp m) hg_le
  have hden : Tendsto (fun s : ℝ ↦ p.Tref + meanISI p m s) (𝓝[>] 0) atTop := by
    have hmean : Tendsto (fun s : ℝ ↦ meanISI p m s) (𝓝[>] 0) atTop := by
      rw [funext (meanISI_def p m)]
      exact Tendsto.const_mul_atTop (div_pos two_pos hp.1) hG_top
    exact tendsto_atTop_add_const_left (𝓝[>] 0) p.Tref hmean
  rw [funext (firingRate_def p m)]
  exact tendsto_const_nhds.div_atTop hden

/-- At the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$, the mean firing rate also vanishes
as $\bar{\sigma} \to 0^+$. -/
theorem tendsto_firingRate_weakFluct_at_threshold {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ firingRate p (p.Vth * p.L) s) (𝓝[>] 0) (𝓝 0) := by
  have hth : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
  have hlb_bot : Tendsto (fun s : ℝ ↦ lowerBound p (p.Vth * p.L) s) (𝓝[>] 0) atBot :=
    tendsto_lowerBound_atBot_of_gt hp hth
  have hG_lb_bot : Tendsto (fun s : ℝ ↦ dawsonIntG (lowerBound p (p.Vth * p.L) s))
      (𝓝[>] 0) atBot := by
    let γ₀ : ℝ := -(1 / 4) * Real.eulerMascheroniConstant
    have h1 := tendsto_dawsonIntG_add_half_log.comp hlb_bot
    have h2 : Tendsto (fun s : ℝ ↦ 1 / 2 * Real.log (-2 * lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) atTop := by
      have hpos_arg : Tendsto (fun s : ℝ ↦ 2 * (-lowerBound p (p.Vth * p.L) s)) (𝓝[>] 0) atTop :=
        Tendsto.const_mul_atTop two_pos (tendsto_neg_atBot_atTop.comp hlb_bot)
      have harg : Tendsto (fun s : ℝ ↦ -2 * lowerBound p (p.Vth * p.L) s) (𝓝[>] 0) atTop :=
        hpos_arg.congr fun s ↦ by ring
      exact Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2)
        (Real.tendsto_log_atTop.comp harg)
    have hlt1 : γ₀ < γ₀ + 1 := by linarith
    have hbound : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        dawsonIntG (lowerBound p (p.Vth * p.L) s) ≤
          (γ₀ + 1) - 1 / 2 * Real.log (-2 * lowerBound p (p.Vth * p.L) s) := by
      filter_upwards [h1.eventually (eventually_le_nhds hlt1)] with s hs1
      dsimp only [Function.comp_def] at hs1
      linarith
    exact tendsto_atBot_mono' (𝓝[>] 0) hbound
      (tendsto_atBot_add_const_left (𝓝[>] 0) (γ₀ + 1) (tendsto_neg_atTop_atBot.comp h2))
  have hmean : Tendsto (fun s : ℝ ↦ meanISI p (p.Vth * p.L) s) (𝓝[>] 0) atTop := by
    rw [funext (meanISI_def p (p.Vth * p.L))]
    have hub : ∀ s : ℝ, upperBound p (p.Vth * p.L) s = 0 := fun s ↦ by
      simp [upperBound_def]
    simp only [hub, dawsonIntG_zero, zero_sub]
    exact Tendsto.const_mul_atTop (div_pos two_pos hp.1) (tendsto_neg_atBot_atTop.comp hG_lb_bot)
  have hden : Tendsto (fun s : ℝ ↦ p.Tref + meanISI p (p.Vth * p.L) s) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_left (𝓝[>] 0) p.Tref hmean
  rw [funext (firingRate_def p (p.Vth * p.L))]
  exact tendsto_const_nhds.div_atTop hden

/-- For $\bar{\mu} > V_{\mathrm{th}} L$, the mean firing rate converges as $\bar{\sigma} \to 0^+$
to `weakFluctFiringRateLimit p m` (`fast_maf.tex` Eq. `eq:mu_sigma_zero`). -/
theorem tendsto_firingRate_weakFluct_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ firingRate p m s) (𝓝[>] 0) (𝓝 (weakFluctFiringRateLimit p m)) := by
  have hm_res : p.Vres * p.L < m := by
    have : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
    linarith
  have hA : 0 < m - p.Vth * p.L := sub_pos.mpr hm
  have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
  have hub_bot : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atBot :=
    tendsto_upperBound_atBot_of_gt hp hm
  have hlb_bot : Tendsto (fun s : ℝ ↦ lowerBound p m s) (𝓝[>] 0) atBot :=
    tendsto_lowerBound_atBot_of_gt hp hm_res
  have hG1 := tendsto_dawsonIntG_add_half_log.comp hub_bot
  have hG2 := tendsto_dawsonIntG_add_half_log.comp hlb_bot
  have hG_diff : Tendsto
      (fun s : ℝ ↦ dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))
      (𝓝[>] 0) (𝓝 (-(1 / 2) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)))) := by
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (dawsonIntG (upperBound p m s) + 1 / 2 * Real.log (-2 * upperBound p m s)) -
          (dawsonIntG (lowerBound p m s) + 1 / 2 * Real.log (-2 * lowerBound p m s)) -
          1 / 2 * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) =
        dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s) := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hsqrt_pos : 0 < Real.sqrt p.L := Real.sqrt_pos.mpr hp.1
      have h1 : -2 * upperBound p m s = 2 * (m - p.Vth * p.L) / (Real.sqrt p.L * s) := by
        rw [upperBound_def]; ring
      have h2 : -2 * lowerBound p m s = 2 * (m - p.Vres * p.L) / (Real.sqrt p.L * s) := by
        rw [lowerBound_def]; ring
      have h1_pos : 0 < -2 * upperBound p m s := by rw [h1]; positivity
      have h2_pos : 0 < -2 * lowerBound p m s := by rw [h2]; positivity
      have hquot : (-2 * upperBound p m s) / (-2 * lowerBound p m s) =
          (m - p.Vth * p.L) / (m - p.Vres * p.L) := by
        rw [h1, h2]
        field_simp [hsqrt_pos.ne', hs.ne', hB.ne']
      rw [← hquot, Real.log_div h1_pos.ne' h2_pos.ne']
      ring
    refine Tendsto.congr' hev ?_
    simpa using (hG1.sub hG2).sub_const
      (1 / 2 * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)))
  have hmean : Tendsto (fun s : ℝ ↦ meanISI p m s) (𝓝[>] 0)
      (𝓝 (-(1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)))) := by
    rw [funext (meanISI_def p m)]
    refine tendsto_congr_lim (hG_diff.const_mul (2 / p.L)) ?_
    have hL : p.L ≠ 0 := hp.1.ne'
    field_simp [hL]
  have hden_lim : 0 < p.Tref - (1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) := by
    have hlog_neg : Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) < 0 := by
      apply Real.log_neg (div_pos hA hB)
      rw [div_lt_one hB]
      have : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
      linarith
    have : 0 < (1 / p.L) * (-Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L))) :=
      mul_pos (one_div_pos.mpr hp.1) (neg_pos.mpr hlog_neg)
    linarith [hp.2.2]
  have hden : Tendsto (fun s : ℝ ↦ p.Tref + meanISI p m s) (𝓝[>] 0)
      (𝓝 (p.Tref - (1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)))) := by
    refine tendsto_congr_lim ((tendsto_const_nhds (x := p.Tref)).add hmean) ?_
    ring
  rw [funext (firingRate_def p m), weakFluctFiringRateLimit_def]
  simp only [not_le.mpr hm, ↓reduceIte]
  exact (tendsto_const_nhds (x := (1 : ℝ))).div hden hden_lim.ne'

/-- Unified weak-fluctuation limit of $\mu(\bar{\mu}, \bar{\sigma})$ as $\bar{\sigma} \to 0^+$
for all $\bar{\mu} \in \mathbb{R}$ (`fast_maf.tex` Eq. `eq:mu_sigma_zero`). -/
theorem tendsto_firingRate_weakFluct {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) :
    Tendsto (fun s : ℝ ↦ firingRate p m s) (𝓝[>] 0) (𝓝 (weakFluctFiringRateLimit p m)) := by
  rcases lt_trichotomy m (p.Vth * p.L) with hlt | rfl | hgt
  · rw [weakFluctFiringRateLimit_def]; simp only [hlt.le, ↓reduceIte]
    exact tendsto_firingRate_weakFluct_of_lt hp hlt
  · rw [weakFluctFiringRateLimit_def]; simp only [le_rfl, ↓reduceIte]
    exact tendsto_firingRate_weakFluct_at_threshold hp
  · exact tendsto_firingRate_weakFluct_of_gt hp hgt

/-! ### Weak fluctuation limit of Fano factor $\sigma^2 / \mu$ and threshold erratum
(`fast_maf.tex` Eq. `eq:heaviside`) -/

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, the Fano factor $\sigma^2 / \mu$ converges to $1$ as
$\bar{\sigma} \to 0^+$ (`fast_maf.tex` Eq. `eq:heaviside`). -/
theorem tendsto_fanoFactor_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ firingVar p m s / firingRate p m s) (𝓝[>] 0) (𝓝 1) := by
  have hL : 0 < p.L := hp.1
  have hL_ne : p.L ≠ 0 := hL.ne'
  have hub_top : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atTop :=
    tendsto_upperBound_atTop_of_lt hp hm
  have hdiff_top : Tendsto (fun s : ℝ ↦ upperBound p m s - lowerBound p m s) (𝓝[>] 0) atTop :=
    tendsto_upperBound_sub_lowerBound_atTop hp m
  have hlb_le : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), lowerBound p m s ≤ upperBound p m s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lowerBound_lt_upperBound hp m hs).le
  have hlb_dom : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      -lowerBound p m s ≤ Real.exp ((upperBound p m s) ^ 2 / 2) := by
    rcases le_or_gt m (p.Vres * p.L) with hm_res | hm_res
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hlb_nn : 0 ≤ lowerBound p m s := by
        rw [lowerBound_def]
        exact div_nonneg (sub_nonneg.mpr hm_res) (by positivity)
      linarith [Real.exp_pos ((upperBound p m s) ^ 2 / 2)]
    · have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
      have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
      let R : ℝ := 2 * (m - p.Vres * p.L) / (p.Vth * p.L - m)
      filter_upwards [self_mem_nhdsWithin,
        hub_top.eventually (eventually_ge_atTop (max 2 R))] with s (hs : 0 < s) hfs
      have hub_pos : 0 < upperBound p m s := by
        have : (2 : ℝ) ≤ max 2 R := le_max_left _ _
        linarith
      have hratio : -lowerBound p m s =
          ((m - p.Vres * p.L) / (p.Vth * p.L - m)) * upperBound p m s := by
        rw [lowerBound_def, upperBound_def]
        field_simp [(show p.L * p.Vth - m ≠ 0 by linarith), hA.ne', hs.ne',
          (Real.sqrt_pos.mpr hL).ne']
        ring
      have hB_le : R ≤ upperBound p m s := le_trans (le_max_right _ _) hfs
      have hlin : ((m - p.Vres * p.L) / (p.Vth * p.L - m)) * upperBound p m s ≤
          (upperBound p m s) ^ 2 / 2 := by
        have hmul : (m - p.Vres * p.L) / (p.Vth * p.L - m) ≤ upperBound p m s / 2 := by
          rw [div_le_div_iff₀ hA (two_pos : (0 : ℝ) < 2)]
          have hR_eq : 2 * (m - p.Vres * p.L) = R * (p.Vth * p.L - m) := by
            dsimp [R]; exact (div_mul_cancel₀ _ hA.ne').symm
          nlinarith
        nlinarith
      have hexp : (upperBound p m s) ^ 2 / 2 ≤ Real.exp ((upperBound p m s) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp ((upperBound p m s) ^ 2 / 2)]
      linarith
  have hG_ratio := tendsto_dawsonIntG_sub_div_erfi_atTop hub_top hdiff_top hlb_le hlb_dom
  have hH_ratio := tendsto_dawsonIntH_sub_div_sq_erfi_atTop hub_top hdiff_top hlb_le
  have hTref_ratio : Tendsto
      (fun s : ℝ ↦ (p.L / 2 * p.Tref) / (Real.pi / 2 * Real.erfi (upperBound p m s)))
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Tendsto.const_mul_atTop (half_pos Real.pi_pos) (Real.tendsto_erfi_atTop.comp hub_top))
  have hden_ratio : Tendsto
      (fun s : ℝ ↦
        (p.L / 2 * p.Tref + (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) /
          (Real.pi / 2 * Real.erfi (upperBound p m s)))
      (𝓝[>] 0) (𝓝 1) := by
    have heq : (fun s : ℝ ↦
        (p.L / 2 * p.Tref + (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) /
          (Real.pi / 2 * Real.erfi (upperBound p m s))) =
        fun s : ℝ ↦
          (p.L / 2 * p.Tref) / (Real.pi / 2 * Real.erfi (upperBound p m s)) +
            (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)) /
              (Real.pi / 2 * Real.erfi (upperBound p m s)) := by
      ext s; ring
    rw [heq]; simpa using hTref_ratio.add hG_ratio
  have hquot : Tendsto
      (fun s : ℝ ↦
        ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) /
            (Real.pi ^ 2 / 8 * (Real.erfi (upperBound p m s)) ^ 2)) /
          (((p.L / 2 * p.Tref + (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) /
              (Real.pi / 2 * Real.erfi (upperBound p m s))) ^ 2))
      (𝓝[>] 0) (𝓝 (1 / 1 ^ 2)) :=
    hH_ratio.div (hden_ratio.pow 2) (by norm_num)
  rw [show (1 : ℝ) / 1 ^ 2 = 1 by norm_num] at hquot
  have hev_eq : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      firingVar p m s / firingRate p m s =
        ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) /
            (Real.pi ^ 2 / 8 * (Real.erfi (upperBound p m s)) ^ 2)) /
          (((p.L / 2 * p.Tref + (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) /
              (Real.pi / 2 * Real.erfi (upperBound p m s))) ^ 2) := by
    filter_upwards [self_mem_nhdsWithin, hub_top.eventually (eventually_gt_atTop (0 : ℝ))] with
      s hs hub_pos
    rw [firingVar_def, firingRate_def, meanISI_def, varISI_def]
    have herfi_ne : Real.erfi (upperBound p m s) ≠ 0 := (Real.erfi_pos hub_pos).ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hden_pos :
        0 < p.Tref + (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)) :=
      add_pos_of_nonneg_of_pos hp.2.2 (by
        rw [← meanISI_def]; exact meanISI_pos hp m hs)
    field_simp [hL_ne, herfi_ne, hpi_ne, hden_pos.ne']
  exact hquot.congr' (EventuallyEq.symm hev_eq)

/-- For $\bar{\mu} > V_{\mathrm{th}} L$, the Fano factor $\sigma^2 / \mu$ vanishes as
$\bar{\sigma} \to 0^+$ (`fast_maf.tex` Eq. `eq:heaviside`). -/
theorem tendsto_fanoFactor_weakFluct_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ firingVar p m s / firingRate p m s) (𝓝[>] 0) (𝓝 0) := by
  have hm_res : p.Vres * p.L < m := by
    have : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
    linarith
  have hvarISI : Tendsto (fun s : ℝ ↦ varISI p m s) (𝓝[>] 0) (𝓝 0) := by
    rw [funext (varISI_def p m)]
    have h1 := tendsto_dawsonIntH_atBot.comp (tendsto_upperBound_atBot_of_gt hp hm)
    have h2 := tendsto_dawsonIntH_atBot.comp (tendsto_lowerBound_atBot_of_gt hp hm_res)
    simpa using (h1.sub h2).const_mul (8 / p.L ^ 2)
  have hrate := tendsto_firingRate_weakFluct_of_gt hp hm
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (firingRate p m s) ^ 2 * varISI p m s = firingVar p m s / firingRate p m s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [firingVar_def]
    have hr0 : firingRate p m s ≠ 0 := (firingRate_pos hp m hs).ne'
    field_simp [hr0]
  refine Tendsto.congr' hev ?_
  simpa using (hrate.pow 2).mul hvarISI

/-- **Erratum repair at threshold $\bar{\mu} = V_{\mathrm{th}} L$**: at the threshold boundary,
$\mathrm{Var}[T] \to \frac{8}{L^2} H(0) \in (0, \infty)$ while $\mu \to 0$, so the true limit of
the Fano factor $\sigma^2 / \mu$ as $\bar{\sigma} \to 0^+$ is $0$, NOT $1$ as claimed in
`fast_maf.tex` Eq. `eq:heaviside`. -/
theorem tendsto_fanoFactor_weakFluct_at_threshold {p : LIFNeuron} (hp : p.Admissible) :
    Tendsto (fun s : ℝ ↦ firingVar p (p.Vth * p.L) s / firingRate p (p.Vth * p.L) s)
      (𝓝[>] 0) (𝓝 0) := by
  have hth : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
  have hvarISI : Tendsto (fun s : ℝ ↦ varISI p (p.Vth * p.L) s) (𝓝[>] 0)
      (𝓝 ((8 / p.L ^ 2) * dawsonIntH 0)) := by
    rw [funext (varISI_def p (p.Vth * p.L))]
    have hub : ∀ s : ℝ, upperBound p (p.Vth * p.L) s = 0 := fun s ↦ by
      simp [upperBound_def]
    simp only [hub]
    have h2 := tendsto_dawsonIntH_atBot.comp (tendsto_lowerBound_atBot_of_gt hp hth)
    simpa using ((tendsto_const_nhds (x := dawsonIntH 0)).sub h2).const_mul (8 / p.L ^ 2)
  have hrate := tendsto_firingRate_weakFluct_at_threshold hp
  have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (firingRate p (p.Vth * p.L) s) ^ 2 * varISI p (p.Vth * p.L) s =
        firingVar p (p.Vth * p.L) s / firingRate p (p.Vth * p.L) s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [firingVar_def]
    have hr0 : firingRate p (p.Vth * p.L) s ≠ 0 := (firingRate_pos hp (p.Vth * p.L) hs).ne'
    field_simp [hr0]
  refine Tendsto.congr' hev ?_
  simpa using (hrate.pow 2).mul hvarISI

/-- **Counterexample to `fast_maf.tex` Eq. `eq:heaviside`**: for any admissible `LIFNeuron`
at the threshold boundary $\bar{\mu} = V_{\mathrm{th}} L$, $\sigma^2 / \mu$ does NOT converge to $1$
as $\bar{\sigma} \to 0^+$ (its true limit is $0$). -/
theorem not_tendsto_fanoFactor_at_threshold_of_admissible {p : LIFNeuron} (hp : p.Admissible) :
    ¬ Tendsto (fun s : ℝ ↦
        firingVar p (p.Vth * p.L) s / firingRate p (p.Vth * p.L) s) (𝓝[>] 0) (𝓝 1) := by
  intro h1
  have heq : (0 : ℝ) = 1 := tendsto_nhds_unique (tendsto_fanoFactor_weakFluct_at_threshold hp) h1
  norm_num at heq

/-- **Counterexample to `fast_maf.tex` Eq. `eq:heaviside`**: for `paperLIFNeuron` at the
threshold boundary $\bar{\mu} = V_{\mathrm{th}} L = 1$, $\sigma^2 / \mu$ does NOT converge to $1$
as $\bar{\sigma} \to 0^+$ (its true limit is $0$). -/
theorem not_tendsto_fanoFactor_at_threshold :
    ¬ Tendsto (fun s : ℝ ↦
        firingVar paperLIFNeuron (paperLIFNeuron.Vth * paperLIFNeuron.L) s /
          firingRate paperLIFNeuron (paperLIFNeuron.Vth * paperLIFNeuron.L) s)
      (𝓝[>] 0) (𝓝 1) :=
  not_tendsto_fanoFactor_at_threshold_of_admissible paperLIFNeuron_admissible

/-! ### Weak fluctuation limits of $\sigma$ and $\chi$ (`fast_maf.tex` Section 3.2) -/

/-- For every $\bar{\mu} \in \mathbb{R}$, the output firing standard deviation $\sigma$ vanishes
as $\bar{\sigma} \to 0^+$ (`fast_maf.tex` Section 3.2). -/
theorem tendsto_firingStd_weakFluct {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) :
    Tendsto (fun s : ℝ ↦ firingStd p m s) (𝓝[>] 0) (𝓝 0) := by
  have hvar : Tendsto (fun s : ℝ ↦ firingVar p m s) (𝓝[>] 0) (𝓝 0) := by
    have hfano : Tendsto (fun s : ℝ ↦ firingVar p m s / firingRate p m s) (𝓝[>] 0)
        (𝓝 (if m < p.Vth * p.L then 1 else 0)) := by
      rcases lt_trichotomy m (p.Vth * p.L) with hlt | rfl | hgt
      · simp only [hlt, ↓reduceIte]; exact tendsto_fanoFactor_weakFluct_of_lt hp hlt
      · simp only [lt_irrefl, ↓reduceIte]; exact tendsto_fanoFactor_weakFluct_at_threshold hp
      · simp only [not_lt.mpr hgt.le, ↓reduceIte]; exact tendsto_fanoFactor_weakFluct_of_gt hp hgt
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (firingVar p m s / firingRate p m s) * firingRate p m s = firingVar p m s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      exact div_mul_cancel₀ _ (firingRate_pos hp m hs).ne'
    have hprod_zero :
        (if m < p.Vth * p.L then (1 : ℝ) else 0) * weakFluctFiringRateLimit p m = 0 := by
      rcases lt_trichotomy m (p.Vth * p.L) with hlt | rfl | hgt
      · simp [weakFluctFiringRateLimit_def, hlt.le]
      · simp [weakFluctFiringRateLimit_def]
      · simp [not_lt.mpr hgt.le]
    refine Tendsto.congr' hev ?_
    exact tendsto_congr_lim (hfano.mul (tendsto_firingRate_weakFluct hp m)) hprod_zero
  rw [funext (firingStd_def p m)]
  have hsqrt_zero : Real.sqrt 0 = 0 := Real.sqrt_zero
  exact tendsto_congr_lim ((Real.continuous_sqrt.tendsto 0).comp hvar) hsqrt_zero

/-- For $\bar{\mu} < V_{\mathrm{th}} L$, the linear response coefficient $\chi$ vanishes as
$\bar{\sigma} \to 0^+$ (`fast_maf.tex` Section 3.2). -/
theorem tendsto_linearResponse_weakFluct_of_lt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : m < p.Vth * p.L) :
    Tendsto (fun s : ℝ ↦ linearResponse p m s) (𝓝[>] 0) (𝓝 0) := by
  have hL : 0 < p.L := hp.1
  have hub_top : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atTop :=
    tendsto_upperBound_atTop_of_lt hp hm
  have hdiff_top : Tendsto (fun s : ℝ ↦ upperBound p m s - lowerBound p m s) (𝓝[>] 0) atTop :=
    tendsto_upperBound_sub_lowerBound_atTop hp m
  have hlb_le : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), lowerBound p m s ≤ upperBound p m s := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (lowerBound_lt_upperBound hp m hs).le
  have hlb_dom : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      -lowerBound p m s ≤ Real.exp ((upperBound p m s) ^ 2 / 2) := by
    rcases le_or_gt m (p.Vres * p.L) with hm_res | hm_res
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hlb_nn : 0 ≤ lowerBound p m s := by
        rw [lowerBound_def]; exact div_nonneg (sub_nonneg.mpr hm_res) (by positivity)
      linarith [Real.exp_pos ((upperBound p m s) ^ 2 / 2)]
    · have hA : 0 < p.Vth * p.L - m := sub_pos.mpr hm
      have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
      let R : ℝ := 2 * (m - p.Vres * p.L) / (p.Vth * p.L - m)
      filter_upwards [self_mem_nhdsWithin,
        hub_top.eventually (eventually_ge_atTop (max 2 R))] with s (hs : 0 < s) hfs
      have hub_pos : 0 < upperBound p m s := by
        have : (2 : ℝ) ≤ max 2 R := le_max_left _ _
        linarith
      have hratio : -lowerBound p m s =
          ((m - p.Vres * p.L) / (p.Vth * p.L - m)) * upperBound p m s := by
        rw [lowerBound_def, upperBound_def]
        field_simp [(show p.L * p.Vth - m ≠ 0 by linarith), hA.ne', hs.ne',
          (Real.sqrt_pos.mpr hL).ne']
        ring
      have hB_le : R ≤ upperBound p m s := le_trans (le_max_right _ _) hfs
      have hlin : ((m - p.Vres * p.L) / (p.Vth * p.L - m)) * upperBound p m s ≤
          (upperBound p m s) ^ 2 / 2 := by
        have hmul : (m - p.Vres * p.L) / (p.Vth * p.L - m) ≤ upperBound p m s / 2 := by
          rw [div_le_div_iff₀ hA (two_pos : (0 : ℝ) < 2)]
          have hR_eq : 2 * (m - p.Vres * p.L) = R * (p.Vth * p.L - m) := by
            dsimp [R]; exact (div_mul_cancel₀ _ hA.ne').symm
          nlinarith
        nlinarith
      have hexp : (upperBound p m s) ^ 2 / 2 ≤ Real.exp ((upperBound p m s) ^ 2 / 2) := by
        linarith [Real.add_one_le_exp ((upperBound p m s) ^ 2 / 2)]
      linarith
  have hG_ratio := tendsto_dawsonIntG_sub_div_erfi_atTop hub_top hdiff_top hlb_le hlb_dom
  have hH_ratio := tendsto_dawsonIntH_sub_div_sq_erfi_atTop hub_top hdiff_top hlb_le
  have hdom_lim : Tendsto
      (fun x : ℝ ↦
        Real.sqrt ((8 / Real.pi) * (Real.exp 2) ^ 3 *
          (x ^ 3 / Real.exp (x ^ 2))))
      atTop (𝓝 0) := by
    have hsub : Tendsto (fun x : ℝ ↦ x ^ 3 / Real.exp (x ^ 2)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_
        ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : 1 + x ^ 2 + (x ^ 2) ^ 2 / 2 ≤ Real.exp (x ^ 2) :=
        Real.quadratic_le_exp_of_nonneg (sq_nonneg x)
      have hpos : 0 < (x ^ 2) ^ 2 / 2 := by positivity
      calc
        x ^ 3 / Real.exp (x ^ 2)
          ≤ x ^ 3 / ((x ^ 2) ^ 2 / 2) := by
            gcongr
            nlinarith [sq_nonneg x]
        _ = 2 / x := by field_simp [hx.ne']
    have hmul := hsub.const_mul ((8 / Real.pi) * (Real.exp 2) ^ 3)
    rw [mul_zero] at hmul
    exact tendsto_congr_lim ((Real.continuous_sqrt.tendsto 0).comp hmul) Real.sqrt_zero
  refine squeeze_zero_norm' ?_ (hdom_lim.comp hub_top)
  filter_upwards [self_mem_nhdsWithin, hub_top.eventually (eventually_ge_atTop (1 : ℝ)),
    hG_ratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    hH_ratio.eventually (eventually_gt_nhds (by norm_num : (1 / 2 : ℝ) < 1))] with
    s hs hfs hG_gt hH_gt
  have hfs_pos : 0 < upperBound p m s := by linarith
  have herfi_pos : 0 < Real.erfi (upperBound p m s) := Real.erfi_pos hfs_pos
  have hchi_pos : 0 < linearResponse p m s := linearResponse_pos hp m hs
  rw [Real.norm_of_nonneg hchi_pos.le]
  have hs0 : s ≠ 0 := hs.ne'
  have hrate_pos : 0 < firingRate p m s := firingRate_pos hp m hs
  have hdH_pos : 0 < dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))
  have hG_diff_pos : 0 < dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s) :=
    sub_pos.mpr (strictMono_dawsonIntG (lowerBound_lt_upperBound hp m hs))
  have hdg_pos : 0 < dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) := by
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope dawsonG (fun u ↦ 2 * u * dawsonG u + 1)
      (lowerBound_lt_upperBound hp m hs)
      (fun u _ ↦ (hasDerivAt_dawsonG u).continuousAt.continuousWithinAt)
      (fun u _ ↦ hasDerivAt_dawsonG u)
    have hdiff_pos : 0 < upperBound p m s - lowerBound p m s :=
      sub_pos.mpr (lowerBound_lt_upperBound hp m hs)
    have hderiv_pos : 0 < 2 * c * dawsonG c + 1 := by
      rcases le_or_gt 0 c with hc0 | hc0
      · have := dawsonG_pos c; positivity
      · have hlt := dawsonG_lt_inv_two_mul_neg hc0
        have hc' : 0 < -c := neg_pos.mpr hc0
        have hmul : 2 * (-c) * dawsonG c < 1 := by
          have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < 2 * (-c))
          have h1 : 2 * (-c) * (1 / (-2 * c)) = 1 := by
            field_simp [hc0.ne, hc'.ne']
          linarith
        linarith
    have hnum := (div_pos_iff.mp (hc ▸ hderiv_pos)).resolve_right
      (fun h ↦ not_le.mpr hdiff_pos h.2.le)
    exact hnum.1
  have hchi_sq : (linearResponse p m s) ^ 2 =
      (1 / (2 * p.L)) * firingRate p m s *
        ((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) ^ 2 /
          (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s))) := by
    rw [linearResponse_eq_closedForm hp m hs, mul_pow,
      div_pow s (firingStd p m s) 2, firingStd_sq hp m hs, firingVar_def, varISI_def]
    have hsqrt_sq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
    have hL0 : p.L ≠ 0 := hL.ne'
    have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
    have hrate0 : firingRate p m s ≠ 0 := hrate_pos.ne'
    field_simp [hs0, hL0, hsqrt0, hrate0, hdH_pos.ne']
    rw [hsqrt_sq]; ring
  have hmu_le : firingRate p m s ≤
      p.L / (2 * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) := by
    rw [firingRate_def, meanISI_def]
    have hden_ge : (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)) ≤
        p.Tref + (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)) := by
      linarith [hp.2.2]
    calc
      1 / (p.Tref + (2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s)))
        ≤ 1 / ((2 / p.L) * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) :=
          one_div_le_one_div_of_le (by positivity) hden_ge
      _ = p.L / (2 * (dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s))) := by
          field_simp [hL.ne', hG_diff_pos.ne']
  have hdg_le : dawsonG (upperBound p m s) - dawsonG (lowerBound p m s) ≤
      Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2) := by
    have hub_le : dawsonG (upperBound p m s) ≤
        Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2) := by
      rw [dawsonG_pos_eq]; linarith [dawsonG_pos (-upperBound p m s)]
    linarith [dawsonG_pos (lowerBound p m s)]
  have hdG_ge : Real.pi / 4 * Real.erfi (upperBound p m s) ≤
      dawsonIntG (upperBound p m s) - dawsonIntG (lowerBound p m s) := by
    have hden_pos : 0 < Real.pi / 2 * Real.erfi (upperBound p m s) := by positivity
    have hmul := (lt_div_iff₀ hden_pos).mp hG_gt
    linarith
  have hdH_ge : Real.pi ^ 2 / 16 * (Real.erfi (upperBound p m s)) ^ 2 ≤
      dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) := by
    have hden_pos : 0 < Real.pi ^ 2 / 8 * (Real.erfi (upperBound p m s)) ^ 2 := by positivity
    have hmul := (lt_div_iff₀ hden_pos).mp hH_gt
    linarith
  have herfi_lb := erfi_ge_exp_div hfs
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hsqrt_pi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt hpi_pos.le
  have hsq_le : (linearResponse p m s) ^ 2 ≤
      (8 / Real.pi) * (Real.exp 2) ^ 3 *
        ((upperBound p m s) ^ 3 / Real.exp ((upperBound p m s) ^ 2)) := by
    have h1 : (linearResponse p m s) ^ 2 ≤
        (1 / (2 * p.L)) *
          (p.L / (2 * (Real.pi / 4 * Real.erfi (upperBound p m s)))) *
          ((Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2)) ^ 2 /
            (Real.pi ^ 2 / 16 * (Real.erfi (upperBound p m s)) ^ 2)) := by
      rw [hchi_sq]
      have hmu_le' : firingRate p m s ≤
          p.L / (2 * (Real.pi / 4 * Real.erfi (upperBound p m s))) :=
        hmu_le.trans (div_le_div_of_nonneg_left hL.le (by positivity) (by linarith))
      have hdg_sq : (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) ^ 2 ≤
          (Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2)) ^ 2 :=
        pow_le_pow_left₀ hdg_pos.le hdg_le 2
      have hquot_le :
          (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) ^ 2 /
            (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) ≤
          (Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2)) ^ 2 /
            (Real.pi ^ 2 / 16 * (Real.erfi (upperBound p m s)) ^ 2) :=
        div_le_div₀ (by positivity) hdg_sq (by positivity) hdH_ge
      exact mul_le_mul (mul_le_mul_of_nonneg_left hmu_le' (by positivity)) hquot_le
        (by positivity) (by positivity)
    have h25 : (1 / (2 * p.L)) *
        (p.L / (2 * (Real.pi / 4 * Real.erfi (upperBound p m s)))) *
        ((Real.sqrt Real.pi * Real.exp ((upperBound p m s) ^ 2)) ^ 2 /
          (Real.pi ^ 2 / 16 * (Real.erfi (upperBound p m s)) ^ 2)) ≤
        (8 / Real.pi) * (Real.exp 2) ^ 3 *
          ((upperBound p m s) ^ 3 / Real.exp ((upperBound p m s) ^ 2)) := by
      set u := upperBound p m s
      have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
      have hexp_ne : Real.exp (u ^ 2) ≠ 0 := (Real.exp_pos _).ne'
      have hexp2_ne : Real.exp 2 ≠ 0 := (Real.exp_pos _).ne'
      have heq1 : (1 / (2 * p.L)) * (p.L / (2 * (Real.pi / 4 * Real.erfi u))) *
          ((Real.sqrt Real.pi * Real.exp (u ^ 2)) ^ 2 / (Real.pi ^ 2 / 16 * (Real.erfi u) ^ 2)) =
          (16 * Real.sqrt Real.pi ^ 2 / Real.pi ^ 3) *
            ((Real.exp (u ^ 2)) ^ 2 / (Real.erfi u) ^ 3) := by
        rw [mul_pow]; field_simp [hL.ne', hpi_pos.ne', herfi_pos.ne']; ring
      have hle_erfi3 : (2 / (Real.sqrt Real.pi * Real.exp 2) * (Real.exp (u ^ 2) / u)) ^ 3 ≤
          (Real.erfi u) ^ 3 := pow_le_pow_left₀ (by positivity) herfi_lb 3
      have hle2 : (16 * Real.sqrt Real.pi ^ 2 / Real.pi ^ 3) *
          ((Real.exp (u ^ 2)) ^ 2 / (Real.erfi u) ^ 3) ≤
          (16 * Real.sqrt Real.pi ^ 2 / Real.pi ^ 3) *
            ((Real.exp (u ^ 2)) ^ 2 /
              (2 / (Real.sqrt Real.pi * Real.exp 2) * (Real.exp (u ^ 2) / u)) ^ 3) := by gcongr
      have hle4 : Real.sqrt Real.pi ≤ 4 := by
        have hpi4 : Real.pi ≤ 16 := by linarith [Real.pi_le_four]
        nlinarith [Real.sqrt_nonneg Real.pi, hsqrt_pi_sq]
      calc (1 / (2 * p.L)) * (p.L / (2 * (Real.pi / 4 * Real.erfi u))) *
            ((Real.sqrt Real.pi * Real.exp (u ^ 2)) ^ 2 / (Real.pi ^ 2 / 16 * (Real.erfi u) ^ 2))
          ≤ (16 * Real.sqrt Real.pi ^ 2 / Real.pi ^ 3) * ((Real.exp (u ^ 2)) ^ 2 /
              (2 / (Real.sqrt Real.pi * Real.exp 2) * (Real.exp (u ^ 2) / u)) ^ 3) := by linarith
        _ = (2 / Real.pi) * (Real.exp 2) ^ 3 * (u ^ 3 / Real.exp (u ^ 2)) * Real.sqrt Real.pi := by
            rw [← hsqrt_pi_sq]; field_simp [hpi_pos.ne', hsqrt_ne, hexp_ne, hexp2_ne, hfs_pos.ne']
            rw [hsqrt_pi_sq]; ring
        _ ≤ (2 / Real.pi) * (Real.exp 2) ^ 3 * (u ^ 3 / Real.exp (u ^ 2)) * 4 := by gcongr
        _ = (8 / Real.pi) * (Real.exp 2) ^ 3 * (u ^ 3 / Real.exp (u ^ 2)) := by ring
    linarith
  have hsqrt_le := Real.sqrt_le_sqrt hsq_le
  rwa [Real.sqrt_sq hchi_pos.le] at hsqrt_le

private theorem tendsto_neg_mul_dawsonG_atBot :
    Tendsto (fun x : ℝ ↦ (-x) * dawsonG x) atBot (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_dawsonG_sub_asymp 1)
  have herr : Tendsto (fun x : ℝ ↦ (-x) * (dawsonG x - dawsonGAsympSum 1 x)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := max C 0)).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop))
    filter_upwards [hC, eventually_lt_atBot (0 : ℝ)] with x hxC hx
    have hx' : 0 < -x := neg_pos.mpr hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hx']
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hxC
    have h1 : |dawsonG x - dawsonGAsympSum 1 x| ≤ max C 0 * (1 / (-x) ^ 3) :=
      hxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    dsimp only [Function.comp_def]
    calc
      (-x) * |dawsonG x - dawsonGAsympSum 1 x|
        ≤ (-x) * (max C 0 * (1 / (-x) ^ 3)) := by gcongr
      _ = max C 0 / (-x) ^ 2 := by
          rw [show (-x) ^ 3 = (-x) * (-x) ^ 2 by ring]; field_simp [hx'.ne']
  have hmain : ∀ᶠ x : ℝ in atBot, (-x) * dawsonGAsympSum 1 x = 1 / 2 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp only [dawsonGAsympSum_def, Finset.range_one, Finset.sum_singleton, zero_add, pow_one]
    norm_num
    field_simp [hx.ne]
  have heq : (fun x : ℝ ↦ (-x) * dawsonG x) =
      fun x : ℝ ↦ (-x) * dawsonGAsympSum 1 x + (-x) * (dawsonG x - dawsonGAsympSum 1 x) := by
    ext x; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).congr' (EventuallyEq.symm hmain) |>.add herr

private theorem tendsto_sq_mul_dawsonIntH_atBot :
    Tendsto (fun x : ℝ ↦ x ^ 2 * dawsonIntH x) atBot (𝓝 (1 / 16)) := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp (isBigO_dawsonIntH_sub_asymp 1)
  have herr :
      Tendsto (fun x : ℝ ↦ x ^ 2 * (dawsonIntH x - dawsonIntHAsympSum 1 x)) atBot (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      ((tendsto_const_nhds (x := max C 0)).div_atTop
        ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop))
    filter_upwards [hC, eventually_lt_atBot (0 : ℝ)] with x hxC hx
    have hx' : 0 < -x := neg_pos.mpr hx
    rw [Real.norm_eq_abs, abs_mul, abs_sq]
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity)] at hxC
    have h1 : |dawsonIntH x - dawsonIntHAsympSum 1 x| ≤ max C 0 * (1 / (-x) ^ 4) :=
      hxC.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    dsimp only [Function.comp_def]
    calc
      x ^ 2 * |dawsonIntH x - dawsonIntHAsympSum 1 x|
        ≤ (-x) ^ 2 * (max C 0 * (1 / (-x) ^ 4)) := by
          rw [neg_sq]; gcongr
      _ = max C 0 / (-x) ^ 2 := by
          rw [show (-x) ^ 4 = (-x) ^ 2 * (-x) ^ 2 by ring]; field_simp [hx'.ne']
  have hmain : ∀ᶠ x : ℝ in atBot, x ^ 2 * dawsonIntHAsympSum 1 x = 1 / 16 := by
    filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
    simp only [dawsonIntHAsympSum_def, Finset.range_one, Finset.sum_singleton, dawsonHCoeff_zero]
    norm_num
    field_simp [hx.ne]
  have heq : (fun x : ℝ ↦ x ^ 2 * dawsonIntH x) =
      fun x : ℝ ↦
        x ^ 2 * dawsonIntHAsympSum 1 x + x ^ 2 * (dawsonIntH x - dawsonIntHAsympSum 1 x) := by
    ext x; ring
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 / 16 : ℝ))).congr' (EventuallyEq.symm hmain) |>.add herr

/-- For $\bar{\mu} > V_{\mathrm{th}} L$, the linear response coefficient $\chi$ converges as
$\bar{\sigma} \to 0^+$ to `weakFluctLinearResponseLimit p m` (`fast_maf.tex` Section 3.2). -/
theorem tendsto_linearResponse_weakFluct_of_gt {p : LIFNeuron} (hp : p.Admissible) {m : ℝ}
    (hm : p.Vth * p.L < m) :
    Tendsto (fun s : ℝ ↦ linearResponse p m s) (𝓝[>] 0)
      (𝓝 (weakFluctLinearResponseLimit p m)) := by
  have hm_res : p.Vres * p.L < m := by
    have : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
    linarith
  have hL : 0 < p.L := hp.1
  have hA : 0 < m - p.Vth * p.L := sub_pos.mpr hm
  have hB : 0 < m - p.Vres * p.L := sub_pos.mpr hm_res
  have hA' : m - p.L * p.Vth ≠ 0 := by linarith
  have hB' : m - p.L * p.Vres ≠ 0 := by linarith
  have hBA : 0 < (p.Vth - p.Vres) * p.L := mul_pos (sub_pos.mpr hp.2.1) hL
  have hBpA : 0 < 2 * m - (p.Vth + p.Vres) * p.L := by linarith
  have hub_bot : Tendsto (fun s : ℝ ↦ upperBound p m s) (𝓝[>] 0) atBot :=
    tendsto_upperBound_atBot_of_gt hp hm
  have hlb_bot : Tendsto (fun s : ℝ ↦ lowerBound p m s) (𝓝[>] 0) atBot :=
    tendsto_lowerBound_atBot_of_gt hp hm_res
  have hdg_div_s : Tendsto
      (fun s : ℝ ↦ (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s)
      (𝓝[>] 0) (𝓝 ((Real.sqrt p.L / 2) *
        ((p.Vth - p.Vres) * p.L / ((m - p.Vth * p.L) * (m - p.Vres * p.L))))) := by
    have h1 : Tendsto (fun s : ℝ ↦ dawsonG (upperBound p m s) / s)
        (𝓝[>] 0) (𝓝 ((Real.sqrt p.L / (2 * (m - p.Vth * p.L))))) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (Real.sqrt p.L / (m - p.Vth * p.L)) *
            ((-upperBound p m s) * dawsonG (upperBound p m s)) =
          dawsonG (upperBound p m s) / s := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [upperBound_def]
        have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        field_simp [hA.ne', hA', hsqrt0, hs.ne']; ring
      refine Tendsto.congr' hev ?_
      refine tendsto_congr_lim ((tendsto_neg_mul_dawsonG_atBot.comp hub_bot).const_mul
        (Real.sqrt p.L / (m - p.Vth * p.L))) ?_
      field_simp [hA.ne', hA']
    have h2 : Tendsto (fun s : ℝ ↦ dawsonG (lowerBound p m s) / s)
        (𝓝[>] 0) (𝓝 ((Real.sqrt p.L / (2 * (m - p.Vres * p.L))))) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (Real.sqrt p.L / (m - p.Vres * p.L)) *
            ((-lowerBound p m s) * dawsonG (lowerBound p m s)) =
          dawsonG (lowerBound p m s) / s := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [lowerBound_def]
        have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
        field_simp [hB.ne', hB', hsqrt0, hs.ne']; ring
      refine Tendsto.congr' hev ?_
      refine tendsto_congr_lim ((tendsto_neg_mul_dawsonG_atBot.comp hlb_bot).const_mul
        (Real.sqrt p.L / (m - p.Vres * p.L))) ?_
      field_simp [hB.ne', hB']
    have heq : (fun s : ℝ ↦ (dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s) =
        fun s : ℝ ↦ dawsonG (upperBound p m s) / s - dawsonG (lowerBound p m s) / s := by
      ext s; ring
    rw [heq]
    refine tendsto_congr_lim (h1.sub h2) ?_
    field_simp [hA.ne', hB.ne', hA', hB']
    ring
  have hdH_div_s2 : Tendsto
      (fun s : ℝ ↦ (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)
      (𝓝[>] 0)
      (𝓝 ((p.L / 16) * (((p.Vth - p.Vres) * p.L) * (2 * m - (p.Vth + p.Vres) * p.L) /
        ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2)))) := by
    have h1 : Tendsto (fun s : ℝ ↦ dawsonIntH (upperBound p m s) / s ^ 2)
        (𝓝[>] 0) (𝓝 (p.L / (16 * (m - p.Vth * p.L) ^ 2))) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (p.L / (m - p.Vth * p.L) ^ 2) *
            ((upperBound p m s) ^ 2 * dawsonIntH (upperBound p m s)) =
          dawsonIntH (upperBound p m s) / s ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hub_sq : (upperBound p m s) ^ 2 = (m - p.Vth * p.L) ^ 2 / (p.L * s ^ 2) := by
          rw [upperBound_def, div_pow, mul_pow, Real.sq_sqrt hL.le]
          congr 1; ring
        calc
          (p.L / (m - p.Vth * p.L) ^ 2) *
              ((upperBound p m s) ^ 2 * dawsonIntH (upperBound p m s))
            = (p.L / (m - p.Vth * p.L) ^ 2) *
                (((m - p.Vth * p.L) ^ 2 / (p.L * s ^ 2)) * dawsonIntH (upperBound p m s)) := by
              rw [hub_sq]
          _ = dawsonIntH (upperBound p m s) / s ^ 2 := by
              field_simp [hA', hA.ne', hL.ne', hs.ne']
      refine Tendsto.congr' hev ?_
      refine tendsto_congr_lim ((tendsto_sq_mul_dawsonIntH_atBot.comp hub_bot).const_mul
        (p.L / (m - p.Vth * p.L) ^ 2)) ?_
      field_simp [hA.ne', hA']
    have h2 : Tendsto (fun s : ℝ ↦ dawsonIntH (lowerBound p m s) / s ^ 2)
        (𝓝[>] 0) (𝓝 (p.L / (16 * (m - p.Vres * p.L) ^ 2))) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (p.L / (m - p.Vres * p.L) ^ 2) *
            ((lowerBound p m s) ^ 2 * dawsonIntH (lowerBound p m s)) =
          dawsonIntH (lowerBound p m s) / s ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        have hlb_sq : (lowerBound p m s) ^ 2 = (m - p.Vres * p.L) ^ 2 / (p.L * s ^ 2) := by
          rw [lowerBound_def, div_pow, mul_pow, Real.sq_sqrt hL.le]
          congr 1; ring
        calc
          (p.L / (m - p.Vres * p.L) ^ 2) *
              ((lowerBound p m s) ^ 2 * dawsonIntH (lowerBound p m s))
            = (p.L / (m - p.Vres * p.L) ^ 2) *
                (((m - p.Vres * p.L) ^ 2 / (p.L * s ^ 2)) * dawsonIntH (lowerBound p m s)) := by
              rw [hlb_sq]
          _ = dawsonIntH (lowerBound p m s) / s ^ 2 := by
              field_simp [hB', hB.ne', hL.ne', hs.ne']
      refine Tendsto.congr' hev ?_
      refine tendsto_congr_lim ((tendsto_sq_mul_dawsonIntH_atBot.comp hlb_bot).const_mul
        (p.L / (m - p.Vres * p.L) ^ 2)) ?_
      field_simp [hB.ne', hB']
    have heq :
        (fun s : ℝ ↦ (dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2) =
        fun s : ℝ ↦
          dawsonIntH (upperBound p m s) / s ^ 2 - dawsonIntH (lowerBound p m s) / s ^ 2 := by
      ext s; ring
    rw [heq]
    refine tendsto_congr_lim (h1.sub h2) ?_
    field_simp [hA.ne', hB.ne', hA', hB']
    ring
  have hrate := tendsto_firingRate_weakFluct_of_gt hp hm
  set R_den : ℝ :=
    (p.L / 16) * (((p.Vth - p.Vres) * p.L) * (2 * m - (p.Vth + p.Vres) * p.L) /
      ((m - p.Vth * p.L) ^ 2 * (m - p.Vres * p.L) ^ 2))
  have hR_den_pos : 0 < R_den := by dsimp [R_den]; positivity
  have hsq_lim : Tendsto (fun s : ℝ ↦ (linearResponse p m s) ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / (2 * p.L)) * weakFluctFiringRateLimit p m *
        (((Real.sqrt p.L / 2) *
          ((p.Vth - p.Vres) * p.L / ((m - p.Vth * p.L) * (m - p.Vres * p.L)))) ^ 2 / R_den))) := by
    have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
        (1 / (2 * p.L)) * firingRate p m s *
          (((dawsonG (upperBound p m s) - dawsonG (lowerBound p m s)) / s) ^ 2 /
            ((dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s)) / s ^ 2)) =
        (linearResponse p m s) ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      rw [linearResponse_eq_closedForm hp m hs, mul_pow,
        div_pow s (firingStd p m s) 2, firingStd_sq hp m hs, firingVar_def, varISI_def]
      have hsqrt_sq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
      have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hL).ne'
      have hrate0 : firingRate p m s ≠ 0 := (firingRate_pos hp m hs).ne'
      have hdH0 : dawsonIntH (upperBound p m s) - dawsonIntH (lowerBound p m s) ≠ 0 :=
        (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp m hs))).ne'
      field_simp [hs.ne', hL.ne', hsqrt0, hrate0, hdH0]
      rw [hsqrt_sq]; ring
    refine Tendsto.congr' hev ?_
    exact ((tendsto_const_nhds (x := (1 / (2 * p.L)))).mul hrate).mul
      ((hdg_div_s.pow 2).div hdH_div_s2 hR_den_pos.ne')
  have hlim_eq :
      (1 / (2 * p.L)) * weakFluctFiringRateLimit p m *
        (((Real.sqrt p.L / 2) *
          ((p.Vth - p.Vres) * p.L / ((m - p.Vth * p.L) * (m - p.Vres * p.L)))) ^ 2 / R_den) =
      (weakFluctLinearResponseLimit p m) ^ 2 := by
    rw [weakFluctLinearResponseLimit_def]
    simp only [not_le.mpr hm, ↓reduceIte, mul_pow]
    have hmu_nn : 0 ≤ weakFluctFiringRateLimit p m := by
      rw [weakFluctFiringRateLimit_def]
      simp only [not_le.mpr hm, ↓reduceIte]
      have hlog_neg : Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) < 0 := by
        apply Real.log_neg (div_pos hA hB)
        rw [div_lt_one hB]
        have : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
        linarith
      have : 0 < (1 / p.L) * (-Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L))) :=
        mul_pos (one_div_pos.mpr hL) (neg_pos.mpr hlog_neg)
      have hden : 0 < p.Tref - (1 / p.L) * Real.log ((m - p.Vth * p.L) / (m - p.Vres * p.L)) := by
        linarith [hp.2.2]
      exact (one_div_pos.mpr hden).le
    rw [Real.sq_sqrt (div_nonneg zero_le_two hL.le),
      Real.sq_sqrt (mul_nonneg hmu_nn (div_nonneg hBA.le hBpA.le))]
    dsimp [R_den]
    have hsqrt_sq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hL.le
    rw [div_pow, hsqrt_sq]
    have hBA' : p.Vth - p.Vres ≠ 0 := (sub_pos.mpr hp.2.1).ne'
    have hBpA' : m * 2 - p.L * (p.Vth + p.Vres) ≠ 0 := by linarith
    field_simp [hL.ne', hA.ne', hB.ne', hA', hB', hBA', hBpA', hBpA.ne']
    ring
  rw [hlim_eq] at hsq_lim
  have hsqrt_lim :=
    (Real.continuous_sqrt.tendsto ((weakFluctLinearResponseLimit p m) ^ 2)).comp hsq_lim
  have hlim_nonneg : 0 ≤ weakFluctLinearResponseLimit p m := by
    rw [weakFluctLinearResponseLimit_def]
    simp only [not_le.mpr hm, ↓reduceIte]
    positivity
  rw [Real.sqrt_sq hlim_nonneg] at hsqrt_lim
  refine hsqrt_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp [Function.comp_def]
  exact Real.sqrt_sq (linearResponse_pos hp m hs).le

/-- Unified weak-fluctuation limit of $\chi(\bar{\mu}, \bar{\sigma})$ as $\bar{\sigma} \to 0^+$
for all $\bar{\mu} \in \mathbb{R}$ (`fast_maf.tex` Section 3.2). -/
theorem tendsto_linearResponse_weakFluct {p : LIFNeuron} (hp : p.Admissible) (m : ℝ) :
    Tendsto (fun s : ℝ ↦ linearResponse p m s) (𝓝[>] 0)
      (𝓝 (weakFluctLinearResponseLimit p m)) := by
  rcases lt_trichotomy m (p.Vth * p.L) with hlt | rfl | hgt
  · rw [weakFluctLinearResponseLimit_def]; simp only [hlt.le, ↓reduceIte]
    exact tendsto_linearResponse_weakFluct_of_lt hp hlt
  · rw [weakFluctLinearResponseLimit_def]; simp only [le_rfl, ↓reduceIte]
    have hth : p.Vres * p.L < p.Vth * p.L := mul_lt_mul_of_pos_right hp.2.1 hp.1
    have hdH_lim : Tendsto
        (fun s : ℝ ↦ dawsonIntH (upperBound p (p.Vth * p.L) s) -
          dawsonIntH (lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) (𝓝 (dawsonIntH 0)) := by
      have hub : ∀ s : ℝ, upperBound p (p.Vth * p.L) s = 0 := fun s ↦ by simp [upperBound_def]
      simp only [hub]
      simpa using (tendsto_const_nhds (x := dawsonIntH 0)).sub
        (tendsto_dawsonIntH_atBot.comp (tendsto_lowerBound_atBot_of_gt hp hth))
    have hdg_lim : Tendsto
        (fun s : ℝ ↦ dawsonG (upperBound p (p.Vth * p.L) s) -
          dawsonG (lowerBound p (p.Vth * p.L) s))
        (𝓝[>] 0) (𝓝 (dawsonG 0)) := by
      have hub : ∀ s : ℝ, upperBound p (p.Vth * p.L) s = 0 := fun s ↦ by simp [upperBound_def]
      simp only [hub]
      have hg_bot : Tendsto dawsonG atBot (𝓝 0) := by
        refine squeeze_zero_norm' ?_
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (Tendsto.const_mul_atTop two_pos tendsto_neg_atBot_atTop))
        filter_upwards [eventually_lt_atBot (0 : ℝ)] with x hx
        rw [Real.norm_of_nonneg (dawsonG_pos x).le]
        convert (dawsonG_lt_inv_two_mul_neg hx).le using 2
        ring
      simpa using (tendsto_const_nhds (x := dawsonG 0)).sub
        (hg_bot.comp (tendsto_lowerBound_atBot_of_gt hp hth))
    have hsq_lim : Tendsto (fun s : ℝ ↦ (linearResponse p (p.Vth * p.L) s) ^ 2)
        (𝓝[>] 0) (𝓝 0) := by
      have hev : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
          (1 / (2 * p.L)) * firingRate p (p.Vth * p.L) s *
            ((dawsonG (upperBound p (p.Vth * p.L) s) -
                dawsonG (lowerBound p (p.Vth * p.L) s)) ^ 2 /
              (dawsonIntH (upperBound p (p.Vth * p.L) s) -
                dawsonIntH (lowerBound p (p.Vth * p.L) s))) =
          (linearResponse p (p.Vth * p.L) s) ^ 2 := by
        filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
        rw [linearResponse_eq_closedForm hp (p.Vth * p.L) hs, mul_pow,
          div_pow s (firingStd p (p.Vth * p.L) s) 2,
          firingStd_sq hp (p.Vth * p.L) hs, firingVar_def, varISI_def]
        have hsqrt_sq : Real.sqrt p.L ^ 2 = p.L := Real.sq_sqrt hp.1.le
        have hsqrt0 : Real.sqrt p.L ≠ 0 := (Real.sqrt_pos.mpr hp.1).ne'
        have hrate0 : firingRate p (p.Vth * p.L) s ≠ 0 :=
          (firingRate_pos hp (p.Vth * p.L) hs).ne'
        have hdH0 : dawsonIntH (upperBound p (p.Vth * p.L) s) -
            dawsonIntH (lowerBound p (p.Vth * p.L) s) ≠ 0 :=
          (sub_pos.mpr (strictMono_dawsonIntH (lowerBound_lt_upperBound hp (p.Vth * p.L) hs))).ne'
        field_simp [hs.ne', hp.1.ne', hsqrt0, hrate0, hdH0]
        rw [hsqrt_sq]; ring
      refine Tendsto.congr' hev ?_
      simpa using ((tendsto_const_nhds (x := (1 / (2 * p.L)))).mul
        (tendsto_firingRate_weakFluct_at_threshold hp)).mul
        ((hdg_lim.pow 2).div hdH_lim (dawsonIntH_pos 0).ne')
    have hsqrt_lim := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
    rw [Real.sqrt_zero] at hsqrt_lim
    refine hsqrt_lim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    dsimp [Function.comp_def]
    exact Real.sqrt_sq (linearResponse_pos hp (p.Vth * p.L) hs).le
  · exact tendsto_linearResponse_weakFluct_of_gt hp hgt

end Papers.arxiv_2212_01480


module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leila Gholizadeh Zivlaei and Angelo B.
   Mingarelli, "On the basic theory of some generalized and fractional derivatives",
   arXiv:2204.12450, https://arxiv.org/abs/2204.12450. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4 (licensed under
   Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2204_12450.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Generalized Integral, Mean Value Theorems, and Fundamental Theorem of Calculus

Generalized mean value theorems, generalized Cauchy mean value theorem, Rolle's theorem, the
generalized `p`-integral, both parts of the generalized Fundamental Theorem of Calculus, and
generalized integration by parts for `p`-derivatives on `ℝ`, following Section 4 of Zivlaei and
Mingarelli, *On the basic theory of some generalized and fractional derivatives*
(`arXiv:2204.12450`).

## Main declarations

- **Generalized Mean Value & Rolle's Theorems (`\ref{cor3.6}`, `\ref{th2.6y}`)**:
  `Papers.«arxiv-2204.12450».exists_pDeriv_mvt_of_deriv_ne_zero`,
  `HasHypHOn.exists_pDeriv_mvt_of_deriv_ne_zero`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_cauchy_mvt`, `HasHypHOn.exists_pDeriv_cauchy_mvt`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_cauchy_mvt_of_hasHypHOn`,
  `Papers.«arxiv-2204.12450».exists_pDeriv_eq_zero_of_eq`, `HasHypHOn.exists_pDeriv_eq_zero_of_eq`,
  and `Papers.«arxiv-2204.12450».exists_pDeriv_eq_zero_of_eq_of_deriv_ne_zero`.
- **Generalized Integral (`\ref{defx1}`)**: `Papers.«arxiv-2204.12450».pIntegral`,
  `pIntegral_def`, `pIntegral_self`, `pIntegral_zero`, `pIntegral_const_mul`, `pIntegral_neg`,
  `pIntegral_add`, `pIntegral_sub`, `pIntegral_symm`, `pIntegral_add_adjacent_intervals`,
  `pIntegral_congr`, `pIntegral_congr_Ioo`, and `continuousOn_pIntegral`.
- **Generalized FTC Part 1 (`\ref{th3.5}`)**:
  `Papers.«arxiv-2204.12450».hasPDerivAt_pIntegral_of_continuousAt`,
  `Papers.«arxiv-2204.12450».hasPDerivAt_pIntegral`, `Papers.«arxiv-2204.12450».pDeriv_pIntegral`,
  `HasHypHAt.hasPDerivAt_pIntegral_of_continuousAt`, `HasHypHAt.hasPDerivAt_pIntegral`, and
  `HasHypHAt.pDeriv_pIntegral`.
- **Generalized FTC Part 2 (`\ref{th3.8}`)**:
  `Papers.«arxiv-2204.12450».pIntegral_pDeriv_eq_sub_of_mem_Icc`,
  `Papers.«arxiv-2204.12450».pIntegral_pDeriv_eq_sub`, and `HasHypHOn.pIntegral_pDeriv_eq_sub`.
- **Generalized Integration by Parts (Section 4 Corollary)**:
  `Papers.«arxiv-2204.12450».pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul_of_mem_Icc`,
  `Papers.«arxiv-2204.12450».pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul`,
  `Papers.«arxiv-2204.12450».pIntegral_mul_pDeriv_eq_sub_of_mem_Icc`, and
  `Papers.«arxiv-2204.12450».pIntegral_mul_pDeriv_eq_sub`.

## Source correspondence

* `main.tex`: Section 4 (`\ref{cor3.6}`, `\ref{th2.6y}`, Rolle's
  theorem, `\ref{defx1}`, `\ref{th3.5}`, `\ref{th3.8}`, and the Integration by Parts Corollary).
-/

@[expose] public section

namespace Papers.arxiv_2204_12450

open Filter Set MeasureTheory
open scoped Topology

/-! ### 1. Stronger Generalized Mean Value Theorem and Reduction Helper -/

private lemma hasDerivAt_of_hasPDerivAt_sol {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    {sol s : ℝ → ℝ} (hp0 : p t 0 = t) (hpk : deriv (p t) 0 ≠ 0)
    (hslope_p : Tendsto (fun h : ℝ ↦ (p t h - t) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (p t) 0)))
    (hf : HasPDerivAt p f L t) (hsol_tend : Tendsto sol (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hsol_eq : ∀ᶠ ε in 𝓝[>] (0 : ℝ), p t (sol ε) = t + s ε)
    (hs_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), s ε ≠ 0) :
    Tendsto (fun ε : ℝ ↦ (f (t + s ε) - f t) / s ε) (𝓝[>] (0 : ℝ)) (𝓝 (L / deriv (p t) 0)) := by
  have hsol_ne : ∀ᶠ ε in 𝓝[>] (0 : ℝ), sol ε ≠ 0 := by
    filter_upwards [hsol_eq, hs_ne] with ε hε hs hzero
    rw [hzero, hp0] at hε
    exact hs (add_left_cancel (hε.symm.trans (add_zero t).symm))
  have hsol_within : Tendsto sol (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hsol_tend, hsol_ne⟩
  have hinv_ratio :
      Tendsto (fun ε : ℝ ↦ sol ε / s ε) (𝓝[>] (0 : ℝ)) (𝓝 (deriv (p t) 0)⁻¹) := by
    have hp_sol := (hslope_p.comp hsol_within).inv₀ hpk
    refine hp_sol.congr' ?_
    filter_upwards [hsol_eq] with ε hε
    simp [Function.comp_apply, hε, inv_div]
  have hf_sol := (hasPDerivAt_iff p f L t).mp hf |>.comp hsol_within
  rw [div_eq_mul_inv]
  refine (hf_sol.mul hinv_ratio).congr' ?_
  filter_upwards [hsol_eq, hsol_ne, hs_ne] with ε hε hsol_nz hs_nz
  simp only [Function.comp_apply, hε]
  rw [div_mul_div_cancel₀ hsol_nz]

private lemma hasDerivAt_of_hasPDerivAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {L t : ℝ}
    (hp : HasHypHAt p t) (hpk : deriv (p t) 0 ≠ 0) (hf : HasPDerivAt p f L t) :
    HasDerivAt f (L / deriv (p t) 0) t := by
  obtain ⟨hPlus, hMinus, hhP_tend, hhM_tend, hhP_eq, hhM_eq⟩ := hp.exists_sol_plus_minus
  have hp0 : p t 0 = t := hp.eq_self
  have hslope_p : Tendsto (fun h : ℝ ↦ (p t h - t) / h) (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (p t) 0)) := by
    refine (hasDerivAt_iff_tendsto_slope.mp hp.hasDerivAt).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h _
    simp [slope_def_field, hp0]
  have hright_eps :
      Tendsto (fun ε : ℝ ↦ (f (t + ε) - f t) / ε) (𝓝[>] (0 : ℝ)) (𝓝 (L / deriv (p t) 0)) :=
    hasDerivAt_of_hasPDerivAt_sol hp0 hpk hslope_p hf hhP_tend hhP_eq
      (eventually_nhdsWithin_of_forall fun _ hpos ↦ ne_of_gt hpos)
  have hleft_eps :
      Tendsto (fun ε : ℝ ↦ (f (t + -ε) - f t) / (-ε)) (𝓝[>] (0 : ℝ)) (𝓝 (L / deriv (p t) 0)) :=
    hasDerivAt_of_hasPDerivAt_sol hp0 hpk hslope_p hf hhM_tend
      (hhM_eq.mono fun _ hε ↦ by simpa [sub_eq_add_neg] using hε)
      (eventually_nhdsWithin_of_forall fun _ hpos ↦ neg_ne_zero.mpr (ne_of_gt hpos))
  refine hasDerivAt_iff_tendsto_slope.mpr ?_
  rw [← nhdsLT_sup_nhdsGT t, tendsto_sup]
  refine ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun y : ℝ ↦ t - y) t := by fun_prop
    have hsub : Tendsto (fun y : ℝ ↦ t - y) (𝓝[<] t) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.mpr hy⟩
    refine (hleft_eps.comp hsub).congr ?_
    intro y
    simp only [Function.comp_apply, slope_def_field]
    ring_nf
  · have hc : ContinuousAt (fun y : ℝ ↦ y - t) t := by fun_prop
    have hsub : Tendsto (fun y : ℝ ↦ y - t) (𝓝[>] t) (𝓝[>] (0 : ℝ)) :=
      tendsto_nhdsWithin_iff.mpr ⟨by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds,
        eventually_nhdsWithin_of_forall fun _ hy ↦ sub_pos.mpr hy⟩
    refine (hright_eps.comp hsub).congr ?_
    intro y
    simp only [Function.comp_apply, slope_def_field]
    ring_nf

/-- Generalized Mean Value Theorem when `deriv (p t) 0 ≠ 0` on `(a, b)`: if `a < b`, `p` satisfies
Hypothesis `(H)` with `deriv (p t) 0 ≠ 0` on `Set.Ioo a b`, `f` is continuous on `Set.Icc a b`,
and `f` is `p`-differentiable on `Set.Ioo a b`, then there exists `c ∈ Set.Ioo a b` such that
`pDeriv p f c = ((f b - f a) / (b - a)) * deriv (p c) 0`. -/
theorem exists_pDeriv_mvt_of_deriv_ne_zero {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ t ∈ Set.Ioo a b, deriv (p t) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hf : PDifferentiableOn p f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = ((f b - f a) / (b - a)) * deriv (p c) 0 := by
  have hderiv : ∀ x ∈ Set.Ioo a b, HasDerivAt f (pDeriv p f x / deriv (p x) 0) x :=
    fun x hx ↦ hasDerivAt_of_hasPDerivAt (hp x hx) (hp_nz x hx)
      (pDifferentiableAt_hasPDerivAt (hf x hx))
  obtain ⟨c, hc, hslope⟩ :=
    exists_hasDerivAt_eq_slope f (fun x ↦ pDeriv p f x / deriv (p x) 0) hab hfc hderiv
  exact ⟨c, hc, (div_eq_iff (hp_nz c hc)).mp hslope⟩

/-- Dot-notation version of `exists_pDeriv_mvt_of_deriv_ne_zero` taking `HasHypHOn p (Set.Ioo a b)`
first. -/
theorem HasHypHOn.exists_pDeriv_mvt_of_deriv_ne_zero {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hp : HasHypHOn p (Set.Ioo a b)) (hab : a < b)
    (hp_nz : ∀ t ∈ Set.Ioo a b, deriv (p t) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hf : PDifferentiableOn p f (Set.Ioo a b)) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = ((f b - f a) / (b - a)) * deriv (p c) 0 :=
  Papers.arxiv_2204_12450.exists_pDeriv_mvt_of_deriv_ne_zero hab hp hp_nz hfc hf

/-! ### 2. Generalized Cauchy Mean Value Theorem and Rolle's Theorem -/

/-- Generalized Rolle's theorem under Hypothesis `(H)` on `Set.Ioo a b`: if `a < b`, `f` is
continuous on `Set.Icc a b`, `f` is `p`-differentiable on `Set.Ioo a b`, and `f a = f b`, then
there exists `c ∈ Set.Ioo a b` such that `pDeriv p f c = 0` (without requiring
`deriv (p t) 0 ≠ 0`). -/
theorem exists_pDeriv_eq_zero_of_eq {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : HasHypHOn p (Set.Ioo a b))
    (hfc : ContinuousOn f (Set.Icc a b)) (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = 0 := by
  obtain ⟨c, hc, hmv⟩ := hp.exists_hasPDerivAt_mvt_deriv hab hfc hf
  exact ⟨c, hc, by simp [hmv, hfab]⟩

/-- Dot-notation version of `exists_pDeriv_eq_zero_of_eq` taking `HasHypHOn p (Set.Ioo a b)`
first. -/
theorem HasHypHOn.exists_pDeriv_eq_zero_of_eq {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hp : HasHypHOn p (Set.Ioo a b)) (hab : a < b)
    (hfc : ContinuousOn f (Set.Icc a b)) (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = 0 :=
  Papers.arxiv_2204_12450.exists_pDeriv_eq_zero_of_eq hab hp hfc hf hfab

private lemma pDeriv_sub_sub_const_mul_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a k c : ℝ}
    (hf : PDifferentiableAt p f c) (hg : PDifferentiableAt p g c) :
    pDeriv p (fun t ↦ f t - f a - k * (g t - g a)) c = pDeriv p f c - k * pDeriv p g c := by
  have h1 : pDeriv p (fun t ↦ f t - f a) c = pDeriv p f c := by
    simpa [pDeriv_const] using pDeriv_sub hf (pDifferentiableAt_const p (f a) c)
  have h2 : pDeriv p (fun t ↦ k * (g t - g a)) c = k * pDeriv p g c := by
    have hg_sub : pDeriv p (fun t ↦ g t - g a) c = pDeriv p g c := by
      simpa [pDeriv_const] using pDeriv_sub hg (pDifferentiableAt_const p (g a) c)
    rw [pDeriv_const_mul (pDifferentiableAt_sub hg (pDifferentiableAt_const p (g a) c)) k, hg_sub]
  rw [pDeriv_sub (pDifferentiableAt_sub hf (pDifferentiableAt_const p (f a) c))
    (pDifferentiableAt_const_mul (pDifferentiableAt_sub hg (pDifferentiableAt_const p (g a) c)) k),
    h1, h2]

/-- Generalized Cauchy Mean Value Theorem when `deriv (p t) 0 ≠ 0` on `Set.Ioo a b`: under
Hypothesis `(H)` on `Set.Ioo a b`, continuity of `f` and `g` on `Set.Icc a b`,
`p`-differentiability of `f` and `g` on `Set.Ioo a b`, and `pDeriv p g t ≠ 0` on `Set.Ioo a b`, we
have `g b ≠ g a` and there exists `c ∈ Set.Ioo a b` such that
`(f b - f a) / (g b - g a) = pDeriv p f c / pDeriv p g c`. -/
theorem exists_pDeriv_cauchy_mvt {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ t ∈ Set.Ioo a b, deriv (p t) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hg_nz : ∀ t ∈ Set.Ioo a b, pDeriv p g t ≠ 0) :
    g b ≠ g a ∧
      ∃ c ∈ Set.Ioo a b, (f b - f a) / (g b - g a) = pDeriv p f c / pDeriv p g c := by
  have hgb_ne : g b ≠ g a := by
    intro hgb_eq
    obtain ⟨c, hc, hmv⟩ := exists_pDeriv_mvt_of_deriv_ne_zero hab hp hp_nz hgc hg
    have hc0 : pDeriv p g c = 0 := by simp [hmv, hgb_eq]
    exact hg_nz c hc hc0
  refine ⟨hgb_ne, ?_⟩
  let k : ℝ := (f b - f a) / (g b - g a)
  let h : ℝ → ℝ := fun t ↦ f t - f a - k * (g t - g a)
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (hfc.sub continuousOn_const).sub
      (continuousOn_const.mul (hgc.sub continuousOn_const))
  have hh_diff : PDifferentiableOn p h (Set.Ioo a b) := fun t ht ↦
    pDifferentiableAt_sub (pDifferentiableAt_sub (hf t ht) (pDifferentiableAt_const p (f a) t))
      (pDifferentiableAt_const_mul
        (pDifferentiableAt_sub (hg t ht) (pDifferentiableAt_const p (g a) t)) k)
  obtain ⟨c, hc, hmv⟩ := exists_pDeriv_mvt_of_deriv_ne_zero hab hp hp_nz hh_cont hh_diff
  have hha : h a = 0 := by simp [h]
  have hhb : h b = 0 := by
    simp only [h, k, div_mul_cancel₀ _ (sub_ne_zero.mpr hgb_ne)]
    ring
  have hhc0 : pDeriv p h c = 0 := by simpa [hha, hhb] using hmv
  rw [pDeriv_sub_sub_const_mul_sub (hf c hc) (hg c hc), sub_eq_zero] at hhc0
  exact ⟨c, hc, (eq_div_iff (hg_nz c hc)).mpr hhc0.symm⟩

/-- Dot-notation version of `exists_pDeriv_cauchy_mvt` taking `HasHypHOn p (Set.Ioo a b)`
first. -/
theorem HasHypHOn.exists_pDeriv_cauchy_mvt {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hp : HasHypHOn p (Set.Ioo a b)) (hab : a < b)
    (hp_nz : ∀ t ∈ Set.Ioo a b, deriv (p t) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hg_nz : ∀ t ∈ Set.Ioo a b, pDeriv p g t ≠ 0) :
    g b ≠ g a ∧
      ∃ c ∈ Set.Ioo a b, (f b - f a) / (g b - g a) = pDeriv p f c / pDeriv p g c :=
  Papers.arxiv_2204_12450.exists_pDeriv_cauchy_mvt hab hp hp_nz hfc hgc hf hg hg_nz

/-- Generalized Cauchy Mean Value Theorem under Hypothesis `(H)` on `Set.Ioo a b` without
assuming `deriv (p t) 0 ≠ 0`. -/
theorem exists_pDeriv_cauchy_mvt_of_hasHypHOn {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : HasHypHOn p (Set.Ioo a b))
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hg_nz : ∀ t ∈ Set.Ioo a b, pDeriv p g t ≠ 0) :
    g b ≠ g a ∧
      ∃ c ∈ Set.Ioo a b, (f b - f a) / (g b - g a) = pDeriv p f c / pDeriv p g c := by
  have hgb_ne : g b ≠ g a := by
    intro hgb_eq
    obtain ⟨c, hc, hc0⟩ := exists_pDeriv_eq_zero_of_eq hab hp hgc hg hgb_eq.symm
    exact hg_nz c hc hc0
  refine ⟨hgb_ne, ?_⟩
  let k : ℝ := (f b - f a) / (g b - g a)
  let h : ℝ → ℝ := fun t ↦ f t - f a - k * (g t - g a)
  have hh_cont : ContinuousOn h (Set.Icc a b) :=
    (hfc.sub continuousOn_const).sub
      (continuousOn_const.mul (hgc.sub continuousOn_const))
  have hh_diff : PDifferentiableOn p h (Set.Ioo a b) := fun t ht ↦
    pDifferentiableAt_sub (pDifferentiableAt_sub (hf t ht) (pDifferentiableAt_const p (f a) t))
      (pDifferentiableAt_const_mul
        (pDifferentiableAt_sub (hg t ht) (pDifferentiableAt_const p (g a) t)) k)
  have hha : h a = 0 := by simp [h]
  have hhb : h b = 0 := by
    simp only [h, k, div_mul_cancel₀ _ (sub_ne_zero.mpr hgb_ne)]
    ring
  obtain ⟨c, hc, hhc0⟩ := exists_pDeriv_eq_zero_of_eq hab hp hh_cont hh_diff (by rw [hha, hhb])
  rw [pDeriv_sub_sub_const_mul_sub (hf c hc) (hg c hc), sub_eq_zero] at hhc0
  exact ⟨c, hc, (eq_div_iff (hg_nz c hc)).mpr hhc0.symm⟩

/-- Rolle's theorem deduced from `exists_pDeriv_cauchy_mvt` with `g = id` when
`deriv (p t) 0 ≠ 0` on `Set.Ioo a b`. -/
theorem exists_pDeriv_eq_zero_of_eq_of_deriv_ne_zero {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ t ∈ Set.Ioo a b, deriv (p t) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hf : PDifferentiableOn p f (Set.Ioo a b))
    (hfab : f a = f b) :
    ∃ c ∈ Set.Ioo a b, pDeriv p f c = 0 := by
  have hid_has : ∀ t ∈ Set.Ioo a b, HasPDerivAt p id (deriv (p t) 0) t := fun t ht ↦ by
    simpa using hasPDerivAt_comp_hasDerivAt (hp t ht).eq_self (hp t ht).hasDerivAt (hasDerivAt_id t)
  have hid_diff : PDifferentiableOn p id (Set.Ioo a b) :=
    fun t ht ↦ hasPDerivAt_pDifferentiableAt (hid_has t ht)
  have hid_nz : ∀ t ∈ Set.Ioo a b, pDeriv p id t ≠ 0 := fun t ht ↦ by
    rw [hasPDerivAt_pDeriv_eq (hid_has t ht)]
    exact hp_nz t ht
  obtain ⟨-, c, hc, hratio⟩ := exists_pDeriv_cauchy_mvt hab hp hp_nz hfc continuousOn_id hf
    hid_diff hid_nz
  rw [hfab, sub_self, zero_div, eq_comm, div_eq_zero_iff] at hratio
  exact ⟨c, hc, hratio.resolve_right (hid_nz c hc)⟩

/-! ### 3. Generalized Integral and Basic API -/

/-- The generalized `p`-integral of `f` from `a` to `t`, defined as
`∫ x in a..t, f x / deriv (p x) 0` (defaults to `0` when the integrand is not interval
integrable). -/
noncomputable def pIntegral (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ x in a..t, f x / deriv (p x) 0

/-- Definitional formula for `pIntegral`. -/
theorem pIntegral_def (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a t : ℝ) :
    pIntegral p f a t = ∫ x in a..t, f x / deriv (p x) 0 := rfl

/-- The generalized `p`-integral over a degenerate interval `[a, a]` vanishes. -/
@[simp]
theorem pIntegral_self (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a : ℝ) :
    pIntegral p f a a = 0 := by
  simp [pIntegral]

/-- The generalized `p`-integral of the zero function vanishes. -/
@[simp]
theorem pIntegral_zero (p : ℝ → ℝ → ℝ) (a b : ℝ) :
    pIntegral p (fun _ ↦ 0) a b = 0 := by
  simp [pIntegral]

/-- Reversing endpoints negates the generalized `p`-integral. -/
theorem pIntegral_symm (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    pIntegral p f b a = -pIntegral p f a b :=
  intervalIntegral.integral_symm a b

/-- Negation pulls out of the generalized `p`-integral. -/
theorem pIntegral_neg (p : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    pIntegral p (fun x ↦ -f x) a b = -pIntegral p f a b := by
  simp [pIntegral, neg_div, intervalIntegral.integral_neg]

/-- Scalar multiplication pulls out of the generalized `p`-integral. -/
theorem pIntegral_const_mul (p : ℝ → ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) (a b : ℝ) :
    pIntegral p (fun x ↦ c * f x) a b = c * pIntegral p f a b := by
  simp [pIntegral, mul_div_assoc, intervalIntegral.integral_const_mul]

/-- Additivity of the generalized `p`-integral for interval integrable `f · / deriv (p ·) 0` and
`g · / deriv (p ·) 0`. -/
theorem pIntegral_add {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b)
    (hg : IntervalIntegrable (fun x ↦ g x / deriv (p x) 0) volume a b) :
    pIntegral p (fun x ↦ f x + g x) a b = pIntegral p f a b + pIntegral p g a b := by
  simp only [pIntegral, add_div]
  exact intervalIntegral.integral_add hf hg

/-- Subtraction linearity of the generalized `p`-integral for interval integrable
`f · / deriv (p ·) 0` and `g · / deriv (p ·) 0`. -/
theorem pIntegral_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b)
    (hg : IntervalIntegrable (fun x ↦ g x / deriv (p x) 0) volume a b) :
    pIntegral p (fun x ↦ f x - g x) a b = pIntegral p f a b - pIntegral p g a b := by
  simp only [pIntegral, sub_div]
  exact intervalIntegral.integral_sub hf hg

/-- Additivity of the generalized `p`-integral over adjacent intervals. -/
theorem pIntegral_add_adjacent_intervals {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b c : ℝ}
    (hab : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b)
    (hbc : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume b c) :
    pIntegral p f a b + pIntegral p f b c = pIntegral p f a c :=
  intervalIntegral.integral_add_adjacent_intervals hab hbc

/-- Congruence for `pIntegral` when `f` and `g` agree on `Set.uIcc a b`. -/
theorem pIntegral_congr {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hfg : Set.EqOn f g (Set.uIcc a b)) :
    pIntegral p f a b = pIntegral p g a b :=
  intervalIntegral.integral_congr fun _ hx ↦ by rw [hfg hx]

/-- Congruence for `pIntegral` when `a ≤ b` and `f` and `g` agree on the open interval
`Set.Ioo a b`. -/
theorem pIntegral_congr_Ioo {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfg : Set.EqOn f g (Set.Ioo a b)) :
    pIntegral p f a b = pIntegral p g a b := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · refine intervalIntegral.integral_congr_ae ?_
    have hnot_b : ∀ᵐ x ∂volume, x ≠ b := by
      simp [ae_iff]
    filter_upwards [hnot_b] with x hxb hx_mem
    have hx_Ioc : x ∈ Set.Ioc a b := by simpa [Set.uIoc_of_le hab] using hx_mem
    have hx_Ioo : x ∈ Set.Ioo a b := ⟨hx_Ioc.1, lt_of_le_of_ne hx_Ioc.2 hxb⟩
    rw [hfg hx_Ioo]

private lemma intervalIntegrable_div_deriv_of_continuousOn {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b := by
  simpa [div_eq_mul_inv] using hp_int.continuousOn_mul hf

/-- Continuity of `t ↦ pIntegral p f a t` on `Set.Icc a b` when `a ≤ b`, `f` is continuous on
`Set.Icc a b`, and `(deriv (p ·) 0)⁻¹` is interval integrable on `[a, b]`. -/
theorem continuousOn_pIntegral {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hfc : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    ContinuousOn (pIntegral p f a) (Set.Icc a b) := by
  have hint := intervalIntegrable_div_deriv_of_continuousOn (by rwa [Set.uIcc_of_le hab]) hp_int
  have hcont : ContinuousOn (fun t ↦ ∫ x in a..t, f x / deriv (p x) 0) (Set.Icc a b) := by
    simpa [Set.uIcc_of_le hab] using
      intervalIntegral.continuousOn_primitive_interval' hint Set.left_mem_uIcc
  exact hcont

/-! ### 4. Generalized Fundamental Theorem of Calculus -/

/-- Generalized Fundamental Theorem of Calculus (Part 1, `ContinuousAt` form): if
`t ∈ Set.Ioo a b`, `p t 0 = t`, `p t` is differentiable at `0` with `deriv (p t) 0 ≠ 0`,
`x ↦ deriv (p x) 0` is continuous at `t`, `f` is continuous at `t`, and
`x ↦ f x / deriv (p x) 0` is interval integrable on `a..b`, then `pIntegral p f a` has
`p`-derivative `f t` at `t`. -/
theorem hasPDerivAt_pIntegral_of_continuousAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hp0 : p t 0 = t) (hp_diff : DifferentiableAt ℝ (p t) 0)
    (hp_nz : deriv (p t) 0 ≠ 0) (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t)
    (hf_cont : ContinuousAt f t)
    (hf_int : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b) :
    HasPDerivAt p (pIntegral p f a) (f t) t := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have ht_uIcc : t ∈ Set.uIcc a b := by
    rw [Set.uIcc_of_le hab]
    exact Set.Ioo_subset_Icc_self ht
  have hf_int_t : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a t :=
    hf_int.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc ht_uIcc)
  have hmeas : StronglyMeasurableAtFilter (fun x ↦ f x / deriv (p x) 0) (𝓝 t) volume :=
    ⟨Set.Ioc a b, mem_of_superset (Ioo_mem_nhds ht.1 ht.2) Set.Ioo_subset_Ioc_self,
      hf_int.1.aestronglyMeasurable⟩
  have hcont_div : ContinuousAt (fun x ↦ f x / deriv (p x) 0) t :=
    hf_cont.div hp_cont hp_nz
  have hderiv : HasDerivAt (pIntegral p f a) (f t / deriv (p t) 0) t :=
    intervalIntegral.integral_hasDerivAt_right hf_int_t hmeas hcont_div
  simpa [mul_div_cancel₀ _ hp_nz] using
    hasPDerivAt_comp_hasDerivAt hp0 hp_diff.hasDerivAt hderiv

/-- Generalized Fundamental Theorem of Calculus (Part 1): if `t ∈ Set.Ioo a b`, `p t 0 = t`,
`p t` is differentiable at `0` with `deriv (p t) 0 ≠ 0`, `x ↦ deriv (p x) 0` is continuous at `t`,
`f` is continuous on `Set.Icc a b`, and `(deriv (p ·) 0)⁻¹` is interval integrable on `[a, b]`,
then `pIntegral p f a` has `p`-derivative `f t` at `t`. -/
theorem hasPDerivAt_pIntegral {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hp0 : p t 0 = t) (hp_diff : DifferentiableAt ℝ (p t) 0)
    (hp_nz : deriv (p t) 0 ≠ 0) (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    HasPDerivAt p (pIntegral p f a) (f t) t := by
  have hab : a ≤ b := (ht.1.trans ht.2).le
  have hf_cont : ContinuousAt f t := hfc.continuousAt (Icc_mem_nhds ht.1 ht.2)
  have hf_int := intervalIntegrable_div_deriv_of_continuousOn (by rwa [Set.uIcc_of_le hab]) hp_int
  exact hasPDerivAt_pIntegral_of_continuousAt ht hp0 hp_diff hp_nz hp_cont hf_cont hf_int

/-- Explicit `pDeriv` form of the generalized Fundamental Theorem of Calculus (Part 1). -/
theorem pDeriv_pIntegral {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (ht : t ∈ Set.Ioo a b) (hp0 : p t 0 = t) (hp_diff : DifferentiableAt ℝ (p t) 0)
    (hp_nz : deriv (p t) 0 ≠ 0) (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t)
    (hfc : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pDeriv p (pIntegral p f a) t = f t :=
  hasPDerivAt_pDeriv_eq (hasPDerivAt_pIntegral ht hp0 hp_diff hp_nz hp_cont hfc hp_int)

/-- Generalized Fundamental Theorem of Calculus (Part 1, `ContinuousAt` form) under Hypothesis `(H)`
at `t`. -/
theorem HasHypHAt.hasPDerivAt_pIntegral_of_continuousAt {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hp : HasHypHAt p t) (ht : t ∈ Set.Ioo a b) (hp_nz : deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t) (hf_cont : ContinuousAt f t)
    (hf_int : IntervalIntegrable (fun x ↦ f x / deriv (p x) 0) volume a b) :
    HasPDerivAt p (pIntegral p f a) (f t) t :=
  Papers.arxiv_2204_12450.hasPDerivAt_pIntegral_of_continuousAt ht hp.eq_self
    hp.differentiableAt hp_nz hp_cont hf_cont hf_int

/-- Generalized Fundamental Theorem of Calculus (Part 1) under Hypothesis `(H)` at `t`. -/
theorem HasHypHAt.hasPDerivAt_pIntegral {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hp : HasHypHAt p t) (ht : t ∈ Set.Ioo a b) (hp_nz : deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t) (hfc : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    HasPDerivAt p (pIntegral p f a) (f t) t :=
  Papers.arxiv_2204_12450.hasPDerivAt_pIntegral ht hp.eq_self hp.differentiableAt hp_nz hp_cont
    hfc hp_int

/-- Explicit `pDeriv` form of the generalized Fundamental Theorem of Calculus (Part 1) under
Hypothesis `(H)` at `t`. -/
theorem HasHypHAt.pDeriv_pIntegral {p : ℝ → ℝ → ℝ} {f : ℝ → ℝ} {a b t : ℝ}
    (hp : HasHypHAt p t) (ht : t ∈ Set.Ioo a b) (hp_nz : deriv (p t) 0 ≠ 0)
    (hp_cont : ContinuousAt (fun x ↦ deriv (p x) 0) t) (hfc : ContinuousOn f (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pDeriv p (pIntegral p f a) t = f t :=
  hasPDerivAt_pDeriv_eq (hp.hasPDerivAt_pIntegral ht hp_nz hp_cont hfc hp_int)

private lemma pIntegral_eq_sub_of_hasPDerivAt_of_mem_Icc {p : ℝ → ℝ → ℝ} {F G : ℝ → ℝ}
    {a b t : ℝ} (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hFc : ContinuousOn F (Set.Icc a b))
    (hFd : ∀ x ∈ Set.Ioo a b, HasPDerivAt p F (G x) x)
    (hGc : ContinuousOn G (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b)
    (ht : t ∈ Set.Icc a b) :
    pIntegral p G a t = F t - F a := by
  have hFc_t : ContinuousOn F (Set.Icc a t) := hFc.mono (Set.Icc_subset_Icc_right ht.2)
  have hderiv_t : ∀ x ∈ Set.Ioo a t, HasDerivAt F (G x / deriv (p x) 0) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo a b := ⟨hx.1, hx.2.trans_le ht.2⟩
    exact hasDerivAt_of_hasPDerivAt (hp x hx') (hp_nz x hx') (hFd x hx')
  have hint_b := intervalIntegrable_div_deriv_of_continuousOn (by rwa [Set.uIcc_of_le hab]) hp_int
  have hint_t : IntervalIntegrable (fun x ↦ G x / deriv (p x) 0) volume a t :=
    hint_b.mono_set
      (Set.uIcc_subset_uIcc Set.left_mem_uIcc (by simpa [Set.uIcc_of_le hab] using ht))
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1 hFc_t hderiv_t hint_t

/-- Generalized Fundamental Theorem of Calculus (Part 2) on subintervals `[a, t]` for
`t ∈ Set.Icc a b`: under `a ≤ b`, Hypothesis `(H)` and `deriv (p x) 0 ≠ 0` on `Set.Ioo a b`,
continuity of `F` and `pDeriv p F` on `Set.Icc a b`, `p`-differentiability of `F` on
`Set.Ioo a b`, and interval integrability of `(deriv (p ·) 0)⁻¹` on `[a, b]`, we have
`pIntegral p (pDeriv p F) a t = F t - F a`. -/
theorem pIntegral_pDeriv_eq_sub_of_mem_Icc {p : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {a b t : ℝ}
    (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : PDifferentiableOn p F (Set.Ioo a b))
    (hDpFc : ContinuousOn (pDeriv p F) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b)
    (ht : t ∈ Set.Icc a b) :
    pIntegral p (pDeriv p F) a t = F t - F a :=
  pIntegral_eq_sub_of_hasPDerivAt_of_mem_Icc hab hp hp_nz hFc
    (fun x hx ↦ pDifferentiableAt_hasPDerivAt (hFd x hx)) hDpFc hp_int ht

/-- Generalized Fundamental Theorem of Calculus (Part 2): under `a ≤ b`, Hypothesis `(H)` and
`deriv (p x) 0 ≠ 0` on `Set.Ioo a b`, continuity of `F` and `pDeriv p F` on `Set.Icc a b`,
`p`-differentiability of `F` on `Set.Ioo a b`, and interval integrability of `(deriv (p ·) 0)⁻¹` on
`[a, b]`, we have `pIntegral p (pDeriv p F) a b = F b - F a`. -/
theorem pIntegral_pDeriv_eq_sub {p : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : PDifferentiableOn p F (Set.Ioo a b))
    (hDpFc : ContinuousOn (pDeriv p F) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pIntegral p (pDeriv p F) a b = F b - F a :=
  pIntegral_pDeriv_eq_sub_of_mem_Icc hab hp hp_nz hFc hFd hDpFc hp_int (Set.right_mem_Icc.mpr hab)

/-- Dot-notation version of `pIntegral_pDeriv_eq_sub` taking `HasHypHOn p (Set.Ioo a b)`
first. -/
theorem HasHypHOn.pIntegral_pDeriv_eq_sub {p : ℝ → ℝ → ℝ} {F : ℝ → ℝ} {a b : ℝ}
    (hp : HasHypHOn p (Set.Ioo a b)) (hab : a ≤ b)
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hFc : ContinuousOn F (Set.Icc a b)) (hFd : PDifferentiableOn p F (Set.Ioo a b))
    (hDpFc : ContinuousOn (pDeriv p F) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pIntegral p (pDeriv p F) a b = F b - F a :=
  Papers.arxiv_2204_12450.pIntegral_pDeriv_eq_sub hab hp hp_nz hFc hFd hDpFc hp_int

/-! ### 5. Generalized Integration by Parts -/

/-- Generalized integration by parts (additive form) on `[a, t]` for `t ∈ Set.Icc a b`. -/
theorem pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul_of_mem_Icc {p : ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ} {a b t : ℝ} (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hDfc : ContinuousOn (pDeriv p f) (Set.Icc a b))
    (hDgc : ContinuousOn (pDeriv p g) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b)
    (ht : t ∈ Set.Icc a b) :
    pIntegral p (fun x ↦ f x * pDeriv p g x) a t +
        pIntegral p (fun x ↦ pDeriv p f x * g x) a t =
      f t * g t - f a * g a := by
  have hprod_deriv : ∀ x ∈ Set.Ioo a b,
      HasPDerivAt p (fun y ↦ f y * g y) (f x * pDeriv p g x + pDeriv p f x * g x) x := by
    intro x hx
    simpa [mul_comm (g x) (pDeriv p f x)] using
      hasPDerivAt_mul (pDifferentiableAt_hasPDerivAt (hf x hx))
        (pDifferentiableAt_hasPDerivAt (hg x hx)) (hp x hx)
  have hftc := pIntegral_eq_sub_of_hasPDerivAt_of_mem_Icc hab hp hp_nz (hfc.mul hgc) hprod_deriv
    ((hfc.mul hDgc).add (hDfc.mul hgc)) hp_int ht
  have hint_fg_b :
      IntervalIntegrable (fun x ↦ (f x * pDeriv p g x) / deriv (p x) 0) volume a b :=
    intervalIntegrable_div_deriv_of_continuousOn
      (by rw [Set.uIcc_of_le hab]; exact hfc.mul hDgc) hp_int
  have hint_gf_b :
      IntervalIntegrable (fun x ↦ (pDeriv p f x * g x) / deriv (p x) 0) volume a b :=
    intervalIntegrable_div_deriv_of_continuousOn
      (by rw [Set.uIcc_of_le hab]; exact hDfc.mul hgc) hp_int
  have hsub : Set.uIcc a t ⊆ Set.uIcc a b :=
    Set.uIcc_subset_uIcc Set.left_mem_uIcc (by simpa [Set.uIcc_of_le hab] using ht)
  rw [← pIntegral_add (hint_fg_b.mono_set hsub) (hint_gf_b.mono_set hsub)]
  exact hftc

/-- Generalized integration by parts (additive form) on `[a, b]`. -/
theorem pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul {p : ℝ → ℝ → ℝ}
    {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hDfc : ContinuousOn (pDeriv p f) (Set.Icc a b))
    (hDgc : ContinuousOn (pDeriv p g) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pIntegral p (fun x ↦ f x * pDeriv p g x) a b +
        pIntegral p (fun x ↦ pDeriv p f x * g x) a b =
      f b * g b - f a * g a :=
  pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul_of_mem_Icc hab hp hp_nz hfc hgc hf hg hDfc hDgc
    hp_int (Set.right_mem_Icc.mpr hab)

/-- Generalized integration by parts on `[a, t]` for `t ∈ Set.Icc a b`:
`pIntegral p (fun x ↦ f x * pDeriv p g x) a t =
  f t * g t - f a * g a - pIntegral p (fun x ↦ pDeriv p f x * g x) a t`. -/
theorem pIntegral_mul_pDeriv_eq_sub_of_mem_Icc {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b t : ℝ}
    (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hDfc : ContinuousOn (pDeriv p f) (Set.Icc a b))
    (hDgc : ContinuousOn (pDeriv p g) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b)
    (ht : t ∈ Set.Icc a b) :
    pIntegral p (fun x ↦ f x * pDeriv p g x) a t =
      f t * g t - f a * g a - pIntegral p (fun x ↦ pDeriv p f x * g x) a t :=
  eq_sub_iff_add_eq.mpr
    (pIntegral_mul_pDeriv_add_pIntegral_pDeriv_mul_of_mem_Icc hab hp hp_nz hfc hgc hf hg hDfc hDgc
      hp_int ht)

/-- Generalized integration by parts on `[a, b]`:
`pIntegral p (fun x ↦ f x * pDeriv p g x) a b =
  f b * g b - f a * g a - pIntegral p (fun x ↦ pDeriv p f x * g x) a b`. -/
theorem pIntegral_mul_pDeriv_eq_sub {p : ℝ → ℝ → ℝ} {f g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hp : HasHypHOn p (Set.Ioo a b))
    (hp_nz : ∀ x ∈ Set.Ioo a b, deriv (p x) 0 ≠ 0)
    (hfc : ContinuousOn f (Set.Icc a b)) (hgc : ContinuousOn g (Set.Icc a b))
    (hf : PDifferentiableOn p f (Set.Ioo a b)) (hg : PDifferentiableOn p g (Set.Ioo a b))
    (hDfc : ContinuousOn (pDeriv p f) (Set.Icc a b))
    (hDgc : ContinuousOn (pDeriv p g) (Set.Icc a b))
    (hp_int : IntervalIntegrable (fun x ↦ (deriv (p x) 0)⁻¹) volume a b) :
    pIntegral p (fun x ↦ f x * pDeriv p g x) a b =
      f b * g b - f a * g a - pIntegral p (fun x ↦ pDeriv p f x * g x) a b :=
  pIntegral_mul_pDeriv_eq_sub_of_mem_Icc hab hp hp_nz hfc hgc hf hg hDfc hDgc hp_int
    (Set.right_mem_Icc.mpr hab)

end Papers.arxiv_2204_12450

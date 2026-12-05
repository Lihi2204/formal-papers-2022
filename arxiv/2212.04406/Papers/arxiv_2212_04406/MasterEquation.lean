module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. F. Du Plessis, Xerxes D. Arsiwalla, "A
   Cosine Rule-Based Discrete Sectional Curvature for Graphs", arXiv:2212.04406,
   https://arxiv.org/abs/2212.04406v1, DOI: https://doi.org/10.1093/comnet/cnad022. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2212_04406.UnifiedCosineRule

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Master Right-Triangle Equation, Root Uniqueness, and Discrete Sectional Curvature

Formalization of the right-triangle master equation root existence and uniqueness in both negative
and positive curvature regimes under standard Lean axioms, Appendix A errata disproofs, and the
canonical discrete sectional curvature API on strict triangle triples.

## Main declarations

- `Papers.arxiv_2212_04406.hypHypotenuse`, `Papers.arxiv_2212_04406.sphHypotenuse`,
  `Papers.arxiv_2212_04406.strictMonoOn_hypHypotenuse`,
  `Papers.arxiv_2212_04406.strictAntiOn_sphHypotenuse`,
  `Papers.arxiv_2212_04406.existsUnique_neg_root_masterResidual`,
  `Papers.arxiv_2212_04406.existsUnique_pos_root_masterResidual`,
  `Papers.arxiv_2212_04406.existsUnique_nonzero_root_masterResidual`,
  `Papers.arxiv_2212_04406.unique_root_masterResidual_of_pythagorean`: monotone hypotenuse
  functions and complete
  root uniqueness on `(-∞, π² / max²]` under standard Lean axioms.
- `Papers.arxiv_2212_04406.erratum_degenerate_sum_no_nonzero_root`,
  `Papers.arxiv_2212_04406.erratum_zero_leg_infinitely_many_roots`,
  `Papers.arxiv_2212_04406.erratum_positive_root_parity_inverted`: Appendix A errata disproofs.
- `Papers.arxiv_2212_04406.discreteSectionalCurvature`: canonical discrete sectional curvature
  with uniqueness
  characterization, sign trichotomy, leg symmetry, inverse-square scaling, strict
  anti-monotonicity in the hypotenuse, and exact spherical, Euclidean, and hyperbolic witnesses.

## Source correspondence

Read against `main.tex`:
- Section `\ref{sec:Riem}`, Eq. (12): `discreteSectionalCurvature`.
- Appendix `\label{apn:proof}`: `strictMonoOn_hypHypotenuse`, `strictAntiOn_sphHypotenuse`,
  negative/positive/combined root existence and uniqueness.
- Figure `\label{fig:curv}`: `discreteSectionalCurvature_strictAnti_hyp`.

## Formalization Notes

1. **Non-strict triangle inequalities (Appendix A, line 562)**: `(1, 1, 2)` and `(0, 1, 1)` refuted
   in `erratum_degenerate_sum_no_nonzero_root` and `erratum_zero_leg_infinitely_many_roots`;
   repaired via `IsStrictTriangle`.
2. **Inverted positive-root parity (Appendix A.2, line 579)**: `(1, 1, 1)` (root set `{(π/2)²}`)
   and `(3, 3, 5)` (empty root set `∅`) disproved in `erratum_positive_root_parity_inverted`.
-/

public section

open Filter Set
open scoped Topology

namespace Papers.arxiv_2212_04406

private lemma tendsto_sin_mul_div_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sin (a * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) a 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (a * 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_mul a)
  simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
private lemma tendsto_sinh_mul_div_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ Real.sinh (a * t) / t) (nhdsWithin 0 {0}ᶜ) (nhds a) := by
  have hd : HasDerivAt (fun t : ℝ ↦ Real.sinh (a * t)) a 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sinh (a * 0)).comp (0 : ℝ) ((hasDerivAt_id' 0).const_mul a)
  simpa [slope_def_field, div_eq_inv_mul] using hd.tendsto_slope_zero
private lemma tendsto_one_sub_cos_mul_div_sq_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.cos (a * t)) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / 2)) := by
  have hlim := ((tendsto_sin_mul_div_zero (a / 2)).pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at hlim
  refine hlim.congr fun t ↦ ?_
  have hcos : Real.cos (a * t) = 1 - 2 * Real.sin ((a / 2) * t) ^ 2 := by
    simpa [show 2 * ((a / 2) * t) = a * t by ring] using Real.cos_two_mul_eq_one_sub ((a / 2) * t)
  rw [hcos, div_pow]; ring
private lemma tendsto_cosh_mul_sub_one_div_sq_zero (a : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (a * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds (a ^ 2 / 2)) := by
  have hlim := ((tendsto_sinh_mul_div_zero (a / 2)).pow 2).const_mul 2
  rw [show 2 * (a / 2) ^ 2 = a ^ 2 / 2 by ring] at hlim
  refine hlim.congr fun t ↦ ?_
  have hcosh : Real.cosh (a * t) = 1 + 2 * Real.sinh ((a / 2) * t) ^ 2 := by
    have h1 := Real.cosh_two_mul ((a / 2) * t); have h2 := Real.cosh_sq' ((a / 2) * t)
    rw [show 2 * ((a / 2) * t) = a * t by ring] at h1; linarith
  rw [hcosh, div_pow]; ring
private lemma tendsto_cont_within_zero {f : ℝ → ℝ} {s : Set ℝ} (y : ℝ)
    (hf : Continuous f) (h0 : f 0 = y) : Tendsto f (nhdsWithin 0 s) (nhds y) :=
  h0 ▸ (hf.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds

private lemma tendsto_one_sub_cos_mul_cos_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ (1 - Real.cos (a * t) * Real.cos (b * t)) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
  have h1 := tendsto_one_sub_cos_mul_div_sq_zero a
  have h := (h1.add (tendsto_one_sub_cos_mul_div_sq_zero b)).sub
    (h1.mul (tendsto_cont_within_zero (f := fun t : ℝ ↦ 1 - Real.cos (b * t)) 0
      (by fun_prop) (by simp)))
  rw [show a ^ 2 / 2 + b ^ 2 / 2 - a ^ 2 / 2 * 0 = (a ^ 2 + b ^ 2) / 2 by ring] at h
  exact h.congr fun t ↦ by ring
private lemma tendsto_cosh_mul_cosh_sub_one_div_sq (a b : ℝ) :
    Tendsto (fun t : ℝ ↦ (Real.cosh (a * t) * Real.cosh (b * t) - 1) / t ^ 2)
      (nhdsWithin 0 {0}ᶜ) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
  have h1 := tendsto_cosh_mul_sub_one_div_sq_zero a
  have h := (h1.add (tendsto_cosh_mul_sub_one_div_sq_zero b)).add
    (h1.mul (tendsto_cont_within_zero (f := fun t : ℝ ↦ Real.cosh (b * t) - 1) 0
      (by fun_prop) (by simp)))
  rw [show a ^ 2 / 2 + b ^ 2 / 2 + a ^ 2 / 2 * 0 = (a ^ 2 + b ^ 2) / 2 by ring] at h
  exact h.congr fun t ↦ by ring

section Helpers
private lemma max_three_comm_left (a b c : ℝ) : max a (max b c) = max b (max a c) := by
  rw [← max_assoc, max_comm a b, max_assoc]
private lemma abs_cos_lt_one {x : ℝ} (h0 : 0 < x) (hpi : x < Real.pi) : |Real.cos x| < 1 := by
  refine abs_lt.mpr ⟨?_, ?_⟩
  · rw [← Real.cos_pi]; exact Real.strictAntiOn_cos ⟨h0.le, hpi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hpi
  · rw [← Real.cos_zero]; exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨h0.le, hpi.le⟩ h0
private lemma abs_cos_mul_cos_lt_one {x y : ℝ}
    (hx0 : 0 < x) (hxpi : x < Real.pi) (hy0 : 0 < y) (hypi : y < Real.pi) :
    |Real.cos x * Real.cos y| < 1 := by
  rw [abs_mul]; nlinarith [abs_cos_lt_one hx0 hxpi, abs_cos_lt_one hy0 hypi,
    abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]
private lemma cos_mul_cos_mem_Icc (x y : ℝ) : Real.cos x * Real.cos y ∈ Icc (-1 : ℝ) 1 := by
  refine abs_le.mp ?_; rw [abs_mul]
  nlinarith [Real.abs_cos_le_one x, Real.abs_cos_le_one y,
    abs_nonneg (Real.cos x), abs_nonneg (Real.cos y)]
private lemma arccos_mem_Ioo_of_abs_lt_one {p : ℝ} (hp : |p| < 1) :
    Real.arccos p ∈ Ioo 0 Real.pi := by
  have hm : p ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hp).1.le, (abs_lt.mp hp).2.le⟩
  refine ⟨?_, ?_⟩
  · rw [← Real.arccos_one]; exact Real.strictAntiOn_arccos hm ⟨by norm_num, le_rfl⟩ (abs_lt.mp hp).2
  · rw [← Real.arccos_neg_one]
    exact Real.strictAntiOn_arccos ⟨le_rfl, by norm_num⟩ hm (abs_lt.mp hp).1

private lemma ratio_subadd_of_strictAntiOn_deriv_ratio
    {f f' g g' : ℝ → ℝ} {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hxu : x < u) (hyu : y < u)
    (hf0 : f 0 = 0) (hg0 : g 0 = 0) (hgu : g u = g x + g y)
    (hfc : ContinuousOn f (Icc 0 u)) (hgc : ContinuousOn g (Icc 0 u))
    (hff' : ∀ w ∈ Ioo 0 u, HasDerivAt f (f' w) w) (hgg' : ∀ w ∈ Ioo 0 u, HasDerivAt g (g' w) w)
    (hg'_pos : ∀ w ∈ Ioo 0 u, 0 < g' w)
    (hanti : StrictAntiOn (fun w ↦ f' w / g' w) (Ioo 0 u)) : f u < f x + f y := by
  have hg_mono : StrictMonoOn g (Icc 0 u) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 u) hgc fun w hw ↦ by
      rw [interior_Icc] at hw; rw [(hgg' w hw).deriv]; exact hg'_pos w hw
  have hstep {z : ℝ} (hz : 0 < z) (hzu : z < u) : f u * g z < f z * g u := by
    have hgz : 0 < g z := hg0 ▸ hg_mono ⟨le_rfl, (hz.trans hzu).le⟩ ⟨hz.le, hzu.le⟩ hz
    have hsub : 0 < g u - g z :=
      sub_pos.mpr (hg_mono ⟨hz.le, hzu.le⟩ ⟨(hz.trans hzu).le, le_rfl⟩ hzu)
    rcases exists_ratio_hasDerivAt_eq_ratio_slope f f' hz (hfc.mono (Icc_subset_Icc_right hzu.le))
        (fun w hw ↦ hff' w ⟨hw.1, hw.2.trans hzu⟩) g g' (hgc.mono (Icc_subset_Icc_right hzu.le))
        (fun w hw ↦ hgg' w ⟨hw.1, hw.2.trans hzu⟩) with ⟨c₁, hc₁, hr₁⟩
    rcases exists_ratio_hasDerivAt_eq_ratio_slope f f' hzu (hfc.mono (Icc_subset_Icc_left hz.le))
        (fun w hw ↦ hff' w ⟨hz.trans hw.1, hw.2⟩) g g' (hgc.mono (Icc_subset_Icc_left hz.le))
        (fun w hw ↦ hgg' w ⟨hz.trans hw.1, hw.2⟩) with ⟨c₂, hc₂, hr₂⟩
    have hlt := hanti ⟨hc₁.1, hc₁.2.trans hzu⟩ ⟨hz.trans hc₂.1, hc₂.2⟩ (hc₁.2.trans hc₂.1)
    have heq₁ : f z / g z = f' c₁ / g' c₁ := by
      rw [hf0, hg0, sub_zero, sub_zero] at hr₁
      rw [div_eq_div_iff hgz.ne' (hg'_pos c₁ ⟨hc₁.1, hc₁.2.trans hzu⟩).ne']; linarith
    have heq₂ : (f u - f z) / (g u - g z) = f' c₂ / g' c₂ := by
      rw [div_eq_div_iff hsub.ne' (hg'_pos c₂ ⟨hz.trans hc₂.1, hc₂.2⟩).ne']; linarith
    dsimp only at hlt; rw [← heq₁, ← heq₂, div_lt_div_iff₀ hsub hgz] at hlt; linarith
  have hgu_pos : 0 < g u := hg0 ▸ hg_mono ⟨le_rfl, (hx.trans hxu).le⟩ ⟨(hx.trans hxu).le, le_rfl⟩
    (hx.trans hxu)
  have hsum : f u * g u < (f x + f y) * g u := by
    have hadd : f u * (g x + g y) < (f x + f y) * g u := by linarith [hstep hx hxu, hstep hy hyu]
    rwa [← hgu] at hadd
  exact lt_of_mul_lt_mul_right hsum hgu_pos.le
private lemma tendsto_div_sqrt_of_sq_ratio {u f g : ℝ → ℝ} {s : ℝ}
    (hu_pos : ∀ᶠ t in nhdsWithin 0 (Ioi 0), 0 < u t)
    (hf : Tendsto (fun t ↦ f (u t) / t ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds (s / 2)))
    (hg : Tendsto (fun t ↦ g (u t) / u t) (nhdsWithin 0 (Ioi 0)) (nhds (1 / 2)))
    (hfg : ∀ᶠ t in nhdsWithin 0 (Ioi 0), f (u t) = 2 * g (u t) ^ 2 ∧ g (u t) ≠ 0) :
    Tendsto (fun t ↦ u t / t) (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt s)) := by
  have hsq : Tendsto (fun t : ℝ ↦ (u t / t) ^ 2) (nhdsWithin 0 (Ioi 0)) (nhds s) := by
    have hq := hf.div ((hg.pow 2).const_mul 2) (by norm_num)
    rw [show s / 2 / (2 * (1 / 2) ^ 2) = s by ring] at hq
    refine hq.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hu_pos, hfg] with t ht hut ⟨heq, hgne⟩
    simp only [Pi.div_apply]; rw [heq]; field_simp [ht.ne', hut.ne', hgne]
  refine (Real.continuous_sqrt.continuousAt.tendsto.comp hsq).congr' ?_
  filter_upwards [self_mem_nhdsWithin, hu_pos] with t ht hut
  exact Real.sqrt_sq (div_nonneg hut.le ht.le)
end Helpers

/-! ### Negative curvature: hyperbolic hypotenuse monotonicity and root uniqueness -/

section NegativeCurvature

/-- Hyperbolic right-triangle hypotenuse `arcosh (cosh (a * t) * cosh (b * t)) / t` at curvature
scale `t > 0` (`K = -t ^ 2`). -/
noncomputable def hypHypotenuse (a b t : ℝ) : ℝ :=
  Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t)) / t

lemma hypHypotenuse_def (a b t : ℝ) :
    hypHypotenuse a b t = Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t)) / t := by rfl

theorem hypHypotenuse_comm (a b t : ℝ) : hypHypotenuse a b t = hypHypotenuse b a t := by
  rw [hypHypotenuse_def, hypHypotenuse_def, mul_comm (Real.cosh (a * t))]
private lemma continuousOn_hypHypotenuse (a b : ℝ) : ContinuousOn (hypHypotenuse a b) (Ioi 0) :=
  (Real.continuousOn_arcosh.comp
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).mul
      (Real.continuous_cosh.comp (continuous_const.mul continuous_id))).continuousOn
    fun _ _ ↦ one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)).div
    continuousOn_id fun _ ht ↦ ne_of_gt ht
private lemma tanh_lt_self_of_pos {z : ℝ} (hz : 0 < z) : Real.tanh z < z := by
  have hmono : StrictMonoOn (fun w : ℝ ↦ w - Real.tanh w) (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (continuous_id.sub Real.continuous_tanh).continuousOn fun w hw ↦ by
        rw [interior_Ici] at hw
        rw [((hasDerivAt_id' w).fun_sub (Real.hasDerivAt_tanh w)).deriv, ← Real.one_sub_tanh_sq]
        nlinarith [sq_pos_of_pos (show 0 < Real.tanh w by simpa using Real.tanh_lt_tanh_iff.mpr hw)]
  have h0 := hmono self_mem_Ici hz.le hz; simp only [Real.tanh_zero, sub_zero] at h0; linarith
private lemma strictAntiOn_div_sinh : StrictAntiOn (fun z : ℝ ↦ z / Real.sinh z) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (continuousOn_id.div Real.continuous_sinh.continuousOn fun w hw ↦
      (Real.sinh_pos_iff.mpr hw).ne') fun z hz ↦ ?_
  rw [interior_Ioi] at hz; have hsh : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz
  rw [((hasDerivAt_id' z).fun_div (Real.hasDerivAt_sinh z) hsh.ne').deriv]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos hsh)
  have hlt := tanh_lt_self_of_pos hz
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos z)] at hlt; linarith
private lemma hyp_subadd_key {x y u : ℝ} (hx : 0 < x) (hy : 0 < y) (hu : 0 < u)
    (hcosh : Real.cosh u = Real.cosh x * Real.cosh y) :
    u * Real.tanh u < x * Real.tanh x + y * Real.tanh y := by
  let f : ℝ → ℝ := fun w ↦ w * Real.tanh w
  let f' : ℝ → ℝ := fun w ↦ Real.tanh w + w / Real.cosh w ^ 2
  let g : ℝ → ℝ := fun w ↦ Real.log (Real.cosh w)
  have hgu_eq : g u = g x + g y := by
    simp only [g, hcosh]; exact Real.log_mul (Real.cosh_pos x).ne' (Real.cosh_pos y).ne'
  have hlt_of_cosh {a : ℝ} (ha : 0 < a) (hc : Real.cosh a < Real.cosh u) : a < u := by
    rwa [Real.cosh_lt_cosh, abs_of_nonneg ha.le, abs_of_nonneg hu.le] at hc
  have hxu : x < u := hlt_of_cosh hx <| by
    rw [hcosh]; nlinarith [Real.cosh_pos x, Real.one_lt_cosh.mpr hy.ne']
  have hyu : y < u := hlt_of_cosh hy <| by
    rw [hcosh]; nlinarith [Real.cosh_pos y, Real.one_lt_cosh.mpr hx.ne']
  have hff' : ∀ w ∈ Ioo 0 u, HasDerivAt f (f' w) w := fun w _ ↦ by
    convert (hasDerivAt_id' w).fun_mul (Real.hasDerivAt_tanh w) using 1; ring
  have hgg' : ∀ w ∈ Ioo 0 u, HasDerivAt g (Real.tanh w) w := fun w _ ↦ by
    simpa [g, Real.tanh_eq_sinh_div_cosh] using (Real.hasDerivAt_cosh w).log (Real.cosh_pos w).ne'
  have hg'_pos : ∀ w ∈ Ioo 0 u, 0 < Real.tanh w := fun w hw ↦ by
    simpa using Real.tanh_lt_tanh_iff.mpr hw.1
  have hanti : StrictAntiOn (fun w ↦ f' w / Real.tanh w) (Ioo 0 u) := by
    have hrew : ∀ w ∈ Ioo 0 u, f' w / Real.tanh w = 1 + 2 * w / Real.sinh (2 * w) := fun w hw ↦ by
      simp only [f', Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul]
      field_simp [(Real.cosh_pos w).ne', (Real.sinh_pos_iff.mpr hw.1).ne']
    intro w₁ hw₁ w₂ hw₂ hlt
    dsimp only; rw [hrew w₁ hw₁, hrew w₂ hw₂]
    have hlt' := strictAntiOn_div_sinh (show (0 : ℝ) < 2 * w₁ by linarith [hw₁.1])
      (show (0 : ℝ) < 2 * w₂ by linarith [hw₂.1]) (by linarith)
    dsimp only at hlt'; linarith
  exact ratio_subadd_of_strictAntiOn_deriv_ratio hx hy hxu hyu (by simp) (by simp [g]) hgu_eq
    (continuous_id.mul Real.continuous_tanh).continuousOn
    (Real.continuous_cosh.log fun w ↦ (Real.cosh_pos w).ne').continuousOn hff' hgg' hg'_pos hanti

/-- For positive leg lengths `a, b > 0`, the hyperbolic hypotenuse `hypHypotenuse a b` is strictly
increasing on `(0, ∞)`. -/
theorem strictMonoOn_hypHypotenuse {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictMonoOn (hypHypotenuse a b) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (continuousOn_hypHypotenuse a b) fun t ht ↦ ?_
  rw [interior_Ioi] at ht
  set x := a * t; set y := b * t; set p := Real.cosh x * Real.cosh y
  have hp1 : 1 < p := by
    nlinarith [Real.one_lt_cosh.mpr (mul_pos ha ht).ne', Real.one_lt_cosh.mpr (mul_pos hb ht).ne']
  set u := Real.arcosh p; have hu_pos : 0 < u := Real.arcosh_pos hp1
  have hcu : Real.cosh u = p := Real.cosh_arcosh hp1.le
  have hsu : Real.sinh u = Real.sqrt (p ^ 2 - 1) := Real.sinh_arcosh hp1.le
  have hdp : HasDerivAt (fun s : ℝ ↦ Real.cosh (a * s) * Real.cosh (b * s))
      (a * Real.sinh x * Real.cosh y + b * Real.cosh x * Real.sinh y) t := by
    convert (((hasDerivAt_id' t).const_mul a).cosh).fun_mul
      (((hasDerivAt_id' t).const_mul b).cosh) using 1; simp only [x, y]; ring
  have hdu : HasDerivAt (fun s : ℝ ↦ Real.arcosh (Real.cosh (a * s) * Real.cosh (b * s)))
      ((a * Real.sinh x * Real.cosh y + b * Real.cosh x * Real.sinh y) / Real.sinh u) t := by
    have hcomp := (Real.hasDerivAt_arcosh hp1).comp t hdp
    dsimp only [Function.comp_def] at hcomp; convert hcomp using 1; rw [← hsu]; ring
  rw [show hypHypotenuse a b =
      fun s ↦ Real.arcosh (Real.cosh (a * s) * Real.cosh (b * s)) / s from
        funext (hypHypotenuse_def a b),
    (hdu.fun_div (hasDerivAt_id' t) ht.ne').deriv]
  simp only [mul_one, show Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t)) = u from rfl]
  refine div_pos ?_ (sq_pos_of_pos ht)
  have hnum_eq :
      (a * Real.sinh x * Real.cosh y + b * Real.cosh x * Real.sinh y) * t - u * Real.sinh u =
        Real.cosh u * (x * Real.tanh x + y * Real.tanh y - u * Real.tanh u) := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh]
    have hcu_ne := (Real.cosh_pos u).ne'; rw [hcu] at hcu_ne ⊢; dsimp only [p] at hcu_ne ⊢
    field_simp [(Real.cosh_pos x).ne', (Real.cosh_pos y).ne', hcu_ne]; simp only [x, y]; ring
  have hnum_pos := hnum_eq ▸ mul_pos (Real.cosh_pos u)
    (sub_pos.mpr (hyp_subadd_key (mul_pos ha ht) (mul_pos hb ht) hu_pos hcu))
  rw [sub_pos, div_mul_eq_mul_div, lt_div_iff₀ (Real.sinh_pos_iff.mpr hu_pos)]; linarith

/-- Small-scale Euclidean limit: as `t → 0⁺`, `hypHypotenuse a b t → √(a ^ 2 + b ^ 2)`. -/
theorem tendsto_hypHypotenuse_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (hypHypotenuse a b) (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (a ^ 2 + b ^ 2))) := by
  let u : ℝ → ℝ := fun t ↦ Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t))
  have hp_gt : ∀ t > (0 : ℝ), 1 < Real.cosh (a * t) * Real.cosh (b * t) := fun t ht ↦ by
    nlinarith [Real.one_lt_cosh.mpr (mul_pos ha ht).ne', Real.one_lt_cosh.mpr (mul_pos hb ht).ne']
  have hu_pos : ∀ t > (0 : ℝ), 0 < u t := fun t ht ↦ Real.arcosh_pos (hp_gt t ht)
  have hu_zero : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hp_lim : Tendsto (fun t : ℝ ↦ Real.cosh (a * t) * Real.cosh (b * t))
          (nhdsWithin 0 (Ioi 0)) (nhdsWithin 1 (Ici 1)) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (tendsto_cont_within_zero 1 (by fun_prop) (by simp)) ?_
        filter_upwards [self_mem_nhdsWithin] with t ht; exact (hp_gt t ht).le
      simpa [u, Function.comp_def] using
        (Real.continuousOn_arcosh 1 self_mem_Ici).tendsto.comp hp_lim
    · filter_upwards [self_mem_nhdsWithin] with t ht; exact (hu_pos t ht).ne'
  have hnum_lim : Tendsto (fun t : ℝ ↦ (Real.cosh (u t) - 1) / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
    refine ((tendsto_cosh_mul_cosh_sub_one_div_sq a b).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [Real.cosh_arcosh (hp_gt t ht).le]
  rw [show hypHypotenuse a b = fun t ↦ u t / t from funext (hypHypotenuse_def a b)]
  refine tendsto_div_sqrt_of_sq_ratio (f := fun r ↦ Real.cosh r - 1)
    (g := fun r ↦ Real.sinh ((1 / 2) * r))
    (by filter_upwards [self_mem_nhdsWithin] with t ht; exact hu_pos t ht) hnum_lim
    ((tendsto_sinh_mul_div_zero (1 / 2)).comp hu_zero) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  refine ⟨?_, (Real.sinh_pos_iff.mpr (by linarith [hu_pos t ht])).ne'⟩
  have h1 := Real.cosh_two_mul ((1 / 2) * u t); have h2 := Real.cosh_sq' ((1 / 2) * u t)
  rw [show 2 * ((1 / 2) * u t) = u t by ring] at h1; linarith

/-- Large-scale asymptotic limit: as `t → +∞`, `hypHypotenuse a b t → a + b`. -/
theorem tendsto_hypHypotenuse_atTop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (hypHypotenuse a b) atTop (nhds (a + b)) := by
  have hlow : Tendsto (fun t : ℝ ↦ a + b - Real.log 4 / t) atTop (nhds (a + b)) := by
    simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := Real.log 4)).div_atTop tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hexp_le : Real.exp ((a + b) * t) / 4 ≤ Real.cosh (a * t) * Real.cosh (b * t) := by
      have hprod := mul_le_mul
        (show Real.exp (a * t) / 2 ≤ Real.cosh (a * t) by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(a * t))])
        (show Real.exp (b * t) / 2 ≤ Real.cosh (b * t) by
          rw [Real.cosh_eq]; linarith [Real.exp_pos (-(b * t))])
        (by positivity) (Real.cosh_pos _).le
      rwa [show Real.exp (a * t) / 2 * (Real.exp (b * t) / 2) = Real.exp ((a + b) * t) / 4 by
        rw [add_mul, Real.exp_add]; ring] at hprod
    rw [hypHypotenuse_def, le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    calc (a + b) * t - Real.log 4
        = Real.log (Real.exp ((a + b) * t) / 4) := by
            rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp]
      _ ≤ Real.log (Real.cosh (a * t) * Real.cosh (b * t)) :=
            Real.log_le_log (by positivity) hexp_le
      _ ≤ Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t)) := by
            rw [Real.arcosh]; exact Real.log_le_log (by positivity)
              (by linarith [Real.sqrt_nonneg ((Real.cosh (a * t) * Real.cosh (b * t)) ^ 2 - 1)])
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have hlt : Real.cosh (a * t) * Real.cosh (b * t) ≤ Real.cosh ((a + b) * t) := by
      rw [add_mul, Real.cosh_add]; nlinarith [Real.sinh_nonneg_iff.mpr (mul_pos ha ht).le,
        Real.sinh_nonneg_iff.mpr (mul_pos hb ht).le]
    rw [hypHypotenuse_def, div_le_iff₀ ht]
    exact ((Real.arcosh_le_arcosh (mul_pos (Real.cosh_pos _) (Real.cosh_pos _))
      (Real.cosh_pos _)).mpr hlt).trans_eq (Real.arcosh_cosh (mul_pos (add_pos ha hb) ht).le)

private lemma hypHypotenuse_eq_of_neg_root {a b c x : ℝ} (hc : 0 < c) (hx : x < 0)
    (hroot : masterResidual a b c x = 0) : hypHypotenuse a b (Real.sqrt (-x)) = c := by
  have hs : 0 < Real.sqrt (-x) := Real.sqrt_pos.mpr (neg_pos.mpr hx)
  rw [masterResidual_of_neg hx, sub_eq_zero] at hroot
  rw [hypHypotenuse_def, ← hroot, Real.arcosh_cosh (mul_pos hc hs).le,
    mul_div_cancel_right₀ c hs.ne']
private lemma sqrt_add_sq_lt_hypHypotenuse {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) :
    Real.sqrt (a ^ 2 + b ^ 2) < hypHypotenuse a b t := by
  have hmid : hypHypotenuse a b (t / 2) < hypHypotenuse a b t :=
    strictMonoOn_hypHypotenuse ha hb (show (0 : ℝ) < t / 2 by linarith) ht (by linarith)
  have hge : Real.sqrt (a ^ 2 + b ^ 2) ≤ hypHypotenuse a b (t / 2) := by
    refine le_of_tendsto (tendsto_hypHypotenuse_zero ha hb) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by linarith)] with s hs
    exact (strictMonoOn_hypHypotenuse ha hb hs.1 (show (0 : ℝ) < t / 2 by linarith) hs.2).le
  exact hge.trans_lt hmid

/-- When `c ^ 2 ≤ a ^ 2 + b ^ 2` (with `a, b, c > 0`), `masterResidual a b c x` is strictly
negative for all `x < 0`; in particular, there are no negative roots. -/
theorem masterResidual_neg_of_neg_of_sq_le {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hle : c ^ 2 ≤ a ^ 2 + b ^ 2) (hx : x < 0) :
    masterResidual a b c x < 0 := by
  set t := Real.sqrt (-x); have ht : 0 < t := Real.sqrt_pos.mpr (neg_pos.mpr hx)
  have hlt_c : c < hypHypotenuse a b t :=
    (show c ≤ Real.sqrt (a ^ 2 + b ^ 2) by
      rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt hle).trans_lt
      (sqrt_add_sq_lt_hypHypotenuse ha hb ht)
  rw [hypHypotenuse_def, lt_div_iff₀ ht] at hlt_c
  have hp1 : 1 ≤ Real.cosh (a * t) * Real.cosh (b * t) :=
    one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)
  have hcosh_lt : Real.cosh (c * t) < Real.cosh (a * t) * Real.cosh (b * t) := by
    rw [← Real.cosh_arcosh hp1, Real.cosh_lt_cosh, abs_of_nonneg (mul_pos hc ht).le,
      abs_of_nonneg (Real.arcosh_nonneg hp1)]
    exact hlt_c
  rw [masterResidual_of_neg hx]; linarith

/-- When `a ^ 2 + b ^ 2 < c ^ 2` and `c < a + b` (with `a, b, c > 0`), there exists a unique
negative root `x < 0` of `masterResidual a b c x = 0`. -/
theorem existsUnique_neg_root_masterResidual {a b c : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hgt : a ^ 2 + b ^ 2 < c ^ 2) (hlt : c < a + b) :
    ∃! x : ℝ, x < 0 ∧ masterResidual a b c x = 0 := by
  have hc_gt : Real.sqrt (a ^ 2 + b ^ 2) < c := by
    rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_lt_sqrt (by positivity) hgt
  rcases (((tendsto_hypHypotenuse_zero ha hb).eventually (gt_mem_nhds hc_gt)).and
    self_mem_nhdsWithin).exists with ⟨t₁, ht₁_lt, ht₁_pos⟩
  rcases (((tendsto_hypHypotenuse_atTop ha hb).eventually (lt_mem_nhds hlt)).and
    (eventually_gt_atTop t₁)).exists with ⟨t₂, ht₂_gt, ht₁₂⟩
  rcases intermediate_value_Icc ht₁₂.le
      ((continuousOn_hypHypotenuse a b).mono fun _ ht ↦ ht₁_pos.trans_le ht.1)
      ⟨ht₁_lt.le, ht₂_gt.le⟩ with ⟨t, ht_mem, ht_eq⟩
  have ht_pos : 0 < t := ht₁_pos.trans_le ht_mem.1
  refine ⟨-(t ^ 2), ⟨neg_lt_zero.mpr (sq_pos_of_pos ht_pos), ?_⟩, ?_⟩
  · rw [masterResidual_neg_sq, show c * t = Real.arcosh (Real.cosh (a * t) * Real.cosh (b * t))
        from by rw [hypHypotenuse_def, div_eq_iff ht_pos.ne'] at ht_eq; exact ht_eq.symm,
      Real.cosh_arcosh (one_le_mul_of_one_le_of_one_le (Real.one_le_cosh _) (Real.one_le_cosh _)),
      sub_self]
  · rintro y ⟨hy_neg, hy_root⟩
    have hst : Real.sqrt (-y) = t := (strictMonoOn_hypHypotenuse ha hb).injOn
      (Real.sqrt_pos.mpr (neg_pos.mpr hy_neg)) ht_pos
      ((hypHypotenuse_eq_of_neg_root hc hy_neg hy_root).trans ht_eq.symm)
    have : -y = t ^ 2 := by rw [← hst, Real.sq_sqrt (neg_pos.mpr hy_neg).le]
    linarith

end NegativeCurvature

/-! ### Positive curvature: spherical hypotenuse monotonicity and root uniqueness -/

section PositiveCurvature

/-- Spherical right-triangle hypotenuse `arccos (cos (a * t) * cos (b * t)) / t` at curvature
scale `t > 0` (`K = t ^ 2`). -/
noncomputable def sphHypotenuse (a b t : ℝ) : ℝ :=
  Real.arccos (Real.cos (a * t) * Real.cos (b * t)) / t

lemma sphHypotenuse_def (a b t : ℝ) :
    sphHypotenuse a b t = Real.arccos (Real.cos (a * t) * Real.cos (b * t)) / t := by rfl

theorem sphHypotenuse_comm (a b t : ℝ) : sphHypotenuse a b t = sphHypotenuse b a t := by
  rw [sphHypotenuse_def, sphHypotenuse_def, mul_comm (Real.cos (a * t))]
private lemma continuousOn_sphHypotenuse (a b : ℝ) : ContinuousOn (sphHypotenuse a b) (Ioi 0) :=
  ((by fun_prop : Continuous fun t : ℝ ↦
    Real.arccos (Real.cos (a * t) * Real.cos (b * t))).continuousOn).div
    continuousOn_id fun _ ht ↦ ne_of_gt ht
private lemma strictMonoOn_div_sin :
    StrictMonoOn (fun z : ℝ ↦ z / Real.sin z) (Ioo 0 Real.pi) := by
  have haux : ∀ z ∈ Ioo 0 Real.pi, 0 < Real.sin z - z * Real.cos z := by
    have hmono : StrictMonoOn (fun w : ℝ ↦ Real.sin w - w * Real.cos w) (Icc 0 Real.pi) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) (by fun_prop) fun w hw ↦ by
        rw [interior_Icc] at hw
        have hd : HasDerivAt (fun x : ℝ ↦ Real.sin x - x * Real.cos x) (w * Real.sin w) w := by
          convert (Real.hasDerivAt_sin w).fun_sub
            ((hasDerivAt_id' w).fun_mul (Real.hasDerivAt_cos w)) using 1; ring
        rw [hd.deriv]; exact mul_pos hw.1 (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2)
    exact fun z hz ↦ by simpa using hmono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hz.1.le, hz.2.le⟩ hz.1
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 Real.pi)
    (continuousOn_id.div Real.continuous_sin.continuousOn fun w hw ↦
      (Real.sin_pos_of_pos_of_lt_pi hw.1 hw.2).ne') fun z hz ↦ ?_
  rw [interior_Ioo] at hz; have hsin : 0 < Real.sin z := Real.sin_pos_of_pos_of_lt_pi hz.1 hz.2
  rw [((hasDerivAt_id' z).fun_div (Real.hasDerivAt_sin z) hsin.ne').deriv, one_mul]
  exact div_pos (haux z hz) (sq_pos_of_pos hsin)
private lemma sph_region1_key {x y u : ℝ}
    (hx : x ∈ Ioo 0 (Real.pi / 2)) (hy : y ∈ Ioo 0 (Real.pi / 2)) (hu : u ∈ Ioo 0 (Real.pi / 2))
    (hcos : Real.cos u = Real.cos x * Real.cos y) :
    x * Real.tan x + y * Real.tan y < u * Real.tan u := by
  let f : ℝ → ℝ := fun w ↦ w * Real.tan w
  let f' : ℝ → ℝ := fun w ↦ Real.tan w + w / Real.cos w ^ 2
  let g : ℝ → ℝ := fun w ↦ -Real.log (Real.cos w)
  have hcos_pos : ∀ w ∈ Icc 0 u, 0 < Real.cos w := fun w hw ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hw.1, Real.pi_pos], hw.2.trans_lt hu.2⟩
  have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  have hgu_eq : g u = g x + g y := by simp only [g, hcos]; rw [Real.log_mul hcx.ne' hcy.ne']; ring
  have hlt_of_cos {a : ℝ} (ha : a ∈ Ioo 0 (Real.pi / 2)) (hc : Real.cos u < Real.cos a) : a < u :=
    by_contra fun hle ↦ not_lt.mpr (Real.strictAntiOn_cos.antitoneOn
      ⟨hu.1.le, by linarith [hu.2, Real.pi_pos]⟩
      ⟨ha.1.le, by linarith [ha.2, Real.pi_pos]⟩ (not_lt.mp hle)) hc
  have hxu : x < u := hlt_of_cos hx <| by
    rw [hcos]; nlinarith [(abs_lt.mp (abs_cos_lt_one hy.1 (by linarith [hy.2, Real.pi_pos]))).2]
  have hyu : y < u := hlt_of_cos hy <| by
    rw [hcos]; nlinarith [(abs_lt.mp (abs_cos_lt_one hx.1 (by linarith [hx.2, Real.pi_pos]))).2]
  have hfc : ContinuousOn f (Icc 0 u) :=
    continuousOn_id.mul (Real.continuousOn_tan.mono fun w hw ↦ (hcos_pos w hw).ne')
  have hgc : ContinuousOn g (Icc 0 u) :=
    (Real.continuous_cos.continuousOn.log fun w hw ↦ (hcos_pos w hw).ne').neg
  have hff' : ∀ w ∈ Ioo 0 u, HasDerivAt f (f' w) w := fun w hw ↦ by
    convert (hasDerivAt_id' w).fun_mul (Real.hasDerivAt_tan (hcos_pos w ⟨hw.1.le, hw.2.le⟩).ne')
      using 1; ring
  have hgg' : ∀ w ∈ Ioo 0 u, HasDerivAt g (Real.tan w) w := fun w hw ↦ by
    convert ((Real.hasDerivAt_cos w).log (hcos_pos w ⟨hw.1.le, hw.2.le⟩).ne').fun_neg using 1
    rw [Real.tan_eq_sin_div_cos, neg_div, neg_neg]
  have hg'_pos : ∀ w ∈ Ioo 0 u, 0 < Real.tan w := fun w hw ↦
    Real.tan_pos_of_pos_of_lt_pi_div_two hw.1 (hw.2.trans hu.2)
  have hanti : StrictAntiOn (fun w ↦ (-f' w) / Real.tan w) (Ioo 0 u) := by
    have hrew : ∀ w ∈ Ioo 0 u, (-f' w) / Real.tan w = -(1 + 2 * w / Real.sin (2 * w)) :=
        fun w hw ↦ by
      have hc := (hcos_pos w ⟨hw.1.le, hw.2.le⟩).ne'
      have hs := (Real.sin_pos_of_pos_of_lt_pi hw.1 (by linarith [hw.2, hu.2, Real.pi_pos])).ne'
      simp only [f', Real.tan_eq_sin_div_cos, Real.sin_two_mul]; field_simp [hc, hs]
    intro w₁ hw₁ w₂ hw₂ hlt
    dsimp only; rw [hrew w₁ hw₁, hrew w₂ hw₂]
    have hlt' := strictMonoOn_div_sin
      (show 2 * w₁ ∈ Ioo 0 Real.pi from ⟨by linarith [hw₁.1], by linarith [hw₁.2, hu.2]⟩)
      (show 2 * w₂ ∈ Ioo 0 Real.pi from ⟨by linarith [hw₂.1], by linarith [hw₂.2, hu.2]⟩)
      (by linarith)
    dsimp only at hlt'; linarith
  have hres := ratio_subadd_of_strictAntiOn_deriv_ratio (f := fun w ↦ -f w) (f' := fun w ↦ -f' w)
    hx.1 hy.1 hxu hyu (by simp [f]) (by simp [g]) hgu_eq hfc.neg hgc
    (fun w hw ↦ (hff' w hw).fun_neg) hgg' hg'_pos hanti
  linarith

private lemma strictMonoOn_pi_sub_mul_tan :
    StrictMonoOn (fun w : ℝ ↦ (Real.pi - w) * Real.tan w) (Ioo 0 (Real.pi / 2)) := by
  have hcos_pos : ∀ w ∈ Ioo 0 (Real.pi / 2), 0 < Real.cos w := fun w hw ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 (Real.pi / 2))
    ((continuousOn_const.sub continuousOn_id).mul
      (Real.continuousOn_tan.mono fun w hw ↦ (hcos_pos w hw).ne')) fun w hw ↦ ?_
  rw [interior_Ioo] at hw; have hc := hcos_pos w hw
  have hd : HasDerivAt (fun x : ℝ ↦ (Real.pi - x) * Real.tan x)
      (((Real.pi - w) - Real.sin w * Real.cos w) / Real.cos w ^ 2) w := by
    convert ((hasDerivAt_const w Real.pi).fun_sub (hasDerivAt_id' w)).fun_mul
      (Real.hasDerivAt_tan hc.ne') using 1
    rw [Real.tan_eq_sin_div_cos]; field_simp [hc.ne']; ring
  rw [hd.deriv]; refine div_pos ?_ (sq_pos_of_pos hc)
  have hsc : Real.sin w * Real.cos w ≤ 1 := by
    nlinarith [Real.sin_le_one w, Real.cos_le_one w, Real.sin_nonneg_of_nonneg_of_le_pi hw.1.le
      (by linarith [hw.2, Real.pi_pos]), hc.le]
  linarith [Real.pi_gt_three, hw.2]

private lemma sph_deriv_numerator_neg {x y : ℝ} (hy : 0 < y) (hyx : y ≤ x) (hx : x < Real.pi) :
    x * Real.sin x * Real.cos y + y * Real.cos x * Real.sin y -
      Real.arccos (Real.cos x * Real.cos y) * Real.sin (Real.arccos (Real.cos x * Real.cos y)) <
        0 := by
  set p := Real.cos x * Real.cos y; set u := Real.arccos p
  have hx0 : 0 < x := hy.trans_le hyx; have hy_lt : y < Real.pi := hyx.trans_lt hx
  have hp_abs : |p| < 1 := abs_cos_mul_cos_lt_one hx0 hx hy hy_lt
  have hp_mem : p ∈ Icc (-1 : ℝ) 1 := ⟨(abs_lt.mp hp_abs).1.le, (abs_lt.mp hp_abs).2.le⟩
  have hcosu : Real.cos u = p := Real.cos_arccos hp_mem.1 hp_mem.2
  have hu_mem := arccos_mem_Ioo_of_abs_lt_one hp_abs
  rcases lt_trichotomy x (Real.pi / 2) with hx_lt | rfl | hx_gt
  · have hy_lt2 : y < Real.pi / 2 := hyx.trans_lt hx_lt
    have hcx := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hx_lt⟩
    have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy_lt2⟩
    have hp_pos : 0 < p := mul_pos hcx hcy
    have hu_lt2 : u < Real.pi / 2 := by
      rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hp_mem hp_pos
    have hmul := mul_lt_mul_of_pos_right
      (sph_region1_key ⟨hx0, hx_lt⟩ ⟨hy, hy_lt2⟩ ⟨hu_mem.1, hu_lt2⟩ hcosu) hp_pos
    have hlhs : (x * Real.tan x + y * Real.tan y) * p =
        x * Real.sin x * Real.cos y + y * Real.cos x * Real.sin y := by
      simp only [p, Real.tan_eq_sin_div_cos]; field_simp [hcx.ne', hcy.ne']
    have hrhs : u * Real.tan u * p = u * Real.sin u := by
      rw [← hcosu, Real.tan_eq_sin_div_cos]; field_simp [(hcosu.symm ▸ hp_pos).ne']
    linarith
  · have hu0 : u = Real.pi / 2 := by simp [u, p]
    rw [Real.sin_pi_div_two, Real.cos_pi_div_two, hu0, Real.sin_pi_div_two]
    nlinarith [(abs_lt.mp (abs_cos_lt_one hy hy_lt)).2, Real.pi_pos]
  · have hcx_neg : Real.cos x < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt hx_gt (by linarith)
    rcases lt_trichotomy y (Real.pi / 2) with hy_lt2 | rfl | hy_gt2
    · have hcy := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hy_lt2⟩
      have hu_gt2 : Real.pi / 2 < u := by
        rw [← Real.arccos_zero]
        exact Real.strictAntiOn_arccos hp_mem ⟨by norm_num, by norm_num⟩
          (mul_neg_of_neg_of_pos hcx_neg hcy)
      set x' := Real.pi - x; set u' := Real.pi - u
      have hx'_mem : x' ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith, by linarith⟩
      have hu'_mem : u' ∈ Ioo 0 (Real.pi / 2) := ⟨by linarith [hu_mem.2], by linarith⟩
      have hcx'_pos : 0 < Real.cos x' := by simp only [x', Real.cos_pi_sub]; linarith
      have hcu'_pos : 0 < Real.cos u' := by
        simp only [u', Real.cos_pi_sub, hcosu]
        exact neg_pos.mpr (mul_neg_of_neg_of_pos hcx_neg hcy)
      have hcu'_eq : Real.cos u' = Real.cos x' * Real.cos y := by
        simp only [u', x', Real.cos_pi_sub, hcosu, p]; ring
      have hx'u' : x' < u' := by_contra fun hle ↦ not_lt.mpr (Real.strictAntiOn_cos.antitoneOn
          ⟨hu'_mem.1.le, by linarith [hu'_mem.2, Real.pi_pos]⟩
          ⟨hx'_mem.1.le, by linarith [hx'_mem.2, Real.pi_pos]⟩ (not_lt.mp hle))
        (by rw [hcu'_eq]; nlinarith [(abs_lt.mp (abs_cos_lt_one hy hy_lt)).2])
      have hmul := mul_lt_mul_of_pos_right
        (strictMonoOn_pi_sub_mul_tan hx'_mem hu'_mem hx'u') hcu'_pos
      have hlhs : (Real.pi - x') * Real.tan x' * Real.cos u' = x * Real.sin x * Real.cos y := by
        rw [show Real.pi - x' = x by simp [x'], hcu'_eq, Real.tan_eq_sin_div_cos,
          show Real.sin x' = Real.sin x by simp [x']]; field_simp [hcx'_pos.ne']
      have hrhs : (Real.pi - u') * Real.tan u' * Real.cos u' = u * Real.sin u := by
        rw [show Real.pi - u' = u by simp [u'], Real.tan_eq_sin_div_cos,
          show Real.sin u' = Real.sin u by simp [u']]; field_simp [hcu'_pos.ne']
      linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy hcx_neg)
        (Real.sin_pos_of_pos_of_lt_pi hy hy_lt)]
    · have hu0 : u = Real.pi / 2 := by simp [u, p]
      rw [Real.cos_pi_div_two, Real.sin_pi_div_two, hu0, Real.sin_pi_div_two]
      nlinarith [Real.pi_pos]
    · have hcy_neg := Real.cos_neg_of_pi_div_two_lt_of_lt hy_gt2 (by linarith)
      linarith [mul_neg_of_pos_of_neg (mul_pos hx0 (Real.sin_pos_of_pos_of_lt_pi hx0 hx)) hcy_neg,
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hy hcx_neg)
          (Real.sin_pos_of_pos_of_lt_pi hy hy_lt),
        mul_pos hu_mem.1 (Real.sin_pos_of_pos_of_lt_pi hu_mem.1 hu_mem.2)]

/-- For `0 < b ≤ a`, the spherical hypotenuse `sphHypotenuse a b` is strictly decreasing on
`(0, π / a]`. -/
theorem strictAntiOn_sphHypotenuse {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    StrictAntiOn (sphHypotenuse a b) (Ioc 0 (Real.pi / a)) := by
  have ha : 0 < a := hb.trans_le hba
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 (Real.pi / a))
    ((continuousOn_sphHypotenuse a b).mono fun _ ht ↦ ht.1) fun t ht ↦ ?_
  rw [interior_Ioc] at ht
  set x := a * t; set y := b * t; set p := Real.cos x * Real.cos y; set u := Real.arccos p
  have hy_pos : 0 < y := mul_pos hb ht.1; have hyx : y ≤ x := mul_le_mul_of_nonneg_right hba ht.1.le
  have hx_lt : x < Real.pi := by simpa [x] using (lt_div_iff₀' ha).mp ht.2
  have hp_abs : |p| < 1 :=
    abs_cos_mul_cos_lt_one (hy_pos.trans_le hyx) hx_lt hy_pos (hyx.trans_lt hx_lt)
  have hsinu : Real.sin u = Real.sqrt (1 - p ^ 2) := Real.sin_arccos p
  have hsinu_pos : 0 < Real.sin u :=
    hsinu ▸ Real.sqrt_pos.mpr (by nlinarith [sq_abs p, abs_nonneg p])
  have hdp : HasDerivAt (fun s : ℝ ↦ Real.cos (a * s) * Real.cos (b * s))
      (-(a * Real.sin x * Real.cos y + b * Real.cos x * Real.sin y)) t := by
    convert (((hasDerivAt_id' t).const_mul a).cos).fun_mul
      (((hasDerivAt_id' t).const_mul b).cos) using 1; simp only [x, y]; ring
  have hdu : HasDerivAt (fun s : ℝ ↦ Real.arccos (Real.cos (a * s) * Real.cos (b * s)))
      ((a * Real.sin x * Real.cos y + b * Real.cos x * Real.sin y) / Real.sin u) t := by
    have hcomp := (Real.hasDerivAt_arccos (ne_of_gt (abs_lt.mp hp_abs).1)
      (ne_of_lt (abs_lt.mp hp_abs).2)).comp t hdp
    dsimp only [Function.comp_def] at hcomp; convert hcomp using 1; rw [← hsinu]; ring
  rw [show sphHypotenuse a b =
      fun s ↦ Real.arccos (Real.cos (a * s) * Real.cos (b * s)) / s from
        funext (sphHypotenuse_def a b),
    (hdu.fun_div (hasDerivAt_id' t) ht.1.ne').deriv]
  simp only [mul_one, show Real.arccos (Real.cos (a * t) * Real.cos (b * t)) = u from rfl]
  refine div_neg_of_neg_of_pos ?_ (sq_pos_of_pos ht.1)
  have hnum := sph_deriv_numerator_neg hy_pos hyx hx_lt
  rw [sub_neg, div_mul_eq_mul_div, div_lt_iff₀ hsinu_pos]
  have hrew : (a * Real.sin x * Real.cos y + b * Real.cos x * Real.sin y) * t =
      x * Real.sin x * Real.cos y + y * Real.cos x * Real.sin y := by simp only [x, y]; ring
  linarith

/-- Small-scale Euclidean limit: as `t → 0⁺`, `sphHypotenuse a b t → √(a ^ 2 + b ^ 2)`. -/
theorem tendsto_sphHypotenuse_zero {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Tendsto (sphHypotenuse a b) (nhdsWithin 0 (Ioi 0)) (nhds (Real.sqrt (a ^ 2 + b ^ 2))) := by
  let u : ℝ → ℝ := fun t ↦ Real.arccos (Real.cos (a * t) * Real.cos (b * t))
  set δ := Real.pi / (2 * max a b); have hδ : 0 < δ := div_pos Real.pi_pos (by positivity)
  have hu_pos : ∀ t ∈ Ioo 0 δ, 0 < u t ∧ u t < Real.pi / 2 := fun t ht ↦ by
    have hm : max a b * t < Real.pi / 2 := by
      have := (lt_div_iff₀' (show 0 < 2 * max a b by positivity)).mp ht.2; linarith
    have hat : a * t < Real.pi / 2 := by nlinarith [le_max_left a b, ht.1]
    have hbt : b * t < Real.pi / 2 := by nlinarith [le_max_right a b, ht.1]
    have hp_pos : 0 < Real.cos (a * t) * Real.cos (b * t) := mul_pos
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos ha ht.1, Real.pi_pos], hat⟩)
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [mul_pos hb ht.1, Real.pi_pos], hbt⟩)
    have hp_lt1 := (abs_lt.mp (abs_cos_mul_cos_lt_one (mul_pos ha ht.1) (by linarith [Real.pi_pos])
      (mul_pos hb ht.1) (by linarith [Real.pi_pos]))).2
    have hmem : Real.cos (a * t) * Real.cos (b * t) ∈ Icc (-1 : ℝ) 1 := ⟨by linarith, hp_lt1.le⟩
    refine ⟨?_, ?_⟩
    · rw [← Real.arccos_one]; exact Real.strictAntiOn_arccos hmem ⟨by norm_num, le_rfl⟩ hp_lt1
    · rw [← Real.arccos_zero]
      exact Real.strictAntiOn_arccos ⟨by norm_num, by norm_num⟩ hmem hp_pos
  have hu_zero : Tendsto u (nhdsWithin 0 (Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_cont_within_zero 0 (by fun_prop) (by simp [u])) ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; exact (hu_pos t ht).1.ne'
  have hnum_lim : Tendsto (fun t : ℝ ↦ (1 - Real.cos (u t)) / t ^ 2)
      (nhdsWithin 0 (Ioi 0)) (nhds ((a ^ 2 + b ^ 2) / 2)) := by
    refine ((tendsto_one_sub_cos_mul_cos_div_sq a b).mono_left
      (nhdsWithin_mono 0 (s := Ioi 0) fun _ hx ↦ ne_of_gt hx)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ] with t _
    rw [Real.cos_arccos (cos_mul_cos_mem_Icc _ _).1 (cos_mul_cos_mem_Icc _ _).2]
  rw [show sphHypotenuse a b = fun t ↦ u t / t from funext (sphHypotenuse_def a b)]
  refine tendsto_div_sqrt_of_sq_ratio (f := fun r ↦ 1 - Real.cos r)
    (g := fun r ↦ Real.sin ((1 / 2) * r))
    (by filter_upwards [Ioo_mem_nhdsGT hδ] with t ht; exact (hu_pos t ht).1) hnum_lim
    ((tendsto_sin_mul_div_zero (1 / 2)).comp hu_zero) ?_
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hup := hu_pos t ht
  refine ⟨?_, (Real.sin_pos_of_pos_of_lt_pi (by linarith [hup.1])
    (by linarith [hup.2, Real.pi_pos])).ne'⟩
  have := Real.cos_two_mul_eq_one_sub ((1 / 2) * u t)
  rw [show 2 * ((1 / 2) * u t) = u t by ring] at this; linarith

/-- Endpoint evaluation of `sphHypotenuse a b` at `t = π / a` when `0 < b ≤ a`: the spherical
hypotenuse equals `a - b`. -/
theorem sphHypotenuse_pi_div {a b : ℝ} (hb : 0 < b) (hba : b ≤ a) :
    sphHypotenuse a b (Real.pi / a) = a - b := by
  have ha : 0 < a := hb.trans_le hba
  rw [sphHypotenuse_def, mul_div_cancel₀ _ ha.ne', Real.cos_pi, neg_one_mul, ← Real.cos_pi_sub]
  have hle : b * (Real.pi / a) ≤ Real.pi :=
    (mul_le_mul_of_nonneg_right hba (div_pos Real.pi_pos ha).le).trans_eq
      (mul_div_cancel₀ _ ha.ne')
  rw [Real.arccos_cos (by linarith) (by linarith [mul_pos hb (div_pos Real.pi_pos ha)])]
  field_simp [ha.ne', Real.pi_pos.ne']

/-- Upper-endpoint strict bound when `0 < b ≤ a < c`: `sphHypotenuse a b (π / c) < c`. -/
theorem sphHypotenuse_pi_div_lt {a b c : ℝ} (hb : 0 < b) (hba : b ≤ a) (hac : a < c) :
    sphHypotenuse a b (Real.pi / c) < c := by
  have ha : 0 < a := hb.trans_le hba; have hc : 0 < c := ha.trans hac
  have ht : 0 < Real.pi / c := div_pos Real.pi_pos hc
  have hat_lt : a * (Real.pi / c) < Real.pi := by
    rw [mul_div_left_comm]; exact mul_lt_of_lt_one_right Real.pi_pos ((div_lt_one hc).mpr hac)
  have hbt_lt : b * (Real.pi / c) < Real.pi :=
    (mul_le_mul_of_nonneg_right hba ht.le).trans_lt hat_lt
  rw [sphHypotenuse_def, div_lt_iff₀ ht]
  exact (arccos_mem_Ioo_of_abs_lt_one
    (abs_cos_mul_cos_lt_one (mul_pos ha ht) hat_lt (mul_pos hb ht) hbt_lt)).2.trans_eq
    (by field_simp [hc.ne'])

private lemma sphHypotenuse_pi_div_max_lt {a b c : ℝ}
    (h : IsStrictTriangle a b c) (hba : b ≤ a) :
    sphHypotenuse a b (Real.pi / max a (max b c)) < c := by
  rcases isStrictTriangle_iff.mp h with ⟨_, hb, _, _, _, habc⟩
  rcases le_or_gt c a with hca | hac
  · rw [max_eq_left (max_le hba hca), sphHypotenuse_pi_div hb hba]; linarith
  · rw [max_eq_right (hba.trans hac.le), max_eq_right hac.le]
    exact sphHypotenuse_pi_div_lt hb hba hac
private lemma sqrt_le_pi_div {x M : ℝ} (hM : 0 < M) (hx : x ≤ Real.pi ^ 2 / M ^ 2) :
    Real.sqrt x ≤ Real.pi / M := by
  have h1 := Real.sqrt_le_sqrt hx
  rwa [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hM.le] at h1
private lemma sphHypotenuse_eq_of_pos_root {a b c x : ℝ} (ha : 0 < a) (hc : 0 < c)
    (hx : x ∈ Ioc 0 (Real.pi ^ 2 / (max a (max b c)) ^ 2))
    (hroot : masterResidual a b c x = 0) : sphHypotenuse a b (Real.sqrt x) = c := by
  set M := max a (max b c); have hM : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
  have hcs_le : c * Real.sqrt x ≤ Real.pi :=
    (mul_le_mul ((le_max_right b c).trans (le_max_right a (max b c)))
      (sqrt_le_pi_div hM hx.2) hs.le hM.le).trans_eq (mul_div_cancel₀ _ hM.ne')
  rw [masterResidual_of_nonneg hx.1.le, sub_eq_zero] at hroot
  rw [sphHypotenuse_def, ← hroot, Real.arccos_cos (mul_pos hc hs).le hcs_le,
    mul_div_cancel_right₀ c hs.ne']
private lemma sphHypotenuse_lt_sqrt_add_sq {a b t : ℝ} (hb : 0 < b) (hba : b ≤ a)
    (ht : t ∈ Ioc 0 (Real.pi / a)) : sphHypotenuse a b t < Real.sqrt (a ^ 2 + b ^ 2) := by
  have hmid : sphHypotenuse a b t < sphHypotenuse a b (t / 2) :=
    strictAntiOn_sphHypotenuse hb hba
      (show t / 2 ∈ Ioc 0 (Real.pi / a) from ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩)
      ht (by linarith [ht.1])
  have hle : sphHypotenuse a b (t / 2) ≤ Real.sqrt (a ^ 2 + b ^ 2) := by
    refine ge_of_tendsto (tendsto_sphHypotenuse_zero (hb.trans_le hba) hb) ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < t / 2 by linarith [ht.1])] with s hs
    exact (strictAntiOn_sphHypotenuse hb hba
      (show s ∈ Ioc 0 (Real.pi / a) from ⟨hs.1, by linarith [hs.2, ht.2, ht.1]⟩)
      (show t / 2 ∈ Ioc 0 (Real.pi / a) from ⟨by linarith [ht.1], by linarith [ht.2, ht.1]⟩)
      hs.2).le
  exact hmid.trans_le hle

/-- When `a ^ 2 + b ^ 2 ≤ c ^ 2` (with `a, b, c > 0`), `masterResidual a b c x` is strictly
negative for all `x ∈ (0, π² / max(a, b, c)²]`; in particular, there are no positive roots in this
interval. -/
theorem masterResidual_neg_of_pos_of_add_sq_le {a b c x : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hle : a ^ 2 + b ^ 2 ≤ c ^ 2)
    (hx : x ∈ Ioc 0 (Real.pi ^ 2 / (max a (max b c)) ^ 2)) : masterResidual a b c x < 0 := by
  wlog hba : b ≤ a generalizing a b
  · rw [masterResidual_comm_legs]
    exact this hb ha (by linarith) (by rwa [max_three_comm_left]) (le_of_not_ge hba)
  set M := max a (max b c); set t := Real.sqrt x
  have hM_pos : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hx.1
  have ht_le_M : t ≤ Real.pi / M := sqrt_le_pi_div hM_pos hx.2
  have hct_le_pi : c * t ≤ Real.pi :=
    (mul_le_mul ((le_max_right b c).trans (le_max_right a (max b c))) ht_le_M ht_pos.le
      hM_pos.le).trans_eq (mul_div_cancel₀ _ hM_pos.ne')
  have hsph_lt : sphHypotenuse a b t < c :=
    (sphHypotenuse_lt_sqrt_add_sq hb hba
      ⟨ht_pos, ht_le_M.trans (div_le_div_of_nonneg_left Real.pi_pos.le ha (le_max_left _ _))⟩
    ).trans_le (show Real.sqrt (a ^ 2 + b ^ 2) ≤ c by
      rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_le_sqrt hle)
  rw [sphHypotenuse_def, div_lt_iff₀ ht_pos] at hsph_lt
  have hcos_lt : Real.cos (c * t) < Real.cos (a * t) * Real.cos (b * t) := by
    rw [← Real.cos_arccos (cos_mul_cos_mem_Icc (a * t) (b * t)).1
      (cos_mul_cos_mem_Icc (a * t) (b * t)).2]
    exact Real.strictAntiOn_cos ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨(mul_pos hc ht_pos).le, hct_le_pi⟩ hsph_lt
  rw [masterResidual_of_nonneg hx.1.le]; linarith

/-- When `(a, b, c)` is a strict triangle with `c ^ 2 < a ^ 2 + b ^ 2`, there exists a unique
positive root `x ∈ (0, π² / max(a, b, c)²]` of `masterResidual a b c x = 0`, and this root lies
strictly below the upper bound `π² / max(a, b, c)²`. -/
theorem existsUnique_pos_root_masterResidual {a b c : ℝ}
    (h : IsStrictTriangle a b c) (hlt : c ^ 2 < a ^ 2 + b ^ 2) :
    ∃! x : ℝ, x ∈ Ioc 0 (Real.pi ^ 2 / (max a (max b c)) ^ 2) ∧ masterResidual a b c x = 0 := by
  wlog hba : b ≤ a generalizing a b
  · simpa only [max_three_comm_left a b c, masterResidual_comm_legs a b c] using
      this h.comm_legs (by linarith) (le_of_not_ge hba)
  have htri := h; rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  set M := max a (max b c); have hM_pos : 0 < M := lt_of_lt_of_le ha (le_max_left _ _)
  have hpiM_le : Real.pi / M ≤ Real.pi / a :=
    div_le_div_of_nonneg_left Real.pi_pos.le ha (le_max_left _ _)
  have hc_lt_sqrt : c < Real.sqrt (a ^ 2 + b ^ 2) := by
    rw [← Real.sqrt_sq hc.le]; exact Real.sqrt_lt_sqrt (sq_nonneg c) hlt
  rcases (((tendsto_sphHypotenuse_zero ha hb).eventually (lt_mem_nhds hc_lt_sqrt)).and
    (Ioo_mem_nhdsGT (div_pos Real.pi_pos hM_pos))).exists with ⟨t₁, ht₁_gt, ht₁_mem⟩
  rcases intermediate_value_Icc' ht₁_mem.2.le
      ((continuousOn_sphHypotenuse a b).mono fun _ ht ↦ ht₁_mem.1.trans_le ht.1)
      ⟨(sphHypotenuse_pi_div_max_lt htri hba).le, ht₁_gt.le⟩ with ⟨t, ht_mem, ht_eq⟩
  have ht_pos : 0 < t := ht₁_mem.1.trans_le ht_mem.1
  refine ⟨t ^ 2, ⟨⟨sq_pos_of_pos ht_pos,
      by rw [← div_pow]; exact pow_le_pow_left₀ ht_pos.le ht_mem.2 2⟩, ?_⟩, ?_⟩
  · rw [masterResidual_sq, show c * t = Real.arccos (Real.cos (a * t) * Real.cos (b * t)) from by
        rw [sphHypotenuse_def, div_eq_iff ht_pos.ne'] at ht_eq; exact ht_eq.symm,
      Real.cos_arccos (cos_mul_cos_mem_Icc _ _).1 (cos_mul_cos_mem_Icc _ _).2, sub_self]
  · rintro y ⟨hy_mem, hy_root⟩
    have hst : Real.sqrt y = t := (strictAntiOn_sphHypotenuse hb hba).injOn
      ⟨Real.sqrt_pos.mpr hy_mem.1, (sqrt_le_pi_div hM_pos hy_mem.2).trans hpiM_le⟩
      ⟨ht_pos, ht_mem.2.trans hpiM_le⟩
      ((sphHypotenuse_eq_of_pos_root ha hc hy_mem hy_root).trans ht_eq.symm)
    rw [← Real.sq_sqrt hy_mem.1.le, hst]

/-- Any positive root of `masterResidual a b c` in `(0, π² / max(a, b, c)²]` for a strict triangle
lies strictly below the upper bound `π² / max(a, b, c)²`. -/
theorem pos_root_lt_bound {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_mem : x ∈ Ioc 0 (Real.pi ^ 2 / (max a (max b c)) ^ 2))
    (hx_root : masterResidual a b c x = 0) : x < Real.pi ^ 2 / (max a (max b c)) ^ 2 := by
  wlog hba : b ≤ a generalizing a b
  · rw [max_three_comm_left a b c]
    exact this h.comm_legs (by rwa [max_three_comm_left]) (by rwa [masterResidual_comm_legs])
      (le_of_not_ge hba)
  have htri := h; rcases isStrictTriangle_iff.mp h with ⟨ha, _, hc, _, _, _⟩
  refine lt_of_le_of_ne hx_mem.2 fun heq ↦ ?_
  have hM_pos : 0 < max a (max b c) := lt_of_lt_of_le ha (le_max_left _ _)
  have heq_sph := sphHypotenuse_eq_of_pos_root ha hc hx_mem hx_root
  rw [heq, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Real.pi_pos.le, Real.sqrt_sq hM_pos.le]
    at heq_sph
  exact (sphHypotenuse_pi_div_max_lt htri hba).ne heq_sph
end PositiveCurvature

/-! ### Combined root uniqueness theorem on `(-∞, π² / max(a, b, c)²]` -/
section CombinedUniqueness

/-- For a non-Pythagorean strict triangle (`c ^ 2 ≠ a ^ 2 + b ^ 2`), there exists a unique nonzero
root `x ≤ π² / max(a, b, c)²` of `masterResidual a b c x = 0`. -/
theorem existsUnique_nonzero_root_masterResidual {a b c : ℝ}
    (h : IsStrictTriangle a b c) (hne : c ^ 2 ≠ a ^ 2 + b ^ 2) :
    ∃! x : ℝ, x ≠ 0 ∧ x ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2 ∧ masterResidual a b c x = 0 := by
  have htri := h; rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, hcab, _, _⟩
  have hbound : 0 ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2 := by positivity
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rcases existsUnique_pos_root_masterResidual htri hlt with ⟨x, ⟨hx_mem, hx_root⟩, hx_uniq⟩
    refine ⟨x, ⟨hx_mem.1.ne', hx_mem.2, hx_root⟩, fun y ⟨hy_ne, hy_le, hy_root⟩ ↦ ?_⟩
    rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
    · exact absurd hy_root (masterResidual_neg_of_neg_of_sq_le ha hb hc hlt.le hy_neg).ne
    · exact hx_uniq y ⟨⟨hy_pos, hy_le⟩, hy_root⟩
  · rcases existsUnique_neg_root_masterResidual ha hb hc hgt hcab with
      ⟨x, ⟨hx_neg, hx_root⟩, hx_uniq⟩
    refine ⟨x, ⟨hx_neg.ne, hx_neg.le.trans hbound, hx_root⟩, fun y ⟨hy_ne, hy_le, hy_root⟩ ↦ ?_⟩
    rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
    · exact hx_uniq y ⟨hy_neg, hy_root⟩
    · exact absurd hy_root
        (masterResidual_neg_of_pos_of_add_sq_le ha hb hc hgt.le ⟨hy_pos, hy_le⟩).ne

/-- For a Pythagorean strict triangle (`c ^ 2 = a ^ 2 + b ^ 2`), `x = 0` is the unique root of
`masterResidual a b c x = 0` in `(-∞, π² / max(a, b, c)²]`. -/
theorem unique_root_masterResidual_of_pythagorean {a b c x : ℝ}
    (h : IsStrictTriangle a b c) (hpyth : c ^ 2 = a ^ 2 + b ^ 2)
    (hx_le : x ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2) : masterResidual a b c x = 0 ↔ x = 0 := by
  rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  refine ⟨fun hroot ↦ by_contra fun hx_ne ↦ ?_, fun hx0 ↦ by rw [hx0, masterResidual_zero]⟩
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · exact (masterResidual_neg_of_neg_of_sq_le ha hb hc hpyth.le hx_neg).ne hroot
  · exact (masterResidual_neg_of_pos_of_add_sq_le ha hb hc hpyth.ge ⟨hx_pos, hx_le⟩).ne hroot
end CombinedUniqueness

/-! ### Disproofs of degenerate-triangle and positive-root-parity claims -/
section AppendixErrata

/-- Degenerate triple `(1, 1, 2)` satisfies all non-strict triangle inequalities and
`2 ^ 2 ≠ 1 ^ 2 + 1 ^ 2`, yet `masterResidual 1 1 2` has no nonzero root in
`(-∞, π² / max(1, 1, 2)²]`. -/
theorem erratum_degenerate_sum_no_nonzero_root :
    ∀ x ≤ Real.pi ^ 2 / (max (1 : ℝ) (max 1 2)) ^ 2, masterResidual 1 1 2 x = 0 → x = 0 := by
  intro x hx_le hroot
  rw [show max (1 : ℝ) (max 1 2) = 2 by norm_num] at hx_le
  by_contra hx_ne
  rcases lt_or_gt_of_ne hx_ne with hx_neg | hx_pos
  · set t := Real.sqrt (-x); rw [masterResidual_of_neg hx_neg, one_mul] at hroot
    have h2 : Real.cosh (2 * t) - Real.cosh t * Real.cosh t = Real.sinh t ^ 2 := by
      rw [Real.cosh_two_mul]; ring
    linarith [sq_pos_of_pos (Real.sinh_pos_iff.mpr (Real.sqrt_pos.mpr (neg_pos.mpr hx_neg)))]
  · set t := Real.sqrt x; have ht_le : t ≤ Real.pi / 2 := sqrt_le_pi_div (by norm_num) hx_le
    rw [masterResidual_of_nonneg hx_pos.le, one_mul] at hroot
    have h2 : Real.cos (2 * t) - Real.cos t * Real.cos t = -(Real.sin t ^ 2) := by
      rw [Real.cos_two_mul', sq, sq]; ring
    linarith [sq_pos_of_pos
      (Real.sin_pos_of_pos_of_lt_pi (Real.sqrt_pos.mpr hx_pos) (by linarith [Real.pi_pos]))]

/-- Degenerate triple `(0, 1, 1)` satisfies all non-strict triangle inequalities, yet
`masterResidual 0 1 1 x = 0` for every real number `x`. -/
theorem erratum_zero_leg_infinitely_many_roots (x : ℝ) : masterResidual 0 1 1 x = 0 := by
  rw [masterResidual_def]; split_ifs <;> simp

/-- Counterexamples showing that the parity of positive roots in `(0, π² / max(a, b, c)²]` is
inverted relative to the source claim: for `(1, 1, 1)` (`1² + 1² > 1²`) the root set is the
singleton `{(π / 2) ^ 2}` (cardinality 1, odd), while for `(3, 3, 5)` (`3² + 3² < 5²`) the root
set is empty `∅` (cardinality 0, even). -/
theorem erratum_positive_root_parity_inverted :
    ({x ∈ Ioc 0 (Real.pi ^ 2) | masterResidual 1 1 1 x = 0} = {(Real.pi / 2) ^ 2}) ∧
    ({x ∈ Ioc 0 ((Real.pi / 5) ^ 2) | masterResidual 3 3 5 x = 0} = ∅) := by
  constructor
  · rcases existsUnique_pos_root_masterResidual
      (show IsStrictTriangle 1 1 1 from isStrictTriangle_iff.mpr (by norm_num)) (by norm_num) with
      ⟨r, _, huniq⟩
    rw [show Real.pi ^ 2 / (max (1 : ℝ) (max 1 1)) ^ 2 = Real.pi ^ 2 by norm_num] at huniq
    have hmem : (Real.pi / 2) ^ 2 ∈ Ioc 0 (Real.pi ^ 2) :=
      ⟨by positivity, by nlinarith [Real.pi_pos]⟩
    have hroot : masterResidual 1 1 1 ((Real.pi / 2) ^ 2) = 0 := by
      rw [masterResidual_sq, one_mul, Real.cos_pi_div_two]; ring
    have hr := huniq _ ⟨hmem, hroot⟩
    ext x; simp only [mem_ofPred_eq, mem_singleton_iff]
    exact ⟨fun hx ↦ (huniq x hx).trans hr.symm, fun hx ↦ hx ▸ ⟨hmem, hroot⟩⟩
  · ext x; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and]
    intro hx_mem hroot
    have hmax : Real.pi ^ 2 / (max (3 : ℝ) (max 3 5)) ^ 2 = (Real.pi / 5) ^ 2 := by
      rw [show max (3 : ℝ) (max 3 5) = 5 by norm_num, div_pow]
    exact (masterResidual_neg_of_pos_of_add_sq_le (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by rwa [hmax])).ne hroot
end AppendixErrata

/-! ### Canonical discrete sectional curvature function and API -/
section DiscreteSectionalCurvatureAPI

/-- The **discrete sectional curvature** of a right triangle with leg lengths `a, b` and hypotenuse
`c`: the unique nonzero root of `masterResidual a b c x = 0` in `(-∞, π² / max(a, b, c)²]` when
`(a, b, c)` is a non-Pythagorean strict triangle, and `0` otherwise. -/
noncomputable def discreteSectionalCurvature (a b c : ℝ) : ℝ :=
  if h : IsStrictTriangle a b c ∧ c ^ 2 ≠ a ^ 2 + b ^ 2 then
    Classical.choose (existsUnique_nonzero_root_masterResidual h.1 h.2).exists
  else 0

lemma discreteSectionalCurvature_def (a b c : ℝ) :
    discreteSectionalCurvature a b c =
      if h : IsStrictTriangle a b c ∧ c ^ 2 ≠ a ^ 2 + b ^ 2 then
        Classical.choose (existsUnique_nonzero_root_masterResidual h.1 h.2).exists
      else 0 := by rfl

/-- For any strict triangle `(a, b, c)`, `discreteSectionalCurvature a b c` solves the master
equation `masterResidual a b c K = 0`. -/
theorem masterResidual_discreteSectionalCurvature {a b c : ℝ} (h : IsStrictTriangle a b c) :
    masterResidual a b c (discreteSectionalCurvature a b c) = 0 := by
  rw [discreteSectionalCurvature_def]
  by_cases hne : c ^ 2 ≠ a ^ 2 + b ^ 2
  · rw [dite_eq_left_of_eq_true (eq_true ⟨h, hne⟩)]
    exact (Classical.choose_spec (existsUnique_nonzero_root_masterResidual h hne).exists).2.2
  · rw [dite_eq_right_of_eq_false (eq_false fun hc ↦ hne hc.2), masterResidual_zero]

/-- For any strict triangle `(a, b, c)`, `discreteSectionalCurvature a b c ≤ π² / max(a, b, c)²`. -/
theorem discreteSectionalCurvature_le_bound {a b c : ℝ} (h : IsStrictTriangle a b c) :
    discreteSectionalCurvature a b c ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2 := by
  rw [discreteSectionalCurvature_def]
  by_cases hne : c ^ 2 ≠ a ^ 2 + b ^ 2
  · rw [dite_eq_left_of_eq_true (eq_true ⟨h, hne⟩)]
    exact (Classical.choose_spec (existsUnique_nonzero_root_masterResidual h hne).exists).2.1
  · rw [dite_eq_right_of_eq_false (eq_false fun hc ↦ hne hc.2)]; positivity

/-- For any strict triangle `(a, b, c)`, `discreteSectionalCurvature a b c < π² / max(a, b, c)²`. -/
theorem discreteSectionalCurvature_lt_bound {a b c : ℝ} (h : IsStrictTriangle a b c) :
    discreteSectionalCurvature a b c < Real.pi ^ 2 / (max a (max b c)) ^ 2 := by
  have hM : 0 < max a (max b c) := lt_of_lt_of_le (isStrictTriangle_iff.mp h).1 (le_max_left _ _)
  rcases le_or_gt (discreteSectionalCurvature a b c) 0 with hle | hpos
  · exact hle.trans_lt (by positivity)
  · exact pos_root_lt_bound h ⟨hpos, discreteSectionalCurvature_le_bound h⟩
      (masterResidual_discreteSectionalCurvature h)

/-- Uniqueness characterization of `discreteSectionalCurvature` on `(-∞, π² / max(a, b, c)²]`. -/
theorem discreteSectionalCurvature_eq_of_root {a b c x : ℝ} (h : IsStrictTriangle a b c)
    (hx_le : x ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2)
    (hroot : masterResidual a b c x = 0) (hx : x ≠ 0 ∨ c ^ 2 = a ^ 2 + b ^ 2) :
    discreteSectionalCurvature a b c = x := by
  rw [discreteSectionalCurvature_def]
  split_ifs with hcond
  · exact (existsUnique_nonzero_root_masterResidual hcond.1 hcond.2).unique
      (Classical.choose_spec (existsUnique_nonzero_root_masterResidual hcond.1 hcond.2).exists)
      ⟨hx.resolve_right hcond.2, hx_le, hroot⟩
  · exact ((unique_root_masterResidual_of_pythagorean h (by tauto) hx_le).mp hroot).symm

/-- Positive curvature sign characterization (`K > 0 ↔ c ^ 2 < a ^ 2 + b ^ 2`). -/
theorem discreteSectionalCurvature_pos_iff {a b c : ℝ} (h : IsStrictTriangle a b c) :
    0 < discreteSectionalCurvature a b c ↔ c ^ 2 < a ^ 2 + b ^ 2 := by
  have htri := h; rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, _, _, _⟩
  refine ⟨fun hpos ↦ by_contra fun hge ↦
      (masterResidual_neg_of_pos_of_add_sq_le ha hb hc (not_lt.mp hge)
        ⟨hpos, discreteSectionalCurvature_le_bound htri⟩).ne
        (masterResidual_discreteSectionalCurvature htri), fun hlt ↦ ?_⟩
  rcases existsUnique_pos_root_masterResidual htri hlt with ⟨x, ⟨hx_mem, hx_root⟩, _⟩
  rw [discreteSectionalCurvature_eq_of_root htri hx_mem.2 hx_root (Or.inl hx_mem.1.ne')]
  exact hx_mem.1

/-- Negative curvature sign characterization (`K < 0 ↔ a ^ 2 + b ^ 2 < c ^ 2`). -/
theorem discreteSectionalCurvature_neg_iff {a b c : ℝ} (h : IsStrictTriangle a b c) :
    discreteSectionalCurvature a b c < 0 ↔ a ^ 2 + b ^ 2 < c ^ 2 := by
  have htri := h; rcases isStrictTriangle_iff.mp h with ⟨ha, hb, hc, hcab, _, _⟩
  refine ⟨fun hneg ↦ by_contra fun hle ↦
      (masterResidual_neg_of_neg_of_sq_le ha hb hc (not_lt.mp hle) hneg).ne
        (masterResidual_discreteSectionalCurvature htri), fun hgt ↦ ?_⟩
  rcases existsUnique_neg_root_masterResidual ha hb hc hgt hcab with ⟨x, ⟨hx_neg, hx_root⟩, _⟩
  rw [discreteSectionalCurvature_eq_of_root htri (hx_neg.le.trans (by positivity)) hx_root
    (Or.inl hx_neg.ne)]
  exact hx_neg

/-- Zero curvature sign characterization (`K = 0 ↔ c ^ 2 = a ^ 2 + b ^ 2`). -/
theorem discreteSectionalCurvature_eq_zero_iff {a b c : ℝ} (h : IsStrictTriangle a b c) :
    discreteSectionalCurvature a b c = 0 ↔ c ^ 2 = a ^ 2 + b ^ 2 := by
  refine ⟨fun h0 ↦ by_contra fun hne ↦ ?_, fun hpyth ↦
    discreteSectionalCurvature_eq_of_root h (by positivity) (masterResidual_zero a b c)
      (Or.inr hpyth)⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · linarith [(discreteSectionalCurvature_pos_iff h).mpr hlt]
  · linarith [(discreteSectionalCurvature_neg_iff h).mpr hgt]

/-- Leg symmetry of `discreteSectionalCurvature`. -/
theorem discreteSectionalCurvature_comm_legs (a b c : ℝ) :
    discreteSectionalCurvature a b c = discreteSectionalCurvature b a c := by
  by_cases h : IsStrictTriangle a b c
  · have hcomm : IsStrictTriangle b a c := h.comm_legs
    refine discreteSectionalCurvature_eq_of_root h
      (by rw [max_three_comm_left]; exact discreteSectionalCurvature_le_bound hcomm)
      (by rw [masterResidual_comm_legs]; exact masterResidual_discreteSectionalCurvature hcomm) ?_
    by_cases hpyth : c ^ 2 = a ^ 2 + b ^ 2
    · exact Or.inr hpyth
    · exact Or.inl fun h0 ↦
        hpyth (by linarith [(discreteSectionalCurvature_eq_zero_iff hcomm).mp h0])
  · have hcomm : ¬ IsStrictTriangle b a c := fun hc ↦ h hc.comm_legs
    simp only [discreteSectionalCurvature_def, h, hcomm, false_and, ↓reduceDIte]

/-- Inverse-square scaling law for `discreteSectionalCurvature` under `s > 0`. -/
theorem discreteSectionalCurvature_scale (a b c : ℝ) {s : ℝ} (hs : 0 < s) :
    discreteSectionalCurvature (s * a) (s * b) (s * c) =
      discreteSectionalCurvature a b c / s ^ 2 := by
  by_cases h : IsStrictTriangle a b c
  · have hmax : max (s * a) (max (s * b) (s * c)) = s * max a (max b c) := by
      rw [← mul_max_of_nonneg b c hs.le, ← mul_max_of_nonneg a (max b c) hs.le]
    have hle : discreteSectionalCurvature a b c / s ^ 2 ≤
        Real.pi ^ 2 / (max (s * a) (max (s * b) (s * c))) ^ 2 := by
      rw [hmax, mul_pow, mul_comm (s ^ 2), ← div_div]
      exact div_le_div_of_nonneg_right (discreteSectionalCurvature_le_bound h) (sq_nonneg s)
    refine discreteSectionalCurvature_eq_of_root (h.scale hs) hle
      (by
        rw [masterResidual_scale a b c _ hs]
        exact masterResidual_discreteSectionalCurvature h) ?_
    by_cases hpyth : c ^ 2 = a ^ 2 + b ^ 2
    · exact Or.inr (by linear_combination s ^ 2 * hpyth)
    · exact Or.inl (div_ne_zero (fun h0 ↦ hpyth ((discreteSectionalCurvature_eq_zero_iff h).mp h0))
        (sq_pos_of_pos hs).ne')
  · have hns : ¬ IsStrictTriangle (s * a) (s * b) (s * c) :=
      fun hc ↦ h ((isStrictTriangle_scale_iff hs).mp hc)
    simp only [discreteSectionalCurvature_def, h, hns, false_and, ↓reduceDIte, zero_div]

/-- Strict anti-monotonicity of `discreteSectionalCurvature a b` in `c ∈ (|a - b|, a + b)`. -/
theorem discreteSectionalCurvature_strictAnti_hyp {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    StrictAntiOn (discreteSectionalCurvature a b) (Ioo |a - b| (a + b)) := by
  wlog hba : b ≤ a generalizing a b
  · intro c₁ hc₁ c₂ hc₂ hlt
    rw [discreteSectionalCurvature_comm_legs a b c₁, discreteSectionalCurvature_comm_legs a b c₂]
    exact this hb ha (le_of_not_ge hba) (by rwa [abs_sub_comm, add_comm])
      (by rwa [abs_sub_comm, add_comm]) hlt
  intro c₁ hc₁ c₂ hc₂ hlt
  have ht₁ := (isStrictTriangle_iff_mem_Ioo ha hb).mpr hc₁
  have ht₂ := (isStrictTriangle_iff_mem_Ioo ha hb).mpr hc₂
  have hc₁_pos := (isStrictTriangle_iff.mp ht₁).2.2.1
  have hc₂_pos := (isStrictTriangle_iff.mp ht₂).2.2.1
  set K₁ := discreteSectionalCurvature a b c₁; set K₂ := discreteSectionalCurvature a b c₂
  have hsq_lt : c₁ ^ 2 < c₂ ^ 2 := by nlinarith
  rcases lt_trichotomy (c₁ ^ 2) (a ^ 2 + b ^ 2) with h1_lt | h1_eq | h1_gt
  · have hK₁_pos : 0 < K₁ := (discreteSectionalCurvature_pos_iff ht₁).mpr h1_lt
    rcases lt_or_ge (c₂ ^ 2) (a ^ 2 + b ^ 2) with h2_lt | h2_ge
    · have hK₂_pos : 0 < K₂ := (discreteSectionalCurvature_pos_iff ht₂).mpr h2_lt
      have hle_a (c K : ℝ) (hKle : K ≤ Real.pi ^ 2 / (max a (max b c)) ^ 2) :
          Real.sqrt K ≤ Real.pi / a :=
        (sqrt_le_pi_div (lt_of_lt_of_le ha (le_max_left _ _)) hKle).trans
          (div_le_div_of_nonneg_left Real.pi_pos.le ha (le_max_left _ _))
      have h1_sph := sphHypotenuse_eq_of_pos_root ha hc₁_pos
        ⟨hK₁_pos, discreteSectionalCurvature_le_bound ht₁⟩
        (masterResidual_discreteSectionalCurvature ht₁)
      have h2_sph := sphHypotenuse_eq_of_pos_root ha hc₂_pos
        ⟨hK₂_pos, discreteSectionalCurvature_le_bound ht₂⟩
        (masterResidual_discreteSectionalCurvature ht₂)
      have ht₂_lt : Real.sqrt K₂ < Real.sqrt K₁ := by_contra fun hle ↦ by
        linarith [(strictAntiOn_sphHypotenuse hb hba).antitoneOn
          ⟨Real.sqrt_pos.mpr hK₁_pos, hle_a c₁ K₁ (discreteSectionalCurvature_le_bound ht₁)⟩
          ⟨Real.sqrt_pos.mpr hK₂_pos, hle_a c₂ K₂ (discreteSectionalCurvature_le_bound ht₂)⟩
          (not_lt.mp hle)]
      have hsq : Real.sqrt K₂ ^ 2 < Real.sqrt K₁ ^ 2 := by nlinarith [Real.sqrt_nonneg K₂]
      rwa [Real.sq_sqrt hK₂_pos.le, Real.sq_sqrt hK₁_pos.le] at hsq
    · exact (by_contra fun hpos ↦ not_lt.mpr h2_ge
        ((discreteSectionalCurvature_pos_iff ht₂).mp (not_le.mp hpos)) : K₂ ≤ 0).trans_lt hK₁_pos
  · linarith [(discreteSectionalCurvature_eq_zero_iff ht₁).mpr h1_eq,
      (discreteSectionalCurvature_neg_iff ht₂).mpr (by linarith)]
  · have hK₁_neg : K₁ < 0 := (discreteSectionalCurvature_neg_iff ht₁).mpr h1_gt
    have hK₂_neg : K₂ < 0 := (discreteSectionalCurvature_neg_iff ht₂).mpr (h1_gt.trans hsq_lt)
    have h1_hyp := hypHypotenuse_eq_of_neg_root hc₁_pos hK₁_neg
      (masterResidual_discreteSectionalCurvature ht₁)
    have h2_hyp := hypHypotenuse_eq_of_neg_root hc₂_pos hK₂_neg
      (masterResidual_discreteSectionalCurvature ht₂)
    have ht₁_lt : Real.sqrt (-K₁) < Real.sqrt (-K₂) := by_contra fun hle ↦ by
      linarith [(strictMonoOn_hypHypotenuse ha hb).monotoneOn
        (Real.sqrt_pos.mpr (neg_pos.mpr hK₂_neg)) (Real.sqrt_pos.mpr (neg_pos.mpr hK₁_neg))
        (not_lt.mp hle)]
    have hsq : Real.sqrt (-K₁) ^ 2 < Real.sqrt (-K₂) ^ 2 := by nlinarith [Real.sqrt_nonneg (-K₁)]
    rw [Real.sq_sqrt (neg_pos.mpr hK₁_neg).le, Real.sq_sqrt (neg_pos.mpr hK₂_neg).le] at hsq
    linarith

/-- Exact spherical witness: `(1, 1, 1)` has curvature `(π / 2) ^ 2`. -/
theorem discreteSectionalCurvature_one_one_one :
    discreteSectionalCurvature 1 1 1 = (Real.pi / 2) ^ 2 :=
  discreteSectionalCurvature_eq_of_root (isStrictTriangle_iff.mpr (by norm_num))
    (by rw [show max (1 : ℝ) (max 1 1) = 1 by norm_num]; nlinarith [Real.pi_pos])
    (by rw [masterResidual_sq, one_mul, Real.cos_pi_div_two]; ring) (Or.inl (by positivity))

/-- Exact Euclidean witness: `(3, 4, 5)` has zero curvature. -/
theorem discreteSectionalCurvature_three_four_five : discreteSectionalCurvature 3 4 5 = 0 :=
  (discreteSectionalCurvature_eq_zero_iff (isStrictTriangle_iff.mpr (by norm_num))).mpr
    (by norm_num)

/-- Exact hyperbolic witness: `(1, 1, arcosh (cosh 1 * cosh 1))` has curvature `-1`. -/
theorem discreteSectionalCurvature_hyperbolic_witness :
    discreteSectionalCurvature 1 1 (Real.arcosh (Real.cosh 1 * Real.cosh 1)) = -1 := by
  set c := Real.arcosh (Real.cosh 1 * Real.cosh 1)
  have hp1 : 1 < Real.cosh 1 * Real.cosh 1 := by nlinarith [Real.one_lt_cosh.mpr one_ne_zero]
  have hc_lt2 : c < 2 :=
    ((Real.arcosh_lt_arcosh (by linarith) (Real.cosh_pos 2)).mpr (by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.cosh_add]
      nlinarith [Real.sinh_pos_iff.mpr zero_lt_one])).trans_eq (Real.arcosh_cosh (by norm_num))
  exact discreteSectionalCurvature_eq_of_root
    (isStrictTriangle_iff.mpr ⟨zero_lt_one, zero_lt_one, Real.arcosh_pos hp1, by linarith,
      by linarith [Real.arcosh_pos hp1], by linarith [Real.arcosh_pos hp1]⟩)
    (by linarith [show (0 : ℝ) ≤ Real.pi ^ 2 / (max (1 : ℝ) (max 1 c)) ^ 2 by positivity])
    (by
      rw [masterResidual_of_neg (by norm_num : (-1 : ℝ) < 0)]
      simp only [neg_neg, Real.sqrt_one, mul_one, c, Real.cosh_arcosh hp1.le, sub_self])
    (Or.inl (by norm_num))
end DiscreteSectionalCurvatureAPI

end Papers.arxiv_2212_04406

end

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wojciech Górecki, Alberto Riccardi, Lorenzo
   Maccone, "Quantum metrology of noisy spreading channels", arXiv:2208.09386,
   https://arxiv.org/abs/2208.09386, DOI: https://doi.org/10.1103/PhysRevLett.129.240503.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09386.FisherInfo
public import Papers.arxiv_2208_09386.QuadratureMoments

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Instances.Rat

/-!
# Quadrature Fisher Information and Rayleigh's Curse (`main.tex` Appendix E, Part 2)

This module formalizes the general Rayleigh's curse analysis of Appendix E (`main.tex:924–973`) of
Górecki, Riccardi, and Maccone, *"Quantum metrology of noisy spreading channels"*:

* Exact score derivative `hasDerivAt_symMixDensity` and vanishing numerator
  `tendsto_deriv_symMixDensity_zero` (`main.tex:940`).
* Repaired pointwise limit `tendsto_symMix_fisherIntegrand` (`main.tex:961–966`), proved for every
  nonnegative `C²` density `f` (including degenerate zeros `f(x) = f''(x) = 0` via a local Glaeser
  inequality), together with the compiling counterexample `appendixE_piecewise_branch_discrepancy`
  refuting the swapped branch conditions printed at `main.tex:963–966`.
* Countability (and hence Lebesgue measure zero) of non-degenerate zeros
  `countable_zero_and_second_deriv_ne_zero` (repairing "at least countably many" at `main.tex:968`).
* General dominated-convergence Rayleigh's curse `tendsto_continuousFisherInfo_symMix_zero`
  (`main.tex:930, 949–951`).
* Unconditional convexity (`continuousFisherInfo_phaseAvg_le_symMix`, `main.tex:924–927`) and
  vanishing quadrature classical Fisher information as `α → 0` for every Schwartz probe state
  `ψ : 𝓢(ℝ, ℂ)` (`tendsto_continuousFisherInfo_phaseAvg_schwartz_zero`), instantiated explicitly
  for squeezed vacuum `|r, 0⟩` (`rayleigh_curse_squeezedVacuum`) and every Fock state `|N⟩`
  (`rayleigh_curse_fock`).
-/

public section

namespace Papers.arxiv_2208_09386

open MeasureTheory SchwartzMap ContinuousLinearMap Filter Topology
open scoped SchwartzMap Real Topology

/-! ### General Rayleigh's curse for symmetric mixtures of `C²` densities (`main.tex:930–968`) -/

/-- At any zero of a nonnegative function `f : ℝ → ℝ`, its derivative vanishes. -/
private lemma deriv_eq_zero_of_nonneg_eq_zero {f : ℝ → ℝ} (hf : ∀ y, 0 ≤ f y) {x : ℝ}
    (hx : f x = 0) : deriv f x = 0 :=
  IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall fun y ↦ by rw [hx]; exact hf y)

/-- Exact derivative of `α ↦ symMixDensity f α φ x` for a differentiable density `f`. -/
theorem hasDerivAt_symMixDensity {f : ℝ → ℝ} (hf : Differentiable ℝ f) (α φ x : ℝ) :
    HasDerivAt (fun t ↦ symMixDensity f t φ x)
      ((Real.sqrt 2 * Real.cos φ / 2) *
        (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv f (x - Real.sqrt 2 * α * Real.cos φ))) α := by
  have hfun : (fun t ↦ symMixDensity f t φ x) =
      fun t ↦ (1 / 2) * (f (x + Real.sqrt 2 * t * Real.cos φ) +
        f (x - Real.sqrt 2 * t * Real.cos φ)) := by
    funext t; exact symMixDensity_eq f t φ x
  rw [hfun]
  have hp : HasDerivAt (fun t : ℝ ↦ x + Real.sqrt 2 * t * Real.cos φ)
      (Real.sqrt 2 * Real.cos φ) α := by
    have h1 := ((hasDerivAt_id' α).const_mul (Real.sqrt 2)).mul_const (Real.cos φ)
    have h2 := h1.const_add x
    convert h2 using 1; ring
  have hm : HasDerivAt (fun t : ℝ ↦ x - Real.sqrt 2 * t * Real.cos φ)
      (-(Real.sqrt 2 * Real.cos φ)) α := by
    have h1 := ((hasDerivAt_id' α).const_mul (Real.sqrt 2)).mul_const (Real.cos φ)
    have h2 := (hasDerivAt_const α x).fun_sub h1
    convert h2 using 1; ring
  have hf1 : HasDerivAt (fun t ↦ f (x + Real.sqrt 2 * t * Real.cos φ))
      (deriv f (x + Real.sqrt 2 * α * Real.cos φ) * (Real.sqrt 2 * Real.cos φ)) α :=
    (hf (x + Real.sqrt 2 * α * Real.cos φ)).hasDerivAt.comp α hp
  have hf2 : HasDerivAt (fun t ↦ f (x - Real.sqrt 2 * t * Real.cos φ))
      (deriv f (x - Real.sqrt 2 * α * Real.cos φ) * (-(Real.sqrt 2 * Real.cos φ))) α :=
    (hf (x - Real.sqrt 2 * α * Real.cos φ)).hasDerivAt.comp α hm
  have hsum := (hf1.fun_add hf2).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  ring

/-- **Score numerator vanishes at `α = 0`** (`main.tex:940`): for any `C¹` function `f`,
`lim_{α → 0} ∂_α p(x | α) = 0` for every `x` and `φ`. -/
theorem tendsto_deriv_symMixDensity_zero {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (φ x : ℝ) :
    Tendsto (fun α ↦ deriv (fun t ↦ symMixDensity f t φ x) α) (𝓝 (0 : ℝ)) (𝓝 0) := by
  have hdiff : Differentiable ℝ f := hf.differentiable one_ne_zero
  have heq : (fun α ↦ deriv (fun t ↦ symMixDensity f t φ x) α) =
      fun α ↦ (Real.sqrt 2 * Real.cos φ / 2) *
        (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv f (x - Real.sqrt 2 * α * Real.cos φ)) := by
    funext α; exact (hasDerivAt_symMixDensity hdiff α φ x).deriv
  rw [heq]
  have hcont_d : Continuous (deriv f) := hf.continuous_deriv_one
  have hcont : Continuous fun α : ℝ ↦
      (Real.sqrt 2 * Real.cos φ / 2) *
        (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv f (x - Real.sqrt 2 * α * Real.cos φ)) := by
    fun_prop
  simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto

/-- Local Glaeser inequality: if `f : ℝ → ℝ` is nonnegative and `C²`, with `f x = 0` and
`|f'' y| ≤ ε` for all `|y - x| < 2 δ`, then `(f' y)² ≤ 2 ε f(y)` for all `|y - x| < δ`. -/
private lemma glaeser_ineq_local {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiff ℝ 2 f)
    {x δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) (hfx : f x = 0)
    (hbound : ∀ y, |y - x| < 2 * δ → |deriv (deriv f) y| ≤ ε)
    {y : ℝ} (hy : |y - x| < δ) :
    (deriv f y) ^ 2 ≤ 2 * ε * f y := by
  have hdiff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv f) := hf_c2.differentiable_deriv_two
  have hfx' : deriv f x = 0 := deriv_eq_zero_of_nonneg_eq_zero hf_nn hfx
  have hfy_bound : |deriv f y| < ε * δ := by
    rcases eq_or_ne y x with rfl | hne
    · rw [hfx', abs_zero]; positivity
    · have hmv : ∃ z ∈ Set.uIoo x y, deriv (deriv f) z * (y - x) = deriv f y - deriv f x := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope (deriv f) hlt
            hdiff'.continuous.continuousOn (fun t _ ↦ (hdiff' t).differentiableWithinAt)
          refine ⟨z, by rw [Set.uIoo_of_ge hlt.le]; exact hz, ?_⟩
          have hsub : x - y ≠ 0 := sub_ne_zero.mpr hlt.ne'
          rw [eq_div_iff hsub] at heq
          linarith
        · obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope (deriv f) hgt
            hdiff'.continuous.continuousOn (fun t _ ↦ (hdiff' t).differentiableWithinAt)
          refine ⟨z, by rw [Set.uIoo_of_le hgt.le]; exact hz, ?_⟩
          have hsub : y - x ≠ 0 := sub_ne_zero.mpr hgt.ne'
          rw [eq_div_iff hsub] at heq
          linarith
      obtain ⟨z, hz, heq⟩ := hmv
      have hz_dist : |z - x| < 2 * δ := by
        rw [abs_lt] at hy ⊢
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [Set.uIoo_of_ge hlt.le] at hz; constructor <;> linarith [hz.1, hz.2]
        · rw [Set.uIoo_of_le hgt.le] at hz; constructor <;> linarith [hz.1, hz.2]
      have hdz : |deriv (deriv f) z| ≤ ε := hbound z hz_dist
      rw [hfx', sub_zero] at heq
      rw [← heq, abs_mul]
      calc
        |deriv (deriv f) z| * |y - x| ≤ ε * |y - x| :=
          mul_le_mul_of_nonneg_right hdz (abs_nonneg _)
        _ < ε * δ := mul_lt_mul_of_pos_left hy hε
  set h : ℝ := -deriv f y / ε
  have hh_lt : |h| < δ := by
    dsimp only [h]
    rw [abs_div, abs_neg, abs_of_pos hε, div_lt_iff₀ hε]
    linarith [hfy_bound]
  let g : ℝ → ℝ := fun t ↦ f (y + t) - f y - t * deriv f y - (ε / 2) * t ^ 2
  have hg0 : g 0 = 0 := by simp [g]
  have hg' (t : ℝ) : HasDerivAt g (deriv f (y + t) - deriv f y - ε * t) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ f (y + s)) (deriv f (y + t) * 1) t :=
      (hdiff (y + t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add y)
    have h2 := h1.sub_const (f y)
    have h3 := h2.fun_sub ((hasDerivAt_id' t).mul_const (deriv f y))
    have h4 := h3.fun_sub ((hasDerivAt_pow 2 t).const_mul (ε / 2))
    convert h4 using 1
    ring
  have hg'' (t : ℝ) : HasDerivAt (fun s ↦ deriv f (y + s) - deriv f y - ε * s)
      (deriv (deriv f) (y + t) - ε) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ deriv f (y + s)) (deriv (deriv f) (y + t) * 1) t :=
      (hdiff' (y + t)).hasDerivAt.comp t ((hasDerivAt_id' t).const_add y)
    have h2 := h1.sub_const (deriv f y)
    have h3 := h2.fun_sub ((hasDerivAt_id' t).const_mul ε)
    convert h3 using 1
    ring
  have hg''_nonpos : ∀ t, |t| < δ → deriv (deriv f) (y + t) - ε ≤ 0 := fun t ht ↦ by
    have hdist : |(y + t) - x| < 2 * δ := by
      calc
        |(y + t) - x| = |(y - x) + t| := by congr 1; ring
        _ ≤ |y - x| + |t| := abs_add_le _ _
        _ < δ + δ := add_lt_add hy ht
        _ = 2 * δ := by ring
    linarith [(abs_le.mp (hbound (y + t) hdist)).2]
  have hg_h_nonpos : g h ≤ 0 := by
    let g' : ℝ → ℝ := fun t ↦ deriv f (y + t) - deriv f y - ε * t
    have hg'_cont : Continuous g' := by
      have hc : Continuous (deriv f) := hdiff'.continuous
      dsimp only [g']; fun_prop
    have hg'_anti : AntitoneOn g' (Set.Ioo (-δ) δ) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ioo (-δ) δ) hg'_cont.continuousOn
        (fun t _ ↦ (hg'' t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
      rw [interior_Ioo] at ht
      rw [(hg'' t).deriv]
      exact hg''_nonpos t (abs_lt.mpr ⟨ht.1, ht.2⟩)
    rcases le_or_gt 0 h with hh0 | hh0
    · have hg_anti : AntitoneOn g (Set.Icc 0 h) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 h)
          (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hg' t).deriv]
        have ht_mem : t ∈ Set.Ioo (-δ) δ :=
          ⟨by linarith [ht.1], by linarith [ht.2, (abs_lt.mp hh_lt).2]⟩
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
        have := hg'_anti h0_mem ht_mem ht.1.le
        simpa [g'] using this
      simpa [hg0] using hg_anti (Set.left_mem_Icc.mpr hh0) (Set.right_mem_Icc.mpr hh0) hh0
    · have hg_mono : MonotoneOn g (Set.Icc h 0) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc h 0)
          (fun t _ ↦ (hg' t).continuousAt.continuousWithinAt)
          (fun t _ ↦ (hg' t).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
        rw [interior_Icc] at ht
        rw [(hg' t).deriv]
        have ht_mem : t ∈ Set.Ioo (-δ) δ :=
          ⟨by linarith [ht.1, (abs_lt.mp hh_lt).1], by linarith [ht.2]⟩
        have h0_mem : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨by linarith, hδ⟩
        have := hg'_anti ht_mem h0_mem ht.2.le
        simpa [g'] using this
      simpa [hg0] using hg_mono (Set.left_mem_Icc.mpr hh0.le) (Set.right_mem_Icc.mpr hh0.le) hh0.le
  have hval : g h = f (y + h) - f y + (deriv f y) ^ 2 / (2 * ε) := by
    dsimp only [g, h]
    field_simp [hε.ne']
    ring
  have hf_yh : 0 ≤ f (y + h) := hf_nn (y + h)
  rw [hval] at hg_h_nonpos
  have hdiv : (deriv f y) ^ 2 / (2 * ε) ≤ f y := by linarith
  rwa [div_le_iff₀ (by positivity : 0 < 2 * ε), mul_comm (f y)] at hdiv

/-- **Pointwise limit of the symmetric-mixture Fisher integrand** (repaired `main.tex:961–966`):
for any nonnegative `C²` function `f : ℝ → ℝ`, any phase `φ`, and any point `x`,
`lim_{α → 0, α ≠ 0} (∂_α p(x | α))² / p(x | α) = if f x = 0 then 4 cos²(φ) f''(x) else 0`. -/
theorem tendsto_symMix_fisherIntegrand {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_c2 : ContDiff ℝ 2 f) (φ x : ℝ) :
    Tendsto (fun α ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x)
      (𝓝[≠] (0 : ℝ)) (𝓝 (if f x = 0 then 4 * Real.cos φ ^ 2 * deriv (deriv f) x else 0)) := by
  have hdiff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hf_c1 : ContDiff ℝ 1 f := hf_c2.of_le (by norm_num)
  have hdiff' : Differentiable ℝ (deriv f) := hf_c2.differentiable_deriv_two
  have hcont'' : Continuous (deriv (deriv f)) :=
    ((hf_c2 : ContDiff ℝ (1 + 1) f).deriv').continuous_deriv_one
  have hp_nn_all (α : ℝ) : 0 ≤ symMixDensity f α φ x := by
    rw [symMixDensity_eq]
    linarith [hf_nn (x + Real.sqrt 2 * α * Real.cos φ),
      hf_nn (x - Real.sqrt 2 * α * Real.cos φ)]
  by_cases hfx : f x = 0
  · simp only [hfx, ite_true]
    set c : ℝ := Real.sqrt 2 * Real.cos φ
    have hc_sq : c ^ 2 = 2 * Real.cos φ ^ 2 := by
      dsimp only [c]; rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    by_cases hc0 : c = 0
    · have hcos0 : Real.cos φ = 0 := by
        have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
        exact (mul_eq_zero.mp hc0).resolve_left hs2
      have hzero : (fun α ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 /
          symMixDensity f α φ x) = fun _ ↦ 0 := by
        funext α
        rw [(hasDerivAt_symMixDensity hdiff α φ x).deriv, hcos0]
        simp
      rw [hzero, hcos0]
      simp
    · have hfx' : deriv f x = 0 := deriv_eq_zero_of_nonneg_eq_zero hf_nn hfx
      have hderiv_slope :
          Tendsto (fun t : ℝ ↦ t⁻¹ * (deriv f (x + t) - deriv f x))
            (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) x)) := by
        simpa [smul_eq_mul] using (hasDerivAt_iff_tendsto_slope_zero.mp (hdiff' x).hasDerivAt)
      have hp'_div :
          Tendsto (fun α : ℝ ↦ deriv (fun t ↦ symMixDensity f t φ x) α / α)
            (𝓝[≠] (0 : ℝ)) (𝓝 (c ^ 2 * deriv (deriv f) x)) := by
        have h1 : Tendsto (fun α : ℝ ↦ (c * α)⁻¹ * (deriv f (x + c * α) - deriv f x))
            (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) x)) := by
          refine hderiv_slope.comp ?_
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous fun α : ℝ ↦ c * α := by fun_prop
            simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
            exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero hc0 hα)
        have h2 : Tendsto (fun α : ℝ ↦ ((-c) * α)⁻¹ * (deriv f (x + (-c) * α) - deriv f x))
            (𝓝[≠] (0 : ℝ)) (𝓝 (deriv (deriv f) x)) := by
          refine hderiv_slope.comp ?_
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
          · have hc : Continuous fun α : ℝ ↦ (-c) * α := by fun_prop
            have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left
              (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
            rw [mul_zero] at ht
            exact ht
          · filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
            exact Set.mem_compl_singleton_iff.mpr (mul_ne_zero (neg_ne_zero.mpr hc0) hα)
        have hcomb := ((h1.add h2).const_mul (c ^ 2 / 2))
        have hlim : (c ^ 2 / 2) * (deriv (deriv f) x + deriv (deriv f) x) =
            c ^ 2 * deriv (deriv f) x := by ring
        rw [hlim] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
        rw [(hasDerivAt_symMixDensity hdiff α φ x).deriv]
        have hsub1 : x + Real.sqrt 2 * α * Real.cos φ = x + c * α := by dsimp only [c]; ring
        have hsub2 : x - Real.sqrt 2 * α * Real.cos φ = x + (-c) * α := by dsimp only [c]; ring
        rw [hsub1, hsub2, hfx', sub_zero, sub_zero]
        dsimp only [c]
        have hne : Real.sqrt 2 * Real.cos φ ≠ 0 := hc0
        field_simp [hne, hα]
        ring
      have hp_div :
          Tendsto (fun α : ℝ ↦ symMixDensity f α φ x / α ^ 2)
            (𝓝[≠] (0 : ℝ)) (𝓝 ((c ^ 2 / 2) * deriv (deriv f) x)) := by
        rw [Metric.tendsto_nhdsWithin_nhds] at hp'_div ⊢
        intro ε hε
        obtain ⟨δ, hδ, hδ_prop⟩ := hp'_div (2 * ε) (by positivity)
        refine ⟨δ, hδ, fun α hα_ne hα_dist ↦ ?_⟩
        have hα0 : α ≠ 0 := hα_ne
        have hp0 : symMixDensity f 0 φ x = 0 := by rw [symMixDensity_eq]; simp [hfx]
        have hcmvt : ∃ ξ : ℝ, ξ ≠ 0 ∧ |ξ| < |α| ∧
            symMixDensity f α φ x / α ^ 2 =
              deriv (fun t ↦ symMixDensity f t φ x) ξ / (2 * ξ) := by
          rcases lt_or_gt_of_ne hα0 with hlt | hgt
          · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
              (f := fun t ↦ symMixDensity f t φ x)
              (f' := fun t ↦ deriv (fun s ↦ symMixDensity f s φ x) t)
              (g := fun t : ℝ ↦ t ^ 2) (g' := fun t : ℝ ↦ 2 * t) hlt
              (fun t _ ↦ (hasDerivAt_symMixDensity hdiff t φ x).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hasDerivAt_symMixDensity hdiff t φ x).deriv ▸
                (hasDerivAt_symMixDensity hdiff t φ x))
              ((continuous_pow 2).continuousOn)
              (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
            have hξ_ne : ξ ≠ 0 := hξ.2.ne
            refine ⟨ξ, hξ_ne, ?_, ?_⟩
            · rw [abs_of_neg hξ.2, abs_of_neg hlt]; linarith [hξ.1]
            · simp only [hp0, zero_pow (by norm_num : 2 ≠ 0), zero_sub] at heq
              rw [div_eq_div_iff (pow_ne_zero 2 hα0) (mul_ne_zero two_ne_zero hξ_ne)]
              linarith
          · obtain ⟨ξ, hξ, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
              (f := fun t ↦ symMixDensity f t φ x)
              (f' := fun t ↦ deriv (fun s ↦ symMixDensity f s φ x) t)
              (g := fun t : ℝ ↦ t ^ 2) (g' := fun t : ℝ ↦ 2 * t) hgt
              (fun t _ ↦ (hasDerivAt_symMixDensity hdiff t φ x).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hasDerivAt_symMixDensity hdiff t φ x).deriv ▸
                (hasDerivAt_symMixDensity hdiff t φ x))
              ((continuous_pow 2).continuousOn)
              (fun t _ ↦ by convert hasDerivAt_pow 2 t using 1; ring)
            have hξ_ne : ξ ≠ 0 := hξ.1.ne'
            refine ⟨ξ, hξ_ne, ?_, ?_⟩
            · rw [abs_of_pos hξ.1, abs_of_pos hgt]; exact hξ.2
            · simp only [hp0, zero_pow (by norm_num : 2 ≠ 0), sub_zero] at heq
              rw [div_eq_div_iff (pow_ne_zero 2 hα0) (mul_ne_zero two_ne_zero hξ_ne)]
              linarith
        obtain ⟨ξ, hξ_ne, hξ_lt, hratio⟩ := hcmvt
        have hξ_dist : dist ξ 0 < δ := by
          rw [Real.dist_eq, sub_zero] at hα_dist ⊢
          exact hξ_lt.trans hα_dist
        have hclose := hδ_prop hξ_ne hξ_dist
        rw [Real.dist_eq] at hclose
        rw [hratio, Real.dist_eq]
        have hid : deriv (fun t ↦ symMixDensity f t φ x) ξ / (2 * ξ) -
            (c ^ 2 / 2) * deriv (deriv f) x =
            (deriv (fun t ↦ symMixDensity f t φ x) ξ / ξ -
              c ^ 2 * deriv (deriv f) x) / 2 := by ring
        rw [hid, abs_div, show |(2 : ℝ)| = 2 by norm_num]
        linarith
      have hdd_nonneg : 0 ≤ deriv (deriv f) x := by
        have hlim_nn : 0 ≤ (c ^ 2 / 2) * deriv (deriv f) x :=
          ge_of_tendsto hp_div (Filter.Eventually.of_forall fun α ↦
            div_nonneg (hp_nn_all α) (sq_nonneg α))
        have hc2_pos : 0 < c ^ 2 / 2 := by positivity
        exact nonneg_of_mul_nonneg_right hlim_nn hc2_pos
      rcases eq_or_lt_of_le hdd_nonneg with hdd0 | hdd_pos
      · rw [← hdd0, mul_zero, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        set ε' : ℝ := ε / (4 * c ^ 2)
        have hε'_pos : 0 < ε' := by positivity
        obtain ⟨δ₀, hδ₀, hcont_bound⟩ :=
          Metric.continuousAt_iff.mp (hcont''.continuousAt (x := x)) ε' hε'_pos
        set δ : ℝ := δ₀ / 2
        have hδ : 0 < δ := by positivity
        have hgl_bound : ∀ y, |y - x| < 2 * δ → |deriv (deriv f) y| ≤ ε' := fun y hy ↦ by
          have hy_dist : dist y x < δ₀ := by
            rw [Real.dist_eq]; dsimp only [δ] at hy; linarith
          have h := hcont_bound hy_dist
          rw [Real.dist_eq, ← hdd0, sub_zero] at h
          exact h.le
        refine ⟨δ / |c|, by positivity, fun α _ hα_dist ↦ ?_⟩
        rw [Real.dist_eq, sub_zero] at hα_dist ⊢
        have hcα : |c * α| < δ := by
          rw [abs_mul, mul_comm, ← lt_div_iff₀ (abs_pos.mpr hc0)]
          exact hα_dist
        have hy1 : |(x + c * α) - x| < δ := by simpa using hcα
        have hy2 : |(x - c * α) - x| < δ := by simpa [abs_neg] using hcα
        have hg1 := glaeser_ineq_local hf_nn hf_c2 hδ hε'_pos hfx hgl_bound hy1
        have hg2 := glaeser_ineq_local hf_nn hf_c2 hδ hε'_pos hfx hgl_bound hy2
        have hp_nn : 0 ≤ symMixDensity f α φ x := hp_nn_all α
        rw [abs_of_nonneg (div_nonneg (sq_nonneg _) hp_nn)]
        rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
        · rw [← hp0, div_zero]; exact hε
        · rw [div_lt_iff₀ hp_pos, (hasDerivAt_symMixDensity hdiff α φ x).deriv]
          have hsub1 : x + Real.sqrt 2 * α * Real.cos φ = x + c * α := by dsimp only [c]; ring
          have hsub2 : x - Real.sqrt 2 * α * Real.cos φ = x - c * α := by dsimp only [c]; ring
          rw [hsub1, hsub2]
          have hcs : (deriv f (x + c * α) - deriv f (x - c * α)) ^ 2 ≤
              2 * ((deriv f (x + c * α)) ^ 2 + (deriv f (x - c * α)) ^ 2) := by
            nlinarith [sq_nonneg (deriv f (x + c * α) + deriv f (x - c * α))]
          have hp_sum : f (x + c * α) + f (x - c * α) = 2 * symMixDensity f α φ x := by
            rw [symMixDensity_eq, hsub1, hsub2]; ring
          have hnum_le : ((c / 2) * (deriv f (x + c * α) - deriv f (x - c * α))) ^ 2 ≤
              (ε / 2) * symMixDensity f α φ x := by
            have h1 : ((c / 2) * (deriv f (x + c * α) - deriv f (x - c * α))) ^ 2 =
                (c ^ 2 / 4) * (deriv f (x + c * α) - deriv f (x - c * α)) ^ 2 := by ring
            rw [h1]
            have h2 : (c ^ 2 / 4) * (deriv f (x + c * α) - deriv f (x - c * α)) ^ 2 ≤
                (c ^ 2 / 4) * (2 * (2 * ε' * f (x + c * α) + 2 * ε' * f (x - c * α))) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              linarith
            have h3 : (c ^ 2 / 4) * (2 * (2 * ε' * f (x + c * α) + 2 * ε' * f (x - c * α))) =
                (ε / 2) * symMixDensity f α φ x := by
              rw [show 2 * ε' * f (x + c * α) + 2 * ε' * f (x - c * α) =
                2 * ε' * (f (x + c * α) + f (x - c * α)) by ring, hp_sum]
              dsimp only [ε']
              field_simp [hc0]
              ring
            linarith
          have hstrict : (ε / 2) * symMixDensity f α φ x < ε * symMixDensity f α φ x := by
            nlinarith
          have hmeq : (Real.sqrt 2 * Real.cos φ / 2) = c / 2 := rfl
          rw [hmeq]
          linarith
      · have hden_ne : (c ^ 2 / 2) * deriv (deriv f) x ≠ 0 := by positivity
        have hq := (hp'_div.pow 2).div hp_div hden_ne
        have hlim : (c ^ 2 * deriv (deriv f) x) ^ 2 / ((c ^ 2 / 2) * deriv (deriv f) x) =
            4 * Real.cos φ ^ 2 * deriv (deriv f) x := by
          field_simp [hc0, hdd_pos.ne']
          rw [hc_sq]; ring
        rw [hlim] at hq
        refine hq.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with α (hα : α ≠ 0)
        simp only [Pi.div_apply]
        field_simp [hα]
  · simp only [hfx, ite_false]
    have hnum : Tendsto (fun α ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      simpa using ((tendsto_deriv_symMixDensity_zero hf_c1 φ x).mono_left nhdsWithin_le_nhds).pow 2
    have hden : Tendsto (fun α ↦ symMixDensity f α φ x) (𝓝[≠] (0 : ℝ)) (𝓝 (f x)) := by
      have hcont : Continuous fun α ↦ symMixDensity f α φ x := by
        have heq : (fun α ↦ symMixDensity f α φ x) =
            fun α ↦ (1 / 2) * (f (x + Real.sqrt 2 * α * Real.cos φ) +
              f (x - Real.sqrt 2 * α * Real.cos φ)) := by
          funext α; exact symMixDensity_eq f α φ x
        rw [heq]
        have hc : Continuous f := hdiff.continuous
        fun_prop
      have h0 : symMixDensity f 0 φ x = f x := by rw [symMixDensity_eq]; simp; ring
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hdiv := hnum.div hden hfx
    rw [zero_div] at hdiv
    exact hdiv.congr fun α ↦ rfl

/-- **Compiling counterexample to the swapped branch conditions at `main.tex:963–966`**
(`arXiv:2208.09386`, Appendix E): for the vacuum quadrature density
`f = quadratureDensity (fockSchwartz 0)` at `x = 0` and `φ = 0`, we have `f(0) = 1 / √π ≠ 0`
and `4 cos²(0) f''(0) = -8 / √π ≠ 0`, whereas the actual pointwise limit of
`(∂_α p(0 | α))² / p(0 | α)` as `α → 0` is `0` (not `4 cos²(0) f''(0)`). -/
theorem appendixE_piecewise_branch_discrepancy :
    let f := quadratureDensity (fockSchwartz 0)
    f 0 ≠ 0 ∧
    4 * Real.cos 0 ^ 2 * deriv (deriv f) 0 ≠ 0 ∧
    Tendsto (fun α ↦ (deriv (fun t ↦ symMixDensity f t 0 0) α) ^ 2 / symMixDensity f α 0 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  intro f
  have hf_eq : f = fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2) := by
    funext x
    have h0 := quadratureDensity_squeezedVacuum 0 x
    rw [squeezedVacuumSchwartz_eq, squeezeSchwartz_zero, id_apply] at h0
    simpa [f] using h0
  have hf0 : f 0 ≠ 0 := by
    rw [hf_eq]; simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
  have hdd0 : deriv (deriv f) 0 = -2 * (Real.sqrt Real.pi)⁻¹ := by
    rw [hf_eq]
    have hd1 : deriv (fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * Real.exp (-x ^ 2)) =
        fun x : ℝ ↦ (-2 * (Real.sqrt Real.pi)⁻¹) * (x * Real.exp (-x ^ 2)) := by
      funext x
      have hpoly : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * x) x := by
        have := (hasDerivAt_pow 2 x).neg
        convert this using 1; ring
      have hd := hpoly.exp.const_mul (Real.sqrt Real.pi)⁻¹
      convert hd.deriv using 1; ring
    rw [hd1]
    have hpoly : HasDerivAt (fun t : ℝ ↦ -t ^ 2) (-2 * (0 : ℝ)) 0 := by
      have := (hasDerivAt_pow 2 (0 : ℝ)).neg
      convert this using 1; ring
    have hd2 := ((hasDerivAt_id' (0 : ℝ)).fun_mul hpoly.exp).const_mul (-2 * (Real.sqrt Real.pi)⁻¹)
    simpa using hd2.deriv
  have hf_c2 : ContDiff ℝ 2 f := by
    rw [hf_eq]
    have hpoly : ContDiff ℝ 2 (fun x : ℝ ↦ -x ^ 2) := (contDiff_id.pow 2).neg
    exact contDiff_const.mul hpoly.exp
  have hlim := tendsto_symMix_fisherIntegrand (quadratureDensity_nonneg (fockSchwartz 0)) hf_c2 0 0
  have hf0' : quadratureDensity (fockSchwartz 0) 0 ≠ 0 := hf0
  simp only [hf0', ite_false] at hlim
  refine ⟨hf0, ?_, hlim⟩
  rw [Real.cos_zero, one_pow, mul_one, hdd0]
  have hpi : (Real.sqrt Real.pi)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne'
  intro h
  have : (Real.sqrt Real.pi)⁻¹ = 0 := by linarith
  exact hpi this

/-- **Countability of non-degenerate zeros** (repaired `main.tex:968`): for any nonnegative `C²`
function `f : ℝ → ℝ`, the set `{x : ℝ | f x = 0 ∧ f''(x) ≠ 0}` consists of isolated points, hence
is at most countable (and thus has Lebesgue measure zero). -/
theorem countable_zero_and_second_deriv_ne_zero {f : ℝ → ℝ} (hf_nn : ∀ y, 0 ≤ f y)
    (hf_c2 : ContDiff ℝ 2 f) :
    {x : ℝ | f x = 0 ∧ deriv (deriv f) x ≠ 0}.Countable := by
  have hdiff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hdiff' : Differentiable ℝ (deriv f) := hf_c2.differentiable_deriv_two
  have hcont'' : Continuous (deriv (deriv f)) :=
    ((hf_c2 : ContDiff ℝ (1 + 1) f).deriv').continuous_deriv_one
  set S : Set ℝ := {x : ℝ | f x = 0 ∧ deriv (deriv f) x ≠ 0}
  have hisol (x : S) : ∃ ab : ℚ × ℚ, (ab.1 : ℝ) < x.1 ∧ x.1 < (ab.2 : ℝ) ∧
      ∀ y ∈ S, (ab.1 : ℝ) < y → y < (ab.2 : ℝ) → y = x.1 := by
    have hfx : f x.1 = 0 := x.2.1
    have hfx' : deriv f x.1 = 0 := deriv_eq_zero_of_nonneg_eq_zero hf_nn hfx
    have hdd_pos : 0 < deriv (deriv f) x.1 := by
      rcases lt_or_gt_of_ne x.2.2 with hlt | hgt
      · exfalso
        obtain ⟨δ, hδ, hneg⟩ :=
          Metric.continuousAt_iff.mp (hcont''.continuousAt (x := x.1)) (-(deriv (deriv f) x.1) / 2)
            (by linarith)
        have hfp_neg : ∀ t ∈ Set.Ioo x.1 (x.1 + δ / 2), deriv f t < 0 := fun t ht ↦ by
          obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope (deriv f) ht.1
            hdiff'.continuous.continuousOn (fun u _ ↦ (hdiff' u).differentiableWithinAt)
          have hz_dist : dist z x.1 < δ := by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hz.1])]; linarith [hz.2, ht.2]
          have h := hneg hz_dist
          rw [Real.dist_eq] at h
          have hdz : deriv (deriv f) z < 0 := by linarith [(abs_lt.mp h).2]
          rw [hfx', sub_zero] at heq
          have hpos : 0 < t - x.1 := by linarith [ht.1]
          rw [eq_div_iff hpos.ne'] at heq
          nlinarith
        obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f (show x.1 < x.1 + δ / 2 by linarith)
          hdiff.continuous.continuousOn (fun u _ ↦ (hdiff u).differentiableWithinAt)
        have hfz_neg : deriv f z < 0 := hfp_neg z hz
        rw [hfx, sub_zero] at heq
        have hpos : 0 < x.1 + δ / 2 - x.1 := by linarith
        rw [eq_div_iff hpos.ne'] at heq
        have : f (x.1 + δ / 2) < 0 := by nlinarith
        linarith [hf_nn (x.1 + δ / 2)]
      · exact hgt
    obtain ⟨δ, hδ, hpos⟩ :=
      Metric.continuousAt_iff.mp (hcont''.continuousAt (x := x.1)) (deriv (deriv f) x.1 / 2)
        (by linarith)
    obtain ⟨a, ha1, ha2⟩ := exists_rat_btwn (show x.1 - δ < x.1 by linarith)
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (show x.1 < x.1 + δ by linarith)
    refine ⟨(a, b), ha2, hb1, fun y hy hya hyb ↦ ?_⟩
    by_contra hne
    have hdd_pos_on : ∀ t ∈ Set.Ioo (a : ℝ) (b : ℝ), 0 < deriv (deriv f) t := fun t ht ↦ by
      have ht_dist : dist t x.1 < δ := by
        rw [Real.dist_eq, abs_lt]; constructor <;> linarith [ht.1, ht.2, ha1, hb2]
      have h := hpos ht_dist
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f hlt
        hdiff.continuous.continuousOn (fun u _ ↦ (hdiff u).differentiableWithinAt)
      rw [hfx, hy.1, sub_self, zero_div] at heq
      obtain ⟨w, hw, heq2⟩ := exists_deriv_eq_slope (deriv f) hz.2
        hdiff'.continuous.continuousOn (fun u _ ↦ (hdiff' u).differentiableWithinAt)
      rw [hfx', heq, sub_self, zero_div] at heq2
      have hw_mem : w ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by linarith [hya, hz.1, hw.1], by linarith [hb1, hw.2]⟩
      linarith [hdd_pos_on w hw_mem]
    · obtain ⟨z, hz, heq⟩ := exists_deriv_eq_slope f hgt
        hdiff.continuous.continuousOn (fun u _ ↦ (hdiff u).differentiableWithinAt)
      rw [hy.1, hfx, sub_self, zero_div] at heq
      obtain ⟨w, hw, heq2⟩ := exists_deriv_eq_slope (deriv f) hz.1
        hdiff'.continuous.continuousOn (fun u _ ↦ (hdiff' u).differentiableWithinAt)
      rw [heq, hfx', sub_self, zero_div] at heq2
      have hw_mem : w ∈ Set.Ioo (a : ℝ) (b : ℝ) :=
        ⟨by linarith [ha2, hw.1], by linarith [hyb, hz.2, hw.2]⟩
      linarith [hdd_pos_on w hw_mem]
  choose F hF using hisol
  have hinj : Function.Injective F := by
    intro x₁ x₂ hEq
    have hx₂ := hF x₂
    rw [← hEq] at hx₂
    exact Subtype.ext ((hF x₁).2.2 x₂.1 x₂.2 hx₂.1 hx₂.2.1).symm
  exact Set.countable_coe_iff.mp (hinj.countable)

/-- **General Rayleigh's curse theorem** (`main.tex:930, 949–951`):
if `f : ℝ → ℝ` is nonnegative and `C²`, and there exists an integrable function `g : ℝ → ℝ`
dominating the symmetric-mixture Fisher integrand near `α = 0`, then
`lim_{α → 0, α ≠ 0} F_C(symMixDensity f · φ, α) = 0`. -/
theorem tendsto_continuousFisherInfo_symMix_zero {f g : ℝ → ℝ}
    (hf_nn : ∀ y, 0 ≤ f y) (hf_c2 : ContDiff ℝ 2 f) (φ : ℝ)
    (hg_int : Integrable g volume)
    (hdom : ∀ᶠ α in 𝓝[≠] (0 : ℝ), ∀ x : ℝ,
      (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x ≤ g x) :
    Tendsto (fun α ↦ continuousFisherInfo (fun x t ↦ symMixDensity f t φ x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  have hdiff : Differentiable ℝ f := hf_c2.differentiable (by norm_num)
  have hcont_d : Continuous (deriv f) := (hf_c2.of_le (by norm_num)).continuous_deriv_one
  have hmeas (α : ℝ) :
      AEStronglyMeasurable
        (fun x : ℝ ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x)
        volume := by
    have heq : (fun x : ℝ ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x) =
        fun x : ℝ ↦ ((Real.sqrt 2 * Real.cos φ / 2) *
          (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
            deriv f (x - Real.sqrt 2 * α * Real.cos φ))) ^ 2 /
          ((1 / 2) * (f (x + Real.sqrt 2 * α * Real.cos φ) +
            f (x - Real.sqrt 2 * α * Real.cos φ))) := by
      funext x; rw [(hasDerivAt_symMixDensity hdiff α φ x).deriv, symMixDensity_eq]
    rw [heq]
    have hnum_m : Measurable fun x : ℝ ↦ ((Real.sqrt 2 * Real.cos φ / 2) *
        (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv f (x - Real.sqrt 2 * α * Real.cos φ))) ^ 2 := by
      have hc : Continuous fun x : ℝ ↦ ((Real.sqrt 2 * Real.cos φ / 2) *
          (deriv f (x + Real.sqrt 2 * α * Real.cos φ) -
            deriv f (x - Real.sqrt 2 * α * Real.cos φ))) ^ 2 := by fun_prop
      exact hc.measurable
    have hden_m : Measurable fun x : ℝ ↦ (1 / 2) *
        (f (x + Real.sqrt 2 * α * Real.cos φ) + f (x - Real.sqrt 2 * α * Real.cos φ)) := by
      have hf_c : Continuous f := hdiff.continuous
      have hc : Continuous fun x : ℝ ↦ (1 / 2) *
          (f (x + Real.sqrt 2 * α * Real.cos φ) + f (x - Real.sqrt 2 * α * Real.cos φ)) := by
        fun_prop
      exact hc.measurable
    exact (hnum_m.div hden_m).aestronglyMeasurable
  have hnn (α x : ℝ) :
      0 ≤ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x :=
    div_nonneg (sq_nonneg _) (by
      rw [symMixDensity_eq]
      linarith [hf_nn (x + Real.sqrt 2 * α * Real.cos φ),
        hf_nn (x - Real.sqrt 2 * α * Real.cos φ)])
  have hae_lim : ∀ᵐ x ∂volume,
      Tendsto (fun α ↦ (deriv (fun t ↦ symMixDensity f t φ x) α) ^ 2 / symMixDensity f α φ x)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hnull : volume {x : ℝ | f x = 0 ∧ deriv (deriv f) x ≠ 0} = 0 :=
      (countable_zero_and_second_deriv_ne_zero hf_nn hf_c2).measure_zero volume
    have hae : ∀ᵐ x ∂volume, ¬(f x = 0 ∧ deriv (deriv f) x ≠ 0) :=
      compl_mem_ae_iff.mpr (by simpa [Set.compl_ofPred] using hnull)
    filter_upwards [hae] with x hx
    have hlim := tendsto_symMix_fisherIntegrand hf_nn hf_c2 φ x
    have hval : (if f x = 0 then 4 * Real.cos φ ^ 2 * deriv (deriv f) x else 0) = 0 := by
      split_ifs with hfx
      · have hdd0 : deriv (deriv f) x = 0 := by
          by_contra hne; exact hx ⟨hfx, hne⟩
        rw [hdd0, mul_zero]
      · rfl
    rwa [hval] at hlim
  have hdct := tendsto_integral_filter_of_dominated_convergence (bound := g)
    (Filter.Eventually.of_forall hmeas)
    (by
      filter_upwards [hdom] with α hα
      exact Filter.Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hnn α x)]
        exact hα x)
    hg_int hae_lim
  simpa only [continuousFisherInfo_eq_integral, integral_zero] using hdct

/-! ### Unconditional Rayleigh's curse for all Schwartz states (`main.tex:924–931, 949, 971–973`) -/

/-- For any Schwartz state `ψ : 𝓢(ℝ, ℂ)`, its quadrature density `x ↦ ‖ψ x‖²` is `C²`. -/
theorem quadratureDensity_contDiff (ψ : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ 2 (quadratureDensity ψ) := by
  have heq : quadratureDensity ψ = fun x : ℝ ↦ (ψ x).re ^ 2 + (ψ x).im ^ 2 := by
    funext x
    rw [quadratureDensity_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [heq]
  have hre : ContDiff ℝ 2 (fun x : ℝ ↦ (ψ x).re) :=
    Complex.reCLM.contDiff.comp (ψ.smooth 2)
  have him : ContDiff ℝ 2 (fun x : ℝ ↦ (ψ x).im) :=
    Complex.imCLM.contDiff.comp (ψ.smooth 2)
  exact (hre.pow 2).add (him.pow 2)

/-- Uniform Cauchy–Schwarz and Schwartz-decay bound on the symmetric-mixture Fisher integrand for
ANY Schwartz state `ψ : 𝓢(ℝ, ℂ)` on any bounded displacement window `|α| ≤ A`. -/
theorem symMix_fisherIntegrand_schwartz_bound (ψ : 𝓢(ℝ, ℂ)) {A : ℝ} (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α φ x : ℝ, |α| ≤ A →
      (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 /
          symMixDensity (quadratureDensity ψ) α φ x ≤
        C * (1 + x ^ 2)⁻¹ := by
  have hdiff_ψ : Differentiable ℝ (fun y : ℝ ↦ ψ y) := (ψ.smooth 1).differentiable one_ne_zero
  have hdiff_f : Differentiable ℝ (quadratureDensity ψ) :=
    (quadratureDensity_contDiff ψ).differentiable (by norm_num)
  have hderiv_f (y : ℝ) :
      deriv (quadratureDensity ψ) y =
        2 * ((ψ y).re * (derivComplexCLM ψ y).re + (ψ y).im * (derivComplexCLM ψ y).im) := by
    have hre : HasDerivAt (fun s : ℝ ↦ (ψ s).re) (derivComplexCLM ψ y).re y := by
      rw [derivComplexCLM_apply]
      exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt y (hdiff_ψ y).hasDerivAt
    have him : HasDerivAt (fun s : ℝ ↦ (ψ s).im) (derivComplexCLM ψ y).im y := by
      rw [derivComplexCLM_apply]
      exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt y (hdiff_ψ y).hasDerivAt
    have hsum : HasDerivAt (fun s : ℝ ↦ (ψ s).re ^ 2 + (ψ s).im ^ 2)
        (2 * ((ψ y).re * (derivComplexCLM ψ y).re + (ψ y).im * (derivComplexCLM ψ y).im)) y := by
      have h1 := (hre.pow 2).fun_add (him.pow 2)
      convert h1 using 1; ring
    have heq : quadratureDensity ψ = fun s : ℝ ↦ (ψ s).re ^ 2 + (ψ s).im ^ 2 := by
      funext s; rw [quadratureDensity_eq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    rw [heq]
    exact hsum.deriv
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := (derivComplexCLM ψ).decay 0 0
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := (derivComplexCLM ψ).decay 1 0
  set K : ℝ := C₀ ^ 2 + C₁ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hdψ_bound (y : ℝ) : ‖derivComplexCLM ψ y‖ ^ 2 ≤ K * (1 + y ^ 2)⁻¹ := by
    have h0 : ‖derivComplexCLM ψ y‖ ≤ C₀ := by
      simpa [norm_iteratedFDeriv_zero] using hC₀ y
    have h1 : |y| * ‖derivComplexCLM ψ y‖ ≤ C₁ := by
      simpa [norm_iteratedFDeriv_zero, Real.norm_eq_abs] using hC₁ y
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + y ^ 2)]
    have hsq0 : ‖derivComplexCLM ψ y‖ ^ 2 ≤ C₀ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h0 2
    have hsq1 : y ^ 2 * ‖derivComplexCLM ψ y‖ ^ 2 ≤ C₁ ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) h1 2
      rw [mul_pow, sq_abs] at this
      exact this
    dsimp only [K]
    linarith
  set S : ℝ := 1 + 2 * (Real.sqrt 2 * A) ^ 2
  have hshift_ineq (x s : ℝ) (hs : |s| ≤ Real.sqrt 2 * A) :
      1 + x ^ 2 ≤ (2 * S) * (1 + (x + s) ^ 2) := by
    have hs2 : s ^ 2 ≤ (Real.sqrt 2 * A) ^ 2 := by
      rw [← sq_abs s]; exact pow_le_pow_left₀ (abs_nonneg s) hs 2
    have hx2 : x ^ 2 ≤ 2 * (x + s) ^ 2 + 2 * s ^ 2 := by nlinarith [sq_nonneg (x + 2 * s)]
    dsimp only [S]
    nlinarith [sq_nonneg (x + s)]
  refine ⟨16 * S * K, by positivity, fun α φ x hα ↦ ?_⟩
  have hp_nn : 0 ≤ symMixDensity (quadratureDensity ψ) α φ x := by
    rw [symMixDensity_eq]
    linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * α * Real.cos φ),
      quadratureDensity_nonneg ψ (x - Real.sqrt 2 * α * Real.cos φ)]
  rcases eq_or_lt_of_le hp_nn with hp0 | hp_pos
  · rw [← hp0, div_zero]; positivity
  · set s : ℝ := Real.sqrt 2 * α * Real.cos φ
    have hs_le : |s| ≤ Real.sqrt 2 * A := by
      dsimp only [s]
      rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
      calc
        Real.sqrt 2 * |α| * |Real.cos φ| ≤ Real.sqrt 2 * A * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hα (by positivity))
            (Real.abs_cos_le_one φ) (abs_nonneg _) (by positivity)
        _ = Real.sqrt 2 * A := mul_one _
    have hcs4 :
        (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 ≤
          (4 * Real.cos φ ^ 2 *
            (‖derivComplexCLM ψ (x + s)‖ ^ 2 + ‖derivComplexCLM ψ (x - s)‖ ^ 2)) *
          symMixDensity (quadratureDensity ψ) α φ x := by
      rw [(hasDerivAt_symMixDensity hdiff_f α φ x).deriv, hderiv_f, hderiv_f]
      set a1 := (ψ (x + s)).re
      set a2 := (ψ (x + s)).im
      set a3 := (ψ (x - s)).re
      set a4 := (ψ (x - s)).im
      set b1 := (derivComplexCLM ψ (x + s)).re
      set b2 := (derivComplexCLM ψ (x + s)).im
      set b3 := -(derivComplexCLM ψ (x - s)).re
      set b4 := -(derivComplexCLM ψ (x - s)).im
      have hcs_alg :
          (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ^ 2 ≤
            (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) := by
        nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
          sq_nonneg (a1 * b4 - a4 * b1), sq_nonneg (a2 * b3 - a3 * b2),
          sq_nonneg (a2 * b4 - a4 * b2), sq_nonneg (a3 * b4 - a4 * b3)]
      have hA_eq : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 =
          2 * symMixDensity (quadratureDensity ψ) α φ x := by
        rw [symMixDensity_eq]
        dsimp only [a1, a2, a3, a4, s]
        rw [quadratureDensity_eq, quadratureDensity_eq,
          ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        ring
      have hB_eq : b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2 =
          ‖derivComplexCLM ψ (x + s)‖ ^ 2 + ‖derivComplexCLM ψ (x - s)‖ ^ 2 := by
        dsimp only [b1, b2, b3, b4]
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        ring
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hlhs :
          (Real.sqrt 2 * Real.cos φ / 2 *
            (2 * (a1 * (derivComplexCLM ψ (x + s)).re + a2 * (derivComplexCLM ψ (x + s)).im) -
              2 * (a3 * (derivComplexCLM ψ (x - s)).re +
                a4 * (derivComplexCLM ψ (x - s)).im))) ^ 2 =
            2 * Real.cos φ ^ 2 * (a1 * b1 + a2 * b2 + a3 * b3 + a4 * b4) ^ 2 := by
        dsimp only [b1, b2, b3, b4]
        linear_combination (Real.cos φ ^ 2 *
          (a1 * (derivComplexCLM ψ (x + s)).re + a2 * (derivComplexCLM ψ (x + s)).im -
            (a3 * (derivComplexCLM ψ (x - s)).re + a4 * (derivComplexCLM ψ (x - s)).im)) ^ 2) * hs2
      rw [hlhs]
      rw [hA_eq, hB_eq] at hcs_alg
      have hmul := mul_le_mul_of_nonneg_left hcs_alg (by positivity : 0 ≤ 2 * Real.cos φ ^ 2)
      linarith
    have hdiv_le :
        (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 /
            symMixDensity (quadratureDensity ψ) α φ x ≤
          4 * Real.cos φ ^ 2 *
            (‖derivComplexCLM ψ (x + s)‖ ^ 2 + ‖derivComplexCLM ψ (x - s)‖ ^ 2) :=
      (div_le_iff₀ hp_pos).mpr hcs4
    have hb1 : ‖derivComplexCLM ψ (x + s)‖ ^ 2 ≤ (2 * S * K) * (1 + x ^ 2)⁻¹ := by
      have h1 := hdψ_bound (x + s)
      have h2 := hshift_ineq x s hs_le
      have hinv : (1 + (x + s) ^ 2)⁻¹ ≤ (2 * S) * (1 + x ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc
          ((2 * S) * (1 + x ^ 2)⁻¹)⁻¹ = (1 + x ^ 2) / (2 * S) := by field_simp
          _ ≤ 1 + (x + s) ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      calc
        ‖derivComplexCLM ψ (x + s)‖ ^ 2 ≤ K * (1 + (x + s) ^ 2)⁻¹ := h1
        _ ≤ K * ((2 * S) * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hK_nn
        _ = (2 * S * K) * (1 + x ^ 2)⁻¹ := by ring
    have hb2 : ‖derivComplexCLM ψ (x - s)‖ ^ 2 ≤ (2 * S * K) * (1 + x ^ 2)⁻¹ := by
      have h1 := hdψ_bound (x + (-s))
      have h2 := hshift_ineq x (-s) (by rwa [abs_neg])
      have hinv : (1 + (x + (-s)) ^ 2)⁻¹ ≤ (2 * S) * (1 + x ^ 2)⁻¹ := by
        rw [inv_le_comm₀ (by positivity) (by positivity)]
        calc
          ((2 * S) * (1 + x ^ 2)⁻¹)⁻¹ = (1 + x ^ 2) / (2 * S) := by field_simp
          _ ≤ 1 + (x + (-s)) ^ 2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hsub : x - s = x + (-s) := sub_eq_add_neg x s
      rw [hsub]
      calc
        ‖derivComplexCLM ψ (x + (-s))‖ ^ 2 ≤ K * (1 + (x + (-s)) ^ 2)⁻¹ := h1
        _ ≤ K * ((2 * S) * (1 + x ^ 2)⁻¹) := mul_le_mul_of_nonneg_left hinv hK_nn
        _ = (2 * S * K) * (1 + x ^ 2)⁻¹ := by ring
    have hcos_le : 4 * Real.cos φ ^ 2 ≤ 4 := by linarith [Real.cos_sq_le_one φ]
    calc
      (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 /
          symMixDensity (quadratureDensity ψ) α φ x
        ≤ 4 * Real.cos φ ^ 2 *
            (‖derivComplexCLM ψ (x + s)‖ ^ 2 + ‖derivComplexCLM ψ (x - s)‖ ^ 2) := hdiv_le
      _ ≤ 4 * ((2 * S * K) * (1 + x ^ 2)⁻¹ + (2 * S * K) * (1 + x ^ 2)⁻¹) :=
          mul_le_mul hcos_le (add_le_add hb1 hb2) (by positivity) (by positivity)
      _ = 16 * S * K * (1 + x ^ 2)⁻¹ := by ring

/-- **Unconditional convexity bound for quadrature classical Fisher information**
(`main.tex:924–927`): for EVERY Schwartz state `ψ : 𝓢(ℝ, ℂ)` and EVERY `α : ℝ`,
`F_C(ρ_α, Π_x) ≤ π⁻¹ ∫_0^π F_C(symMixDensity (quadratureDensity ψ) · φ, α) dφ`. -/
theorem continuousFisherInfo_phaseAvg_le_symMix (ψ : 𝓢(ℝ, ℂ)) (α : ℝ) :
    continuousFisherInfo (fun x t ↦ phaseAvgQuadratureDensity ψ t x) α ≤
      Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
        continuousFisherInfo (fun x t ↦ symMixDensity (quadratureDensity ψ) t φ x) α := by
  let μ : Measure ℝ := (ENNReal.ofReal Real.pi⁻¹) • volume.restrict (Set.Ioc 0 Real.pi)
  have hμ_fin : IsFiniteMeasure μ := by
    refine ⟨?_⟩
    simp only [μ, smul_apply, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
      smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.mpr Real.pi_pos.le),
      inv_mul_cancel₀ Real.pi_pos.ne', ENNReal.ofReal_one]
    exact ENNReal.one_lt_top
  have hμ_int (g : ℝ → ℝ) : ∫ φ, g φ ∂μ = Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, g φ := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
    simp only [μ, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr Real.pi_pos.le),
      smul_eq_mul]
  have hf_c2 := quadratureDensity_contDiff ψ
  have hdiff_f : Differentiable ℝ (quadratureDensity ψ) := hf_c2.differentiable (by norm_num)
  have hcont_f : Continuous (quadratureDensity ψ) := hdiff_f.continuous
  have hcont_df : Continuous (deriv (quadratureDensity ψ)) :=
    (hf_c2.of_le (by norm_num)).continuous_deriv_one
  have havg_eq : (fun x t ↦ phaseAvgQuadratureDensity ψ t x) =
      fun x t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ := by
    funext x t
    rw [phaseAvgQuadratureDensity_eq_symMix, hμ_int]
  rw [havg_eq, ← hμ_int]
  obtain ⟨C, hC_nn, hC_bound⟩ := symMix_fisherIntegrand_schwartz_bound ψ
    (A := |α| + 1) (by positivity)
  have hsym_cont (t x : ℝ) : Continuous fun φ : ℝ ↦ symMixDensity (quadratureDensity ψ) t φ x := by
    have heq : (fun φ : ℝ ↦ symMixDensity (quadratureDensity ψ) t φ x) =
        fun φ ↦ (1 / 2) * (quadratureDensity ψ (x + Real.sqrt 2 * t * Real.cos φ) +
          quadratureDensity ψ (x - Real.sqrt 2 * t * Real.cos φ)) := by
      funext φ; exact symMixDensity_eq _ t φ x
    rw [heq]; fun_prop
  have hderiv_int (x : ℝ) :
      deriv (fun t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ) α =
        ∫ φ, deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α ∂μ := by
    have hfun : (fun t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ) =
        fun t ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi, symMixDensity (quadratureDensity ψ) t φ x := by
      funext t; exact hμ_int _
    rw [hfun, hμ_int]
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := x - Real.sqrt 2 * (|α| + 1))
      (b := x + Real.sqrt 2 * (|α| + 1))).exists_bound_of_continuousOn hcont_df.continuousOn
    have hcont_F' : Continuous fun φ : ℝ ↦ (Real.sqrt 2 * Real.cos φ / 2) *
        (deriv (quadratureDensity ψ) (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv (quadratureDensity ψ) (x - Real.sqrt 2 * α * Real.cos φ)) := by fun_prop
    have hint_d := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (a := (0 : ℝ)) (b := Real.pi) (μ := volume)
      (F := fun t φ ↦ symMixDensity (quadratureDensity ψ) t φ x)
      (F' := fun t φ ↦ (Real.sqrt 2 * Real.cos φ / 2) *
        (deriv (quadratureDensity ψ) (x + Real.sqrt 2 * t * Real.cos φ) -
          deriv (quadratureDensity ψ) (x - Real.sqrt 2 * t * Real.cos φ)))
      (x₀ := α) (s := Metric.ball α 1) (bound := fun _ ↦ Real.sqrt 2 * max M 0)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self one_pos))
      (Filter.Eventually.of_forall fun t ↦ (hsym_cont t x).aestronglyMeasurable)
      ((hsym_cont α x).intervalIntegrable _ _)
      hcont_F'.aestronglyMeasurable
      (Filter.Eventually.of_forall fun φ _ t ht ↦ by
        have ht_le : |t| ≤ |α| + 1 := by
          have h1 : |t - α| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using ht
          linarith [abs_sub_abs_le_abs_sub t α]
        have hs_le : |Real.sqrt 2 * t * Real.cos φ| ≤ Real.sqrt 2 * (|α| + 1) := by
          rw [abs_mul, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
          calc
            Real.sqrt 2 * |t| * |Real.cos φ| ≤ Real.sqrt 2 * (|α| + 1) * 1 :=
              mul_le_mul (mul_le_mul_of_nonneg_left ht_le (by positivity))
                (Real.abs_cos_le_one φ) (abs_nonneg _) (by positivity)
            _ = Real.sqrt 2 * (|α| + 1) := mul_one _
        have hm1 : |deriv (quadratureDensity ψ) (x + Real.sqrt 2 * t * Real.cos φ)| ≤ max M 0 := by
          have hmem : x + Real.sqrt 2 * t * Real.cos φ ∈
              Set.Icc (x - Real.sqrt 2 * (|α| + 1)) (x + Real.sqrt 2 * (|α| + 1)) := by
            constructor <;> linarith [(abs_le.mp hs_le).1, (abs_le.mp hs_le).2]
          have h := hM _ hmem
          rw [Real.norm_eq_abs] at h
          exact h.trans (le_max_left M 0)
        have hm2 : |deriv (quadratureDensity ψ) (x - Real.sqrt 2 * t * Real.cos φ)| ≤ max M 0 := by
          have hmem : x - Real.sqrt 2 * t * Real.cos φ ∈
              Set.Icc (x - Real.sqrt 2 * (|α| + 1)) (x + Real.sqrt 2 * (|α| + 1)) := by
            constructor <;> linarith [(abs_le.mp hs_le).1, (abs_le.mp hs_le).2]
          have h := hM _ hmem
          rw [Real.norm_eq_abs] at h
          exact h.trans (le_max_left M 0)
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul,
          abs_of_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)),
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have hsub_le :
            |deriv (quadratureDensity ψ) (x + Real.sqrt 2 * t * Real.cos φ) -
              deriv (quadratureDensity ψ) (x - Real.sqrt 2 * t * Real.cos φ)| ≤ 2 * max M 0 := by
          calc
            _ ≤ |deriv (quadratureDensity ψ) (x + Real.sqrt 2 * t * Real.cos φ)| +
                |deriv (quadratureDensity ψ) (x - Real.sqrt 2 * t * Real.cos φ)| :=
              abs_sub _ _
            _ ≤ max M 0 + max M 0 := add_le_add hm1 hm2
            _ = 2 * max M 0 := by ring
        calc
          Real.sqrt 2 * |Real.cos φ| / 2 *
              |deriv (quadratureDensity ψ) (x + Real.sqrt 2 * t * Real.cos φ) -
                deriv (quadratureDensity ψ) (x - Real.sqrt 2 * t * Real.cos φ)|
            ≤ (Real.sqrt 2 * 1 / 2) * (2 * max M 0) :=
              mul_le_mul (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one φ) (by positivity)) two_pos.le)
                hsub_le (abs_nonneg _) (by positivity)
          _ = Real.sqrt 2 * max M 0 := by ring)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun φ _ t _ ↦ hasDerivAt_symMixDensity hdiff_f t φ x)
    rw [(hint_d.2.const_mul Real.pi⁻¹).deriv]
    congr 1
    refine intervalIntegral.integral_congr fun φ _ ↦ ?_
    exact (hasDerivAt_symMixDensity hdiff_f α φ x).deriv.symm
  have hprod_int :
      Integrable (fun q : ℝ × ℝ ↦
        (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t q.2 q.1) α) ^ 2 /
          symMixDensity (quadratureDensity ψ) α q.2 q.1) (volume.prod μ) := by
    refine Integrable.mono' ((integrable_inv_one_add_sq.const_mul C).comp_fst (ν := μ)) ?_
      (Filter.Eventually.of_forall fun q ↦ ?_)
    · have heq : (fun q : ℝ × ℝ ↦
          (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t q.2 q.1) α) ^ 2 /
            symMixDensity (quadratureDensity ψ) α q.2 q.1) =
          fun q : ℝ × ℝ ↦
            ((Real.sqrt 2 * Real.cos q.2 / 2) *
              (deriv (quadratureDensity ψ) (q.1 + Real.sqrt 2 * α * Real.cos q.2) -
                deriv (quadratureDensity ψ) (q.1 - Real.sqrt 2 * α * Real.cos q.2))) ^ 2 /
              ((1 / 2) * (quadratureDensity ψ (q.1 + Real.sqrt 2 * α * Real.cos q.2) +
                quadratureDensity ψ (q.1 - Real.sqrt 2 * α * Real.cos q.2))) := by
        funext q; rw [(hasDerivAt_symMixDensity hdiff_f α q.2 q.1).deriv, symMixDensity_eq]
      rw [heq]
      have hnum_m : Measurable fun q : ℝ × ℝ ↦
          ((Real.sqrt 2 * Real.cos q.2 / 2) *
            (deriv (quadratureDensity ψ) (q.1 + Real.sqrt 2 * α * Real.cos q.2) -
              deriv (quadratureDensity ψ) (q.1 - Real.sqrt 2 * α * Real.cos q.2))) ^ 2 :=
        (by fun_prop : Continuous _).measurable
      have hden_m : Measurable fun q : ℝ × ℝ ↦ (1 / 2) *
          (quadratureDensity ψ (q.1 + Real.sqrt 2 * α * Real.cos q.2) +
            quadratureDensity ψ (q.1 - Real.sqrt 2 * α * Real.cos q.2)) :=
        (by fun_prop : Continuous _).measurable
      exact (hnum_m.div hden_m).aestronglyMeasurable
    · have hnn : 0 ≤ (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t q.2 q.1) α) ^ 2 /
          symMixDensity (quadratureDensity ψ) α q.2 q.1 :=
        div_nonneg (sq_nonneg _) (by
          rw [symMixDensity_eq]
          linarith [quadratureDensity_nonneg ψ (q.1 + Real.sqrt 2 * α * Real.cos q.2),
            quadratureDensity_nonneg ψ (q.1 - Real.sqrt 2 * α * Real.cos q.2)])
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      exact hC_bound α q.2 q.1 (by linarith)
  have hpi_fin : ENNReal.ofReal Real.pi⁻¹ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hp_int (x : ℝ) :
      Integrable (fun φ ↦ symMixDensity (quadratureDensity ψ) α φ x) μ :=
    ((hsym_cont α x).continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).smul_measure hpi_fin
  have hdp_int (x : ℝ) :
      Integrable (fun φ ↦ deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) μ := by
    have heq : (fun φ ↦ deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) =
        fun φ ↦ (Real.sqrt 2 * Real.cos φ / 2) *
          (deriv (quadratureDensity ψ) (x + Real.sqrt 2 * α * Real.cos φ) -
            deriv (quadratureDensity ψ) (x - Real.sqrt 2 * α * Real.cos φ)) := by
      funext φ; exact (hasDerivAt_symMixDensity hdiff_f α φ x).deriv
    rw [heq]
    have hcont : Continuous fun φ ↦ (Real.sqrt 2 * Real.cos φ / 2) *
        (deriv (quadratureDensity ψ) (x + Real.sqrt 2 * α * Real.cos φ) -
          deriv (quadratureDensity ψ) (x - Real.sqrt 2 * α * Real.cos φ)) := by fun_prop
    exact (hcont.continuousOn.integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self).smul_measure hpi_fin
  have hmix_int :
      Integrable (fun x ↦
        (deriv (fun t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ) α) ^ 2 /
          ∫ φ, symMixDensity (quadratureDensity ψ) α φ x ∂μ) volume := by
    refine Integrable.mono' (hprod_int.integral_prod_left) ?_ ?_
    · have hnum_m : Measurable fun x ↦
          (deriv (fun t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ) α) ^ 2 := by
        simp_rw [hderiv_int]
        have hcont_num : Continuous fun x ↦
            ∫ φ, deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α ∂μ := by
          simp_rw [hμ_int]
          have heq : (fun x ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
                deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) =
              fun x ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
                (Real.sqrt 2 * Real.cos φ / 2) *
                  (deriv (quadratureDensity ψ) (x + Real.sqrt 2 * α * Real.cos φ) -
                    deriv (quadratureDensity ψ) (x - Real.sqrt 2 * α * Real.cos φ)) := by
            funext x; congr 1
            refine intervalIntegral.integral_congr fun φ _ ↦ ?_
            exact (hasDerivAt_symMixDensity hdiff_f α φ x).deriv
          rw [heq]
          exact continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (by fun_prop) 0 Real.pi)
        exact (hcont_num.pow 2).measurable
      have hden_m : Measurable fun x ↦
          ∫ φ, symMixDensity (quadratureDensity ψ) α φ x ∂μ := by
        have hcont_den : Continuous fun x ↦
            ∫ φ, symMixDensity (quadratureDensity ψ) α φ x ∂μ := by
          simp_rw [hμ_int]
          have heq : (fun x ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
                symMixDensity (quadratureDensity ψ) α φ x) =
              fun x ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
                (1 / 2) * (quadratureDensity ψ (x + Real.sqrt 2 * α * Real.cos φ) +
                  quadratureDensity ψ (x - Real.sqrt 2 * α * Real.cos φ)) := by
            funext x; congr 1
            refine intervalIntegral.integral_congr fun φ _ ↦ symMixDensity_eq _ α φ x
          rw [heq]
          exact continuous_const.mul
            (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (by fun_prop) 0 Real.pi)
        exact hcont_den.measurable
      exact (hnum_m.div hden_m).aestronglyMeasurable
    · filter_upwards [hprod_int.prod_right_ae] with x hx
      have hsym_nn (φ : ℝ) : 0 ≤ symMixDensity (quadratureDensity ψ) α φ x := by
        rw [symMixDensity_eq]
        linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * α * Real.cos φ),
          quadratureDensity_nonneg ψ (x - Real.sqrt 2 * α * Real.cos φ)]
      have hnn : 0 ≤ (deriv (fun t ↦ ∫ φ, symMixDensity (quadratureDensity ψ) t φ x ∂μ) α) ^ 2 /
          ∫ φ, symMixDensity (quadratureDensity ψ) α φ x ∂μ :=
        div_nonneg (sq_nonneg _) (integral_nonneg hsym_nn)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, hderiv_int x]
      exact sq_integral_div_integral_le hsym_nn (hp_int x) (hdp_int x) hx
        (fun φ h0 ↦ deriv_eq_zero_of_nonneg_eq_zero (fun t ↦ by
          rw [symMixDensity_eq]
          linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * t * Real.cos φ),
            quadratureDensity_nonneg ψ (x - Real.sqrt 2 * t * Real.cos φ)]) h0)
  exact continuousFisherInfo_integral_le
    (fun φ x t ↦ by
      rw [symMixDensity_eq]
      linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * t * Real.cos φ),
        quadratureDensity_nonneg ψ (x - Real.sqrt 2 * t * Real.cos φ)])
    hp_int hdp_int hderiv_int hmix_int hprod_int

/-- **Unconditional symmetric-mixture Rayleigh's curse for any Schwartz state** (`main.tex:930`):
`lim_{α → 0, α ≠ 0} F_C(symMixDensity (quadratureDensity ψ) · φ, α) = 0`. -/
theorem tendsto_continuousFisherInfo_symMix_schwartz_zero (ψ : 𝓢(ℝ, ℂ)) (φ : ℝ) :
    Tendsto (fun α ↦ continuousFisherInfo
        (fun x t ↦ symMixDensity (quadratureDensity ψ) t φ x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := symMix_fisherIntegrand_schwartz_bound ψ (A := 1) zero_le_one
  refine tendsto_continuousFisherInfo_symMix_zero (quadratureDensity_nonneg ψ)
    (quadratureDensity_contDiff ψ) φ (integrable_inv_one_add_sq.const_mul C) ?_
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with α hα x
  have hα' : |α| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hα
  exact hC α φ x hα'.le

/-- **Unconditional full phase-averaged Rayleigh's curse for every Schwartz probe state**
(`main.tex:924–931, 949, 971–973`):
`lim_{α → 0, α ≠ 0} F_C(phaseAvgQuadratureDensity ψ, α) = 0`. -/
theorem tendsto_continuousFisherInfo_phaseAvg_schwartz_zero (ψ : 𝓢(ℝ, ℂ)) :
    Tendsto (fun α ↦ continuousFisherInfo (fun x t ↦ phaseAvgQuadratureDensity ψ t x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
  obtain ⟨C, _, hC⟩ := symMix_fisherIntegrand_schwartz_bound ψ (A := 1) zero_le_one
  set B : ℝ := ∫ x : ℝ, C * (1 + x ^ 2)⁻¹
  have hupper :
      Tendsto (fun α ↦ Real.pi⁻¹ * ∫ φ in (0 : ℝ)..Real.pi,
          continuousFisherInfo (fun x t ↦ symMixDensity (quadratureDensity ψ) t φ x) α)
        (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hdiff_f : Differentiable ℝ (quadratureDensity ψ) :=
      (quadratureDensity_contDiff ψ).differentiable (by norm_num)
    have hcont_f : Continuous (quadratureDensity ψ) := hdiff_f.continuous
    have hcont_df : Continuous (deriv (quadratureDensity ψ)) :=
      ((quadratureDensity_contDiff ψ).of_le (by norm_num)).continuous_deriv_one
    have hmeas_F (α : ℝ) :
        AEStronglyMeasurable (fun φ ↦
          continuousFisherInfo (fun x t ↦ symMixDensity (quadratureDensity ψ) t φ x) α)
          (volume.restrict (Set.Ioc 0 Real.pi)) := by
      have hprod_m : StronglyMeasurable (Function.uncurry fun φ x : ℝ ↦
          (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 /
            symMixDensity (quadratureDensity ψ) α φ x) := by
        have heq : (Function.uncurry fun φ x : ℝ ↦
            (deriv (fun t ↦ symMixDensity (quadratureDensity ψ) t φ x) α) ^ 2 /
              symMixDensity (quadratureDensity ψ) α φ x) =
            fun q : ℝ × ℝ ↦
              ((Real.sqrt 2 * Real.cos q.1 / 2) *
                (deriv (quadratureDensity ψ) (q.2 + Real.sqrt 2 * α * Real.cos q.1) -
                  deriv (quadratureDensity ψ) (q.2 - Real.sqrt 2 * α * Real.cos q.1))) ^ 2 /
                ((1 / 2) * (quadratureDensity ψ (q.2 + Real.sqrt 2 * α * Real.cos q.1) +
                  quadratureDensity ψ (q.2 - Real.sqrt 2 * α * Real.cos q.1))) := by
          funext q
          simp only [Function.uncurry]
          rw [(hasDerivAt_symMixDensity hdiff_f α q.1 q.2).deriv, symMixDensity_eq]
        rw [heq]
        exact ((by fun_prop : Continuous _).measurable.div
          (by fun_prop : Continuous _).measurable).stronglyMeasurable
      have hint_m := hprod_m.integral_prod_right (ν := volume)
      simpa only [continuousFisherInfo_eq_integral] using hint_m.aestronglyMeasurable
    have hdct := tendsto_integral_filter_of_dominated_convergence
      (μ := volume.restrict (Set.Ioc 0 Real.pi)) (bound := fun _ ↦ B)
      (Filter.Eventually.of_forall hmeas_F)
      (by
        filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) one_pos)] with α hα
        have hα' : |α| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hα
        exact Filter.Eventually.of_forall fun φ ↦ by
          have hnn : 0 ≤ continuousFisherInfo
              (fun x t ↦ symMixDensity (quadratureDensity ψ) t φ x) α := by
            rw [continuousFisherInfo_eq_integral]
            exact integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) (by
              rw [symMixDensity_eq]
              linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * α * Real.cos φ),
                quadratureDensity_nonneg ψ (x - Real.sqrt 2 * α * Real.cos φ)])
          rw [Real.norm_eq_abs, abs_of_nonneg hnn, continuousFisherInfo_eq_integral]
          refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun x ↦
            div_nonneg (sq_nonneg _) (by
              rw [symMixDensity_eq]
              linarith [quadratureDensity_nonneg ψ (x + Real.sqrt 2 * α * Real.cos φ),
                quadratureDensity_nonneg ψ (x - Real.sqrt 2 * α * Real.cos φ)]))
            (integrable_inv_one_add_sq.const_mul C)
            (Filter.Eventually.of_forall fun x ↦ hC α φ x hα'.le))
      (integrable_const B)
      (Filter.Eventually.of_forall fun φ ↦
        tendsto_continuousFisherInfo_symMix_schwartz_zero ψ φ)
    have hlim0 := hdct.const_mul Real.pi⁻¹
    simp only [integral_zero, mul_zero] at hlim0
    refine hlim0.congr fun α ↦ ?_
    rw [intervalIntegral.integral_of_le Real.pi_pos.le]
  refine squeeze_zero (fun α ↦ ?_) (continuousFisherInfo_phaseAvg_le_symMix ψ) hupper
  rw [continuousFisherInfo_eq_integral]
  refine integral_nonneg fun x ↦ div_nonneg (sq_nonneg _) ?_
  rw [phaseAvgQuadratureDensity_eq]
  refine mul_nonneg (by positivity)
    (intervalIntegral.integral_nonneg Real.two_pi_pos.le fun φ _ ↦ ?_)
  rw [displacedQuadratureDensity_eq]
  exact quadratureDensity_nonneg ψ _

/-- **Rayleigh's curse for squeezed vacuum `|r, 0⟩`** (`main.tex:930, 949, 971–973`):
quadrature classical Fisher information vanishes as `α → 0`, whereas the self-projection
measurement achieves the full optimal QFI `8 (sinh²(r) + 1/2)`. -/
theorem rayleigh_curse_squeezedVacuum (r : ℝ) :
    Tendsto (fun α ↦ continuousFisherInfo
        (fun x t ↦ phaseAvgQuadratureDensity (squeezedVacuumSchwartz r) t x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  tendsto_continuousFisherInfo_phaseAvg_schwartz_zero (squeezedVacuumSchwartz r)

/-- **Rayleigh's curse for every Fock state `|N⟩`** (`main.tex:930, 949, 971–973`):
quadrature classical Fisher information vanishes as `α → 0`, whereas the self-projection
measurement achieves the full optimal QFI `8 (N + 1/2)`. -/
theorem rayleigh_curse_fock (N : ℕ) :
    Tendsto (fun α ↦ continuousFisherInfo
        (fun x t ↦ phaseAvgQuadratureDensity (fockSchwartz N) t x) α)
      (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
  tendsto_continuousFisherInfo_phaseAvg_schwartz_zero (fockSchwartz N)

end Papers.arxiv_2208_09386

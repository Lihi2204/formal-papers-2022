module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2205_15033.Defs
public import Papers.arxiv_2205_15033.HeavyBall

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-!
# Heavy-Ball Convergence on `h`-Relatively Upper Bounded (`h`-`RG⁺`) Convex Functions

Formalization of Section 3.3 and Appendix F of Baptiste Goujaud, Adrien Taylor, and Aymeric
Dieuleveut, *Optimal first-order methods for convex functions with a quadratic upper bound*
(`arXiv:2205.15033`, math.OC, 2022).

## Main declarations

* `Papers.arxiv_2205_15033.relGrowthInv`, `Papers.arxiv_2205_15033.relGrowthStepWeight`:
  the right inverse `h⁻¹` on `[0, ∞)` of a relative growth profile `h` and its derivative weight
  `(h⁻¹)'` used to scale subgradient steps in Algorithm 4.
* `Papers.arxiv_2205_15033.relGrowthInv_apply_h`,
  `Papers.arxiv_2205_15033.h_apply_relGrowthInv`,
  `Papers.arxiv_2205_15033.relGrowthInv_zero`,
  `Papers.arxiv_2205_15033.strictMonoOn_relGrowthInv`,
  `Papers.arxiv_2205_15033.convexOn_relGrowthInv`,
  `Papers.arxiv_2205_15033.continuousOn_relGrowthInv`,
  `Papers.arxiv_2205_15033.sub_mem_image_of_isRelUpperBounded`: analytic properties of `h⁻¹`.
* `Papers.arxiv_2205_15033.convexOn_relGrowthInv_comp`,
  `Papers.arxiv_2205_15033.minimizerSet_relGrowthInv_comp`,
  `Papers.arxiv_2205_15033.isQuadUpperBounded_two_relGrowthInv_comp`,
  `Papers.arxiv_2205_15033.continuous_relGrowthInv_comp`,
  `Papers.arxiv_2205_15033.smul_mem_hilbertSubdiff_relGrowthInv_comp`,
  `Papers.arxiv_2205_15033.relGrowthStepWeight_eq_inv_deriv`: composition `h⁻¹ ∘ (f - f_⋆)` is
  continuous, convex, and `2`-`QG⁺`, with subgradient chain rule and inverse-derivative identity.
* `Papers.arxiv_2205_15033.IsHeavyBallRGTraj`,
  `Papers.arxiv_2205_15033.heavyBallRG_convergence`: Algorithm 4 and its convergence rate
  `f(x_n) - f_⋆ ≤ h (d(x_0, 𝒳_⋆) ^ 2 / (n + 1))`.
* `Papers.arxiv_2205_15033.heavyBallRG_linear`,
  `Papers.arxiv_2205_15033.IsHeavyBallLipTraj`,
  `Papers.arxiv_2205_15033.heavyBallLip_convergence`,
  `Papers.arxiv_2205_15033.heavyBallRG_sqrt_add_linear`: concrete instantiations for
  `h(z) = L z / 2`, `h(z) = M √z` (Algorithm 5), and `h(z) = M √z + L z / 2`.

## Source correspondence

From `core.tex` and `appendix.tex` (`arXiv:2205.15033`):

* Section `\label{subsec:leveraging-our-analysis-to-obtain-convergence-bounds-on-other-classes}`
  (`core.tex:474-568`), Algorithm `\label{alg:hb_general}`, Algorithm `\label{alg:hb_lip_from_qg}`,
  Theorem `\label{thm:hb_general}`, and Appendix `\label{apx:upper_assumption}`
  (`appendix.tex:509-533`).

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

open Filter Set
open scoped NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2205_15033

/-! ### Growth profile inverse and composition properties -/

section GrowthInverse

/-- Right inverse `h⁻¹` on `[0, ∞)` of a relative growth profile `h : ℝ → ℝ`. -/
noncomputable def relGrowthInv (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  Function.invFunOn h (Set.Ici 0) y

/-- Definitional unfolding of `relGrowthInv`. -/
theorem relGrowthInv_def (h : ℝ → ℝ) (y : ℝ) :
    relGrowthInv h y = Function.invFunOn h (Set.Ici 0) y := by
  rfl

/-- Derivative weight `(h⁻¹)'(y)` on `[0, ∞)` scaling the subgradient step in Algorithm 4. -/
noncomputable def relGrowthStepWeight (h : ℝ → ℝ) (y : ℝ) : ℝ :=
  derivWithin (relGrowthInv h) (Set.Ici 0) y

/-- Definitional unfolding of `relGrowthStepWeight`. -/
theorem relGrowthStepWeight_def (h : ℝ → ℝ) (y : ℝ) :
    relGrowthStepWeight h y = derivWithin (relGrowthInv h) (Set.Ici 0) y := by
  rfl

/-- For `y ∈ h '' [0, ∞)`, `relGrowthInv h y` lies in `[0, ∞)`. -/
theorem relGrowthInv_nonneg {h : ℝ → ℝ} {y : ℝ} (hy : y ∈ h '' Set.Ici 0) :
    0 ≤ relGrowthInv h y :=
  Function.invFunOn_mem hy

/-- For `y ∈ h '' [0, ∞)`, `h (relGrowthInv h y) = y`. -/
theorem h_apply_relGrowthInv {h : ℝ → ℝ} {y : ℝ} (hy : y ∈ h '' Set.Ici 0) :
    h (relGrowthInv h y) = y :=
  Function.invFunOn_eq hy

/-- If `h` is strictly increasing on `[0, ∞)`, then `relGrowthInv h (h z) = z` for all `z ≥ 0`. -/
theorem relGrowthInv_apply_h {h : ℝ → ℝ} (hmono : StrictMonoOn h (Set.Ici 0)) {z : ℝ}
    (hz : 0 ≤ z) : relGrowthInv h (h z) = z := by
  have hy : h z ∈ h '' Set.Ici 0 := ⟨z, hz, rfl⟩
  exact hmono.injOn (relGrowthInv_nonneg hy) hz (h_apply_relGrowthInv hy)

/-- If `h 0 = 0` and `h` is strictly increasing on `[0, ∞)`, then `relGrowthInv h 0 = 0`. -/
theorem relGrowthInv_zero {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0)) :
    relGrowthInv h 0 = 0 := by
  conv_lhs => rw [← h0]
  exact relGrowthInv_apply_h hmono le_rfl

/-- If `h` is strictly increasing on `[0, ∞)`, then `relGrowthInv h` is strictly increasing on
`h '' [0, ∞)`. -/
theorem strictMonoOn_relGrowthInv {h : ℝ → ℝ} (hmono : StrictMonoOn h (Set.Ici 0)) :
    StrictMonoOn (relGrowthInv h) (h '' Set.Ici 0) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hle
  push Not at hle
  have hge := hmono.monotoneOn (relGrowthInv_nonneg hy₂) (relGrowthInv_nonneg hy₁) hle
  rw [h_apply_relGrowthInv hy₁, h_apply_relGrowthInv hy₂] at hge
  linarith

/-- If `h` is strictly increasing, continuous, and concave on `[0, ∞)`, then `relGrowthInv h` is
convex on `h '' [0, ∞)`. -/
theorem convexOn_relGrowthInv {h : ℝ → ℝ} (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h) :
    ConvexOn ℝ (h '' Set.Ici 0) (relGrowthInv h) := by
  have hconv_img : Convex ℝ (h '' Set.Ici 0) :=
    (isPreconnected_Ici.image h hcont).convex
  refine ⟨hconv_img, fun y₁ hy₁ y₂ hy₂ a b ha hb hab ↦ ?_⟩
  have hz₁ : 0 ≤ relGrowthInv h y₁ := relGrowthInv_nonneg hy₁
  have hz₂ : 0 ≤ relGrowthInv h y₂ := relGrowthInv_nonneg hy₂
  have hz_comb : 0 ≤ a * relGrowthInv h y₁ + b * relGrowthInv h y₂ := by positivity
  have hcomb_mem : a • y₁ + b • y₂ ∈ h '' Set.Ici 0 := hconv_img hy₁ hy₂ ha hb hab
  have hconc_ineq := hconc.2 hz₁ hz₂ ha hb hab
  simp only [smul_eq_mul, h_apply_relGrowthInv hy₁, h_apply_relGrowthInv hy₂] at hconc_ineq ⊢
  have hmono_inv := (strictMonoOn_relGrowthInv hmono).monotoneOn
    (by simpa [smul_eq_mul] using hcomb_mem) ⟨_, hz_comb, rfl⟩ hconc_ineq
  rwa [relGrowthInv_apply_h hmono hz_comb] at hmono_inv

/-- If `h` is strictly increasing on `[0, ∞)`, then `relGrowthInv h` is continuous on
`h '' [0, ∞)`. -/
theorem continuousOn_relGrowthInv {h : ℝ → ℝ} (hmono : StrictMonoOn h (Set.Ici 0)) :
    ContinuousOn (relGrowthInv h) (h '' Set.Ici 0) := by
  rw [Metric.continuousOn_iff]
  intro y₀ hy₀ ε hε
  set z₀ : ℝ := relGrowthInv h y₀
  have hz₀ : 0 ≤ z₀ := relGrowthInv_nonneg hy₀
  have hy₀_eq : h z₀ = y₀ := h_apply_relGrowthInv hy₀
  have hz_hi_mem : z₀ + ε ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (by linarith)
  have hhi_gt : y₀ < h (z₀ + ε) := hy₀_eq ▸ hmono hz₀ hz_hi_mem (by linarith)
  set δ_hi : ℝ := h (z₀ + ε) - y₀
  have hδ_hi_pos : 0 < δ_hi := sub_pos.mpr hhi_gt
  rcases eq_or_lt_of_le hz₀ with hz0_eq | hz0_pos
  · refine ⟨δ_hi, hδ_hi_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_hi : y < h (z₀ + ε) := by linarith [(abs_lt.mp hdist).2]
    have hupper : relGrowthInv h y < z₀ + ε := by
      have := strictMonoOn_relGrowthInv hmono hy ⟨z₀ + ε, hz_hi_mem, rfl⟩ hlt_hi
      rwa [relGrowthInv_apply_h hmono hz_hi_mem] at this
    have hlower : z₀ - ε < relGrowthInv h y := by
      linarith [relGrowthInv_nonneg hy]
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  · set z_lo : ℝ := max 0 (z₀ - ε / 2)
    have hz_lo_nn : 0 ≤ z_lo := le_max_left _ _
    have hz_lo_lt : z_lo < z₀ := max_lt hz0_pos (by linarith)
    have hlo_lt : h z_lo < y₀ := hy₀_eq ▸ hmono hz_lo_nn hz₀ hz_lo_lt
    set δ_lo : ℝ := y₀ - h z_lo
    have hδ_lo_pos : 0 < δ_lo := sub_pos.mpr hlo_lt
    refine ⟨min δ_hi δ_lo, lt_min hδ_hi_pos hδ_lo_pos, fun y hy hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlt_hi : y < h (z₀ + ε) := by
      linarith [(abs_lt.mp hdist).2, min_le_left δ_hi δ_lo]
    have hgt_lo : h z_lo < y := by
      linarith [(abs_lt.mp hdist).1, min_le_right δ_hi δ_lo]
    have hupper : relGrowthInv h y < z₀ + ε := by
      have := strictMonoOn_relGrowthInv hmono hy ⟨z₀ + ε, hz_hi_mem, rfl⟩ hlt_hi
      rwa [relGrowthInv_apply_h hmono hz_hi_mem] at this
    have hlower : z_lo < relGrowthInv h y := by
      have := strictMonoOn_relGrowthInv hmono ⟨z_lo, hz_lo_nn, rfl⟩ hy hgt_lo
      rwa [relGrowthInv_apply_h hmono hz_lo_nn] at this
    have hz_lo_ge : z₀ - ε / 2 ≤ z_lo := le_max_right _ _
    exact abs_lt.mpr ⟨by linarith, by linarith⟩

private lemma Icc_zero_subset_image_of_mem {h : ℝ → ℝ} (h0 : h 0 = 0)
    (hcont : ContinuousOn h (Set.Ici 0)) {y : ℝ} (hy : y ∈ h '' Set.Ici 0) :
    Set.Icc 0 y ⊆ h '' Set.Ici 0 := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hsub : Set.Icc (0 : ℝ) z ⊆ Set.Ici 0 := Set.Icc_subset_Ici_self
  have hivt := intermediate_value_Icc hz (hcont.mono hsub)
  rw [h0] at hivt
  exact hivt.trans (Set.image_mono hsub)

private lemma image_mem_nhdsWithin_Ici {h : ℝ → ℝ} (h0 : h 0 = 0)
    (hmono : StrictMonoOn h (Set.Ici 0)) (hcont : ContinuousOn h (Set.Ici 0)) {y : ℝ}
    (hy : y ∈ h '' Set.Ici 0) : h '' Set.Ici 0 ∈ 𝓝[Set.Ici 0] y := by
  obtain ⟨z, hz, rfl⟩ := hy
  have hz' : 0 ≤ z := hz
  have hz1 : 0 ≤ z + 1 := by linarith
  have hlt : h z < h (z + 1) := hmono hz hz1 (by linarith)
  have hsub : Set.Icc 0 (h (z + 1)) ⊆ h '' Set.Ici 0 :=
    Icc_zero_subset_image_of_mem h0 hcont ⟨z + 1, hz1, rfl⟩
  refine Filter.mem_of_superset (inter_mem_nhdsWithin (Set.Ici 0) (Iio_mem_nhds hlt)) ?_
  intro u hu
  exact hsub ⟨hu.1, hu.2.le⟩

/-- If `f` is `h`-`RG⁺` with `h 0 = 0` and `h` continuous on `[0, ∞)`, then `f x - f xStar` lies
in `h '' [0, ∞)` for every `x` and every global minimizer `xStar`. -/
theorem sub_mem_image_of_isRelUpperBounded {E : Type*} [SeminormedAddCommGroup E] {h : ℝ → ℝ}
    (h0 : h 0 = 0) (hcont : ContinuousOn h (Set.Ici 0)) {f : E → ℝ} (hf : IsRelUpperBounded h f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) (x : E) :
    f x - f xStar ∈ h '' Set.Ici 0 := by
  have hnn : 0 ≤ f x - f xStar := sub_nonneg.mpr (le_of_mem_minimizerSet hxStar x)
  have hle : f x - f xStar ≤ h ((Metric.infDist x (minimizerSet f)) ^ 2) := hf.sub_le x hxStar
  have hsub := Icc_zero_subset_image_of_mem h0 hcont
    ⟨(Metric.infDist x (minimizerSet f)) ^ 2, sq_nonneg _, rfl⟩
  exact hsub ⟨hnn, hle⟩

/-- If `f` is convex and `h`-`RG⁺` for a strictly increasing, continuous, concave growth profile
`h` with `h 0 = 0`, then the transformed objective `x ↦ relGrowthInv h (f x - f xStar)` is convex
on `Set.univ`. -/
theorem convexOn_relGrowthInv_comp {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    {f : E → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_rg : IsRelUpperBounded h f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    ConvexOn ℝ Set.univ (fun x ↦ relGrowthInv h (f x - f xStar)) := by
  have hconv_inv := convexOn_relGrowthInv hmono hcont hconc
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  have hmem₁ := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar x₁
  have hmem₂ := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar x₂
  have hmem_c := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar (a • x₁ + b • x₂)
  have hmem_rhs : a * (f x₁ - f xStar) + b * (f x₂ - f xStar) ∈ h '' Set.Ici 0 := by
    simpa [smul_eq_mul] using hconv_inv.1 hmem₁ hmem₂ ha hb hab
  have hf_ineq :
      f (a • x₁ + b • x₂) - f xStar ≤ a * (f x₁ - f xStar) + b * (f x₂ - f xStar) := by
    have hc := hf_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hc
    have hfx : f xStar = a * f xStar + b * f xStar := by rw [← add_mul, hab, one_mul]
    linarith
  have hstep1 := (strictMonoOn_relGrowthInv hmono).monotoneOn hmem_c hmem_rhs hf_ineq
  have hstep2 := hconv_inv.2 hmem₁ hmem₂ ha hb hab
  simp only [smul_eq_mul] at hstep2 ⊢
  exact hstep1.trans hstep2

/-- The transformed objective `x ↦ relGrowthInv h (f x - f xStar)` has the exact same global
minimizer set as `f`. -/
theorem minimizerSet_relGrowthInv_comp {E : Type*} [SeminormedAddCommGroup E] {h : ℝ → ℝ}
    (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0)) (hcont : ContinuousOn h (Set.Ici 0))
    {f : E → ℝ} (hf_rg : IsRelUpperBounded h f) {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    minimizerSet (fun x ↦ relGrowthInv h (f x - f xStar)) = minimizerSet f := by
  have hinv0 : relGrowthInv h 0 = 0 := relGrowthInv_zero h0 hmono
  ext x
  simp only [mem_minimizerSet_iff]
  constructor
  · intro hx y
    have hle := hx xStar
    rw [sub_self, hinv0] at hle
    have hx_mem := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar x
    have hnn : 0 ≤ relGrowthInv h (f x - f xStar) := relGrowthInv_nonneg hx_mem
    have heq0 : relGrowthInv h (f x - f xStar) = relGrowthInv h 0 := by
      rw [hinv0]
      exact le_antisymm hle hnn
    have h0_mem : (0 : ℝ) ∈ h '' Set.Ici 0 := ⟨0, le_rfl, h0⟩
    have hf_sub : f x - f xStar = 0 :=
      (strictMonoOn_relGrowthInv hmono).injOn hx_mem h0_mem heq0
    have hfx : f x = f xStar := sub_eq_zero.mp hf_sub
    rw [hfx]
    exact le_of_mem_minimizerSet hxStar y
  · intro hx y
    have hfx : f x = f xStar := eq_of_mem_minimizerSet (mem_minimizerSet_iff.mpr hx) hxStar
    rw [hfx, sub_self, hinv0]
    exact relGrowthInv_nonneg (sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar y)

/-- The transformed objective `x ↦ relGrowthInv h (f x - f xStar)` is `2`-`QG⁺`. -/
theorem isQuadUpperBounded_two_relGrowthInv_comp {E : Type*} [SeminormedAddCommGroup E]
    {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) {f : E → ℝ} (hf_rg : IsRelUpperBounded h f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    IsQuadUpperBounded 2 (fun x ↦ relGrowthInv h (f x - f xStar)) := by
  have hmin_eq := minimizerSet_relGrowthInv_comp h0 hmono hcont hf_rg hxStar
  rw [isQuadUpperBounded_iff]
  refine ⟨by norm_num, hmin_eq ▸ ⟨xStar, hxStar⟩, fun x z hz ↦ ?_⟩
  rw [hmin_eq] at hz ⊢
  have hfz : f z = f xStar := eq_of_mem_minimizerSet hz hxStar
  rw [hfz, sub_self, relGrowthInv_zero h0 hmono, sub_zero]
  have hx_mem := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar x
  have hd_nn : 0 ≤ (Metric.infDist x (minimizerSet f)) ^ 2 := sq_nonneg _
  have hle := (strictMonoOn_relGrowthInv hmono).monotoneOn hx_mem ⟨_, hd_nn, rfl⟩
    (hf_rg.sub_le x hxStar)
  rw [relGrowthInv_apply_h hmono hd_nn] at hle
  linarith

/-- If `f` is continuous and `h`-`RG⁺`, then `x ↦ relGrowthInv h (f x - f xStar)` is continuous. -/
theorem continuous_relGrowthInv_comp {E : Type*} [SeminormedAddCommGroup E] {h : ℝ → ℝ}
    (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0)) (hcont : ContinuousOn h (Set.Ici 0))
    {f : E → ℝ} (hf_cont : Continuous f) (hf_rg : IsRelUpperBounded h f)
    {xStar : E} (hxStar : xStar ∈ minimizerSet f) :
    Continuous (fun x ↦ relGrowthInv h (f x - f xStar)) :=
  (continuousOn_relGrowthInv hmono).comp_continuous (hf_cont.sub continuous_const)
    (sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar)

/-- Chain rule for Hilbert subdifferentials under composition with `relGrowthInv h`: if
`g ∈ ∂f(x)` and `relGrowthInv h` has derivative `c` within `[0, ∞)` at `f x - f xStar`, then
`0 ≤ c` and `c • g ∈ ∂(relGrowthInv h ∘ (f - f xStar))(x)`. -/
theorem smul_mem_hilbertSubdiff_relGrowthInv_comp {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    {f : E → ℝ} (hf_rg : IsRelUpperBounded h f) {xStar x g : E}
    (hxStar : xStar ∈ minimizerSet f) (hg : g ∈ Optimization.hilbertSubdiff f x) {c : ℝ}
    (hc : HasDerivWithinAt (relGrowthInv h) c (Set.Ici 0) (f x - f xStar)) :
    0 ≤ c ∧ c • g ∈ Optimization.hilbertSubdiff (fun z ↦ relGrowthInv h (f z - f xStar)) x := by
  set y₀ : ℝ := f x - f xStar
  have hy₀_mem : y₀ ∈ h '' Set.Ici 0 := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar x
  have hconv_inv := convexOn_relGrowthInv hmono hcont hconc
  have hslope_tend :
      Tendsto (slope (relGrowthInv h) y₀) (𝓝[Set.Ici 0 \ {y₀}] y₀) (𝓝 c) :=
    hasDerivWithinAt_iff_tendsto_slope.mp hc
  have hnhds_img : h '' Set.Ici 0 ∈ 𝓝[Set.Ici 0] y₀ :=
    image_mem_nhdsWithin_Ici h0 hmono hcont hy₀_mem
  have hc_nn : 0 ≤ c := by
    have hgt_tend : Tendsto (slope (relGrowthInv h) y₀) (𝓝[>] y₀) (𝓝 c) := by
      refine hslope_tend.mono_left (nhdsWithin_mono y₀ fun u hu ↦ ?_)
      have hy₀_nn : 0 ≤ y₀ := sub_nonneg.mpr (le_of_mem_minimizerSet hxStar x)
      exact ⟨Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu]), (Set.mem_Ioi.mp hu).ne'⟩
    refine ge_of_tendsto hgt_tend ?_
    have hmem_gt : h '' Set.Ici 0 ∈ 𝓝[>] y₀ :=
      nhdsWithin_mono y₀ (fun u hu ↦ le_trans (sub_nonneg.mpr (le_of_mem_minimizerSet hxStar x))
        (Set.mem_Ioi.mp hu).le) hnhds_img
    filter_upwards [hmem_gt, self_mem_nhdsWithin] with u hu hgt
    rw [slope_def_field]
    have hdiff_pos : 0 < u - y₀ := sub_pos.mpr hgt
    have hinv_le : relGrowthInv h y₀ ≤ relGrowthInv h u :=
      (strictMonoOn_relGrowthInv hmono).monotoneOn hy₀_mem hu hgt.le
    exact div_nonneg (sub_nonneg.mpr hinv_le) hdiff_pos.le
  have htang : ∀ y ∈ h '' Set.Ici 0, relGrowthInv h y₀ + c * (y - y₀) ≤ relGrowthInv h y := by
    intro y hy
    rcases lt_trichotomy y₀ y with hlt | heq | hgt
    · have hgt_tend : Tendsto (slope (relGrowthInv h) y₀) (𝓝[>] y₀) (𝓝 c) := by
        refine hslope_tend.mono_left (nhdsWithin_mono y₀ fun u hu ↦ ?_)
        have hy₀_nn : 0 ≤ y₀ := sub_nonneg.mpr (le_of_mem_minimizerSet hxStar x)
        exact ⟨Set.mem_Ici.mpr (by linarith [Set.mem_Ioi.mp hu]), (Set.mem_Ioi.mp hu).ne'⟩
      have hsec_le : c ≤ slope (relGrowthInv h) y₀ y := by
        refine le_of_tendsto hgt_tend ?_
        filter_upwards [Ioo_mem_nhdsGT hlt] with u hu
        have hu_mem : u ∈ h '' Set.Ici 0 :=
          hconv_inv.1.ordConnected.out hy₀_mem hy ⟨hu.1.le, hu.2.le⟩
        simpa [slope_def_field] using
          hconv_inv.secant_mono hy₀_mem hu_mem hy hu.1.ne' hlt.ne' hu.2.le
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt)] at hsec_le
      linarith
    · subst heq
      simp
    · have hlt_tend : Tendsto (slope (relGrowthInv h) y₀) (𝓝[<] y₀) (𝓝 c) := by
        refine hslope_tend.mono_left ?_
        have hIoo : Set.Ioo y y₀ ∈ 𝓝[<] y₀ := Ioo_mem_nhdsLT hgt
        refine le_inf (nhdsWithin_le_nhds) ?_
        rw [Filter.le_principal_iff]
        refine Filter.mem_of_superset hIoo fun u hu ↦ ?_
        have hy_nn : 0 ≤ y := by
          obtain ⟨z, hz, rfl⟩ := hy
          have := hmono.monotoneOn le_rfl hz hz
          rwa [h0] at this
        exact ⟨Set.mem_Ici.mpr (by linarith [hu.1]), hu.2.ne⟩
      have hsec_ge : slope (relGrowthInv h) y₀ y ≤ c := by
        refine ge_of_tendsto hlt_tend ?_
        filter_upwards [Ioo_mem_nhdsLT hgt] with u hu
        have hu_mem : u ∈ h '' Set.Ici 0 :=
          hconv_inv.1.ordConnected.out hy hy₀_mem ⟨hu.1.le, hu.2.le⟩
        simpa [slope_def_field] using
          hconv_inv.secant_mono hy₀_mem hy hu_mem hgt.ne hu.2.ne hu.1.le
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hgt)] at hsec_ge
      linarith
  refine ⟨hc_nn, Optimization.mem_hilbertSubdiff_iff.mpr fun z ↦ ?_⟩
  have hz_mem : f z - f xStar ∈ h '' Set.Ici 0 :=
    sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar z
  have hsub_f : ⟪g, z - x⟫ ≤ (f z - f xStar) - y₀ := by
    have := Optimization.mem_hilbertSubdiff_iff.mp hg z
    linarith
  rw [real_inner_smul_left]
  have hmul : c * ⟪g, z - x⟫ ≤ c * ((f z - f xStar) - y₀) :=
    mul_le_mul_of_nonneg_left hsub_f hc_nn
  linarith [htang (f z - f xStar) hz_mem]

/-- Inverse-derivative bridge: at any `y > 0` in `h '' [0, ∞)` where `h` has positive derivative
`d` at `relGrowthInv h y`, we have `relGrowthStepWeight h y = 1 / d`. -/
theorem relGrowthStepWeight_eq_inv_deriv {h : ℝ → ℝ} (h0 : h 0 = 0)
    (hmono : StrictMonoOn h (Set.Ici 0)) (hcont : ContinuousOn h (Set.Ici 0))
    {y d : ℝ} (hy_pos : 0 < y) (hy_mem : y ∈ h '' Set.Ici 0)
    (hd : HasDerivAt h d (relGrowthInv h y)) (hd_pos : 0 < d) :
    relGrowthStepWeight h y = 1 / d := by
  obtain ⟨z, hz, rfl⟩ := hy_mem
  have hz' : 0 ≤ z := hz
  have hz1 : 0 ≤ z + 1 := by linarith
  have hlt : h z < h (z + 1) := hmono hz hz1 (by linarith)
  have hIoo_sub : Set.Ioo 0 (h (z + 1)) ⊆ h '' Set.Ici 0 := fun u hu ↦
    Icc_zero_subset_image_of_mem h0 hcont ⟨z + 1, hz1, rfl⟩ ⟨hu.1.le, hu.2.le⟩
  have hnhds : h '' Set.Ici 0 ∈ 𝓝 (h z) :=
    Filter.mem_of_superset (Ioo_mem_nhds hy_pos hlt) hIoo_sub
  have hcontAt : ContinuousAt (relGrowthInv h) (h z) :=
    (continuousOn_relGrowthInv hmono).continuousAt hnhds
  have hleft : ∀ᶠ u in 𝓝 (h z), h (relGrowthInv h u) = u :=
    Filter.mem_of_superset hnhds fun u hu ↦ h_apply_relGrowthInv hu
  have hderiv : HasDerivAt (relGrowthInv h) d⁻¹ (h z) :=
    HasDerivAt.of_local_left_inverse hcontAt hd hd_pos.ne' hleft
  rw [relGrowthStepWeight_def, hderiv.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ hy_pos.le),
    one_div]

end GrowthInverse

/-! ### Algorithm 4 and Theorem 3.3 (`thm:hb_general`) -/

section HeavyBallRG

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Trajectory predicate for Algorithm 4 (`alg:hb_general`): heavy-ball method for `h`-`RG⁺`
convex functions using step weights `(h⁻¹)'(f(x_{k-1}) - f_⋆) / (2 (k + 1))`. -/
def IsHeavyBallRGTraj (h : ℝ → ℝ) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    (1 ≤ n → x 1 = x 0 - (1 / 4 * relGrowthStepWeight h (f (x 0) - fStar)) • g 0) ∧
    ∀ k, 2 ≤ k → k ≤ n →
      x k = x (k - 1) -
          (1 / (2 * (k + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1) +
        (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2))

/-- Definitional unfolding of `IsHeavyBallRGTraj`. -/
theorem isHeavyBallRGTraj_def (h : ℝ → ℝ) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E) (n : ℕ) :
    IsHeavyBallRGTraj h f fStar x g n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        (1 ≤ n → x 1 = x 0 - (1 / 4 * relGrowthStepWeight h (f (x 0) - fStar)) • g 0) ∧
        ∀ k, 2 ≤ k → k ≤ n →
          x k = x (k - 1) -
              (1 / (2 * (k + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1) +
            (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2))) := by
  rfl

/-- Unfolding equivalence for `IsHeavyBallRGTraj`. -/
@[simp]
theorem isHeavyBallRGTraj_iff {h : ℝ → ℝ} {f : E → ℝ} {fStar : ℝ} {x g : ℕ → E} {n : ℕ} :
    IsHeavyBallRGTraj h f fStar x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        (1 ≤ n → x 1 = x 0 - (1 / 4 * relGrowthStepWeight h (f (x 0) - fStar)) • g 0) ∧
        ∀ k, 2 ≤ k → k ≤ n →
          x k = x (k - 1) -
              (1 / (2 * (k + 1 : ℝ)) * relGrowthStepWeight h (f (x (k - 1)) - fStar)) • g (k - 1) +
            (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2)) := by
  rfl

end HeavyBallRG

section HeavyBallRGTheorem

/-- Convergence guarantee for Algorithm 4 on `h`-`RG⁺` convex functions: on any real Hilbert space,
for a strictly increasing, continuous, concave growth profile `h` with `h 0 = 0` whose right inverse
`relGrowthInv h` is differentiable within `[0, ∞)` on `h '' [0, ∞)`, every trajectory of
`IsHeavyBallRGTraj` satisfies `f(x_n) - f_⋆ ≤ h (d(x_0, 𝒳_⋆) ^ 2 / (n + 1))`. -/
theorem heavyBallRG_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {h : ℝ → ℝ} (h0 : h 0 = 0) (hmono : StrictMonoOn h (Set.Ici 0))
    (hcont : ContinuousOn h (Set.Ici 0)) (hconc : ConcaveOn ℝ (Set.Ici 0) h)
    (hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_rg : IsRelUpperBounded h f) {xStar : H} (hxStar : xStar ∈ minimizerSet f)
    {x g : ℕ → H} {n : ℕ} (htraj : IsHeavyBallRGTraj h f (f xStar) x g n) :
    f (x n) - f xStar ≤ h ((Metric.infDist (x 0) (minimizerSet f)) ^ 2 / (n + 1 : ℝ)) := by
  obtain ⟨hg_sub, hx1, hmom⟩ := isHeavyBallRGTraj_iff.mp htraj
  let F : H → ℝ := fun z ↦ relGrowthInv h (f z - f xStar)
  let G : ℕ → H := fun k ↦ relGrowthStepWeight h (f (x k) - f xStar) • g k
  have hF_conv : ConvexOn ℝ Set.univ F :=
    convexOn_relGrowthInv_comp h0 hmono hcont hconc hf_conv hf_rg hxStar
  have hF_cont : Continuous F :=
    continuous_relGrowthInv_comp h0 hmono hcont hf_cont hf_rg hxStar
  have hF_qg : IsQuadUpperBounded 2 F :=
    isQuadUpperBounded_two_relGrowthInv_comp h0 hmono hcont hf_rg hxStar
  have hmin_eq : minimizerSet F = minimizerSet f :=
    minimizerSet_relGrowthInv_comp h0 hmono hcont hf_rg hxStar
  have hF_traj : IsHeavyBallQGTraj 2 F x G n := by
    rw [isHeavyBallQGTraj_iff_momentum]
    refine ⟨fun k hk ↦ ?_, fun hn ↦ ?_, fun k hk2 hkn ↦ ?_⟩
    · have hy_mem := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar (x k)
      have hderiv := (hdiff _ hy_mem).hasDerivWithinAt
      exact (smul_mem_hilbertSubdiff_relGrowthInv_comp h0 hmono hcont hconc hf_rg hxStar
        (hg_sub k hk) hderiv).2
    · rw [hx1 hn]
      simp only [G, mul_smul]
      norm_num
    · rw [hmom k hk2 hkn]
      simp only [G, mul_smul]
  have hguar := heavyBallQG_optimal_guarantee (by norm_num : (0 : ℝ) < 2) hF_conv hF_cont hF_qg
    (hmin_eq ▸ hxStar) hF_traj
  have hFxStar : F xStar = 0 := by
    simp only [F, sub_self, relGrowthInv_zero h0 hmono]
  rw [hFxStar, sub_zero, hmin_eq] at hguar
  have hinv_le :
      relGrowthInv h (f (x n) - f xStar) ≤
        (Metric.infDist (x 0) (minimizerSet f)) ^ 2 / (n + 1 : ℝ) := by
    have halg :
        (2 / 2 : ℝ) * (1 / ((n : ℝ) + 1)) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 =
          (Metric.infDist (x 0) (minimizerSet f)) ^ 2 / ((n : ℝ) + 1) := by
      ring
    linarith
  have hxn_mem := sub_mem_image_of_isRelUpperBounded h0 hcont hf_rg hxStar (x n)
  have hrhs_nn : 0 ≤ (Metric.infDist (x 0) (minimizerSet f)) ^ 2 / (n + 1 : ℝ) := by positivity
  have hmono_le := hmono.monotoneOn (relGrowthInv_nonneg hxn_mem) hrhs_nn hinv_le
  rwa [h_apply_relGrowthInv hxn_mem] at hmono_le

end HeavyBallRGTheorem

/-! ### Concrete instantiations: linear, square-root (Algorithm 5), and mixed growth profiles -/

section ConcreteInstantiations

private lemma concaveOn_sqrt_Ici : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.sqrt := by
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  refine Real.le_sqrt_of_sq_le ?_
  have hdiff :
      a * x + b * y - (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 := by
    have h1 : a * x + b * y = (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) := by
      rw [hab, one_mul, Real.sq_sqrt hx', Real.sq_sqrt hy']
    linarith [show (a + b) * (a * (Real.sqrt x) ^ 2 + b * (Real.sqrt y) ^ 2) -
        (a * Real.sqrt x + b * Real.sqrt y) ^ 2 =
        a * b * (Real.sqrt x - Real.sqrt y) ^ 2 by ring]
  nlinarith [mul_nonneg ha hb, sq_nonneg (Real.sqrt x - Real.sqrt y)]

/-- Step weight of the linear growth profile `z ↦ L * z / 2` (`0 < L`) is constant `2 / L` on
`[0, ∞)`. -/
theorem relGrowthStepWeight_linear {L : ℝ} (hL : 0 < L) {y : ℝ} (hy : 0 ≤ y) :
    relGrowthStepWeight (fun z ↦ L * z / 2) y = 2 / L := by
  have hmono : StrictMonoOn (fun z : ℝ ↦ L * z / 2) (Set.Ici 0) :=
    fun _ _ _ _ hlt ↦ by nlinarith
  have heq : EqOn (relGrowthInv (fun z ↦ L * z / 2)) (fun u ↦ 2 / L * u) (Set.Ici 0) := by
    intro u hu
    have hu_nn : 0 ≤ u := hu
    have hval : L * (2 / L * u) / 2 = u := by field_simp [hL.ne']
    have hinv := relGrowthInv_apply_h hmono (show 0 ≤ 2 / L * u by positivity)
    rwa [hval] at hinv
  have hderiv : HasDerivWithinAt (fun u : ℝ ↦ 2 / L * u) (2 / L) (Set.Ici 0) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 / L)).hasDerivWithinAt
  have hderiv_inv := hderiv.congr heq (heq hy)
  rw [relGrowthStepWeight_def, hderiv_inv.derivWithin (uniqueDiffOn_Ici 0 _ hy)]

/-- Instantiation 1 of Theorem 3.3 (`rem:h_linear` 1): for `h z = L * z / 2` (`0 < L`), Algorithm 4
recovers the optimal `O(1 / (n + 1))` convergence bound for `L`-`QG⁺` convex functions. -/
theorem heavyBallRG_linear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {L : ℝ} (hL : 0 < L) {f : H → ℝ} (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_cont : Continuous f) (hf_qg : IsQuadUpperBounded L f) {xStar : H}
    (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (htraj : IsHeavyBallRGTraj (fun z ↦ L * z / 2) f (f xStar) x g n) :
    f (x n) - f xStar ≤
      (L / 2) * ((Metric.infDist (x 0) (minimizerSet f)) ^ 2 / (n + 1 : ℝ)) := by
  let h : ℝ → ℝ := fun z ↦ L * z / 2
  have h0 : h 0 = 0 := by simp [h]
  have hmono : StrictMonoOn h (Set.Ici 0) := fun _ _ _ _ hlt ↦ by dsimp [h]; nlinarith
  have hcont : ContinuousOn h (Set.Ici 0) := (by fun_prop : Continuous h).continuousOn
  have hconc : ConcaveOn ℝ (Set.Ici 0) h := by
    refine ⟨convex_Ici 0, fun z₁ _ z₂ _ a b _ _ _ ↦ ?_⟩
    simp only [h, smul_eq_mul]
    linarith [show L * (a * z₁ + b * z₂) / 2 = a * (L * z₁ / 2) + b * (L * z₂ / 2) by ring]
  have heq : EqOn (relGrowthInv h) (fun u ↦ 2 / L * u) (Set.Ici 0) := by
    intro u hu
    have hu_nn : 0 ≤ u := hu
    have hval : h (2 / L * u) = u := by dsimp [h]; field_simp [hL.ne']
    have hinv := relGrowthInv_apply_h hmono (show 0 ≤ 2 / L * u by positivity)
    rwa [hval] at hinv
  have hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y := by
    rintro y ⟨z, hz, rfl⟩
    have hy : 0 ≤ h z := by dsimp [h]; have : 0 ≤ z := hz; positivity
    have hderiv : HasDerivWithinAt (fun u : ℝ ↦ 2 / L * u) (2 / L) (Set.Ici 0) (h z) := by
      simpa using ((hasDerivAt_id (h z)).const_mul (2 / L)).hasDerivWithinAt
    exact (hderiv.congr heq (heq hy)).differentiableWithinAt
  have hf_rg : IsRelUpperBounded h f :=
    (isRelUpperBounded_linear_iff_isQuadUpperBounded hL.le f).mpr hf_qg
  have hres := heavyBallRG_convergence h0 hmono hcont hconc hdiff hf_conv hf_cont hf_rg hxStar htraj
  dsimp only [h] at hres
  linarith

/-- Step weight of the square-root growth profile `z ↦ M * √z` (`0 < M`) is `2 * y / M ^ 2` on
`[0, ∞)`. -/
theorem relGrowthStepWeight_sqrt {M : ℝ} (hM : 0 < M) {y : ℝ} (hy : 0 ≤ y) :
    relGrowthStepWeight (fun z ↦ M * Real.sqrt z) y = 2 * y / M ^ 2 := by
  have hmono : StrictMonoOn (fun z : ℝ ↦ M * Real.sqrt z) (Set.Ici 0) :=
    fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by assumption) hlt) hM
  have heq : EqOn (relGrowthInv (fun z ↦ M * Real.sqrt z)) (fun u ↦ u ^ 2 / M ^ 2) (Set.Ici 0) := by
    intro u hu
    have hu_nn : 0 ≤ u := hu
    have hval : M * Real.sqrt (u ^ 2 / M ^ 2) = u := by
      rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu_nn, Real.sqrt_sq hM.le]
      field_simp [hM.ne']
    have hinv := relGrowthInv_apply_h hmono (show 0 ≤ u ^ 2 / M ^ 2 by positivity)
    rwa [hval] at hinv
  have hderiv : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / M ^ 2) (2 * y / M ^ 2) (Set.Ici 0) y := by
    have h1 := ((hasDerivAt_pow 2 y).div_const (M ^ 2)).hasDerivWithinAt (s := Set.Ici 0)
    simpa [pow_one] using h1
  have hderiv_inv := hderiv.congr heq (heq hy)
  rw [relGrowthStepWeight_def, hderiv_inv.derivWithin (uniqueDiffOn_Ici 0 _ hy)]

/-- Trajectory predicate for Algorithm 5 (`alg:hb_lip_from_qg`): heavy-ball method for
`M`-Lipschitz convex functions with step sizes `γ_{k-1} = (f(x_{k-1}) - f_⋆) / ((k + 1) M ^ 2)`.
-/
def IsHeavyBallLipTraj {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℝ≥0) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E) (n : ℕ) : Prop :=
  (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
    (1 ≤ n → x 1 = x 0 - ((f (x 0) - fStar) / (2 * (M : ℝ) ^ 2)) • g 0) ∧
    ∀ k, 2 ≤ k → k ≤ n →
      x k = x (k - 1) - ((f (x (k - 1)) - fStar) / ((k + 1 : ℝ) * (M : ℝ) ^ 2)) • g (k - 1) +
        (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2))

/-- Definitional unfolding of `IsHeavyBallLipTraj`. -/
theorem isHeavyBallLipTraj_def {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : ℝ≥0) (f : E → ℝ) (fStar : ℝ) (x g : ℕ → E) (n : ℕ) :
    IsHeavyBallLipTraj M f fStar x g n =
      ((∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        (1 ≤ n → x 1 = x 0 - ((f (x 0) - fStar) / (2 * (M : ℝ) ^ 2)) • g 0) ∧
        ∀ k, 2 ≤ k → k ≤ n →
          x k = x (k - 1) - ((f (x (k - 1)) - fStar) / ((k + 1 : ℝ) * (M : ℝ) ^ 2)) • g (k - 1) +
            (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2))) := by
  rfl

/-- Unfolding equivalence for `IsHeavyBallLipTraj`. -/
@[simp]
theorem isHeavyBallLipTraj_iff {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : ℝ≥0} {f : E → ℝ} {fStar : ℝ} {x g : ℕ → E} {n : ℕ} :
    IsHeavyBallLipTraj M f fStar x g n ↔
      (∀ k < n, g k ∈ Optimization.hilbertSubdiff f (x k)) ∧
        (1 ≤ n → x 1 = x 0 - ((f (x 0) - fStar) / (2 * (M : ℝ) ^ 2)) • g 0) ∧
        ∀ k, 2 ≤ k → k ≤ n →
          x k = x (k - 1) - ((f (x (k - 1)) - fStar) / ((k + 1 : ℝ) * (M : ℝ) ^ 2)) • g (k - 1) +
            (((k : ℝ) - 1) / (k + 1 : ℝ)) • (x (k - 1) - x (k - 2)) := by
  rfl

/-- Instantiation 2 of Theorem 3.3 (Algorithm 5, `alg:hb_lip_from_qg`): for convex `M`-Lipschitz
`f` (`0 < M`) on a real Hilbert space, Algorithm 5 achieves the optimal `O(1 / √(n + 1))`
convergence guarantee `f(x_n) - f_⋆ ≤ M * d(x_0, 𝒳_⋆) / √(n + 1)`. -/
theorem heavyBallLip_convergence {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M : ℝ≥0} (hM : 0 < (M : ℝ)) {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_lip : LipschitzWith M f)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (htraj : IsHeavyBallLipTraj M f (f xStar) x g n) :
    f (x n) - f xStar ≤ (M : ℝ) * Metric.infDist (x 0) (minimizerSet f) / Real.sqrt (n + 1 : ℝ) :=
  by
  let h : ℝ → ℝ := fun z ↦ (M : ℝ) * Real.sqrt z
  have h0 : h 0 = 0 := by simp [h]
  have hmono : StrictMonoOn h (Set.Ici 0) :=
    fun _ hx _ _ hlt ↦ mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hlt) hM
  have hcont : ContinuousOn h (Set.Ici 0) := (by fun_prop : Continuous h).continuousOn
  have hconc : ConcaveOn ℝ (Set.Ici 0) h := concaveOn_sqrt_Ici.smul hM.le
  have heq : EqOn (relGrowthInv h) (fun u ↦ u ^ 2 / (M : ℝ) ^ 2) (Set.Ici 0) := by
    intro u hu
    have hu_nn : 0 ≤ u := hu
    have hval : h (u ^ 2 / (M : ℝ) ^ 2) = u := by
      dsimp [h]
      rw [Real.sqrt_div (sq_nonneg u), Real.sqrt_sq hu_nn, Real.sqrt_sq hM.le]
      field_simp [hM.ne']
    have hinv := relGrowthInv_apply_h hmono (show 0 ≤ u ^ 2 / (M : ℝ) ^ 2 by positivity)
    rwa [hval] at hinv
  have hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y := by
    rintro y ⟨z, hz, rfl⟩
    have hy : 0 ≤ h z := by dsimp [h]; positivity
    have hderiv : HasDerivWithinAt (fun u : ℝ ↦ u ^ 2 / (M : ℝ) ^ 2)
        (2 * h z / (M : ℝ) ^ 2) (Set.Ici 0) (h z) := by
      simpa [pow_one] using
        ((hasDerivAt_pow 2 (h z)).div_const ((M : ℝ) ^ 2)).hasDerivWithinAt (s := Set.Ici 0)
    exact (hderiv.congr heq (heq hy)).differentiableWithinAt
  have hf_rg : IsRelUpperBounded h f :=
    (isRelUpperBounded_sqrt_iff_lipschitzWith hf_conv ⟨xStar, hxStar⟩).mpr hf_lip
  have hrg_traj : IsHeavyBallRGTraj h f (f xStar) x g n := by
    obtain ⟨hg_sub, hx1, hmom⟩ := isHeavyBallLipTraj_iff.mp htraj
    rw [isHeavyBallRGTraj_iff]
    refine ⟨hg_sub, fun hn ↦ ?_, fun k hk2 hkn ↦ ?_⟩
    · rw [hx1 hn, relGrowthStepWeight_sqrt hM (sub_nonneg.mpr (le_of_mem_minimizerSet hxStar _))]
      congr 2
      ring
    · rw [hmom k hk2 hkn,
        relGrowthStepWeight_sqrt hM (sub_nonneg.mpr (le_of_mem_minimizerSet hxStar _))]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      congr 3
      field_simp [hM.ne', hk1.ne']
  have hres :=
    heavyBallRG_convergence h0 hmono hcont hconc hdiff hf_conv hf_lip.continuous hf_rg hxStar
      hrg_traj
  dsimp only [h] at hres
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Metric.infDist_nonneg, ← mul_div_assoc] at hres
  exact hres

private lemma relGrowthInv_sqrt_add_linear_eq {M L : ℝ} (hM : 0 < M) (hL : 0 < L) :
    EqOn (relGrowthInv (fun z ↦ M * Real.sqrt z + L * z / 2))
      (fun u ↦ (2 / L) * u + (2 * M ^ 2 / L ^ 2) * (1 - Real.sqrt (1 + 2 * L * u / M ^ 2)))
      (Set.Ici 0) := by
  let h : ℝ → ℝ := fun z ↦ M * Real.sqrt z + L * z / 2
  have hmono : StrictMonoOn h (Set.Ici 0) := fun x hx y _ hlt ↦ by
    dsimp [h]
    have h1 : M * Real.sqrt x < M * Real.sqrt y :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hlt) hM
    nlinarith
  intro u hu
  have hu_nn : 0 ≤ u := hu
  set s : ℝ := Real.sqrt (1 + 2 * L * u / M ^ 2)
  have hrad_ge : 1 ≤ 1 + 2 * L * u / M ^ 2 := by
    have : 0 ≤ 2 * L * u / M ^ 2 := by positivity
    linarith
  have hs_ge1 : 1 ≤ s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hrad_ge
  have hs_sq : s ^ 2 = 1 + 2 * L * u / M ^ 2 := Real.sq_sqrt (by linarith)
  set w : ℝ := (M / L) * (s - 1)
  have hw_nn : 0 ≤ w := mul_nonneg (by positivity) (by linarith)
  have hw_sq :
      w ^ 2 = (2 / L) * u + (2 * M ^ 2 / L ^ 2) * (1 - s) := by
    simp only [w]
    have h1 : ((M / L) * (s - 1)) ^ 2 = (M ^ 2 / L ^ 2) * (s ^ 2 - 2 * s + 1) := by ring
    rw [h1, hs_sq]
    field_simp [hM.ne', hL.ne']
    ring
  have hval : h (w ^ 2) = u := by
    dsimp [h]
    rw [Real.sqrt_sq hw_nn, hw_sq]
    simp only [w]
    field_simp [hM.ne', hL.ne']
    ring
  have hinv := relGrowthInv_apply_h hmono (sq_nonneg w)
  rw [hval] at hinv
  rw [hinv, hw_sq]

private lemma hasDerivWithinAt_sqrt_add_linear_inv {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {y : ℝ} (hy : 0 ≤ y) :
    HasDerivWithinAt (relGrowthInv (fun z ↦ M * Real.sqrt z + L * z / 2))
      ((2 / L) * (1 - 1 / Real.sqrt (1 + 2 * L * y / M ^ 2))) (Set.Ici 0) y := by
  have heq := relGrowthInv_sqrt_add_linear_eq hM hL
  set φ : ℝ → ℝ := fun u ↦
    (2 / L) * u + (2 * M ^ 2 / L ^ 2) * (1 - Real.sqrt (1 + 2 * L * u / M ^ 2))
  have hrad_pos : 0 < 1 + 2 * L * y / M ^ 2 := by positivity
  have hinner : HasDerivAt (fun u : ℝ ↦ 1 + 2 * L * u / M ^ 2) (2 * L / M ^ 2) y := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 2 * L * u / M ^ 2) (2 * L * 1 / M ^ 2) y :=
      ((hasDerivAt_id y).const_mul (2 * L)).div_const (M ^ 2)
    simpa [mul_one] using h1.const_add 1
  have hsqrt :
      HasDerivAt (fun u : ℝ ↦ Real.sqrt (1 + 2 * L * u / M ^ 2))
        (1 / (2 * Real.sqrt (1 + 2 * L * y / M ^ 2)) * (2 * L / M ^ 2)) y :=
    (Real.hasDerivAt_sqrt hrad_pos.ne').comp y hinner
  have hterm2 :
      HasDerivAt (fun u : ℝ ↦ (2 * M ^ 2 / L ^ 2) * (1 - Real.sqrt (1 + 2 * L * u / M ^ 2)))
        ((2 * M ^ 2 / L ^ 2) * (-(1 / (2 * Real.sqrt (1 + 2 * L * y / M ^ 2)) * (2 * L / M ^ 2))))
        y :=
    (hsqrt.const_sub 1).const_mul (2 * M ^ 2 / L ^ 2)
  have hterm1 : HasDerivAt (fun u : ℝ ↦ (2 / L) * u) (2 / L) y := by
    simpa using (hasDerivAt_id y).const_mul (2 / L)
  have hφ : HasDerivAt φ
      (2 / L + (2 * M ^ 2 / L ^ 2) *
        (-(1 / (2 * Real.sqrt (1 + 2 * L * y / M ^ 2)) * (2 * L / M ^ 2)))) y :=
    hterm1.add hterm2
  have hderiv_simp :
      2 / L + (2 * M ^ 2 / L ^ 2) *
          (-(1 / (2 * Real.sqrt (1 + 2 * L * y / M ^ 2)) * (2 * L / M ^ 2))) =
        (2 / L) * (1 - 1 / Real.sqrt (1 + 2 * L * y / M ^ 2)) := by
    have hs_pos : 0 < Real.sqrt (1 + 2 * L * y / M ^ 2) := Real.sqrt_pos.mpr hrad_pos
    field_simp [hM.ne', hL.ne', hs_pos.ne']
    ring
  rw [hderiv_simp] at hφ
  exact hφ.hasDerivWithinAt.congr heq (heq hy)

/-- Closed-form step weight for the mixed Lipschitz + quadratic growth profile
`h z = M * √z + L * z / 2` (`0 < M`, `0 < L`): for all `y ≥ 0`,
`relGrowthStepWeight h y = (2 / L) * (1 - 1 / √(1 + 2 L y / M ^ 2))`. -/
theorem relGrowthStepWeight_sqrt_add_linear {M L : ℝ} (hM : 0 < M) (hL : 0 < L)
    {y : ℝ} (hy : 0 ≤ y) :
    relGrowthStepWeight (fun z ↦ M * Real.sqrt z + L * z / 2) y =
      (2 / L) * (1 - 1 / Real.sqrt (1 + 2 * L * y / M ^ 2)) := by
  rw [relGrowthStepWeight_def,
    (hasDerivWithinAt_sqrt_add_linear_inv hM hL hy).derivWithin (uniqueDiffOn_Ici 0 _ hy)]

/-- Instantiation 3 of Theorem 3.3 (`rem:h_linear` 3): for `h z = M * √z + L * z / 2`
(`0 < M`, `0 < L`), Algorithm 4 achieves
`f(x_n) - f_⋆ ≤ M * d(x_0, 𝒳_⋆) / √(n + 1) + (L / 2) * d(x_0, 𝒳_⋆) ^ 2 / (n + 1)`. -/
theorem heavyBallRG_sqrt_add_linear {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {M L : ℝ} (hM : 0 < M) (hL : 0 < L) {f : H → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ f) (hf_cont : Continuous f)
    (hf_rg : IsRelUpperBounded (fun z ↦ M * Real.sqrt z + L * z / 2) f)
    {xStar : H} (hxStar : xStar ∈ minimizerSet f) {x g : ℕ → H} {n : ℕ}
    (htraj : IsHeavyBallRGTraj (fun z ↦ M * Real.sqrt z + L * z / 2) f (f xStar) x g n) :
    f (x n) - f xStar ≤
      M * Metric.infDist (x 0) (minimizerSet f) / Real.sqrt (n + 1 : ℝ) +
        (L / 2) * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 / (n + 1 : ℝ) := by
  let h : ℝ → ℝ := fun z ↦ M * Real.sqrt z + L * z / 2
  have h0 : h 0 = 0 := by simp [h]
  have hmono : StrictMonoOn h (Set.Ici 0) := fun x hx y _ hlt ↦ by
    dsimp [h]
    have h1 : M * Real.sqrt x < M * Real.sqrt y :=
      mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hx hlt) hM
    nlinarith
  have hcont : ContinuousOn h (Set.Ici 0) := (by fun_prop : Continuous h).continuousOn
  have hconc_lin : ConcaveOn ℝ (Set.Ici 0) (fun z : ℝ ↦ L * z / 2) := by
    refine ⟨convex_Ici 0, fun z₁ _ z₂ _ a b _ _ _ ↦ ?_⟩
    simp only [smul_eq_mul]
    linarith [show L * (a * z₁ + b * z₂) / 2 = a * (L * z₁ / 2) + b * (L * z₂ / 2) by ring]
  have hconc : ConcaveOn ℝ (Set.Ici 0) h := (concaveOn_sqrt_Ici.smul hM.le).add hconc_lin
  have hdiff : ∀ y ∈ h '' Set.Ici 0, DifferentiableWithinAt ℝ (relGrowthInv h) (Set.Ici 0) y := by
    rintro y ⟨z, hz, rfl⟩
    have hy : 0 ≤ h z := by dsimp [h]; have : 0 ≤ z := hz; positivity
    exact (hasDerivWithinAt_sqrt_add_linear_inv hM hL hy).differentiableWithinAt
  have hres := heavyBallRG_convergence h0 hmono hcont hconc hdiff hf_conv hf_cont hf_rg hxStar htraj
  dsimp only [h] at hres
  rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq Metric.infDist_nonneg, ← mul_div_assoc] at hres
  linarith [show L * ((Metric.infDist (x 0) (minimizerSet f)) ^ 2 / ((n : ℝ) + 1)) / 2 =
    L / 2 * (Metric.infDist (x 0) (minimizerSet f)) ^ 2 / ((n : ℝ) + 1) by ring]

end ConcreteInstantiations

end Papers.arxiv_2205_15033

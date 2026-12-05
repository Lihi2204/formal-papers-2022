module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Guarda, Sean Qian, "Statistical
   inference of travelers' route choice preferences with system-level data", arXiv:2204.10964
   (v1), https://arxiv.org/abs/2204.10964. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2204_10964.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Sharp Coordinate-Wise and One-Dimensional Repairs for LUE Optimization

This module proves the exact sharp regimes under which the five coordinate-wise optimization
propositions for exogenous Logit Utility Estimation (LUE) hold under standard Lean axioms:

1. Coordinate-wise pseudo-convexity for a single observed link (`pseudoconvex_of_single_obsLink`
   and `pseudoconvex_of_single_obsLink_of_partialDeriv_ne_zero`) and joint/coordinate-wise
   pseudo-convexity for a single attribute with zero measurement error
   (`pseudoconvex_1d_no_error`), together with 1D composition lemmas for monotone responses and
   strictly monotone diffeomorphisms.
2. Global optimality of stationary points under joint pseudo-convexity, along each coordinate
   slice under coordinate-wise pseudo-convexity, and globally in the single-attribute case.
3. Uniqueness of global minimizers under strict quasi-convexity, strict pseudo-convexity
   (`StrictlyPseudoconvexOn`), and 1D pseudo-convexity without flat intervals.
4. Strict descent direction of the negative gradient toward a global minimizer under joint
   pseudo-convexity and in the single-attribute coordinate-wise pseudo-convex case.
5. Existence of a coordinate-wise vanishing partial derivative under the slice-wise range
   condition, together with the single-attribute stationary-point corollary.
-/

public section

namespace Papers.arxiv_2204_10964

open scoped BigOperators Topology
open Finset Filter
open PaperLib

section SliceCalculusHelpers

/-- Evaluating the slice derivative of `coordSlice f θ d` at `t` agrees with the `d`-th partial
derivative of `f` at `Function.update θ d t`. -/
lemma deriv_coordSlice_eq_partialDeriv {D : Type*} [DecidableEq D]
    (f : (D → ℝ) → ℝ) (θ : D → ℝ) (d : D) (t : ℝ) :
    deriv (coordSlice f θ d) t = partialDeriv f (Function.update θ d t) d := by
  have heq : coordSlice f (Function.update θ d t) d = coordSlice f θ d := by
    funext s
    simp [coordSlice_apply, Function.update_idem]
  rw [partialDeriv_def, heq, Function.update_self]

private lemma deriv_nonneg_of_monotone {g : ℝ → ℝ} (hg : Monotone g) {x : ℝ}
    (hd : DifferentiableAt ℝ g x) : 0 ≤ deriv g x := by
  have ht := hd.hasDerivAt.tendsto_slope_zero_right
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  rw [smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr hpos.le) (sub_nonneg.mpr (hg (by linarith)))

private lemma deriv_nonpos_of_antitone {g : ℝ → ℝ} (hg : Antitone g) {x : ℝ}
    (hd : DifferentiableAt ℝ g x) : deriv g x ≤ 0 := by
  have ht := hd.hasDerivAt.tendsto_slope_zero_right
  refine le_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hpos : 0 < h := hh
  rw [smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos
    (inv_nonneg.mpr hpos.le) (sub_nonpos.mpr (hg (by linarith)))

private lemma continuous_sum_finset {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | @insert a s ha ih =>
    have heq : (fun t => ∑ i ∈ insert a s, f i t) = fun t => f a t + ∑ i ∈ s, f i t := by
      funext t; exact Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuous_pathProb_slice {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) (h : H) :
    Continuous (fun t : ℝ => M.pathProb (Function.update θ d t) h) := by
  have heq : (fun t : ℝ => M.pathProb (Function.update θ d t) h) =
      coordSlice (fun θ' => M.pathProb θ' h) θ d := by
    funext t; exact (coordSlice_apply (fun θ' => M.pathProb θ' h) θ d t).symm
  rw [heq]
  exact Differentiable.continuous fun t => (M.hasDerivAt_pathProb_slice θ d h t).differentiableAt

private lemma continuous_linkFlow_slice {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) (a : A) :
    Continuous (coordSlice (fun θ' => M.linkFlow θ' a) θ d) :=
  Differentiable.continuous fun t => (M.hasDerivAt_linkFlow_slice θ d a t).differentiableAt

private lemma continuous_deriv_linkFlow_slice {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D) (a : A) :
    Continuous (fun t : ℝ => deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) t) := by
  have heq : (fun t : ℝ => deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) t) =
      fun t : ℝ => ∑ h : H, M.delta a h * (M.demand (M.od h) *
        (M.pathProb (Function.update θ d t) h *
          ∑ j ∈ M.pathsOf (M.od h),
            M.pathProb (Function.update θ d t) j * (M.pathAttr h d - M.pathAttr j d))) := by
    funext t
    exact (M.hasDerivAt_linkFlow_slice θ d a t).deriv
  rw [heq]
  refine continuous_sum_finset Finset.univ _ fun h _ => ?_
  refine continuous_const.mul (continuous_const.mul ?_)
  refine (continuous_pathProb_slice M θ d h).mul ?_
  refine continuous_sum_finset (M.pathsOf (M.od h)) _ fun j _ => ?_
  exact (continuous_pathProb_slice M θ d j).mul continuous_const

private lemma monotone_or_antitone_of_continuous_deriv_ne_zero {g : ℝ → ℝ}
    (hcont : Continuous (deriv g)) (hne : ∀ x : ℝ, deriv g x ≠ 0) :
    Monotone g ∨ Antitone g := by
  rcases lt_or_gt_of_ne (hne 0) with hneg0 | hpos0
  · right
    have hall : ∀ x : ℝ, deriv g x < 0 := by
      intro x
      by_contra hge
      have hpos : 0 < deriv g x := lt_of_le_of_ne (not_lt.mp hge) (hne x).symm
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc h0x hcont.continuousOn ⟨hneg0.le, hpos.le⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' hx0 hcont.continuousOn ⟨hneg0.le, hpos.le⟩
        exact hne c hc
    exact (strictAnti_of_deriv_neg hall).antitone
  · left
    have hall : ∀ x : ℝ, 0 < deriv g x := by
      intro x
      by_contra hle
      have hneg : deriv g x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne x)
      rcases le_total 0 x with h0x | hx0
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc' h0x hcont.continuousOn ⟨hneg.le, hpos0.le⟩
        exact hne c hc
      · obtain ⟨c, _, hc⟩ := intermediate_value_Icc hx0 hcont.continuousOn ⟨hneg.le, hpos0.le⟩
        exact hne c hc
    exact (strictMono_of_deriv_pos hall).monotone

end SliceCalculusHelpers

section PseudoconvexityRepairs

/-- Any differentiable convex function on `ℝ` is pseudo-convex on `Set.univ`. -/
theorem pseudoconvexOn_of_convexOn_real {q : ℝ → ℝ} (hq : ConvexOn ℝ Set.univ q)
    (hdiff : Differentiable ℝ q) : Optimization.PseudoconvexOn Set.univ q := by
  rw [pseudoconvexOn_univ_real_iff]
  refine ⟨hdiff, fun x y hlt => ?_⟩
  let φ : ℝ → ℝ := fun t => q (x + t * (y - x))
  have hlin : HasDerivAt (fun t : ℝ => x + t * (y - x)) (y - x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (y - x)).const_add x
  have hφ : HasDerivAt φ (deriv q x * (y - x)) 0 := by
    have hq0 : HasDerivAt q (deriv q x) (x + 0 * (y - x)) := by
      simpa using (hdiff x).hasDerivAt
    exact hq0.comp 0 hlin
  have hle : deriv q x * (y - x) ≤ q y - q x := by
    refine le_of_tendsto hφ.tendsto_slope_zero_right ?_
    have hmem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hmem] with t ht
    rw [smul_eq_mul, zero_add]
    have hconv := hq.2 (Set.mem_univ x) (Set.mem_univ y)
      (by linarith [ht.2] : (0 : ℝ) ≤ 1 - t) ht.1.le (by ring)
    have hpt : (1 - t) • x + t • y = x + t * (y - x) := by
      simp only [smul_eq_mul]; ring
    have hφt : φ t ≤ (1 - t) * q x + t * q y := by
      rw [hpt] at hconv
      simpa [φ, smul_eq_mul] using hconv
    have hφ0 : φ 0 = q x := by simp [φ]
    rw [hφ0, inv_mul_le_iff₀ ht.1]
    linarith
  linarith

/-- Composing a 1D pseudo-convex function on `ℝ` with a differentiable function whose derivative
is everywhere strictly positive preserves `Optimization.PseudoconvexOn Set.univ`. -/
theorem pseudoconvexOn_comp_strictMono_deriv_pos {q g : ℝ → ℝ}
    (hq : Optimization.PseudoconvexOn Set.univ q) (hg : Differentiable ℝ g)
    (hpos : ∀ x : ℝ, 0 < deriv g x) :
    Optimization.PseudoconvexOn Set.univ (q ∘ g) := by
  rw [pseudoconvexOn_univ_real_iff] at hq ⊢
  rcases hq with ⟨hqdiff, hqpc⟩
  have hmono : StrictMono g := strictMono_of_deriv_pos hpos
  refine ⟨hqdiff.comp hg, fun x y hlt => ?_⟩
  have hcomp : HasDerivAt (q ∘ g) (deriv q (g x) * deriv g x) x :=
    (hqdiff (g x)).hasDerivAt.comp x (hg x).hasDerivAt
  rw [hcomp.deriv]
  have hqneg : deriv q (g x) * (g y - g x) < 0 := hqpc (g x) (g y) hlt
  have hgx_pos : 0 < deriv g x := hpos x
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · have hgy : g y < g x := hmono hyx
    have hqpos : 0 < deriv q (g x) := by nlinarith
    have hprod : 0 < deriv q (g x) * deriv g x := mul_pos hqpos hgx_pos
    nlinarith
  · exact absurd hlt (lt_irrefl _)
  · have hgy : g x < g y := hmono hxy
    have hqneg' : deriv q (g x) < 0 := by nlinarith
    have hprod : deriv q (g x) * deriv g x < 0 := mul_neg_of_neg_of_pos hqneg' hgx_pos
    nlinarith

/-- One-dimensional squared-residual pseudo-convexity: for any differentiable monotone or antitone
function `g : ℝ → ℝ` whose derivative does not vanish away from `g x = c`, the squared error
`x ↦ (g x - c) ^ 2` is pseudo-convex on `ℝ`. -/
theorem pseudoconvexOn_sq_sub_of_monotone {g : ℝ → ℝ} {c : ℝ}
    (hg : Differentiable ℝ g) (hmono : Monotone g ∨ Antitone g)
    (hderiv : ∀ x : ℝ, g x ≠ c → deriv g x ≠ 0) :
    Optimization.PseudoconvexOn Set.univ (fun x => (g x - c) ^ 2) := by
  rw [pseudoconvexOn_univ_real_iff_ge]
  refine ⟨(hg.sub_const c).pow 2, fun x y hge => ?_⟩
  have hd : HasDerivAt (fun t => (g t - c) ^ 2) (2 * (g x - c) * deriv g x) x := by
    have h1 := ((hg x).hasDerivAt.sub_const c).pow 2
    refine h1.congr_deriv ?_
    ring
  rw [hd.deriv] at hge
  by_cases hxc : g x = c
  · rw [hxc, sub_self, zero_pow two_ne_zero]
    exact sq_nonneg _
  · have hne : deriv g x ≠ 0 := hderiv x hxc
    rcases hmono with hinc | hdec
    · have hpos : 0 < deriv g x :=
        lt_of_le_of_ne (deriv_nonneg_of_monotone hinc (hg x)) hne.symm
      have hprod : 0 ≤ (g x - c) * (y - x) := by nlinarith
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hyx : y ≤ x := by nlinarith
        have hgy : g y ≤ g x := hinc hyx
        nlinarith
      · have hxy : x ≤ y := by nlinarith
        have hgy : g x ≤ g y := hinc hxy
        nlinarith
    · have hneg : deriv g x < 0 :=
        lt_of_le_of_ne (deriv_nonpos_of_antitone hdec (hg x)) hne
      have hprod : (g x - c) * (y - x) ≤ 0 := by nlinarith
      rcases lt_or_gt_of_ne hxc with hlt | hgt
      · have hxy : x ≤ y := by nlinarith
        have hgy : g y ≤ g x := hdec hxy
        nlinarith
      · have hyx : y ≤ x := by nlinarith
        have hgy : g x ≤ g y := hdec hyx
        nlinarith

/-- Sharp single-observed-link repair of `prop:pseudoconvexity-uncongested-network`: if
`M.obsLinks = {a}`, every coordinate slice of `x_a` is monotonic, and its `d`-th partial
derivative is nonzero whenever `x_a(θ) ≠ x̄_a`, then `M.lueObjective` is coordinate-wise
pseudo-convex. -/
theorem pseudoconvex_of_single_obsLink {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) {a : A} (hobs : M.obsLinks = {a})
    (hmono : CoordinateWiseMonotone (fun θ => M.linkFlow θ a))
    (hderiv : ∀ (θ : D → ℝ) (d : D), M.linkFlow θ a ≠ M.obsCount a →
      partialDeriv (fun θ' => M.linkFlow θ' a) θ d ≠ 0) :
    CoordinateWisePseudoconvex M.lueObjective := by
  rw [coordinateWisePseudoconvex_iff_pseudoconvexOn]
  intro θ d
  have hslice : coordSlice M.lueObjective θ d =
      fun t => (coordSlice (fun θ' => M.linkFlow θ' a) θ d t - M.obsCount a) ^ 2 := by
    funext t
    simp [coordSlice_apply, ExogenousLUE.lueObjective_def, hobs]
  rw [hslice]
  refine pseudoconvexOn_sq_sub_of_monotone ?_ (coordinateWiseMonotone_iff.mp hmono θ d) ?_
  · exact fun t => (M.hasDerivAt_linkFlow_slice θ d a t).differentiableAt
  · intro t hne
    rw [coordSlice_apply] at hne
    rw [deriv_coordSlice_eq_partialDeriv]
    exact hderiv (Function.update θ d t) d hne

/-- Nonvanishing partial-derivative corollary of `pseudoconvex_of_single_obsLink`: when
`M.obsLinks = {a}` and `partialDeriv (fun θ' => M.linkFlow θ' a) θ d ≠ 0` everywhere, every
coordinate slice is automatically strictly monotonic, so `M.lueObjective` is coordinate-wise
pseudo-convex. -/
theorem pseudoconvex_of_single_obsLink_of_partialDeriv_ne_zero {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) {a : A} (hobs : M.obsLinks = {a})
    (hderiv : ∀ (θ : D → ℝ) (d : D), partialDeriv (fun θ' => M.linkFlow θ' a) θ d ≠ 0) :
    CoordinateWisePseudoconvex M.lueObjective := by
  refine pseudoconvex_of_single_obsLink M hobs ?_ (fun θ d _ => hderiv θ d)
  rw [coordinateWiseMonotone_iff]
  intro θ d
  refine monotone_or_antitone_of_continuous_deriv_ne_zero
    (continuous_deriv_linkFlow_slice M θ d a) fun t => ?_
  rw [deriv_coordSlice_eq_partialDeriv]
  exact hderiv (Function.update θ d t) d

/-- Sharp single-attribute zero-error repair of `prop:pseudoconvexity-uncongested-network`:
when `[Unique D]`, there exists a zero-residual parameter `θStar`, every observed link flow is
monotone or antitone, and at every point with strictly positive objective at least one observed
link has both nonzero residual and nonzero derivative, `M.lueObjective` is jointly pseudo-convex
on `D → ℝ`. -/
theorem pseudoconvex_1d_no_error {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]
    (M : ExogenousLUE A W H D)
    (hzero : ∃ θStar : D → ℝ, ∀ a ∈ M.obsLinks, M.linkFlow θStar a = M.obsCount a)
    (hmono : ∀ a ∈ M.obsLinks,
      Monotone (fun t : ℝ => M.linkFlow (fun _ => t) a) ∨
        Antitone (fun t : ℝ => M.linkFlow (fun _ => t) a))
    (hactive : ∀ θ : D → ℝ, 0 < M.lueObjective θ →
      ∃ a ∈ M.obsLinks, M.linkFlow θ a ≠ M.obsCount a ∧
        partialDeriv (fun θ' => M.linkFlow θ' a) θ default ≠ 0) :
    Optimization.PseudoconvexOn Set.univ M.lueObjective := by
  rw [← coordinateWisePseudoconvex_iff_pseudoconvexOn_of_unique, coordinateWisePseudoconvex_iff]
  rcases hzero with ⟨θStar, hθStar⟩
  set d0 : D := default
  set tStar : ℝ := θStar d0
  have hconst_eq : ∀ (θ : D → ℝ) (d : D) (t : ℝ), Function.update θ d t = fun _ => t := by
    intro θ d t
    ext j
    rw [Unique.eq_default j, Unique.eq_default d, Function.update_self]
  have hθStar_eq : θStar = fun _ => tStar := by
    ext j
    rw [Unique.eq_default j]
  have hflow_star : ∀ a ∈ M.obsLinks, M.linkFlow (fun _ => tStar) a = M.obsCount a := by
    intro a ha
    rw [← hθStar_eq]
    exact hθStar a ha
  intro θ d
  have hd_eq : d = d0 := Unique.eq_default d
  subst hd_eq
  have hdiff : Differentiable ℝ (coordSlice M.lueObjective θ d0) :=
    fun t => (M.hasDerivAt_lueObjective_slice θ d0 t).differentiableAt
  refine ⟨hdiff, fun t₁ t₂ hlt => ?_⟩
  have hpos_obj : 0 < M.lueObjective (fun _ => t₁) := by
    have h1 : coordSlice M.lueObjective θ d0 t₁ = M.lueObjective (fun _ => t₁) := by
      simp [coordSlice_apply, hconst_eq]
    have h2 : 0 ≤ coordSlice M.lueObjective θ d0 t₂ := by
      rw [coordSlice_apply]
      exact M.lueObjective_nonneg _
    linarith
  have hderiv_obj : deriv (coordSlice M.lueObjective θ d0) t₁ =
      2 * ∑ a ∈ M.obsLinks,
        (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 := by
    have hd := M.hasDerivAt_lueObjective_slice θ d0 t₁
    simpa [hconst_eq] using hd.deriv
  have hterm_ge : ∀ a ∈ M.obsLinks, tStar ≤ t₁ →
      0 ≤ (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
        partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 := by
    intro a ha ht
    have hslice_eq : coordSlice (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 =
        fun s => M.linkFlow (fun _ => s) a := by
      funext s; simp [coordSlice_apply, hconst_eq]
    have hdiff_a : DifferentiableAt ℝ (fun s => M.linkFlow (fun _ => s) a) t₁ := by
      rw [← hslice_eq]
      exact (M.hasDerivAt_linkFlow_slice (fun _ => t₁) d0 a t₁).differentiableAt
    have hpd : partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 =
        deriv (fun s => M.linkFlow (fun _ => s) a) t₁ := by
      rw [partialDeriv_def, hslice_eq]
    rw [hpd, ← hflow_star a ha]
    rcases hmono a ha with hinc | hdec
    · exact mul_nonneg (sub_nonneg.mpr (hinc ht)) (deriv_nonneg_of_monotone hinc hdiff_a)
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (hdec ht)) (deriv_nonpos_of_antitone hdec hdiff_a)
  have hterm_le : ∀ a ∈ M.obsLinks, t₁ ≤ tStar →
      (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
        partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 ≤ 0 := by
    intro a ha ht
    have hslice_eq : coordSlice (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 =
        fun s => M.linkFlow (fun _ => s) a := by
      funext s; simp [coordSlice_apply, hconst_eq]
    have hdiff_a : DifferentiableAt ℝ (fun s => M.linkFlow (fun _ => s) a) t₁ := by
      rw [← hslice_eq]
      exact (M.hasDerivAt_linkFlow_slice (fun _ => t₁) d0 a t₁).differentiableAt
    have hpd : partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 =
        deriv (fun s => M.linkFlow (fun _ => s) a) t₁ := by
      rw [partialDeriv_def, hslice_eq]
    rw [hpd, ← hflow_star a ha]
    rcases hmono a ha with hinc | hdec
    · exact mul_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hinc ht)) (deriv_nonneg_of_monotone hinc hdiff_a)
    · exact mul_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (hdec ht)) (deriv_nonpos_of_antitone hdec hdiff_a)
  rcases hactive (fun _ => t₁) hpos_obj with ⟨a0, ha0, hres0, hpd0⟩
  rcases lt_trichotomy t₁ tStar with hlt_star | rfl | hgt_star
  · have hlt_t2 : t₁ < t₂ := by
      by_contra hle_t2
      have ht21 : t₂ ≤ t₁ := not_lt.mp hle_t2
      have hobj_le : M.lueObjective (fun _ => t₁) ≤ M.lueObjective (fun _ => t₂) := by
        simp only [ExogenousLUE.lueObjective_def]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← hflow_star a ha]
        rcases hmono a ha with hinc | hdec
        · have h1 := hinc ht21
          have h2 := hinc hlt_star.le
          nlinarith
        · have h1 := hdec ht21
          have h2 := hdec hlt_star.le
          nlinarith
      have h1 : coordSlice M.lueObjective θ d0 t₁ = M.lueObjective (fun _ => t₁) := by
        simp [coordSlice_apply, hconst_eq]
      have h2 : coordSlice M.lueObjective θ d0 t₂ = M.lueObjective (fun _ => t₂) := by
        simp [coordSlice_apply, hconst_eq]
      linarith
    have hterm0_neg :
        (M.linkFlow (fun _ => t₁) a0 - M.obsCount a0) *
          partialDeriv (fun θ' => M.linkFlow θ' a0) (fun _ => t₁) d0 < 0 :=
      lt_of_le_of_ne (hterm_le a0 ha0 hlt_star.le)
        (mul_ne_zero (sub_ne_zero.mpr hres0) hpd0)
    have hsum_neg :
        ∑ a ∈ M.obsLinks,
          (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
            partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 < 0 := by
      have hsplit := Finset.add_sum_erase M.obsLinks
        (fun a => (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0) ha0
      have hrest :
          ∑ a ∈ M.obsLinks.erase a0,
            (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
              partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 ≤ 0 :=
        Finset.sum_nonpos fun a ha => hterm_le a (Finset.mem_of_mem_erase ha) hlt_star.le
      linarith
    rw [hderiv_obj]
    nlinarith
  · have hzero_obj : M.lueObjective (fun _ => tStar) = 0 := by
      simp only [ExogenousLUE.lueObjective_def]
      exact Finset.sum_eq_zero fun a ha => by rw [hflow_star a ha, sub_self, zero_pow two_ne_zero]
    linarith
  · have hgt_t2 : t₂ < t₁ := by
      by_contra hle_t2
      have ht12 : t₁ ≤ t₂ := not_lt.mp hle_t2
      have hobj_le : M.lueObjective (fun _ => t₁) ≤ M.lueObjective (fun _ => t₂) := by
        simp only [ExogenousLUE.lueObjective_def]
        refine Finset.sum_le_sum fun a ha => ?_
        rw [← hflow_star a ha]
        rcases hmono a ha with hinc | hdec
        · have h1 := hinc hgt_star.le
          have h2 := hinc ht12
          nlinarith
        · have h1 := hdec hgt_star.le
          have h2 := hdec ht12
          nlinarith
      have h1 : coordSlice M.lueObjective θ d0 t₁ = M.lueObjective (fun _ => t₁) := by
        simp [coordSlice_apply, hconst_eq]
      have h2 : coordSlice M.lueObjective θ d0 t₂ = M.lueObjective (fun _ => t₂) := by
        simp [coordSlice_apply, hconst_eq]
      linarith
    have hterm0_pos :
        0 < (M.linkFlow (fun _ => t₁) a0 - M.obsCount a0) *
          partialDeriv (fun θ' => M.linkFlow θ' a0) (fun _ => t₁) d0 :=
      lt_of_le_of_ne (hterm_ge a0 ha0 hgt_star.le)
        (mul_ne_zero (sub_ne_zero.mpr hres0) hpd0).symm
    have hsum_pos :
        0 < ∑ a ∈ M.obsLinks,
          (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
            partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 := by
      have hsplit := Finset.add_sum_erase M.obsLinks
        (fun a => (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
          partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0) ha0
      have hrest :
          0 ≤ ∑ a ∈ M.obsLinks.erase a0,
            (M.linkFlow (fun _ => t₁) a - M.obsCount a) *
              partialDeriv (fun θ' => M.linkFlow θ' a) (fun _ => t₁) d0 :=
        Finset.sum_nonneg fun a ha => hterm_ge a (Finset.mem_of_mem_erase ha) hgt_star.le
      linarith
    rw [hderiv_obj]
    nlinarith

/-- Coordinate-wise pseudo-convexity corollary of `pseudoconvex_1d_no_error`. -/
theorem coordinateWisePseudoconvex_1d_no_error {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]
    (M : ExogenousLUE A W H D)
    (hzero : ∃ θStar : D → ℝ, ∀ a ∈ M.obsLinks, M.linkFlow θStar a = M.obsCount a)
    (hmono : ∀ a ∈ M.obsLinks,
      Monotone (fun t : ℝ => M.linkFlow (fun _ => t) a) ∨
        Antitone (fun t : ℝ => M.linkFlow (fun _ => t) a))
    (hactive : ∀ θ : D → ℝ, 0 < M.lueObjective θ →
      ∃ a ∈ M.obsLinks, M.linkFlow θ a ≠ M.obsCount a ∧
        partialDeriv (fun θ' => M.linkFlow θ' a) θ default ≠ 0) :
    CoordinateWisePseudoconvex M.lueObjective :=
  pseudoconvexOn_imp_coordinateWise (pseudoconvex_1d_no_error M hzero hmono hactive)

end PseudoconvexityRepairs

section GlobalOptimalityRepairs

/-- Sharp joint-pseudo-convexity repair of
`prop:global-optimality-pseudo-convexity-uncongested-network`: if `f` is jointly pseudo-convex
on `Set.univ` and `fderiv ℝ f θStar = 0`, then `θStar` is a global minimizer of `f`. -/
theorem isMinOn_of_pseudoconvexOn_of_fderiv_eq_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {θStar : E}
    (hf : Optimization.PseudoconvexOn Set.univ f) (h0 : fderiv ℝ f θStar = 0) :
    IsMinOn f Set.univ θStar := by
  intro y _
  by_contra hlt
  have hneg := hf.fderiv_apply_neg_of_lt (Set.mem_univ θStar) (Set.mem_univ y) (lt_of_not_ge hlt)
  rw [h0, zero_apply] at hneg
  exact lt_irrefl 0 hneg

/-- Partial coordinate-wise optimality for general `D`: if `f` is coordinate-wise pseudo-convex
and `partialDeriv f θStar d = 0`, then `θStar d` globally minimizes the `d`-th coordinate slice. -/
theorem isMinOn_coordSlice_of_coordinateWisePseudoconvex_of_partialDeriv_eq_zero
    {D : Type*} [DecidableEq D] {f : (D → ℝ) → ℝ} {θStar : D → ℝ} {d : D}
    (hf : CoordinateWisePseudoconvex f) (h0 : partialDeriv f θStar d = 0) :
    IsMinOn (coordSlice f θStar d) Set.univ (θStar d) := by
  intro t _
  have hpc := (pseudoconvexOn_univ_real_iff_ge.mp
    (coordinateWisePseudoconvex_iff_pseudoconvexOn.mp hf θStar d)).2
  apply hpc (θStar d) t
  rw [← partialDeriv_def, h0, zero_mul]

/-- Sharp single-attribute repair of
`prop:global-optimality-pseudo-convexity-uncongested-network` via the Fréchet derivative: for
`[Unique D]`, coordinate-wise pseudo-convexity and `fderiv ℝ f θStar = 0` imply global
optimality. -/
theorem isMinOn_of_coordinateWisePseudoconvex_unique {D : Type*} [Unique D] [DecidableEq D]
    {f : (D → ℝ) → ℝ} {θStar : D → ℝ}
    (hf : CoordinateWisePseudoconvex f) (h0 : fderiv ℝ f θStar = 0) :
    IsMinOn f Set.univ θStar :=
  isMinOn_of_pseudoconvexOn_of_fderiv_eq_zero
    (coordinateWisePseudoconvex_iff_pseudoconvexOn_of_unique.mp hf) h0

/-- Sharp single-attribute repair of
`prop:global-optimality-pseudo-convexity-uncongested-network` via the single partial derivative:
for `[Unique D]`, coordinate-wise pseudo-convexity and `partialDeriv f θStar default = 0` imply
global optimality. -/
theorem isMinOn_of_coordinateWisePseudoconvex_unique_of_partialDeriv {D : Type*}
    [Unique D] [DecidableEq D] {f : (D → ℝ) → ℝ} {θStar : D → ℝ}
    (hf : CoordinateWisePseudoconvex f) (h0 : partialDeriv f θStar default = 0) :
    IsMinOn f Set.univ θStar := by
  intro θ _
  have hslice := isMinOn_coordSlice_of_coordinateWisePseudoconvex_of_partialDeriv_eq_zero hf h0
    (Set.mem_univ (θ default))
  have heq : Function.update θStar default (θ default) = θ := by
    ext j
    rw [Unique.eq_default j, Function.update_self]
  simpa [coordSlice_self, coordSlice_apply, heq] using hslice

end GlobalOptimalityRepairs

section UniquenessRepairs

/-- Sharp strict-quasi-convexity repair of `prop:uniqueness-uncongested-network`: any function
that is strictly quasi-convex on `Set.univ` has at most one global minimizer. -/
theorem unique_global_min_of_strictlyQuasiconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {θ₁ θ₂ : E}
    (hf : Optimization.StrictlyQuasiconvexOn Set.univ f)
    (h1 : IsMinOn f Set.univ θ₁) (h2 : IsMinOn f Set.univ θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hsqc := hf.strictlyQuasiconvexAt (Set.mem_univ θ₁)
  rw [Optimization.strictlyQuasiconvexAt_def] at hsqc
  have hlt := hsqc (Set.mem_univ θ₂) (Ne.symm hne)
    (⟨by norm_num, by norm_num⟩ : (1 / 2 : ℝ) ∈ Set.Ioo 0 1)
  have heq : f θ₁ = f θ₂ := le_antisymm (h1 (Set.mem_univ θ₂)) (h2 (Set.mem_univ θ₁))
  have hle : f θ₁ ≤ f (θ₁ + (1 / 2 : ℝ) • (θ₂ - θ₁)) := h1 (Set.mem_univ _)
  rw [heq, max_self] at hlt
  linarith

/-- Strict pseudo-convexity on a set `X` in a real normed space `E`: `f` is differentiable on
`X` and for all distinct `x, y ∈ X`, `f y ≤ f x` implies `fderiv ℝ f x (y - x) < 0`. -/
def StrictlyPseudoconvexOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (f : E → ℝ) : Prop :=
  DifferentiableOn ℝ f X ∧
    ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → x ≠ y → f y ≤ f x → fderiv ℝ f x (y - x) < 0

lemma strictlyPseudoconvexOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Set E) (f : E → ℝ) :
    StrictlyPseudoconvexOn X f =
      (DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → x ≠ y → f y ≤ f x → fderiv ℝ f x (y - x) < 0) := by
  rfl

lemma strictlyPseudoconvexOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {f : E → ℝ} :
    StrictlyPseudoconvexOn X f ↔
      DifferentiableOn ℝ f X ∧
        ∀ ⦃x : E⦄, x ∈ X → ∀ ⦃y : E⦄, y ∈ X → x ≠ y → f y ≤ f x → fderiv ℝ f x (y - x) < 0 := by
  rfl

/-- Every strictly pseudo-convex function is pseudo-convex. -/
theorem StrictlyPseudoconvexOn.pseudoconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E} {f : E → ℝ}
    (hf : StrictlyPseudoconvexOn X f) : Optimization.PseudoconvexOn X f := by
  rw [strictlyPseudoconvexOn_iff] at hf
  rw [Optimization.pseudoconvexOn_def]
  refine ⟨hf.1, fun x hx y hy hlt => ?_⟩
  have hne : x ≠ y := by
    rintro rfl
    exact lt_irrefl _ hlt
  exact hf.2 hx hy hne hlt.le

/-- Sharp strict-pseudo-convexity repair of `prop:uniqueness-uncongested-network`: a strictly
pseudo-convex function on `Set.univ` has at most one global minimizer. -/
theorem StrictlyPseudoconvexOn.unique_global_min {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {θ₁ θ₂ : E}
    (hf : StrictlyPseudoconvexOn Set.univ f)
    (h1 : IsMinOn f Set.univ θ₁) (h2 : IsMinOn f Set.univ θ₂) :
    θ₁ = θ₂ := by
  by_contra hne
  have hlocal : IsLocalMin f θ₁ := h1.isLocalMin Filter.univ_mem
  have hf0 : fderiv ℝ f θ₁ = 0 := hlocal.fderiv_eq_zero
  have hneg := (strictlyPseudoconvexOn_iff.mp hf).2 (Set.mem_univ θ₁) (Set.mem_univ θ₂) hne
    (h2 (Set.mem_univ θ₁))
  rw [hf0, zero_apply] at hneg
  exact lt_irrefl 0 hneg

/-- Sharp 1D non-flatness repair of `prop:uniqueness-uncongested-network`: if `g : ℝ → ℝ` is
pseudo-convex on `ℝ` and is not constant on any nondegenerate closed interval `[a, b]` (`a < b`),
then any global minimizer of `g` is unique. -/
theorem unique_global_min_1d_of_pseudoconvexOn_not_const_Icc {g : ℝ → ℝ} {x₁ x₂ : ℝ}
    (hg : Optimization.PseudoconvexOn Set.univ g)
    (hnonflat : ∀ a b : ℝ, a < b → ∃ x ∈ Set.Icc a b, g x ≠ g a)
    (h1 : IsMinOn g Set.univ x₁) (h2 : IsMinOn g Set.univ x₂) :
    x₁ = x₂ := by
  have haux : ∀ a b : ℝ, a < b → IsMinOn g Set.univ a → IsMinOn g Set.univ b → False := by
    intro a b hab ha hb
    have hab_eq : g a = g b := le_antisymm (ha (Set.mem_univ b)) (hb (Set.mem_univ a))
    rcases hnonflat a b hab with ⟨x, hxIcc, hxne⟩
    have hax : g a < g x := lt_of_le_of_ne (ha (Set.mem_univ x)) hxne.symm
    have hbx : g b < g x := by rwa [← hab_eq]
    have hne_a : x ≠ a := by
      rintro rfl; exact hxne rfl
    have hne_b : x ≠ b := by
      rintro rfl; exact hxne hab_eq.symm
    have hax_lt : a < x := lt_of_le_of_ne hxIcc.1 hne_a.symm
    have hxb_lt : x < b := lt_of_le_of_ne hxIcc.2 hne_b
    have hpc := (pseudoconvexOn_univ_real_iff.mp hg).2
    have h1' := hpc x a hax
    have h2' := hpc x b hbx
    have hpos : 0 < deriv g x := by nlinarith
    have hneg : deriv g x < 0 := by nlinarith
    linarith
  rcases lt_trichotomy x₁ x₂ with hlt | heq | hgt
  · exact (haux x₁ x₂ hlt h1 h2).elim
  · exact heq
  · exact (haux x₂ x₁ hgt h2 h1).elim

end UniquenessRepairs

section GradientDirectionRepairs

/-- Sharp joint-pseudo-convexity descent-direction lemma: if `f` is jointly pseudo-convex on
`Set.univ` and `f θStar < f θBar`, then the negative Fréchet derivative at `θBar` has strictly
positive pairing with `θStar - θBar`. -/
theorem neg_fderiv_pos_of_pseudoconvexOn_of_lt {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {θStar θBar : E}
    (hf : Optimization.PseudoconvexOn Set.univ f) (hlt : f θStar < f θBar) :
    0 < -(fderiv ℝ f θBar (θStar - θBar)) := by
  have hneg := hf.fderiv_apply_neg_of_lt (Set.mem_univ θBar) (Set.mem_univ θStar) hlt
  linarith

/-- Sharp joint-pseudo-convexity repair of `prop:gradients-direction-small-uncongested-network`:
if `f` is jointly pseudo-convex on `Set.univ`, `θStar` is a global minimizer, and `θBar` is not a
global minimizer, then `0 < -(fderiv ℝ f θBar (θStar - θBar))`. -/
theorem neg_fderiv_pos_toward_global_min_of_pseudoconvexOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → ℝ} {θStar θBar : E}
    (hf : Optimization.PseudoconvexOn Set.univ f)
    (hmin : IsMinOn f Set.univ θStar) (hnotmin : ¬ IsMinOn f Set.univ θBar) :
    0 < -(fderiv ℝ f θBar (θStar - θBar)) := by
  have hlt : f θStar < f θBar := by
    by_contra hge
    apply hnotmin
    intro y hy
    exact le_trans (le_of_not_gt hge) (hmin hy)
  exact neg_fderiv_pos_of_pseudoconvexOn_of_lt hf hlt

/-- Coordinate-sum form of `neg_fderiv_pos_toward_global_min_of_pseudoconvexOn` on `D → ℝ`:
`0 < ∑ d, (-partialDeriv f θBar d) * (θStar d - θBar d)`. -/
theorem sum_neg_partialDeriv_mul_sub_pos_toward_global_min {D : Type*}
    [Fintype D] [DecidableEq D] {f : (D → ℝ) → ℝ} {θStar θBar : D → ℝ}
    (hf : Optimization.PseudoconvexOn Set.univ f)
    (hmin : IsMinOn f Set.univ θStar) (hnotmin : ¬ IsMinOn f Set.univ θBar) :
    0 < ∑ d : D, (-partialDeriv f θBar d) * (θStar d - θBar d) := by
  have hpos := neg_fderiv_pos_toward_global_min_of_pseudoconvexOn hf hmin hnotmin
  have hdiff : DifferentiableAt ℝ f θBar :=
    (differentiableOn_univ.mp hf.differentiableOn) θBar
  rw [fderiv_apply_eq_sum_partialDeriv hdiff] at hpos
  have heq : -(∑ d : D, partialDeriv f θBar d * (θStar - θBar) d) =
      ∑ d : D, (-partialDeriv f θBar d) * (θStar d - θBar d) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d _ => ?_
    simp only [Pi.sub_apply]
    ring
  rwa [heq] at hpos

/-- Sharp single-attribute repair of `prop:gradients-direction-small-uncongested-network`:
for `[Unique D]`, if `f` is coordinate-wise pseudo-convex, `θStar` is a global minimizer, and
`θBar` is not a global minimizer, then the derivative has the strict descent sign toward `θStar`:
`partialDeriv f θBar default * (θStar default - θBar default) < 0`, so moving in the negative
gradient direction moves strictly toward `θStar`. -/
theorem neg_deriv_direction_1d_of_coordinateWisePseudoconvex {D : Type*}
    [Unique D] [DecidableEq D] {f : (D → ℝ) → ℝ} {θStar θBar : D → ℝ}
    (hf : CoordinateWisePseudoconvex f)
    (hmin : IsMinOn f Set.univ θStar) (hnotmin : ¬ IsMinOn f Set.univ θBar) :
    partialDeriv f θBar default * (θStar default - θBar default) < 0 ∧
      (θBar default < θStar default → partialDeriv f θBar default < 0) ∧
      (θStar default < θBar default → 0 < partialDeriv f θBar default) := by
  have hpc := coordinateWisePseudoconvex_iff_pseudoconvexOn_of_unique.mp hf
  have hsum := sum_neg_partialDeriv_mul_sub_pos_toward_global_min hpc hmin hnotmin
  rw [Fintype.sum_unique] at hsum
  have hprod : partialDeriv f θBar default * (θStar default - θBar default) < 0 := by linarith
  refine ⟨hprod, fun hlt => ?_, fun hgt => ?_⟩
  · nlinarith
  · nlinarith

end GradientDirectionRepairs

section ExistenceVanishingGradientRepairs

/-- Sharp slice-wise range repair of
`prop:existence-local-optima-uncongested-network-with-error`: along any fixed coordinate slice
`(θ, d)`, if `M.obsLinks` is nonempty and every observed link flow is monotonic along the slice
and attains its observed traffic count on that slice, then the `d`-th partial derivative of
`M.lueObjective` vanishes at some point on the slice. -/
theorem exists_partialDeriv_eq_zero_of_slice_range {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Fintype D] [DecidableEq D]
    (M : ExogenousLUE A W H D) (θ : D → ℝ) (d : D)
    (hobs : M.obsLinks.Nonempty)
    (hmono : ∀ a ∈ M.obsLinks,
      Monotone (coordSlice (fun θ' => M.linkFlow θ' a) θ d) ∨
        Antitone (coordSlice (fun θ' => M.linkFlow θ' a) θ d))
    (hrange : ∀ a ∈ M.obsLinks,
      M.obsCount a ∈ Set.range (coordSlice (fun θ' => M.linkFlow θ' a) θ d)) :
    ∃ tStar : ℝ, partialDeriv M.lueObjective (Function.update θ d tStar) d = 0 := by
  classical
  let witness : A → ℝ := fun a =>
    if ha : a ∈ M.obsLinks then Classical.choose (hrange a ha) else 0
  have hwitness : ∀ a ∈ M.obsLinks,
      coordSlice (fun θ' => M.linkFlow θ' a) θ d (witness a) = M.obsCount a := by
    intro a ha
    simp only [witness]
    split_ifs
    exact Classical.choose_spec (hrange a ha)
  obtain ⟨aMin, haMin, hMin⟩ := M.obsLinks.exists_min_image witness hobs
  obtain ⟨aMax, haMax, hMax⟩ := M.obsLinks.exists_max_image witness hobs
  set tMin : ℝ := witness aMin
  set tMax : ℝ := witness aMax
  have htMin_le_tMax : tMin ≤ tMax := hMin aMax haMax
  let F : ℝ → ℝ := fun t => deriv (coordSlice M.lueObjective θ d) t
  have hF_eq : ∀ t : ℝ, F t =
      2 * ∑ a ∈ M.obsLinks,
        (coordSlice (fun θ' => M.linkFlow θ' a) θ d t - M.obsCount a) *
          deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) t := by
    intro t
    have hd := M.hasDerivAt_lueObjective_slice θ d t
    rw [show F t = deriv (coordSlice M.lueObjective θ d) t from rfl, hd.deriv]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← deriv_coordSlice_eq_partialDeriv, coordSlice_apply]
  have hF_cont : Continuous F := by
    have hfun : F = fun t : ℝ =>
        2 * ∑ a ∈ M.obsLinks,
          (coordSlice (fun θ' => M.linkFlow θ' a) θ d t - M.obsCount a) *
            deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) t := funext hF_eq
    rw [hfun]
    refine continuous_const.mul (continuous_sum_finset M.obsLinks _ fun a _ => ?_)
    exact ((continuous_linkFlow_slice M θ d a).sub continuous_const).mul
      (continuous_deriv_linkFlow_slice M θ d a)
  have hF_min_nonpos : F tMin ≤ 0 := by
    rw [hF_eq tMin]
    have hsum : ∑ a ∈ M.obsLinks,
        (coordSlice (fun θ' => M.linkFlow θ' a) θ d tMin - M.obsCount a) *
          deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) tMin ≤ 0 := by
      refine Finset.sum_nonpos fun a ha => ?_
      rw [← hwitness a ha]
      have hdiff_a : DifferentiableAt ℝ (coordSlice (fun θ' => M.linkFlow θ' a) θ d) tMin :=
        (M.hasDerivAt_linkFlow_slice θ d a tMin).differentiableAt
      have hle : tMin ≤ witness a := hMin a ha
      rcases hmono a ha with hinc | hdec
      · exact mul_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hinc hle)) (deriv_nonneg_of_monotone hinc hdiff_a)
      · exact mul_nonpos_of_nonneg_of_nonpos
          (sub_nonneg.mpr (hdec hle)) (deriv_nonpos_of_antitone hdec hdiff_a)
    linarith
  have hF_max_nonneg : 0 ≤ F tMax := by
    rw [hF_eq tMax]
    have hsum : 0 ≤ ∑ a ∈ M.obsLinks,
        (coordSlice (fun θ' => M.linkFlow θ' a) θ d tMax - M.obsCount a) *
          deriv (coordSlice (fun θ' => M.linkFlow θ' a) θ d) tMax := by
      refine Finset.sum_nonneg fun a ha => ?_
      rw [← hwitness a ha]
      have hdiff_a : DifferentiableAt ℝ (coordSlice (fun θ' => M.linkFlow θ' a) θ d) tMax :=
        (M.hasDerivAt_linkFlow_slice θ d a tMax).differentiableAt
      have hle : witness a ≤ tMax := hMax a ha
      rcases hmono a ha with hinc | hdec
      · exact mul_nonneg (sub_nonneg.mpr (hinc hle)) (deriv_nonneg_of_monotone hinc hdiff_a)
      · exact mul_nonneg_of_nonpos_of_nonpos
          (sub_nonpos.mpr (hdec hle)) (deriv_nonpos_of_antitone hdec hdiff_a)
    linarith
  have hmem : (0 : ℝ) ∈ F '' Set.Icc tMin tMax :=
    intermediate_value_Icc htMin_le_tMax hF_cont.continuousOn ⟨hF_min_nonpos, hF_max_nonneg⟩
  rcases hmem with ⟨tStar, _, htStar⟩
  refine ⟨tStar, ?_⟩
  rw [← deriv_coordSlice_eq_partialDeriv]
  exact htStar

/-- Single-attribute stationary-point corollary of
`exists_partialDeriv_eq_zero_of_slice_range` (matching the unidimensional remark after
`prop:global-optimality-pseudo-convexity-uncongested-network`): under `[Unique D]`, if
`M.obsLinks` is nonempty, every observed link flow is monotone or antitone, and every observed
traffic count lies in the range of its link flow function, then `M.lueObjective` has a
stationary point `θStar` with `fderiv ℝ M.lueObjective θStar = 0`. -/
theorem exists_deriv_eq_zero_1d_of_range {A W H D : Type*}
    [Fintype A] [DecidableEq A] [Fintype W] [DecidableEq W]
    [Fintype H] [DecidableEq H] [Unique D] [DecidableEq D]
    (M : ExogenousLUE A W H D)
    (hobs : M.obsLinks.Nonempty)
    (hmono : ∀ a ∈ M.obsLinks,
      Monotone (fun t : ℝ => M.linkFlow (fun _ => t) a) ∨
        Antitone (fun t : ℝ => M.linkFlow (fun _ => t) a))
    (hrange : ∀ a ∈ M.obsLinks,
      M.obsCount a ∈ Set.range (fun θ : D → ℝ => M.linkFlow θ a)) :
    ∃ θStar : D → ℝ, fderiv ℝ M.lueObjective θStar = 0 := by
  have hupd_eq : ∀ t : ℝ, Function.update (0 : D → ℝ) default t = fun _ => t := by
    intro t
    ext j
    rw [Unique.eq_default j, Function.update_self]
  have hslice_eq : ∀ a : A,
      coordSlice (fun θ' => M.linkFlow θ' a) 0 default = fun t : ℝ => M.linkFlow (fun _ => t) a :=
    fun a => funext fun t => by simp [coordSlice_apply, hupd_eq]
  have hmono' : ∀ a ∈ M.obsLinks,
      Monotone (coordSlice (fun θ' => M.linkFlow θ' a) 0 default) ∨
        Antitone (coordSlice (fun θ' => M.linkFlow θ' a) 0 default) := by
    intro a ha
    rw [hslice_eq a]
    exact hmono a ha
  have hrange' : ∀ a ∈ M.obsLinks,
      M.obsCount a ∈ Set.range (coordSlice (fun θ' => M.linkFlow θ' a) 0 default) := by
    intro a ha
    rcases hrange a ha with ⟨θ, hθ⟩
    refine ⟨θ default, ?_⟩
    have hθ_eq : Function.update (0 : D → ℝ) default (θ default) = θ := by
      ext j
      rw [Unique.eq_default j, Function.update_self]
    simpa [coordSlice_apply, hθ_eq] using hθ
  obtain ⟨tStar, htStar⟩ :=
    exists_partialDeriv_eq_zero_of_slice_range M 0 default hobs hmono' hrange'
  refine ⟨Function.update 0 default tStar, ?_⟩
  rw [fderiv_eq_zero_iff_forall_partialDeriv_eq_zero (M.differentiable_lueObjective _)]
  intro d
  rw [Unique.eq_default d]
  exact htStar

end ExistenceVanishingGradientRepairs

end Papers.arxiv_2204_10964

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Animesh Biswas, Mikil Foss, Petronela Radu,
   "Nonlocal Mean Curvature with Integrable Kernel", arXiv:2212.01530,
   https://arxiv.org/abs/2212.01530. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2212_01530.Defs
public import Papers.arxiv_2212_01530.DomainGeometry
import PaperLib.Geometry.HypersurfaceRigidity.MovingPlaneGeometry
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2212_01530.JumpApprox
import Papers.arxiv_2212_01530.JumpRegularity
import Papers.arxiv_2212_01530.MovingPlanes
import Papers.arxiv_2212_01530.SymmetryToBall
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Alexandrov Rigidity for the Constant Indicator Kernel

Proves Alexandrov-type rigidity for connected bounded domains with uniform $C^1$-graph boundary
having constant nonlocal mean curvature with respect to the constant indicator kernel
$J = \chi_{B_r}$ (equivalently, constant ball-intersection volume $|\Omega \cap B_r(x)|$ on
$\partial\Omega$).

## Main declarations

- `theorem_1_4_constant_kernel`
- `theorem_1_4_constant_kernel_ballVolume`

## Source correspondence

Formalizes Theorem 1.4 (`thm:thm:c2beta_bdd_4`, Section 5) of `arXiv:2212.01530` using only
standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01530

open Filter HypersurfaceRigidity MeasureTheory Metric Set
open scoped ContDiff ENNReal NNReal Topology

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-! ### 1. Reflection, local symmetry, graph boundary, and spherical measure helpers -/

section Helpers

variable {n : ℕ}

private lemma mem_reflect_image_iff {e : Euc n} (he : ‖e‖ = 1) (l : ℝ)
    (Ω : Set (Euc n)) (x : Euc n) :
    x ∈ reflectHyperplane e l '' Ω ↔ reflectHyperplane e l x ∈ Ω := by
  constructor
  · rintro ⟨w, hw, hwx⟩
    have : reflectHyperplane e l x = w := by rw [← hwx, reflectHyperplane_involutive he l w]
    exact this ▸ hw
  · intro h; exact ⟨reflectHyperplane e l x, h, reflectHyperplane_involutive he l x⟩

private lemma frontier_reflectHyperplane_image {e : Euc n} (he : ‖e‖ = 1) (l : ℝ)
    (Ω : Set (Euc n)) :
    frontier (reflectHyperplane e l '' Ω) = reflectHyperplane e l '' frontier Ω := by
  let hEq := reflectHyperplaneIsometryEquiv e he l
  have hfun : (hEq : Euc n → Euc n) = reflectHyperplane e l :=
    funext (reflectHyperplaneIsometryEquiv_apply he l)
  simpa [hfun] using (hEq.toHomeomorph.image_frontier Ω).symm

private lemma mem_frontier_reflect_iff {e : Euc n} (he : ‖e‖ = 1) (l : ℝ)
    (Ω : Set (Euc n)) (x : Euc n) :
    x ∈ frontier (reflectHyperplane e l '' Ω) ↔ reflectHyperplane e l x ∈ frontier Ω := by
  rw [frontier_reflectHyperplane_image he l Ω, mem_reflect_image_iff he l]

private lemma norm_sub_reflect_swap {e : Euc n} (he : ‖e‖ = 1) (l : ℝ) (x y : Euc n) :
    ‖x - reflectHyperplane e l y‖ = ‖y - reflectHyperplane e l x‖ := by
  calc ‖x - reflectHyperplane e l y‖
      = ‖reflectHyperplane e l (reflectHyperplane e l x) - reflectHyperplane e l y‖ := by
        rw [reflectHyperplane_involutive he l x]
    _ = ‖reflectLinear e (reflectHyperplane e l x - y)‖ := by
        rw [reflectHyperplane_sub_eq_reflectLinear]
    _ = ‖reflectHyperplane e l x - y‖ := norm_reflectLinear he _
    _ = ‖y - reflectHyperplane e l x‖ := norm_sub_rev _ _

private lemma inter_eq_of_subset {Ω₁ Ω₂ W V : Set (Euc n)}
    (heq : Ω₁ ∩ W = Ω₂ ∩ W) (hsub : V ⊆ W) : Ω₁ ∩ V = Ω₂ ∩ V := by
  ext z
  exact ⟨fun ⟨h1, hV⟩ ↦ ⟨(heq ▸ ⟨h1, hsub hV⟩ : z ∈ Ω₂ ∩ W).1, hV⟩,
    fun ⟨h2, hV⟩ ↦ ⟨(heq.symm ▸ ⟨h2, hsub hV⟩ : z ∈ Ω₁ ∩ W).1, hV⟩⟩

private lemma mem_frontier_of_inter_eq {Ω₁ Ω₂ W : Set (Euc n)} (hW : IsOpen W)
    {x : Euc n} (hxW : x ∈ W) (heq : Ω₁ ∩ W = Ω₂ ∩ W) (hx : x ∈ frontier Ω₁) :
    x ∈ frontier Ω₂ := by
  refine ⟨?_, ?_⟩
  · rw [_root_.mem_closure_iff]
    intro U hU hxU
    obtain ⟨y, hyUW, hyΩ₁⟩ := _root_.mem_closure_iff.mp hx.1 (U ∩ W) (hU.inter hW) ⟨hxU, hxW⟩
    exact ⟨y, hyUW.1, (heq ▸ ⟨hyΩ₁, hyUW.2⟩ : y ∈ Ω₂ ∩ W).1⟩
  · intro hxint
    apply hx.2
    rw [mem_interior_iff_mem_nhds] at hxint ⊢
    filter_upwards [hxint, hW.mem_nhds hxW] with y hyΩ₂ hyW
    exact (heq.symm ▸ ⟨hyΩ₂, hyW⟩ : y ∈ Ω₁ ∩ W).1

private lemma localSymmSet_symm {e : Euc n} (he : ‖e‖ = 1) (l : ℝ) (Ω : Set (Euc n)) :
    let R := reflectHyperplane e l
    let Z := {z ∈ frontier Ω | ∃ ρ > 0, Ω ∩ Metric.ball z ρ = (R '' Ω) ∩ Metric.ball z ρ}
    ∀ z ∈ Z, R z ∈ Z := by
  intro R Z z ⟨hz, ρ, hρ, heq⟩
  have hRz_fr : R z ∈ frontier Ω :=
    (mem_frontier_reflect_iff he l Ω z).mp
      (mem_frontier_of_inter_eq Metric.isOpen_ball (Metric.mem_ball_self hρ) heq hz)
  refine ⟨hRz_fr, ρ, hρ, ?_⟩
  ext y
  have hball : y ∈ Metric.ball (R z) ρ ↔ R y ∈ Metric.ball z ρ := by
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, norm_sub_rev (R y) z,
      show ‖z - R y‖ = ‖y - R z‖ from norm_sub_reflect_swap he l z y]
  have hRΩ : y ∈ R '' Ω ↔ R y ∈ Ω := mem_reflect_image_iff he l Ω y
  have hΩ : y ∈ Ω ↔ R y ∈ R '' Ω := by
    rw [mem_reflect_image_iff he l Ω (R y),
      show reflectHyperplane e l (R y) = y from reflectHyperplane_involutive he l y]
  exact ⟨fun ⟨hyΩ, hyb⟩ ↦
      ⟨hRΩ.mpr (heq.symm ▸ ⟨hΩ.mp hyΩ, hball.mp hyb⟩ : R y ∈ Ω ∩ Metric.ball z ρ).1, hyb⟩,
    fun ⟨hyR, hyb⟩ ↦
      ⟨hΩ.mpr (heq ▸ ⟨hRΩ.mp hyR, hball.mp hyb⟩ : R y ∈ (R '' Ω) ∩ Metric.ball z ρ).1, hyb⟩⟩

private lemma isClosed_frontier_sdiff_localSymmSet (e : Euc n) (l : ℝ) (Ω : Set (Euc n)) :
    let R := reflectHyperplane e l
    let Z := {z ∈ frontier Ω | ∃ ρ > 0, Ω ∩ Metric.ball z ρ = (R '' Ω) ∩ Metric.ball z ρ}
    IsClosed (frontier Ω \ Z) := by
  intro R Z
  rw [← isOpen_compl_iff]
  refine Metric.isOpen_iff.mpr fun p hp ↦ ?_
  by_cases hpfr : p ∈ frontier Ω
  · have hpZ : p ∈ Z := by by_contra hnot; exact hp ⟨hpfr, hnot⟩
    obtain ⟨_, ρ, hρ, heq⟩ := hpZ
    refine ⟨ρ, hρ, fun q hq ⟨hqfr, hqnZ⟩ ↦ hqnZ ⟨hqfr, ρ - dist q p, sub_pos.mpr hq, ?_⟩⟩
    exact inter_eq_of_subset heq fun y hy ↦ by
      rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y q p]
  · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl p hpfr
    exact ⟨ρ, hρ, fun q hq ⟨hqfr, _⟩ ↦ hsub hq hqfr⟩

private lemma outwardNormal_eq_of_inter_eq {Ω₁ Ω₂ W : Set (Euc n)}
    (h₁ : IsC1BoundedOpen n Ω₁) (hW : IsOpen W) {x : Euc n} (hxW : x ∈ W)
    (heq : Ω₁ ∩ W = Ω₂ ∩ W) (hx : x ∈ frontier Ω₁) :
    outwardNormal Ω₁ x = outwardNormal Ω₂ x := by
  obtain ⟨_, _, _, hch⟩ := (isC1BoundedOpen_iff n Ω₁).mp h₁
  obtain ⟨U, hU, hxU, φ, hφcd, hφlt, hφeq, hφne⟩ := hch x hx
  have hx₂ : x ∈ frontier Ω₂ := mem_frontier_of_inter_eq hW hxW heq hx
  have hφlt₂ : ∀ y ∈ U ∩ W, y ∈ Ω₂ ↔ φ y < 0 := fun y hy ↦
    ⟨fun h ↦ (hφlt y hy.1).mp (heq.symm ▸ ⟨h, hy.2⟩ : y ∈ Ω₁ ∩ W).1,
      fun h ↦ (heq ▸ ⟨(hφlt y hy.1).mpr h, hy.2⟩ : y ∈ Ω₂ ∩ W).1⟩
  have hφeq₂ : ∀ y ∈ U ∩ W, y ∈ frontier Ω₂ ↔ φ y = 0 := fun y hy ↦
    ⟨fun h ↦ (hφeq y hy.1).mp (mem_frontier_of_inter_eq hW hy.2 heq.symm h),
      fun h ↦ mem_frontier_of_inter_eq hW hy.2 heq ((hφeq y hy.1).mpr h)⟩
  rw [outwardNormal_eq_of_defining_fn hx (hU.inter hW) ⟨hxU, hxW⟩ (hφcd.mono inter_subset_left)
      (fun y hy ↦ hφlt y hy.1) (fun y hy ↦ hφeq y hy.1) hφne,
    outwardNormal_eq_of_defining_fn hx₂ (hU.inter hW) ⟨hxU, hxW⟩ (hφcd.mono inter_subset_left)
      hφlt₂ hφeq₂ hφne]

private lemma outwardNormal_eq_of_graph {Ω : Set (Euc n)} {x ν : Euc n} {R : ℝ}
    (hR : 0 < R) (hx : x ∈ frontier Ω) (hν : ‖ν‖ = 1) {f : Euc n → ℝ}
    (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 R)) (hfgrad0 : gradient f 0 = 0)
    (hlt : ∀ y ∈ Metric.ball x R, y ∈ Ω ↔ inner ℝ (y - x) ν < f (y - x))
    (heq : ∀ y ∈ Metric.ball x R, y ∈ frontier Ω ↔ inner ℝ (y - x) ν = f (y - x)) :
    outwardNormal Ω x = ν := by
  let φ : Euc n → ℝ := fun y ↦ inner ℝ (y - x) ν - f (y - x)
  have hφcd : ContDiffOn ℝ 1 φ (Metric.ball x R) :=
    (((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).contDiffOn).sub
      (hfcd.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy ↦ by
        simpa [Metric.mem_ball, dist_eq_norm] using hy)
  have hgrad : gradient φ x = ν := by
    have hfd1 : HasFDerivAt (fun y : Euc n ↦ inner ℝ (y - x) ν)
        (InnerProductSpace.toDual ℝ (Euc n) ν) x := by
      have h1 : HasFDerivAt (fun y : Euc n ↦ innerSL ℝ ν (y - x))
          ((innerSL ℝ ν).comp (ContinuousLinearMap.id ℝ (Euc n))) x :=
        (innerSL ℝ ν).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
      have hf1 : (fun y : Euc n ↦ innerSL ℝ ν (y - x)) = fun y ↦ inner ℝ (y - x) ν := by
        ext y; simp [real_inner_comm]
      have hd1 : (innerSL ℝ ν).comp (ContinuousLinearMap.id ℝ (Euc n)) =
          InnerProductSpace.toDual ℝ (Euc n) ν := by ext v; simp
      rwa [hf1, hd1] at h1
    have hfd2 : HasFDerivAt (fun y : Euc n ↦ f (y - x)) (0 : Euc n →L[ℝ] ℝ) x := by
      have hf0 : HasFDerivAt f (0 : Euc n →L[ℝ] ℝ) (x - x) := by
        rw [sub_self]
        have hg := ((hfcd.differentiableOn one_ne_zero 0 (Metric.mem_ball_self hR)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hR))).hasGradientAt
        rwa [hfgrad0, hasGradientAt_iff_hasFDerivAt, map_zero] at hg
      simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
        hf0.comp (f := fun y ↦ y - x) x ((hasFDerivAt_id x).sub_const x)
    apply HasGradientAt.gradient
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [sub_zero] using hfd1.fun_sub hfd2
  have hne : gradient φ x ≠ 0 := by
    rw [hgrad]; exact norm_ne_zero_iff.mp (by rw [hν]; exact one_ne_zero)
  rw [outwardNormal_eq_of_defining_fn hx Metric.isOpen_ball (Metric.mem_ball_self hR) hφcd
    (fun y hy ↦ by simp only [φ, sub_lt_zero]; exact hlt y hy)
    (fun y hy ↦ by simp only [φ, sub_eq_zero]; exact heq y hy) hne,
    hgrad, hν, inv_one, one_smul]

private lemma abs_le_of_norm_gradient_le {R M : ℝ} (hR : 0 < R) {f : Euc n → ℝ}
    (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 R)) (hf0 : f 0 = 0)
    (hgrad : ∀ w ∈ Metric.ball (0 : Euc n) R, ‖gradient f w‖ ≤ M)
    {w : Euc n} (hw : w ∈ Metric.ball 0 R) :
    |f w| ≤ M * ‖w‖ := by
  have hdiff : DifferentiableOn ℝ f (Metric.ball 0 R) := hfcd.differentiableOn one_ne_zero
  have hnorm_fd : ∀ u ∈ Metric.ball (0 : Euc n) R, ‖fderiv ℝ f u‖ ≤ M := fun u hu ↦ by
    have hg := ((hdiff u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu)).hasGradientAt
    rw [hasGradientAt_iff_hasFDerivAt] at hg
    rw [hg.fderiv, LinearIsometryEquiv.norm_map]
    exact hgrad u hu
  have hmv := (convex_ball (0 : Euc n) R).norm_image_sub_le_of_norm_fderiv_le
    (fun u hu ↦ (hdiff u hu).differentiableAt (Metric.isOpen_ball.mem_nhds hu))
    hnorm_fd (Metric.mem_ball_self hR) hw
  simpa [hf0, Real.norm_eq_abs] using hmv

private lemma exists_frontier_sphere_point_along_unit {Ω : Set (Euc n)}
    {x₀ ν v : Euc n} {r δ M : ℝ} (hr : 0 < r) (hδ : 0 < δ) (hM0 : 0 ≤ M) (hM1 : M < 1)
    (hν : ‖ν‖ = 1) (hv : ‖v‖ = 1) (hvν : inner ℝ v ν = 0) {f : Euc n → ℝ}
    (hfcd : ContDiffOn ℝ 1 f (Metric.ball 0 (r + δ))) (hf0 : f 0 = 0)
    (hfproj : ∀ w, f (projTan ν w) = f w)
    (hfgrad : ∀ w ∈ Metric.ball 0 (r + δ), ‖gradient f w‖ ≤ M)
    (heq : ∀ y ∈ Metric.ball x₀ (r + δ), y ∈ frontier Ω ↔ inner ℝ (y - x₀) ν = f (y - x₀)) :
    ∃ t_r ∈ Set.Ioc (0 : ℝ) r,
      ‖(x₀ + t_r • v + f (t_r • v) • ν) - x₀‖ = r ∧
      (∀ t ∈ Set.Icc (0 : ℝ) t_r,
        x₀ + t • v + f (t • v) • ν ∈ frontier Ω ∧
        ‖(x₀ + t • v + f (t • v) • ν) - x₀‖ ≤ r) ∧
      (∀ t ∈ Set.Ico (0 : ℝ) t_r, ‖(x₀ + t • v + f (t • v) • ν) - x₀‖ < r) := by
  let p : ℝ → Euc n := fun t ↦ x₀ + t • v + f (t • v) • ν
  let Q : ℝ → ℝ := fun t ↦ t ^ 2 + (f (t • v)) ^ 2
  have hR : 0 < r + δ := by linarith
  have hν2 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hp_norm_sq : ∀ t : ℝ, ‖p t - x₀‖ ^ 2 = Q t := fun t ↦ by
    have hsub : p t - x₀ = t • v + f (t • v) • ν := by simp only [p]; abel
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      hv, hν, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      hvν, mul_zero, mul_zero, mul_zero, add_zero]
  have ht_mem : ∀ t ∈ Set.Icc (0 : ℝ) r, t • v ∈ Metric.ball (0 : Euc n) (r + δ) := fun t ht ↦ by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1, hv,
      mul_one]
    linarith [ht.2]
  have hQ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) r,
      HasDerivAt Q (2 * t + 2 * f (t • v) * inner ℝ (gradient f (t • v)) v) t := fun t ht ↦ by
    have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ (Euc n) (gradient f (t • v))) (t • v) :=
      hasGradientAt_iff_hasFDerivAt.mp
        ((hfcd.differentiableOn one_ne_zero (t • v) (ht_mem t ht)).differentiableAt
          (Metric.isOpen_ball.mem_nhds (ht_mem t ht))).hasGradientAt
    have hray : HasDerivAt (fun s : ℝ ↦ s • v) v t := by
      simpa using (hasDerivAt_id t).smul_const v
    have hcomp : HasDerivAt (fun s : ℝ ↦ f (s • v)) (inner ℝ (gradient f (t • v)) v) t := by
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using
        hf_at.comp_hasDerivAt t hray
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun s : ℝ ↦ (f (s • v)) ^ 2)
        (2 * f (t • v) * inner ℝ (gradient f (t • v)) v) t := by
      simpa [mul_assoc] using hcomp.fun_pow 2
    exact h1.fun_add h2
  have hQ_cont : ContinuousOn Q (Set.Icc 0 r) := fun t ht ↦
    (hQ_deriv t ht).continuousAt.continuousWithinAt
  have hQ_strict : StrictMonoOn Q (Set.Icc 0 r) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 r) hQ_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_pos : 0 < t := ht.1
    have ht_cc : t ∈ Set.Icc 0 r := Set.Ioo_subset_Icc_self ht
    rw [(hQ_deriv t ht_cc).deriv]
    have hft : |f (t • v)| ≤ M * t := by
      have h := abs_le_of_norm_gradient_le hR hfcd hf0 hfgrad (ht_mem t ht_cc)
      rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv, mul_one] at h
    have hg : |inner ℝ (gradient f (t • v)) v| ≤ M := by
      calc |inner ℝ (gradient f (t • v)) v|
          ≤ ‖gradient f (t • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
        _ ≤ M * 1 := mul_le_mul (hfgrad _ (ht_mem t ht_cc)) (by rw [hv]) (norm_nonneg _) hM0
        _ = M := mul_one M
    have hprod : |f (t • v) * inner ℝ (gradient f (t • v)) v| ≤ M ^ 2 * t := by
      rw [abs_mul]
      calc |f (t • v)| * |inner ℝ (gradient f (t • v)) v|
          ≤ (M * t) * M := mul_le_mul hft hg (abs_nonneg _) (by positivity)
        _ = M ^ 2 * t := by ring
    have hle := neg_abs_le (f (t • v) * inner ℝ (gradient f (t • v)) v)
    have hM2 : M ^ 2 < 1 := by nlinarith
    nlinarith
  have hQ0 : Q 0 = 0 := by simp [Q, hf0]
  have hQr : r ^ 2 ≤ Q r := by dsimp only [Q]; nlinarith [sq_nonneg (f (r • v))]
  obtain ⟨t_r, ht_r_cc, hQt_r⟩ :=
    intermediate_value_Icc hr.le hQ_cont ⟨by rw [hQ0]; positivity, hQr⟩
  have ht_r_pos : 0 < t_r := by
    rcases ht_r_cc.1.eq_or_lt with h0 | hpos
    · exfalso; rw [← h0, hQ0] at hQt_r; nlinarith
    · exact hpos
  refine ⟨t_r, ⟨ht_r_pos, ht_r_cc.2⟩, ?_, ?_, ?_⟩
  · have hsq : ‖p t_r - x₀‖ ^ 2 = r ^ 2 := by rw [hp_norm_sq, hQt_r]
    nlinarith [norm_nonneg (p t_r - x₀)]
  · intro t ht
    have hQle : Q t ≤ r ^ 2 :=
      hQt_r ▸ hQ_strict.monotoneOn ⟨ht.1, ht.2.trans ht_r_cc.2⟩ ht_r_cc ht.2
    have hnorm_le : ‖p t - x₀‖ ≤ r := by
      have hsq : ‖p t - x₀‖ ^ 2 ≤ r ^ 2 := by rw [hp_norm_sq]; exact hQle
      nlinarith [norm_nonneg (p t - x₀)]
    have hball : p t ∈ Metric.ball x₀ (r + δ) := by
      rw [Metric.mem_ball, dist_eq_norm]; linarith
    refine ⟨(heq (p t) hball).mpr ?_, hnorm_le⟩
    have hsub : p t - x₀ = t • v + f (t • v) • ν := by simp only [p]; abel
    have hinner : inner ℝ (p t - x₀) ν = f (t • v) := by
      rw [hsub, inner_add_left, real_inner_smul_left, hvν, mul_zero, zero_add,
        real_inner_smul_left, hν2, mul_one]
    have hproj : projTan ν (p t - x₀) = t • v := by rw [projTan_def, hinner, hsub]; abel
    rw [hinner, ← hfproj (p t - x₀), hproj]
  · intro t ht
    have hQlt : Q t < r ^ 2 := hQt_r ▸ hQ_strict ⟨ht.1, ht.2.le.trans ht_r_cc.2⟩ ht_r_cc ht.2
    have hsq : ‖p t - x₀‖ ^ 2 < r ^ 2 := by rw [hp_norm_sq]; exact hQlt
    nlinarith [norm_nonneg (p t - x₀)]

private lemma toSphere_pos_of_isOpen_nonempty {U : Set (Metric.sphere (0 : Euc n) 1)}
    (hU : IsOpen U) (hUne : U.Nonempty) : 0 < volume.toSphere U := by
  obtain ⟨U_amb, hU_amb_open, hU_eq⟩ := isOpen_induced_iff.mp hU
  obtain ⟨θ₀, hθ₀⟩ := hUne
  have : Nontrivial (Euc n) :=
    ⟨⟨(θ₀ : Euc n), 0, fun h ↦ by
      have hn := norm_eq_of_mem_sphere θ₀; simp [h] at hn⟩⟩
  let K : Set (Euc n) := {u | 1 < ‖u‖ ∧ ‖u‖ < 2 ∧ ‖u‖⁻¹ • u ∈ U_amb}
  have hK_open : IsOpen K := by
    have h1 : IsOpen {u : Euc n | 1 < ‖u‖} := isOpen_lt continuous_const continuous_norm
    have h2 : IsOpen {u : Euc n | ‖u‖ < 2} := isOpen_lt continuous_norm continuous_const
    have hcont : ContinuousOn (fun u : Euc n ↦ ‖u‖⁻¹ • u) {u : Euc n | 1 < ‖u‖} :=
      (continuousOn_id.norm.inv₀ fun u hu ↦ by
        have : (1 : ℝ) < ‖u‖ := hu; simp only [id_eq]; linarith).smul continuousOn_id
    have hK_eq : K = ({u : Euc n | 1 < ‖u‖} ∩ (fun u : Euc n ↦ ‖u‖⁻¹ • u) ⁻¹' U_amb) ∩
        {u : Euc n | ‖u‖ < 2} := by
      ext u; simp only [K, mem_inter_iff, mem_preimage, mem_ofPred_eq]; tauto
    rw [hK_eq]
    exact (hcont.isOpen_inter_preimage h1 hU_amb_open).inter h2
  have hK_ne : K.Nonempty := by
    refine ⟨((3 : ℝ) / 2) • (θ₀ : Euc n), ?_⟩
    have hnorm : ‖((3 : ℝ) / 2) • (θ₀ : Euc n)‖ = 3 / 2 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), norm_eq_of_mem_sphere θ₀,
        mul_one]
    refine ⟨by rw [hnorm]; norm_num, by rw [hnorm]; norm_num, ?_⟩
    rw [hnorm, smul_smul]; norm_num; rw [← hU_eq] at hθ₀; exact hθ₀
  have hvol_pos : 0 < volume K := hK_open.measure_pos volume hK_ne
  by_contra hzero
  have hzero' : volume.toSphere U = 0 := le_antisymm (not_lt.mp hzero) zero_le
  have hpolar := TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi
    (μ := (volume : Measure (Euc n)))
    (f := K.indicator (fun _ ↦ (1 : ℝ≥0∞)))
    (measurable_const.indicator hK_open.measurableSet)
  rw [lintegral_indicator hK_open.measurableSet, setLIntegral_one] at hpolar
  have hae : ∀ᵐ θ : Metric.sphere (0 : Euc n) 1 ∂volume.toSphere, θ ∉ U := by
    rw [ae_iff]; simpa [not_not] using hzero'
  have hvol0 : volume K = 0 := by
    rw [hpolar]
    have hmeas : Measurable (fun u : Metric.sphere (0 : Euc n) 1 ↦
        ∫⁻ ρ in Set.Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Euc n) - 1)) *
          K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ρ • (u : Euc n))) := by
      have hf_m : Measurable (Function.uncurry fun (u : Metric.sphere (0 : Euc n) 1) (ρ : ℝ) ↦
          ENNReal.ofReal (ρ ^ (Module.finrank ℝ (Euc n) - 1)) *
            K.indicator (fun _ ↦ (1 : ℝ≥0∞)) (ρ • (u : Euc n))) :=
        (ENNReal.measurable_ofReal.comp (measurable_snd.pow_const _)).mul
          ((measurable_const.indicator hK_open.measurableSet).comp
            (measurable_snd.smul (continuous_subtype_val.measurable.comp measurable_fst)))
      exact hf_m.lintegral_prod_right' (ν := volume.restrict (Set.Ioi (0 : ℝ)))
    refine (lintegral_eq_zero_iff hmeas).mpr ?_
    filter_upwards [hae] with θ hθU
    have hnot_amb : (θ : Euc n) ∉ U_amb := fun hmem ↦ hθU (hU_eq ▸ hmem)
    refine setLIntegral_eq_zero measurableSet_Ioi fun ρ hρ ↦ ?_
    have hρ_pos : 0 < ρ := hρ
    have hnotK : ρ • (θ : Euc n) ∉ K := fun hKmem ↦ by
      have hnorm : ‖ρ • (θ : Euc n)‖ = ρ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ_pos, norm_eq_of_mem_sphere θ, mul_one]
      have hunit : ‖ρ • (θ : Euc n)‖⁻¹ • (ρ • (θ : Euc n)) = (θ : Euc n) := by
        rw [hnorm, smul_smul, inv_mul_cancel₀ hρ_pos.ne', one_smul]
      exact hnot_amb (hunit ▸ hKmem.2.2)
    simp [hnotK]
  exact hvol_pos.ne' hvol0

end Helpers

/-! ### 2. Core Step A — Local symmetry at interior touching points -/

section StepA

variable {n : ℕ}

private lemma inter_eq_win_of_interior_touch {r : ℝ}
    {Ω : Set (Euc n)} (hΩ_c1 : IsC1BoundedOpen n Ω)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀ : x₀ ∈ frontier Ω)
    (hx₀_lt : inner ℝ x₀ e < criticalMovingParam Ω e)
    (hRx₀ : reflectHyperplane e (criticalMovingParam Ω e) x₀ ∈ frontier Ω) :
    let l := criticalMovingParam Ω e
    let R := reflectHyperplane e l
    let W := Metric.ball x₀ r ∩ (Metric.closedBall (R x₀) r)ᶜ ∩ {y : Euc n | inner ℝ y e < l}
    Ω ∩ W = (R '' Ω) ∩ W := by
  intro l R W
  obtain ⟨hΩo, hΩb, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ_c1
  let J : Euc n → ℝ := (Metric.ball (0 : Euc n) r).indicator (fun _ ↦ (1 : ℝ))
  have hJ_int : Integrable J volume :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hJ_rad : ∀ x y : Euc n, ‖x‖ = ‖y‖ → J x = J y := fun x y hxy ↦ by
    have hiff : x ∈ Metric.ball (0 : Euc n) r ↔ y ∈ Metric.ball (0 : Euc n) r := by
      simp [Metric.mem_ball, dist_zero_right, hxy]
    by_cases hx : x ∈ Metric.ball (0 : Euc n) r
    · simp [J, hx, hiff.mp hx]
    · simp [J, hx, mt hiff.mpr hx]
  have hcurv_eq : nonlocalCurvature J Ω x₀ = nonlocalCurvature J (R '' Ω) x₀ := by
    have h1 : signedBallCurvature r Ω x₀ = signedBallCurvature r Ω (R x₀) := by
      rw [hconst x₀ hx₀, hconst (R x₀) hRx₀]
    rw [signedBallCurvature_def, signedBallCurvature_def,
      nonlocalCurvature_reflectHyperplane hJ_rad he l Ω x₀] at h1
    exact h1
  have hint_zero : ∫ y in Ω \ (R '' Ω), (J (x₀ - y) - J (x₀ - R y)) = 0 := by
    have hsub := nonlocalCurvature_sub_reflect hJ_int he l hΩo.measurableSet x₀
    rw [hcurv_eq, sub_self] at hsub
    have h0 : ∫ y in Ω \ (R '' Ω), (J (x₀ - R y) - J (x₀ - y)) = 0 := by linarith
    have hneg : (fun y ↦ J (x₀ - y) - J (x₀ - R y)) =
        fun y ↦ -(J (x₀ - R y) - J (x₀ - y)) := by ext y; ring
    rw [hneg, integral_neg, h0, neg_zero]
  have hJ_shift : Integrable (fun y ↦ J (x₀ - y)) volume := by
    simpa [neg_sub] using (hJ_int.comp_neg).comp_sub_right x₀
  have hJ_shiftR : Integrable (fun y ↦ J (x₀ - R y)) volume := by
    let hEq := reflectHyperplaneIsometryEquiv e he l
    have hfun : (hEq.toHomeomorph.toMeasurableEquiv : Euc n → Euc n) = R :=
      funext (reflectHyperplaneIsometryEquiv_apply he l)
    have hemb : MeasurableEmbedding R := by
      rw [← hfun]; exact hEq.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    exact ((measurePreserving_reflectHyperplane he l).integrable_comp_emb hemb).mpr hJ_shift
  have hnonneg : ∀ y ∈ Ω \ (R '' Ω), 0 ≤ J (x₀ - y) - J (x₀ - R y) := fun y hy ↦ by
    have hy_lt : inner ℝ y e < l := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).1 y hy
    have hlt := norm_sub_lt_norm_sub_reflectHyperplane he hx₀_lt hy_lt
    by_cases hRy : x₀ - R y ∈ Metric.ball (0 : Euc n) r
    · have hyb : x₀ - y ∈ Metric.ball (0 : Euc n) r := by
        rw [Metric.mem_ball, dist_zero_right] at hRy ⊢; exact hlt.trans hRy
      simp [J, hyb, hRy]
    · simp only [J, Set.indicator_of_notMem hRy, sub_zero]
      exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hW_open : IsOpen W :=
    (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl).inter
      (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
  have hRΩ_open : IsOpen (R '' Ω) := isOpen_reflectHyperplane_image he l hΩo
  have hvol_sdiff1 : volume ((Ω \ (R '' Ω)) ∩ W) = 0 := by
    have hfin : volume ((Ω \ (R '' Ω)) ∩ W) ≠ ⊤ :=
      ne_of_lt ((measure_mono (inter_subset_left.trans sdiff_subset)).trans_lt hΩb.measure_lt_top)
    have hmeas_sub : MeasurableSet ((Ω \ (R '' Ω)) ∩ W) :=
      (hΩo.measurableSet.diff hRΩ_open.measurableSet).inter hW_open.measurableSet
    have hge_one : ∀ y ∈ (Ω \ (R '' Ω)) ∩ W, J (x₀ - y) - J (x₀ - R y) = 1 := fun y ⟨_, hyW⟩ ↦ by
      have hy_ball : x₀ - y ∈ Metric.ball (0 : Euc n) r := by
        have h := hyW.1.1
        rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at h
        simpa [Metric.mem_ball, dist_zero_right] using h
      have hRy_not : x₀ - R y ∉ Metric.ball (0 : Euc n) r := by
        have h := hyW.1.2
        rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm] at h
        rw [Metric.mem_ball, dist_zero_right, show ‖x₀ - R y‖ = ‖y - R x₀‖ from
          norm_sub_reflect_swap he l x₀ y]
        exact not_lt.mpr h.le
      simp [J, hy_ball, hRy_not]
    have hreal_le : volume.real ((Ω \ (R '' Ω)) ∩ W) ≤ 0 := by
      calc volume.real ((Ω \ (R '' Ω)) ∩ W)
          = ∫ _ in (Ω \ (R '' Ω)) ∩ W, (1 : ℝ) := by
            rw [setIntegral_const, smul_eq_mul, mul_one]
        _ = ∫ y in (Ω \ (R '' Ω)) ∩ W, (J (x₀ - y) - J (x₀ - R y)) :=
            setIntegral_congr_fun hmeas_sub fun y hy ↦ (hge_one y hy).symm
        _ ≤ ∫ y in Ω \ (R '' Ω), (J (x₀ - y) - J (x₀ - R y)) :=
            setIntegral_mono_set (hJ_shift.sub hJ_shiftR).integrableOn
              (ae_restrict_of_forall_mem (hΩo.measurableSet.diff hRΩ_open.measurableSet) hnonneg)
              (Eventually.of_forall inter_subset_left)
        _ = 0 := hint_zero
    exact ((ENNReal.toReal_eq_zero_iff _).mp
      (le_antisymm hreal_le ENNReal.toReal_nonneg)).resolve_right hfin
  have hvol_sdiff2 : volume (((R '' Ω) \ Ω) ∩ W) = 0 := by
    have hemp : ((R '' Ω) \ Ω) ∩ W = ∅ := by
      ext y
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
      intro hy hyW
      have hgt : l < inner ℝ y e := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).2 y hy
      have hlt : inner ℝ y e < l := hyW.2
      linarith
    rw [hemp, measure_empty]
  exact hΩ_c1.inter_eq_of_volume_symmDiff_eq_zero
    (isC1BoundedOpen_reflectHyperplane hΩ_c1 he l) hW_open
    (by rw [union_inter_distrib_right]; exact measure_union_null hvol_sdiff1 hvol_sdiff2)

private lemma exists_local_symm_of_interior_touch {r : ℝ} (hr : 0 < r)
    {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀ : x₀ ∈ frontier Ω)
    (hx₀_lt : inner ℝ x₀ e < criticalMovingParam Ω e)
    (hRx₀ : reflectHyperplane e (criticalMovingParam Ω e) x₀ ∈ frontier Ω) :
    ∃ ρ > 0, Ω ∩ Metric.ball x₀ ρ =
      (reflectHyperplane e (criticalMovingParam Ω e) '' Ω) ∩ Metric.ball x₀ ρ := by
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  have hWin := fun {p : Euc n} (hp : p ∈ frontier Ω) (hp_lt : inner ℝ p e < l)
      (hRp : R p ∈ frontier Ω) ↦
    inter_eq_win_of_interior_touch hΩ_c1 hconst he hp hp_lt hRp
  by_cases hfar : r < ‖x₀ - R x₀‖
  · let W := Metric.ball x₀ r ∩ (Metric.closedBall (R x₀) r)ᶜ ∩ {y : Euc n | inner ℝ y e < l}
    have hW_open : IsOpen W :=
      (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    have hx₀_W : x₀ ∈ W := ⟨⟨Metric.mem_ball_self hr, by
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]; exact hfar⟩, hx₀_lt⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hW_open x₀ hx₀_W
    exact ⟨ρ, hρ, inter_eq_of_subset (hWin hx₀ hx₀_lt hRx₀) hsub⟩
  · push Not at hfar
    rw [hasUniformC1GraphBoundary_def] at hΩ
    obtain ⟨_, _, _, δ, hδ, M, hM0, hM1, hgraph⟩ := hΩ
    obtain ⟨ν, hν, f, hfcd, hf0, _, hfproj, hfgrad, _, hfeq⟩ := hgraph x₀ hx₀
    have hRpos : 0 < r + δ := by linarith
    have hRx₀_ball : R x₀ ∈ Metric.ball x₀ (r + δ) := by
      rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; linarith
    have hRx₀_eq : inner ℝ (R x₀ - x₀) ν = f (R x₀ - x₀) := (hfeq (R x₀) hRx₀_ball).mp hRx₀
    set c : ℝ := 2 * (l - inner ℝ x₀ e)
    have hc_pos : 0 < c := by dsimp only [c]; linarith
    have hdiff : R x₀ - x₀ = c • e := by simp only [R, reflectHyperplane_def, c]; abel
    have hproj_diff : projTan ν (R x₀ - x₀) = c • projTan ν e := by
      rw [hdiff, projTan_def, projTan_def, real_inner_smul_left, smul_sub, smul_smul]
    have hproj_ball : projTan ν (R x₀ - x₀) ∈ Metric.ball (0 : Euc n) (r + δ) := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖projTan ν (R x₀ - x₀)‖ ≤ ‖R x₀ - x₀‖ := norm_projTan_le hν _
        _ = ‖x₀ - R x₀‖ := norm_sub_rev _ _
        _ < r + δ := by linarith
    have ha_le : |inner ℝ ν e| ≤ M * ‖projTan ν e‖ := by
      have h1 : |f (R x₀ - x₀)| ≤ M * ‖projTan ν (R x₀ - x₀)‖ := by
        rw [← hfproj (R x₀ - x₀)]
        exact abs_le_of_norm_gradient_le hRpos hfcd hf0 hfgrad hproj_ball
      rw [hproj_diff, ← hRx₀_eq, hdiff, real_inner_smul_left, abs_mul, abs_of_pos hc_pos,
        real_inner_comm, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos] at h1
      nlinarith
    have hpt_pos : 0 < ‖projTan ν e‖ := by
      have hpyth := norm_sq_eq_norm_projTan_sq_add hν e
      rw [he, one_pow, real_inner_comm] at hpyth
      rcases (norm_nonneg (projTan ν e)).eq_or_lt with h0 | hpos
      · exfalso
        rw [← h0, mul_zero, abs_nonpos_iff] at ha_le
        rw [← h0, ha_le] at hpyth; norm_num at hpyth
      · exact hpos
    set v : Euc n := -(‖projTan ν e‖⁻¹ • projTan ν e)
    have hv_norm : ‖v‖ = 1 := by
      simp only [v, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpt_pos),
        inv_mul_cancel₀ hpt_pos.ne']
    have hvν : inner ℝ v ν = 0 := by
      simp only [v, inner_neg_left, real_inner_smul_left, inner_projTan_self hν, mul_zero,
        neg_zero]
    have hve : inner ℝ v e = -‖projTan ν e‖ := by
      have hpt_e : inner ℝ (projTan ν e) e = ‖projTan ν e‖ ^ 2 := by
        have hdecomp : e = projTan ν e + (inner ℝ e ν) • ν := by simp [projTan_def]
        conv_lhs => arg 3; rw [hdecomp]
        rw [inner_add_right, real_inner_smul_right, inner_projTan_self hν, mul_zero, add_zero,
          real_inner_self_eq_norm_sq]
      simp only [v, inner_neg_left, real_inner_smul_left, hpt_e]
      field_simp [hpt_pos.ne']
    let p : ℝ → Euc n := fun t ↦ x₀ + t • v + f (t • v) • ν
    obtain ⟨t_r, ht_r, hnorm_tr, hfr_le, hlt_r⟩ :=
      exists_frontier_sphere_point_along_unit hr hδ hM0 hM1 hν hv_norm hvν hfcd hf0 hfproj
        hfgrad hfeq
    have hp_inner_lt : ∀ t ∈ Set.Ioc (0 : ℝ) r, inner ℝ (p t) e < inner ℝ x₀ e := fun t ht ↦ by
      have ht_pos : 0 < t := ht.1
      have htv_ball : t • v ∈ Metric.ball (0 : Euc n) (r + δ) := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos,
          hv_norm, mul_one]
        linarith [ht.2]
      have hft : |f (t • v)| ≤ M * t := by
        have h := abs_le_of_norm_gradient_le hRpos hfcd hf0 hfgrad htv_ball
        rwa [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos, hv_norm, mul_one] at h
      have hsub : inner ℝ (p t) e - inner ℝ x₀ e =
          t * (-‖projTan ν e‖) + f (t • v) * inner ℝ ν e := by
        simp only [p, inner_add_left, real_inner_smul_left, hve]; ring
      have hprod : f (t • v) * inner ℝ ν e ≤ M ^ 2 * t * ‖projTan ν e‖ := by
        calc f (t • v) * inner ℝ ν e
            ≤ |f (t • v) * inner ℝ ν e| := le_abs_self _
          _ = |f (t • v)| * |inner ℝ ν e| := abs_mul _ _
          _ ≤ (M * t) * (M * ‖projTan ν e‖) :=
              mul_le_mul hft ha_le (abs_nonneg _) (by positivity)
          _ = M ^ 2 * t * ‖projTan ν e‖ := by ring
      have hpos : 0 < (1 - M ^ 2) * t * ‖projTan ν e‖ := by
        have : 0 < 1 - M ^ 2 := by nlinarith
        positivity
      linarith
    have htr_lt : inner ℝ (p t_r) e < l := (hp_inner_lt t_r ht_r).trans hx₀_lt
    have htr_far : r < ‖p t_r - R x₀‖ := by
      have h := norm_sub_lt_norm_sub_reflectHyperplane he htr_lt hx₀_lt
      rwa [hnorm_tr] at h
    have hp_cont : ContinuousAt p t_r := by
      have htv_ball : t_r • v ∈ Metric.ball (0 : Euc n) (r + δ) := by
        rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_r.1,
          hv_norm, mul_one]
        linarith [ht_r.2]
      have hf_cont : ContinuousAt f (t_r • v) :=
        (hfcd.continuousOn (t_r • v) htv_ball).continuousAt (Metric.isOpen_ball.mem_nhds htv_ball)
      have hray_cont : ContinuousAt (fun t : ℝ ↦ t • v) t_r :=
        continuousAt_id.smul continuousAt_const
      have hcomp_f : ContinuousAt (fun t : ℝ ↦ f (t • v)) t_r :=
        ContinuousAt.comp (f := fun t : ℝ ↦ t • v) (g := f) hf_cont hray_cont
      exact (continuousAt_const.add hray_cont).add (hcomp_f.smul continuousAt_const)
    have hdist_cont : ContinuousAt (fun t : ℝ ↦ ‖p t - R x₀‖) t_r :=
      (hp_cont.sub continuousAt_const).norm
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hdist_cont (‖p t_r - R x₀‖ - r)
      (sub_pos.mpr htr_far)
    set t₁ : ℝ := max (t_r / 2) (t_r - η / 2)
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le (by linarith [ht_r.1]) (le_max_left _ _)
    have ht₁_lt : t₁ < t_r := max_lt (by linarith [ht_r.1]) (by linarith)
    have hy_far : r < ‖p t₁ - R x₀‖ := by
      have hdist : dist t₁ t_r < η := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht₁_lt)]
        linarith [le_max_right (t_r / 2) (t_r - η / 2)]
      have h := hη hdist; rw [Real.dist_eq] at h; linarith [(abs_lt.mp h).1]
    set y : Euc n := p t₁
    have hy_fr : y ∈ frontier Ω := (hfr_le t₁ ⟨ht₁_pos.le, ht₁_lt.le⟩).1
    have hy_near : ‖y - x₀‖ < r := hlt_r t₁ ⟨ht₁_pos.le, ht₁_lt⟩
    have hy_lt : inner ℝ y e < l := (hp_inner_lt t₁ ⟨ht₁_pos, ht₁_lt.le.trans ht_r.2⟩).trans hx₀_lt
    let Wx := Metric.ball x₀ r ∩ (Metric.closedBall (R x₀) r)ᶜ ∩ {z : Euc n | inner ℝ z e < l}
    have hWx_open : IsOpen Wx :=
      (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    have hy_Wx : y ∈ Wx := ⟨⟨by rw [Metric.mem_ball, dist_eq_norm]; exact hy_near, by
      rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm]; exact hy_far⟩, hy_lt⟩
    have hRy_fr : R y ∈ frontier Ω :=
      (mem_frontier_reflect_iff he l Ω y).mp
        (mem_frontier_of_inter_eq hWx_open hy_Wx (hWin hx₀ hx₀_lt hRx₀) hy_fr)
    let Wy := Metric.ball y r ∩ (Metric.closedBall (R y) r)ᶜ ∩ {z : Euc n | inner ℝ z e < l}
    have hWy_open : IsOpen Wy :=
      (Metric.isOpen_ball.inter Metric.isClosed_closedBall.isOpen_compl).inter
        (isOpen_lt (continuous_id.inner continuous_const) continuous_const)
    have hx₀_Wy : x₀ ∈ Wy := ⟨⟨by rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev]; exact hy_near,
      by rw [mem_compl_iff, Metric.mem_closedBall, not_le, dist_eq_norm,
          show ‖x₀ - R y‖ = ‖y - R x₀‖ from norm_sub_reflect_swap he l x₀ y]; exact hy_far⟩, hx₀_lt⟩
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hWy_open x₀ hx₀_Wy
    exact ⟨ρ, hρ, inter_eq_of_subset (hWin hy_fr hy_lt hRy_fr) hsub⟩

end StepA

/-! ### 3. Core Step B — Non-transversal boundary tangency yields an interior touching point -/

section StepB

variable {n : ℕ}

private lemma toSphere_sdiff_eq_zero_of_boundary_tangency (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀ : x₀ ∈ frontier Ω)
    (hx₀_eq : inner ℝ x₀ e = criticalMovingParam Ω e)
    (hnorm_orth : inner ℝ (outwardNormal Ω x₀) e = 0) :
    volume.toSphere {θ : Metric.sphere (0 : Euc n) 1 |
      x₀ + r • (θ : Euc n) ∈ Ω \ (reflectHyperplane e (criticalMovingParam Ω e) '' Ω)} = 0 := by
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  obtain ⟨hΩo, _, _, _⟩ := (isC1BoundedOpen_iff n Ω).mp hΩ_c1
  have hRΩo : IsOpen (R '' Ω) := isOpen_reflectHyperplane_image he l hΩo
  have hgrad0 : inner ℝ (projTan (outwardNormal Ω x₀) ((2 : ℝ) • sphereNormalVec Ω x₀ r)) e = 0 :=
    (lemma_4_2_signedBallCurvature_isC1OnFrontier hn hr hΩ).inner_eq_zero_of_const
      hΩ_c1 hconst hx₀ e
  have hident := lemma_4_2_signedBallCurvature_inner_tangentialGradient hΩo.measurableSet
    (by rw [real_inner_comm]; exact hnorm_orth) (r := r)
  have hss0 : signedSphereNormalIntegral Ω x₀ e r = 0 := by linarith
  rw [signedSphereNormalIntegral_eq_neg_two_mul hΩo.measurableSet x₀ e r] at hss0
  have hsn0 : sphereNormalIntegral Ω x₀ e r = 0 := by linarith
  rw [sphereNormalIntegral_def] at hsn0
  have hint_Ω : ∫ θ : Metric.sphere (0 : Euc n) 1,
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
        inner ℝ e (θ : Euc n) ∂volume.toSphere = 0 :=
    (mul_eq_zero.mp hsn0).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ hr.ne'))
  let reflIso : Euc n ≃ₗᵢ[ℝ] Euc n := reflectLinearEquiv e he
  let reflSphere : Metric.sphere (0 : Euc n) 1 ≃ᵐ Metric.sphere (0 : Euc n) 1 :=
    { toFun := Subtype.map reflIso fun x hx ↦ by simpa using hx
      invFun := Subtype.map reflIso fun x hx ↦ by simpa using hx
      left_inv := fun θ ↦ Subtype.ext (by simp [reflIso, reflectLinear_reflectLinear he])
      right_inv := fun θ ↦ Subtype.ext (by simp [reflIso, reflectLinear_reflectLinear he])
      measurable_toFun :=
        (reflIso.continuous.comp continuous_subtype_val).measurable.subtype_mk
      measurable_invFun :=
        (reflIso.continuous.comp continuous_subtype_val).measurable.subtype_mk }
  have hmp : MeasurePreserving reflSphere volume.toSphere volume.toSphere := by
    refine ⟨reflSphere.measurable, ?_⟩
    have hmap := LinearIsometryEquiv.map_toSphere reflIso (volume : Measure (Euc n))
    rwa [reflIso.measurePreserving.map_eq] at hmap
  have hRx₀ : R x₀ = x₀ := (reflectHyperplane_eq_self_iff he l x₀).mpr hx₀_eq
  have hint_RΩ : ∫ θ : Metric.sphere (0 : Euc n) 1,
      (R '' Ω).indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
        inner ℝ e (θ : Euc n) ∂volume.toSphere = 0 := by
    have hch :
        ∫ θ : Metric.sphere (0 : Euc n) 1,
          Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (reflSphere θ : Euc n)) *
            inner ℝ e (reflSphere θ : Euc n) ∂volume.toSphere = 0 := by
      rw [hmp.integral_comp' (g := fun θ : Metric.sphere (0 : Euc n) 1 ↦
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
          inner ℝ e (θ : Euc n)) (f := reflSphere)]
      exact hint_Ω
    have hfun : ∀ θ : Metric.sphere (0 : Euc n) 1,
        Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (reflSphere θ : Euc n)) *
          inner ℝ e (reflSphere θ : Euc n) =
        -((R '' Ω).indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
          inner ℝ e (θ : Euc n)) := fun θ ↦ by
      have hrefl_val : (reflSphere θ : Euc n) = reflectLinear e (θ : Euc n) :=
        reflectLinearEquiv_apply e he (θ : Euc n)
      have hpt : x₀ + r • reflectLinear e (θ : Euc n) = R (x₀ + r • (θ : Euc n)) := by
        have hsub : R (x₀ + r • (θ : Euc n)) - R x₀ = reflectLinear e (r • (θ : Euc n)) := by
          simpa only [add_sub_cancel_left] using
            reflectHyperplane_sub_eq_reflectLinear e l (x₀ + r • (θ : Euc n)) x₀
        rw [hRx₀, reflectLinear_smul] at hsub
        exact (eq_add_of_sub_eq' hsub).symm
      have hmem : R (x₀ + r • (θ : Euc n)) ∈ Ω ↔ x₀ + r • (θ : Euc n) ∈ R '' Ω :=
        (mem_reflect_image_iff he l Ω (x₀ + r • (θ : Euc n))).symm
      have hinner : inner ℝ e (reflectLinear e (θ : Euc n)) = -inner ℝ e (θ : Euc n) := by
        rw [real_inner_comm, inner_reflectLinear he, real_inner_comm]
      rw [hrefl_val, hpt, hinner]
      by_cases hm : x₀ + r • (θ : Euc n) ∈ R '' Ω
      · simp [hm, hmem.mpr hm]
      · simp [hm, mt hmem.mp hm]
    simp_rw [hfun, integral_neg] at hch
    linarith
  have hint_aux : ∀ {A : Set (Euc n)}, MeasurableSet A →
      Integrable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
        A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
          inner ℝ e (θ : Euc n)) volume.toSphere := fun {A} hA ↦ by
    have hcont : Continuous (fun θ : Metric.sphere (0 : Euc n) 1 ↦ x₀ + r • (θ : Euc n)) :=
      continuous_const.add (continuous_subtype_val.const_smul r)
    have hmeas : Measurable (fun θ : Metric.sphere (0 : Euc n) 1 ↦
        A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) *
          inner ℝ e (θ : Euc n)) :=
      ((measurable_const.indicator hA).comp hcont.measurable).mul
        (continuous_const.inner continuous_subtype_val).measurable
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun θ ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : |A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n))| ≤ 1 := by
      by_cases hm : x₀ + r • (θ : Euc n) ∈ A <;> simp [hm]
    have h2 : |inner ℝ e (θ : Euc n)| ≤ 1 := by
      calc |inner ℝ e (θ : Euc n)| ≤ ‖e‖ * ‖(θ : Euc n)‖ := abs_real_inner_le_norm _ _
        _ = 1 := by rw [he, norm_eq_of_mem_sphere θ, mul_one]
    nlinarith [abs_nonneg (A.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n))),
      abs_nonneg (inner ℝ e (θ : Euc n))]
  let h : Metric.sphere (0 : Euc n) 1 → ℝ := fun θ ↦
    ((R '' Ω).indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) -
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n))) *
      inner ℝ e (θ : Euc n)
  have heq_h : h = fun θ : Metric.sphere (0 : Euc n) 1 ↦
      (R '' Ω).indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) -
      Ω.indicator (fun _ ↦ (1 : ℝ)) (x₀ + r • (θ : Euc n)) * inner ℝ e (θ : Euc n) := by
    ext θ; dsimp only [h]; ring
  have hh_int : Integrable h volume.toSphere := by
    rw [heq_h]; exact (hint_aux hRΩo.measurableSet).sub (hint_aux hΩo.measurableSet)
  have hh_integral : ∫ θ, h θ ∂volume.toSphere = 0 := by
    rw [heq_h, integral_sub (hint_aux hRΩo.measurableSet) (hint_aux hΩo.measurableSet),
      hint_RΩ, hint_Ω, sub_self]
  have hh_nonneg : ∀ θ, 0 ≤ h θ := fun θ ↦ by
    dsimp only [h]
    by_cases h1 : x₀ + r • (θ : Euc n) ∈ R '' Ω <;> by_cases h2 : x₀ + r • (θ : Euc n) ∈ Ω
    · simp [h1, h2]
    · simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero, one_mul]
      have hgt := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).2 _ ⟨h1, h2⟩
      rw [inner_add_left, real_inner_smul_left, hx₀_eq, real_inner_comm] at hgt
      nlinarith
    · simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub, neg_mul, one_mul]
      have hlt := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).1 _ ⟨h2, h1⟩
      rw [inner_add_left, real_inner_smul_left, hx₀_eq, real_inner_comm] at hlt
      nlinarith
    · simp [h1, h2]
  have hh_ae0 : h =ᵐ[volume.toSphere] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hh_nonneg) hh_int).mp hh_integral
  have hsub : {θ : Metric.sphere (0 : Euc n) 1 | x₀ + r • (θ : Euc n) ∈ Ω \ (R '' Ω)} ⊆
      {θ | h θ ≠ 0} := fun θ ⟨hΩm, hRΩm⟩ ↦ by
    have hlt := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).1 _ ⟨hΩm, hRΩm⟩
    rw [inner_add_left, real_inner_smul_left, hx₀_eq, real_inner_comm] at hlt
    have hne : inner ℝ e (θ : Euc n) < 0 := by nlinarith
    change h θ ≠ 0
    simp only [h, Set.indicator_of_notMem hRΩm, Set.indicator_of_mem hΩm, zero_sub, neg_mul,
      one_mul]
    linarith
  exact measure_mono_null hsub (ae_iff.mp hh_ae0)

private lemma exists_interior_touch_of_boundary_tangency (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) {x₀ : Euc n} (hx₀ : x₀ ∈ frontier Ω)
    (hx₀_eq : inner ℝ x₀ e = criticalMovingParam Ω e)
    (hnorm_orth : inner ℝ (outwardNormal Ω x₀) e = 0) :
    ∃ w₀ ∈ frontier Ω, inner ℝ w₀ e < criticalMovingParam Ω e ∧
      reflectHyperplane e (criticalMovingParam Ω e) w₀ ∈ frontier Ω := by
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  have hnull : volume.toSphere {θ : Metric.sphere (0 : Euc n) 1 |
      x₀ + r • (θ : Euc n) ∈ Ω \ (R '' Ω)} = 0 :=
    toSphere_sdiff_eq_zero_of_boundary_tangency hn hr hΩ hconst he hx₀ hx₀_eq hnorm_orth
  have hΩ' := hΩ
  rw [hasUniformC1GraphBoundary_def] at hΩ'
  obtain ⟨hΩo, _, _, δ, hδ, M, hM0, hM1, hgraph⟩ := hΩ'
  obtain ⟨ν, hν, f, hfcd, hf0, hfgrad0, hfproj, hfgrad, hflt, hfeq⟩ := hgraph x₀ hx₀
  have hRpos : 0 < r + δ := by linarith
  have hνe : inner ℝ ν e = 0 :=
    (outwardNormal_eq_of_graph hRpos hx₀ hν hfcd hfgrad0 hflt hfeq) ▸ hnorm_orth
  have hν2 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have he2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hne_norm : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hne_orth : inner ℝ (-e) ν = 0 := by rw [inner_neg_left, real_inner_comm, hνe, neg_zero]
  obtain ⟨t_r, ht_r, hnorm_tr, hfr_le, _⟩ :=
    exists_frontier_sphere_point_along_unit hr hδ hM0 hM1 hν hne_norm hne_orth hfcd hf0 hfproj
      hfgrad hfeq
  have htr_pos : 0 < t_r := ht_r.1
  set b : ℝ := f (t_r • (-e))
  set w₀ : Euc n := x₀ + t_r • (-e) + b • ν
  set u₀ : Euc n := w₀ - x₀
  have hu₀_eq : u₀ = t_r • (-e) + b • ν := by simp only [u₀, w₀]; abel
  have hu₀_norm : ‖u₀‖ = r := hnorm_tr
  have hw₀_fr : w₀ ∈ frontier Ω := (hfr_le t_r ⟨htr_pos.le, le_rfl⟩).1
  have hw₀_lt : inner ℝ w₀ e < l := by
    have hinner : inner ℝ w₀ e = l - t_r := by
      simp only [w₀, inner_add_left, real_inner_smul_left, inner_neg_left, he2, hνe, hx₀_eq]; ring
    linarith
  have hpyth : t_r ^ 2 + b ^ 2 = r ^ 2 := by
    have hsq : ‖u₀‖ ^ 2 = t_r ^ 2 + b ^ 2 := by
      rw [hu₀_eq, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        hne_norm, hν, mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left,
        real_inner_smul_right, hne_orth, mul_zero, mul_zero, mul_zero, add_zero]
    rw [hu₀_norm] at hsq; exact hsq.symm
  have hball_tv : t_r • (-e) ∈ Metric.ball (0 : Euc n) (r + δ) := by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos htr_pos,
      hne_norm, mul_one]
    linarith [ht_r.2]
  have hb_le : |b| ≤ M * t_r := by
    have h := abs_le_of_norm_gradient_le hRpos hfcd hf0 hfgrad hball_tv
    rwa [norm_smul, Real.norm_eq_abs, abs_of_pos htr_pos, hne_norm, mul_one] at h
  -- Perturb `u₀` inward along `-ν` and reproject onto `sphere x₀ r`.
  let q : ℝ → ℝ := fun η ↦ r ^ 2 - 2 * b * η + η ^ 2
  let s : ℝ → ℝ := fun η ↦ r / Real.sqrt (q η)
  let w : ℝ → Euc n := fun η ↦ x₀ + s η • (u₀ - η • ν)
  let h : ℝ → ℝ := fun η ↦ s η * (b - η) - f (s η • (t_r • (-e)))
  have hu₀ν : inner ℝ u₀ ν = b := by
    rw [hu₀_eq, inner_add_left, real_inner_smul_left, hne_orth, mul_zero, zero_add,
      real_inner_smul_left, hν2, mul_one]
  have hq_norm_sq : ∀ η : ℝ, ‖u₀ - η • ν‖ ^ 2 = q η := fun η ↦ by
    rw [norm_sub_sq_real, hu₀_norm, real_inner_smul_right, hu₀ν, norm_smul, Real.norm_eq_abs,
      hν, mul_one, sq_abs]
    dsimp only [q]; ring
  have hq0 : q 0 = r ^ 2 := by simp [q]
  have hs0 : s 0 = 1 := by simp only [s, hq0, Real.sqrt_sq hr.le, div_self hr.ne']
  have hq_deriv : HasDerivAt q (-2 * b) 0 := by
    have h1 : HasDerivAt (fun η : ℝ ↦ r ^ 2 - 2 * b * η) (-(2 * b)) 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) (r ^ 2)).fun_sub
        ((hasDerivAt_id (0 : ℝ)).const_mul (2 * b))
    have h2 : HasDerivAt (fun η : ℝ ↦ η ^ 2) 0 0 := by simpa using hasDerivAt_pow 2 (0 : ℝ)
    simpa [q] using h1.fun_add h2
  have hsqrt_deriv : HasDerivAt (fun η ↦ Real.sqrt (q η)) (-b / r) 0 := by
    have hd := hq_deriv.sqrt (by rw [hq0]; positivity)
    rw [hq0, Real.sqrt_sq hr.le] at hd
    have heq_d : (-2 * b) / (2 * r) = -b / r := by field_simp [hr.ne']
    rwa [heq_d] at hd
  have hs_deriv : HasDerivAt s (b / r ^ 2) 0 := by
    have hd := (hasDerivAt_const (0 : ℝ) r).fun_div hsqrt_deriv
      (by rw [hq0, Real.sqrt_sq hr.le]; exact hr.ne')
    rw [hq0, Real.sqrt_sq hr.le] at hd
    have heq_d : (0 * r - r * (-b / r)) / r ^ 2 = b / r ^ 2 := by field_simp [hr.ne']; ring
    rwa [heq_d] at hd
  have hh_deriv : HasDerivAt h
      (b ^ 2 / r ^ 2 - 1 - (b / r ^ 2) * inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))) 0 := by
    have h1 : HasDerivAt (fun η ↦ s η * (b - η)) (b ^ 2 / r ^ 2 - 1) 0 := by
      have hsub : HasDerivAt (fun η : ℝ ↦ b - η) (-1) 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) b).fun_sub (hasDerivAt_id (0 : ℝ))
      have hmul := hs_deriv.fun_mul hsub
      rw [hs0] at hmul
      have heq_d : b / r ^ 2 * (b - 0) + 1 * (-1) = b ^ 2 / r ^ 2 - 1 := by ring
      rwa [heq_d] at hmul
    have h2 : HasDerivAt (fun η ↦ f (s η • (t_r • (-e))))
        ((b / r ^ 2) * inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))) 0 := by
      have hf_at : HasFDerivAt f (InnerProductSpace.toDual ℝ (Euc n) (gradient f (t_r • (-e))))
          (s 0 • (t_r • (-e))) := by
        rw [hs0, one_smul]
        exact hasGradientAt_iff_hasFDerivAt.mp
          ((hfcd.differentiableOn one_ne_zero _ hball_tv).differentiableAt
            (Metric.isOpen_ball.mem_nhds hball_tv)).hasGradientAt
      have hray : HasDerivAt (fun η ↦ s η • (t_r • (-e))) ((b / r ^ 2) • (t_r • (-e))) 0 :=
        hs_deriv.smul_const (t_r • (-e))
      simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply,
        real_inner_smul_right] using hf_at.comp_hasDerivAt 0 hray
    exact h1.fun_sub h2
  have hh0 : h 0 = 0 := by simp [h, hs0, b]
  have hh_deriv_neg :
      b ^ 2 / r ^ 2 - 1 - (b / r ^ 2) * inner ℝ (gradient f (t_r • (-e))) (t_r • (-e)) < 0 := by
    have hg : |inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))| ≤ M * t_r := by
      calc |inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))|
          ≤ ‖gradient f (t_r • (-e))‖ * ‖t_r • (-e)‖ := abs_real_inner_le_norm _ _
        _ ≤ M * (t_r * 1) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos htr_pos, hne_norm]
            exact mul_le_mul (hfgrad _ hball_tv) le_rfl (by positivity) hM0
        _ = M * t_r := by ring
    have hterm : |(b / r ^ 2) * inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))| ≤
        M ^ 2 * t_r ^ 2 / r ^ 2 := by
      rw [abs_mul, abs_div, abs_of_pos (sq_pos_of_pos hr)]
      calc |b| / r ^ 2 * |inner ℝ (gradient f (t_r • (-e))) (t_r • (-e))|
          ≤ (M * t_r / r ^ 2) * (M * t_r) :=
            mul_le_mul (div_le_div_of_nonneg_right hb_le (sq_nonneg r)) hg
              (abs_nonneg _) (by positivity)
        _ = M ^ 2 * t_r ^ 2 / r ^ 2 := by ring
    have hmain : b ^ 2 / r ^ 2 - 1 = -(t_r ^ 2 / r ^ 2) := by
      field_simp [hr.ne']; linarith [hpyth]
    have hsplit : (1 - M ^ 2) * t_r ^ 2 / r ^ 2 = t_r ^ 2 / r ^ 2 - M ^ 2 * t_r ^ 2 / r ^ 2 := by
      ring
    have hpos : 0 < (1 - M ^ 2) * t_r ^ 2 / r ^ 2 := by
      have : 0 < 1 - M ^ 2 := by nlinarith
      positivity
    have habs_lo := (abs_le.mp hterm).1
    linarith
  have hev_hneg : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), h η < 0 := by
    have hev1 := hh_deriv.tendsto_slope_zero_right.eventually (gt_mem_nhds hh_deriv_neg)
    filter_upwards [hev1, self_mem_nhdsWithin] with η hη hη_pos
    have hpos : (0 : ℝ) < η := hη_pos
    simp only [zero_add, hh0, sub_zero, smul_eq_mul] at hη
    nlinarith [inv_pos.mpr hpos]
  have hev_qpos : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), 0 < q η :=
    (hq_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by rw [hq0]; positivity))
  have hev_mem_cl : ∀ᶠ η : ℝ in 𝓝[>] (0 : ℝ), w η ∈ closure (R '' Ω) := by
    filter_upwards [hev_hneg, hev_qpos] with η hhη hqη
    have hnorm_u : ‖u₀ - η • ν‖ = Real.sqrt (q η) := by
      rw [← hq_norm_sq η, Real.sqrt_sq (norm_nonneg _)]
    have hu_pos : 0 < ‖u₀ - η • ν‖ := by rw [hnorm_u]; exact Real.sqrt_pos.mpr hqη
    have hw_sub : w η - x₀ = s η • (u₀ - η • ν) := by simp only [w]; abel
    have hw_norm : ‖w η - x₀‖ = r := by
      rw [hw_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr (Real.sqrt_pos.mpr hqη)),
        hnorm_u, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hqη).ne']
    have hw_Ω : w η ∈ Ω := by
      refine (hflt (w η) (by rw [Metric.mem_ball, dist_eq_norm, hw_norm]; linarith)).mpr ?_
      have hinner : inner ℝ (w η - x₀) ν = s η * (b - η) := by
        rw [hw_sub, real_inner_smul_left, inner_sub_left, hu₀ν, real_inner_smul_left, hν2, mul_one]
      have hproj : projTan ν (w η - x₀) = s η • (t_r • (-e)) := by
        rw [projTan_def, hinner, hw_sub, hu₀_eq]; module
      rw [hinner, ← hfproj (w η - x₀), hproj]
      linarith
    let θ_η : Metric.sphere (0 : Euc n) 1 :=
      ⟨‖u₀ - η • ν‖⁻¹ • (u₀ - η • ν), by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']⟩
    have hw_eq : w η = x₀ + r • (θ_η : Euc n) := by
      simp only [w, θ_η, s, ← hnorm_u, div_eq_mul_inv, smul_smul]
    rw [_root_.mem_closure_iff]
    intro V hV hwV
    let U : Set (Metric.sphere (0 : Euc n) 1) := {θ | x₀ + r • (θ : Euc n) ∈ Ω ∩ V}
    have hU_open : IsOpen U :=
      (hΩo.inter hV).preimage (continuous_const.add (continuous_subtype_val.const_smul r))
    have hU_ne : U.Nonempty :=
      ⟨θ_η, by change x₀ + r • (θ_η : Euc n) ∈ Ω ∩ V; rw [← hw_eq]; exact ⟨hw_Ω, hwV⟩⟩
    have hU_pos : 0 < volume.toSphere U := toSphere_pos_of_isOpen_nonempty hU_open hU_ne
    have hnot_sub : ¬ (U ⊆ {θ : Metric.sphere (0 : Euc n) 1 |
        x₀ + r • (θ : Euc n) ∈ Ω \ (R '' Ω)}) := fun hsub ↦ by
      have hle : volume.toSphere U ≤ volume.toSphere
          {θ : Metric.sphere (0 : Euc n) 1 | x₀ + r • (θ : Euc n) ∈ Ω \ (R '' Ω)} :=
        measure_mono hsub
      rw [hnull] at hle; exact not_lt_of_ge hle hU_pos
    obtain ⟨θ', hθ'U, hθ'not⟩ := Set.not_subset.mp hnot_sub
    exact ⟨x₀ + r • (θ' : Euc n), hθ'U.2, by by_contra hnot; exact hθ'not ⟨hθ'U.1, hnot⟩⟩
  have hw_tendsto : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 w₀) := by
    have hcont : ContinuousAt w 0 :=
      continuousAt_const.add
        (hs_deriv.continuousAt.smul
          (continuousAt_const.sub (continuousAt_id.smul continuousAt_const)))
    have hw0 : w 0 = w₀ := by simp [w, hs0, u₀]
    rw [← hw0]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hw₀_clR : w₀ ∈ closure (R '' Ω) := isClosed_closure.mem_of_tendsto hw_tendsto hev_mem_cl
  have hw₀_notR : w₀ ∉ R '' Ω := fun hmem ↦ by
    have hnotΩ : w₀ ∉ Ω := fun hΩm ↦ hw₀_fr.2 (hΩo.interior_eq.symm ▸ hΩm)
    have hgt := (hΩ_c1.sdiff_reflectHyperplane_subset_lt_critical he).2 w₀ ⟨hmem, hnotΩ⟩
    linarith
  have hRw₀_fr : R w₀ ∈ frontier Ω :=
    (mem_frontier_reflect_iff he l Ω w₀).mp ⟨hw₀_clR, fun hint ↦ hw₀_notR (interior_subset hint)⟩
  exact ⟨w₀, hw₀_fr, hw₀_lt, hRw₀_fr⟩

end StepB

/-! ### 4. Core Step C — Clopen local-symmetry set and Theorem 1.4 -/

section MainTheorems

variable {n : ℕ}

private lemma isClosed_localSymmSet {r : ℝ} (hr : 0 < r)
    {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) :
    let l := criticalMovingParam Ω e
    let R := reflectHyperplane e l
    let Z := {z ∈ frontier Ω | ∃ ρ > 0, Ω ∩ Metric.ball z ρ = (R '' Ω) ∩ Metric.ball z ρ}
    IsClosed Z := by
  intro l R Z
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  have hZ_sub_fr : Z ⊆ frontier Ω := fun _ hz ↦ hz.1
  have hZ_sub_frR : Z ⊆ frontier (R '' Ω) := fun p ⟨hp, ρ, hρ, heq⟩ ↦
    mem_frontier_of_inter_eq Metric.isOpen_ball (Metric.mem_ball_self hρ) heq hp
  have hZ_symm : ∀ p ∈ Z, R p ∈ Z := localSymmSet_symm he l Ω
  have hWc : IsClosed (frontier Ω \ Z) := isClosed_frontier_sdiff_localSymmSet e l Ω
  rw [← closure_subset_iff_isClosed]
  intro z hz_cl
  have hz_fr : z ∈ frontier Ω := isClosed_frontier.closure_subset_iff.mpr hZ_sub_fr hz_cl
  have hz_frR : z ∈ frontier (R '' Ω) := isClosed_frontier.closure_subset_iff.mpr hZ_sub_frR hz_cl
  have hRz_fr : R z ∈ frontier Ω := (mem_frontier_reflect_iff he l Ω z).mp hz_frR
  rcases lt_trichotomy (inner ℝ z e) l with hlt | heq_l | hgt
  · exact ⟨hz_fr, exists_local_symm_of_interior_touch hr hΩ hconst he hz_fr hlt hRz_fr⟩
  · -- Case `inner ℝ z e = l`: `outwardNormal Ω z ⊥ e`, propagate symmetry across half-disk `U⁻`.
    have hRz_eq : R z = z := (reflectHyperplane_eq_self_iff he l z).mpr heq_l
    have hnorm_orth : inner ℝ (outwardNormal Ω z) e = 0 := by
      obtain ⟨u, huZ, hu_tend⟩ := mem_closure_iff_seq_limit.mp hz_cl
      have hu_fr : ∀ k, u k ∈ frontier Ω := fun k ↦ hZ_sub_fr (huZ k)
      have hRu_fr : ∀ k, R (u k) ∈ frontier Ω := fun k ↦ hZ_sub_fr (hZ_symm (u k) (huZ k))
      have hnorm_eq : ∀ k, outwardNormal Ω (u k) = reflectLinear e (outwardNormal Ω (R (u k))) :=
        fun k ↦ by
          obtain ⟨_, ρ, hρ, heq⟩ := huZ k
          have h1 := outwardNormal_eq_of_inter_eq hΩ_c1 Metric.isOpen_ball
            (Metric.mem_ball_self hρ) heq (hu_fr k)
          have h2 := outwardNormal_reflectHyperplane hΩ_c1 he l (hRu_fr k)
          rw [show reflectHyperplane e l (R (u k)) = u k from
            reflectHyperplane_involutive he l (u k)] at h2
          exact h1.trans h2
      have hcont_ν := continuousOn_outwardNormal hΩ_c1
      have hlim1 : Tendsto (fun k ↦ outwardNormal Ω (u k)) atTop (𝓝 (outwardNormal Ω z)) :=
        (hcont_ν z hz_fr).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu_tend
            (Eventually.of_forall hu_fr))
      have hRu_tend : Tendsto (fun k ↦ R (u k)) atTop (𝓝 z) := by
        rw [← hRz_eq]
        exact (isometry_reflectHyperplane he l).continuous.continuousAt.tendsto.comp hu_tend
      have hlim2 : Tendsto (fun k ↦ reflectLinear e (outwardNormal Ω (R (u k)))) atTop
          (𝓝 (reflectLinear e (outwardNormal Ω z))) :=
        (isometry_reflectLinear he).continuous.continuousAt.tendsto.comp
          ((hcont_ν z hz_fr).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hRu_tend
              (Eventually.of_forall hRu_fr)))
      have heq_lim : outwardNormal Ω z = reflectLinear e (outwardNormal Ω z) :=
        tendsto_nhds_unique hlim1 (by simpa only [← hnorm_eq] using hlim2)
      have hinner := congrArg (fun v ↦ inner ℝ v e) heq_lim
      rw [inner_reflectLinear he] at hinner; linarith
    have hΩ' := hΩ
    rw [hasUniformC1GraphBoundary_def] at hΩ'
    obtain ⟨_, _, _, δ, hδ, M, hM0, hM1, hgraph⟩ := hΩ'
    obtain ⟨ν, hν, f, hfcd, hf0, hfgrad0, hfproj, hfgrad, hflt, hfeq⟩ := hgraph z hz_fr
    have hRpos : 0 < r + δ := by linarith
    have hνe : inner ℝ ν e = 0 :=
      (outwardNormal_eq_of_graph hRpos hz_fr hν hfcd hfgrad0 hflt hfeq) ▸ hnorm_orth
    have hν2 : inner ℝ ν ν = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
    have he2 : inner ℝ e e = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
    have hrefl_ν : reflectLinear e ν = ν := by simp [reflectLinear_def, hνe]
    have hinner_refl_ν : ∀ u : Euc n, inner ℝ (reflectLinear e u) ν = inner ℝ u ν := fun u ↦ by
      rw [reflectLinear_def, inner_sub_left, real_inner_smul_left, real_inner_comm ν e, hνe,
        mul_zero, sub_zero]
    set ρ₁ : ℝ := (r + δ) / (2 * (1 + M))
    have hρ₁_pos : 0 < ρ₁ := by dsimp only [ρ₁]; positivity
    have hρ₁_lt : ρ₁ < r + δ := div_lt_self hRpos (by linarith)
    let Φ : Euc n → Euc n := fun w ↦ z + w + f w • ν
    have hΦ_props : ∀ w : Euc n, inner ℝ w ν = 0 → ‖w‖ < ρ₁ →
        Φ w ∈ Metric.ball z (r + δ) ∧ Φ w ∈ frontier Ω ∧
        inner ℝ (Φ w) e = l + inner ℝ w e := fun w hwν hwn ↦ by
      have hfw : |f w| ≤ M * ‖w‖ :=
        abs_le_of_norm_gradient_le hRpos hfcd hf0 hfgrad
          (by rw [Metric.mem_ball, dist_zero_right]; linarith)
      have hsub : Φ w - z = w + f w • ν := by simp only [Φ]; abel
      have hball : Φ w ∈ Metric.ball z (r + δ) := by
        rw [Metric.mem_ball, dist_eq_norm]
        calc ‖Φ w - z‖ = ‖w + f w • ν‖ := by rw [hsub]
          _ ≤ ‖w‖ + |f w| := by
              calc ‖w + f w • ν‖ ≤ ‖w‖ + ‖f w • ν‖ := norm_add_le _ _
                _ = ‖w‖ + |f w| := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one]
          _ ≤ (1 + M) * ‖w‖ := by linarith
          _ < (1 + M) * ρ₁ := mul_lt_mul_of_pos_left hwn (by linarith)
          _ = (r + δ) / 2 := by dsimp only [ρ₁]; field_simp [show (1 + M) ≠ 0 by linarith]
          _ < r + δ := by linarith
      have hfr : Φ w ∈ frontier Ω := by
        refine (hfeq (Φ w) hball).mpr ?_
        have hinner : inner ℝ (Φ w - z) ν = f w := by
          rw [hsub, inner_add_left, hwν, zero_add, real_inner_smul_left, hν2, mul_one]
        have hproj : projTan ν (Φ w - z) = w := by rw [projTan_def, hinner, hsub]; abel
        rw [hinner, ← hfproj (Φ w - z), hproj]
      exact ⟨hball, hfr, by
        simp only [Φ, inner_add_left, real_inner_smul_left, heq_l, hνe, mul_zero, add_zero]⟩
    let Uminus : Set (Euc n) := {w | inner ℝ w ν = 0 ∧ ‖w‖ < ρ₁ ∧ inner ℝ w e < 0}
    have hU_preconn : IsPreconnected Uminus := by
      have h1 : Convex ℝ {w : Euc n | inner ℝ w ν = 0} := fun x hx y hy a b _ _ _ ↦ by
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy, mul_zero, mul_zero,
          add_zero]
      have h2 : Convex ℝ {w : Euc n | ‖w‖ < ρ₁} := by
        simpa [Metric.ball, dist_zero_right] using convex_ball (0 : Euc n) ρ₁
      have h3 : Convex ℝ {w : Euc n | inner ℝ w e < 0} := fun x hx y hy a b ha hb hab ↦ by
        simp only [mem_ofPred_eq] at hx hy ⊢
        rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
        rcases ha.eq_or_lt with rfl | _
        · have hb1 : b = 1 := by linarith
          rw [hb1]; linarith
        · nlinarith
      have heqU : Uminus = {w : Euc n | inner ℝ w ν = 0} ∩
          ({w : Euc n | ‖w‖ < ρ₁} ∩ {w : Euc n | inner ℝ w e < 0}) := by
        ext w; simp only [Uminus, mem_inter_iff, mem_ofPred_eq]
      rw [heqU]
      exact (h1.inter (h2.inter h3)).isPreconnected
    -- Find at least one point in `Uminus` mapped into `Z`.
    have hU_hit : (Uminus ∩ Φ ⁻¹' Z).Nonempty := by
      obtain ⟨z₀, hz₀_ball, hz₀_Z⟩ :=
        _root_.mem_closure_iff.mp hz_cl (Metric.ball z ρ₁) Metric.isOpen_ball
          (Metric.mem_ball_self hρ₁_pos)
      set w₀ : Euc n := projTan ν (z₀ - z)
      have hw₀_ν : inner ℝ w₀ ν = 0 := inner_projTan_self hν _
      have hw₀_norm : ‖w₀‖ < ρ₁ :=
        (norm_projTan_le hν _).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz₀_ball)
      have hz₀_ball' : z₀ ∈ Metric.ball z (r + δ) := by
        rw [Metric.mem_ball] at hz₀_ball ⊢; linarith
      have hΦw₀ : Φ w₀ = z₀ := by
        have heq_f : inner ℝ (z₀ - z) ν = f w₀ := by
          rw [(hfeq z₀ hz₀_ball').mp (hZ_sub_fr hz₀_Z), ← hfproj (z₀ - z)]
        rw [show Φ w₀ = z + w₀ + f w₀ • ν from rfl, ← heq_f,
          show w₀ = projTan ν (z₀ - z) from rfl, projTan_def]
        abel
      rcases lt_trichotomy (inner ℝ w₀ e) 0 with hw₀_lt | hw₀_eq | hw₀_gt
      · exact ⟨w₀, ⟨hw₀_ν, hw₀_norm, hw₀_lt⟩, by rwa [mem_preimage, hΦw₀]⟩
      · obtain ⟨_, ρ₀, hρ₀, heq₀⟩ := hz₀_Z
        have hΦ_cont : ContinuousAt Φ w₀ := by
          have hw₀_b : w₀ ∈ Metric.ball (0 : Euc n) (r + δ) := by
            rw [Metric.mem_ball, dist_zero_right]; linarith
          have hfc := (hfcd.continuousOn w₀ hw₀_b).continuousAt (Metric.isOpen_ball.mem_nhds hw₀_b)
          exact (continuousAt_const.add continuousAt_id).add (hfc.smul continuousAt_const)
        obtain ⟨η₁, hη₁, hη₁_ball⟩ := Metric.continuousAt_iff.mp hΦ_cont ρ₀ hρ₀
        set η : ℝ := min ((ρ₁ - ‖w₀‖) / 2) (η₁ / 2)
        have hη_pos : 0 < η := lt_min (by linarith) (by linarith)
        set w₁ : Euc n := w₀ - η • e
        have hw₁_ν : inner ℝ w₁ ν = 0 := by
          rw [inner_sub_left, hw₀_ν, real_inner_smul_left, real_inner_comm ν e, hνe, mul_zero,
            sub_zero]
        have hw₁_norm : ‖w₁‖ < ρ₁ := by
          calc ‖w₁‖ ≤ ‖w₀‖ + ‖η • e‖ := norm_sub_le _ _
            _ = ‖w₀‖ + η := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη_pos, he, mul_one]
            _ ≤ ‖w₀‖ + (ρ₁ - ‖w₀‖) / 2 := by linarith [min_le_left ((ρ₁ - ‖w₀‖) / 2) (η₁ / 2)]
            _ < ρ₁ := by linarith
        have hw₁_lt : inner ℝ w₁ e < 0 := by
          rw [inner_sub_left, hw₀_eq, real_inner_smul_left, he2, mul_one]; linarith
        have hΦw₁_ball : Φ w₁ ∈ Metric.ball z₀ ρ₀ := by
          rw [Metric.mem_ball, ← hΦw₀]
          apply hη₁_ball
          rw [dist_eq_norm, show w₁ - w₀ = -(η • e) by simp only [w₁]; abel, norm_neg, norm_smul,
            Real.norm_eq_abs, abs_of_pos hη_pos, he, mul_one]
          linarith [min_le_right ((ρ₁ - ‖w₀‖) / 2) (η₁ / 2)]
        have hΦw₁_Z : Φ w₁ ∈ Z :=
          ⟨(hΦ_props w₁ hw₁_ν hw₁_norm).2.1, ρ₀ - dist (Φ w₁) z₀, sub_pos.mpr hΦw₁_ball,
            inter_eq_of_subset heq₀ fun y hy ↦ by
              rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y (Φ w₁) z₀]⟩
        exact ⟨w₁, ⟨hw₁_ν, hw₁_norm, hw₁_lt⟩, hΦw₁_Z⟩
      · set w₁ : Euc n := reflectLinear e w₀
        have hw₁_ν : inner ℝ w₁ ν = 0 := by rw [hinner_refl_ν, hw₀_ν]
        have hw₁_norm : ‖w₁‖ < ρ₁ := by rw [norm_reflectLinear he]; exact hw₀_norm
        have hw₁_lt : inner ℝ w₁ e < 0 := by rw [inner_reflectLinear he]; linarith
        have hRz₀_Z : R z₀ ∈ Z := hZ_symm z₀ hz₀_Z
        have hRz₀_ball : R z₀ ∈ Metric.ball z (r + δ) := by
          rw [Metric.mem_ball, dist_eq_norm] at hz₀_ball' ⊢
          conv_lhs => rw [← hRz_eq]
          rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
          exact hz₀_ball'
        have hRz₀_sub : R z₀ - z = w₁ + f w₀ • ν := by
          conv_lhs => rw [← hRz_eq]
          rw [reflectHyperplane_sub_eq_reflectLinear, ← hΦw₀,
            show Φ w₀ - z = w₀ + f w₀ • ν by simp only [Φ]; abel,
            reflectLinear_add, reflectLinear_smul, hrefl_ν]
        have hΦw₁ : Φ w₁ = R z₀ := by
          have hproj : projTan ν (R z₀ - z) = w₁ := by
            rw [projTan_def, hRz₀_sub, inner_add_left, hw₁_ν, zero_add, real_inner_smul_left, hν2,
              mul_one]
            abel
          have hfw₁ : f w₁ = f w₀ := by
            have h1 := (hfeq (R z₀) hRz₀_ball).mp (hZ_sub_fr hRz₀_Z)
            rw [← hfproj (R z₀ - z), hproj, hRz₀_sub, inner_add_left, hw₁_ν, zero_add,
              real_inner_smul_left, hν2, mul_one] at h1
            exact h1.symm
          rw [show Φ w₁ = z + (w₁ + f w₁ • ν) by simp only [Φ]; abel, hfw₁, ← hRz₀_sub]; abel
        exact ⟨w₁, ⟨hw₁_ν, hw₁_norm, hw₁_lt⟩, by rwa [mem_preimage, hΦw₁]⟩
    -- Propagate `Φ w ∈ Z` across the connected half-disk `Uminus`.
    have hU_all : ∀ w ∈ Uminus, Φ w ∈ Z := by
      have hΦ_contOn : ContinuousOn Φ (Metric.ball 0 (r + δ)) :=
        (continuousOn_const.add continuousOn_id).add (hfcd.continuousOn.smul continuousOn_const)
      let u : Set (Euc n) := Metric.ball 0 (r + δ) ∩ Φ ⁻¹' (frontier Ω \ Z)ᶜ
      let v : Set (Euc n) := Metric.ball 0 (r + δ) ∩ Φ ⁻¹' (frontier (R '' Ω))ᶜ
      have hu_open : IsOpen u :=
        hΦ_contOn.isOpen_inter_preimage Metric.isOpen_ball hWc.isOpen_compl
      have hv_open : IsOpen v :=
        hΦ_contOn.isOpen_inter_preimage Metric.isOpen_ball isClosed_frontier.isOpen_compl
      have hU_sub_ball : Uminus ⊆ Metric.ball 0 (r + δ) := fun w hw ↦ by
        rw [Metric.mem_ball, dist_zero_right]; linarith [hw.2.1]
      have hcov : Uminus ⊆ u ∪ v := fun w hw ↦ by
        by_cases hmem : Φ w ∈ Z
        · exact Or.inl ⟨hU_sub_ball hw, fun hnot ↦ hnot.2 hmem⟩
        · refine Or.inr ⟨hU_sub_ball hw, fun hfrR ↦ hmem ?_⟩
          have hprops := hΦ_props w hw.1 hw.2.1
          exact ⟨hprops.2.1, exists_local_symm_of_interior_touch hr hΩ hconst he hprops.2.1
            (by linarith [hprops.2.2, hw.2.2]) ((mem_frontier_reflect_iff he l Ω (Φ w)).mp hfrR)⟩
      have hu_ne : (Uminus ∩ u).Nonempty := by
        obtain ⟨w, hwU, hwZ⟩ := hU_hit
        exact ⟨w, hwU, hU_sub_ball hwU, fun hnot ↦ hnot.2 hwZ⟩
      intro w hw
      by_contra hnotZ
      have hw_v : w ∈ v := (hcov hw).resolve_left fun hwu ↦
        hwu.2 ⟨(hΦ_props w hw.1 hw.2.1).2.1, hnotZ⟩
      obtain ⟨w', hw'U, hw'u, hw'v⟩ := hU_preconn u v hu_open hv_open hcov hu_ne ⟨w, hw, hw_v⟩
      have hw'Z : Φ w' ∈ Z := by
        by_contra hnot; exact hw'u.2 ⟨(hΦ_props w' hw'U.1 hw'U.2.1).2.1, hnot⟩
      exact hw'v.2 (hZ_sub_frR hw'Z)
    -- Deduce symmetry of `f` on the tangent disk of radius `ρ₁`.
    have hf_symm : ∀ w : Euc n, inner ℝ w ν = 0 → ‖w‖ < ρ₁ → f (reflectLinear e w) = f w := by
      have hneg_case : ∀ w : Euc n, inner ℝ w ν = 0 → ‖w‖ < ρ₁ → inner ℝ w e < 0 →
          f (reflectLinear e w) = f w := fun w hwν hwn hwe ↦ by
        have hRΦ_fr : R (Φ w) ∈ frontier Ω := hZ_sub_fr (hZ_symm (Φ w) (hU_all w ⟨hwν, hwn, hwe⟩))
        have hΦ_ball := (hΦ_props w hwν hwn).1
        have hRΦ_ball : R (Φ w) ∈ Metric.ball z (r + δ) := by
          rw [Metric.mem_ball, dist_eq_norm] at hΦ_ball ⊢
          conv_lhs => rw [← hRz_eq]
          rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
          exact hΦ_ball
        have hRΦ_sub : R (Φ w) - z = reflectLinear e w + f w • ν := by
          conv_lhs => rw [← hRz_eq]
          rw [reflectHyperplane_sub_eq_reflectLinear,
            show Φ w - z = w + f w • ν by simp only [Φ]; abel,
            reflectLinear_add, reflectLinear_smul, hrefl_ν]
        have hproj : projTan ν (R (Φ w) - z) = reflectLinear e w := by
          rw [projTan_def, hRΦ_sub, inner_add_left, hinner_refl_ν, hwν, zero_add,
            real_inner_smul_left, hν2, mul_one]
          abel
        have h1 := (hfeq (R (Φ w)) hRΦ_ball).mp hRΦ_fr
        rw [← hfproj (R (Φ w) - z), hproj, hRΦ_sub, inner_add_left, hinner_refl_ν, hwν, zero_add,
          real_inner_smul_left, hν2, mul_one] at h1
        exact h1.symm
      intro w hwν hwn
      rcases lt_trichotomy (inner ℝ w e) 0 with hlt | heq0 | hgt
      · exact hneg_case w hwν hwn hlt
      · simp [reflectLinear_def, heq0]
      · have h1 := hneg_case (reflectLinear e w) (by rw [hinner_refl_ν, hwν])
          (by rw [norm_reflectLinear he]; exact hwn) (by rw [inner_reflectLinear he]; linarith)
        rw [reflectLinear_reflectLinear he] at h1
        exact h1.symm
    -- Conclude local agreement on `Metric.ball z ρ₁`.
    refine ⟨hz_fr, ρ₁, hρ₁_pos, ?_⟩
    have hiff : ∀ y ∈ Metric.ball z ρ₁, y ∈ Ω ↔ y ∈ R '' Ω := fun y hyb ↦ by
      have hy_ball : y ∈ Metric.ball z (r + δ) := by
        rw [Metric.mem_ball] at hyb ⊢; linarith
      have hRy_ball : R y ∈ Metric.ball z (r + δ) := by
        rw [Metric.mem_ball, dist_eq_norm] at hy_ball ⊢
        conv_lhs => rw [← hRz_eq]
        rw [reflectHyperplane_sub_eq_reflectLinear, norm_reflectLinear he]
        exact hy_ball
      have hsub : R y - z = reflectLinear e (y - z) := by
        conv_lhs => rw [← hRz_eq]
        exact reflectHyperplane_sub_eq_reflectLinear e l y z
      have hinner : inner ℝ (R y - z) ν = inner ℝ (y - z) ν := by rw [hsub, hinner_refl_ν]
      have hproj : projTan ν (R y - z) = reflectLinear e (projTan ν (y - z)) := by
        symm
        rw [projTan_def, projTan_def, reflectLinear_sub, reflectLinear_smul, hrefl_ν, hsub,
          hinner_refl_ν]
      have hwn : ‖projTan ν (y - z)‖ < ρ₁ :=
        (norm_projTan_le hν _).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hyb)
      rw [mem_reflect_image_iff he l Ω y, hflt y hy_ball, hflt (R y) hRy_ball, hinner,
        ← hfproj (R y - z), hproj, hf_symm _ (inner_projTan_self hν _) hwn, hfproj (y - z)]
    ext y
    exact ⟨fun ⟨h1, hyb⟩ ↦ ⟨(hiff y hyb).mp h1, hyb⟩,
      fun ⟨h2, hyb⟩ ↦ ⟨(hiff y hyb).mpr h2, hyb⟩⟩
  · have hRz_lt : inner ℝ (R z) e < l := by rw [inner_reflectHyperplane he l z]; linarith
    have hRRz_fr : R (R z) ∈ frontier Ω := by
      rwa [show R (R z) = z from reflectHyperplane_involutive he l z]
    have hRz_Z : R z ∈ Z :=
      ⟨hRz_fr, exists_local_symm_of_interior_touch hr hΩ hconst he hRz_fr hRz_lt hRRz_fr⟩
    have hRRz := hZ_symm (R z) hRz_Z
    rwa [show R (R z) = z from reflectHyperplane_involutive he l z] at hRRz

private lemma reflectHyperplane_eq_self_of_const_signedBallCurvature (hn : 1 ≤ n)
    {r : ℝ} (hr : 0 < r) {Ω : Set (Euc n)} (hΩ : HasUniformC1GraphBoundary Ω r)
    (hconn : IsPreconnected Ω)
    {H₀ : ℝ} (hconst : ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀)
    {e : Euc n} (he : ‖e‖ = 1) :
    reflectHyperplane e (criticalMovingParam Ω e) '' Ω = Ω := by
  set l := criticalMovingParam Ω e
  set R := reflectHyperplane e l
  have hΩ_c1 : IsC1BoundedOpen n Ω := hΩ.isC1BoundedOpen hr
  let Z : Set (Euc n) :=
    {z ∈ frontier Ω | ∃ ρ > 0, Ω ∩ Metric.ball z ρ = (R '' Ω) ∩ Metric.ball z ρ}
  have hZne : Z.Nonempty := by
    rcases hΩ_c1.exists_critical_contact he with ⟨x₀, hint, hx₀_lt, hRx₀_fr⟩ | ⟨x₀, hbd⟩
    · rw [isInteriorCriticalTangency_iff] at hint
      exact ⟨x₀, hint.1.1,
        exists_local_symm_of_interior_touch hr hΩ hconst he hint.1.1 hx₀_lt hRx₀_fr⟩
    · rw [isBoundaryCriticalTangency_iff] at hbd
      obtain ⟨w₀, hw₀_fr, hw₀_lt, hRw₀_fr⟩ :=
        exists_interior_touch_of_boundary_tangency hn hr hΩ hconst he hbd.1.1 hbd.1.2 hbd.2
      exact ⟨w₀, hw₀_fr,
        exists_local_symm_of_interior_touch hr hΩ hconst he hw₀_fr hw₀_lt hRw₀_fr⟩
  exact reflectHyperplane_eq_self_of_clopen_local_symm (Z := Z) hΩ_c1 hconn he
    (fun _ hz ↦ hz.1) hZne (fun _ hz ↦ hz.2)
    (isClosed_localSymmSet hr hΩ hconst he)
    (isClosed_frontier_sdiff_localSymmSet e l Ω)
    (localSymmSet_symm he l Ω)

/-- Alexandrov rigidity for the constant indicator kernel $J = \chi_{B_r}$: a connected bounded
domain with uniform $C^1$-graph boundary at radius `r > 0` whose signed ball curvature
`signedBallCurvature r Ω` is constant on `frontier Ω` must be an open Euclidean ball. -/
theorem theorem_1_4_constant_kernel {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ H₀ : ℝ, ∀ x ∈ frontier Ω, signedBallCurvature r Ω x = H₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  rcases eq_or_lt_of_le hn with rfl | _
  · have hΩ' := hΩ
    rw [hasUniformC1GraphBoundary_def] at hΩ'
    exact exists_ball_of_isPreconnected_dim_one hΩ'.1 hΩ'.2.1 hΩ'.2.2.1 hconn
  · obtain ⟨H₀, hH₀⟩ := hconst
    exact exists_eq_ball_of_all_directions_critical_symmetric hn (hΩ.isC1BoundedOpen hr)
      fun e he ↦ reflectHyperplane_eq_self_of_const_signedBallCurvature hn hr hΩ hconn hH₀ he

/-- Equivalent ball-volume formulation of `theorem_1_4_constant_kernel`: a connected bounded
domain with uniform $C^1$-graph boundary at radius `r > 0` whose ball-intersection volume
`ballVolumeCurvature r Ω` is constant on `frontier Ω` must be an open Euclidean ball. -/
theorem theorem_1_4_constant_kernel_ballVolume {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : HasUniformC1GraphBoundary Ω r)
    (hconn : IsPreconnected Ω)
    (hconst : ∃ c₀ : ℝ, ∀ x ∈ frontier Ω, ballVolumeCurvature r Ω x = c₀) :
    ∃ (c : EuclideanSpace ℝ (Fin n)) (R : ℝ), 0 < R ∧ Ω = Metric.ball c R := by
  have hΩo : IsOpen Ω := by
    have hΩ' := hΩ
    rw [hasUniformC1GraphBoundary_def] at hΩ'
    exact hΩ'.1
  obtain ⟨c₀, hc₀⟩ := hconst
  refine theorem_1_4_constant_kernel hn hr hΩ hconn
    ⟨volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) - 2 * c₀, fun x hx ↦ ?_⟩
  rw [signedBallCurvature_eq_volume_sub_two_mul hΩo.measurableSet x, hc₀ x hx]

end MainTheorems

end Papers.arxiv_2212_01530

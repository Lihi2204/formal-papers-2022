module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isabeau Birindelli, Giulio Galise, Hitoshi
   Ishii, "Propagation of minima for nonlocal operators", arXiv:2208.08164 (v1),
   https://arxiv.org/abs/2208.08164v1, DOI: https://doi.org/10.1017/prm.2023.49. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.SmoothBoundary
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Spectrum

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Local `C²` Boundary Geometry, Weingarten Operator, and Principal Curvatures

This module develops chart-independent second-order boundary geometry for an open set
`U ⊆ EuclideanSpace ℝ (Fin N)` at a boundary point `x₀`, bridging the local `C²` epigraph graph
representation used in `main.tex` (`arXiv:2208.08164v1`, lines
411–418) with the canonical `EuclideanGeometry.HasSmoothBoundaryAt 2` carrier and
`EuclideanGeometry.boundaryOuterNormal` from `PaperLib.Geometry.Euclidean.SmoothBoundary`.
All proofs use only standard Lean axioms.

## Main declarations

* `IsC2EpigraphWith`, `IsC2EpigraphAt`: local `C²` epigraph representation over the tangent
  hyperplane `(Submodule.span ℝ {ν})ᗮ` with vanishing value and differential at `0`.
* `IsC2EpigraphAt.mem_frontier`: points admitting a local `C²` epigraph lie on `frontier U`.
* `IsC2EpigraphWith.hasSmoothBoundaryAt`, `IsC2EpigraphAt.hasSmoothBoundaryAt`,
  `isC2EpigraphAt_of_hasSmoothBoundaryAt`, `hasSmoothBoundaryAt_two_iff_isC2EpigraphAt`:
  equivalence between `EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀` and `IsC2EpigraphAt U x₀`
  for open sets `U` via the implicit function theorem.
* `IsC2EpigraphWith.eq_normal`, `IsC2EpigraphWith.eventuallyEq_of_same_normal`,
  `IsC2EpigraphWith.fderiv_fderiv_eq_of_same_normal`: uniqueness of the inward unit normal,
  local epigraph germ, and Hessian at `0`.
* `inwardUnitNormal`, `inwardUnitNormal_norm`, `inwardUnitNormal_ne_zero`,
  `inwardUnitNormal_eq_of_isC2EpigraphWith`, `inwardUnitNormal_eq_neg_boundaryOuterNormal`,
  `inwardUnitNormal_eq_of_definingFun`: canonical inward unit normal and its identification with
  `-EuclideanGeometry.boundaryOuterNormal U x₀`.
* `tangentHyperplane`, `finrank_tangentHyperplane`, `pos_dim_of_isC2EpigraphAt`: intrinsic
  `(N - 1)`-dimensional tangent hyperplane.
* `weingartenOp`, `exists_canonEpigraph`, `inner_weingartenOp_eq_of_epigraph`,
  `inner_weingartenOp_eq`, `weingartenOp_isSymmetric`, `inner_weingartenOp_eq_of_definingFun`,
  `weingartenOp_eq_of_definingFun`: chart-independent symmetric Weingarten (shape) operator on
  `tangentHyperplane` and its defining-function formula.
* `principalCurvature`, `principalCurvature_rev_eq_eigenvalues`, `principalCurvature_monotone`:
  ordered principal curvatures `κ₀ ≤ κ₁ ≤ ... ≤ κ_{N-2}` of `∂U` at `x₀`.

## Source correspondence

* `main.tex` (`arXiv:2208.08164v1`, lines 411–418): local `C²`
  graph coordinates `x_N = f(x')` with `f(0) = 0`, `Df(0) = 0`, and principal curvatures as the
  ordered eigenvalues of `D²f(0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2208_08164

open Filter Metric Set
open scoped ContDiff Gradient InnerProductSpace Topology

section EpigraphAndUniqueness

variable {N : ℕ}

/-- `U` is locally the strict epigraph of `f` over `(Submodule.span ℝ {ν})ᗮ` near `x₀` at radius
`r`: `ν` is a unit vector, `r > 0`, `f` is `C²` on `Metric.ball 0 r` with `f 0 = 0` and
`fderiv ℝ f 0 = 0`, and inside `Metric.ball x₀ r`, `x ∈ U` iff
`f (π_T (x - x₀)) < ⟪x - x₀, ν⟫_ℝ`. -/
def IsC2EpigraphWith (U : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ ν : EuclideanSpace ℝ (Fin N))
    (f : (Submodule.span ℝ {ν})ᗮ → ℝ) (r : ℝ) : Prop :=
  ‖ν‖ = 1 ∧ 0 < r ∧
    ContDiffOn ℝ 2 f (Metric.ball (0 : (Submodule.span ℝ {ν})ᗮ) r) ∧
    f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
    ∀ x ∈ Metric.ball x₀ r,
      x ∈ U ↔
        f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (x - x₀)) < ⟪x - x₀, ν⟫_ℝ

theorem isC2EpigraphWith_def (U : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ ν : EuclideanSpace ℝ (Fin N))
    (f : (Submodule.span ℝ {ν})ᗮ → ℝ) (r : ℝ) :
    IsC2EpigraphWith U x₀ ν f r ↔
      ‖ν‖ = 1 ∧ 0 < r ∧
        ContDiffOn ℝ 2 f (Metric.ball (0 : (Submodule.span ℝ {ν})ᗮ) r) ∧
        f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
        ∀ x ∈ Metric.ball x₀ r,
          x ∈ U ↔
            f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (x - x₀)) < ⟪x - x₀, ν⟫_ℝ :=
  Iff.rfl

/-- `U` admits a local `C²` epigraph representation at `x₀`. -/
def IsC2EpigraphAt (U : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ : EuclideanSpace ℝ (Fin N)) : Prop :=
  ∃ (ν : EuclideanSpace ℝ (Fin N)) (f : (Submodule.span ℝ {ν})ᗮ → ℝ) (r : ℝ),
    IsC2EpigraphWith U x₀ ν f r

theorem isC2EpigraphAt_def (U : Set (EuclideanSpace ℝ (Fin N)))
    (x₀ : EuclideanSpace ℝ (Fin N)) :
    IsC2EpigraphAt U x₀ ↔
      ∃ (ν : EuclideanSpace ℝ (Fin N)) (f : (Submodule.span ℝ {ν})ᗮ → ℝ) (r : ℝ),
        IsC2EpigraphWith U x₀ ν f r :=
  Iff.rfl

/-- Orthogonal splitting equivalence `(Submodule.span ℝ {ν})ᗮ × ℝ ≃L[ℝ] EuclideanSpace ℝ (Fin N)`
sending `(y, t)` to `(y : E) + t • ν`, when `‖ν‖ = 1`. -/
private def tangentSplitEquiv {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) :
    ((Submodule.span ℝ {ν})ᗮ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  let T := (Submodule.span ℝ {ν})ᗮ
  { toFun := fun p ↦ (p.1 : EuclideanSpace ℝ (Fin N)) + p.2 • ν
    map_add' := fun p q ↦ by
      simp only [Prod.fst_add, Prod.snd_add, Submodule.coe_add, add_smul]
      abel
    map_smul' := fun c p ↦ by
      simp only [Prod.smul_fst, Prod.smul_snd, SetLike.val_smul, smul_add, smul_smul,
        smul_eq_mul, RingHom.id_apply]
    invFun := fun w ↦ (T.orthogonalProjectionOnto w, ⟪w, ν⟫_ℝ)
    left_inv := fun p ↦ by
      have hp1 : ⟪(p.1 : EuclideanSpace ℝ (Fin N)), ν⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact p.1.2 ν (Submodule.subset_span (Set.mem_singleton ν))
      have hν_orth : ν ∈ Tᗮ := by
        rw [Submodule.orthogonal_orthogonal]
        exact Submodule.subset_span (Set.mem_singleton ν)
      have hproj_ν : T.orthogonalProjectionOnto ν = 0 := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, ZeroMemClass.coe_zero]
        exact T.eq_starProjection_of_mem_of_inner_eq_zero T.zero_mem
          (fun w hw ↦ by rw [sub_zero]; exact inner_eq_zero_symm.mp (hν_orth w hw))
      have hproj_p1 : T.orthogonalProjectionOnto (p.1 : EuclideanSpace ℝ (Fin N)) = p.1 := by
        apply Subtype.ext
        rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff]
        exact p.1.2
      apply Prod.ext
      · simp only [map_add, map_smul, hproj_p1, hproj_ν, smul_zero, add_zero]
      · simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real, hp1, zero_add,
          real_inner_self_eq_norm_sq, hν, one_pow, mul_one]
    right_inv := fun w ↦ by
      have hw : w - T.starProjection w ∈ Tᗮ := Submodule.sub_starProjection_mem_orthogonal w
      rw [Submodule.orthogonal_orthogonal, Submodule.mem_span_singleton] at hw
      obtain ⟨c, hc⟩ := hw
      have hinner : ⟪T.starProjection w, ν⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (T.starProjection_apply_mem w) ν (Submodule.subset_span (Set.mem_singleton ν))
      have hc_eq : c = ⟪w, ν⟫_ℝ := by
        have h1 : ⟪c • ν, ν⟫_ℝ = ⟪w - T.starProjection w, ν⟫_ℝ := by rw [hc]
        rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, hν, one_pow, mul_one,
          inner_sub_left, hinner, sub_zero] at h1
        exact h1
      dsimp only
      rw [Submodule.coe_orthogonalProjectionOnto_apply, ← hc_eq, hc, add_sub_cancel]
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

private lemma tangentSplitEquiv_apply {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (p : (Submodule.span ℝ {ν})ᗮ × ℝ) :
    tangentSplitEquiv hν p = (p.1 : EuclideanSpace ℝ (Fin N)) + p.2 • ν :=
  rfl

private lemma tangentSplitEquiv_symm_apply {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    (w : EuclideanSpace ℝ (Fin N)) :
    (tangentSplitEquiv hν).symm w =
      ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto w, ⟪w, ν⟫_ℝ) :=
  rfl

/-- Slope limit along rays `t ↦ x₀ + t • w` for the defining difference of an epigraph chart. -/
private lemma IsC2EpigraphWith.tendsto_epigraphDiff_div
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) (w : EuclideanSpace ℝ (Fin N)) :
    Tendsto (fun t : ℝ ↦
      (⟪t • w, ν⟫_ℝ - f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (t • w))) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪w, ν⟫_ℝ) := by
  rcases hf with ⟨_, hr, hf_c2, hf0, hdf0, _⟩
  let T := (Submodule.span ℝ {ν})ᗮ
  let g : ℝ → ℝ := fun t ↦ ⟪t • w, ν⟫_ℝ - f (T.orthogonalProjectionOnto (t • w))
  have hf_diff : DifferentiableAt ℝ f (T.orthogonalProjectionOnto ((0 : ℝ) • w)) := by
    rw [zero_smul, map_zero]
    exact (hf_c2.contDiffAt (Metric.isOpen_ball.mem_nhds
      (Metric.mem_ball_self hr))).differentiableAt (by norm_num)
  have hproj_deriv : HasDerivAt (fun t : ℝ ↦ T.orthogonalProjectionOnto (t • w))
      (T.orthogonalProjectionOnto w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • w) w 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).smul_const w
    exact T.orthogonalProjectionOnto.hasFDerivAt.comp_hasDerivAt 0 h1
  have hf_comp_deriv : HasDerivAt (fun t : ℝ ↦ f (T.orthogonalProjectionOnto (t • w))) 0 0 := by
    have hd := hf_diff.hasFDerivAt.comp_hasDerivAt 0 hproj_deriv
    have hzero : fderiv ℝ f (T.orthogonalProjectionOnto ((0 : ℝ) • w))
        (T.orthogonalProjectionOnto w) = 0 := by
      rw [zero_smul, map_zero, hdf0, zero_apply]
    rw [hzero] at hd
    exact hd
  have hlin_deriv : HasDerivAt (fun t : ℝ ↦ ⟪t • w, ν⟫_ℝ) ⟪w, ν⟫_ℝ 0 := by
    have hfn : (fun t : ℝ ↦ ⟪t • w, ν⟫_ℝ) = fun t ↦ t * ⟪w, ν⟫_ℝ := by
      ext t; simp [inner_smul_left]
    rw [hfn]
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const ⟪w, ν⟫_ℝ
  have hg_deriv : HasDerivAt g ⟪w, ν⟫_ℝ 0 := by
    have hsub := hlin_deriv.sub hf_comp_deriv
    rw [sub_zero] at hsub
    exact hsub
  have hs := (hasDerivAt_iff_tendsto_slope.mp hg_deriv).mono_left
    (nhdsWithin_mono 0 Ioi_subset_compl_singleton_zero)
  exact hs.congr fun t ↦ by simp [slope_def_field, hf0, g, T]
where
  Ioi_subset_compl_singleton_zero : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun _ ht ↦ ne_of_gt ht

private lemma nhdsGT_ball_mem {x₀ w : EuclideanSpace ℝ (Fin N)} {r : ℝ} (hr : 0 < r) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • w ∈ Metric.ball x₀ r := by
  have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • w) 0 := by fun_prop
  have h0 : x₀ + (0 : ℝ) • w = x₀ := by simp
  exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (h0.symm ▸ Metric.ball_mem_nhds x₀ hr)

/-- Ray-entry lemma: in an epigraph chart with inward normal `ν`, any direction `w` with
`0 < ⟪w, ν⟫_ℝ` enters `U` for all sufficiently small `t > 0`. -/
theorem IsC2EpigraphWith.mem_eventually_nhdsGT_of_inner_pos
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) {w : EuclideanSpace ℝ (Fin N)} (hw : 0 < ⟪w, ν⟫_ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • w ∈ U := by
  have hpos_ev := (hf.tendsto_epigraphDiff_div w).eventually (Ioi_mem_nhds hw)
  filter_upwards [self_mem_nhdsWithin, hpos_ev, nhdsGT_ball_mem (w := w) hf.2.1]
    with t ht ht_div ht_ball
  have hg_pos :
      0 < ⟪t • w, ν⟫_ℝ - f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (t • w)) := by
    have := mul_pos ht_div ht; rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at this
  exact (hf.2.2.2.2.2 (x₀ + t • w) ht_ball).mpr (by simpa [sub_pos] using hg_pos)

/-- Ray-exit lemma: in an epigraph chart with inward normal `ν`, any direction `w` with
`⟪w, ν⟫_ℝ < 0` exits `U` for all sufficiently small `t > 0`. -/
private lemma IsC2EpigraphWith.notMem_eventually_nhdsGT_of_inner_neg
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) {w : EuclideanSpace ℝ (Fin N)} (hw : ⟪w, ν⟫_ℝ < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), x₀ + t • w ∉ U := by
  have hneg_ev := (hf.tendsto_epigraphDiff_div w).eventually (Iio_mem_nhds hw)
  filter_upwards [self_mem_nhdsWithin, hneg_ev, nhdsGT_ball_mem (w := w) hf.2.1]
    with t ht ht_div ht_ball
  have hg_neg :
      ⟪t • w, ν⟫_ℝ - f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (t • w)) < 0 := by
    have := mul_neg_of_neg_of_pos ht_div ht; rwa [div_mul_cancel₀ _ (ne_of_gt ht)] at this
  intro hxU
  have hlt := (hf.2.2.2.2.2 (x₀ + t • w) ht_ball).mp hxU
  simp only [add_sub_cancel_left] at hlt; linarith

/-- Uniqueness of the inward unit normal across local `C²` epigraph representations at `x₀`. -/
theorem IsC2EpigraphWith.eq_normal {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν₁ ν₂ : EuclideanSpace ℝ (Fin N)}
    {f₁ : (Submodule.span ℝ {ν₁})ᗮ → ℝ} {f₂ : (Submodule.span ℝ {ν₂})ᗮ → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsC2EpigraphWith U x₀ ν₁ f₁ r₁) (h₂ : IsC2EpigraphWith U x₀ ν₂ f₂ r₂) :
    ν₁ = ν₂ := by
  by_contra hne
  have hsq : 0 < ‖ν₁ - ν₂‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  rw [norm_sub_sq_real, h₁.1, h₂.1] at hsq
  have hw₁ : 0 < ⟪ν₁ - ν₂, ν₁⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, h₁.1, real_inner_comm]; linarith
  have hw₂ : ⟪ν₁ - ν₂, ν₂⟫_ℝ < 0 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq, h₂.1]; linarith
  obtain ⟨t, ht1, ht2⟩ :=
    ((h₁.mem_eventually_nhdsGT_of_inner_pos hw₁).and
      (h₂.notMem_eventually_nhdsGT_of_inner_neg hw₂)).exists
  exact ht2 ht1

/-- Helper comparison for two local epigraph functions sharing the same inward unit normal. -/
private lemma IsC2EpigraphWith.le_of_same_normal_point
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {g₁ g₂ : (Submodule.span ℝ {ν})ᗮ → ℝ} {s₁ s₂ : ℝ}
    (h₁ : IsC2EpigraphWith U x₀ ν g₁ s₁) (h₂ : IsC2EpigraphWith U x₀ ν g₂ s₂)
    {y : (Submodule.span ℝ {ν})ᗮ} (hy : ‖y‖ < min s₁ s₂ / 2)
    (hg₂ : |g₂ y| < min s₁ s₂ / 2) :
    g₂ y ≤ g₁ y := by
  by_contra hlt; rw [not_le] at hlt
  let e := tangentSplitEquiv h₁.1
  let x : EuclideanSpace ℝ (Fin N) := x₀ + e (y, g₂ y)
  have hx_ball : x ∈ Metric.ball x₀ (min s₁ s₂) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, tangentSplitEquiv_apply]
    calc ‖(y : EuclideanSpace ℝ (Fin N)) + g₂ y • ν‖
        ≤ ‖(y : EuclideanSpace ℝ (Fin N))‖ + ‖g₂ y • ν‖ := norm_add_le _ _
      _ = ‖y‖ + |g₂ y| := by rw [norm_smul, Real.norm_eq_abs, h₁.1, mul_one]; rfl
      _ < min s₁ s₂ / 2 + min s₁ s₂ / 2 := add_lt_add hy hg₂
      _ = min s₁ s₂ := add_halves _
  have hsplit : e.symm (x - x₀) = (y, g₂ y) := by
    rw [show x - x₀ = e (y, g₂ y) by simp [x]]; exact e.symm_apply_apply (y, g₂ y)
  have hproj : (Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (x - x₀) = y := by
    simpa [e, tangentSplitEquiv_symm_apply] using congrArg Prod.fst hsplit
  have hinn : ⟪x - x₀, ν⟫_ℝ = g₂ y := by
    simpa [e, tangentSplitEquiv_symm_apply] using congrArg Prod.snd hsplit
  have hxU : x ∈ U :=
    (h₁.2.2.2.2.2 x (Metric.ball_subset_ball (min_le_left _ _) hx_ball)).mpr
      (by rw [hproj, hinn]; exact hlt)
  have hnot := (h₂.2.2.2.2.2 x (Metric.ball_subset_ball (min_le_right _ _) hx_ball)).mp hxU
  rw [hproj, hinn] at hnot
  exact lt_irrefl _ hnot

/-- Uniqueness of the local epigraph function germ when two `C²` epigraph representations share
the same inward unit normal `ν`. -/
theorem IsC2EpigraphWith.eventuallyEq_of_same_normal {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f₁ f₂ : (Submodule.span ℝ {ν})ᗮ → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsC2EpigraphWith U x₀ ν f₁ r₁) (h₂ : IsC2EpigraphWith U x₀ ν f₂ r₂) :
    f₁ =ᶠ[𝓝 0] f₂ := by
  let T := (Submodule.span ℝ {ν})ᗮ
  let r := min r₁ r₂
  have hr : 0 < r := lt_min h₁.2.1 h₂.2.1
  have hf₁_cont : ContinuousAt f₁ 0 :=
    (h₁.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h₁.2.1))).continuousAt
  have hf₂_cont : ContinuousAt f₂ 0 :=
    (h₂.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self h₂.2.1))).continuousAt
  have hball_y : ∀ᶠ y in 𝓝 (0 : T), y ∈ Metric.ball (0 : T) (r / 2) :=
    Metric.ball_mem_nhds (0 : T) (half_pos hr)
  have hball_f₁ : ∀ᶠ y in 𝓝 (0 : T), f₁ y ∈ Metric.ball (0 : ℝ) (r / 2) := by
    have h := hf₁_cont.tendsto.eventually (Metric.ball_mem_nhds (f₁ 0) (half_pos hr))
    rwa [h₁.2.2.2.1] at h
  have hball_f₂ : ∀ᶠ y in 𝓝 (0 : T), f₂ y ∈ Metric.ball (0 : ℝ) (r / 2) := by
    have h := hf₂_cont.tendsto.eventually (Metric.ball_mem_nhds (f₂ 0) (half_pos hr))
    rwa [h₂.2.2.2.1] at h
  filter_upwards [hball_y, hball_f₁, hball_f₂] with y hy hfy₁ hfy₂
  simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hy hfy₁ hfy₂
  have hy' : ‖y‖ < min r₂ r₁ / 2 := by rw [min_comm]; exact hy
  have hfy₁' : |f₁ y| < min r₂ r₁ / 2 := by rw [min_comm]; exact hfy₁
  exact le_antisymm
    (h₂.le_of_same_normal_point h₁ hy' hfy₁')
    (h₁.le_of_same_normal_point h₂ hy hfy₂)

/-- Two `C²` epigraph representations at `x₀` with the same inward normal have identical second
derivatives at `0`. -/
theorem IsC2EpigraphWith.fderiv_fderiv_eq_of_same_normal {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f₁ f₂ : (Submodule.span ℝ {ν})ᗮ → ℝ} {r₁ r₂ : ℝ}
    (h₁ : IsC2EpigraphWith U x₀ ν f₁ r₁) (h₂ : IsC2EpigraphWith U x₀ ν f₂ r₂) :
    fderiv ℝ (fderiv ℝ f₁) 0 = fderiv ℝ (fderiv ℝ f₂) 0 :=
  (h₁.eventuallyEq_of_same_normal h₂).fderiv.fderiv_eq

/-- Any point where `U` admits a local `C²` epigraph representation lies on `frontier U`. -/
theorem IsC2EpigraphAt.mem_frontier {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    x₀ ∈ frontier U := by
  obtain ⟨ν, f, r, hf⟩ := h
  have hx₀_notMem : x₀ ∉ U := by
    intro hxU
    have h0 := (hf.2.2.2.2.2 x₀ (Metric.mem_ball_self hf.2.1)).mp hxU
    simp only [sub_self, map_zero, hf.2.2.2.1, inner_zero_left, lt_self_iff_false] at h0
  have hx₀_closure : x₀ ∈ closure U := by
    have hν_pos : 0 < ⟪ν, ν⟫_ℝ := by
      rw [real_inner_self_eq_norm_sq, hf.1]
      norm_num
    have hev := hf.mem_eventually_nhdsGT_of_inner_pos hν_pos
    have htend : Tendsto (fun t : ℝ ↦ x₀ + t • ν) (𝓝[>] (0 : ℝ)) (𝓝 x₀) := by
      have hcont : ContinuousAt (fun t : ℝ ↦ x₀ + t • ν) 0 := by fun_prop
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact mem_closure_of_tendsto htend hev
  exact ⟨hx₀_closure, fun hx_int ↦ hx₀_notMem (interior_subset hx_int)⟩

end EpigraphAndUniqueness

section SmoothBoundaryEquivalence

variable {N : ℕ}

/-- From a `C²` epigraph representation `(ν, f, r)`, `ρ x = f (π_T (x - x₀)) - ⟪x - x₀, ν⟫_ℝ` is
a `C²` local defining function on `Metric.ball x₀ r` with outer gradient `∇ ρ x₀ = -ν`. -/
private lemma IsC2EpigraphWith.isLocalDefiningFun_and_gradient
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ ν : EuclideanSpace ℝ (Fin N)}
    {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) :
    let ρ : EuclideanSpace ℝ (Fin N) → ℝ :=
      fun x ↦ f ((Submodule.span ℝ {ν})ᗮ.orthogonalProjectionOnto (x - x₀)) - ⟪x - x₀, ν⟫_ℝ
    EuclideanGeometry.IsLocalDefiningFun 2 U (Metric.ball x₀ r) ρ x₀ ∧ ∇ ρ x₀ = -ν := by
  rcases hf with ⟨hν, hr, hf_c2, hf0, hdf0, hU⟩
  let T := (Submodule.span ℝ {ν})ᗮ
  let ρ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ f (T.orthogonalProjectionOnto (x - x₀)) - ⟪x - x₀, ν⟫_ℝ
  have hgrad : ∇ ρ x₀ = -ν := by
    have hf_diff : DifferentiableAt ℝ f (T.orthogonalProjectionOnto (x₀ - x₀)) := by
      rw [sub_self, map_zero]
      exact (hf_c2.contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.mem_ball_self hr))).differentiableAt (by norm_num)
    have hg_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦
        T.orthogonalProjectionOnto (x - x₀)) T.orthogonalProjectionOnto x₀ :=
      T.orthogonalProjectionOnto.hasFDerivAt.comp x₀ ((hasFDerivAt_id x₀).sub_const x₀)
    have hcomp_deriv : HasFDerivAt
        (fun x : EuclideanSpace ℝ (Fin N) ↦ f (T.orthogonalProjectionOnto (x - x₀)))
        (0 : EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ) x₀ := by
      have hd := hf_diff.hasFDerivAt.comp x₀ hg_deriv
      rwa [show fderiv ℝ f (T.orthogonalProjectionOnto (x₀ - x₀)) = 0 by simp [hdf0],
        ContinuousLinearMap.zero_comp] at hd
    have hlin_deriv : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x - x₀, ν⟫_ℝ)
        (innerSL ℝ ν) x₀ := by
      rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x - x₀, ν⟫_ℝ) =
          fun x ↦ (innerSL ℝ ν) x - ⟪ν, x₀⟫_ℝ from
        funext fun x ↦ by simp [inner_sub_left, real_inner_comm]]
      exact (innerSL ℝ ν).hasFDerivAt.sub_const ⟪ν, x₀⟫_ℝ
    have hρ_deriv : HasFDerivAt ρ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))) (-ν))
        x₀ := by
      have hsub := hcomp_deriv.sub hlin_deriv
      rw [zero_sub] at hsub
      convert hsub using 1
      ext w
      simp [innerSL_apply_apply]
    exact (hasGradientAt_iff_hasFDerivAt.mpr hρ_deriv).gradient
  refine ⟨⟨Metric.isOpen_ball, Metric.mem_ball_self hr, ?_, ?_, ?_⟩, hgrad⟩
  · have hlin : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦ ⟪x - x₀, ν⟫_ℝ)
        (Metric.ball x₀ r) := ((contDiff_id.sub contDiff_const).inner ℝ contDiff_const).contDiffOn
    have hproj : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ (Fin N) ↦
        T.orthogonalProjectionOnto (x - x₀)) (Metric.ball x₀ r) :=
      (T.orthogonalProjectionOnto.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffOn
    have hmap : MapsTo (fun x : EuclideanSpace ℝ (Fin N) ↦ T.orthogonalProjectionOnto (x - x₀))
        (Metric.ball x₀ r) (Metric.ball (0 : T) r) := fun x hx ↦ by
      rw [Metric.mem_ball, dist_zero_right]
      exact (T.norm_orthogonalProjectionOnto_apply_le (x - x₀)).trans_lt
        (by simpa [Metric.mem_ball, dist_eq_norm] using hx)
    exact (hf_c2.comp hproj hmap).sub hlin
  · rw [hgrad]
    intro hzero
    have h1 : ‖-ν‖ = 1 := by rw [norm_neg, hν]
    rw [hzero, norm_zero] at h1
    norm_num at h1
  · intro x hx
    rw [hU x hx]
    exact sub_neg.symm

/-- Every local `C²` epigraph representation yields `EuclideanGeometry.HasSmoothBoundaryAt 2`. -/
theorem IsC2EpigraphWith.hasSmoothBoundaryAt {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν : EuclideanSpace ℝ (Fin N)} {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) :
    EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀ :=
  ⟨IsC2EpigraphAt.mem_frontier ⟨ν, f, r, hf⟩,
    Metric.ball x₀ r, _, hf.isLocalDefiningFun_and_gradient.1⟩

/-- Every local `C²` epigraph point has `EuclideanGeometry.HasSmoothBoundaryAt 2`. -/
theorem IsC2EpigraphAt.hasSmoothBoundaryAt {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀ := by
  obtain ⟨ν, f, r, hf⟩ := h
  exact hf.hasSmoothBoundaryAt

/-- Helper: if `F` is differentiable with positive `(0, 1)`-partial derivative on `ball 0 δ₂`,
then `s ↦ F (y, s)` is strictly increasing on `(-δ, δ)` whenever `‖y‖ < δ ≤ δ₂`. -/
private lemma strictMonoOn_fiber_of_deriv_pos {T : Type*} [NormedAddCommGroup T]
    [NormedSpace ℝ T] {F : T × ℝ → ℝ} {δ δ₂ : ℝ} (hδ₂ : δ ≤ δ₂)
    (hball : ∀ p ∈ Metric.ball (0 : T × ℝ) δ₂, DifferentiableAt ℝ F p ∧ 0 < fderiv ℝ F p (0, 1))
    {y : T} (hy : ‖y‖ < δ) :
    StrictMonoOn (fun s : ℝ ↦ F (y, s)) (Set.Ioo (-δ) δ) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo (-δ) δ)
  · intro s hs
    have hmem : (y, s) ∈ Metric.ball (0 : T × ℝ) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨hy.trans_le hδ₂, (abs_lt.mpr hs).trans_le hδ₂⟩
    exact (hball (y, s) hmem).1.continuousAt.comp
      (continuousAt_const.prodMk continuousAt_id) |>.continuousWithinAt
  · intro s hs
    rw [interior_Ioo] at hs
    have hmem : (y, s) ∈ Metric.ball (0 : T × ℝ) δ₂ := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff]
      exact ⟨hy.trans_le hδ₂, (abs_lt.mpr hs).trans_le hδ₂⟩
    obtain ⟨hdiff, hpos⟩ := hball (y, s) hmem
    have hcurve : HasDerivAt (fun s : ℝ ↦ (y, s)) (0, 1) s :=
      (hasDerivAt_const s y).prodMk (hasDerivAt_id s)
    have hd : HasDerivAt (fun s : ℝ ↦ F (y, s)) (fderiv ℝ F (y, s) (0, 1)) s :=
      hdiff.hasFDerivAt.comp_hasDerivAt s hcurve
    rw [hd.deriv]
    exact hpos

/-- Implicit-function-theorem construction of a local `C²` epigraph chart with inward normal
`‖∇Φ(x₀)‖⁻¹ • ∇Φ(x₀)` from any local `C²` function `Φ` positive on `U ∩ V` and vanishing at `x₀`. -/
private lemma exists_isC2EpigraphWith_of_pos_definingFun
    {U V : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hΦ : ContDiffOn ℝ 2 Φ V) (hΦ₀ : Φ x₀ = 0)
    (hdΦ : fderiv ℝ Φ x₀ ≠ 0) (hΦ_iff : ∀ x ∈ V, x ∈ U ↔ 0 < Φ x) :
    let g₀ : EuclideanSpace ℝ (Fin N) := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Φ x₀)
    ∃ (f : (Submodule.span ℝ {‖g₀‖⁻¹ • g₀})ᗮ → ℝ) (r : ℝ),
      IsC2EpigraphWith U x₀ (‖g₀‖⁻¹ • g₀) f r := by
  let g₀ : EuclideanSpace ℝ (Fin N) := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Φ x₀)
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg0
    apply hdΦ
    have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))) hg0
    simpa [g₀] using this
  let ν : EuclideanSpace ℝ (Fin N) := ‖g₀‖⁻¹ • g₀
  have hν_norm : ‖ν‖ = 1 := norm_smul_inv_norm hg₀_ne
  let T := (Submodule.span ℝ {ν})ᗮ
  let e : (T × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin N) := tangentSplitEquiv hν_norm
  let F : T × ℝ → ℝ := fun p ↦ Φ (x₀ + e p)
  let W : Set (T × ℝ) := {p : T × ℝ | x₀ + e p ∈ V}
  have hW_open : IsOpen W := hV.preimage (by fun_prop)
  have hp₀ : (0 : T × ℝ) ∈ W := by simpa [W] using hx₀V
  have hF_on : ContDiffOn ℝ 2 F W :=
    hΦ.comp (contDiff_const.add e.contDiff).contDiffOn fun _ hp ↦ hp
  have hF_at : ContDiffAt ℝ 2 F (0, 0) := hF_on.contDiffAt (hW_open.mem_nhds hp₀)
  have hΦ_at : ContDiffAt ℝ 2 Φ x₀ := hΦ.contDiffAt (hV.mem_nhds hx₀V)
  have h0 : x₀ + e (0, 0) = x₀ := by simp
  have hΦ_diff : DifferentiableAt ℝ Φ (x₀ + e (0, 0)) :=
    h0.symm ▸ hΦ_at.differentiableAt (by norm_num)
  have hF_deriv : HasFDerivAt F ((fderiv ℝ Φ x₀).comp (e : T × ℝ →L[ℝ] _)) (0, 0) := by
    have he0 : HasFDerivAt (fun p : T × ℝ ↦ x₀ + e p) (e : T × ℝ →L[ℝ] _) (0, 0) := by
      simpa using e.hasFDerivAt.const_add x₀
    have hd := hΦ_diff.hasFDerivAt.comp (0, 0) he0
    rwa [h0] at hd
  have hg₀_pos : 0 < ‖g₀‖ := norm_pos_iff.mpr hg₀_ne
  have hΦ_ν : fderiv ℝ Φ x₀ ν = ‖g₀‖ := by
    have hinner : fderiv ℝ Φ x₀ ν = ⟪g₀, ν⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := ν) (y := fderiv ℝ Φ x₀)).symm
    rw [hinner, show ν = ‖g₀‖⁻¹ • g₀ from rfl, inner_smul_right, real_inner_self_eq_norm_sq]
    have hgn : ‖g₀‖ ≠ 0 := hg₀_pos.ne'
    field_simp [hgn]
  have hF_inr : fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T ℝ =
      ‖g₀‖ • ContinuousLinearMap.id ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro s
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hF_deriv.fderiv,
      ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, tangentSplitEquiv_apply]
    simp only [ZeroMemClass.coe_zero, zero_add, smul_apply, ContinuousLinearMap.id_apply,
      smul_eq_mul, map_smul, hΦ_ν]
    ring
  let L : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun s ↦ ‖g₀‖ * s
      map_add' := fun a b ↦ mul_add _ _ _
      map_smul' := fun c a ↦ by simp only [smul_eq_mul, RingHom.id_apply]; ring
      invFun := fun s ↦ ‖g₀‖⁻¹ * s
      left_inv := fun s ↦ by field_simp [hg₀_pos.ne']
      right_inv := fun s ↦ by field_simp [hg₀_pos.ne']
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hL : (L : ℝ →L[ℝ] ℝ) = fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T ℝ := by
    rw [hF_inr]
    apply ContinuousLinearMap.ext
    intro s
    simp [L]
  have if₂ : (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T ℝ).IsInvertible := ⟨L, hL⟩
  obtain ⟨W₀, hW₀_open, h0W₀, hf_on_W₀⟩ :=
    ContDiffOn.exists_isOpen_contDiffOn_implicitFunction hF_on hW_open hp₀ (by norm_num) if₂
  let f : T → ℝ := hF_at.implicitFunction (by norm_num) if₂
  have hf_at0 : f 0 = 0 := hF_at.implicitFunction_apply_self (by norm_num) if₂
  have hdf_at0 : fderiv ℝ f 0 = 0 := by
    have hstrict := hF_at.hasStrictFDerivAt_implicitFunction (by norm_num) if₂
    have hinl : fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inl ℝ T ℝ = 0 := by
      apply ContinuousLinearMap.ext
      intro y
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply, hF_deriv.fderiv,
        ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, tangentSplitEquiv_apply,
        zero_smul, add_zero, zero_apply]
      have hinner : fderiv ℝ Φ x₀ (y : EuclideanSpace ℝ (Fin N)) = ⟪g₀, y⟫_ℝ :=
        (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := (y : EuclideanSpace ℝ (Fin N)))
          (y := fderiv ℝ Φ x₀)).symm
      have hy_orth : ⟪ν, (y : EuclideanSpace ℝ (Fin N))⟫_ℝ = 0 :=
        y.2 ν (Submodule.subset_span (Set.mem_singleton ν))
      rw [hinner, show g₀ = ‖g₀‖ • ν by simp [ν, smul_smul, hg₀_pos.ne'], inner_smul_left,
        RCLike.conj_to_real, hy_orth, mul_zero]
    rw [hinl, ContinuousLinearMap.comp_zero] at hstrict
    simpa [f] using hstrict.hasFDerivAt.fderiv
  have hev_F : ∀ᶠ y in 𝓝 (0 : T), F (y, f y) = 0 := by
    have h := hF_at.eventually_apply_implicitFunction (by norm_num) if₂
    have hF0 : F (0, 0) = 0 := by
      dsimp only [F]
      rw [h0, hΦ₀]
    rwa [hF0] at h
  have hF_c1 : ∀ᶠ p in 𝓝 (0 : T × ℝ), ContDiffAt ℝ 1 F p :=
    (hF_at.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)
  have hF_deriv_cont : ContinuousAt (fun p : T × ℝ ↦ fderiv ℝ F p (0, 1)) (0, 0) :=
    ((hF_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
      one_ne_zero).continuousAt.clm_apply continuousAt_const
  have hF_deriv_0 : 0 < fderiv ℝ F (0, 0) (0, 1) := by
    have h1 : fderiv ℝ F (0, 0) (0, 1) =
        (fderiv ℝ F (0, 0) ∘L ContinuousLinearMap.inr ℝ T ℝ) 1 := rfl
    rw [h1, hF_inr]
    simpa using hg₀_pos
  have hF_pos_ev : ∀ᶠ p in 𝓝 (0 : T × ℝ), DifferentiableAt ℝ F p ∧ 0 < fderiv ℝ F p (0, 1) := by
    filter_upwards [hF_c1, hF_deriv_cont.eventually (Ioi_mem_nhds hF_deriv_0)] with p hp1 hp2
    exact ⟨hp1.differentiableAt one_ne_zero, hp2⟩
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hev_F
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hF_pos_ev
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hf_cont : ContinuousAt f 0 :=
    (hF_at.hasStrictFDerivAt_implicitFunction (by norm_num) if₂).continuousAt
  obtain ⟨r₁, hr₁, hball_V⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx₀V)
  obtain ⟨r₂, hr₂, hball_W₀⟩ := Metric.mem_nhds_iff.mp (hW₀_open.mem_nhds h0W₀)
  have hball_f_ev : ∀ᶠ y in 𝓝 (0 : T), f y ∈ Metric.ball (0 : ℝ) δ := by
    have h := hf_cont.tendsto.eventually (Metric.ball_mem_nhds (f 0) hδ)
    rwa [hf_at0] at h
  obtain ⟨r₃, hr₃, hball_f⟩ := Metric.mem_nhds_iff.mp hball_f_ev
  let r := min δ (min r₁ (min r₂ r₃))
  have hr : 0 < r := lt_min hδ (lt_min hr₁ (lt_min hr₂ hr₃))
  have hr_δ : r ≤ δ := min_le_left _ _
  have hr_r₁ : r ≤ r₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hr_r₂ : r ≤ r₂ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_r₃ : r ≤ r₃ := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨f, r, hν_norm, hr, ?_, hf_at0, hdf_at0, ?_⟩
  · exact hf_on_W₀.mono fun y hy ↦ hball_W₀ (Metric.ball_subset_ball hr_r₂ hy)
  · intro x hx
    let y : T := T.orthogonalProjectionOnto (x - x₀)
    let t : ℝ := ⟪x - x₀, ν⟫_ℝ
    have hxV : x ∈ V := hball_V (Metric.ball_subset_ball hr_r₁ hx)
    have hnorm_x : ‖x - x₀‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hy_norm : ‖y‖ < r := (T.norm_orthogonalProjectionOnto_apply_le (x - x₀)).trans_lt hnorm_x
    have hy_r₃ : y ∈ Metric.ball (0 : T) r₃ :=
      Metric.ball_subset_ball hr_r₃ (by simpa [Metric.mem_ball, dist_zero_right] using hy_norm)
    have hfy_δ : |f y| < δ := by
      have hmem : f y ∈ Metric.ball (0 : ℝ) δ := hball_f hy_r₃
      simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hmem
    have hy_δ : ‖y‖ < δ := hy_norm.trans_le hr_δ
    have ht_δ : |t| < δ := by
      have hcs : |t| ≤ ‖x - x₀‖ * ‖ν‖ := abs_real_inner_le_norm (x - x₀) ν
      rw [hν_norm, mul_one] at hcs
      exact hcs.trans_lt (hnorm_x.trans_le hr_δ)
    have hFy : F (y, f y) = 0 := hball₁ (by
      rw [Metric.mem_ball, dist_zero_right]
      exact hy_δ.trans_le (min_le_left _ _))
    have hmono := strictMonoOn_fiber_of_deriv_pos (min_le_right _ _) hball₂ hy_δ
    have hx_split : x = x₀ + e (y, t) := by
      have h := e.apply_symm_apply (x - x₀)
      rw [tangentSplitEquiv_symm_apply] at h
      change e (y, t) = x - x₀ at h
      rw [h, add_sub_cancel]
    have hx_eq : x ∈ U ↔ 0 < F (y, t) := by
      rw [hΦ_iff x hxV]
      simp only [F, ← hx_split]
    have hlt : F (y, f y) < F (y, t) ↔ f y < t :=
      hmono.lt_iff_lt (abs_lt.mp hfy_δ) (abs_lt.mp ht_δ)
    rw [hx_eq, ← hFy]
    exact hlt

/-- Every `C²` smooth boundary point of an open set `U` admits a local `C²` epigraph
representation via the implicit function theorem. -/
theorem isC2EpigraphAt_of_hasSmoothBoundaryAt {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U)
    (h : EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀) :
    IsC2EpigraphAt U x₀ := by
  obtain ⟨hx₀, V, ρ, hρ⟩ := h
  have hρ₀ : ρ x₀ = 0 := hρ.eq_zero_at (by norm_num) hU hx₀
  rcases hρ with ⟨hV, hx₀V, hρ_c2, hgrad_ne, hU_iff⟩
  have hdΦ : fderiv ℝ (-ρ) x₀ ≠ 0 := by
    intro h0
    apply hgrad_ne
    have hgradΦ : ∇ (-ρ) x₀ = 0 := TauCeti.gradient_eq_zero_iff.mpr h0
    rwa [TauCeti.gradient_neg, neg_eq_zero] at hgradΦ
  obtain ⟨f, r, hf⟩ := exists_isC2EpigraphWith_of_pos_definingFun hV hx₀V hρ_c2.neg
    (by simp [hρ₀]) hdΦ (fun x hx ↦ by rw [hU_iff x hx]; simp)
  exact ⟨_, f, r, hf⟩

/-- For an open set `U`, `C²` boundary regularity `EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀`
is equivalent to admitting a local `C²` epigraph representation `IsC2EpigraphAt U x₀`. -/
theorem hasSmoothBoundaryAt_two_iff_isC2EpigraphAt {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U) :
    EuclideanGeometry.HasSmoothBoundaryAt 2 U x₀ ↔ IsC2EpigraphAt U x₀ :=
  ⟨isC2EpigraphAt_of_hasSmoothBoundaryAt hU, IsC2EpigraphAt.hasSmoothBoundaryAt⟩

end SmoothBoundaryEquivalence

section WeingartenAndPrincipalCurvatures

variable {N : ℕ}

/-- The canonical inward unit normal vector of `∂U` at `x₀`, extracted from `IsC2EpigraphAt U x₀`
and proved independent of the choice of epigraph chart. -/
def inwardUnitNormal {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) : EuclideanSpace ℝ (Fin N) :=
  Classical.choose h

/-- The canonical inward unit normal has norm `1`. -/
theorem inwardUnitNormal_norm {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    ‖inwardUnitNormal h‖ = 1 :=
  (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))).1

/-- The canonical inward unit normal is nonzero. -/
theorem inwardUnitNormal_ne_zero {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    inwardUnitNormal h ≠ 0 := by
  intro hz
  have hn := inwardUnitNormal_norm h
  rw [hz, norm_zero] at hn
  norm_num at hn

/-- Any local `C²` epigraph representation of `U` at `x₀` has normal equal to `inwardUnitNormal h`.
-/
theorem inwardUnitNormal_eq_of_isC2EpigraphWith {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν : EuclideanSpace ℝ (Fin N)} {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) (h : IsC2EpigraphAt U x₀) :
    inwardUnitNormal h = ν := by
  obtain ⟨f₀, r₀, hf₀⟩ := Classical.choose_spec h
  exact hf₀.eq_normal hf

/-- For an open set `U`, the canonical inward unit normal equals the negation of the canonical
outer unit normal `EuclideanGeometry.boundaryOuterNormal U x₀`. -/
theorem inwardUnitNormal_eq_neg_boundaryOuterNormal {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (hU : IsOpen U) (h : IsC2EpigraphAt U x₀) :
    inwardUnitNormal h = -EuclideanGeometry.boundaryOuterNormal U x₀ := by
  have ⟨ν, f, r, hf⟩ := h
  obtain ⟨hρ, hgrad⟩ := hf.isLocalDefiningFun_and_gradient
  have houter := EuclideanGeometry.boundaryOuterNormal_eq_of_isLocalDefiningFun hU
    h.mem_frontier (hρ.of_le (by norm_num))
  rw [houter, hgrad, norm_neg, hf.1, inv_one, one_smul, neg_neg,
    inwardUnitNormal_eq_of_isC2EpigraphWith hf h]

/-- The intrinsic tangent hyperplane `(Submodule.span ℝ {inwardUnitNormal h})ᗮ` of `∂U` at `x₀`.
-/
abbrev tangentHyperplane {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) : Submodule ℝ (EuclideanSpace ℝ (Fin N)) :=
  (Submodule.span ℝ {inwardUnitNormal h})ᗮ

theorem tangentHyperplane_def {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    tangentHyperplane h = (Submodule.span ℝ {inwardUnitNormal h})ᗮ :=
  rfl

theorem mem_tangentHyperplane_iff {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀)
    (v : EuclideanSpace ℝ (Fin N)) :
    v ∈ tangentHyperplane h ↔ ⟪v, inwardUnitNormal h⟫_ℝ = 0 := by
  rw [tangentHyperplane_def, Submodule.mem_orthogonal_singleton_iff_inner_left]

/-- Existence of a `C²` epigraph at `x₀` implies ambient dimension `1 ≤ N`. -/
theorem pos_dim_of_isC2EpigraphAt {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    1 ≤ N := by
  by_contra hN
  have hN0 : N = 0 := by omega
  subst hN0
  exact inwardUnitNormal_ne_zero h (Subsingleton.elim _ _)

/-- The tangent hyperplane `tangentHyperplane h` has dimension `N - 1`. -/
theorem finrank_tangentHyperplane {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    Module.finrank ℝ (tangentHyperplane h) = N - 1 := by
  have hspan : Module.finrank ℝ (Submodule.span ℝ {inwardUnitNormal h}) = 1 :=
    finrank_span_singleton (inwardUnitNormal_ne_zero h)
  have hsum := (Submodule.span ℝ {inwardUnitNormal h}).finrank_add_finrank_orthogonal
  rw [hspan, finrank_euclideanSpace_fin] at hsum
  change 1 + Module.finrank ℝ (tangentHyperplane h) = N at hsum
  omega

/-- The intrinsic Weingarten (shape) operator `weingartenOp h : T →ₗ[ℝ] T` at `x₀`, defined via
the Riesz representation of the Hessian of the canonical local epigraph at `0`. -/
def weingartenOp {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) : tangentHyperplane h →ₗ[ℝ] tangentHyperplane h :=
  let hspec : ∃ (f : tangentHyperplane h → ℝ) (r : ℝ),
      IsC2EpigraphWith U x₀ (inwardUnitNormal h) f r := Classical.choose_spec h
  (InnerProductSpace.continuousLinearMapOfBilin
    (fderiv ℝ (fderiv ℝ (Classical.choose hspec)) 0)).toLinearMap

/-- Existence of a canonical local `C²` epigraph over `tangentHyperplane h` whose Hessian at `0`
represents `weingartenOp h`. -/
theorem exists_canonEpigraph {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    ∃ (f : tangentHyperplane h → ℝ) (r : ℝ),
      IsC2EpigraphWith U x₀ (inwardUnitNormal h) f r ∧
        ∀ v w, ⟪weingartenOp h v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) 0 v w := by
  let hspec : ∃ (f : tangentHyperplane h → ℝ) (r : ℝ),
      IsC2EpigraphWith U x₀ (inwardUnitNormal h) f r := Classical.choose_spec h
  refine ⟨Classical.choose hspec, Classical.choose (Classical.choose_spec hspec),
    Classical.choose_spec (Classical.choose_spec hspec), fun v w ↦ ?_⟩
  exact InnerProductSpace.continuousLinearMapOfBilin_apply
    (fderiv ℝ (fderiv ℝ (Classical.choose hspec)) 0) v w

/-- Pairing `weingartenOp h` with tangent vectors recovers the Hessian `D²f(0)` for any local
epigraph with normal `inwardUnitNormal h`. -/
theorem inner_weingartenOp_eq_of_epigraph {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {h : IsC2EpigraphAt U x₀}
    {f : tangentHyperplane h → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ (inwardUnitNormal h) f r)
    (v w : tangentHyperplane h) :
    ⟪weingartenOp h v, w⟫_ℝ = fderiv ℝ (fderiv ℝ f) 0 v w := by
  obtain ⟨f₀, r₀, hf₀, hpair⟩ := exists_canonEpigraph h
  rw [hpair v w, hf₀.fderiv_fderiv_eq_of_same_normal hf]

/-- Pairing `weingartenOp h` with tangent vectors recovers `D²f(0)` for any local `C²` epigraph
representation `(ν, f, r)`. -/
theorem inner_weingartenOp_eq {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ ν : EuclideanSpace ℝ (Fin N)} {f : (Submodule.span ℝ {ν})ᗮ → ℝ} {r : ℝ}
    (hf : IsC2EpigraphWith U x₀ ν f r) (h : IsC2EpigraphAt U x₀)
    (v w : (Submodule.span ℝ {ν})ᗮ) :
    ⟪weingartenOp h ⟨v.1, (inwardUnitNormal_eq_of_isC2EpigraphWith hf h).symm ▸ v.2⟩,
      ⟨w.1, (inwardUnitNormal_eq_of_isC2EpigraphWith hf h).symm ▸ w.2⟩⟫_ℝ =
      fderiv ℝ (fderiv ℝ f) 0 v w := by
  have hν : inwardUnitNormal h = ν := inwardUnitNormal_eq_of_isC2EpigraphWith hf h
  obtain rfl := hν.symm
  exact inner_weingartenOp_eq_of_epigraph hf v w

/-- The Weingarten operator `weingartenOp h` is symmetric with respect to the induced Euclidean
inner product on `tangentHyperplane h`. -/
theorem weingartenOp_isSymmetric {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    (weingartenOp h).IsSymmetric := by
  obtain ⟨f₀, r₀, hf₀, _⟩ := exists_canonEpigraph h
  have hf₀_c2 : ContDiffAt ℝ 2 f₀ 0 :=
    hf₀.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hf₀.2.1))
  intro v w
  rw [inner_weingartenOp_eq_of_epigraph hf₀ v w, real_inner_comm,
    inner_weingartenOp_eq_of_epigraph hf₀ w v]
  exact (hf₀_c2.isSymmSndFDerivAt (by simp)).eq v w

/-- Helper: shifting a point `p` with `dist p x₀ < s / 2` along `± ε • ν` for `0 < ε < s / 2`
stays inside `Metric.ball x₀ s`. -/
private lemma mem_ball_add_smul_of_half {x₀ ν p : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1)
    {s ε : ℝ} (hp : dist p x₀ < s / 2) (hε0 : 0 < ε) (hεs : ε < s / 2) :
    p + ε • ν ∈ Metric.ball x₀ s ∧ p - ε • ν ∈ Metric.ball x₀ s := by
  rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm]
  rw [dist_eq_norm] at hp
  have hnorm : ‖ε • ν‖ = ε := by rw [norm_smul, Real.norm_eq_abs, hν, mul_one, abs_of_pos hε0]
  refine ⟨?_, ?_⟩
  · calc ‖p + ε • ν - x₀‖ = ‖(p - x₀) + ε • ν‖ := by congr 1; abel
      _ ≤ ‖p - x₀‖ + ‖ε • ν‖ := norm_add_le _ _
      _ < s / 2 + s / 2 := by rw [hnorm]; exact add_lt_add hp hεs
      _ = s := add_halves _
  · calc ‖p - ε • ν - x₀‖ = ‖(p - x₀) - ε • ν‖ := by congr 1; abel
      _ ≤ ‖p - x₀‖ + ‖ε • ν‖ := norm_sub_le _ _
      _ < s / 2 + s / 2 := by rw [hnorm]; exact add_lt_add hp hεs
      _ = s := add_halves _

/-- Any local `C²` defining function `Φ` of `U` at `x₀` vanishes along the local epigraph surface
near `0`. -/
private lemma definingFun_comp_epigraph_eventually_zero
    {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    {V : Set (EuclideanSpace ℝ (Fin N))} {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hΦ : ContDiffOn ℝ 2 Φ V) (hUV : U ∩ V = {x ∈ V | 0 < Φ x})
    (h : IsC2EpigraphAt U x₀) {f₀ : tangentHyperplane h → ℝ} {r₀ : ℝ}
    (hf₀ : IsC2EpigraphWith U x₀ (inwardUnitNormal h) f₀ r₀) :
    ∀ᶠ y : tangentHyperplane h in 𝓝 0,
      Φ (x₀ + (y : EuclideanSpace ℝ (Fin N)) + f₀ y • inwardUnitNormal h) = 0 := by
  let ν := inwardUnitNormal h
  rcases hf₀ with ⟨hν_norm, hr₀, hf₀_c2, hf₀0, _, hU⟩
  let T := tangentHyperplane h
  let γ : T → EuclideanSpace ℝ (Fin N) := fun y ↦ x₀ + (y : EuclideanSpace ℝ (Fin N)) + f₀ y • ν
  have hf₀_cont : ContinuousAt f₀ 0 :=
    (hf₀_c2.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))).continuousAt
  have hγ_cont : ContinuousAt γ 0 :=
    (continuousAt_const.add continuousAt_subtype_val).add (hf₀_cont.smul continuousAt_const)
  have hγ_0 : γ 0 = x₀ := by simp [γ, hf₀0]
  obtain ⟨δ, hδ, hball_V⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx₀V)
  have h1 : ∀ᶠ y in 𝓝 (0 : T), γ y ∈ Metric.ball x₀ (r₀ / 2) :=
    hγ_cont.tendsto.eventually (hγ_0 ▸ Metric.ball_mem_nhds x₀ (half_pos hr₀))
  have h2 : ∀ᶠ y in 𝓝 (0 : T), γ y ∈ V :=
    hγ_cont.tendsto.eventually (hγ_0 ▸ hV.mem_nhds hx₀V)
  have h3 : ∀ᶠ y in 𝓝 (0 : T), γ y ∈ Metric.ball x₀ (δ / 2) :=
    hγ_cont.tendsto.eventually (hγ_0 ▸ Metric.ball_mem_nhds x₀ (half_pos hδ))
  filter_upwards [h1, h2, h3] with y hy1 hy2 hy3
  simp only [Metric.mem_ball] at hy1 hy3
  have hΦ_cont : ContinuousAt Φ (γ y) := (hΦ.contDiffAt (hV.mem_nhds hy2)).continuousAt
  have hsplit (s : ℝ) : (tangentSplitEquiv hν_norm).symm (γ y + s • ν - x₀) = (y, f₀ y + s) := by
    have h_eq : γ y + s • ν - x₀ = tangentSplitEquiv hν_norm (y, f₀ y + s) := by
      simp only [γ, tangentSplitEquiv_apply, add_smul]; abel
    rw [h_eq, ContinuousLinearEquiv.symm_apply_apply]
  have hproj (s : ℝ) : T.orthogonalProjectionOnto (γ y + s • ν - x₀) = y := by
    simpa [tangentSplitEquiv_symm_apply] using congrArg Prod.fst (hsplit s)
  have hinn (s : ℝ) : ⟪γ y + s • ν - x₀, ν⟫_ℝ = f₀ y + s := by
    simpa [tangentSplitEquiv_symm_apply] using congrArg Prod.snd (hsplit s)
  have hm_pos : 0 < min (r₀ / 2) (δ / 2) := lt_min (half_pos hr₀) (half_pos hδ)
  have hIoo : Ioo (0 : ℝ) (min (r₀ / 2) (δ / 2)) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hm_pos
  have hpos_eps : ∀ ε ∈ Ioo (0 : ℝ) (min (r₀ / 2) (δ / 2)), 0 ≤ Φ (γ y + ε • ν) := fun ε hε ↦ by
    have hp_ball := (mem_ball_add_smul_of_half hν_norm hy1 hε.1
      (hε.2.trans_le (min_le_left _ _))).1
    have hp_V := hball_V (mem_ball_add_smul_of_half hν_norm hy3 hε.1
      (hε.2.trans_le (min_le_right _ _))).1
    have hp_UV : γ y + ε • ν ∈ U ∩ V :=
      ⟨(hU _ hp_ball).mpr (by rw [hproj, hinn]; linarith [hε.1]), hp_V⟩
    rw [hUV] at hp_UV; exact hp_UV.2.le
  have hneg_eps : ∀ ε ∈ Ioo (0 : ℝ) (min (r₀ / 2) (δ / 2)), Φ (γ y - ε • ν) ≤ 0 := fun ε hε ↦ by
    have hp_ball := (mem_ball_add_smul_of_half hν_norm hy1 hε.1
      (hε.2.trans_le (min_le_left _ _))).2
    have hp_V := hball_V (mem_ball_add_smul_of_half hν_norm hy3 hε.1
      (hε.2.trans_le (min_le_right _ _))).2
    by_contra hpos; rw [not_le] at hpos
    have hp_UV : γ y - ε • ν ∈ {x ∈ V | 0 < Φ x} := ⟨hp_V, hpos⟩
    rw [← hUV] at hp_UV
    have hlt := (hU _ hp_ball).mp hp_UV.1
    rw [show γ y - ε • ν = γ y + (-ε) • ν by rw [neg_smul, sub_eq_add_neg], hproj, hinn] at hlt
    linarith [hε.1]
  have htend_add : Tendsto (fun ε : ℝ ↦ Φ (γ y + ε • ν)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ (γ y))) :=
    hΦ_cont.tendsto.comp (by
      have hc : ContinuousAt (fun ε : ℝ ↦ γ y + ε • ν) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  have htend_sub : Tendsto (fun ε : ℝ ↦ Φ (γ y - ε • ν)) (𝓝[>] (0 : ℝ)) (𝓝 (Φ (γ y))) :=
    hΦ_cont.tendsto.comp (by
      have hc : ContinuousAt (fun ε : ℝ ↦ γ y - ε • ν) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  exact le_antisymm (le_of_tendsto htend_sub (Filter.Eventually.mono hIoo hneg_eps))
    (ge_of_tendsto htend_add (Filter.Eventually.mono hIoo hpos_eps))

/-- Helper: the epigraph parameterization `γ y = x₀ + y + f₀ y • ν` has derivative `T.subtypeL` at
`0`. -/
private lemma hasFDerivAt_epigraphCurve {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀)
    {f₀ : tangentHyperplane h → ℝ} {r₀ : ℝ}
    (hf₀ : IsC2EpigraphWith U x₀ (inwardUnitNormal h) f₀ r₀) :
    HasFDerivAt (fun y : tangentHyperplane h ↦
      x₀ + (y : EuclideanSpace ℝ (Fin N)) + f₀ y • inwardUnitNormal h)
      ((tangentHyperplane h).subtypeL : tangentHyperplane h →L[ℝ] EuclideanSpace ℝ (Fin N)) 0 := by
  let T := tangentHyperplane h
  have hf₀_at : ContDiffAt ℝ 2 f₀ 0 :=
    hf₀.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hf₀.2.1))
  have hf₀_diff : HasFDerivAt f₀ (0 : T →L[ℝ] ℝ) 0 := by
    convert (hf₀_at.differentiableAt (by norm_num)).hasFDerivAt
    exact hf₀.2.2.2.2.1.symm
  have hsmul : HasFDerivAt (fun y : T ↦ f₀ y • inwardUnitNormal h)
      ((0 : T →L[ℝ] ℝ).smulRight (inwardUnitNormal h)) 0 :=
    hf₀_diff.smul_const (inwardUnitNormal h)
  rw [ContinuousLinearMap.zero_smulRight] at hsmul
  have hlin : HasFDerivAt (fun y : T ↦ x₀ + (y : EuclideanSpace ℝ (Fin N)))
      (T.subtypeL : T →L[ℝ] EuclideanSpace ℝ (Fin N)) 0 := by
    simpa using T.subtypeL.hasFDerivAt.const_add x₀
  have hadd := hlin.add hsmul
  rwa [add_zero] at hadd

/-- For any local `C²` defining function `Φ` of `U` at `x₀`, the canonical inward unit normal is
the normalized gradient `‖∇Φ(x₀)‖⁻¹ • ∇Φ(x₀)`. -/
theorem inwardUnitNormal_eq_of_definingFun {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hΦ : ContDiffOn ℝ 2 Φ V) (hΦ₀ : Φ x₀ = 0)
    (hdΦ : fderiv ℝ Φ x₀ ≠ 0) (hUV : U ∩ V = {x ∈ V | 0 < Φ x})
    (h : IsC2EpigraphAt U x₀) :
    inwardUnitNormal h =
      ‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ Φ x₀)‖⁻¹ •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ Φ x₀) := by
  obtain ⟨f, r, hf⟩ := exists_isC2EpigraphWith_of_pos_definingFun hV hx₀V hΦ hΦ₀ hdΦ
    fun x hx ↦ by
      have hmem : x ∈ U ↔ x ∈ U ∩ V := ⟨fun hu ↦ ⟨hu, hx⟩, fun huv ↦ huv.1⟩
      rw [hmem, hUV]
      simp [hx]
  exact inwardUnitNormal_eq_of_isC2EpigraphWith hf h

/-- Pairing `weingartenOp h` with tangent vectors in terms of the Hessian of any local `C²`
defining function `Φ`. -/
theorem inner_weingartenOp_eq_of_definingFun {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hΦ : ContDiffOn ℝ 2 Φ V) (hΦ₀ : Φ x₀ = 0)
    (hdΦ : fderiv ℝ Φ x₀ ≠ 0) (hUV : U ∩ V = {x ∈ V | 0 < Φ x})
    (h : IsC2EpigraphAt U x₀) (v w : tangentHyperplane h) :
    ⟪weingartenOp h v, w⟫_ℝ =
      -‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ Φ x₀)‖⁻¹ *
        fderiv ℝ (fderiv ℝ Φ) x₀ (v : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin N)) := by
  let g₀ : EuclideanSpace ℝ (Fin N) := (InnerProductSpace.toDual ℝ _).symm (fderiv ℝ Φ x₀)
  have hg₀_ne : g₀ ≠ 0 := by
    intro hz
    apply hdΦ
    have := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))) hz
    simpa [g₀] using this
  let ν := inwardUnitNormal h
  obtain ⟨f₀, r₀, hf₀, _⟩ := exists_canonEpigraph h
  let T := tangentHyperplane h
  let γ : T → EuclideanSpace ℝ (Fin N) := fun y ↦ x₀ + (y : EuclideanSpace ℝ (Fin N)) + f₀ y • ν
  have hev := definingFun_comp_epigraph_eventually_zero hV hx₀V hΦ hUV h hf₀
  have hf₀_at : ContDiffAt ℝ 2 f₀ 0 :=
    hf₀.2.2.1.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hf₀.2.1))
  have hΦ_at : ContDiffAt ℝ 2 Φ x₀ := hΦ.contDiffAt (hV.mem_nhds hx₀V)
  have hγ_c2 : ContDiffAt ℝ 2 γ 0 :=
    ((contDiffAt_const (c := x₀)).add T.subtypeL.contDiff.contDiffAt).add
      (hf₀_at.smul (contDiffAt_const (c := ν)))
  have hγ0 : γ 0 = x₀ := by simp [γ, hf₀.2.2.2.1]
  have hγ_deriv : fderiv ℝ γ 0 = (T.subtypeL : T →L[ℝ] EuclideanSpace ℝ (Fin N)) :=
    (hasFDerivAt_epigraphCurve h hf₀).fderiv
  have hγ_snd : fderiv ℝ (fderiv ℝ γ) 0 v w = fderiv ℝ (fderiv ℝ f₀) 0 v w • ν := by
    have hsmul_c2 : ContDiffAt ℝ 2 (fun y : T ↦ f₀ y • ν) 0 :=
      hf₀_at.smul (contDiffAt_const (c := ν))
    have hD1 : fderiv ℝ γ =ᶠ[𝓝 0]
        fun y : T ↦ (T.subtypeL : T →L[ℝ] EuclideanSpace ℝ (Fin N)) +
          fderiv ℝ (fun z : T ↦ f₀ z • ν) y := by
      filter_upwards [(hsmul_c2.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).eventually (by norm_num)]
        with y hy
      have hd1 : HasFDerivAt (fun z : T ↦ x₀ + (z : EuclideanSpace ℝ (Fin N)))
          (T.subtypeL : T →L[ℝ] EuclideanSpace ℝ (Fin N)) y := by
        simpa using T.subtypeL.hasFDerivAt.const_add x₀
      have hd2 := (hy.differentiableAt one_ne_zero).hasFDerivAt
      exact (hd1.add hd2).fderiv
    have hd_smul :=
      ((hsmul_c2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
    rw [hD1.fderiv_eq, (hd_smul.const_add (T.subtypeL : T →L[ℝ]
      EuclideanSpace ℝ (Fin N))).fderiv, TauCeti.fderiv_fderiv_smul_const_apply hf₀_at ν v w]
  have hchain := TauCeti.fderiv_fderiv_comp_apply (hγ0 ▸ hΦ_at) hγ_c2 v w
  have hcomp0 : fderiv ℝ (fderiv ℝ (Φ ∘ γ)) 0 v w = 0 := by
    have hev0 : Φ ∘ γ =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := hev
    rw [hev0.fderiv.fderiv_eq]
    simp
  rw [hcomp0, hγ0, hγ_deriv, hγ_snd] at hchain
  simp only [Submodule.coe_subtypeL, Submodule.coe_subtype, map_smul, smul_eq_mul] at hchain
  have hν_eq : ν = ‖g₀‖⁻¹ • g₀ :=
    inwardUnitNormal_eq_of_definingFun hV hx₀V hΦ hΦ₀ hdΦ hUV h
  have hΦ_ν : fderiv ℝ Φ x₀ ν = ‖g₀‖ := by
    have hinner : fderiv ℝ Φ x₀ ν = ⟪g₀, ν⟫_ℝ :=
      (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := ν) (y := fderiv ℝ Φ x₀)).symm
    rw [hinner, hν_eq, inner_smul_right, real_inner_self_eq_norm_sq]
    have hgn : ‖g₀‖ ≠ 0 := norm_ne_zero_iff.mpr hg₀_ne
    field_simp [hgn]
  rw [hΦ_ν] at hchain
  rw [inner_weingartenOp_eq_of_epigraph hf₀ v w]
  change _ = -‖g₀‖⁻¹ * _
  have hgn : ‖g₀‖ ≠ 0 := norm_ne_zero_iff.mpr hg₀_ne
  have hmul : ‖g₀‖ * fderiv ℝ (fderiv ℝ f₀) 0 v w =
      -fderiv ℝ (fderiv ℝ Φ) x₀ (v : EuclideanSpace ℝ (Fin N)) (w : EuclideanSpace ℝ (Fin N)) := by
    linarith
  field_simp [hgn]
  linarith

/-- Operator formula for `weingartenOp h` in terms of any local `C²` defining function `Φ`:
`weingartenOp h = -‖∇Φ(x₀)‖⁻¹ • (P_T ∘ D²Φ(x₀)|_T)`. -/
theorem weingartenOp_eq_of_definingFun {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} {V : Set (EuclideanSpace ℝ (Fin N))}
    {Φ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hV : IsOpen V) (hx₀V : x₀ ∈ V) (hΦ : ContDiffOn ℝ 2 Φ V) (hΦ₀ : Φ x₀ = 0)
    (hdΦ : fderiv ℝ Φ x₀ ≠ 0) (hUV : U ∩ V = {x ∈ V | 0 < Φ x})
    (h : IsC2EpigraphAt U x₀) :
    weingartenOp h =
      -‖(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).symm (fderiv ℝ Φ x₀)‖⁻¹ •
        ((tangentHyperplane h).orthogonalProjectionOnto.toLinearMap ∘ₗ
          (InnerProductSpace.continuousLinearMapOfBilin
            (fderiv ℝ (fderiv ℝ Φ) x₀)).toLinearMap ∘ₗ
          (tangentHyperplane h).subtype) := by
  refine LinearMap.ext fun v ↦ ext_inner_right ℝ fun w ↦ ?_
  rw [inner_weingartenOp_eq_of_definingFun hV hx₀V hΦ hΦ₀ hdΦ hUV h v w]
  simp only [LinearMap.smul_apply, LinearMap.coe_comp, ContinuousLinearMap.coe_coe,
    Function.comp_apply, Submodule.coe_subtype, inner_smul_left, RCLike.conj_to_real]
  congr 1
  let H := InnerProductSpace.continuousLinearMapOfBilin (fderiv ℝ (fderiv ℝ Φ) x₀)
  have hproj : ⟪((tangentHyperplane h).orthogonalProjectionOnto
      (H (v : EuclideanSpace ℝ (Fin N))) : tangentHyperplane h), w⟫_ℝ =
      ⟪H (v : EuclideanSpace ℝ (Fin N)), (w : EuclideanSpace ℝ (Fin N))⟫_ℝ := by
    have hz := (tangentHyperplane h).starProjection_inner_eq_zero
      (H (v : EuclideanSpace ℝ (Fin N))) (w : EuclideanSpace ℝ (Fin N)) w.2
    rw [inner_sub_left, sub_eq_zero, Submodule.starProjection_apply] at hz
    exact hz.symm
  rw [hproj, InnerProductSpace.continuousLinearMapOfBilin_apply]

/-- The ordered principal curvatures `κ₀ ≤ κ₁ ≤ ... ≤ κ_{N-2}` of `∂U` at `x₀`, obtained by
reversing the decreasingly ordered eigenvalues of `weingartenOp h`. -/
def principalCurvature {U : Set (EuclideanSpace ℝ (Fin N))} {x₀ : EuclideanSpace ℝ (Fin N)}
    (h : IsC2EpigraphAt U x₀) (i : Fin (N - 1)) : ℝ :=
  (weingartenOp_isSymmetric h).eigenvalues (finrank_tangentHyperplane h) (Fin.rev i)

theorem principalCurvature_def {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) (i : Fin (N - 1)) :
    principalCurvature h i =
      (weingartenOp_isSymmetric h).eigenvalues (finrank_tangentHyperplane h) (Fin.rev i) := by
  rfl

/-- Reversing the index of `principalCurvature` recovers the decreasingly ordered eigenvalues of
`weingartenOp h`. -/
theorem principalCurvature_rev_eq_eigenvalues {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) (j : Fin (N - 1)) :
    principalCurvature h (Fin.rev j) =
      (weingartenOp_isSymmetric h).eigenvalues (finrank_tangentHyperplane h) j := by
  simp [principalCurvature_def]

/-- The principal curvatures `principalCurvature h` are arranged in nondecreasing order
`κ₀ ≤ κ₁ ≤ ... ≤ κ_{N-2}`. -/
theorem principalCurvature_monotone {U : Set (EuclideanSpace ℝ (Fin N))}
    {x₀ : EuclideanSpace ℝ (Fin N)} (h : IsC2EpigraphAt U x₀) :
    Monotone (principalCurvature h) := by
  intro i j hij
  rw [principalCurvature_def, principalCurvature_def]
  exact (weingartenOp_isSymmetric h).eigenvalues_antitone (finrank_tangentHyperplane h)
    (Fin.rev_le_rev.mpr hij)

end WeingartenAndPrincipalCurvatures

end Papers.arxiv_2208_08164

end

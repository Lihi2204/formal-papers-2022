module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maxim N. Demchenko, "Asymptotic properties
   of solutions to a certain ultrahyperbolic equation", arXiv:2210.17413,
   https://arxiv.org/abs/2210.17413. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2210_17413.Defs

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Orthogonal Graph Charts and Smooth Partitions on the Unit Sphere

Formalizes the local coordinate parametrization $\sigma(\gamma) = (\gamma, \sqrt{1 -
\|\gamma\|^2})$ on $S^{n-1} \subset \mathbb{R}^n$, the $n = 1$ two-point sphere integral, the
$n \ge 2$ surface-measure Jacobian $J(\gamma) = (1 - \|\gamma\|^2)^{-1/2}$ ($J(0) = 1$), and
smooth partitions of unity on $S^{n-1}$ separating $\pm \omega$ from the non-stationary region,
used in Sections 5–7 of M. N. Demchenko, *Asymptotic properties of solutions to a certain
ultrahyperbolic equation* (`arXiv:2210.17413`).

## Main declarations

- `SphereTangent`, `finrank_sphereTangent`: the $(n-1)$-dimensional orthogonal tangent hyperplane
  $(\mathbb{R} u)^\perp$ at $u \in S^{n-1}$.
- `sphereGraph`, `sphereGraphPt`, `contDiffOn_sphereGraph`, `fderiv_sphereGraph_zero`,
  `fderiv_inner_sphereGraph_ne_zero`: orthogonal graph chart $\sigma_u(\gamma)$, its
  smoothness, differential at $0$, and non-vanishing tangential gradient away from $\pm \omega$.
- `integral_sphere_one_dim`, `integral_sphere_chart_of_tsupport_subset`: $n = 1$ two-point sum
  and $n \ge 2$ local chart integration formula with Jacobian $(1 - \|\gamma\|^2)^{-1/2}$.
- `exists_sphere_chart_partition`: smooth finite partition of unity on $S^{n-1}$ subordinate to
  charts around $+w$, $-w$, and finitely many away-from-$\pm w$ charts.

## Source correspondence

- `main.tex` (`arXiv:2210.17413`), lines 703–766 and 838–893.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2210_17413

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff InnerProductSpace Pointwise RealInnerProductSpace

section SphereGraphGeometry

/-- Tangent hyperplane $(\mathbb{R} u)^\perp \subset \mathbb{R}^n$ at a unit vector
$u \in S^{n-1}$. -/
noncomputable abbrev SphereTangent (n : ℕ) (u : sphere (0 : TimeVec n) 1) :
    Submodule ℝ (TimeVec n) :=
  (ℝ ∙ (u : TimeVec n))ᗮ

lemma finrank_sphereTangent {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    Module.finrank ℝ (SphereTangent n u) = n - 1 := by
  have hu_ne : (u : TimeVec n) ≠ 0 := by
    intro h0
    have hn1 : ‖(u : TimeVec n)‖ = 1 := norm_eq_of_mem_sphere u
    rw [h0, norm_zero] at hn1
    norm_num at hn1
  have h1 : Module.finrank ℝ (ℝ ∙ (u : TimeVec n)) = 1 := finrank_span_singleton hu_ne
  have htot := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ (u : TimeVec n))
  rw [h1, finrank_euclideanSpace, Fintype.card_fin] at htot
  exact Nat.eq_sub_of_add_eq' htot

/-- Orthogonal graph parametrization $\sigma_u(\gamma) = \gamma + \sqrt{1 - \|\gamma\|^2}\,u$ on
the unit sphere $S^{n-1}$. -/
noncomputable def sphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : TimeVec n :=
  (γ : TimeVec n) + Real.sqrt (1 - ‖γ‖ ^ 2) • (u : TimeVec n)

lemma sphereGraph_def {n : ℕ} (u : sphere (0 : TimeVec n) 1) (γ : SphereTangent n u) :
    sphereGraph u γ = (γ : TimeVec n) + Real.sqrt (1 - ‖γ‖ ^ 2) • (u : TimeVec n) := rfl

lemma inner_unit_sphereTangent {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) :
    ⟪(u : TimeVec n), (γ : TimeVec n)⟫_ℝ = 0 :=
  γ.2 (u : TimeVec n) (Submodule.mem_span_singleton_self _)

lemma inner_sphereGraph_self {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) :
    ⟪(u : TimeVec n), sphereGraph u γ⟫_ℝ = Real.sqrt (1 - ‖γ‖ ^ 2) := by
  dsimp only [sphereGraph]
  rw [inner_add_right, inner_unit_sphereTangent, zero_add, inner_smul_right,
    real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]

lemma sphereGraph_mem_sphere {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 1) :
    sphereGraph u γ ∈ sphere (0 : TimeVec n) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hsq : ‖sphereGraph u γ‖ ^ 2 = 1 := by
    dsimp only [sphereGraph]
    have horth : ⟪(γ : TimeVec n), Real.sqrt (1 - ‖γ‖ ^ 2) • (u : TimeVec n)⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm, inner_unit_sphereTangent, mul_zero]
    rw [norm_add_sq_real, horth, mul_zero, add_zero, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_eq_of_mem_sphere, mul_one,
      Real.sq_sqrt (by nlinarith [norm_nonneg γ])]
    simp
  nlinarith [norm_nonneg (sphereGraph u γ)]

/-- Totalized sphere point corresponding to `sphereGraph u γ` for `‖γ‖ ≤ 1` (and `u`
otherwise). -/
noncomputable def sphereGraphPt {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : sphere (0 : TimeVec n) 1 :=
  if hγ : ‖γ‖ ≤ 1 then ⟨sphereGraph u γ, sphereGraph_mem_sphere u hγ⟩ else u

lemma sphereGraphPt_coe_of_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 1) :
    (sphereGraphPt u γ : TimeVec n) = sphereGraph u γ := by
  dsimp only [sphereGraphPt]
  split_ifs
  rfl

@[simp]
lemma sphereGraphPt_zero {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    sphereGraphPt u 0 = u := by
  ext
  simp [sphereGraphPt, sphereGraph]

lemma inner_sphereGraphPt_self {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ 1) :
    ⟪(u : TimeVec n), (sphereGraphPt u γ : TimeVec n)⟫_ℝ = Real.sqrt (1 - ‖γ‖ ^ 2) := by
  rw [sphereGraphPt_coe_of_le u hγ, inner_sphereGraph_self]

lemma contDiffOn_sphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    ContDiffOn ℝ ∞ (sphereGraph u) (ball (0 : SphereTangent n u) 1) := by
  have hval : ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦ (γ : TimeVec n)) :=
    (SphereTangent n u).subtypeL.contDiff
  have hrad : ContDiffOn ℝ ∞ (fun γ : SphereTangent n u ↦ Real.sqrt (1 - ‖γ‖ ^ 2))
      (ball (0 : SphereTangent n u) 1) := by
    refine ContDiffOn.sqrt ?_ fun γ hγ ↦ ?_
    · exact (contDiff_const.sub
        ((contDiff_norm_sq ℝ).comp (SphereTangent n u).subtypeL.contDiff)).contDiffOn
    · rw [mem_ball_zero_iff] at hγ
      have h0 := norm_nonneg γ
      nlinarith
  exact hval.contDiffOn.add (hrad.smul contDiffOn_const)

private lemma hasFDerivAt_norm_sq_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) :
    HasFDerivAt (fun y : E ↦ ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x := by
  have heq : (fun y : E ↦ ‖y‖ ^ 2) = fun y : E ↦ ⟪y, y⟫_ℝ := by
    ext y; exact (real_inner_self_eq_norm_sq y).symm
  rw [heq]
  refine ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).congr_fderiv ?_
  ext v
  simp [real_inner_comm v x, two_mul]

lemma hasFDerivAt_sphereGraph {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ < 1) :
    HasFDerivAt (sphereGraph u)
      ((SphereTangent n u).subtypeL -
        ((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ • (innerSL ℝ γ)).smulRight (u : TimeVec n)) γ := by
  have hpos : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have h1 : HasFDerivAt (fun η : SphereTangent n u ↦ 1 - ‖η‖ ^ 2)
      ((-2 : ℝ) • innerSL ℝ γ) γ := by
    simpa [sub_eq_add_neg, neg_smul] using (hasFDerivAt_norm_sq_inner γ).const_mul (-1 : ℝ)
  have h2 : HasFDerivAt (fun η : SphereTangent n u ↦ Real.sqrt (1 - ‖η‖ ^ 2))
      ((1 / (2 * Real.sqrt (1 - ‖γ‖ ^ 2))) • ((-2 : ℝ) • innerSL ℝ γ)) γ :=
    h1.sqrt hpos.ne'
  have h2' : HasFDerivAt (fun η : SphereTangent n u ↦ Real.sqrt (1 - ‖η‖ ^ 2))
      (-((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ • innerSL ℝ γ)) γ := by
    refine h2.congr_fderiv ?_
    ext v
    have hsq_ne : Real.sqrt (1 - ‖γ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    simp only [smul_apply, neg_apply, smul_eq_mul]
    field_simp [hsq_ne]
  have h3 := (SphereTangent n u).subtypeL.hasFDerivAt.add (h2'.smul_const (u : TimeVec n))
  refine h3.congr_fderiv ?_
  ext v
  simp [sub_eq_add_neg]

lemma fderiv_sphereGraph_zero {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (v : SphereTangent n u) :
    fderiv ℝ (sphereGraph u) 0 v = (v : TimeVec n) := by
  rw [(hasFDerivAt_sphereGraph u (by simp)).fderiv]
  simp

/-- Non-vanishing of the tangential differential of
$\gamma \mapsto \langle w, \sigma_u(\gamma)\rangle$ whenever $\sigma_u(\gamma) \ne \pm w$
(`\label{dPhi}`, lines 752–757 of `main.tex`). -/
lemma fderiv_inner_sphereGraph_ne_zero {n : ℕ} (u w : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ < 1)
    (hne_pos : sphereGraph u γ ≠ (w : TimeVec n))
    (hne_neg : sphereGraph u γ ≠ -(w : TimeVec n)) :
    fderiv ℝ (fun η : SphereTangent n u ↦ ⟪(w : TimeVec n), sphereGraph u η⟫_ℝ) γ ≠ 0 := by
  have hpos : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have hsq_ne : Real.sqrt (1 - ‖γ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hd_inner : HasFDerivAt (fun y : TimeVec n ↦ ⟪(w : TimeVec n), y⟫_ℝ)
      (innerSL ℝ (w : TimeVec n)) (sphereGraph u γ) :=
    (innerSL ℝ (w : TimeVec n)).hasFDerivAt
  have hd_comp := hd_inner.comp γ (hasFDerivAt_sphereGraph u hγ)
  intro hfd0
  have hfd_apply : ∀ v : SphereTangent n u,
      (innerSL ℝ (w : TimeVec n))
        (((SphereTangent n u).subtypeL -
          ((Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ • (innerSL ℝ γ)).smulRight (u : TimeVec n)) v) = 0 := by
    intro v
    exact congrFun (congrArg DFunLike.coe (hd_comp.fderiv.symm.trans hfd0)) v
  let v₀ : SphereTangent n u := ⟨(SphereTangent n u).starProjection (w : TimeVec n),
    Submodule.starProjection_apply_mem _ _⟩
  let c : ℝ := ⟪(u : TimeVec n), (w : TimeVec n)⟫_ℝ
  have hw_decomp : (w : TimeVec n) = (v₀ : TimeVec n) + c • (u : TimeVec n) := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal
      (K := ℝ ∙ (u : TimeVec n)) (w : TimeVec n)
    have hproj_span :
        (ℝ ∙ (u : TimeVec n)).starProjection (w : TimeVec n) = c • (u : TimeVec n) := by
      refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
        (Submodule.mem_span_singleton.mpr ⟨c, rfl⟩) fun z hz ↦ ?_
      obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
      rw [inner_sub_left, inner_smul_right, inner_smul_left, inner_smul_right,
        real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere]
      dsimp only [c]
      rw [real_inner_comm (w : TimeVec n) (u : TimeVec n)]
      simp only [RCLike.conj_to_real]
      ring
    rw [hproj_span, add_comm] at hsum
    exact hsum.symm
  have hv₀_eq : v₀ = (c * (Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹) • γ := by
    apply Subtype.ext
    apply ext_inner_right ℝ
    intro y
    let py : SphereTangent n u := ⟨(SphereTangent n u).starProjection y,
      Submodule.starProjection_apply_mem _ _⟩
    have hy_orth : ∀ z : SphereTangent n u, ⟪(z : TimeVec n), y⟫_ℝ = ⟪z, py⟫_ℝ := fun z ↦ by
      have hdiff : y - (py : TimeVec n) ∈ (SphereTangent n u)ᗮ :=
        Submodule.sub_starProjection_mem_orthogonal y
      have h0 : ⟪(z : TimeVec n), y - (py : TimeVec n)⟫_ℝ = 0 := hdiff (z : TimeVec n) z.2
      rw [inner_sub_right, sub_eq_zero] at h0
      exact h0
    rw [hy_orth v₀, hy_orth ((c * (Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹) • γ), inner_smul_left]
    have hpy0 := hfd_apply py
    simp only [sub_apply, Submodule.coe_subtypeL, Submodule.coe_subtype,
      ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul, inner_sub_right, inner_smul_right] at hpy0
    have hw_py : ⟪(w : TimeVec n), (py : TimeVec n)⟫_ℝ = ⟪v₀, py⟫_ℝ := by
      rw [hw_decomp, inner_add_left, inner_smul_left, inner_unit_sphereTangent]
      simp only [RCLike.conj_to_real, mul_zero, add_zero]
      rfl
    have hw_u : ⟪(w : TimeVec n), (u : TimeVec n)⟫_ℝ = c := real_inner_comm _ _
    rw [hw_py, hw_u] at hpy0
    simp only [RCLike.conj_to_real]
    linarith
  let α : ℝ := c * (Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹
  have hw_colin : (w : TimeVec n) = α • sphereGraph u γ := by
    rw [hw_decomp, hv₀_eq, Submodule.coe_smul]
    dsimp only [sphereGraph, α]
    rw [smul_add, smul_smul, mul_assoc, inv_mul_cancel₀ hsq_ne, mul_one]
  have hnorm_w : ‖(w : TimeVec n)‖ = 1 := norm_eq_of_mem_sphere w
  have hnorm_sg : ‖sphereGraph u γ‖ = 1 :=
    norm_eq_of_mem_sphere ⟨sphereGraph u γ, sphereGraph_mem_sphere u hγ.le⟩
  rw [hw_colin, norm_smul, hnorm_sg, mul_one, Real.norm_eq_abs, abs_eq (by norm_num)] at hnorm_w
  rcases hnorm_w with h1 | hm1
  · exact hne_pos (by rw [hw_colin, h1, one_smul])
  · exact hne_neg (by rw [hw_colin, hm1, neg_one_smul, neg_neg])

end SphereGraphGeometry

section SphereIntegrationAndPartition

/-- Smooth radial cutoff on `SphereTangent n u` identically `1` on `closedBall 0 (√3 / 2)`
and supported in `ball 0 (7 / 8)`. -/
noncomputable def sphereChartCutoff {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (γ : SphereTangent n u) : ℝ :=
  (⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩ : ContDiffBump (0 : ℝ)) (‖γ‖ ^ 2)

lemma contDiff_sphereChartCutoff {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    ContDiff ℝ ∞ (sphereChartCutoff u) := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩
  exact b.contDiff.comp (contDiff_norm_sq ℝ (E := SphereTangent n u))

lemma sphereChartCutoff_zero {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    sphereChartCutoff u 0 = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩
  exact b.one_of_mem_closedBall (by simp only [mem_closedBall]; norm_num)

lemma sphereChartCutoff_eq_one_of_norm_le {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {γ : SphereTangent n u} (hγ : ‖γ‖ ≤ Real.sqrt 3 / 2) :
    sphereChartCutoff u γ = 1 := by
  let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩
  refine b.one_of_mem_closedBall ?_
  rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
  have hsq : ‖γ‖ ^ 2 ≤ 3 / 4 := by
    calc ‖γ‖ ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hγ 2
      _ = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  simpa [b] using hsq

lemma tsupport_sphereChartCutoff_subset {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    tsupport (sphereChartCutoff u) ⊆ ball (0 : SphereTangent n u) (7 / 8) := by
  intro γ hγ
  by_contra hnot
  rw [mem_ball_zero_iff, not_lt] at hnot
  have hgt : (97 / 128 : ℝ) < ‖γ‖ ^ 2 := by
    calc (97 / 128 : ℝ) < (7 / 8 : ℝ) ^ 2 := by norm_num
      _ ≤ ‖γ‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hnot 2
  have hev : sphereChartCutoff u =ᶠ[𝓝 γ] 0 := by
    filter_upwards
      [(isOpen_lt (continuous_const : Continuous fun _ : SphereTangent n u ↦ (97 / 128 : ℝ))
        (continuous_norm.pow 2)).mem_nhds hgt] with
      η (hη : 97 / 128 < ‖η‖ ^ 2)
    let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩
    exact b.zero_of_le_dist (by
      rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]; exact hη.le)
  exact notMem_tsupport_iff_eventuallyEq.mpr hev hγ

lemma hasCompactSupport_sphereChartCutoff {n : ℕ} (u : sphere (0 : TimeVec n) 1) :
    HasCompactSupport (sphereChartCutoff u) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall (0 : SphereTangent n u) (7 / 8))
    (fun _ hγ ↦ ball_subset_closedBall
      (tsupport_sphereChartCutoff_subset u (subset_tsupport _ hγ)))

/-- In dimension $n = 1$, integration against `unitSphereMeasure 1` on $S^0 = \{+u, -u\}$ is
the two-point sum $g(u) + g(-u)$. -/
theorem integral_sphere_one_dim (u : sphere (0 : TimeVec 1) 1)
    (g : sphere (0 : TimeVec 1) 1 → ℂ) :
    ∫ σ : sphere (0 : TimeVec 1) 1, g σ ∂(unitSphereMeasure 1) = g u + g (-u) := by
  have hne : u ≠ -u := by
    intro heq
    have hval := congrArg Subtype.val heq
    have h0 : (u : TimeVec 1) = 0 := by
      have h1 : (2 : ℝ) • (u : TimeVec 1) = 0 := by
        rw [two_smul]
        conv_lhs => rhs; rw [hval]
        simp
      exact (smul_eq_zero.mp h1).resolve_left (by norm_num)
    have hn1 : ‖(u : TimeVec 1)‖ = 1 := norm_eq_of_mem_sphere u
    rw [h0, norm_zero] at hn1
    norm_num at hn1
  have huniv : (univ : Set (sphere (0 : TimeVec 1) 1)) = {u, -u} := by
    ext σ
    simp only [mem_univ, mem_insert_iff, mem_singleton_iff, true_iff]
    have hu1 : |(u : TimeVec 1) 0| = 1 := by
      have hn1 : ‖(u : TimeVec 1)‖ = 1 := norm_eq_of_mem_sphere u
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at hn1
      exact hn1
    have hσ1 : |(σ : TimeVec 1) 0| = 1 := by
      have hn1 : ‖(σ : TimeVec 1)‖ = 1 := norm_eq_of_mem_sphere σ
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at hn1
      exact hn1
    have hsq : ((σ : TimeVec 1) 0) ^ 2 = ((u : TimeVec 1) 0) ^ 2 := by
      rw [← sq_abs ((σ : TimeVec 1) 0), ← sq_abs ((u : TimeVec 1) 0), hσ1, hu1]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hm
    · left; ext i; fin_cases i; exact hp
    · right; ext i; fin_cases i; exact hm
  have hmeas_pt : ∀ v : sphere (0 : TimeVec 1) 1, unitSphereMeasure 1 {v} = 1 := by
    intro v
    rw [unitSphereMeasure_def, Measure.toSphere_apply' volume (MeasurableSet.singleton v)]
    have hfin : Module.finrank ℝ (TimeVec 1) = 1 := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [hfin, Nat.cast_one, one_mul]
    let e : ℝ ≃ₗᵢ[ℝ] TimeVec 1 :=
      ((ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.toLinearEquiv.trans
        (EuclideanSpace.equiv (Fin 1) ℝ).symm.toLinearEquiv).isometryOfInner fun a b ↦ by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
    have hmp : MeasurePreserving e volume (volume : Measure (TimeVec 1)) :=
      e.measurePreserving
    let v₀ : ℝ := (v : TimeVec 1) 0
    have hv₀_abs : |v₀| = 1 := by
      have hn1 : ‖(v : TimeVec 1)‖ = 1 := norm_eq_of_mem_sphere v
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.sqrt_sq (norm_nonneg _)] at hn1
      exact hn1
    have hpre : e ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' ({v} : Set (sphere (0 : TimeVec 1) 1)))) =
        if 0 < v₀ then Ioo 0 1 else Ioo (-1) 0 := by
      ext t
      simp only [mem_preimage, image_singleton, Set.mem_smul, mem_singleton_iff, exists_eq_left]
      have he_eq : ∀ r : ℝ, r • (v : TimeVec 1) = e t ↔ r * v₀ = t := by
        intro r
        constructor
        · intro h
          simpa [e, v₀] using congrFun (congrArg WithLp.ofLp h) 0
        · intro h
          apply WithLp.ofLp_injective
          ext i; fin_cases i
          simpa [e, v₀] using h
      simp_rw [he_eq]
      split_ifs with hv_pos
      · have hv1 : v₀ = 1 := by
          rcases abs_eq (by norm_num) |>.mp hv₀_abs with h | h <;> linarith
        simp [hv1]
      · have hvm1 : v₀ = -1 := by
          rcases abs_eq (by norm_num) |>.mp hv₀_abs with h | h <;> linarith
        simp only [hvm1, mul_neg, mul_one, mem_Ioo]
        constructor
        · rintro ⟨r, ⟨hr0, hr1⟩, rfl⟩; constructor <;> linarith
        · rintro ⟨ht0, ht1⟩; exact ⟨-t, ⟨by linarith, by linarith⟩, neg_neg t⟩
    have hopen_smul :
        IsOpen (Ioo (0 : ℝ) 1 • (Subtype.val '' ({v} : Set (sphere (0 : TimeVec 1) 1)))) := by
      rw [← e.toHomeomorph.isOpen_preimage, e.coe_toHomeomorph, hpre]
      split_ifs <;> exact isOpen_Ioo
    rw [← hmp.measure_preimage hopen_smul.measurableSet.nullMeasurableSet]
    rw [hpre]
    split_ifs <;> simp [Real.volume_Ioo]
  have hint_pt : ∀ v : sphere (0 : TimeVec 1) 1,
      IntegrableOn g {v} (unitSphereMeasure 1) := fun v ↦
    integrableOn_singleton (hx := by rw [hmeas_pt v]; exact ENNReal.coe_lt_top)
  rw [← setIntegral_univ, huniv, insert_eq,
    setIntegral_union (disjoint_singleton_right.mpr hne.symm)
      (MeasurableSet.singleton (-u)) (hint_pt u) (hint_pt (-u)),
    MeasureTheory.integral_singleton, MeasureTheory.integral_singleton]
  simp [Measure.real, hmeas_pt]

private lemma measurePreserving_toLp_prod_real {H : Type} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [MeasurableSpace H] [BorelSpace H] :
    MeasurePreserving (WithLp.toLp 2 : H × ℝ → WithLp 2 (H × ℝ))
      (volume.prod volume) volume := by
  let d := Module.finrank ℝ H
  let bH := stdOrthonormalBasis ℝ H
  let bR := OrthonormalBasis.singleton Unit ℝ
  let eIdx : Fin (d + 1) ≃ Fin d ⊕ Unit :=
    finSumFinEquiv.symm.trans (Equiv.sumCongr (Equiv.refl _) (Equiv.equivPUnit (Fin 1)))
  let bP : OrthonormalBasis (Fin (d + 1)) ℝ (WithLp 2 (H × ℝ)) :=
    (bH.prod bR).reindex eIdx.symm
  let m₁ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] H := bH.repr.symm
  let m₁₂ : EuclideanSpace ℝ (Fin (d + 1)) ≃ₗᵢ[ℝ] WithLp 2 (H × ℝ) := bP.repr.symm
  let eLp : (Fin d → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin d) := MeasurableEquiv.toLp 2 (Fin d → ℝ)
  have heLp : MeasurePreserving eLp volume volume := PiLp.volume_preserving_toLp _
  have h12 : MeasurePreserving (WithLp.toLp 2 : (Fin (d + 1) → ℝ) →
      EuclideanSpace ℝ (Fin (d + 1))) volume volume :=
    PiLp.volume_preserving_toLp _
  let succEquiv : ℝ × (Fin d → ℝ) ≃ᵐ (Fin (d + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  have hsucc : MeasurePreserving succEquiv (volume.prod volume) volume :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)).symm
  have hswap : MeasurePreserving (Prod.swap : (Fin d → ℝ) × ℝ → ℝ × (Fin d → ℝ))
      (volume.prod volume) (volume.prod volume) :=
    Measure.measurePreserving_swap (μ := (volume : Measure (Fin d → ℝ))) (ν := (volume : Measure ℝ))
  have h1_symm : MeasurePreserving (fun x : H ↦ WithLp.ofLp (m₁.symm x))
      volume volume :=
    MeasurePreserving.comp heLp.symm m₁.symm.measurePreserving
  have hcomp :
      MeasurePreserving
        (m₁₂ ∘ (WithLp.toLp 2) ∘ succEquiv ∘ Prod.swap ∘
          Prod.map (fun x : H ↦ WithLp.ofLp (m₁.symm x)) id)
        (volume.prod volume) volume :=
    m₁₂.measurePreserving.comp (h12.comp (hsucc.comp (hswap.comp
      (h1_symm.prod (MeasurePreserving.id volume)))))
  refine hcomp.congr
    (WithLp.linearEquiv 2 ℝ (H × ℝ)).symm.continuous_of_finiteDimensional.measurable
    (ae_of_all _ fun ⟨x, t⟩ ↦ ?_)
  let v : EuclideanSpace ℝ (Fin (d + 1)) :=
    WithLp.toLp 2 (succEquiv (t, WithLp.ofLp (m₁.symm x)))
  have hv_fst : ∀ i : Fin d, v.ofLp (eIdx.symm (Sum.inl i)) = (bH.repr x).ofLp i := by
    intro i
    have hid : eIdx.symm (Sum.inl i) = Fin.castAdd 1 i := by
      simp [eIdx, finSumFinEquiv_apply_left]
    rw [hid]
    simp [v, succEquiv, MeasurableEquiv.piFinSuccAbove, m₁, Fin.snoc]
  have hv_snd : v.ofLp (eIdx.symm (Sum.inr ())) = t := by
    have hid : eIdx.symm (Sum.inr ()) = Fin.last d := by
      ext; simp [eIdx, finSumFinEquiv_apply_right]
    rw [hid]
    simp [v, succEquiv, MeasurableEquiv.piFinSuccAbove]
  change m₁₂ v = WithLp.toLp 2 (x, t)
  apply WithLp.ofLp_injective
  ext
  · apply bH.repr.injective
    ext i
    rw [OrthonormalBasis.repr_apply_apply]
    have hinner :
        ⟪bH i, (m₁₂ v).ofLp.fst⟫_ℝ = ⟪WithLp.toLp 2 (bH i, (0 : ℝ)), m₁₂ v⟫_ℝ := by
      simp [WithLp.prod_inner_apply]
    have hbasis : WithLp.toLp 2 (bH i, (0 : ℝ)) = bP (eIdx.symm (Sum.inl i)) := by
      simp [bP, OrthonormalBasis.prod_apply]
    rw [hinner, hbasis, ← OrthonormalBasis.repr_apply_apply]
    have hrepr : bP.repr (m₁₂ v) = v := bP.repr.apply_symm_apply v
    rw [hrepr, hv_fst]
  · apply bR.repr.injective
    ext u
    rcases u with ⟨⟩
    rw [OrthonormalBasis.repr_apply_apply]
    have hinner :
        ⟪bR (), (m₁₂ v).ofLp.snd⟫_ℝ = ⟪WithLp.toLp 2 ((0 : H), bR ()), m₁₂ v⟫_ℝ := by
      simp [WithLp.prod_inner_apply]
    have hbasis : WithLp.toLp 2 ((0 : H), bR ()) = bP (eIdx.symm (Sum.inr ())) := by
      simp [bP, OrthonormalBasis.prod_apply]
    rw [hinner, hbasis, ← OrthonormalBasis.repr_apply_apply]
    have hrepr : bP.repr (m₁₂ v) = v := bP.repr.apply_symm_apply v
    rw [hrepr, hv_snd, OrthonormalBasis.repr_apply_apply]
    simp [bR]

private noncomputable def unitSphereProj {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    (x : TimeVec n) : sphere (0 : TimeVec n) 1 :=
  if hx : x = 0 then u
  else ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩

private lemma continuousAt_unitSphereProj {n : ℕ} (u : sphere (0 : TimeVec n) 1)
    {x₀ : TimeVec n} (hx₀ : x₀ ≠ 0) :
    ContinuousAt (unitSphereProj u) x₀ := by
  have h_amb : Tendsto (fun x : TimeVec n ↦ ‖x‖⁻¹ • x) (𝓝 x₀) (𝓝 (‖x₀‖⁻¹ • x₀)) :=
    (continuousAt_id.norm.inv₀ (norm_ne_zero_iff.mpr hx₀)).smul continuousAt_id
  have h_eq : (fun x : TimeVec n ↦ (unitSphereProj u x : TimeVec n)) =ᶠ[𝓝 x₀]
      fun x : TimeVec n ↦ ‖x‖⁻¹ • x := by
    filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
    simp [unitSphereProj, hx]
  have hu0 : (unitSphereProj u x₀ : TimeVec n) = ‖x₀‖⁻¹ • x₀ := by
    simp [unitSphereProj, hx₀]
  rw [ContinuousAt, nhds_subtype_eq_comap, Filter.tendsto_comap_iff, hu0]
  exact h_amb.congr' h_eq.symm

/-- Differentiability and Jacobian determinant of the polar-graph chart map
$(\gamma, r) \mapsto (r \gamma, r\sqrt{1 - \|\gamma\|^2})$ on `WithLp 2 (H × ℝ)`. -/
private lemma hasFDerivAt_and_abs_det_polarGraph {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {γ : H} (hγ : ‖γ‖ < 1) {r : ℝ} (hr : 0 < r) :
    ∃ f' : WithLp 2 (H × ℝ) →L[ℝ] WithLp 2 (H × ℝ),
      HasFDerivAt (fun p : WithLp 2 (H × ℝ) ↦
        WithLp.toLp 2 ((WithLp.ofLp p).2 • (WithLp.ofLp p).1,
          (WithLp.ofLp p).2 * Real.sqrt (1 - ‖(WithLp.ofLp p).1‖ ^ 2)))
        f' (WithLp.toLp 2 (γ, r)) ∧
      |f'.det| = r ^ (Module.finrank ℝ H) * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) := by
  let P := WithLp 2 (H × ℝ)
  let toP : H × ℝ →L[ℝ] P :=
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (H × ℝ)).symm.toLinearMap
      cont := (WithLp.linearEquiv 2 ℝ (H × ℝ)).symm.continuous_of_finiteDimensional }
  let fstP : P →L[ℝ] H :=
    { toLinearMap := (LinearMap.fst ℝ H ℝ).comp (WithLp.linearEquiv 2 ℝ (H × ℝ)).toLinearMap
      cont := (LinearMap.fst ℝ H ℝ).continuous_of_finiteDimensional.comp
        (WithLp.linearEquiv 2 ℝ (H × ℝ)).continuous_of_finiteDimensional }
  let sndP : P →L[ℝ] ℝ :=
    { toLinearMap := (LinearMap.snd ℝ H ℝ).comp (WithLp.linearEquiv 2 ℝ (H × ℝ)).toLinearMap
      cont := (LinearMap.snd ℝ H ℝ).continuous_of_finiteDimensional.comp
        (WithLp.linearEquiv 2 ℝ (H × ℝ)).continuous_of_finiteDimensional }
  let Φ₁ : P → P := fun p ↦ toP (sndP p • fstP p, sndP p)
  let Φ₂ : P → P := fun q ↦ toP (fstP q, Real.sqrt (sndP q ^ 2 - ‖fstP q‖ ^ 2))
  let p₀ : P := WithLp.toLp 2 (γ, r)
  let q₀ : P := Φ₁ p₀
  have h1_pos : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith [norm_nonneg γ]
  have hsq1_ne : Real.sqrt (1 - ‖γ‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1_pos).ne'
  have hq₀_rad : 0 < sndP q₀ ^ 2 - ‖fstP q₀‖ ^ 2 := by
    change 0 < r ^ 2 - ‖r • γ‖ ^ 2
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, ← mul_one_sub]
    exact mul_pos (sq_pos_of_pos hr) h1_pos
  have hq₀_sqrt : Real.sqrt (sndP q₀ ^ 2 - ‖fstP q₀‖ ^ 2) = r * Real.sqrt (1 - ‖γ‖ ^ 2) := by
    change Real.sqrt (r ^ 2 - ‖r • γ‖ ^ 2) = _
    rw [norm_smul, Real.norm_of_nonneg hr.le, mul_pow, ← mul_one_sub,
      Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  let L₁ : P →L[ℝ] P :=
    toP.comp ((r • fstP + sndP.smulRight γ).prod sndP)
  have hd₁ : HasFDerivAt Φ₁ L₁ p₀ := by
    have hsm : HasFDerivAt (fun p : P ↦ sndP p • fstP p) (r • fstP + sndP.smulRight γ) p₀ := by
      have h0 := (sndP.hasFDerivAt (x := p₀)).smul (fstP.hasFDerivAt (x := p₀))
      have heq_f : (fun p : P ↦ sndP p • fstP p) = ⇑sndP • ⇑fstP := rfl
      have heq_d :
          (sndP p₀ • fstP + sndP.smulRight (fstP p₀)) = r • fstP + sndP.smulRight γ := rfl
      rw [heq_f, ← heq_d]
      exact h0
    exact toP.hasFDerivAt.comp p₀ (hsm.prodMk sndP.hasFDerivAt)
  let α_q : ℝ := (2 * (r * Real.sqrt (1 - ‖γ‖ ^ 2)))⁻¹
  let L₂_snd : P →L[ℝ] ℝ :=
    α_q • ((2 * r) • sndP - (2 : ℝ) • ((innerSL ℝ (r • γ)).comp fstP))
  let L₂ : P →L[ℝ] P := toP.comp (fstP.prod L₂_snd)
  have hd₂ : HasFDerivAt Φ₂ L₂ q₀ := by
    have hsq_snd : HasFDerivAt (fun q : P ↦ sndP q ^ 2) ((2 * r) • sndP) q₀ := by
      have h0 := (sndP.hasFDerivAt (x := q₀)).pow 2
      have heq_d : ((2 • sndP q₀ ^ (2 - 1)) • sndP) = (2 * r) • sndP := by
        change (2 • r ^ 1) • sndP = (2 * r) • sndP
        rw [pow_one, nsmul_eq_mul]
        norm_num
      rw [← heq_d]
      exact h0
    have hsq_fst : HasFDerivAt (fun q : P ↦ ‖fstP q‖ ^ 2)
        ((2 : ℝ) • ((innerSL ℝ (r • γ)).comp fstP)) q₀ := by
      have h0 := (hasFDerivAt_norm_sq_inner (fstP q₀)).comp q₀ (fstP.hasFDerivAt (x := q₀))
      have heq_d :
          (((2 : ℝ) • innerSL ℝ (fstP q₀)).comp fstP) =
            (2 : ℝ) • ((innerSL ℝ (r • γ)).comp fstP) := by
        change ((2 : ℝ) • innerSL ℝ (r • γ)).comp fstP = _
        ext v; simp
      rw [← heq_d]
      exact h0
    have hsqrt_q := (hsq_snd.sub hsq_fst).sqrt hq₀_rad.ne'
    have hsqrt_q' : HasFDerivAt (fun q : P ↦ Real.sqrt (sndP q ^ 2 - ‖fstP q‖ ^ 2))
        L₂_snd q₀ := by
      refine hsqrt_q.congr_fderiv ?_
      dsimp only [L₂_snd, α_q]
      change (1 / (2 * Real.sqrt (sndP q₀ ^ 2 - ‖fstP q₀‖ ^ 2))) • _ = _
      rw [hq₀_sqrt, one_div]
    exact toP.hasFDerivAt.comp q₀ (fstP.hasFDerivAt.prodMk hsqrt_q')
  have hev_comp : (fun p : P ↦
      WithLp.toLp 2 ((WithLp.ofLp p).2 • (WithLp.ofLp p).1,
        (WithLp.ofLp p).2 * Real.sqrt (1 - ‖(WithLp.ofLp p).1‖ ^ 2))) =ᶠ[𝓝 p₀]
      Φ₂ ∘ Φ₁ := by
    filter_upwards [(isOpen_lt continuous_const sndP.continuous).mem_nhds
      (show (0 : ℝ) < sndP p₀ from hr)] with p (hp : 0 < sndP p)
    rcases p with ⟨⟨η, ρ⟩⟩
    have hρ : 0 < ρ := hp
    have hsq : Real.sqrt (ρ ^ 2 - ‖ρ • η‖ ^ 2) = ρ * Real.sqrt (1 - ‖η‖ ^ 2) := by
      rw [norm_smul, Real.norm_of_nonneg hρ.le, mul_pow, ← mul_one_sub,
        Real.sqrt_mul (sq_nonneg ρ), Real.sqrt_sq hρ.le]
    change WithLp.toLp 2 (ρ • η, ρ * Real.sqrt (1 - ‖η‖ ^ 2)) =
      WithLp.toLp 2 (ρ • η, Real.sqrt (ρ ^ 2 - ‖ρ • η‖ ^ 2))
    rw [hsq]
  refine ⟨L₂.comp L₁, (hd₂.comp p₀ hd₁).congr_of_eventuallyEq hev_comp, ?_⟩
  let bH := stdOrthonormalBasis ℝ H
  let bR := OrthonormalBasis.singleton Unit ℝ
  let bP := bH.prod bR
  have hbP_inl : ∀ j, bP (Sum.inl j) = WithLp.toLp 2 (bH j, 0) := by
    intro j; apply WithLp.ofLp_injective; ext <;> simp [bP]
  have hbP_inr : ∀ u, bP (Sum.inr u) = WithLp.toLp 2 (0, 1) := by
    intro u; apply WithLp.ofLp_injective; ext <;> simp [bP, bR]
  have hrepr_inl : ∀ (a : H) (b : ℝ) (i : Fin (Module.finrank ℝ H)),
      (bP.repr (WithLp.toLp 2 (a, b))).ofLp (Sum.inl i) = (bH.repr a).ofLp i := by
    intro a b i
    dsimp only [bP]
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.prod_apply, Sum.elim_inl]
    simp [WithLp.prod_inner_apply, OrthonormalBasis.repr_apply_apply]
  have hrepr_inr : ∀ (a : H) (b : ℝ) (u : Unit),
      (bP.repr (WithLp.toLp 2 (a, b))).ofLp (Sum.inr u) = b := by
    intro a b u
    dsimp only [bP]
    rw [OrthonormalBasis.repr_apply_apply, OrthonormalBasis.prod_apply, Sum.elim_inr]
    simp [bR, WithLp.prod_inner_apply]
  have hdet₁ : L₁.det = r ^ (Module.finrank ℝ H) := by
    change L₁.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix bP.toBasis]
    have hL₁_eval : ∀ (a : H) (b : ℝ),
        L₁ (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (r • a + b • γ, b) :=
      fun _ _ ↦ rfl
    have hmat : LinearMap.toMatrix bP.toBasis bP.toBasis L₁.toLinearMap =
        Matrix.fromBlocks (r • (1 : Matrix (Fin (Module.finrank ℝ H)) _ ℝ))
          (Matrix.of fun i (_ : Unit) ↦ (bH.repr γ).ofLp i) 0 (1 : Matrix Unit Unit ℝ) := by
      ext (i | u₁) (j | u₂)
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inl, ContinuousLinearMap.coe_coe,
          hL₁_eval, zero_smul, add_zero, hrepr_inl, map_smul, PiLp.smul_apply, smul_eq_mul,
          bH.repr_self, Matrix.fromBlocks_apply₁₁, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul]
        simp
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inr, ContinuousLinearMap.coe_coe,
          hL₁_eval, smul_zero, zero_add, one_smul, hrepr_inl, Matrix.fromBlocks_apply₁₂,
          Matrix.of_apply]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inl, ContinuousLinearMap.coe_coe,
          hL₁_eval, hrepr_inr, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inr, ContinuousLinearMap.coe_coe,
          hL₁_eval, hrepr_inr, Matrix.fromBlocks_apply₂₂, Matrix.one_apply]
        simp [Subsingleton.elim u₁ u₂]
    rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_smul, Matrix.det_one, mul_one,
      Fintype.card_fin, Matrix.det_one, mul_one]
  have hdet₂ : L₂.det = (Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹ := by
    change L₂.toLinearMap.det = _
    rw [← LinearMap.det_toMatrix bP.toBasis]
    have hL₂_eval : ∀ (a : H) (b : ℝ),
        L₂ (WithLp.toLp 2 (a, b)) = WithLp.toLp 2 (a, L₂_snd (WithLp.toLp 2 (a, b))) :=
      fun _ _ ↦ rfl
    have hmat : LinearMap.toMatrix bP.toBasis bP.toBasis L₂.toLinearMap =
        Matrix.fromBlocks (1 : Matrix (Fin (Module.finrank ℝ H)) _ ℝ) 0
          (Matrix.of fun (_ : Unit) j ↦ L₂_snd (bP (Sum.inl j)))
          (Matrix.diagonal fun _ : Unit ↦ (Real.sqrt (1 - ‖γ‖ ^ 2))⁻¹) := by
      ext (i | u₁) (j | u₂)
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inl, ContinuousLinearMap.coe_coe,
          hL₂_eval, hrepr_inl, bH.repr_self, Matrix.fromBlocks_apply₁₁, Matrix.one_apply]
        simp
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inr, ContinuousLinearMap.coe_coe,
          hL₂_eval, hrepr_inl, map_zero, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        rfl
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inl, ContinuousLinearMap.coe_coe,
          hL₂_eval, hrepr_inr, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, hbP_inl]
      · rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
          OrthonormalBasis.coe_toBasis_repr_apply, hbP_inr, ContinuousLinearMap.coe_coe,
          hL₂_eval, hrepr_inr, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
        simp only [Subsingleton.elim u₁ u₂, ↓reduceIte]
        dsimp only [L₂_snd, α_q]
        change ((2 * (r * Real.sqrt (1 - ‖γ‖ ^ 2)))⁻¹ *
          ((2 * r) * 1 - 2 * ⟪r • γ, 0⟫_ℝ)) = _
        simp only [inner_zero_right, mul_zero, sub_zero, mul_one]
        have hr_ne : r ≠ 0 := hr.ne'
        field_simp [hr_ne, hsq1_ne]
    rw [hmat, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, Matrix.det_diagonal]
    simp
  change |(L₂.toLinearMap.comp L₁.toLinearMap).det| = _
  rw [LinearMap.det_comp]
  change |L₂.det * L₁.det| = _
  rw [hdet₂, hdet₁, abs_mul,
    abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr h1_pos)),
    abs_of_pos (pow_pos hr _), mul_comm, Real.sqrt_eq_rpow, ← Real.rpow_neg h1_pos.le]
  congr 1
  norm_num

/-- Integration over $S^{n-1}$ ($n \ge 2$) in the orthogonal graph chart $\sigma_u(\gamma)$ for
a continuous integrand supported in $\{\langle u, \sigma \rangle > 1/2\}$. -/
theorem integral_sphere_chart_of_tsupport_subset {n : ℕ} (hn : 2 ≤ n)
    (u : sphere (0 : TimeVec n) 1) {g : sphere (0 : TimeVec n) 1 → ℂ}
    (hg_cont : Continuous g)
    (hg_supp :
      tsupport g ⊆ {σ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}) :
    ∫ σ : sphere (0 : TimeVec n) 1, g σ ∂(unitSphereMeasure n) =
      ∫ γ : SphereTangent n u,
        ((sphereChartCutoff u γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
          g (sphereGraphPt u γ) := by
  let H := SphereTangent n u
  have hfin_H : Module.finrank ℝ H = n - 1 := finrank_sphereTangent u
  have : Nontrivial H := Module.finrank_pos_iff.mp (by rw [hfin_H]; omega)
  have : Nontrivial (TimeVec n) :=
    Module.finrank_pos_iff.mp (by rw [finrank_euclideanSpace, Fintype.card_fin]; omega)
  let fwd : H × ℝ →ₗ[ℝ] TimeVec n :=
    (H.subtype.comp (LinearMap.fst ℝ H ℝ)) +
      ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (u : TimeVec n)).comp (LinearMap.snd ℝ H ℝ)
  let fwd_lp : WithLp 2 (H × ℝ) →ₗ[ℝ] TimeVec n :=
    fwd.comp (WithLp.linearEquiv 2 ℝ (H × ℝ)).toLinearMap
  have hfwd_inner : ∀ p q : WithLp 2 (H × ℝ), ⟪fwd_lp p, fwd_lp q⟫_ℝ = ⟪p, q⟫_ℝ := by
    rintro ⟨⟨γ₁, t₁⟩⟩ ⟨⟨γ₂, t₂⟩⟩
    simp only [fwd_lp, fwd, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, Submodule.coe_subtype, LinearMap.smulRight_apply, LinearMap.id_apply,
      LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply, AddEquiv.toFun_eq_coe,
      WithLp.addEquiv_apply]
    have ho1 : ⟪(γ₁ : TimeVec n), t₂ • (u : TimeVec n)⟫_ℝ = 0 := by
      rw [inner_smul_right, real_inner_comm, inner_unit_sphereTangent, mul_zero]
    have ho2 : ⟪t₁ • (u : TimeVec n), (γ₂ : TimeVec n)⟫_ℝ = 0 := by
      rw [inner_smul_left, inner_unit_sphereTangent, mul_zero]
    rw [inner_add_left, inner_add_right, inner_add_right, ho1, ho2, add_zero, zero_add,
      inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere,
      one_pow, mul_one]
    simp [WithLp.prod_inner_apply, mul_comm]
  have hfin_eq : Module.finrank ℝ (WithLp 2 (H × ℝ)) = Module.finrank ℝ (TimeVec n) := by
    rw [(WithLp.linearEquiv 2 ℝ (H × ℝ)).finrank_eq, Module.finrank_prod, Module.finrank_self,
      hfin_H, finrank_euclideanSpace, Fintype.card_fin]
    omega
  let e_orth : WithLp 2 (H × ℝ) ≃ₗᵢ[ℝ] TimeVec n :=
    (fwd_lp.isometryOfInner hfwd_inner).toLinearIsometryEquiv hfin_eq
  let b_rad : ContDiffBump (1 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  let c_rad : ℝ := ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * b_rad r
  have hc_rad_pos : 0 < c_rad := by
    have hint : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * b_rad r) (Ioi (0 : ℝ)) volume := by
      rw [← integrable_indicator_iff measurableSet_Ioi]
      exact (((continuous_id.pow (n - 1)).mul b_rad.continuous).integrable_of_hasCompactSupport
        b_rad.hasCompactSupport.mul_left).indicator measurableSet_Ioi
    rw [integral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun r hr ↦
        mul_nonneg (pow_nonneg hr.le _) b_rad.nonneg) hint]
    have hsub : Ioo (3 / 4 : ℝ) (5 / 4) ⊆
        Function.support (fun r : ℝ ↦ r ^ (n - 1) * b_rad r) ∩ Ioi 0 := by
      intro r hr
      rw [mem_Ioo] at hr
      refine ⟨mul_ne_zero (pow_ne_zero _ (by norm_num at hr; linarith)) ?_,
        mem_Ioi.mpr (by norm_num at hr; linarith)⟩
      have hb1 : b_rad r = 1 := b_rad.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le]
        dsimp [b_rad]
        norm_num at hr
        constructor <;> linarith)
      rw [hb1]; exact one_ne_zero
    have hmeas_pos : 0 < volume (Ioo (3 / 4 : ℝ) (5 / 4)) := by
      rw [Real.volume_Ioo]; norm_num
    have hrest : (volume.restrict (Ioi (0 : ℝ)))
        (Function.support fun r : ℝ ↦ r ^ (n - 1) * b_rad r) =
        volume (Function.support (fun r : ℝ ↦ r ^ (n - 1) * b_rad r) ∩ Ioi 0) :=
      Measure.restrict_apply
        (((continuous_id.pow (n - 1)).mul b_rad.continuous).isOpen_support.measurableSet)
    rw [hrest]
    exact lt_of_lt_of_le hmeas_pos (measure_mono hsub)
  let η_rad : ℝ → ℝ := fun r ↦ c_rad⁻¹ * b_rad r
  have hη_rad_int : ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * η_rad r = 1 := by
    have heq : (fun r : ℝ ↦ r ^ (n - 1) * η_rad r) =
        fun r ↦ c_rad⁻¹ * (r ^ (n - 1) * b_rad r) := by ext r; dsimp [η_rad]; ring
    rw [heq, integral_const_mul, inv_mul_cancel₀ hc_rad_pos.ne']
  let G : TimeVec n → ℂ := fun x ↦
    if x = 0 then 0 else ((η_rad ‖x‖ : ℝ) : ℂ) * g (unitSphereProj u x)
  have hG_cont : Continuous G := by
    rw [continuous_iff_continuousAt]; intro x₀
    by_cases hx₀ : x₀ = 0
    · subst hx₀
      have hev : G =ᶠ[𝓝 (0 : TimeVec n)] 0 := by
        filter_upwards [ball_mem_nhds (0 : TimeVec n) (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        rw [mem_ball_zero_iff] at hx
        by_cases hx0 : x = 0
        · simp [G, hx0]
        · have hb0 : b_rad ‖x‖ = 0 := b_rad.zero_of_le_dist (by
            rw [Real.dist_eq, le_abs]; right; dsimp [b_rad]; linarith [norm_nonneg x])
          simp [G, hx0, η_rad, hb0]
      exact continuousAt_const.congr_of_eventuallyEq hev
    · have hev : G =ᶠ[𝓝 x₀] fun x ↦ ((η_rad ‖x‖ : ℝ) : ℂ) * g (unitSphereProj u x) := by
        filter_upwards [isOpen_ne.mem_nhds hx₀] with x hx
        simp [G, hx]
      refine ContinuousAt.congr ?_ hev.symm
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((continuous_const.mul b_rad.continuous).continuousAt.comp
          continuousAt_id.norm)).mul
        (hg_cont.continuousAt.comp (continuousAt_unitSphereProj u hx₀))
  have hG_supp : HasCompactSupport G := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : TimeVec n) 2) fun x hx ↦ ?_
    by_contra hnot
    rw [mem_closedBall_zero_iff, not_le] at hnot
    have hb0 : b_rad ‖x‖ = 0 := b_rad.zero_of_le_dist (by
      rw [Real.dist_eq, le_abs]; left; dsimp [b_rad]; linarith)
    apply hx
    by_cases hx0 : x = 0 <;> simp [G, hx0, η_rad, hb0]
  have hG_int : Integrable G volume := hG_cont.integrable_of_hasCompactSupport hG_supp
  -- Step 1: Polar coordinate integration expresses `∫ x, G x` as `∫ σ, g σ ∂(unitSphereMeasure n)`.
  have hpolar :
      ∫ x : TimeVec n, G x = ∫ σ : sphere (0 : TimeVec n) 1, g σ ∂(unitSphereMeasure n) := by
    rw [TauCeti.integral_eq_integral_toSphere_integral_Ioi G hG_int]
    have hfin_T : Module.finrank ℝ (TimeVec n) = n := by
      rw [finrank_euclideanSpace, Fintype.card_fin]
    rw [hfin_T]
    refine integral_congr_ae (ae_of_all _ fun σ ↦ ?_)
    dsimp only
    have hray : ∀ r ∈ Ioi (0 : ℝ),
        r ^ (n - 1) • G (r • (σ : TimeVec n)) =
          ((r ^ (n - 1) * η_rad r : ℝ) : ℂ) * g σ := by
      intro r (hr : 0 < r)
      have hσ_ne : (σ : TimeVec n) ≠ 0 := by
        intro h0; have hn1 := norm_eq_of_mem_sphere σ; rw [h0, norm_zero] at hn1; norm_num at hn1
      have hne : r • (σ : TimeVec n) ≠ 0 := smul_ne_zero hr.ne' hσ_ne
      have hnorm_r : ‖r • (σ : TimeVec n)‖ = r := by
        rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere, mul_one]
      have hproj_r : unitSphereProj u (r • (σ : TimeVec n)) = σ := by
        ext i
        simp [unitSphereProj, hne, hnorm_r, smul_smul, inv_mul_cancel₀ hr.ne']
      dsimp only [G, η_rad]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hnorm_r, hproj_r, Complex.real_smul,
        Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    have hint_eq : (∫ r : ℝ in Ioi (0 : ℝ), ((r ^ (n - 1) * η_rad r : ℝ) : ℂ)) =
        ((∫ r : ℝ in Ioi (0 : ℝ), r ^ (n - 1) * η_rad r : ℝ) : ℂ) := integral_ofReal
    rw [setIntegral_congr_fun measurableSet_Ioi hray, integral_mul_const, hint_eq,
      hη_rad_int, Complex.ofReal_one, one_mul]
  -- Step 2: Pull back `∫ x, G x` via `e_orth` and the polar-graph diffeomorphism `Ψ` on `H × ℝ`.
  let P := WithLp 2 (H × ℝ)
  let Ψ : P → P := fun p ↦
    WithLp.toLp 2 ((WithLp.ofLp p).2 • (WithLp.ofLp p).1,
      (WithLp.ofLp p).2 * Real.sqrt (1 - ‖(WithLp.ofLp p).1‖ ^ 2))
  let U_dom : Set P :=
    {p : P | ‖(WithLp.ofLp p).1‖ < 7 / 8 ∧ 1 / 4 < (WithLp.ofLp p).2 ∧ (WithLp.ofLp p).2 < 7 / 4}
  have hU_open : IsOpen U_dom := by
    have hc1 : Continuous (fun p : P ↦ ‖(WithLp.ofLp p).1‖) := by fun_prop
    have hc2 : Continuous (fun p : P ↦ (WithLp.ofLp p).2) := by fun_prop
    exact (isOpen_lt hc1 continuous_const).inter
      ((isOpen_lt continuous_const hc2).inter (isOpen_lt hc2 continuous_const))
  have hΨ_inj : InjOn Ψ U_dom := by
    rintro ⟨⟨γ₁, r₁⟩⟩ hp₁ ⟨⟨γ₂, r₂⟩⟩ hp₂ heq
    dsimp only [U_dom, mem_ofPred_eq, WithLp.ofLp_toLp] at hp₁ hp₂
    have h1 := congrArg (fun p : P ↦ (WithLp.ofLp p).1) heq
    have h2 := congrArg (fun p : P ↦ (WithLp.ofLp p).2) heq
    dsimp only [Ψ, WithLp.ofLp_toLp] at h1 h2
    have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
      have hsum1 : ‖r₁ • γ₁‖ ^ 2 + (r₁ * Real.sqrt (1 - ‖γ₁‖ ^ 2)) ^ 2 = r₁ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hp₁.2.1]), mul_pow, mul_pow,
          Real.sq_sqrt (by nlinarith [norm_nonneg γ₁, hp₁.1])]
        ring
      have hsum2 : ‖r₂ • γ₂‖ ^ 2 + (r₂ * Real.sqrt (1 - ‖γ₂‖ ^ 2)) ^ 2 = r₂ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hp₂.2.1]), mul_pow, mul_pow,
          Real.sq_sqrt (by nlinarith [norm_nonneg γ₂, hp₂.1])]
        ring
      rw [← hsum1, ← hsum2, h1, h2]
    have hr_eq : r₁ = r₂ := by
      nlinarith [hp₁.2.1, hp₂.2.1]
    subst hr_eq
    have hγ_eq : γ₁ = γ₂ := smul_right_injective H (by linarith [hp₁.2.1] : r₁ ≠ 0) h1
    subst hγ_eq
    rfl
  have hsupp_img : Function.support (G ∘ e_orth) ⊆ Ψ '' U_dom := by
    rintro ⟨⟨γ₀, t₀⟩⟩ hp
    have hx_ne : e_orth (WithLp.toLp 2 (γ₀, t₀)) ≠ 0 := fun h0 ↦ hp (by simp [G, h0])
    have hb_ne : b_rad ‖e_orth (WithLp.toLp 2 (γ₀, t₀))‖ ≠ 0 := by
      intro hb0
      apply hp
      rw [Function.comp_apply]
      dsimp only [G]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne]
      dsimp only [η_rad]
      rw [hb0]
      simp
    have hnorm_b : |‖e_orth (WithLp.toLp 2 (γ₀, t₀))‖ - 1| < 1 / 2 := by
      by_contra hge
      push Not at hge
      exact hb_ne (b_rad.zero_of_le_dist (by simpa [Real.dist_eq, b_rad] using hge))
    rw [abs_lt] at hnorm_b
    let r : ℝ := ‖e_orth (WithLp.toLp 2 (γ₀, t₀))‖
    have hr_pos : 0 < r := norm_pos_iff.mpr hx_ne
    have hg_ne : g (unitSphereProj u (e_orth (WithLp.toLp 2 (γ₀, t₀)))) ≠ 0 := by
      intro hg0
      apply hp
      rw [Function.comp_apply]
      dsimp only [G]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne, hg0, mul_zero]
    have hcap := hg_supp (subset_tsupport g hg_ne)
    dsimp only [mem_ofPred_eq, unitSphereProj] at hcap
    split_ifs at hcap with hx0
    · exact absurd hx0 hx_ne
    · have hinner_t : ⟪(u : TimeVec n), e_orth (WithLp.toLp 2 (γ₀, t₀))⟫_ℝ = t₀ := by
        simp only [e_orth, LinearIsometry.coe_toLinearIsometryEquiv, LinearMap.coe_isometryOfInner,
          fwd_lp, fwd, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
          LinearMap.snd_apply, Submodule.coe_subtype, LinearMap.smulRight_apply, LinearMap.id_apply,
          LinearEquiv.coe_toLinearMap, WithLp.linearEquiv_apply, AddEquiv.toFun_eq_coe,
          WithLp.addEquiv_apply]
        rw [inner_add_right, inner_unit_sphereTangent, zero_add, inner_smul_right,
          real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, mul_one]
      rw [inner_smul_right, hinner_t] at hcap
      have ht₀_pos : 0 < t₀ := by
        have : 1 / 2 * r < t₀ := by
          have h1 : 1 / 2 < r⁻¹ * t₀ := hcap
          calc 1 / 2 * r = (1 / 2) * r := rfl
            _ < (r⁻¹ * t₀) * r := by gcongr
            _ = t₀ := by field_simp [hr_pos.ne']
        linarith
      let γ : H := r⁻¹ • γ₀
      have hnorm_sq : ‖γ₀‖ ^ 2 + t₀ ^ 2 = r ^ 2 := by
        have h1 := e_orth.norm_map (WithLp.toLp 2 (γ₀, t₀))
        have h2 : ‖WithLp.toLp 2 (γ₀, t₀)‖ ^ 2 = r ^ 2 := by dsimp [r]; rw [← h1]
        rw [WithLp.prod_norm_sq_eq_of_L2] at h2
        simpa using h2
      have hγ_lt : ‖γ‖ < 7 / 8 := by
        have hγ_sq : ‖γ‖ ^ 2 < 3 / 4 := by
          dsimp only [γ]
          rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
          have ht_sq : (1 / 4 : ℝ) * r ^ 2 < t₀ ^ 2 := by
            have : 1 / 2 * r < t₀ := by
              have h1 : 1 / 2 < r⁻¹ * t₀ := hcap
              calc 1 / 2 * r = (1 / 2) * r := rfl
                _ < (r⁻¹ * t₀) * r := by gcongr
                _ = t₀ := by field_simp [hr_pos.ne']
            nlinarith
          have hγ₀_sq : ‖γ₀‖ ^ 2 < (3 / 4) * r ^ 2 := by linarith
          calc (r⁻¹) ^ 2 * ‖γ₀‖ ^ 2 < (r⁻¹) ^ 2 * ((3 / 4) * r ^ 2) := by gcongr
            _ = 3 / 4 := by field_simp [hr_pos.ne']
        nlinarith [norm_nonneg γ]
      refine ⟨WithLp.toLp 2 (γ, r), ⟨hγ_lt, by linarith, by linarith⟩, ?_⟩
      apply WithLp.ofLp_injective
      ext
      · simp [Ψ, γ, smul_smul, mul_inv_cancel₀ hr_pos.ne']
      · dsimp only [Ψ, WithLp.ofLp_toLp, γ]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), mul_pow]
        have h1sub : 1 - (r⁻¹) ^ 2 * ‖γ₀‖ ^ 2 = (t₀ / r) ^ 2 := by
          have hr_ne : r ≠ 0 := hr_pos.ne'
          field_simp [hr_ne]
          linarith
        rw [h1sub, Real.sqrt_sq (div_nonneg ht₀_pos.le hr_pos.le)]
        field_simp [hr_pos.ne']
  rw [← hpolar,
    ← e_orth.measurePreserving.integral_comp' (f := e_orth.toHomeomorph.toMeasurableEquiv) G]
  change ∫ x : P, (G ∘ e_orth) x = _
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero
    fun p hp ↦ Function.notMem_support.mp fun hsup ↦ hp (hsupp_img hsup)]
  have hex_f' : ∀ (p : P) (hp : p ∈ U_dom),
      ∃ f'₀ : P →L[ℝ] P, HasFDerivAt Ψ f'₀ p ∧
        |f'₀.det| = (WithLp.ofLp p).2 ^ (Module.finrank ℝ H) *
          (1 - ‖(WithLp.ofLp p).1‖ ^ 2) ^ (-1 / 2 : ℝ) := fun p hp ↦
    hasFDerivAt_and_abs_det_polarGraph (γ := (WithLp.ofLp p).1) (r := (WithLp.ofLp p).2)
      (lt_trans hp.1 (by norm_num)) (lt_trans (by norm_num) hp.2.1)
  classical
  let f' : P → (P →L[ℝ] P) := fun p ↦
    if hp : p ∈ U_dom then (hex_f' p hp).choose else 0
  have hf'_within : ∀ p ∈ U_dom, HasFDerivWithinAt Ψ (f' p) U_dom p := by
    intro p hp
    dsimp only [f']
    split_ifs
    exact (hex_f' p hp).choose_spec.1.hasFDerivWithinAt
  have hf'_det : ∀ p ∈ U_dom,
      |(f' p).det| = (WithLp.ofLp p).2 ^ (Module.finrank ℝ H) *
        (1 - ‖(WithLp.ofLp p).1‖ ^ 2) ^ (-1 / 2 : ℝ) := by
    intro p hp
    dsimp only [f']
    split_ifs
    exact (hex_f' p hp).choose_spec.2
  rw [MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    hU_open.measurableSet hf'_within hΨ_inj (G ∘ e_orth)]
  have hU_pre : (WithLp.toLp 2 : H × ℝ → P) ⁻¹' U_dom =
      ball (0 : H) (7 / 8) ×ˢ Ioo (1 / 4 : ℝ) (7 / 4) := by
    ext ⟨γ, r⟩
    simp only [mem_preimage, U_dom, mem_prod, mem_ball_zero_iff, mem_Ioo]
    rfl
  rw [← measurePreserving_toLp_prod_real.setIntegral_preimage_emb
    (MeasurableEquiv.toLp 2 (H × ℝ)).measurableEmbedding
    (fun p : P ↦ |(f' p).det| • (G ∘ e_orth) (Ψ p)) U_dom]
  rw [hU_pre]
  have hintegrand : ∀ q ∈ ball (0 : H) (7 / 8) ×ˢ Ioo (1 / 4 : ℝ) (7 / 4),
      |(f' (WithLp.toLp 2 q)).det| • (G ∘ e_orth) (Ψ (WithLp.toLp 2 q)) =
        (((sphereChartCutoff u q.1 * (1 - ‖q.1‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
            g (sphereGraphPt u q.1)) *
          ((q.2 ^ (n - 1) * η_rad q.2 : ℝ) : ℂ) := by
    rintro ⟨γ, r⟩ ⟨hγ, hr⟩
    rw [mem_ball_zero_iff] at hγ
    rw [mem_Ioo] at hr
    have hp_mem : WithLp.toLp 2 (γ, r) ∈ U_dom := ⟨hγ, hr.1, hr.2⟩
    rw [hf'_det _ hp_mem]
    have he_val : e_orth (Ψ (WithLp.toLp 2 (γ, r))) = r • sphereGraph u γ := by
      change (r • γ : TimeVec n) + (r * Real.sqrt (1 - ‖γ‖ ^ 2)) • (u : TimeVec n) = _
      dsimp only [sphereGraph]
      rw [smul_add, smul_smul]
    have hsg_norm : ‖sphereGraph u γ‖ = 1 :=
      norm_eq_of_mem_sphere ⟨sphereGraph u γ, sphereGraph_mem_sphere u (by linarith)⟩
    have hx_ne : e_orth (Ψ (WithLp.toLp 2 (γ, r))) ≠ 0 := by
      rw [he_val]
      refine smul_ne_zero (by linarith) fun h0 ↦ ?_
      rw [h0, norm_zero] at hsg_norm
      norm_num at hsg_norm
    have hx_norm : ‖e_orth (Ψ (WithLp.toLp 2 (γ, r)))‖ = r := by
      rw [he_val, norm_smul, Real.norm_of_nonneg (by linarith), hsg_norm, mul_one]
    have hproj : unitSphereProj u (e_orth (Ψ (WithLp.toLp 2 (γ, r)))) = sphereGraphPt u γ := by
      dsimp only [unitSphereProj]
      split_ifs with h
      · exact absurd h hx_ne
      · ext i
        simp only [PiLp.smul_apply, smul_eq_mul, he_val, sphereGraphPt_coe_of_le u (by linarith)]
        rw [norm_smul, Real.norm_of_nonneg (by linarith), hsg_norm, mul_one, ← mul_assoc,
          inv_mul_cancel₀ (by linarith), one_mul]
    dsimp only [Function.comp_apply, G]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hx_ne, hx_norm, hproj, hfin_H, Complex.real_smul]
    by_cases hγ_cap : ‖γ‖ ≤ Real.sqrt 3 / 2
    · rw [sphereChartCutoff_eq_one_of_norm_le u hγ_cap]
      push_cast
      ring
    · push Not at hγ_cap
      have hg0 : g (sphereGraphPt u γ) = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        intro hmem
        have hinner := hg_supp hmem
        rw [mem_ofPred_eq, inner_sphereGraphPt_self u (by linarith)] at hinner
        have hsq1 : 1 / 4 < 1 - ‖γ‖ ^ 2 := by
          calc (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
            _ < Real.sqrt (1 - ‖γ‖ ^ 2) ^ 2 := pow_lt_pow_left₀ hinner (by norm_num) (by norm_num)
            _ = 1 - ‖γ‖ ^ 2 := Real.sq_sqrt (by nlinarith [norm_nonneg γ])
        have hsq2 : 3 / 4 < ‖γ‖ ^ 2 := by
          calc (3 / 4 : ℝ) = (Real.sqrt 3 / 2) ^ 2 := by
                rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
            _ < ‖γ‖ ^ 2 := pow_lt_pow_left₀ hγ_cap (by positivity) (by norm_num)
        linarith
      simp [hg0]
  rw [setIntegral_congr_fun (measurableSet_ball.prod measurableSet_Ioo) hintegrand]
  rw [setIntegral_prod_mul
    (f := fun γ : H ↦
      ((sphereChartCutoff u γ * (1 - ‖γ‖ ^ 2) ^ (-1 / 2 : ℝ) : ℝ) : ℂ) *
        g (sphereGraphPt u γ))
    (g := fun r : ℝ ↦ ((r ^ (n - 1) * η_rad r : ℝ) : ℂ))]
  have hint_r : (∫ r in Ioo (1 / 4 : ℝ) (7 / 4), ((r ^ (n - 1) * η_rad r : ℝ) : ℂ)) = 1 := by
    have hint_r_int : IntegrableOn (fun r : ℝ ↦ r ^ (n - 1) * η_rad r)
        (Ioo (1 / 4 : ℝ) (7 / 4)) volume :=
      (((continuous_id.pow (n - 1)).mul
        (continuous_const.mul b_rad.continuous)).continuousOn.integrableOn_compact
        isCompact_Icc).mono_set Ioo_subset_Icc_self
    have hcomp_ofReal : (∫ r in Ioo (1 / 4 : ℝ) (7 / 4), ((r ^ (n - 1) * η_rad r : ℝ) : ℂ)) =
        Complex.ofRealCLM (∫ r in Ioo (1 / 4 : ℝ) (7 / 4), r ^ (n - 1) * η_rad r) :=
      Complex.ofRealCLM.integral_comp_comm hint_r_int
    rw [hcomp_ofReal]
    have heq_Ioi : (∫ r in Ioo (1 / 4 : ℝ) (7 / 4), r ^ (n - 1) * η_rad r) =
        ∫ r in Ioi (0 : ℝ), r ^ (n - 1) * η_rad r := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; ext r
      simp only [indicator_apply, mem_Ioo, mem_Ioi]
      split_ifs with h1 h2 h2
      · rfl
      · exfalso; linarith [h1.1]
      · have hb0 : b_rad r = 0 := b_rad.zero_of_le_dist (by
          rw [Real.dist_eq, le_abs]
          rw [not_and_or, not_lt, not_lt] at h1
          dsimp [b_rad]
          rcases h1 with hlo | hhi
          · right; linarith
          · left; linarith)
        simp [η_rad, hb0]
      · rfl
    rw [heq_Ioi, hη_rad_int, Complex.ofRealCLM_apply, Complex.ofReal_one]
  rw [hint_r, mul_one]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun γ hγ ↦ ?_
  have hnot_c : γ ∉ tsupport (sphereChartCutoff u) :=
    fun hmem ↦ hγ (tsupport_sphereChartCutoff_subset u hmem)
  simp [image_eq_zero_of_notMem_tsupport hnot_c]

/-- Smooth partition of unity on $S^{n-1}$ separating $+w$, $-w$, and finitely many charts
whose supports are bounded away from $\pm w$ (lines 744–765 of `main.tex`). -/
theorem exists_sphere_chart_partition {n : ℕ} (w : sphere (0 : TimeVec n) 1)
    {δ_cap : ℝ} (hδ0 : 0 < δ_cap) (hδ1 : δ_cap < 1 / 4) :
    ∃ (χ_plus χ_minus : sphere (0 : TimeVec n) 1 → ℝ)
      (k : ℕ) (u_away : Fin k → sphere (0 : TimeVec n) 1)
      (ψ_away : Fin k → sphere (0 : TimeVec n) 1 → ℝ),
      ContDiff ℝ ∞ (fun γ : SphereTangent n w ↦
        sphereChartCutoff w γ * χ_plus (sphereGraphPt w γ)) ∧
      ContDiff ℝ ∞ (fun γ : SphereTangent n (-w) ↦
        sphereChartCutoff (-w) γ * χ_minus (sphereGraphPt (-w) γ)) ∧
      (∀ i, ContDiff ℝ ∞ (fun γ : SphereTangent n (u_away i) ↦
        sphereChartCutoff (u_away i) γ * ψ_away i (sphereGraphPt (u_away i) γ))) ∧
      (∀ σ : sphere (0 : TimeVec n) 1, χ_plus σ + χ_minus σ + ∑ i, ψ_away i σ = 1) ∧
      χ_plus w = 1 ∧ χ_minus (-w) = 1 ∧
      tsupport χ_plus ⊆ {σ | 1 - δ_cap ≤ ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ} ∧
      tsupport χ_minus ⊆ {σ | 1 - δ_cap ≤ ⟪(-w : TimeVec n), (σ : TimeVec n)⟫_ℝ} ∧
      (∀ i, tsupport (ψ_away i) ⊆
        {σ | 1 / 2 < ⟪(u_away i : TimeVec n), (σ : TimeVec n)⟫_ℝ} ∩
          {σ | |⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ| ≤ 1 - δ_cap / 2}) := by
  let b_cap : ContDiffBump (0 : ℝ) := ⟨δ_cap / 2, δ_cap, by positivity, by linarith⟩
  let χp_amb : TimeVec n → ℝ := fun x ↦ b_cap (1 - ⟪(w : TimeVec n), x⟫_ℝ)
  let χm_amb : TimeVec n → ℝ := fun x ↦ b_cap (1 + ⟪(w : TimeVec n), x⟫_ℝ)
  let χa_amb : TimeVec n → ℝ := fun x ↦ 1 - χp_amb x - χm_amb x
  have hχp_cd : ContDiff ℝ ∞ χp_amb :=
    b_cap.contDiff.comp (contDiff_const.sub ((innerSL ℝ (w : TimeVec n)).contDiff))
  have hχm_cd : ContDiff ℝ ∞ χm_amb :=
    b_cap.contDiff.comp (contDiff_const.add ((innerSL ℝ (w : TimeVec n)).contDiff))
  have hχa_cd : ContDiff ℝ ∞ χa_amb := (contDiff_const.sub hχp_cd).sub hχm_cd
  let χ_plus : sphere (0 : TimeVec n) 1 → ℝ := fun σ ↦ χp_amb (σ : TimeVec n)
  let χ_minus : sphere (0 : TimeVec n) 1 → ℝ := fun σ ↦ χm_amb (σ : TimeVec n)
  let χ_away : sphere (0 : TimeVec n) 1 → ℝ := fun σ ↦ χa_amb (σ : TimeVec n)
  have hχp_supp : tsupport χ_plus ⊆ {σ | 1 - δ_cap ≤ ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ} := by
    intro σ hσ
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    have hev : χ_plus =ᶠ[𝓝 σ] 0 := by
      have hopen : IsOpen {τ : sphere (0 : TimeVec n) 1 |
          δ_cap < |1 - ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ|} :=
        isOpen_lt continuous_const
          (continuous_abs.comp (continuous_const.sub
            ((innerSL ℝ (w : TimeVec n)).continuous.comp continuous_subtype_val)))
      have hmem : σ ∈ {τ : sphere (0 : TimeVec n) 1 |
          δ_cap < |1 - ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ|} := by
        change δ_cap < |1 - ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ|
        have hlt : δ_cap < 1 - ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ := lt_sub_comm.mp hnot
        exact lt_of_lt_of_le hlt (le_abs_self _)
      filter_upwards [hopen.mem_nhds hmem] with τ (hτ : δ_cap < _)
      exact b_cap.zero_of_le_dist (by simpa [Real.dist_eq, b_cap] using hτ.le)
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hσ
  have hχm_supp : tsupport χ_minus ⊆ {σ | 1 - δ_cap ≤ ⟪(-w : TimeVec n), (σ : TimeVec n)⟫_ℝ} := by
    intro σ hσ
    by_contra hnot
    rw [mem_ofPred_eq, not_le] at hnot
    change ⟪-(w : TimeVec n), (σ : TimeVec n)⟫_ℝ < 1 - δ_cap at hnot
    rw [inner_neg_left] at hnot
    have hev : χ_minus =ᶠ[𝓝 σ] 0 := by
      have hopen : IsOpen {τ : sphere (0 : TimeVec n) 1 |
          δ_cap < |1 + ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ|} :=
        isOpen_lt continuous_const
          (continuous_abs.comp (continuous_const.add
            ((innerSL ℝ (w : TimeVec n)).continuous.comp continuous_subtype_val)))
      have hmem : σ ∈ {τ : sphere (0 : TimeVec n) 1 |
          δ_cap < |1 + ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ|} := by
        change δ_cap < |1 + ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ|
        have hlt : δ_cap < 1 + ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ := by linarith
        exact lt_of_lt_of_le hlt (le_abs_self _)
      filter_upwards [hopen.mem_nhds hmem] with τ (hτ : δ_cap < _)
      exact b_cap.zero_of_le_dist (by simpa [Real.dist_eq, b_cap] using hτ.le)
    exact notMem_tsupport_iff_eventuallyEq.mpr hev hσ
  have hχa_supp : tsupport χ_away ⊆
      {σ : sphere (0 : TimeVec n) 1 | |⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ| ≤ 1 - δ_cap / 2} := by
    intro σ hσ
    by_contra hnot
    rw [mem_ofPred_eq, not_le, lt_abs] at hnot
    rcases hnot with hpos | hneg
    · have hopen : IsOpen {τ : sphere (0 : TimeVec n) 1 |
          1 - δ_cap / 2 < ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ} :=
        isOpen_lt continuous_const
          ((innerSL ℝ (w : TimeVec n)).continuous.comp continuous_subtype_val)
      have hev : χ_away =ᶠ[𝓝 σ] 0 := by
        filter_upwards [hopen.mem_nhds hpos] with τ (hτ : 1 - δ_cap / 2 < _)
        have hle1 : ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ ≤ 1 := by
          calc ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ ≤ ‖(w : TimeVec n)‖ * ‖(τ : TimeVec n)‖ :=
                real_inner_le_norm _ _
            _ = 1 := by simp [norm_eq_of_mem_sphere]
        have hp1 : χ_plus τ = 1 := b_cap.one_of_mem_closedBall (by
          rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp [b_cap]; constructor <;> linarith)
        have hm0 : χ_minus τ = 0 := b_cap.zero_of_le_dist (by
          rw [Real.dist_eq, le_abs]; left; dsimp [b_cap]; linarith)
        dsimp only [χ_away, χa_amb]
        change 1 - χ_plus τ - χ_minus τ = 0
        rw [hp1, hm0]; ring
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hσ
    · have hopen : IsOpen {τ : sphere (0 : TimeVec n) 1 |
          ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ < -(1 - δ_cap / 2)} :=
        isOpen_lt
          ((innerSL ℝ (w : TimeVec n)).continuous.comp continuous_subtype_val) continuous_const
      have hmem : σ ∈ {τ : sphere (0 : TimeVec n) 1 |
          ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ < -(1 - δ_cap / 2)} := by
        change ⟪(w : TimeVec n), (σ : TimeVec n)⟫_ℝ < -(1 - δ_cap / 2)
        linarith
      have hev : χ_away =ᶠ[𝓝 σ] 0 := by
        filter_upwards [hopen.mem_nhds hmem] with τ (hτ : _ < -(1 - δ_cap / 2))
        have hge1 : -1 ≤ ⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ := by
          have habs : |⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ| ≤ 1 := by
            calc |⟪(w : TimeVec n), (τ : TimeVec n)⟫_ℝ| ≤ ‖(w : TimeVec n)‖ * ‖(τ : TimeVec n)‖ :=
                  abs_real_inner_le_norm _ _
              _ = 1 := by simp [norm_eq_of_mem_sphere]
          exact (abs_le.mp habs).1
        have hm1 : χ_minus τ = 1 := b_cap.one_of_mem_closedBall (by
          rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp [b_cap]; constructor <;> linarith)
        have hp0 : χ_plus τ = 0 := b_cap.zero_of_le_dist (by
          rw [Real.dist_eq, le_abs]; left; dsimp [b_cap]; linarith)
        dsimp only [χ_away, χa_amb]
        change 1 - χ_plus τ - χ_minus τ = 0
        rw [hp0, hm1]; ring
      exact notMem_tsupport_iff_eventuallyEq.mpr hev hσ
  have hK_comp : IsCompact (tsupport χ_away) :=
    isCompact_univ.of_isClosed_subset isClosed_closure (subset_univ _)
  let U_cap : sphere (0 : TimeVec n) 1 → Set (sphere (0 : TimeVec n) 1) :=
    fun u ↦ {σ | 3 / 4 < ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ}
  have hU_open : ∀ u, IsOpen (U_cap u) := fun u ↦
    isOpen_lt continuous_const ((innerSL ℝ (u : TimeVec n)).continuous.comp continuous_subtype_val)
  have hU_cov : tsupport χ_away ⊆ ⋃ u ∈ tsupport χ_away, U_cap u := by
    intro σ hσ
    refine mem_biUnion hσ ?_
    simp only [U_cap, mem_ofPred_eq, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    norm_num
  obtain ⟨s_set, hs_sub, hs_fin, hs_cov⟩ := hK_comp.elim_finite_subcover_image
    (fun u _ ↦ hU_open u) hU_cov
  let s : Finset (sphere (0 : TimeVec n) 1) := hs_fin.toFinset
  let b_part : ContDiffBump (0 : ℝ) := ⟨1 / 4, 3 / 8, by norm_num, by norm_num⟩
  let sum_amb : TimeVec n → ℝ := fun x ↦ ∑ u ∈ s, b_part (1 - ⟪(u : TimeVec n), x⟫_ℝ)
  have hsum_cd : ContDiff ℝ ∞ sum_amb :=
    ContDiff.sum fun u _ ↦
      b_part.contDiff.comp (contDiff_const.sub (innerSL ℝ (u : TimeVec n)).contDiff)
  have hsum_ge : ∀ σ ∈ tsupport χ_away, 1 ≤ sum_amb (σ : TimeVec n) := by
    intro σ hσ
    obtain ⟨u, hus_set, hσu⟩ := mem_iUnion₂.mp (hs_cov hσ)
    have hus : u ∈ s := hs_fin.mem_toFinset.mpr hus_set
    have hle1 : ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ≤ 1 := by
      calc ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ ≤ ‖(u : TimeVec n)‖ * ‖(σ : TimeVec n)‖ :=
            real_inner_le_norm _ _
        _ = 1 := by simp [norm_eq_of_mem_sphere]
    have hb1 : b_part (1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ) = 1 :=
      b_part.one_of_mem_closedBall (by
        rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp [b_part, U_cap] at hσu ⊢
        constructor <;> linarith)
    calc (1 : ℝ) = b_part (1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ) := hb1.symm
      _ ≤ sum_amb (σ : TimeVec n) :=
        Finset.single_le_sum
          (f := fun v : sphere (0 : TimeVec n) 1 ↦
            b_part (1 - ⟪(v : TimeVec n), (σ : TimeVec n)⟫_ℝ))
          (fun _ _ ↦ b_part.nonneg) hus
  let eq_s := s.equivFin
  let k := s.card
  let u_away : Fin k → sphere (0 : TimeVec n) 1 := fun i ↦ (eq_s.symm i).1
  let b_zero : ContDiffBump (0 : ℝ) := ⟨5 / 8, 3 / 4, by norm_num, by norm_num⟩
  let ψ_amb : Fin k → TimeVec n → ℝ := fun i x ↦
    if 1 / 2 < sum_amb x then
      (1 - b_zero (sum_amb x)) * χa_amb x *
        b_part (1 - ⟪(u_away i : TimeVec n), x⟫_ℝ) / sum_amb x
    else 0
  let ψ_away : Fin k → sphere (0 : TimeVec n) 1 → ℝ := fun i σ ↦ ψ_amb i (σ : TimeVec n)
  have hψ_cd : ∀ i, ContDiff ℝ ∞ (ψ_amb i) := by
    intro i
    rw [contDiff_iff_contDiffAt]; intro x₀
    by_cases hsum₀ : 1 / 2 < sum_amb x₀
    · have hev : ψ_amb i =ᶠ[𝓝 x₀] fun x ↦
          (1 - b_zero (sum_amb x)) * χa_amb x *
            b_part (1 - ⟪(u_away i : TimeVec n), x⟫_ℝ) / sum_amb x := by
        filter_upwards [(isOpen_lt continuous_const hsum_cd.continuous).mem_nhds hsum₀] with x hx
        simp only [ψ_amb, ite_eq_left_iff]
        intro hnot
        exact absurd hx hnot
      have hnum_cd : ContDiff ℝ ∞
          (fun x : TimeVec n ↦
            (1 - b_zero (sum_amb x)) * χa_amb x *
              b_part (1 - ⟪(u_away i : TimeVec n), x⟫_ℝ)) :=
        ((contDiff_const.sub (b_zero.contDiff.comp hsum_cd)).mul hχa_cd).mul
          (b_part.contDiff.comp (contDiff_const.sub (innerSL ℝ (u_away i : TimeVec n)).contDiff))
      exact (hnum_cd.contDiffAt.div hsum_cd.contDiffAt (by linarith)).congr_of_eventuallyEq hev
    · push Not at hsum₀
      have hev : ψ_amb i =ᶠ[𝓝 x₀] 0 := by
        filter_upwards [(isOpen_lt hsum_cd.continuous continuous_const).mem_nhds
          (by linarith : sum_amb x₀ < 5 / 8)] with x (hx : sum_amb x < 5 / 8)
        dsimp only [ψ_amb]
        split_ifs with hgt
        · have hb0 : b_zero (sum_amb x) = 1 := b_zero.one_of_mem_closedBall (by
            rw [mem_closedBall, Real.dist_eq, abs_le]; dsimp [b_zero]; constructor <;> linarith)
          simp [hb0]
        · rfl
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hgraph_cd : ∀ (u : sphere (0 : TimeVec n) 1) (f_amb : TimeVec n → ℝ),
      ContDiff ℝ ∞ f_amb →
      ContDiff ℝ ∞ (fun γ : SphereTangent n u ↦
        sphereChartCutoff u γ * f_amb (sphereGraphPt u γ : TimeVec n)) := by
    intro u f_amb hf_cd
    rw [contDiff_iff_contDiffAt]; intro γ₀
    by_cases hγ₀ : ‖γ₀‖ < 15 / 16
    · have hev : (fun γ : SphereTangent n u ↦
          sphereChartCutoff u γ * f_amb (sphereGraphPt u γ : TimeVec n)) =ᶠ[𝓝 γ₀]
          fun γ : SphereTangent n u ↦ sphereChartCutoff u γ * f_amb (sphereGraph u γ) := by
        filter_upwards [ball_mem_nhds γ₀ (by linarith : (0 : ℝ) < 15 / 16 - ‖γ₀‖)] with γ hγ
        rw [mem_ball, dist_eq_norm] at hγ
        have hlt : ‖γ‖ ≤ 1 := by
          have : ‖γ‖ ≤ ‖γ - γ₀‖ + ‖γ₀‖ := by
            calc ‖γ‖ = ‖(γ - γ₀) + γ₀‖ := by abel_nf
              _ ≤ ‖γ - γ₀‖ + ‖γ₀‖ := norm_add_le _ _
          linarith
        rw [sphereGraphPt_coe_of_le u hlt]
      have hsg_at : ContDiffAt ℝ ∞ (sphereGraph u) γ₀ :=
        (contDiffOn_sphereGraph u).contDiffAt
          (isOpen_ball.mem_nhds (by rw [mem_ball_zero_iff]; linarith))
      exact ((contDiff_sphereChartCutoff u).contDiffAt.mul
        (hf_cd.contDiffAt.comp γ₀ hsg_at)).congr_of_eventuallyEq hev
    · push Not at hγ₀
      have hgt0 : (49 / 64 : ℝ) < ‖γ₀‖ ^ 2 := by
        calc (49 / 64 : ℝ) < (15 / 16) ^ 2 := by norm_num
          _ ≤ ‖γ₀‖ ^ 2 := pow_le_pow_left₀ (by norm_num) hγ₀ 2
      have hev : (fun γ : SphereTangent n u ↦
          sphereChartCutoff u γ * f_amb (sphereGraphPt u γ : TimeVec n)) =ᶠ[𝓝 γ₀] 0 := by
        filter_upwards
          [(isOpen_lt (continuous_const : Continuous fun _ : SphereTangent n u ↦ (49 / 64 : ℝ))
            (continuous_norm.pow 2)).mem_nhds hgt0] with
          γ (hγ : 49 / 64 < ‖γ‖ ^ 2)
        let b : ContDiffBump (0 : ℝ) := ⟨3 / 4, 97 / 128, by norm_num, by norm_num⟩
        have hb0 : sphereChartCutoff u γ = 0 := b.zero_of_le_dist (by
          rw [dist_zero_right, Real.norm_of_nonneg (sq_nonneg _)]
          dsimp [b]; norm_num at hγ ⊢; linarith)
        simp [hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  refine ⟨χ_plus, χ_minus, k, u_away, ψ_away,
    hgraph_cd w χp_amb hχp_cd,
    hgraph_cd (-w) χm_amb hχm_cd,
    fun i ↦ hgraph_cd (u_away i) (ψ_amb i) (hψ_cd i),
    ?_, ?_, ?_, hχp_supp, hχm_supp, ?_⟩
  · intro σ
    have hsum_eq : (∑ i : Fin k, ψ_away i σ) =
        if 1 / 2 < sum_amb (σ : TimeVec n) then
          (1 - b_zero (sum_amb (σ : TimeVec n))) * χ_away σ *
            (∑ i : Fin k, b_part (1 - ⟪(u_away i : TimeVec n), (σ : TimeVec n)⟫_ℝ)) /
              sum_amb (σ : TimeVec n)
        else 0 := by
      dsimp only [ψ_away, ψ_amb, χ_away]
      split_ifs with hgt
      · simp_rw [mul_div_assoc, ← Finset.mul_sum, ← Finset.sum_div]
      · simp
    have hfin_sum : (∑ i : Fin k, b_part (1 - ⟪(u_away i : TimeVec n), (σ : TimeVec n)⟫_ℝ)) =
        sum_amb (σ : TimeVec n) := by
      dsimp only [sum_amb, u_away, k]
      rw [Equiv.sum_comp eq_s.symm
        (fun x : s ↦ b_part (1 - ⟪(x.1 : TimeVec n), (σ : TimeVec n)⟫_ℝ))]
      exact Finset.sum_coe_sort s (fun u ↦ b_part (1 - ⟪(u : TimeVec n), (σ : TimeVec n)⟫_ℝ))
    rw [hsum_eq, hfin_sum]
    by_cases hgt : 1 / 2 < sum_amb (σ : TimeVec n)
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hgt h, mul_div_cancel_right₀ _ (by linarith)]
      have haway_id : (1 - b_zero (sum_amb (σ : TimeVec n))) * χ_away σ = χ_away σ := by
        by_cases hmem : σ ∈ tsupport χ_away
        · have hb0 : b_zero (sum_amb (σ : TimeVec n)) = 0 := b_zero.zero_of_le_dist (by
            rw [Real.dist_eq, le_abs]; left; dsimp [b_zero]; linarith [hsum_ge σ hmem])
          simp [hb0]
        · rw [image_eq_zero_of_notMem_tsupport hmem, mul_zero]
      rw [haway_id]
      dsimp only [χ_away, χa_amb, χ_plus, χ_minus]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, add_zero]
      have hnot_away : σ ∉ tsupport χ_away := fun hmem ↦ hgt (by linarith [hsum_ge σ hmem])
      have haway0 : χ_away σ = 0 := image_eq_zero_of_notMem_tsupport hnot_away
      dsimp only [χ_away, χa_amb, χ_plus, χ_minus] at haway0 ⊢
      linarith
  · dsimp only [χ_plus, χp_amb]
    rw [real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow, sub_self]
    exact b_cap.one_of_mem_closedBall (by simp only [mem_closedBall, dist_self]; positivity)
  · dsimp only [χ_minus, χm_amb]
    rw [show ((-w : sphere (0 : TimeVec n) 1) : TimeVec n) = -(w : TimeVec n) from rfl,
      inner_neg_right, real_inner_self_eq_norm_sq, norm_eq_of_mem_sphere, one_pow]
    norm_num
    exact b_cap.one_of_mem_closedBall (by simp only [mem_closedBall, dist_self]; positivity)
  · intro i σ hσ
    have htsupp_i : tsupport (ψ_away i) ⊆
        {τ : sphere (0 : TimeVec n) 1 | 1 / 2 < ⟪(u_away i : TimeVec n), (τ : TimeVec n)⟫_ℝ} ∩
          tsupport χ_away := by
      intro τ hτ
      constructor
      · by_contra hnot
        rw [mem_ofPred_eq, not_lt] at hnot
        have hopen : IsOpen {η : sphere (0 : TimeVec n) 1 |
            ⟪(u_away i : TimeVec n), (η : TimeVec n)⟫_ℝ < 5 / 8} :=
          isOpen_lt ((innerSL ℝ (u_away i : TimeVec n)).continuous.comp continuous_subtype_val)
            continuous_const
        have hev : ψ_away i =ᶠ[𝓝 τ] 0 := by
          filter_upwards [hopen.mem_nhds (by linarith : _ < (5 / 8 : ℝ))] with η (hη : _ < 5 / 8)
          have hb0 : b_part (1 - ⟪(u_away i : TimeVec n), (η : TimeVec n)⟫_ℝ) = 0 :=
            b_part.zero_of_le_dist (by
              rw [Real.dist_eq, le_abs]; left; dsimp [b_part]; linarith)
          simp [ψ_away, ψ_amb, hb0]
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hτ
      · by_contra hnot
        have hev : ψ_away i =ᶠ[𝓝 τ] 0 := by
          filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with η (hη : χ_away η = 0)
          simp [ψ_away, ψ_amb, show χa_amb (η : TimeVec n) = 0 from hη]
        exact notMem_tsupport_iff_eventuallyEq.mpr hev hτ
    exact ⟨(htsupp_i hσ).1, hχa_supp (htsupp_i hσ).2⟩

end SphereIntegrationAndPartition

end Papers.arxiv_2210_17413

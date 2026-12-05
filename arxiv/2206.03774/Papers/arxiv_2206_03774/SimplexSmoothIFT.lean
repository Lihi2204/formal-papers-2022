module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petre Birtea, Ioana Gavra, "Parametric Lie
   group structures on the probabilistic simplex and generalized Compositional Data",
   arXiv:2206.03774, https://arxiv.org/abs/2206.03774, DOI:
   https://doi.org/10.1016/j.geomphys.2023.105061. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2206_03774.SimplexClosure
public import TauCeti.Geometry.Lie.Functor

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Smooth Manifold Structure, Implicit Function Theorem, and Simplex Lie Group

This module equips `OpenSimplexCarrier ι` and `SimplexQuotient ha` with their canonical smooth
manifold and Abelian Lie group structures, proves `C^∞` regularity of `implicitTime` and
`closureMap` via the Implicit Function Theorem, computes the Jacobian differential
$D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1})$ at the identity (`closureDerivAtOne`), and identifies
the quotient Lie algebra `TangentQuotient ι a` with `ZeroSumTangent ι` (`tangentQuotientEquiv`).

## Main declarations

- `simplexToZeroSum`, `isOpenEmbedding_simplexToZeroSum`, `instIsManifoldOpenSimplexCarrier`.
- `contDiffAt_implicitTimeVal`, `contMDiff_closureMap`.
- `weightSum`, `hasStrictFDerivAt_implicitTimeVal_one`, `closureDerivAtOne`,
  `hasFDerivAt_closureMapVal_one`, `mfderiv_closureMap_one`.
- `tangentToOrthant`, `closureDerivAtOne_tangentToOrthant`, `tangentQuotientEquiv`.
- `instLieGroupSimplexQuotient`, `closureContMDiffMorphism`.

## Source correspondence

Read against `BG_QuotientMetrics.tex` (Section 2, lines 199–266
and 326–333):
- Implicit Function Theorem derivative $\partial t_a / \partial x_j(\mathbf{1})$ (line 219) and
  $(D_{\mathbf{x}}\mathcal{C}_a)_{i,j}(\mathbf{1})$:
  `hasStrictFDerivAt_implicitTimeVal_one`, `closureDerivAtOne`, `mfderiv_closureMap_one`.
- Right-inverse lift `v_ξ` (`D C_a(1) v_ξ = ξ`, line 265) and induced quotient tangent
  identification `\tilde{s}_a` (lines 328–332): `tangentToOrthant`,
  `closureDerivAtOne_tangentToOrthant`, `tangentQuotientEquiv`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Finset Filter
open scoped Topology Manifold ContDiff

namespace Papers.arxiv_2206_03774

/-! ### 1. Open-Submanifold Structure on the Open Probabilistic Simplex -/

section SimplexManifold

variable {ι : Type*} [Fintype ι] [Nonempty ι]

instance instNonemptyOpenSimplexCarrier : Nonempty (OpenSimplexCarrier ι) :=
  ⟨⟨_, Convexity.uniform_mem_openSimplex⟩⟩

/-- Embedding of `OpenSimplexCarrier ι` into `ZeroSumTangent ι` centered at the uniform
barycenter. -/
noncomputable def simplexToZeroSum (π : OpenSimplexCarrier ι) : ZeroSumTangent ι :=
  ((Convexity.openSimplexOffsetHomeomorph ι).symm π).1

@[simp]
lemma simplexToZeroSum_val (π : OpenSimplexCarrier ι) (i : ι) :
    (simplexToZeroSum π).1 i = π.1 i - (Fintype.card ι : ℝ)⁻¹ :=
  rfl

/-- `simplexToZeroSum : OpenSimplexCarrier ι → ZeroSumTangent ι` is an open embedding. -/
theorem isOpenEmbedding_simplexToZeroSum :
    @Topology.IsOpenEmbedding (OpenSimplexCarrier ι) (ZeroSumTangent ι)
      inferInstance PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (simplexToZeroSum (ι := ι)) :=
  (Convexity.openSimplexOffset ι).isOpen.isOpenEmbedding_subtypeVal.comp
    (Convexity.openSimplexOffsetHomeomorph ι).symm.isOpenEmbedding

noncomputable instance instChartedSpaceOpenSimplexCarrier :
    @ChartedSpace (ZeroSumTangent ι) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (OpenSimplexCarrier ι) inferInstance :=
  isOpenEmbedding_simplexToZeroSum.singletonChartedSpace

noncomputable instance instIsManifoldOpenSimplexCarrier (n : ℕ∞ω) :
    IsManifold 𝓘(ℝ, ZeroSumTangent ι) n (OpenSimplexCarrier ι) :=
  isOpenEmbedding_simplexToZeroSum.isManifold_singleton

theorem contMDiff_simplexToZeroSum (n : ℕ∞ω) :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) n (simplexToZeroSum (ι := ι)) :=
  contMDiff_isOpenEmbedding isOpenEmbedding_simplexToZeroSum

/-- The inclusion `OpenSimplexCarrier.toPositiveOrthant : OpenSimplexCarrier ι → PositiveOrthant ι`
is `C^∞` smooth. -/
theorem contMDiff_openSimplexToPositiveOrthant :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ι → ℝ) ∞
      (OpenSimplexCarrier.toPositiveOrthant (ι := ι)) := by
  apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_orthantVal
  have hcomp :
      (Subtype.val : PositiveOrthant ι → ι → ℝ) ∘
          (OpenSimplexCarrier.toPositiveOrthant (ι := ι)) =
        (fun v : ZeroSumTangent ι ↦ fun i ↦ v.1 i + (Fintype.card ι : ℝ)⁻¹) ∘
          simplexToZeroSum := by
    ext π i
    simp [simplexToZeroSum_val]
  rw [hcomp]
  refine ContMDiff.comp ?_ (contMDiff_simplexToZeroSum ∞)
  rw [contMDiff_iff_contDiff]
  exact ((Convexity.zeroSumHyperplane ι).subtypeL.contDiff).add contDiff_const

end SimplexManifold

/-! ### 2. Implicit Function Theorem Smoothness and Jacobian at the Identity -/

section IFTAux

variable {ι : Type*} [Fintype ι] (a : ι → ℝ)

private noncomputable def implicitEqFun : (ι → ℝ) × ℝ → ℝ :=
  fun p ↦ ∑ i, p.1 i * Real.exp (a i * p.2) - 1

private lemma contDiff_implicitEqFun : ContDiff ℝ ∞ (implicitEqFun a) := by
  have hterm (i : ι) : ContDiff ℝ ∞ (fun p : (ι → ℝ) × ℝ ↦ p.1 i * Real.exp (a i * p.2)) := by
    have hp1 : ContDiff ℝ ∞ (fun p : (ι → ℝ) × ℝ ↦ p.1 i) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.comp contDiff_fst
    have hp2 : ContDiff ℝ ∞ (fun p : (ι → ℝ) × ℝ ↦ Real.exp (a i * p.2)) :=
      Real.contDiff_exp.comp (contDiff_const.mul contDiff_snd)
    exact hp1.mul hp2
  exact (ContDiff.sum fun i _ ↦ hterm i).sub contDiff_const

private noncomputable def implicitEqDerivCLM (u : (ι → ℝ) × ℝ) :
    ((ι → ℝ) × ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦
        (∑ i, v.1 i * Real.exp (a i * u.2)) +
          (∑ i, a i * u.1 i * Real.exp (a i * u.2)) * v.2
      map_add' := fun v w ↦ by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h1 : ∑ i, c * v.1 i * Real.exp (a i * u.2) =
            c * ∑ i, v.1 i * Real.exp (a i * u.2) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [h1]
        ring }

private lemma hasFDerivAt_implicitEqFun (u : (ι → ℝ) × ℝ) :
    HasFDerivAt (implicitEqFun a) (implicitEqDerivCLM a u) u := by
  have hterm (i : ι) :
      HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ p.1 i * Real.exp (a i * p.2))
        ((Real.exp (a i * u.2)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)) +
          (u.1 i * (a i * Real.exp (a i * u.2))) •
            (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)) u := by
    have hp1 :
        HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ p.1 i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
            (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)) u :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
        (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)).hasFDerivAt
    have hp2 :
        HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ Real.exp (a i * p.2))
          ((a i * Real.exp (a i * u.2)) • (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ)) u := by
      have hlin : HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ a i * p.2)
          (a i • ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ) u :=
        (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ).hasFDerivAt.const_mul (a i)
      simpa [mul_comm, smul_smul] using hlin.exp
    refine (hp1.mul hp2).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro v
    simp [smul_eq_mul]
    ring
  have hsum : HasFDerivAt (fun p : (ι → ℝ) × ℝ ↦ (∑ i, p.1 i * Real.exp (a i * p.2)) - 1)
      (∑ i, ((Real.exp (a i * u.2)) •
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).comp
          (ContinuousLinearMap.fst ℝ (ι → ℝ) ℝ)) +
        (u.1 i * (a i * Real.exp (a i * u.2))) •
          (ContinuousLinearMap.snd ℝ (ι → ℝ) ℝ))) u :=
    (HasFDerivAt.fun_sum fun i _ ↦ hterm i).sub_const 1
  refine hsum.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro v
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    ContinuousLinearMap.proj_apply, smul_eq_mul, implicitEqDerivCLM,
    LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · congr 1
    refine Finset.sum_congr rfl fun i _ ↦ by ring

end IFTAux

section IFT

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Real extension of `implicitTime ha` to `ι → ℝ`. -/
noncomputable def implicitTimeVal (x : ι → ℝ) : ℝ :=
  @dite _ (x ∈ Optimization.positiveOrthant ι) (Classical.propDecidable _)
    (fun hx ↦ implicitTime ha ⟨x, hx⟩) (fun _ ↦ 0)

lemma implicitTimeVal_eq {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) :
    implicitTimeVal ha x = implicitTime ha ⟨x, hx⟩ := by
  simp [implicitTimeVal, hx]

private lemma implicitEqFun_implicitTimeVal {x : ι → ℝ} (hx : x ∈ Optimization.positiveOrthant ι) :
    implicitEqFun a (x, implicitTimeVal ha x) = 0 := by
  have hmem := implicitTime_spec ha ⟨x, hx⟩
  have hsum := (Convexity.mem_openSimplex_iff.mp hmem).2
  simp only [rayCurve_val, implicitEqFun, implicitTimeVal_eq ha hx] at hsum ⊢
  have hsum' : ∑ i, x i * Real.exp (a i * implicitTime ha ⟨x, hx⟩) = 1 := by
    refine Eq.trans ?_ hsum
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (a i)]
  linarith

private lemma implicitEqFun_dt_ne_zero (x : PositiveOrthant ι) :
    ∑ i, a i * x.1 i * Real.exp (a i * implicitTime ha x) ≠ 0 := by
  rcases ha with hpos | hneg
  · refine ne_of_gt (Finset.sum_pos (fun i _ ↦ ?_) Finset.univ_nonempty)
    exact mul_pos (mul_pos (hpos i) (x.2 i)) (Real.exp_pos _)
  · refine ne_of_lt (Finset.sum_neg (fun i _ ↦ ?_) Finset.univ_nonempty)
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (hneg i) (x.2 i)) (Real.exp_pos _)

private lemma continuousAt_implicitTimeVal (x₀ : PositiveOrthant ι) :
    ContinuousAt (implicitTimeVal ha) x₀.1 := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  set t₀ := implicitTime ha x₀
  have hGcont : ∀ t : ℝ, Continuous fun x : ι → ℝ ↦ ∑ i, x i * Real.exp (a i * t) := fun t ↦
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul continuous_const
  obtain ⟨δ₁, hδ₁, hball_pos⟩ := Metric.isOpen_iff.mp isOpen_positiveOrthant x₀.1 x₀.2
  have ht₀_eq : raySum x₀ a t₀ = 1 := by
    have hmem := (Convexity.mem_openSimplex_iff.mp (implicitTime_spec ha x₀)).2
    simpa [raySum_def, rayCurve_val, t₀] using hmem
  have hopen_neg :
      ∀ᶠ x in 𝓝 x₀.1, (∑ i, x i * Real.exp (a i * (t₀ - ε)) < 1 ∧
        1 < ∑ i, x i * Real.exp (a i * (t₀ + ε))) ∨
      (∑ i, x i * Real.exp (a i * (t₀ + ε)) < 1 ∧
        1 < ∑ i, x i * Real.exp (a i * (t₀ - ε))) := by
    have hconv : ∀ (y : ι → ℝ) (t : ℝ),
        ∑ i, y i * Real.exp (a i * t) = ∑ i, y i * Real.exp (t * a i) := fun y t ↦
      Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (a i) t]
    have ha' := ha
    rcases ha' with hpos | hneg
    · have hlo : raySum x₀ a (t₀ - ε) < 1 := by
        rw [← ht₀_eq]; exact raySum_strictMono x₀ hpos (by linarith)
      have hhi : 1 < raySum x₀ a (t₀ + ε) := by
        rw [← ht₀_eq]; exact raySum_strictMono x₀ hpos (by linarith)
      have h1 : ∀ᶠ x in 𝓝 x₀.1, ∑ i, x i * Real.exp (a i * (t₀ - ε)) < 1 :=
        (hGcont (t₀ - ε)).continuousAt.eventually_lt continuousAt_const (by
          simpa [raySum_def, hconv] using hlo)
      have h2 : ∀ᶠ x in 𝓝 x₀.1, 1 < ∑ i, x i * Real.exp (a i * (t₀ + ε)) :=
        continuousAt_const.eventually_lt (hGcont (t₀ + ε)).continuousAt (by
          simpa [raySum_def, hconv] using hhi)
      filter_upwards [h1, h2] with x hx1 hx2
      exact Or.inl ⟨hx1, hx2⟩
    · have hlo : raySum x₀ a (t₀ + ε) < 1 := by
        rw [← ht₀_eq]; exact raySum_strictAnti x₀ hneg (by linarith)
      have hhi : 1 < raySum x₀ a (t₀ - ε) := by
        rw [← ht₀_eq]; exact raySum_strictAnti x₀ hneg (by linarith)
      have h1 : ∀ᶠ x in 𝓝 x₀.1, ∑ i, x i * Real.exp (a i * (t₀ + ε)) < 1 :=
        (hGcont (t₀ + ε)).continuousAt.eventually_lt continuousAt_const (by
          simpa [raySum_def, hconv] using hlo)
      have h2 : ∀ᶠ x in 𝓝 x₀.1, 1 < ∑ i, x i * Real.exp (a i * (t₀ - ε)) :=
        continuousAt_const.eventually_lt (hGcont (t₀ - ε)).continuousAt (by
          simpa [raySum_def, hconv] using hhi)
      filter_upwards [h1, h2] with x hx1 hx2
      exact Or.inr ⟨hx1, hx2⟩
  obtain ⟨δ₂, hδ₂, hopen⟩ := Metric.eventually_nhds_iff.mp hopen_neg
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun {x} hx ↦ ?_⟩
  have hx1 : x ∈ Metric.ball x₀.1 δ₁ := lt_of_lt_of_le hx (min_le_left _ _)
  have hx2 : dist x x₀.1 < δ₂ := lt_of_lt_of_le hx (min_le_right _ _)
  have hxpos : x ∈ Optimization.positiveOrthant ι := hball_pos hx1
  rw [implicitTimeVal_eq ha hxpos, implicitTimeVal_eq ha x₀.2, Real.dist_eq, abs_lt]
  set xp : PositiveOrthant ι := ⟨x, hxpos⟩
  have htx : raySum xp a (implicitTime ha xp) = 1 := by
    have hmem := (Convexity.mem_openSimplex_iff.mp (implicitTime_spec ha xp)).2
    simpa [raySum_def, rayCurve_val] using hmem
  have hconv_xp : ∀ t : ℝ, raySum xp a t = ∑ i, x i * Real.exp (a i * t) := fun t ↦
    Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm t (a i)]
  rcases hopen hx2 with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · have ha' := ha
    rcases ha' with hpos | hneg
    · have ht1 : t₀ - ε < implicitTime ha xp :=
        (raySum_strictMono xp hpos).lt_iff_lt.mp (by
          rw [htx, hconv_xp]; exact hlo)
      have ht2 : implicitTime ha xp < t₀ + ε :=
        (raySum_strictMono xp hpos).lt_iff_lt.mp (by
          rw [htx, hconv_xp]; exact hhi)
      exact ⟨by linarith, by linarith⟩
    · have hbad : raySum xp a (t₀ - ε) < raySum xp a (t₀ + ε) := by
        rw [hconv_xp, hconv_xp]; exact hlo.trans hhi
      linarith [raySum_strictAnti xp hneg (by linarith : t₀ - ε < t₀ + ε)]
  · have ha' := ha
    rcases ha' with hpos | hneg
    · have hbad : raySum xp a (t₀ + ε) < raySum xp a (t₀ - ε) := by
        rw [hconv_xp, hconv_xp]; exact hlo.trans hhi
      linarith [raySum_strictMono xp hpos (by linarith : t₀ - ε < t₀ + ε)]
    · have ht1 : t₀ - ε < implicitTime ha xp :=
        (raySum_strictAnti xp hneg).lt_iff_gt.mp (by
          rw [htx, hconv_xp]; exact hhi)
      have ht2 : implicitTime ha xp < t₀ + ε :=
        (raySum_strictAnti xp hneg).lt_iff_gt.mp (by
          rw [htx, hconv_xp]; exact hlo)
      exact ⟨by linarith, by linarith⟩

private lemma implicitTimeVal_eventuallyEq_implicitFunction (x₀ : PositiveOrthant ι) :
    ∃ (cdf : ContDiffAt ℝ ∞ (implicitEqFun a) (x₀.1, implicitTime ha x₀))
      (if₂ : (fderiv ℝ (implicitEqFun a) (x₀.1, implicitTime ha x₀) ∘L
        ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ).IsInvertible),
      ∀ᶠ x in 𝓝 x₀.1, implicitTimeVal ha x = cdf.implicitFunction (by simp) if₂ x := by
  let t₀ := implicitTime ha x₀
  have cdf : ContDiffAt ℝ ∞ (implicitEqFun a) (x₀.1, t₀) :=
    (contDiff_implicitEqFun a).contDiffAt
  have hfderiv : fderiv ℝ (implicitEqFun a) (x₀.1, t₀) = implicitEqDerivCLM a (x₀.1, t₀) :=
    (hasFDerivAt_implicitEqFun a (x₀.1, t₀)).fderiv
  set dt := ∑ i, a i * x₀.1 i * Real.exp (a i * t₀)
  have hdt : dt ≠ 0 := implicitEqFun_dt_ne_zero ha x₀
  let e : ℝ ≃L[ℝ] ℝ :=
    { toFun := fun s ↦ dt * s
      invFun := fun s ↦ dt⁻¹ * s
      left_inv := fun s ↦ by field_simp [hdt]
      right_inv := fun s ↦ by field_simp [hdt]
      map_add' := fun s₁ s₂ ↦ mul_add _ _ _
      map_smul' := fun c s ↦ by simp [mul_left_comm]
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  have if₂ : (fderiv ℝ (implicitEqFun a) (x₀.1, t₀) ∘L
      ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ).IsInvertible := by
    refine ⟨e, ContinuousLinearMap.ext fun s ↦ ?_⟩
    rw [hfderiv]
    simp [implicitEqDerivCLM, e, dt]
  refine ⟨cdf, if₂, ?_⟩
  have hev := cdf.eventually_apply_eq_iff_implicitFunction (by simp) if₂
  have htend : Tendsto (fun x : ι → ℝ ↦ (x, implicitTimeVal ha x)) (𝓝 x₀.1) (𝓝 (x₀.1, t₀)) := by
    rw [nhds_prod_eq]
    refine tendsto_id.prodMk ?_
    have hc := continuousAt_implicitTimeVal ha x₀
    rw [ContinuousAt, implicitTimeVal_eq ha x₀.2] at hc
    exact hc
  have hev_x : ∀ᶠ x in 𝓝 x₀.1,
      implicitEqFun a (x, implicitTimeVal ha x) = implicitEqFun a (x₀.1, t₀) ↔
        cdf.implicitFunction (by simp) if₂ x = implicitTimeVal ha x :=
    htend.eventually hev
  have hpos_nhds : ∀ᶠ x in 𝓝 x₀.1, x ∈ Optimization.positiveOrthant ι :=
    isOpen_positiveOrthant.mem_nhds x₀.2
  filter_upwards [hev_x, hpos_nhds] with x hiff hxpos
  have hzero1 : implicitEqFun a (x, implicitTimeVal ha x) = 0 :=
    implicitEqFun_implicitTimeVal ha hxpos
  have hzero0 : implicitEqFun a (x₀.1, t₀) = 0 := by
    simpa [t₀, implicitTimeVal_eq ha x₀.2] using implicitEqFun_implicitTimeVal ha x₀.2
  exact (hiff.mp (hzero1.trans hzero0.symm)).symm

/-- Smoothness (`C^∞`) of the implicit parameter `implicitTimeVal` at every positive vector. -/
theorem contDiffAt_implicitTimeVal (x₀ : PositiveOrthant ι) :
    ContDiffAt ℝ ∞ (implicitTimeVal ha) x₀.1 := by
  obtain ⟨cdf, if₂, hev⟩ := implicitTimeVal_eventuallyEq_implicitFunction ha x₀
  exact (cdf.contDiffAt_implicitFunction (by simp) if₂).congr_of_eventuallyEq hev

/-- Smoothness (`C^∞`) of the closure map
$\mathcal{C}_a : \mathbb{R}^\iota_{>0} \to \Delta_\iota^0$. -/
theorem contMDiff_closureMap :
    ContMDiff 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) ∞ (closureMap ha) := by
  apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_simplexToZeroSum
  have hcomp :
      (simplexToZeroSum ∘ closureMap ha) =
        (fun x : ι → ℝ ↦ Convexity.zeroSumProj ι
          (fun i ↦ x i * Real.exp (implicitTimeVal ha x * a i))) ∘ Subtype.val := by
    ext x i
    have hsum : ∑ j, (closureMap ha x).1 j = 1 :=
      (Convexity.mem_openSimplex_iff.mp (closureMap ha x).2).2
    have hsum' : ∑ j, x.1 j * Real.exp (implicitTime ha x * a j) = 1 := hsum
    simp only [Function.comp_apply, simplexToZeroSum_val, Convexity.zeroSumProj_apply,
      implicitTimeVal_eq ha x.2, Subtype.eta, closureMap_val, hsum', one_div]
  rw [hcomp]
  intro x
  refine ContMDiffAt.comp x ?_ ((contMDiff_orthantVal ∞) x)
  rw [contMDiffAt_iff_contDiffAt]
  have hinner :
      ContDiffAt ℝ ∞
        (fun y : ι → ℝ ↦ fun i ↦ y i * Real.exp (implicitTimeVal ha y * a i)) x.1 := by
    refine contDiffAt_pi.mpr fun i ↦ ?_
    have hcoord : ContDiffAt ℝ ∞ (fun y : ι → ℝ ↦ y i) x.1 :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).contDiff.contDiffAt
    have hexp : ContDiffAt ℝ ∞ (fun y : ι → ℝ ↦ Real.exp (implicitTimeVal ha y * a i)) x.1 :=
      Real.contDiff_exp.contDiffAt.comp x.1 ((contDiffAt_implicitTimeVal ha x).mul contDiffAt_const)
    exact hcoord.mul hexp
  exact (Convexity.zeroSumProj ι).contDiff.contDiffAt.comp x.1 hinner

/-- Denominator $\sum_{k} a_k (e_a)_k$ appearing in $D_{\mathbf{x}} t_a(\mathbf{1})$ and
$D_{\mathbf{x}} \mathcal{C}_a(\mathbf{1})$. -/
noncomputable def weightSum : ℝ :=
  ∑ k, a k * (neutralElem ha).1 k

theorem weightSum_ne_zero : weightSum ha ≠ 0 := by
  simpa [weightSum, neutralElem_def, closureMap_val, mul_comm, mul_assoc] using
    implicitEqFun_dt_ne_zero ha (1 : PositiveOrthant ι)

/-- Exact Fréchet derivative of $t_a(x)$ at $x = \mathbf{1}$ (paper formula, line 219):
$D t_a(\mathbf{1}) v = -(\sum_j (e_a)_j v_j) / \sum_k a_k (e_a)_k$. -/
noncomputable def implicitTimeDerivAtOneCLM : (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ -(∑ j, (neutralElem ha).1 j * v j) / weightSum ha
      map_add' := fun u v ↦ by
        simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∑ j, (neutralElem ha).1 j * (c * v j) = c * ∑ j, (neutralElem ha).1 j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h]
        ring }

@[simp]
lemma implicitTimeDerivAtOneCLM_apply (v : ι → ℝ) :
    implicitTimeDerivAtOneCLM ha v = -(∑ j, (neutralElem ha).1 j * v j) / weightSum ha :=
  rfl

theorem hasStrictFDerivAt_implicitTimeVal_one :
    HasStrictFDerivAt (implicitTimeVal ha) (implicitTimeDerivAtOneCLM ha) (1 : ι → ℝ) := by
  have h1_val : (1 : PositiveOrthant ι).1 = (1 : ι → ℝ) := funext PositiveOrthant.one_val
  rw [← h1_val]
  obtain ⟨cdf, if₂, hev⟩ := implicitTimeVal_eventuallyEq_implicitFunction ha (1 : PositiveOrthant ι)
  have hstr := cdf.hasStrictFDerivAt_implicitFunction (by simp) if₂
  have hcongr : HasStrictFDerivAt (implicitTimeVal ha) _ (1 : PositiveOrthant ι).1 :=
    hstr.congr_of_eventuallyEq (hev.mono fun _ h ↦ h.symm)
  refine hcongr.congr_fderiv ?_
  set t₀ := implicitTime ha (1 : PositiveOrthant ι)
  have hfderiv : fderiv ℝ (implicitEqFun a) ((1 : PositiveOrthant ι).1, t₀) =
      implicitEqDerivCLM a ((1 : PositiveOrthant ι).1, t₀) :=
    (hasFDerivAt_implicitEqFun a ((1 : PositiveOrthant ι).1, t₀)).fderiv
  have hw : weightSum ha = ∑ i, a i * (1 : PositiveOrthant ι).1 i * Real.exp (a i * t₀) := by
    simp only [weightSum, neutralElem_def, closureMap_val,
      PositiveOrthant.one_val, one_mul, mul_one]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm t₀ (a i)]
  have hinv_apply : ∀ c : ℝ,
      (fderiv ℝ (implicitEqFun a) ((1 : PositiveOrthant ι).1, t₀) ∘L
        ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ).inverse c = c / weightSum ha := fun c ↦ by
    have hmul : (fderiv ℝ (implicitEqFun a) ((1 : PositiveOrthant ι).1, t₀) ∘L
        ContinuousLinearMap.inr ℝ (ι → ℝ) ℝ) (c / weightSum ha) = c := by
      rw [hfderiv]
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
        implicitEqDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
        Pi.zero_apply, zero_mul, Finset.sum_const_zero, zero_add, ← hw]
      exact mul_div_cancel₀ c (weightSum_ne_zero ha)
    exact (if₂.inverse_apply_eq).mpr hmul.symm
  ext v
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  rw [hinv_apply, hfderiv]
  simp only [implicitEqDerivCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk, mul_zero, add_zero, implicitTimeDerivAtOneCLM_apply]
  have hnum : ∑ i, v i * Real.exp (a i * t₀) = ∑ j, (neutralElem ha).1 j * v j := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [neutralElem_def, closureMap_val, PositiveOrthant.one_val, one_mul]
    rw [mul_comm t₀ (a i), mul_comm (v i)]
  rw [hnum, neg_div]

/-- Explicit Jacobian differential $D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1}) :
\mathbb{R}^\iota \to T_{e_a}\Delta_\iota^0$. -/
noncomputable def closureDerivAtOne : (ι → ℝ) →L[ℝ] ZeroSumTangent ι :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ ⟨fun i ↦ (neutralElem ha).1 i * v i -
          (a i / weightSum ha) * (neutralElem ha).1 i * ∑ j, (neutralElem ha).1 j * v j, by
        rw [Convexity.mem_zeroSumHyperplane]
        simp only [Finset.sum_sub_distrib]
        have hfac :
            ∑ i, (a i / weightSum ha) * (neutralElem ha).1 i * ∑ j, (neutralElem ha).1 j * v j =
              (∑ i, a i * (neutralElem ha).1 i) / weightSum ha *
                ∑ j, (neutralElem ha).1 j * v j := by
          rw [← Finset.sum_mul, Finset.sum_div]
          refine congrArg (· * ∑ j, (neutralElem ha).1 j * v j) ?_
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hfac, show ∑ i, a i * (neutralElem ha).1 i = weightSum ha from rfl,
          div_self (weightSum_ne_zero ha), one_mul, sub_self]⟩
      map_add' := fun u v ↦ by
        ext i
        simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        ext i
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        have h : ∑ j, (neutralElem ha).1 j * (c * v j) = c * ∑ j, (neutralElem ha).1 j * v j := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        rw [h]
        ring }

@[simp]
lemma closureDerivAtOne_apply (v : ι → ℝ) (i : ι) :
    (closureDerivAtOne ha v).1 i =
      (neutralElem ha).1 i * v i -
        (a i / weightSum ha) * (neutralElem ha).1 i * ∑ j, (neutralElem ha).1 j * v j :=
  rfl

/-- Right-inverse lift `ξ ↦ (i ↦ ξ_i / (e_a)_i)` of `closureDerivAtOne ha` (paper line 265). -/
noncomputable def tangentToOrthant : ZeroSumTangent ι →L[ℝ] (ι → ℝ) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ i ↦ ξ.1 i / (neutralElem ha).1 i
      map_add' := fun ξ η ↦ by ext i; simp [add_div]
      map_smul' := fun c ξ ↦ by ext i; simp [mul_div_assoc] }

@[simp]
lemma tangentToOrthant_apply (ξ : ZeroSumTangent ι) (i : ι) :
    tangentToOrthant ha ξ i = ξ.1 i / (neutralElem ha).1 i :=
  rfl

theorem closureDerivAtOne_tangentToOrthant (ξ : ZeroSumTangent ι) :
    closureDerivAtOne ha (tangentToOrthant ha ξ) = ξ := by
  ext i
  have hea_ne : ∀ j, (neutralElem ha).1 j ≠ 0 := fun j ↦
    ((Convexity.mem_openSimplex_iff.mp (neutralElem ha).2).1 j).ne'
  have hsum_zero : ∑ j, (neutralElem ha).1 j * (ξ.1 j / (neutralElem ha).1 j) = 0 := by
    have hcongr : ∑ j, (neutralElem ha).1 j * (ξ.1 j / (neutralElem ha).1 j) = ∑ j, ξ.1 j :=
      Finset.sum_congr rfl fun j _ ↦ mul_div_cancel₀ _ (hea_ne j)
    rw [hcongr]
    exact Convexity.mem_zeroSumHyperplane.mp ξ.2
  simp [hsum_zero, mul_div_cancel₀ _ (hea_ne i)]

theorem closureDerivAtOne_eq_zero_iff (v : ι → ℝ) :
    closureDerivAtOne ha v = 0 ↔ v ∈ lineSubmodule a := by
  rw [Submodule.mem_span_singleton]
  have hea_ne : ∀ i, (neutralElem ha).1 i ≠ 0 := fun i ↦
    ((Convexity.mem_openSimplex_iff.mp (neutralElem ha).2).1 i).ne'
  constructor
  · intro hv
    refine ⟨(∑ j, (neutralElem ha).1 j * v j) / weightSum ha, funext fun i ↦ ?_⟩
    have hi := congrArg (fun ξ : ZeroSumTangent ι ↦ ξ.1 i) hv
    simp only [closureDerivAtOne_apply, Submodule.coe_zero, Pi.zero_apply, sub_eq_zero] at hi
    have hmul : (neutralElem ha).1 i * v i =
        (neutralElem ha).1 i * ((∑ j, (neutralElem ha).1 j * v j) / weightSum ha * a i) := by
      rw [hi]
      ring
    rw [Pi.smul_apply, smul_eq_mul]
    exact (mul_left_cancel₀ (hea_ne i) hmul).symm
  · rintro ⟨t, rfl⟩
    ext i
    simp only [closureDerivAtOne_apply, Pi.smul_apply, smul_eq_mul, Submodule.coe_zero,
      Pi.zero_apply, sub_eq_zero]
    have hfac : ∑ j, (neutralElem ha).1 j * (t * a j) = t * weightSum ha := by
      rw [weightSum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfac]
    field_simp [weightSum_ne_zero ha]

/-- Exact Fréchet derivative of `fun x ↦ (closureMap ha x).1` at `x = 1`. -/
theorem hasFDerivAt_closureMapVal_one :
    HasFDerivAt (fun x : ι → ℝ ↦ fun i ↦ x i * Real.exp (implicitTimeVal ha x * a i))
      ((Convexity.zeroSumHyperplane ι).subtypeL.comp (closureDerivAtOne ha)) (1 : ι → ℝ) := by
  rw [hasFDerivAt_pi']
  intro i
  have ht := (hasStrictFDerivAt_implicitTimeVal_one ha).hasFDerivAt
  have hcoord : HasFDerivAt (fun x : ι → ℝ ↦ x i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i) (1 : ι → ℝ) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) i).hasFDerivAt
  have hexp : HasFDerivAt (fun x : ι → ℝ ↦ Real.exp (implicitTimeVal ha x * a i))
      ((Real.exp (implicitTimeVal ha (1 : ι → ℝ) * a i)) •
        (a i • implicitTimeDerivAtOneCLM ha)) (1 : ι → ℝ) := by
    have hmul : HasFDerivAt (fun x : ι → ℝ ↦ implicitTimeVal ha x * a i)
        (a i • implicitTimeDerivAtOneCLM ha) (1 : ι → ℝ) := by
      simpa [mul_comm] using ht.const_mul (a i)
    exact hmul.exp
  have hprod := hcoord.mul hexp
  refine hprod.congr_fderiv ?_
  ext v
  have hea : (neutralElem ha).1 i = Real.exp (implicitTimeVal ha (1 : ι → ℝ) * a i) := by
    have h1_val : (1 : PositiveOrthant ι).1 = (1 : ι → ℝ) := funext PositiveOrthant.one_val
    rw [neutralElem_def, closureMap_val, PositiveOrthant.one_val, one_mul,
      ← h1_val, implicitTimeVal_eq ha (1 : PositiveOrthant ι).2, Subtype.eta]
  simp only [ContinuousLinearMap.coe_comp, ContinuousLinearMap.proj_apply,
    Submodule.coe_subtypeL, Submodule.coe_subtype, Function.comp_apply,
    closureDerivAtOne_apply, add_apply, smul_apply,
    smul_eq_mul, Pi.one_apply, one_mul, implicitTimeDerivAtOneCLM_apply, ← hea]
  ring

/-- Manifold differential $D\mathcal{C}_a(\mathbf{1})$ agrees with `closureDerivAtOne ha`. -/
theorem mfderiv_closureMap_one :
    mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureMap ha) (1 : PositiveOrthant ι) =
      closureDerivAtOne ha := by
  have hval :
      (Subtype.val : ZeroSumTangent ι → ι → ℝ) ∘ (simplexToZeroSum ∘ closureMap ha) =
        (fun x : ι → ℝ ↦
          fun i ↦ x i * Real.exp (implicitTimeVal ha x * a i) - (Fintype.card ι : ℝ)⁻¹) ∘
          Subtype.val := by
    ext x i
    simp [simplexToZeroSum_val, closureMap_val, implicitTimeVal_eq ha x.2]
  have hf_sub :
      HasFDerivAt
        (fun x : ι → ℝ ↦
          fun i ↦ x i * Real.exp (implicitTimeVal ha x * a i) - (Fintype.card ι : ℝ)⁻¹)
        ((Convexity.zeroSumHyperplane ι).subtypeL.comp (closureDerivAtOne ha)) (1 : ι → ℝ) :=
    (hasFDerivAt_closureMapVal_one ha).sub_const _
  have hm_s :
      HasMFDerivAt 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι)
        (simplexToZeroSum (ι := ι)) (closureMap ha 1)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ZeroSumTangent ι) (closureMap ha 1))) := by
    refine ⟨(contMDiff_simplexToZeroSum ∞ (closureMap ha 1)).continuousAt, ?_⟩
    have hchart :
        @chartAt (ZeroSumTangent ι) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
            (OpenSimplexCarrier ι) inferInstance instChartedSpaceOpenSimplexCarrier
            (closureMap ha 1) =
          isOpenEmbedding_simplexToZeroSum.toOpenPartialHomeomorph simplexToZeroSum := rfl
    have hev :
        ∀ᶠ z in 𝓝 (simplexToZeroSum (closureMap ha 1)),
          (simplexToZeroSum ∘
            (isOpenEmbedding_simplexToZeroSum.toOpenPartialHomeomorph simplexToZeroSum).symm) z =
            z := by
      have hopen : IsOpen (Set.range (simplexToZeroSum (ι := ι))) :=
        isOpenEmbedding_simplexToZeroSum.isOpen_range
      filter_upwards [hopen.mem_nhds ⟨closureMap ha 1, rfl⟩] with z hz
      exact isOpenEmbedding_simplexToZeroSum.toOpenPartialHomeomorph_right_inv _ hz
    have hf := (hasFDerivWithinAt_id (𝕜 := ℝ) (simplexToZeroSum (closureMap ha 1))
      Set.univ).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    convert hf using 1
    · ext y
      simp [writtenInExtChartAt, extChartAt]
    · ext v
      rfl
    · exact ModelWithCorners.range_eq_univ _
    · simp [extChartAt]
  have hdiff_c :
      MDifferentiableAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι)
        (closureMap ha) (1 : PositiveOrthant ι) :=
    ((contMDiff_closureMap ha) 1).mdifferentiableAt (by simp)
  have hm_v :
      HasMFDerivAt 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ)
        (Subtype.val : PositiveOrthant ι → ι → ℝ) (1 : PositiveOrthant ι)
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ι → ℝ) (1 : PositiveOrthant ι))) := by
    refine ⟨((contMDiff_orthantVal ∞) 1).continuousAt, ?_⟩
    have hev :
        ∀ᶠ z in 𝓝 (1 : ι → ℝ),
          ((Subtype.val : PositiveOrthant ι → ι → ℝ) ∘
            (isOpenEmbedding_orthantVal.toOpenPartialHomeomorph Subtype.val).symm) z = z := by
      filter_upwards [isOpen_positiveOrthant.mem_nhds (1 : PositiveOrthant ι).2] with z hz
      exact isOpenEmbedding_orthantVal.toOpenPartialHomeomorph_right_inv _ ⟨⟨z, hz⟩, rfl⟩
    have hf := (hasFDerivWithinAt_id (𝕜 := ℝ) (1 : ι → ℝ) Set.univ).congr_of_eventuallyEq
      (hev.filter_mono nhdsWithin_le_nhds) hev.self_of_nhds
    convert hf using 1
    · ext y
      simp [writtenInExtChartAt, extChartAt]
    · ext v
      rfl
    · exact ModelWithCorners.range_eq_univ _
    · rw [show (extChartAt 𝓘(ℝ, ι → ℝ) (1 : PositiveOrthant ι)) 1 =
          (1 : PositiveOrthant ι).1 from by simp [extChartAt]]
      exact funext PositiveOrthant.one_val
  have hm_z :
      HasMFDerivAt 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ι → ℝ)
        (Subtype.val : ZeroSumTangent ι → ι → ℝ) (simplexToZeroSum (closureMap ha 1))
        (Convexity.zeroSumHyperplane ι).subtypeL :=
    (Convexity.zeroSumHyperplane ι).subtypeL.hasFDerivAt.hasMFDerivAt
  have hL :
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ)
          ((Subtype.val : ZeroSumTangent ι → ι → ℝ) ∘ (simplexToZeroSum ∘ closureMap ha)) 1 =
        ((Convexity.zeroSumHyperplane ι).subtypeL).comp
          (mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) (closureMap ha) 1) := by
    have hcomp := hm_z.comp (1 : PositiveOrthant ι)
      (hm_s.comp (1 : PositiveOrthant ι) hdiff_c.hasMFDerivAt)
    rw [hcomp.mfderiv]
    ext v
    rfl
  have hR :
      mfderiv 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ι → ℝ)
          ((fun x : ι → ℝ ↦
            fun i ↦ x i * Real.exp (implicitTimeVal ha x * a i) - (Fintype.card ι : ℝ)⁻¹) ∘
            (Subtype.val : PositiveOrthant ι → ι → ℝ)) 1 =
        ((Convexity.zeroSumHyperplane ι).subtypeL.comp (closureDerivAtOne ha)) := by
    have hcomp := hf_sub.hasMFDerivAt.comp (1 : PositiveOrthant ι) hm_v
    rw [hcomp.mfderiv]
    ext v
    rfl
  have heq := mfderiv_congr (I := 𝓘(ℝ, ι → ℝ)) (I' := 𝓘(ℝ, ι → ℝ))
    (x := (1 : PositiveOrthant ι)) hval
  rw [hL, hR] at heq
  apply ContinuousLinearMap.ext
  intro v
  dsimp only [TangentSpace]
  ext i
  exact congrArg (fun f : (ι → ℝ) →L[ℝ] (ι → ℝ) ↦ f v i) heq

/-- Linear isomorphism $\tilde{s}_a : T_{[\mathbf{1}]}(\mathbb{R}^\iota_{>0}/H_a) \xrightarrow{\sim}
T_{e_a}\Delta_\iota^0$ satisfying $\tilde{s}_a \circ D\pi_a(\mathbf{1}) =
D_{\mathbf{x}}\mathcal{C}_a(\mathbf{1})$ (3-level diagram, lines 328–332). -/
noncomputable def tangentQuotientEquiv : TangentQuotient ι a ≃L[ℝ] ZeroSumTangent ι :=
  let qfwd : ((ι → ℝ) ⧸ lineSubmodule a) →ₗ[ℝ] ZeroSumTangent ι :=
    Submodule.liftQ (lineSubmodule a) (closureDerivAtOne ha).toLinearMap fun v hv ↦ by
      rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, closureDerivAtOne_eq_zero_iff ha]
      exact hv
  let fwd : TangentQuotient ι a →ₗ[ℝ] ZeroSumTangent ι :=
    qfwd.comp (TangentQuotient.toQuotLM a)
  let inv : ZeroSumTangent ι →ₗ[ℝ] TangentQuotient ι a :=
    (tangentQuotientMkLM a).comp (tangentToOrthant ha).toLinearMap
  let leq : TangentQuotient ι a ≃ₗ[ℝ] ZeroSumTangent ι :=
    { toLinearMap := fwd
      invFun := inv
      left_inv := fun x ↦ by
        rcases x with ⟨q⟩
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        change tangentQuotientMkLM a (tangentToOrthant ha (closureDerivAtOne ha v)) =
          tangentQuotientMkLM a v
        rw [← sub_eq_zero, ← map_sub, tangentQuotientMkLM_eq_zero_iff,
          ← closureDerivAtOne_eq_zero_iff ha, map_sub, closureDerivAtOne_tangentToOrthant,
          sub_self]
      right_inv := fun ξ ↦ by
        change closureDerivAtOne ha (tangentToOrthant ha ξ) = ξ
        exact closureDerivAtOne_tangentToOrthant ha ξ }
  { toLinearEquiv := leq
    continuous_toFun := leq.toLinearMap.continuous_of_finiteDimensional
    continuous_invFun := leq.symm.toLinearMap.continuous_of_finiteDimensional }

theorem tangentQuotientEquiv_comp_quotientProjDeriv (v : ι → ℝ) :
    tangentQuotientEquiv ha (quotientProjDeriv a v) = closureDerivAtOne ha v :=
  rfl

end IFT

/-! ### 3. Lie Group Structure on `SimplexQuotient ha` -/

section SimplexLieGroup

variable {ι : Type*} [Fintype ι] [Nonempty ι] {a : ι → ℝ} (ha : HasSameSign a)

/-- Bijection identifying `SimplexQuotient ha` with `OpenSimplexCarrier ι`. -/
def simplexQuotientEquiv : SimplexQuotient ha ≃ OpenSimplexCarrier ι where
  toFun := SimplexQuotient.toSimplex
  invFun π := ⟨π⟩
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable instance instTopologicalSpaceSimplexQuotient :
    TopologicalSpace (SimplexQuotient ha) :=
  TopologicalSpace.induced (SimplexQuotient.toSimplex) inferInstance

theorem isOpenEmbedding_simplexQuotientToZeroSum :
    @Topology.IsOpenEmbedding (SimplexQuotient ha) (ZeroSumTangent ι)
      inferInstance PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (fun π : SimplexQuotient ha ↦ simplexToZeroSum π.toSimplex) :=
  isOpenEmbedding_simplexToZeroSum.comp
    (Homeomorph.isOpenEmbedding
      { toEquiv := simplexQuotientEquiv ha
        continuous_toFun := continuous_induced_dom
        continuous_invFun := continuous_induced_rng.mpr continuous_id })

noncomputable instance instChartedSpaceSimplexQuotient :
    @ChartedSpace (ZeroSumTangent ι) PseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (SimplexQuotient ha) inferInstance :=
  (isOpenEmbedding_simplexQuotientToZeroSum ha).singletonChartedSpace

noncomputable instance instIsManifoldSimplexQuotient (n : ℕ∞ω) :
    IsManifold 𝓘(ℝ, ZeroSumTangent ι) n (SimplexQuotient ha) :=
  (isOpenEmbedding_simplexQuotientToZeroSum ha).isManifold_singleton

private lemma contMDiff_simplexQuotient_toSimplex :
    ContMDiff 𝓘(ℝ, ZeroSumTangent ι) 𝓘(ℝ, ZeroSumTangent ι) ∞
      (SimplexQuotient.toSimplex (ha := ha)) := by
  apply ContMDiff.of_comp_isOpenEmbedding isOpenEmbedding_simplexToZeroSum
  exact contMDiff_isOpenEmbedding (isOpenEmbedding_simplexQuotientToZeroSum ha)

/-- `SimplexQuotient ha` is a `C^∞` Abelian Lie group over `ZeroSumTangent ι`. -/
noncomputable instance instLieGroupSimplexQuotient :
    LieGroup 𝓘(ℝ, ZeroSumTangent ι) ∞ (SimplexQuotient ha) where
  contMDiff_mul := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_simplexQuotientToZeroSum ha)
    have hcomp :
        (fun π : SimplexQuotient ha ↦ simplexToZeroSum π.toSimplex) ∘
            (fun p : SimplexQuotient ha × SimplexQuotient ha ↦ p.1 * p.2) =
          simplexToZeroSum ∘ (closureMap ha) ∘
            (fun p : PositiveOrthant ι × PositiveOrthant ι ↦ p.1 * p.2) ∘
            (fun p : SimplexQuotient ha × SimplexQuotient ha ↦
              (p.1.toSimplex.toPositiveOrthant, p.2.toSimplex.toPositiveOrthant)) := by
      ext p i; rfl
    rw [hcomp]
    have h1 :
        ContMDiff (𝓘(ℝ, ZeroSumTangent ι).prod 𝓘(ℝ, ZeroSumTangent ι))
          (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ)) ∞
          (fun p : SimplexQuotient ha × SimplexQuotient ha ↦
            (p.1.toSimplex.toPositiveOrthant, p.2.toSimplex.toPositiveOrthant)) :=
      ((contMDiff_openSimplexToPositiveOrthant.comp
        (contMDiff_simplexQuotient_toSimplex ha)).comp contMDiff_fst).prodMk
        ((contMDiff_openSimplexToPositiveOrthant.comp
          (contMDiff_simplexQuotient_toSimplex ha)).comp contMDiff_snd)
    have h2 :
        ContMDiff (𝓘(ℝ, ι → ℝ).prod 𝓘(ℝ, ι → ℝ)) 𝓘(ℝ, ι → ℝ) ∞
          (fun p : PositiveOrthant ι × PositiveOrthant ι ↦ p.1 * p.2) :=
      contMDiff_mul 𝓘(ℝ, ι → ℝ) ∞
    exact (contMDiff_simplexToZeroSum ∞).comp ((contMDiff_closureMap ha).comp (h2.comp h1))
  contMDiff_inv := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_simplexQuotientToZeroSum ha)
    have hcomp :
        (fun π : SimplexQuotient ha ↦ simplexToZeroSum π.toSimplex) ∘
            (fun π : SimplexQuotient ha ↦ π⁻¹) =
          simplexToZeroSum ∘ (closureMap ha) ∘ (fun x : PositiveOrthant ι ↦ x⁻¹) ∘
            OpenSimplexCarrier.toPositiveOrthant ∘ (SimplexQuotient.toSimplex (ha := ha)) := by
      ext π i; rfl
    rw [hcomp]
    exact (contMDiff_simplexToZeroSum ∞).comp ((contMDiff_closureMap ha).comp
      ((contMDiff_inv 𝓘(ℝ, ι → ℝ) ∞).comp (contMDiff_openSimplexToPositiveOrthant.comp
        (contMDiff_simplexQuotient_toSimplex ha))))

/-- Smooth Lie group morphism
$\mathcal{C}_a : \mathbb{R}^\iota_{>0} \to (\Delta_\iota^0, \oplus_{\mathcal{C}_a})$. -/
noncomputable def closureContMDiffMorphism :
    ContMDiffMonoidMorphism 𝓘(ℝ, ι → ℝ) 𝓘(ℝ, ZeroSumTangent ι) ∞
      (PositiveOrthant ι) (SimplexQuotient ha) where
  toMonoidHom := closureHom ha
  contMDiff_toFun := by
    apply ContMDiff.of_comp_isOpenEmbedding (isOpenEmbedding_simplexQuotientToZeroSum ha)
    exact (contMDiff_simplexToZeroSum ∞).comp (contMDiff_closureMap ha)

end SimplexLieGroup

end Papers.arxiv_2206_03774

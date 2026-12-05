module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wuchen Li, Hansol Park, "Mean field
   Kuramoto models on graphs", arXiv:2203.00142v1, https://arxiv.org/abs/2203.00142. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
import TauCeti.MeasureTheory.Constructions.BorelSpace.Prod

/-!
# Continuous Wasserstein Hamiltonian and Appendix A Manifold Lemmas

Formalization of Section 2 (`\eqref{D-6}`, `\eqref{D-1}`, `\eqref{D-2}`, `\eqref{D-3-1}`) and
Appendix A (Lemmas , , ) of `arXiv:2203.00142v1`
(*Mean field Kuramoto models on graphs* by Wuchen Li and Hansol Park), together with round
sphere `𝕊²` instantiations and the sign erratum counterexample for literal `\eqref{D-6}`.
All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

- Source file: `perturbation_220301_.tex` (`arXiv:2203.00142v1`).
- Section 2 (lines 148–334) and Appendix A (lines 1542–1658).
-/

public section

namespace Papers.arxiv_2203_00142

open Bundle MeasureTheory Metric Set Filter Topology ProbabilityTheory
open scoped BigOperators InnerProductSpace Manifold

section LemmaA1

private lemma contDiff_gradient_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) : ContDiff ℝ 1 (gradient U) := by
  rw [show gradient U = (InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ U from funext fun y ↦
    ((InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr
      (toDual_gradient (f := U) (x := y)).symm).symm]
  exact (InnerProductSpace.toDual ℝ E).symm.contDiff.comp (hU.fderiv_right (m := 1) (by decide))

/-- For `C²` `U : E → ℝ`, `(1/2) ∇‖∇U‖²(x) = D(∇U)(x)(∇U(x))`. -/
theorem gradient_norm_sq_gradient_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {U : E → ℝ} (hU : ContDiff ℝ 2 U) (x : E) :
    (1 / 2 : ℝ) • gradient (fun y ↦ ‖gradient U y‖ ^ 2) x =
      fderiv ℝ (gradient U) x (gradient U x) := by
  have hg_diff := ((contDiff_gradient_one hU).differentiable one_ne_zero) x
  have hsym : ∀ u v : E, inner ℝ (fderiv ℝ (gradient U) x u) v =
      inner ℝ u (fderiv ℝ (gradient U) x v) := fun u v ↦ by
    let D := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
    have hfd : fderiv ℝ (fderiv ℝ U) x = D.comp (fderiv ℝ (gradient U) x) := by
      rw [show fderiv ℝ U = D ∘ gradient U from
        funext fun y ↦ (toDual_gradient (f := U) (x := y)).symm]
      exact (D.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv
    have hsym2 := ((hU.contDiffAt (x := x)).isSymmSndFDerivAt
      (by rw [minSmoothness_of_isRCLikeNormedField])).eq u v
    calc inner ℝ (fderiv ℝ (gradient U) x u) v
        = D (fderiv ℝ (gradient U) x u) v := InnerProductSpace.toDual_apply_apply.symm
      _ = fderiv ℝ (fderiv ℝ U) x u v := by rw [hfd]; rfl
      _ = fderiv ℝ (fderiv ℝ U) x v u := hsym2
      _ = D (fderiv ℝ (gradient U) x v) u := by rw [hfd]; rfl
      _ = inner ℝ (fderiv ℝ (gradient U) x v) u := InnerProductSpace.toDual_apply_apply
      _ = inner ℝ u (fderiv ℝ (gradient U) x v) := real_inner_comm _ _
  have hgrad_sq : HasGradientAt (fun y ↦ ‖gradient U y‖ ^ 2)
      ((2 : ℝ) • fderiv ℝ (gradient U) x (gradient U x)) x := by
    rw [hasGradientAt_iff_hasFDerivAt,
      show (fun y ↦ ‖gradient U y‖ ^ 2) = fun y ↦ inner ℝ (gradient U y) (gradient U y) from
        funext fun y ↦ (real_inner_self_eq_norm_sq _).symm]
    refine (hg_diff.hasFDerivAt.inner ℝ hg_diff.hasFDerivAt).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, InnerProductSpace.toDual_apply_apply, real_inner_smul_left]
    have h1 := (hsym (gradient U x) v).symm
    have h2 : inner ℝ (fderiv ℝ (gradient U) x v) (gradient U x) =
        inner ℝ (fderiv ℝ (gradient U) x (gradient U x)) v := (real_inner_comm _ _).trans h1
    rw [h1, h2]; ring
  rw [hgrad_sq.gradient, smul_smul]; norm_num

/-- **Repaired Lemma A.1**: along the corrected Hamiltonian flow
`dx/dt = p`, `dp/dt = +(1/2) ∇‖∇U(x)‖²` with `p(0) = -∇U(x(0))`, we have
`p(t) = -∇U(x(t))` and `dx/dt = -∇U(x(t))` for all `t ≥ 0`. -/
theorem lemma_A1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {U : E → ℝ} (hU : ContDiff ℝ 2 U) {x p : ℝ → E}
    (hx : ∀ t ≥ 0, HasDerivAt x (p t) t)
    (hp : ∀ t ≥ 0, HasDerivAt p ((1 / 2 : ℝ) • gradient (fun y ↦ ‖gradient U y‖ ^ 2) (x t)) t)
    (h0 : p 0 = -gradient U (x 0)) :
    (∀ t ≥ 0, p t = -gradient U (x t)) ∧ ∀ t ≥ 0, HasDerivAt x (-gradient U (x t)) t := by
  have hg_cont := contDiff_gradient_one hU
  have hg_diff := hg_cont.differentiable one_ne_zero
  let q : ℝ → E := fun t ↦ p t + gradient U (x t)
  have hq_eq : ∀ t ≥ 0, q t = 0 := fun t ht ↦ by
    let T : ℝ := max t 1
    have hx_cont : ContinuousOn x (Icc 0 T) := fun s hs ↦
      (hx s hs.1).continuousAt.continuousWithinAt
    have hp_cont : ContinuousOn p (Icc 0 T) := fun s hs ↦
      (hp s hs.1).continuousAt.continuousWithinAt
    have hq_cont : ContinuousOn q (Icc 0 T) :=
      hp_cont.add (hg_cont.continuous.comp_continuousOn hx_cont)
    have hq_deriv : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt q (fderiv ℝ (gradient U) (x s) (q s)) (Ici s) s := fun s hs ↦ by
      have h1 := hp s hs.1; rw [gradient_norm_sq_gradient_eq hU (x s)] at h1
      refine ((h1.add ((hg_diff (x s)).hasFDerivAt.comp_hasDerivAt s
        (hx s hs.1))).hasDerivWithinAt).congr_deriv ?_
      change fderiv ℝ (gradient U) (x s) (gradient U (x s)) +
        fderiv ℝ (gradient U) (x s) (p s) = fderiv ℝ (gradient U) (x s) (p s + gradient U (x s))
      rw [← map_add, add_comm]
    obtain ⟨M, hM⟩ := isCompact_Icc.bddAbove_image
      ((hg_cont.continuous_fderiv one_ne_zero).comp_continuousOn hx_cont |>.norm)
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := max M (0 : ℝ))
      hq_cont hq_deriv (by simp [q, h0]) (fun s hs ↦ (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right ((hM ⟨s, ⟨hs.1, hs.2.le⟩, rfl⟩).trans
          (le_max_left M (0 : ℝ))) (norm_nonneg _))) t ⟨ht, le_max_left t 1⟩
  have hp_eq : ∀ t ≥ 0, p t = -gradient U (x t) :=
    fun t ht ↦ eq_neg_of_add_eq_zero_left (hq_eq t ht)
  exact ⟨hp_eq, fun t ht ↦ (hx t ht).congr_deriv (hp_eq t ht)⟩

/-- Erratum counterexample for literal `\eqref{D-6}`: with the negative sign
`dp/dt = -(1/2) ∇‖∇U(x)‖²` on `EuclideanSpace ℝ (Fin 1)` and `U(x) = (1/2) ‖x‖²`,
`p(0) = -∇U(x(0))` fails to preserve `p(t) = -∇U(x(t))` at `t = π/2`. -/
theorem erratum_eqD6_counterexample :
    ∃ (U : EuclideanSpace ℝ (Fin 1) → ℝ) (x p : ℝ → EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ 2 U ∧ p 0 = -gradient U (x 0) ∧ (∀ t, HasDerivAt x (p t) t) ∧
      (∀ t, HasDerivAt p (-(1 / 2 : ℝ) • gradient (fun y ↦ ‖gradient U y‖ ^ 2) (x t)) t) ∧
      p (Real.pi / 2) ≠ -gradient U (x (Real.pi / 2)) := by
  let e0 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  let U : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
  let x : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (Real.cos t - Real.sin t) • e0
  let p : ℝ → EuclideanSpace ℝ (Fin 1) := fun t ↦ (-Real.sin t - Real.cos t) • e0
  have hU_cont : ContDiff ℝ 2 U := contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))
  have hU_grad : gradient U = id := funext fun y ↦ by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2)
        ((2 : ℝ) • (innerSL ℝ y)) y := by
      rw [show (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ 2) = fun z ↦ inner ℝ z z from
        funext fun z ↦ (real_inner_self_eq_norm_sq z).symm]
      refine ((hasFDerivAt_id y).inner ℝ (hasFDerivAt_id y)).congr_fderiv ?_
      ext v; simp [real_inner_comm v y]; ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr ((h1.const_mul (1 / 2 : ℝ)).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply]))).gradient
  have hgrad2 : ∀ y : EuclideanSpace ℝ (Fin 1),
      -(1 / 2 : ℝ) • gradient (fun z ↦ ‖gradient U z‖ ^ 2) y = -y := fun y ↦ by
    have hpos := gradient_norm_sq_gradient_eq hU_cont y
    rw [show gradient U = fun z ↦ z from hU_grad, fderiv_fun_id,
      ContinuousLinearMap.id_apply] at hpos
    simp_rw [hU_grad, id_eq]; rw [neg_smul, hpos]
  refine ⟨U, x, p, hU_cont, by simp [x, p, hU_grad], fun t ↦
    (((Real.hasDerivAt_cos t).sub (Real.hasDerivAt_sin t)).smul_const e0).congr_deriv
      (by simp [p, sub_eq_add_neg, add_comm]),
    fun t ↦
      ((((Real.hasDerivAt_sin t).neg).sub (Real.hasDerivAt_cos t)).smul_const e0).congr_deriv
        (by rw [hgrad2 (x t)]; simp [x, ← neg_smul]; ring_nf), ?_⟩
  rw [hU_grad]; simp only [id_eq, x, p, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_sub,
    sub_zero, neg_smul, one_smul, neg_neg]
  intro heq
  have he1 : (2 : ℝ) • e0 = 0 := by rw [two_smul, ← sub_neg_eq_add, heq, sub_self]
  have hnorm : ‖(2 : ℝ) • e0‖ = 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), show ‖e0‖ = 1 by simp [e0], mul_one]
  rw [he1, norm_zero] at hnorm; norm_num at hnorm

end LemmaA1

section ManifoldCalculusHelpers

private lemma continuous_integrable_of_compact {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M} [IsFiniteMeasure μ]
    {f : M → ℝ} (hf : Continuous f) : Integrable f μ :=
  integrableOn_univ.mp (hf.continuousOn.integrableOn_compact isCompact_univ)

private lemma continuous_integrable_prod_of_compact {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [MeasurableSpace M] [OpensMeasurableSpace M] {μ : Measure M}
    [IsFiniteMeasure μ] {f : M × M → ℝ} (hf : Continuous f) : Integrable f (μ.prod μ) := by
  obtain ⟨C, hC⟩ := (isCompact_univ.prod isCompact_univ).bddAbove_image hf.norm.continuousOn
  exact Integrable.of_bound hf.measurable_prod_of_sigmaCompact_of_compact.aestronglyMeasurable
    (max C 0) (Filter.Eventually.of_forall fun p ↦
      (hC ⟨p, mk_mem_prod (mem_univ _) (mem_univ _), rfl⟩).trans (le_max_left _ _))

private lemma nhdsWithin_uniform_osc_of_continuousOn
    {α M : Type*} [TopologicalSpace α] [TopologicalSpace M] [CompactSpace M]
    {S : Set α} {g : α → M → ℝ} (hg : ContinuousOn (Function.uncurry g) (S ×ˢ univ))
    {a₀ : α} (ha₀ : a₀ ∈ S) {ε : ℝ} (hε : 0 < ε) :
    ∃ A ∈ 𝓝[S] a₀, ∀ a ∈ A, ∀ y : M, |g a y - g a₀ y| ≤ ε := by
  by_cases hM : IsEmpty M
  · exact ⟨univ, Filter.univ_mem, fun _ _ y ↦ (hM.false y).elim⟩
  rw [not_isEmpty_iff] at hM
  have hloc : ∀ x : M, ∃ A ∈ 𝓝[S] a₀, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧
      ∀ a ∈ A, ∀ y ∈ U, |g a y - g a₀ x| < ε / 2 := fun x ↦ by
    have hcont := (hg (a₀, x) ⟨ha₀, mem_univ x⟩).tendsto
    rw [nhdsWithin_prod_eq, nhdsWithin_univ] at hcont
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.mp
      (hcont (Metric.ball_mem_nhds (g a₀ x) (half_pos hε)))
    obtain ⟨U, hU_sub, hU_open, hxU⟩ := mem_nhds_iff.mp hB
    exact ⟨A, hA, U, hU_open, hxU, fun a ha y hy ↦ by
      simpa [Real.dist_eq] using hAB (mk_mem_prod ha (hU_sub hy))⟩
  choose A hA U hUopen hxU hAU using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUopen fun x _ ↦
    mem_iUnion.mpr ⟨x, hxU x⟩
  refine ⟨⋂ x ∈ s, A x, (Filter.biInter_finset_mem s).mpr fun x _ ↦ hA x, fun a ha y ↦ ?_⟩
  obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp (hs (mem_univ y))
  have ha0 : a₀ ∈ A x := mem_of_mem_nhdsWithin ha₀ (hA x)
  calc |g a y - g a₀ y| ≤ |g a y - g a₀ x| + |g a₀ x - g a₀ y| := abs_sub_le _ _ _
    _ = |g a y - g a₀ x| + |g a₀ y - g a₀ x| := by rw [abs_sub_comm (g a₀ x)]
    _ ≤ ε / 2 + ε / 2 := add_le_add
        (hAU x a (mem_iInter₂.mp ha x hxs) y hyU).le (hAU x a₀ ha0 y hyU).le
    _ = ε := add_halves ε

private lemma hasDerivWithinAt_integral_of_continuousOn {M : Type*} [TopologicalSpace M]
    [CompactSpace M] [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M] (μ : Measure M)
    [IsFiniteMeasure μ] {a b : ℝ} {f f' : ℝ → M → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc a b ×ˢ univ))
    (hf' : ContinuousOn (Function.uncurry f') (Icc a b ×ˢ univ))
    (hderiv : ∀ x : M, ∀ t ∈ Icc a b, HasDerivAt (fun s ↦ f s x) (f' t x) t)
    {t : ℝ} (ht : t ∈ Ico a b) :
    HasDerivWithinAt (fun s ↦ ∫ x, f s x ∂μ) (∫ x, f' t x ∂μ) (Ici t) t := by
  by_cases hM : IsEmpty M
  · simp only [integral_of_isEmpty]; exact hasDerivWithinAt_const t (Ici t) (0 : ℝ)
  rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
  let V : ℝ := μ.real univ + 1
  have hV : 0 < V := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  obtain ⟨A, hA, hA_bd⟩ := nhdsWithin_uniform_osc_of_continuousOn hf' ⟨ht.1, ht.2.le⟩
    (div_pos hε hV)
  obtain ⟨δ, hδ, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hA
  refine ⟨min δ (b - t), lt_min hδ (sub_pos.mpr ht.2), fun r hr_mem hr_dist ↦ ?_⟩
  have hrt : t < r := lt_of_le_of_ne hr_mem.1 (Ne.symm hr_mem.2)
  have hr_le_b : r < b := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrt)] at hr_dist; linarith [min_le_right δ (b - t)]
  have hint_fn : ∀ u ∈ Icc a b, Integrable (f u) μ := fun u hu ↦
    continuous_integrable_of_compact (continuousOn_iff_continuous_domRestrict.mp hf |>.comp
      ((continuous_const.prodMk continuous_id).subtype_mk fun y ↦ ⟨hu, mem_univ y⟩))
  have hint_t' : Integrable (f' t) μ :=
    continuous_integrable_of_compact (continuousOn_iff_continuous_domRestrict.mp hf' |>.comp
      ((continuous_const.prodMk continuous_id).subtype_mk fun y ↦
        ⟨⟨ht.1, ht.2.le⟩, mem_univ y⟩))
  have hint_r := hint_fn r ⟨ht.1.trans hrt.le, hr_le_b.le⟩
  have hint_t := hint_fn t ⟨ht.1, ht.2.le⟩
  have hdiff : Integrable (fun x ↦ (r - t)⁻¹ * (f r x - f t x)) μ :=
    (hint_r.sub hint_t).const_mul (r - t)⁻¹
  have hsl : slope (fun u ↦ ∫ x, f u x ∂μ) t r - ∫ x, f' t x ∂μ =
      ∫ x, ((r - t)⁻¹ * (f r x - f t x) - f' t x) ∂μ := by
    have hmul : (r - t)⁻¹ * (∫ x, f r x ∂μ - ∫ x, f t x ∂μ) =
        ∫ x, (r - t)⁻¹ * (f r x - f t x) ∂μ := by
      rw [← integral_sub hint_r hint_t, ← integral_const_mul]
    rw [slope_def_field, div_eq_inv_mul, hmul, ← integral_sub hdiff hint_t']
  have hpt : ∀ y : M, |(r - t)⁻¹ * (f r y - f t y) - f' t y| ≤ ε / V := fun y ↦ by
    obtain ⟨c, hc, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun u ↦ f u y) (fun u ↦ f' u y) hrt
      (fun u hu ↦ (hderiv y u ⟨ht.1.trans hu.1, hu.2.trans hr_le_b.le⟩).continuousAt
        |>.continuousWithinAt)
      (fun u hu ↦ hderiv y u ⟨ht.1.trans hu.1.le, hu.2.le.trans hr_le_b.le⟩)
    rw [← div_eq_inv_mul, ← hc_eq]
    have hc_ball : c ∈ Metric.ball t δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hc.1)]
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hrt)] at hr_dist
      exact (sub_lt_sub_right hc.2 t).trans (hr_dist.trans_le (min_le_left _ _))
    exact hA_bd c (hδ_sub ⟨hc_ball, ⟨ht.1.trans hc.1.le, hc.2.le.trans hr_le_b.le⟩⟩) y
  rw [Real.dist_eq, hsl]
  calc |∫ y, ((r - t)⁻¹ * (f r y - f t y) - f' t y) ∂μ|
      ≤ ∫ y, |(r - t)⁻¹ * (f r y - f t y) - f' t y| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : M, ε / V ∂μ := integral_mono (hdiff.sub hint_t').abs (integrable_const _) hpt
    _ = μ.real univ * (ε / V) := by simp
    _ < ε := by rw [mul_div_assoc']; exact (div_lt_iff₀ hV).mpr (by
        simpa only [mul_comm] using mul_lt_mul_of_pos_left (lt_add_one _) hε)

private lemma l1_sq_le_volume_mul_l2 {M : Type*} [MeasurableSpace M]
    (μ : Measure M) [IsFiniteMeasure μ] {f : M → ℝ}
    (hf2 : Integrable (fun x ↦ f x ^ 2) μ) (hf1 : Integrable (fun x ↦ |f x|) μ) :
    (∫ x, |f x| ∂μ) ^ 2 ≤ μ.real univ * ∫ x, f x ^ 2 ∂μ := by
  let I1 : ℝ := ∫ x, |f x| ∂μ; let V : ℝ := μ.real univ
  by_cases hV : V = 0
  · have hμ0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← measureReal_eq_zero_iff (μ := μ)]; exact hV
    simp [hμ0]
  · have hVpos : 0 < V := lt_of_le_of_ne measureReal_nonneg (Ne.symm hV)
    let c : ℝ := I1 / V
    have hsq : 0 ≤ ∫ x, (|f x| - c) ^ 2 ∂μ := integral_nonneg fun x ↦ sq_nonneg _
    have hA : Integrable (fun x ↦ f x ^ 2 - (2 * c) * |f x|) μ := hf2.sub (hf1.const_mul (2 * c))
    rw [show (fun x ↦ (|f x| - c) ^ 2) = fun x ↦ (f x ^ 2 - (2 * c) * |f x|) + c ^ 2 from
        funext fun x ↦ by rw [sub_sq, sq_abs]; ring,
      integral_add hA (integrable_const (c ^ 2)), integral_sub hf2 (hf1.const_mul (2 * c)),
      integral_const_mul, integral_const] at hsq
    simp only [smul_eq_mul, Measure.real_def] at hsq
    change 0 ≤ ∫ x, f x ^ 2 ∂μ - (2 * c) * I1 + V * c ^ 2 at hsq
    have hid : (2 * c) * I1 - V * c ^ 2 = I1 ^ 2 / V := by simp only [c]; field_simp [hV]; ring
    nlinarith [div_mul_cancel₀ (I1 ^ 2) hV]

private lemma continuous_parametric_integral_of_compactSpace
    {α M : Type*} [TopologicalSpace α]
    [TopologicalSpace M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [OpensMeasurableSpace M]
    {μ : Measure M} [IsFiniteMeasure μ] {f : α → M → ℝ}
    (hf : Continuous (Function.uncurry f)) : Continuous (fun a ↦ ∫ y, f a y ∂μ) := by
  by_cases hM : IsEmpty M
  · simp only [integral_of_isEmpty]; exact continuous_const
  rw [continuous_iff_continuousAt]; intro a₀; change Tendsto _ _ _; rw [Metric.tendsto_nhds]
  intro ε hε; let V : ℝ := μ.real univ + 1
  have hV : 0 < V := add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one
  obtain ⟨A, hA, hA_bd⟩ := nhdsWithin_uniform_osc_of_continuousOn (S := univ)
    hf.continuousOn (mem_univ a₀) (div_pos hε hV)
  rw [nhdsWithin_univ] at hA
  refine Filter.eventually_of_mem hA fun a ha ↦ ?_
  have hint : ∀ b : α, Integrable (f b) μ := fun b ↦
    continuous_integrable_of_compact (hf.comp (continuous_const.prodMk continuous_id))
  rw [Real.dist_eq, ← integral_sub (hint a) (hint a₀)]
  calc |∫ z, (f a z - f a₀ z) ∂μ| ≤ ∫ z, |f a z - f a₀ z| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _ : M, ε / V ∂μ :=
        integral_mono ((hint a).sub (hint a₀)).abs (integrable_const _) (hA_bd a ha)
    _ = μ.real univ * (ε / V) := by simp
    _ < ε := by rw [mul_div_assoc']; exact (div_lt_iff₀ hV).mpr (by
        simpa only [mul_comm] using mul_lt_mul_of_pos_left (lt_add_one _) hε)

end ManifoldCalculusHelpers

section LemmaA2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Genuine `L²` Gateaux first variation operator on `M` with respect to `riemannianVolume I M`. -/
def IsL2FirstVariation (G : (M → ℝ) → ℝ) (dG : (M → ℝ) → M → ℝ) : Prop :=
  ∀ (ρ η : M → ℝ), ContMDiff I 𝓘(ℝ) 2 ρ → ContMDiff I 𝓘(ℝ) 2 η →
    HasDerivAt (fun ε : ℝ ↦ G (fun y ↦ ρ y + ε * η y))
      (∫ y, η y * dG ρ y ∂TauCeti.riemannianVolume I M) 0

/-- Potential energy `(1/2) ∫ ‖∇ (δF(ρ))‖² ρ dV` appearing in `\eqref{D-2}`. -/
noncomputable def kineticPotential (dF : (M → ℝ) → M → ℝ) (ρ : M → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ y, ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * ρ y
    ∂TauCeti.riemannianVolume I M

lemma kineticPotential_def (dF : (M → ℝ) → M → ℝ) (ρ : M → ℝ) :
    kineticPotential I dF ρ =
      (1 / 2 : ℝ) * ∫ y, ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * ρ y
        ∂TauCeti.riemannianVolume I M := by rw [kineticPotential]

variable [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]

/-- Explicit `L²` first variation `(1/2) ‖∇ (δF(ρ))(x)‖² - ∫ δ²F(ρ)(x, y) div(ρ ∇ δF(ρ))(y) dV`
computed in the proof of Lemma A.2 (TeX lines 1595–1598). -/
noncomputable def kineticPotentialVariation (dF : (M → ℝ) → M → ℝ)
    (d2F : (M → ℝ) → M → M → ℝ) (ρ : M → ℝ) (x : M) : ℝ :=
  (1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2 -
    ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I
      (fun z ↦ ρ z • TauCeti.Manifold.mgradient I (dF ρ) z) y ∂TauCeti.riemannianVolume I M

lemma kineticPotentialVariation_def (dF : (M → ℝ) → M → ℝ)
    (d2F : (M → ℝ) → M → M → ℝ) (ρ : M → ℝ) (x : M) :
    kineticPotentialVariation I dF d2F ρ x =
      (1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2 -
        ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I
          (fun z ↦ ρ z • TauCeti.Manifold.mgradient I (dF ρ) z) y
          ∂TauCeti.riemannianVolume I M := by rw [kineticPotentialVariation]

variable [I.Boundaryless] [T2Space M]

/-- **Integration-by-parts variation identity for Lemma A.2**: computes the genuine `L²` first
variation of `(1/2) ∫ ‖∇ (δF(ρ))‖² ρ dV` via `TauCeti.Manifold.integral_mul_divergence` and
Fubini's theorem. -/
theorem isL2FirstVariation_kineticPotential
    {dF : (M → ℝ) → M → ℝ} {d2F : (M → ℝ) → M → M → ℝ}
    (hdF_smooth : ∀ ρ, ContMDiff I 𝓘(ℝ) 2 ρ → ContMDiff I 𝓘(ℝ) 2 (dF ρ))
    (hd2F_cont : ∀ ρ, ContMDiff I 𝓘(ℝ) 2 ρ → Continuous (fun p : M × M ↦ d2F ρ p.1 p.2))
    (hψ_smooth : ∀ ρ η, ContMDiff I 𝓘(ℝ) 2 ρ → ContMDiff I 𝓘(ℝ) 2 η →
      ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ∫ x, d2F ρ x y * η x ∂TauCeti.riemannianVolume I M))
    (hgrad_deriv : ∀ ρ η, ContMDiff I 𝓘(ℝ) 2 ρ → ContMDiff I 𝓘(ℝ) 2 η → ∀ y : M,
      HasDerivAt (fun ε : ℝ ↦ TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y)
        (TauCeti.Manifold.mgradient I
          (fun z ↦ ∫ x, d2F ρ x z * η x ∂TauCeti.riemannianVolume I M) y) 0)
    (hgrad_lip : ∀ ρ η, ContMDiff I 𝓘(ℝ) 2 ρ → ContMDiff I 𝓘(ℝ) 2 η →
      ∃ r > 0, ∃ K : ℝ, ∀ ε₁ ∈ Ioo (-r) r, ∀ ε₂ ∈ Ioo (-r) r, ∀ y : M,
        ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε₁ * η z)) y -
          TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε₂ * η z)) y‖ ≤ K * |ε₁ - ε₂|) :
    IsL2FirstVariation I (kineticPotential I dF) (kineticPotentialVariation I dF d2F) := by
  intro ρ η hρ hη; let vol := TauCeti.riemannianVolume I M
  let ψ : M → ℝ := fun y ↦ ∫ x, d2F ρ x y * η x ∂vol
  have hψ_sm : ContMDiff I 𝓘(ℝ) 1 ψ := hψ_smooth ρ η hρ hη
  let X : ∀ y : M, TangentSpace I y := fun y ↦ ρ y • TauCeti.Manifold.mgradient I (dF ρ) y
  have hdFρ := hdF_smooth ρ hρ
  have hX_sm : ContMDiff I I.tangent 1 (T% X) := by
    have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
    exact (hρ.of_le (by norm_num)).smul_section
      (TauCeti.Manifold.contMDiff_mgradient (n := 1) (by rwa [one_add_one_eq_two]))
  have hdiv_cont : Continuous (TauCeti.Manifold.divergence I X) :=
    (TauCeti.Manifold.contMDiff_divergence (n := 0) (m := 2) (k := 1) (by norm_num)
      (by norm_num) (by simpa using hX_sm)).continuous
  have hgrad_cont : ∀ ε : ℝ,
      Continuous (fun y ↦ ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y‖ ^ 2) :=
    fun ε ↦ TauCeti.Manifold.continuous_norm_sq_mgradient
      ((hdF_smooth _ (hρ.add ((contMDiff_const (c := ε)).mul hη))).of_le (by norm_num))
  have hgrad0_cont : Continuous (fun y ↦ ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2) := by
    simpa only [zero_mul, add_zero] using hgrad_cont 0
  let Φ : ℝ → M → ℝ := fun ε y ↦
    ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y‖ ^ 2 * (ρ y + ε * η y)
  have hΦ_cont : ∀ ε : ℝ, Continuous (Φ ε) := fun ε ↦
    (hgrad_cont ε).mul (hρ.continuous.add (continuous_const.mul hη.continuous))
  let Φ' : M → ℝ := fun y ↦
    2 * inner ℝ (TauCeti.Manifold.mgradient I (dF ρ) y)
      (TauCeti.Manifold.mgradient I ψ y) * ρ y +
      ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * η y
  obtain ⟨r, hr, K, hK⟩ := hgrad_lip ρ η hρ hη
  obtain ⟨Mρ, hMρ⟩ := isCompact_univ.bddAbove_image hρ.continuous.abs.continuousOn
  obtain ⟨Mη, hMη⟩ := isCompact_univ.bddAbove_image hη.continuous.abs.continuousOn
  obtain ⟨Mg, hMg⟩ := isCompact_univ.bddAbove_image
    (TauCeti.Manifold.continuous_norm_mgradient (hdFρ.of_le (by norm_num))).continuousOn
  let Mρ' := max Mρ 0; let Mη' := max Mη 0; let Mg' := max Mg 0; let K' := max K 0
  let C : ℝ := 2 * (Mg' + K' * r) * K' * (Mρ' + r * Mη') + (Mg' + K' * r) ^ 2 * Mη'
  have hC0 : 0 ≤ C := by positivity
  have hΦ_lip : ∀ᵐ y ∂vol, LipschitzOnWith (Real.nnabs C) (Φ · y) (Ioo (-r) r) :=
    Filter.Eventually.of_forall fun y ε₁ hε₁ ε₂ hε₂ ↦ by
      rw [edist_dist, edist_dist, Real.dist_eq, Real.dist_eq, ENNReal.coe_nnreal_eq,
        Real.coe_nnabs, abs_of_nonneg hC0, ← ENNReal.ofReal_mul hC0]
      refine ENNReal.ofReal_le_ofReal ?_
      let g1 := TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε₁ * η z)) y
      let g2 := TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε₂ * η z)) y
      let g0 := TauCeti.Manifold.mgradient I (dF ρ) y
      have hbd_g : ∀ ε ∈ Ioo (-r) r,
          ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y‖ ≤
            Mg' + K' * r := fun ε hε ↦
        calc ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y‖
            = ‖(TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y - g0) + g0‖ := by
              rw [sub_add_cancel]
          _ ≤ ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ ρ z + ε * η z)) y - g0‖ + ‖g0‖ :=
              norm_add_le _ _
          _ ≤ K' * r + Mg' := add_le_add (by
              simpa [g0] using (hK ε hε 0 ⟨neg_lt_zero.mpr hr, hr⟩ y).trans
                (mul_le_mul (le_max_left K 0) (by simpa [sub_zero] using (abs_lt.mpr hε).le)
                  (abs_nonneg _) (le_max_right K 0)))
              ((hMg ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _))
          _ = Mg' + K' * r := add_comm _ _
      have hsq_diff : |‖g1‖ ^ 2 - ‖g2‖ ^ 2| ≤ 2 * (Mg' + K' * r) * K' * |ε₁ - ε₂| :=
        calc |‖g1‖ ^ 2 - ‖g2‖ ^ 2| = (‖g1‖ + ‖g2‖) * |‖g1‖ - ‖g2‖| := by
              rw [show ‖g1‖ ^ 2 - ‖g2‖ ^ 2 = (‖g1‖ + ‖g2‖) * (‖g1‖ - ‖g2‖) by ring, abs_mul,
                abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          _ ≤ (2 * (Mg' + K' * r)) * ‖g1 - g2‖ := mul_le_mul
              (by linarith [hbd_g ε₁ hε₁, hbd_g ε₂ hε₂]) (abs_norm_sub_norm_le _ _)
              (abs_nonneg _) (by positivity)
          _ ≤ (2 * (Mg' + K' * r)) * (K' * |ε₁ - ε₂|) := mul_le_mul_of_nonneg_left
              ((hK ε₁ hε₁ ε₂ hε₂ y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
                (abs_nonneg _))) (by positivity)
          _ = _ := by ring
      have hρ2_bd : |ρ y + ε₂ * η y| ≤ Mρ' + r * Mη' := (abs_add_le _ _).trans <| by
        rw [abs_mul]
        exact add_le_add ((hMρ ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _))
          (mul_le_mul (abs_lt.mpr hε₂).le ((hMη ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _))
            (abs_nonneg _) hr.le)
      have hρ_diff : |(ρ y + ε₁ * η y) - (ρ y + ε₂ * η y)| ≤ Mη' * |ε₁ - ε₂| := by
        rw [show (ρ y + ε₁ * η y) - (ρ y + ε₂ * η y) = η y * (ε₁ - ε₂) by ring, abs_mul]
        exact mul_le_mul_of_nonneg_right ((hMη ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _))
          (abs_nonneg _)
      rw [show Φ ε₁ y - Φ ε₂ y = (‖g1‖ ^ 2 - ‖g2‖ ^ 2) * (ρ y + ε₂ * η y) +
          ‖g1‖ ^ 2 * ((ρ y + ε₁ * η y) - (ρ y + ε₂ * η y)) by simp only [Φ, g1, g2]; ring]
      calc |(‖g1‖ ^ 2 - ‖g2‖ ^ 2) * (ρ y + ε₂ * η y) +
            ‖g1‖ ^ 2 * ((ρ y + ε₁ * η y) - (ρ y + ε₂ * η y))|
          ≤ |‖g1‖ ^ 2 - ‖g2‖ ^ 2| * |ρ y + ε₂ * η y| +
            ‖g1‖ ^ 2 * |(ρ y + ε₁ * η y) - (ρ y + ε₂ * η y)| := by
              refine (abs_add_le _ _).trans_eq ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖g1‖)]
        _ ≤ (2 * (Mg' + K' * r) * K' * |ε₁ - ε₂|) * (Mρ' + r * Mη') +
            (Mg' + K' * r) ^ 2 * (Mη' * |ε₁ - ε₂|) := add_le_add
              (mul_le_mul hsq_diff hρ2_bd (abs_nonneg _) (by positivity))
              (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hbd_g ε₁ hε₁) 2) hρ_diff
                (abs_nonneg _) (by positivity))
        _ = C * |ε₁ - ε₂| := by simp only [C]; ring
  have hΦ'_cont : Continuous Φ' :=
    ((continuous_const.mul (TauCeti.Manifold.continuous_inner_mgradient
      (hdFρ.of_le (by norm_num)) hψ_sm)).mul hρ.continuous).add (hgrad0_cont.mul hη.continuous)
  obtain ⟨_, hderiv_int⟩ := hasDerivAt_integral_of_dominated_loc_of_lip
    (Ioo_mem_nhds (neg_lt_zero.mpr hr) hr)
    (Filter.Eventually.of_forall fun ε ↦ (hΦ_cont ε).aestronglyMeasurable)
    (continuous_integrable_of_compact (hΦ_cont 0)) hΦ'_cont.aestronglyMeasurable hΦ_lip
    (integrable_const C) (Filter.Eventually.of_forall fun y ↦
      (((hgrad_deriv ρ η hρ hη y).norm_sq).mul
        (((hasDerivAt_id (0 : ℝ)).mul_const (η y)).const_add (ρ y))).congr_deriv (by
          dsimp only [Φ', ψ, vol]; simp only [id_eq, zero_mul, add_zero, one_mul]))
  change HasDerivAt (fun ε ↦ (1 / 2 : ℝ) * ∫ y, Φ ε y ∂vol) _ 0
  refine (hderiv_int.const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hΦ'_split : ∫ y, Φ' y ∂vol =
      (2 * ∫ y, inner ℝ (TauCeti.Manifold.mgradient I (dF ρ) y)
        (TauCeti.Manifold.mgradient I ψ y) * ρ y ∂vol) +
        ∫ y, ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * η y ∂vol := by
    have h1 : Integrable (fun y ↦ 2 * inner ℝ (TauCeti.Manifold.mgradient I (dF ρ) y)
        (TauCeti.Manifold.mgradient I ψ y) * ρ y) vol :=
      continuous_integrable_of_compact
        (((TauCeti.Manifold.continuous_inner_mgradient
          (hdFρ.of_le (by norm_num)) hψ_sm).const_mul 2).fun_mul hρ.continuous)
    have h2 : Integrable (fun y ↦
        ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * η y) vol :=
      continuous_integrable_of_compact (hgrad0_cont.fun_mul hη.continuous)
    dsimp only [Φ']
    rw [integral_add h1 h2, ← integral_const_mul]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  have hibp : ∫ y, inner ℝ (TauCeti.Manifold.mgradient I (dF ρ) y)
      (TauCeti.Manifold.mgradient I ψ y) * ρ y ∂vol =
      -∫ y, ψ y * TauCeti.Manifold.divergence I X y ∂vol := by
    have hIBP := TauCeti.Manifold.integral_mul_divergence hψ_sm
      (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _)) hX_sm
    simp_rw [← TauCeti.Manifold.inner_mgradient_right] at hIBP
    have hmv : ∫ y, inner ℝ (TauCeti.Manifold.mgradient I (dF ρ) y)
        (TauCeti.Manifold.mgradient I ψ y) * ρ y ∂vol =
        ∫ y, inner ℝ (X y) (TauCeti.Manifold.mgradient I ψ y) ∂vol :=
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [X, real_inner_smul_left]; rw [real_inner_comm]; ring)
    have hneg : -∫ y, ψ y * TauCeti.Manifold.divergence I X y ∂vol =
        ∫ y, inner ℝ (X y) (TauCeti.Manifold.mgradient I ψ y) ∂vol := by
      dsimp only [vol] at hIBP ⊢; rw [hIBP, neg_neg]
    exact hmv.trans hneg.symm
  have hfubini : ∫ y, ψ y * TauCeti.Manifold.divergence I X y ∂vol =
      ∫ x, η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol ∂vol := by
    have hprod_int : Integrable
        (Function.uncurry fun y x ↦ (d2F ρ x y * η x) * TauCeti.Manifold.divergence I X y)
        (vol.prod vol) :=
      continuous_integrable_prod_of_compact (μ := vol)
        (((hd2F_cont ρ hρ).comp continuous_swap |>.mul (hη.continuous.comp continuous_snd)).mul
          (hdiv_cont.comp continuous_fst))
    calc ∫ y, ψ y * TauCeti.Manifold.divergence I X y ∂vol
        = ∫ y, ∫ x, (d2F ρ x y * η x) * TauCeti.Manifold.divergence I X y ∂vol ∂vol :=
          integral_congr_ae (Filter.Eventually.of_forall fun y ↦ (integral_mul_const _ _).symm)
      _ = ∫ x, ∫ y, (d2F ρ x y * η x) * TauCeti.Manifold.divergence I X y ∂vol ∂vol :=
          integral_integral_swap hprod_int
      _ = ∫ x, η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol ∂vol :=
          integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
            dsimp only; rw [← integral_const_mul]
            exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring))
  have h1_int : Integrable (fun x ↦
      η x * ((1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2)) vol :=
    continuous_integrable_of_compact
      (hη.continuous.fun_mul (hgrad0_cont.const_mul (1 / 2 : ℝ)))
  have h2_int : Integrable (fun x ↦
      η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol) vol :=
    continuous_integrable_of_compact
      (hη.continuous.fun_mul (continuous_parametric_integral_of_compactSpace
        (f := fun x y ↦ d2F ρ x y * TauCeti.Manifold.divergence I X y)
        ((hd2F_cont ρ hρ).fun_mul (hdiv_cont.comp continuous_snd))))
  rw [hΦ'_split, hibp, hfubini]
  have h1' : (1 / 2 : ℝ) * ∫ y, ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * η y ∂vol =
      ∫ x, η x * ((1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2) ∂vol := by
    rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
  calc (1 / 2 : ℝ) *
        (2 * -∫ x, η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol ∂vol +
          ∫ y, ‖TauCeti.Manifold.mgradient I (dF ρ) y‖ ^ 2 * η y ∂vol)
      = ∫ x, η x * ((1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2) ∂vol -
          ∫ x, η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol ∂vol := by
        rw [← h1']; ring
    _ = ∫ x, (η x * ((1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (dF ρ) x‖ ^ 2) -
          η x * ∫ y, d2F ρ x y * TauCeti.Manifold.divergence I X y ∂vol) ∂vol :=
        (integral_sub h1_int h2_int).symm
    _ = ∫ x, η x * kineticPotentialVariation I dF d2F ρ x ∂vol :=
        integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
          simp only [kineticPotentialVariation_def, X]; ring)

/-- Wasserstein gradient flow PDE (`\eqref{D-1}`) on a compact Riemannian manifold `M`. -/
structure SolvesWassersteinGradientFlow (dF : (M → ℝ) → M → ℝ) (ρ : ℝ → M → ℝ) : Prop where
  deriv_rho : ∀ t ≥ 0, ∀ x : M, HasDerivAt (fun s ↦ ρ s x)
    (TauCeti.Manifold.divergence I
      (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (dF (ρ t)) y) x) t

/-- Wasserstein Hamiltonian PDE system (`\eqref{D-2}`) on a compact Riemannian manifold `M`. -/
structure SolvesWassersteinHamiltonian
    (dF dHkin : (M → ℝ) → M → ℝ) (ρ S : ℝ → M → ℝ) : Prop where
  isVar : IsL2FirstVariation I (kineticPotential I dF) dHkin
  deriv_rho : ∀ t ≥ 0, ∀ x : M, HasDerivAt (fun s ↦ ρ s x)
    (-TauCeti.Manifold.divergence I (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (S t) y) x) t
  deriv_S : ∀ t ≥ 0, ∀ x : M, HasDerivAt (fun s ↦ S s x)
    (dHkin (ρ t) x - (1 / 2 : ℝ) * ‖TauCeti.Manifold.mgradient I (S t) x‖ ^ 2) t

/-- **Lemma A.2**: if `ρ` solves `\eqref{D-1}` and `S t x = -δF(ρ t)(x)`,
then `(ρ, S)` solves `\eqref{D-2}` (computing the `L²` first variation via
`isL2FirstVariation_kineticPotential`) and satisfies `S 0 = -δF(ρ 0)`. -/
theorem lemma_A2
    {dF : (M → ℝ) → M → ℝ} {d2F : (M → ℝ) → M → M → ℝ} {ρ S : ℝ → M → ℝ}
    (hflow : SolvesWassersteinGradientFlow I dF ρ)
    (hS : ∀ t : ℝ, ∀ x : M, S t x = -dF (ρ t) x)
    (hρ_smooth : ∀ t ≥ 0, ContMDiff I 𝓘(ℝ) 2 (ρ t))
    (hdF_smooth : ∀ σ, ContMDiff I 𝓘(ℝ) 2 σ → ContMDiff I 𝓘(ℝ) 2 (dF σ))
    (hd2F_cont : ∀ σ, ContMDiff I 𝓘(ℝ) 2 σ → Continuous (fun p : M × M ↦ d2F σ p.1 p.2))
    (hψ_smooth : ∀ σ η, ContMDiff I 𝓘(ℝ) 2 σ → ContMDiff I 𝓘(ℝ) 2 η →
      ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ∫ x, d2F σ x y * η x ∂TauCeti.riemannianVolume I M))
    (hgrad_deriv : ∀ σ η, ContMDiff I 𝓘(ℝ) 2 σ → ContMDiff I 𝓘(ℝ) 2 η → ∀ y : M,
      HasDerivAt (fun ε : ℝ ↦ TauCeti.Manifold.mgradient I (dF (fun z ↦ σ z + ε * η z)) y)
        (TauCeti.Manifold.mgradient I
          (fun z ↦ ∫ x, d2F σ x z * η x ∂TauCeti.riemannianVolume I M) y) 0)
    (hgrad_lip : ∀ σ η, ContMDiff I 𝓘(ℝ) 2 σ → ContMDiff I 𝓘(ℝ) 2 η →
      ∃ r > 0, ∃ K : ℝ, ∀ ε₁ ∈ Ioo (-r) r, ∀ ε₂ ∈ Ioo (-r) r, ∀ y : M,
        ‖TauCeti.Manifold.mgradient I (dF (fun z ↦ σ z + ε₁ * η z)) y -
          TauCeti.Manifold.mgradient I (dF (fun z ↦ σ z + ε₂ * η z)) y‖ ≤ K * |ε₁ - ε₂|)
    (hdF_chain : ∀ t ≥ 0, ∀ x : M,
      HasDerivAt (fun s ↦ dF (ρ s) x)
        (∫ y, d2F (ρ t) x y * TauCeti.Manifold.divergence I
          (fun z ↦ ρ t z • TauCeti.Manifold.mgradient I (dF (ρ t)) z) y
          ∂TauCeti.riemannianVolume I M) t) :
    SolvesWassersteinHamiltonian I dF (kineticPotentialVariation I dF d2F) ρ S ∧
      (∀ x : M, S 0 x = -dF (ρ 0) x) := by
  have hisVar := isL2FirstVariation_kineticPotential I hdF_smooth hd2F_cont hψ_smooth
    hgrad_deriv hgrad_lip
  have hS_grad : ∀ t x,
      TauCeti.Manifold.mgradient I (S t) x = -TauCeti.Manifold.mgradient I (dF (ρ t)) x :=
    fun t x ↦ by rw [show S t = -dF (ρ t) from funext (hS t)]; exact TauCeti.Manifold.mgradient_neg
  refine ⟨⟨hisVar, fun t ht x ↦ ?_, fun t ht x ↦ ?_⟩, hS 0⟩
  · refine (hflow.deriv_rho t ht x).congr_deriv ?_
    have hfield : (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (S t) y) =
        (-1 : ℝ) • (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (dF (ρ t)) y) :=
      funext fun y ↦ by simp [hS_grad t y]
    have hX_diff : MDifferentiableAt I I.tangent
        (fun y ↦ (⟨y, (ρ t y • TauCeti.Manifold.mgradient I (dF (ρ t)) y)⟩ :
          TangentBundle I M)) x := by
      have : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
      exact ((hρ_smooth t ht x).mdifferentiableAt (by norm_num)).smul_section
        (TauCeti.Manifold.mdifferentiable_mgradient (I := I)
          (hdF_smooth (ρ t) (hρ_smooth t ht)) x)
    rw [hfield, TauCeti.Manifold.divergence_smul I (-1 : ℝ) _ x hX_diff]; ring
  · rw [show (fun s ↦ S s x) = fun s ↦ -dF (ρ s) x from funext fun s ↦ hS s x]
    refine ((hdF_chain t ht x).neg).congr_deriv ?_
    simp only [kineticPotentialVariation_def, hS_grad t x, norm_neg]; ring

end LemmaA2

section SphereA2Instantiation

/-- Swarm-sphere quadratic interaction energy on `𝕊²` (`\eqref{D-2-2}`):
`𝒱(ρ) = (κ/2) ∬ ‖x - y‖² ρ(x) ρ(y) dV(x) dV(y)`. -/
noncomputable def sphereSwarmPotential (κ : ℝ)
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) : ℝ :=
  (κ / 2 : ℝ) * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * (ρ x * ρ y)
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

lemma sphereSwarmPotential_def (κ : ℝ) (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    sphereSwarmPotential κ ρ = (κ / 2 : ℝ) * ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * (ρ x * ρ y)
        ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
        ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [sphereSwarmPotential]

/-- First variation of `sphereSwarmPotential`: `δ𝒱(ρ)(x) = κ ∫ ‖x - y‖² ρ(y) dV(y)`. -/
noncomputable def sphereSwarmFirstVar (κ : ℝ)
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  κ * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * ρ y
    ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

lemma sphereSwarmFirstVar_def (κ : ℝ) (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereSwarmFirstVar κ ρ x = κ * ∫ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * ρ y
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
  rw [sphereSwarmFirstVar]

/-- Second variation kernel of `sphereSwarmPotential`: `δ²𝒱(ρ)(x, y) = κ ‖x - y‖²`. -/
noncomputable def sphereSwarmSecondVar (κ : ℝ)
    (_ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : ℝ :=
  κ * ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2

lemma sphereSwarmSecondVar_def (κ : ℝ) (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (x y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereSwarmSecondVar κ ρ x y =
      κ * ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
  rw [sphereSwarmSecondVar]

private lemma sphere_inv_totalVol_integral :
    ∫ _ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (TauCeti.riemannianTotalVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))⁻¹
      ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = 1 := by
  have : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have hV_pos := TauCeti.riemannianTotalVolume_pos (I := 𝓡 2)
    (M := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
  rw [integral_const, smul_eq_mul, ← TauCeti.riemannianTotalVolume_def, mul_inv_cancel₀ hV_pos.ne']

private lemma sphereSwarmFirstVar_contMDiff (κ : ℝ)
    (ρ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) (hρ : Continuous ρ) :
    ContMDiff (𝓡 2) 𝓘(ℝ) 2 (sphereSwarmFirstVar κ ρ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let vol := TauCeti.riemannianVolume (𝓡 2) S2
  let m1 : EuclideanSpace ℝ (Fin 3) := ∫ y : S2, ρ y • (y : EuclideanSpace ℝ (Fin 3)) ∂vol
  have hint_ρ : Integrable ρ vol := continuous_integrable_of_compact hρ
  have hint_m1 : Integrable (fun y : S2 ↦ ρ y • (y : EuclideanSpace ℝ (Fin 3))) vol :=
    integrableOn_univ.mp ((hρ.smul continuous_subtype_val).continuousOn.integrableOn_compact
      isCompact_univ)
  have heq : sphereSwarmFirstVar κ ρ = fun x : S2 ↦ κ * (2 * (∫ y : S2, ρ y ∂vol) -
      2 * inner ℝ m1 (x : EuclideanSpace ℝ (Fin 3))) := funext fun x ↦ by
    rw [sphereSwarmFirstVar_def]
    have hterm : (fun y : S2 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * ρ y) =
        fun y : S2 ↦ 2 * ρ y - 2 * inner ℝ (x : EuclideanSpace ℝ (Fin 3))
          (ρ y • (y : EuclideanSpace ℝ (Fin 3))) := funext fun y ↦ by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2,
        real_inner_smul_right]; ring
    have h1 : Integrable (fun y : S2 ↦ 2 * ρ y) vol := hint_ρ.const_mul 2
    have h2 : Integrable (fun y : S2 ↦
        2 * inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (ρ y • (y : EuclideanSpace ℝ (Fin 3)))) vol :=
      ((innerSL ℝ (x : EuclideanSpace ℝ (Fin 3))).integrable_comp hint_m1).const_mul 2
    have hlin : ∫ y : S2, inner ℝ (x : EuclideanSpace ℝ (Fin 3))
        (ρ y • (y : EuclideanSpace ℝ (Fin 3))) ∂vol =
        inner ℝ m1 (x : EuclideanSpace ℝ (Fin 3)) := by
      rw [real_inner_comm]
      exact (innerSL ℝ (x : EuclideanSpace ℝ (Fin 3))).integral_comp_comm hint_m1
    rw [hterm, integral_sub h1 h2, integral_const_mul, integral_const_mul, hlin]
  rw [heq]
  exact contMDiff_const.mul (contMDiff_const.sub (contMDiff_const.mul
    ((innerSL ℝ m1).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top))))

private lemma sphereSwarmFirstVar_add_smul (κ : ℝ)
    {ρ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hρ : Continuous ρ) (hη : Continuous η) (ε : ℝ) :
    sphereSwarmFirstVar κ (fun z ↦ ρ z + ε * η z) =
      sphereSwarmFirstVar κ ρ + ε • sphereSwarmFirstVar κ η := by
  ext x; simp only [sphereSwarmFirstVar_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hint : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ, Continuous f →
      Integrable (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * f z)
        (TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :=
    fun f hf ↦ continuous_integrable_of_compact
      (((continuous_const.sub continuous_subtype_val).norm.pow 2).mul hf)
  rw [show (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * (ρ z + ε * η z)) =
      fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * ρ z +
        ε * (‖(x : EuclideanSpace ℝ (Fin 3)) - (z : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * η z) from
      funext fun z ↦ by ring,
    integral_add (hint ρ hρ) ((hint η hη).const_mul _), integral_const_mul]; ring

/-- `sphereSwarmFirstVar κ` is the genuine `L²` first variation of `sphereSwarmPotential κ`. -/
theorem isL2FirstVariation_sphereSwarmPotential (κ : ℝ) :
    IsL2FirstVariation (𝓡 2) (sphereSwarmPotential κ) (sphereSwarmFirstVar κ) := by
  intro ρ η hρ hη; let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  let vol := TauCeti.riemannianVolume (𝓡 2) S2
  let k : S2 → S2 → ℝ := fun x y ↦
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2
  have hk_cont : Continuous (Function.uncurry k) :=
    ((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2
  have hI : ∀ f g : S2 → ℝ, Continuous f → Continuous g →
      Integrable (fun p : S2 × S2 ↦ k p.1 p.2 * (f p.1 * g p.2)) (vol.prod vol) :=
    fun f g hf hg ↦ continuous_integrable_prod_of_compact
      (hk_cont.mul ((hf.comp continuous_fst).mul (hg.comp continuous_snd)))
  have hsym : ∫ p : S2 × S2, k p.1 p.2 * (ρ p.1 * η p.2) ∂(vol.prod vol) =
      ∫ p : S2 × S2, k p.1 p.2 * (η p.1 * ρ p.2) ∂(vol.prod vol) := by
    rw [integral_prod _ (hI ρ η hρ.continuous hη.continuous),
      integral_prod_symm _ (hI η ρ hη.continuous hρ.continuous)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦
      integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by
        simp only [k]; rw [norm_sub_rev]; ring))
  let I00 := ∫ p : S2 × S2, k p.1 p.2 * (ρ p.1 * ρ p.2) ∂(vol.prod vol)
  let I10 := ∫ p : S2 × S2, k p.1 p.2 * (η p.1 * ρ p.2) ∂(vol.prod vol)
  let I11 := ∫ p : S2 × S2, k p.1 p.2 * (η p.1 * η p.2) ∂(vol.prod vol)
  have hpoly : (fun ε : ℝ ↦ sphereSwarmPotential κ (fun y ↦ ρ y + ε * η y)) =
      fun ε ↦ (κ / 2 : ℝ) * I00 + ε * (κ * I10) + ε ^ 2 * ((κ / 2 : ℝ) * I11) := funext fun ε ↦ by
    have hprod : ∫ x : S2, ∫ y : S2, k x y * ((ρ x + ε * η x) * (ρ y + ε * η y)) ∂vol ∂vol =
        ∫ p : S2 × S2, k p.1 p.2 * ((ρ p.1 + ε * η p.1) * (ρ p.2 + ε * η p.2)) ∂(vol.prod vol) :=
      (integral_prod _ (hI _ _ (hρ.continuous.add (continuous_const.mul hη.continuous))
        (hρ.continuous.add (continuous_const.mul hη.continuous)))).symm
    rw [sphereSwarmPotential_def]; change (κ / 2 : ℝ) * (∫ x : S2, ∫ y : S2,
      k x y * ((ρ x + ε * η x) * (ρ y + ε * η y)) ∂vol ∂vol) = _; rw [hprod]
    have h00 := hI ρ ρ hρ.continuous hρ.continuous
    have h01' : Integrable (fun p : S2 × S2 ↦ ε * (k p.1 p.2 * (ρ p.1 * η p.2))) (vol.prod vol) :=
      (hI ρ η hρ.continuous hη.continuous).const_mul ε
    have h10' : Integrable (fun p : S2 × S2 ↦ ε * (k p.1 p.2 * (η p.1 * ρ p.2))) (vol.prod vol) :=
      (hI η ρ hη.continuous hρ.continuous).const_mul ε
    have h11' : Integrable (fun p : S2 × S2 ↦ ε ^ 2 * (k p.1 p.2 * (η p.1 * η p.2)))
        (vol.prod vol) := (hI η η hη.continuous hη.continuous).const_mul (ε ^ 2)
    have h01_10 : Integrable (fun p : S2 × S2 ↦
        ε * (k p.1 p.2 * (ρ p.1 * η p.2)) + ε * (k p.1 p.2 * (η p.1 * ρ p.2)))
        (vol.prod vol) := h01'.add h10'
    have h00_01_10 : Integrable (fun p : S2 × S2 ↦
        k p.1 p.2 * (ρ p.1 * ρ p.2) +
          (ε * (k p.1 p.2 * (ρ p.1 * η p.2)) + ε * (k p.1 p.2 * (η p.1 * ρ p.2))))
        (vol.prod vol) := h00.add h01_10
    have hexp : (fun p : S2 × S2 ↦ k p.1 p.2 * ((ρ p.1 + ε * η p.1) * (ρ p.2 + ε * η p.2))) =
        fun p ↦ (k p.1 p.2 * (ρ p.1 * ρ p.2) +
          (ε * (k p.1 p.2 * (ρ p.1 * η p.2)) + ε * (k p.1 p.2 * (η p.1 * ρ p.2)))) +
          ε ^ 2 * (k p.1 p.2 * (η p.1 * η p.2)) := funext fun p ↦ by ring
    rw [hexp, integral_add h00_01_10 h11', integral_add h00 h01_10,
      integral_add h01' h10', integral_const_mul, integral_const_mul, integral_const_mul, hsym]
    change (κ / 2 : ℝ) * (I00 + (ε * I10 + ε * I10) + ε ^ 2 * I11) = _; ring
  have hB : ∫ x : S2, η x * sphereSwarmFirstVar κ ρ x ∂vol = κ * I10 := by
    simp only [I10, integral_prod _ (hI η ρ hη.continuous hρ.continuous), ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [sphereSwarmFirstVar_def, ← integral_const_mul, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by simp only [k]; ring)
  rw [hpoly, hB]
  exact (((hasDerivAt_const (0 : ℝ) ((κ / 2 : ℝ) * I00)).add
    ((hasDerivAt_id (0 : ℝ)).mul_const (κ * I10))).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((κ / 2 : ℝ) * I11))).congr_deriv (by simp)

private lemma sphereSwarm_secondVar_integral (κ : ℝ)
    (σ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ) :
    (fun z : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ∫ x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphereSwarmSecondVar κ σ x z * η x
        ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      sphereSwarmFirstVar κ η := funext fun z ↦ by
  simp only [sphereSwarmSecondVar_def, sphereSwarmFirstVar_def]; rw [← integral_const_mul]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by
    dsimp only; rw [norm_sub_rev]; ring)

private lemma sphereSwarm_mgradient_linear (κ : ℝ)
    {ρ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ} (hρ : Continuous ρ) (hη : Continuous η)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (ε : ℝ) :
    TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ (fun z ↦ ρ z + ε * η z)) y =
      TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ ρ) y +
        ε • TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ η) y := by
  rw [sphereSwarmFirstVar_add_smul κ hρ hη ε, TauCeti.Manifold.mgradient_add
    ((sphereSwarmFirstVar_contMDiff κ ρ hρ).mdifferentiable (by norm_num))
    (((sphereSwarmFirstVar_contMDiff κ η hη).mdifferentiable (by norm_num)).const_smul ε),
    TauCeti.Manifold.mgradient_smul]; rfl

private lemma sphereSwarm_mgradient_deriv (κ : ℝ)
    {σ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hσ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 σ) (hη : ContMDiff (𝓡 2) 𝓘(ℝ) 2 η)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    HasDerivAt (fun ε : ℝ ↦
        TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ (fun z ↦ σ z + ε * η z)) y)
      (TauCeti.Manifold.mgradient (𝓡 2) (fun z ↦ ∫ x, sphereSwarmSecondVar κ σ x z * η x
        ∂TauCeti.riemannianVolume (𝓡 2) (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) y) 0 := by
  simp_rw [sphereSwarm_mgradient_linear κ hσ.continuous hη.continuous y,
    sphereSwarm_secondVar_integral κ σ η]
  let gσ : TangentSpace (𝓡 2) y := TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ σ) y
  let gη : TangentSpace (𝓡 2) y := TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ η) y
  exact ((hasDerivAt_const (0 : ℝ) gσ).add
    ((hasDerivAt_id (0 : ℝ)).smul_const gη)).congr_deriv (by simp [gη])

private lemma sphereSwarm_grad_lip (κ : ℝ)
    {ρ η : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ) 2 ρ) (hη : ContMDiff (𝓡 2) 𝓘(ℝ) 2 η) :
    ∃ r > 0, ∃ K : ℝ, ∀ ε₁ ∈ Ioo (-r) r, ∀ ε₂ ∈ Ioo (-r) r,
      ∀ y : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖TauCeti.Manifold.mgradient (𝓡 2)
            (sphereSwarmFirstVar κ (fun z ↦ ρ z + ε₁ * η z)) y -
          TauCeti.Manifold.mgradient (𝓡 2)
            (sphereSwarmFirstVar κ (fun z ↦ ρ z + ε₂ * η z)) y‖ ≤ K * |ε₁ - ε₂| := by
  obtain ⟨K, hK⟩ := isCompact_univ.bddAbove_image
    (TauCeti.Manifold.continuous_norm_mgradient
      ((sphereSwarmFirstVar_contMDiff κ η hη.continuous).of_le (by norm_num))).continuousOn
  refine ⟨1, zero_lt_one, max K 0, fun ε₁ _ ε₂ _ y ↦ ?_⟩
  rw [sphereSwarm_mgradient_linear κ hρ.continuous hη.continuous y ε₁,
    sphereSwarm_mgradient_linear κ hρ.continuous hη.continuous y ε₂,
    add_sub_add_left_eq_sub, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
  exact mul_le_mul_of_nonneg_right ((hK ⟨y, mem_univ y, rfl⟩).trans (le_max_left _ _))
    (abs_nonneg _)

/-- Instantiation of `isL2FirstVariation_kineticPotential` on `𝕊²` for `sphereSwarmPotential κ`. -/
theorem isL2FirstVariation_kineticPotential_sphereSwarm (κ : ℝ) :
    IsL2FirstVariation (𝓡 2)
      (kineticPotential (𝓡 2) (sphereSwarmFirstVar κ))
      (kineticPotentialVariation (𝓡 2) (sphereSwarmFirstVar κ) (sphereSwarmSecondVar κ)) :=
  isL2FirstVariation_kineticPotential (𝓡 2)
    (fun ρ hρ ↦ sphereSwarmFirstVar_contMDiff κ ρ hρ.continuous)
    (fun _ _ ↦ continuous_const.mul (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2))
    (fun ρ η _ hη ↦ by
      rw [sphereSwarm_secondVar_integral κ ρ η]
      exact (sphereSwarmFirstVar_contMDiff κ η hη.continuous).of_le (by norm_num))
    (fun _ _ hσ hη y ↦ sphereSwarm_mgradient_deriv κ hσ hη y)
    (fun _ _ hρ hη ↦ sphereSwarm_grad_lip κ hρ hη)

/-- Non-vacuity witness on the round sphere `𝕊²`: the uniform probability density
`ρ(t, x) = Vol(𝕊²)⁻¹` is a stationary solution of `\eqref{D-1}` for `sphereSwarmPotential κ`,
inducing a genuine solution `(ρ, S)` of `\eqref{D-2}` via `lemma_A2`. -/
theorem lemma_A2_sphere_stationary (κ : ℝ) :
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let vol := TauCeti.riemannianVolume (𝓡 2) S2
    let c : ℝ := (TauCeti.riemannianTotalVolume (𝓡 2) S2)⁻¹
    let ρ : ℝ → S2 → ℝ := fun _ _ ↦ c
    let S : ℝ → S2 → ℝ := fun t x ↦ -sphereSwarmFirstVar κ (ρ t) x
    (∫ x : S2, ρ 0 x ∂vol = 1) ∧
      SolvesWassersteinGradientFlow (𝓡 2) (sphereSwarmFirstVar κ) ρ ∧
      SolvesWassersteinHamiltonian (𝓡 2) (sphereSwarmFirstVar κ)
        (kineticPotentialVariation (𝓡 2) (sphereSwarmFirstVar κ) (sphereSwarmSecondVar κ))
        ρ S ∧
      (∀ x : S2, S 0 x = -sphereSwarmFirstVar κ (ρ 0) x) := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp [S2]⟩⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let vol := TauCeti.riemannianVolume (𝓡 2) S2
  let c : ℝ := (TauCeti.riemannianTotalVolume (𝓡 2) S2)⁻¹
  let ρ : ℝ → S2 → ℝ := fun _ _ ↦ c
  let S : ℝ → S2 → ℝ := fun t x ↦ -sphereSwarmFirstVar κ (ρ t) x
  have hV_pos := TauCeti.riemannianTotalVolume_pos (I := 𝓡 2) (M := S2)
  have hint_coe : ∫ y : S2, (y : EuclideanSpace ℝ (Fin 3)) ∂vol = 0 := by
    let Φ := (_root_.LinearIsometryEquiv.neg ℝ).unitSphereRiemannianIsometry
      (E := EuclideanSpace ℝ (Fin 3)) (F := EuclideanSpace ℝ (Fin 3)) (n := 2) (k := 2)
    have hmp : MeasurePreserving Φ.toDiffeomorph.toHomeomorph vol vol :=
      Φ.measurePreserving_riemannianVolume
    have heq : ∫ y : S2, (y : EuclideanSpace ℝ (Fin 3)) ∂vol =
        ∫ y : S2, (Φ y : EuclideanSpace ℝ (Fin 3)) ∂vol :=
      (hmp.integral_comp Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
        (fun y : S2 ↦ (y : EuclideanSpace ℝ (Fin 3)))).symm
    have hneg : (fun y : S2 ↦ (Φ y : EuclideanSpace ℝ (Fin 3))) =
        fun y : S2 ↦ -(y : EuclideanSpace ℝ (Fin 3)) := funext fun y ↦
      LinearIsometryEquiv.coe_unitSphereRiemannianIsometry_apply _ y
    rw [hneg, integral_neg, ← add_eq_zero_iff_eq_neg, ← two_smul ℝ] at heq
    exact (smul_eq_zero.mp heq).resolve_left (by norm_num)
  have hdV_const : ∀ t, sphereSwarmFirstVar κ (ρ t) = fun _ ↦ 2 * κ := fun t ↦ funext fun x ↦ by
    simp only [sphereSwarmFirstVar_def]
    have hterm : (fun y : S2 ↦
        ‖(x : EuclideanSpace ℝ (Fin 3)) - (y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 * ρ t y) =
        fun y : S2 ↦ 2 * c - 2 * c * inner ℝ (x : EuclideanSpace ℝ (Fin 3))
          (y : EuclideanSpace ℝ (Fin 3)) := funext fun y ↦ by
      rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]
      dsimp only [ρ]; ring
    have hint_y : Integrable (fun y : S2 ↦ (y : EuclideanSpace ℝ (Fin 3))) vol :=
      integrableOn_univ.mp (continuous_subtype_val.continuousOn.integrableOn_compact isCompact_univ)
    have hin : ∫ y : S2, inner ℝ (x : EuclideanSpace ℝ (Fin 3))
        (y : EuclideanSpace ℝ (Fin 3)) ∂vol = 0 := by
      have happ := (innerSL ℝ (x : EuclideanSpace ℝ (Fin 3))).integral_comp_comm hint_y
      rw [hint_coe, map_zero] at happ
      simpa only [innerSL_apply_apply] using happ
    have hint_in : Integrable (fun y : S2 ↦
        2 * c * inner ℝ (x : EuclideanSpace ℝ (Fin 3)) (y : EuclideanSpace ℝ (Fin 3))) vol := by
      simpa only [innerSL_apply_apply] using
        ((innerSL ℝ (x : EuclideanSpace ℝ (Fin 3))).integrable_comp hint_y).const_mul (2 * c)
    rw [hterm, integral_sub (integrable_const _) hint_in,
      integral_const, integral_const_mul, hin, mul_zero, sub_zero, smul_eq_mul,
      ← TauCeti.riemannianTotalVolume_def]
    simp only [c]; field_simp [hV_pos.ne']
  have hfield0 : ∀ t, (fun z : S2 ↦ ρ t z •
      TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ (ρ t)) z) = 0 := fun t ↦
    funext fun z ↦ by
      rw [hdV_const t, TauCeti.Manifold.mgradient_const, Pi.zero_apply, smul_zero]
  have hflow : SolvesWassersteinGradientFlow (𝓡 2) (sphereSwarmFirstVar κ) ρ := ⟨fun t _ x ↦ by
    rw [hfield0 t, TauCeti.Manifold.divergence_zero]; exact hasDerivAt_const t c⟩
  have hA2 := lemma_A2 (𝓡 2) hflow (fun _ _ ↦ rfl) (fun _ _ ↦ contMDiff_const)
    (fun σ hσ ↦ sphereSwarmFirstVar_contMDiff κ σ hσ.continuous)
    (fun _ _ ↦ continuous_const.mul (((continuous_subtype_val.comp continuous_fst).sub
      (continuous_subtype_val.comp continuous_snd)).norm.pow 2))
    (fun σ η _ hη ↦ by
      rw [sphereSwarm_secondVar_integral κ σ η]
      exact (sphereSwarmFirstVar_contMDiff κ η hη.continuous).of_le (by norm_num))
    (fun _ _ hσ hη y ↦ sphereSwarm_mgradient_deriv κ hσ hη y)
    (fun _ _ hσ hη ↦ sphereSwarm_grad_lip κ hσ hη)
    (fun t _ x ↦ by
      have hdiv0 : (fun z : S2 ↦ ρ t z •
          TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ (ρ t)) z) = 0 := hfield0 t
      change HasDerivAt (fun s ↦ sphereSwarmFirstVar κ (ρ s) x)
        (∫ y, sphereSwarmSecondVar κ (ρ t) x y * TauCeti.Manifold.divergence (𝓡 2)
          (fun z : S2 ↦ ρ t z •
            TauCeti.Manifold.mgradient (𝓡 2) (sphereSwarmFirstVar κ (ρ t)) z) y
          ∂TauCeti.riemannianVolume (𝓡 2) S2) t
      simp_rw [hdiv0, TauCeti.Manifold.divergence_zero, mul_zero, integral_zero, hdV_const]
      exact hasDerivAt_const t (2 * κ))
  exact ⟨sphere_inv_totalVol_integral, hflow, hA2.1, hA2.2⟩

end SphereA2Instantiation

section LemmaA3

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [CompactSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Continuous generalized Hopf-Cole PDE system (`\eqref{D-3-1}`) on a compact Riemannian
manifold `M`. -/
structure SolvesManifoldHopfCole
    (ρ : ℝ → M → ℝ) (delta2F : ℝ → M → M → ℝ) (xi xiStar : ℝ → M → ℝ) : Prop where
  deriv_xi : ∀ t ≥ 0, ∀ x : M, HasDerivAt (fun s ↦ xi s x)
    (inner ℝ (TauCeti.Manifold.mgradient I (xi t) x)
        (TauCeti.Manifold.mgradient I (xiStar t) x) -
      ∫ u, delta2F t x u * TauCeti.Manifold.divergence I
        (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (xi t) y) u
        ∂TauCeti.riemannianVolume I M) t
  deriv_xiStar : ∀ t ≥ 0, ∀ x : M, HasDerivAt (fun s ↦ xiStar s x)
    (-inner ℝ (TauCeti.Manifold.mgradient I (xi t) x)
        (TauCeti.Manifold.mgradient I (xiStar t) x) +
      ∫ u, delta2F t x u * TauCeti.Manifold.divergence I
        (fun y ↦ ρ t y • TauCeti.Manifold.mgradient I (xiStar t) y) u
        ∂TauCeti.riemannianVolume I M) t

/-- **Lemma A.3**: if `ξ(0) ≡ 0` and `(ξ, ξ*)` solves `\eqref{D-3-1}` with
`C²` spatial regularity and continuous time-space coefficients on `[0, T]`, then `ξ(t, x) = 0`
for all `t ≥ 0` and `x ∈ M`. -/
theorem lemma_A3
    {ρ : ℝ → M → ℝ} {delta2F : ℝ → M → M → ℝ} {xi xiStar : ℝ → M → ℝ}
    (hsol : SolvesManifoldHopfCole I ρ delta2F xi xiStar)
    (hxi_smooth : ∀ t ≥ 0, ContMDiff I 𝓘(ℝ) 2 (xi t))
    (hxiStar_smooth : ∀ t ≥ 0, ContMDiff I 𝓘(ℝ) 2 (xiStar t))
    (hρ_smooth : ∀ t ≥ 0, ContMDiff I 𝓘(ℝ) 1 (ρ t))
    (hd2_smooth : ∀ t ≥ 0, ∀ x : M, ContMDiff I 𝓘(ℝ) 2 (fun u ↦ delta2F t x u))
    (hxi_cont : ContinuousOn (Function.uncurry xi) (Ici 0 ×ˢ univ))
    (hxi'_cont : ContinuousOn (fun p : ℝ × M ↦
      inner ℝ (TauCeti.Manifold.mgradient I (xi p.1) p.2)
        (TauCeti.Manifold.mgradient I (xiStar p.1) p.2) -
      ∫ u, delta2F p.1 p.2 u * TauCeti.Manifold.divergence I
        (fun y ↦ ρ p.1 y • TauCeti.Manifold.mgradient I (xi p.1) y) u
        ∂TauCeti.riemannianVolume I M) (Ici 0 ×ˢ univ))
    (hlap_cont : ContinuousOn (fun p : ℝ × M ↦
      TauCeti.Manifold.laplaceBeltrami I (xiStar p.1) p.2) (Ici 0 ×ˢ univ))
    (hK_cont : ContinuousOn (fun p : ℝ × M × M ↦
      TauCeti.Manifold.divergence I
        (fun y ↦ ρ p.1 y • TauCeti.Manifold.mgradient I (fun z ↦ delta2F p.1 p.2.1 z) y)
        p.2.2) (Ici 0 ×ˢ univ))
    (h0 : ∀ x : M, xi 0 x = 0) :
    ∀ t ≥ 0, ∀ x : M, xi t x = 0 := by
  let vol := TauCeti.riemannianVolume I M
  let A : ℝ → ℝ := fun t ↦ ∫ x, xi t x ^ 2 ∂vol
  have hA_zero : ∀ t ≥ 0, A t = 0 := fun t ht ↦ by
    let T : ℝ := max t 1
    let rhs : ℝ → M → ℝ := fun s x ↦
      inner ℝ (TauCeti.Manifold.mgradient I (xi s) x) (TauCeti.Manifold.mgradient I (xiStar s) x) -
      ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
        (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol
    let K : ℝ → M → M → ℝ := fun s x u ↦ TauCeti.Manifold.divergence I
      (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (fun z ↦ delta2F s x z) y) u
    have hsub : Icc 0 T ×ˢ (univ : Set M) ⊆ Ici 0 ×ˢ univ :=
      prod_mono Icc_subset_Ici_self Subset.rfl
    have hf_cont : ContinuousOn (Function.uncurry fun s x ↦ xi s x ^ 2) (Icc 0 T ×ˢ univ) :=
      (hxi_cont.mono hsub).pow 2
    have hf'_cont : ContinuousOn (Function.uncurry fun s x ↦ 2 * xi s x * rhs s x)
        (Icc 0 T ×ˢ univ) :=
      (continuousOn_const.mul (hxi_cont.mono hsub)).mul (hxi'_cont.mono hsub)
    have hf_deriv : ∀ x : M, ∀ s ∈ Icc 0 T,
        HasDerivAt (fun u ↦ xi u x ^ 2) (2 * xi s x * rhs s x) s := fun x s hs ↦
      ((hsol.deriv_xi s hs.1 x).pow 2).congr_deriv (by
        change 2 * xi s x ^ (2 - 1) * rhs s x = 2 * xi s x * rhs s x
        simp only [Nat.add_one_sub_one, pow_one])
    have hA_cont : ContinuousOn A (Icc 0 T) := by
      rw [continuousOn_iff_continuous_domRestrict]
      exact continuous_parametric_integral_of_compactSpace (μ := vol)
        ((continuousOn_iff_continuous_domRestrict.mp hf_cont).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd |>.subtype_mk
            fun p ↦ ⟨p.1.2, mem_univ _⟩))
    obtain ⟨M1, hM1⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
      ((hlap_cont.mono hsub).abs)
    obtain ⟨M2, hM2⟩ := (isCompact_Icc.prod isCompact_univ).bddAbove_image
      ((hK_cont.mono (prod_mono Icc_subset_Ici_self Subset.rfl)).abs)
    let C_T : ℝ := max M1 0 + 2 * max M2 0 * vol.real univ
    have hA_deriv : ∀ s ∈ Ico 0 T,
        HasDerivWithinAt A (2 * ∫ x, xi s x * rhs s x ∂vol) (Ici s) s := fun s hs ↦
      (hasDerivWithinAt_integral_of_continuousOn vol hf_cont hf'_cont hf_deriv hs).congr_deriv (by
        rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring))
    have hbound : ∀ s ∈ Ico 0 T, ‖2 * ∫ x, xi s x * rhs s x ∂vol‖ ≤ C_T * ‖A s‖ := fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1; have hsIcc : s ∈ Icc 0 T := ⟨hs.1, hs.2.le⟩
      have hIsM : IsManifold I (1 + 1) M := by rw [one_add_one_eq_two]; infer_instance
      have h1_int : Integrable (fun x ↦ xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
          (TauCeti.Manifold.mgradient I (xiStar s) x)) vol :=
        continuous_integrable_of_compact ((hxi_smooth s hs0).continuous.mul
          (TauCeti.Manifold.continuous_inner_mgradient ((hxi_smooth s hs0).of_le (by norm_num))
            ((hxiStar_smooth s hs0).of_le (by norm_num))))
      have h2_int : Integrable (fun x ↦ xi s x * ∫ u, delta2F s x u *
          TauCeti.Manifold.divergence I
            (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol) vol := by
        have hrhs_c : Continuous (rhs s) :=
          (continuousOn_iff_continuous_domRestrict.mp hxi'_cont).comp
            ((continuous_const.prodMk continuous_id).subtype_mk fun x ↦ ⟨hs0, mem_univ x⟩)
        rw [show (fun x ↦ xi s x * ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
              (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol) =
            fun x ↦ xi s x * (inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
              (TauCeti.Manifold.mgradient I (xiStar s) x) - rhs s x) from
          funext fun x ↦ by simp only [rhs]; ring]
        exact continuous_integrable_of_compact ((hxi_smooth s hs0).continuous.mul
          ((TauCeti.Manifold.continuous_inner_mgradient ((hxi_smooth s hs0).of_le (by norm_num))
            ((hxiStar_smooth s hs0).of_le (by norm_num))).sub hrhs_c))
      have hsplit : 2 * ∫ x, xi s x * rhs s x ∂vol =
          (2 * ∫ x, xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
            (TauCeti.Manifold.mgradient I (xiStar s) x) ∂vol) -
          2 * ∫ x, xi s x * ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
            (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol ∂vol := by
        rw [show (fun x ↦ xi s x * rhs s x) = fun x ↦
            xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
              (TauCeti.Manifold.mgradient I (xiStar s) x) -
            xi s x * ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
              (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol from
          funext fun x ↦ by simp only [rhs]; ring, integral_sub h1_int h2_int]; ring
      let I1 := 2 * ∫ x, xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
        (TauCeti.Manifold.mgradient I (xiStar s) x) ∂vol
      let I2 := 2 * ∫ x, xi s x * ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
        (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol ∂vol
      have hI1_eq : I1 =
          -∫ x, xi s x ^ 2 * TauCeti.Manifold.laplaceBeltrami I (xiStar s) x ∂vol := by
        have hgr : (fun x ↦ 2 * (xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
            (TauCeti.Manifold.mgradient I (xiStar s) x))) =
            fun x ↦ inner ℝ (TauCeti.Manifold.mgradient I (fun y ↦ xi s y ^ 2) x)
              (TauCeti.Manifold.mgradient I (xiStar s) x) := funext fun x ↦ by
          change _ = inner ℝ (TauCeti.Manifold.mgradient I ((fun z ↦ z ^ 2) ∘ xi s) x)
            (TauCeti.Manifold.mgradient I (xiStar s) x)
          rw [TauCeti.Manifold.mgradient_comp_hasDerivAt (f := xi s) (g := (· ^ 2))
            (by simpa using hasDerivAt_pow 2 (xi s x))
            ((hxi_smooth s hs0).mdifferentiableAt (by norm_num)), real_inner_smul_left]; ring
        have hlap := TauCeti.Manifold.integral_mul_laplaceBeltrami
          (((hxi_smooth s hs0).of_le (by norm_num)).pow 2)
          (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _))
          (hxiStar_smooth s hs0)
        dsimp only [vol]
        rw [show I1 = ∫ x, 2 * (xi s x * inner ℝ (TauCeti.Manifold.mgradient I (xi s) x)
            (TauCeti.Manifold.mgradient I (xiStar s) x)) ∂TauCeti.riemannianVolume I M by
          simp only [I1, integral_const_mul, vol], hgr]
        linarith [hlap]
      have hI1_bd : |I1| ≤ max M1 0 * A s := by
        rw [hI1_eq, abs_neg]
        have ha := continuous_integrable_of_compact (μ := vol)
          (((hxi_smooth s hs0).continuous.pow 2).mul
            (TauCeti.Manifold.continuous_laplaceBeltrami (hxiStar_smooth s hs0)))
        have hb := continuous_integrable_of_compact (μ := vol)
          (((hxi_smooth s hs0).continuous.pow 2).const_mul (max M1 0))
        calc |∫ x, xi s x ^ 2 * TauCeti.Manifold.laplaceBeltrami I (xiStar s) x ∂vol|
            ≤ ∫ x, |xi s x ^ 2 * TauCeti.Manifold.laplaceBeltrami I (xiStar s) x| ∂vol :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x, max M1 0 * xi s x ^ 2 ∂vol := integral_mono ha.abs hb fun x ↦ by
              rw [abs_mul, abs_of_nonneg (sq_nonneg _), mul_comm]
              exact mul_le_mul_of_nonneg_right
                ((hM1 ⟨(s, x), ⟨hsIcc, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)) (sq_nonneg _)
          _ = max M1 0 * A s := integral_const_mul _ _
      have hIBP_u : ∀ x : M, ∫ u, delta2F s x u * TauCeti.Manifold.divergence I
          (fun y ↦ ρ s y • TauCeti.Manifold.mgradient I (xi s) y) u ∂vol =
          ∫ u, xi s u * K s x u ∂vol := fun x ↦ by
        have hX1 : ContMDiff I I.tangent 1 (T% (fun y ↦ ρ s y •
            TauCeti.Manifold.mgradient I (xi s) y)) := (hρ_smooth s hs0).smul_section
          (TauCeti.Manifold.contMDiff_mgradient (n := 1)
            (by simpa only [one_add_one_eq_two] using hxi_smooth s hs0))
        have hX2 : ContMDiff I I.tangent 1 (T% (fun y ↦ ρ s y •
            TauCeti.Manifold.mgradient I (fun z ↦ delta2F s x z) y)) :=
          (hρ_smooth s hs0).smul_section (TauCeti.Manifold.contMDiff_mgradient (n := 1)
            (by simpa only [one_add_one_eq_two] using hd2_smooth s hs0 x))
        rw [TauCeti.Manifold.integral_mul_divergence ((hd2_smooth s hs0 x).of_le (by norm_num))
            (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _)) hX1,
          TauCeti.Manifold.integral_mul_divergence ((hxi_smooth s hs0).of_le (by norm_num))
            (HasCompactSupport.of_support_subset_isCompact isCompact_univ (Set.subset_univ _)) hX2]
        congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by
          simp only [map_smul, smul_eq_mul, ← TauCeti.Manifold.inner_mgradient_right,
            real_inner_comm])
      have hI2_bd : |I2| ≤ 2 * max M2 0 * vol.real univ * A s := by
        simp only [I2, hIBP_u]
        have hK_c : Continuous (fun p : M × M ↦ K s p.1 p.2) :=
          (continuousOn_iff_continuous_domRestrict.mp hK_cont).comp
            ((continuous_const.prodMk continuous_id).subtype_mk fun p ↦ ⟨hs0, mem_univ p⟩)
        have h_int_u : ∀ x : M, Integrable (fun u ↦ xi s u * K s x u) vol := fun x ↦
          continuous_integrable_of_compact ((hxi_smooth s hs0).continuous.mul
            (hK_c.comp (continuous_const.prodMk continuous_id)))
        have h_int_x := continuous_integrable_of_compact (μ := vol)
          ((hxi_smooth s hs0).continuous.mul (continuous_parametric_integral_of_compactSpace
            (μ := vol) (f := fun x u ↦ xi s u * K s x u)
            (((hxi_smooth s hs0).continuous.comp continuous_snd).mul hK_c)))
        have h_abs1 := continuous_integrable_of_compact (μ := vol)
          (hxi_smooth s hs0).continuous.abs
        have h_sq := continuous_integrable_of_compact (μ := vol)
          ((hxi_smooth s hs0).continuous.pow 2)
        have hinner_bd : ∀ x : M, |∫ u, xi s u * K s x u ∂vol| ≤
            max M2 0 * ∫ u, |xi s u| ∂vol := fun x ↦
          (abs_integral_le_integral_abs).trans <| (integral_mono (h_int_u x).abs
            (h_abs1.const_mul _) fun u ↦ by
              rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right
                ((hM2 ⟨(s, x, u), ⟨hsIcc, mem_univ (x, u)⟩, rfl⟩).trans (le_max_left _ _))
                (abs_nonneg _)).trans_eq (integral_const_mul _ _)
        calc |2 * ∫ x, xi s x * ∫ u, xi s u * K s x u ∂vol ∂vol|
            = 2 * |∫ x, xi s x * ∫ u, xi s u * K s x u ∂vol ∂vol| := by
              rw [abs_mul, abs_of_nonneg (by norm_num)]
          _ ≤ 2 * ∫ x, |xi s x * ∫ u, xi s u * K s x u ∂vol| ∂vol :=
              mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (by norm_num)
          _ ≤ 2 * ∫ x, (max M2 0 * ∫ u, |xi s u| ∂vol) * |xi s x| ∂vol :=
              mul_le_mul_of_nonneg_left (integral_mono h_int_x.abs (h_abs1.const_mul _) fun x ↦ by
                rw [abs_mul, mul_comm]
                exact mul_le_mul_of_nonneg_right (hinner_bd x) (abs_nonneg _)) (by norm_num)
          _ = 2 * max M2 0 * (∫ x, |xi s x| ∂vol) ^ 2 := by rw [integral_const_mul]; ring
          _ ≤ 2 * max M2 0 * (vol.real univ * A s) := mul_le_mul_of_nonneg_left
              (l1_sq_le_volume_mul_l2 vol h_sq h_abs1) (by positivity)
          _ = 2 * max M2 0 * vol.real univ * A s := by ring
      rw [hsplit, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (integral_nonneg fun x ↦ sq_nonneg _)]
      calc |I1 - I2| ≤ |I1| + |I2| := abs_sub _ _
        _ ≤ max M1 0 * A s + 2 * max M2 0 * vol.real univ * A s := add_le_add hI1_bd hI2_bd
        _ = C_T * A s := by simp only [C_T]; ring
    exact eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
      hA_cont hA_deriv (by simp [A, h0]) hbound t ⟨ht, le_max_left t 1⟩
  intro t ht x
  have hint := continuous_integrable_of_compact (μ := vol) ((hxi_smooth t ht).continuous.pow 2)
  have hae : (fun y ↦ xi t y ^ 2) =ᵐ[vol] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun y ↦ sq_nonneg _) hint).mp
      (hA_zero t ht)
  by_contra hne
  have hU_pos : 0 < vol {y | xi t y ≠ 0} :=
    (isOpen_ne.preimage (hxi_smooth t ht).continuous).measure_pos vol ⟨x, hne⟩
  have hU_zero : vol {y | xi t y ≠ 0} = 0 :=
    measure_mono_null (fun y hy ↦ pow_ne_zero 2 hy) hae
  exact absurd hU_pos (by simp [hU_zero])

/-- Non-vacuity witness for Lemma A.3 on the round sphere `𝕊²` with uniform probability
density `ρ(t, x) = Vol(𝕊²)⁻¹`, `δ²F(t, x, u) = ‖x - u‖²`, and constant `ξ* ≡ 1`. -/
theorem lemma_A3_sphere_witness :
    let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
    let vol := TauCeti.riemannianVolume (𝓡 2) S2
    let c : ℝ := (TauCeti.riemannianTotalVolume (𝓡 2) S2)⁻¹
    let ρ : ℝ → S2 → ℝ := fun _ _ ↦ c
    let delta2F : ℝ → S2 → S2 → ℝ := fun _ x u ↦
      ‖(x : EuclideanSpace ℝ (Fin 3)) - (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2
    let xi : ℝ → S2 → ℝ := fun _ _ ↦ 0
    let xiStar : ℝ → S2 → ℝ := fun _ _ ↦ 1
    (∫ x : S2, ρ 0 x ∂vol = 1) ∧
      SolvesManifoldHopfCole (𝓡 2) ρ delta2F xi xiStar ∧ ∀ t ≥ 0, ∀ x : S2, xi t x = 0 := by
  let S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
  have : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp [S2]⟩⟩
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
  let vol := TauCeti.riemannianVolume (𝓡 2) S2
  let c : ℝ := (TauCeti.riemannianTotalVolume (𝓡 2) S2)⁻¹
  let ρ : ℝ → S2 → ℝ := fun _ _ ↦ c
  let delta2F : ℝ → S2 → S2 → ℝ := fun _ x u ↦
    ‖(x : EuclideanSpace ℝ (Fin 3)) - (u : EuclideanSpace ℝ (Fin 3))‖ ^ 2
  let xi : ℝ → S2 → ℝ := fun _ _ ↦ 0
  let xiStar : ℝ → S2 → ℝ := fun _ _ ↦ 1
  have hsol : SolvesManifoldHopfCole (𝓡 2) ρ delta2F xi xiStar := by
    refine ⟨fun t _ x ↦ ?_, fun t _ x ↦ ?_⟩
    · have hg0 : TauCeti.Manifold.mgradient (𝓡 2) (xi t) = 0 :=
        TauCeti.Manifold.mgradient_const (I := 𝓡 2) 0
      have hf0 : (fun y : S2 ↦ (0 : TangentSpace (𝓡 2) y)) = 0 := rfl
      simp_rw [hg0, Pi.zero_apply, smul_zero, inner_zero_left, hf0,
        TauCeti.Manifold.divergence_zero, mul_zero, integral_zero, sub_zero]
      exact hasDerivAt_const t (0 : ℝ)
    · have hg0 : TauCeti.Manifold.mgradient (𝓡 2) (xiStar t) = 0 :=
        TauCeti.Manifold.mgradient_const (I := 𝓡 2) 1
      have hf0 : (fun y : S2 ↦ (0 : TangentSpace (𝓡 2) y)) = 0 := rfl
      simp_rw [hg0, Pi.zero_apply, smul_zero, inner_zero_right, neg_zero, hf0,
        TauCeti.Manifold.divergence_zero, mul_zero, integral_zero, add_zero]
      exact hasDerivAt_const t (1 : ℝ)
  have hcoord_sm : ∀ i : Fin 3, ContMDiff (𝓡 2) 𝓘(ℝ) 2
      (fun u : S2 ↦ (u : EuclideanSpace ℝ (Fin 3)) i) := fun i ↦
    (EuclideanSpace.proj i).contDiff.contMDiff.comp (contMDiff_coe_sphere.of_le le_top)
  have hd2_eq : ∀ t x, (fun u : S2 ↦ delta2F t x u) =
      (fun _ ↦ 2) +
        ((-2 * (x : EuclideanSpace ℝ (Fin 3)) 0) •
          (fun u : S2 ↦ (u : EuclideanSpace ℝ (Fin 3)) 0) +
        ((-2 * (x : EuclideanSpace ℝ (Fin 3)) 1) •
          (fun u : S2 ↦ (u : EuclideanSpace ℝ (Fin 3)) 1) +
         (-2 * (x : EuclideanSpace ℝ (Fin 3)) 2) •
          (fun u : S2 ↦ (u : EuclideanSpace ℝ (Fin 3)) 2))) := fun t x ↦ funext fun u ↦ by
    simp only [delta2F, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [norm_sub_sq_real, mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp u.2,
      PiLp.inner_apply, Fin.sum_univ_three]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  have hsm : ∀ (a : ℝ) {f : S2 → ℝ}, ContMDiff (𝓡 2) 𝓘(ℝ) 2 f →
      ContMDiff (𝓡 2) 𝓘(ℝ) 2 (a • f) := fun a {f} hf ↦ by
    change ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun u ↦ a * f u)
    exact contMDiff_const.mul hf
  have hd2_sm : ∀ t : ℝ, ∀ x : S2, ContMDiff (𝓡 2) 𝓘(ℝ) 2 (fun u ↦ delta2F t x u) := fun t x ↦ by
    rw [hd2_eq t x]
    exact contMDiff_const.add ((hsm _ (hcoord_sm 0)).add
      ((hsm _ (hcoord_sm 1)).add (hsm _ (hcoord_sm 2))))
  have hlap_d2 : ∀ t x u, TauCeti.Manifold.laplaceBeltrami (𝓡 2) (fun z ↦ delta2F t x z) u =
      ∑ i : Fin 3, (-2 * (x : EuclideanSpace ℝ (Fin 3)) i) *
        TauCeti.Manifold.laplaceBeltrami (𝓡 2)
          (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) i) u := fun t x u ↦ by
    have hs12 : ContMDiff (𝓡 2) 𝓘(ℝ) 2
        ((-2 * (x : EuclideanSpace ℝ (Fin 3)) 1) •
          (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) 1) +
         (-2 * (x : EuclideanSpace ℝ (Fin 3)) 2) •
          (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) 2)) :=
      (hsm _ (hcoord_sm 1)).add (hsm _ (hcoord_sm 2))
    have hs012 := (hsm (-2 * (x : EuclideanSpace ℝ (Fin 3)) 0) (hcoord_sm 0)).add hs12
    rw [hd2_eq t x, TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) contMDiff_const hs012,
      TauCeti.Manifold.laplaceBeltrami_const, zero_add,
      TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) (hsm _ (hcoord_sm 0)) hs12,
      TauCeti.Manifold.laplaceBeltrami_add (𝓡 2) (hsm _ (hcoord_sm 1)) (hsm _ (hcoord_sm 2)),
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) _ (hcoord_sm 0),
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) _ (hcoord_sm 1),
      TauCeti.Manifold.laplaceBeltrami_smul (𝓡 2) _ (hcoord_sm 2), Fin.sum_univ_three]; ring
  have hK_eq : (fun p : ℝ × S2 × S2 ↦ TauCeti.Manifold.divergence (𝓡 2)
      (fun y ↦ ρ p.1 y • TauCeti.Manifold.mgradient (𝓡 2) (fun z ↦ delta2F p.1 p.2.1 z) y)
      p.2.2) = fun p ↦ c * ∑ i : Fin 3, (-2 * (p.2.1 : EuclideanSpace ℝ (Fin 3)) i) *
        TauCeti.Manifold.laplaceBeltrami (𝓡 2)
          (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) i) p.2.2 := funext fun p ↦ by
    have hgrad_sm := TauCeti.Manifold.mdifferentiable_mgradient (hd2_sm p.1 p.2.1) p.2.2
    have hdiv := TauCeti.Manifold.divergence_smul (𝓡 2) c
      (TauCeti.Manifold.mgradient (𝓡 2) (fun z ↦ delta2F p.1 p.2.1 z)) p.2.2 hgrad_sm
    rw [← TauCeti.Manifold.laplaceBeltrami_def, hlap_d2 p.1 p.2.1 p.2.2] at hdiv
    exact hdiv
  have hK_cont : ContinuousOn (fun p : ℝ × S2 × S2 ↦ TauCeti.Manifold.divergence (𝓡 2)
      (fun y ↦ ρ p.1 y • TauCeti.Manifold.mgradient (𝓡 2) (fun z ↦ delta2F p.1 p.2.1 z) y)
      p.2.2) (Ici 0 ×ˢ univ) := by
    rw [hK_eq]
    have hterm : ∀ i : Fin 3, Continuous (fun p : ℝ × S2 × S2 ↦
        (-2 * (p.2.1 : EuclideanSpace ℝ (Fin 3)) i) * TauCeti.Manifold.laplaceBeltrami (𝓡 2)
          (fun z : S2 ↦ (z : EuclideanSpace ℝ (Fin 3)) i) p.2.2) := fun i ↦
      (continuous_const.mul ((EuclideanSpace.proj i).continuous.comp
        (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))).mul
        ((TauCeti.Manifold.continuous_laplaceBeltrami (hcoord_sm i)).comp
          (continuous_snd.comp continuous_snd))
    simp_rw [Fin.sum_univ_three]
    exact (((((hterm 0).fun_add (hterm 1)).fun_add (hterm 2))).const_mul c).continuousOn
  have hA3 := lemma_A3 (𝓡 2) hsol (fun _ _ ↦ contMDiff_const) (fun _ _ ↦ contMDiff_const)
    (fun _ _ ↦ contMDiff_const) (fun t _ x ↦ hd2_sm t x) continuousOn_const
    (by
      rw [show (fun p : ℝ × S2 ↦ inner ℝ (TauCeti.Manifold.mgradient (𝓡 2) (xi p.1) p.2)
            (TauCeti.Manifold.mgradient (𝓡 2) (xiStar p.1) p.2) -
          ∫ u, delta2F p.1 p.2 u * TauCeti.Manifold.divergence (𝓡 2)
            (fun y ↦ ρ p.1 y • TauCeti.Manifold.mgradient (𝓡 2) (xi p.1) y) u ∂vol) = 0 from
        funext fun p ↦ by
          have hg0 : TauCeti.Manifold.mgradient (𝓡 2) (xi p.1) = 0 :=
            TauCeti.Manifold.mgradient_const (I := 𝓡 2) 0
          have hf0 : (fun y : S2 ↦ (0 : TangentSpace (𝓡 2) y)) = 0 := rfl
          simp [hg0, hf0, TauCeti.Manifold.divergence_zero]]
      exact continuousOn_const)
    (by
      rw [show (fun p : ℝ × S2 ↦ TauCeti.Manifold.laplaceBeltrami (𝓡 2) (xiStar p.1) p.2) = 0 from
        funext fun p ↦ TauCeti.Manifold.laplaceBeltrami_const (𝓡 2) 1 p.2]
      exact continuousOn_const)
    hK_cont (fun _ ↦ rfl)
  exact ⟨sphere_inv_totalVol_integral, hsol, hA3⟩

end LemmaA3

end Papers.arxiv_2203_00142

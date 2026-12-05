module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Akhavan, Evgenii Chzhen, Massimiliano
   Pontil, Alexandre B. Tsybakov, "A gradient estimator via L1-randomization for online
   zero-order optimization with two point feedback", arXiv:2205.13910,
   https://arxiv.org/abs/2205.13910. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function
public import Papers.arxiv_2205_13910.Defs
public import Papers.arxiv_2205_13910.L1Geometry
import Mathlib.Analysis.Convex.Measure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Papers.arxiv_2205_13910.IntegrationByParts
import Papers.arxiv_2205_13910.L1Distributions
import TauCeti.Analysis.Calculus.Gradient

/-!
# $\ell_1$-Ball Smoothing, Estimator Norm Formula, and Smoothing Lemma

Formalization of the $\ell_1$-ball smoothed surrogate function $\mathsf{f}_h$, the exact
$\ell_r$-norm formula for the two-point $\ell_1$-randomized estimator, the $\ell_2$-randomized
two-point estimator of Shamir (2017) for the Section 9 comparison, and Lemma 1 (`unb-est` /
`eq:lem1`, `neurips_submission.tex:447-466`).

## Main declarations

- `l1Smoothed`, `l1Smoothed_def`: the $\ell_1$-ball smoothed surrogate
  $\mathsf{f}_h(x) = \mathbb{E}_{U \sim \mathrm{Unif}(B_1^d)}[f(x + h U)]$.
- `lpNorm_l1TwoPointEst`: exact $\ell_r$-norm formula
  $\|\mathbf{g}\|_r = \frac{d^{1 + 1/r}}{2|h|} |y' - y''|$ (`neurips_submission.tex:231`).
- `l2TwoPointEst`, `l2TwoPointEst_def`: $\ell_2$-randomized two-point gradient estimator
  (`neurips_submission.tex:1129-1135`, ).
- `integrable_l1Smoothed_integrand`, `integrable_l1TwoPointEst_sphere`,
  `integral_l1TwoPointEst_sphere_eq`: integrability and sphere-symmetry identity.
- `hasGradientAt_l1Smoothed`, `differentiable_l1Smoothed`, `gradient_l1Smoothed_eq`,
  `isLpLipschitz_l1Smoothed`, `abs_l1Smoothed_sub_le`, `convexOn_l1Smoothed`, `le_l1Smoothed`:
  Lemma 1 (`unb-est` / `eq:lem1`).

## Source correspondence

- `neurips_submission.tex` (`arXiv:2205.13910`):
  Section 2 (`Computational aspects`, line 231), Section 6.1 (Lemma 1 ,
  `\eqref{eq:lem1}`, lines 447-495), Section 9 (, lines 1129-1135).
-/

open MeasureTheory Set Filter
open scoped ENNReal NNReal RealInnerProductSpace BigOperators Topology Pointwise

namespace Papers.arxiv_2205_13910

public section

variable {d : ℕ}

/-! ### $\ell_1$-Ball Smoothed Function, Norm Formula, and $\ell_2$-Estimator -/

/-- The $\ell_1$-ball smoothed surrogate function
$\mathsf{f}_h(x) = \mathbb{E}_{U \sim \mathrm{Unif}(B_1^d)}[f(x + h U)]$. -/
noncomputable def l1Smoothed (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ u, f (x + h • u) ∂uniformL1BallMeasure d

theorem l1Smoothed_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    l1Smoothed f h x = ∫ u, f (x + h • u) ∂uniformL1BallMeasure d := by
  rfl

/-- Exact $\ell_r$-norm formula for the two-point $\ell_1$-randomized gradient estimator
(`neurips_submission.tex:231`):
$\|\mathbf{g}\|_r = \frac{d^{1 + 1/r}}{2 |h|} |y' - y''|$. -/
theorem lpNorm_l1TwoPointEst {r : ℝ≥0∞} [Fact (1 ≤ r)] (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (x ζ : EuclideanSpace ℝ (Fin d))
    (ξ' ξ'' : ℝ) :
    Convex.lpNorm r (l1TwoPointEst f h x ζ ξ' ξ'') =
      ((d : ℝ) ^ (1 + r⁻¹.toReal) / (2 * |h|)) *
        |(f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ'')| := by
  rw [l1TwoPointEst_def, Convex.lpNorm_smul Fact.out, lpNorm_signVec hd ζ, abs_mul, abs_div,
    abs_of_nonneg (Nat.cast_nonneg d), abs_mul, abs_of_nonneg two_pos.le]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [Real.rpow_add hd_pos, Real.rpow_one]
  ring

/-- The $\ell_2$-randomized two-point gradient estimator of Shamir (2017)
(`neurips_submission.tex:1129-1135`, ):
$\mathbf{g}^\circ = \frac{d}{2h} (y' - y'') \zeta^\circ$. -/
noncomputable def l2TwoPointEst (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) : EuclideanSpace ℝ (Fin d) :=
  (((d : ℝ) / (2 * h)) * ((f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ''))) • ζ

theorem l2TwoPointEst_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x ζ : EuclideanSpace ℝ (Fin d)) (ξ' ξ'' : ℝ) :
    l2TwoPointEst f h x ζ ξ' ξ'' =
      (((d : ℝ) / (2 * h)) * ((f (x + h • ζ) + ξ') - (f (x - h • ζ) + ξ''))) • ζ := by
  rfl

/-! ### Integrability and Sphere Symmetry -/

/-- For any $\ell_q$-Lipschitz function $f$, $u \mapsto f(x + h u)$ is integrable with respect to
`uniformL1BallMeasure d`. -/
theorem integrable_l1Smoothed_integrand {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u ↦ f (x + h • u)) (uniformL1BallMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  have hcont : Continuous (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + h • u)) :=
    (hf.continuous hL).comp ((continuous_id.const_smul h).const_add x)
  refine Integrable.of_bound hcont.aestronglyMeasurable (|f x| + L * |h|) ?_
  filter_upwards [ae_mem_l1OpenBall_uniformL1BallMeasure] with u hu
  have hdiff : |f (x + h • u) - f x| ≤ L * |h| := by
    calc
      |f (x + h • u) - f x| ≤ L * Convex.lpNorm q ((x + h • u) - x) :=
        ((isLpLipschitz_iff _ _ _).mp hf) (x + h • u) x
      _ = L * |h| * Convex.lpNorm q u := by
        rw [add_sub_cancel_left, Convex.lpNorm_smul Fact.out]
        ring
      _ ≤ L * |h| * Convex.lpNorm 1 u :=
        mul_le_mul_of_nonneg_left
          (Convex.lpNorm_le_of_le le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) u)
          (mul_nonneg hL (abs_nonneg h))
      _ ≤ L * |h| * 1 :=
        mul_le_mul_of_nonneg_left (mem_l1OpenBall_iff.mp hu).le (mul_nonneg hL (abs_nonneg h))
      _ = L * |h| := mul_one _
  rw [Real.norm_eq_abs]
  linarith [abs_sub_abs_le_abs_sub (f (x + h • u)) (f x)]

private theorem integrable_smul_signVec_sphere (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ζ ↦ f (x + h • ζ) • signVec ζ) (uniformL1SphereMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1SphereMeasure d) :=
    isProbabilityMeasure_uniformL1SphereMeasure hd
  have hm : Measurable (fun ζ : EuclideanSpace ℝ (Fin d) ↦ f (x + h • ζ) • signVec ζ) :=
    ((hf.continuous hL).comp ((continuous_id.const_smul h).const_add x)).measurable.smul
      measurable_signVec
  refine Integrable.of_bound hm.aestronglyMeasurable ((|f x| + L * |h|) * Real.sqrt d) ?_
  filter_upwards [ae_mem_l1Sphere_uniformL1SphereMeasure hd] with ζ hζ
  have hdiff : |f (x + h • ζ) - f x| ≤ L * |h| := by
    calc
      |f (x + h • ζ) - f x| ≤ L * Convex.lpNorm q ((x + h • ζ) - x) :=
        ((isLpLipschitz_iff _ _ _).mp hf) (x + h • ζ) x
      _ = L * |h| * Convex.lpNorm q ζ := by
        rw [add_sub_cancel_left, Convex.lpNorm_smul Fact.out]
        ring
      _ ≤ L * |h| * Convex.lpNorm 1 ζ :=
        mul_le_mul_of_nonneg_left
          (Convex.lpNorm_le_of_le le_rfl (Fact.out : (1 : ℝ≥0∞) ≤ q) ζ)
          (mul_nonneg hL (abs_nonneg h))
      _ = L * |h| := by rw [mem_l1Sphere_iff.mp hζ, mul_one]
  have hbd : |f (x + h • ζ)| ≤ |f x| + L * |h| := by
    linarith [abs_sub_abs_le_abs_sub (f (x + h • ζ)) (f x)]
  rw [norm_smul, Real.norm_eq_abs, norm_signVec]
  exact mul_le_mul_of_nonneg_right hbd (Real.sqrt_nonneg d)

/-- For any $\ell_q$-Lipschitz function $f$, the noiseless two-point estimator
$\zeta \mapsto \mathbf{g}(\zeta)$ is integrable under `uniformL1SphereMeasure d`. -/
theorem integrable_l1TwoPointEst_sphere (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun ζ ↦ l1TwoPointEst f h x ζ 0 0) (uniformL1SphereMeasure d) := by
  have h1 := integrable_smul_signVec_sphere hd hL hf h x
  have h2 := integrable_smul_signVec_sphere hd hL hf (-h) x
  have heq : (fun ζ ↦ l1TwoPointEst f h x ζ 0 0) =
      fun ζ ↦ ((d : ℝ) / (2 * h)) •
        (f (x + h • ζ) • signVec ζ - f (x + (-h) • ζ) • signVec ζ) := by
    ext1 ζ
    rw [l1TwoPointEst_def, add_zero, add_zero, mul_smul, sub_smul, neg_smul, ← sub_eq_add_neg]
  rw [heq]
  exact (h1.sub h2).smul ((d : ℝ) / (2 * h))

/-- Sphere-symmetry identity (`neurips_submission.tex:471`):
$\mathbb{E}\left[\frac{d}{2h}(f(x + h\zeta) - f(x - h\zeta))\mathrm{sign}(\zeta)\right]
= \frac{d}{h}\mathbb{E}[f(x + h\zeta)\mathrm{sign}(\zeta)]$. -/
theorem integral_l1TwoPointEst_sphere_eq (hd : 0 < d) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ ζ, l1TwoPointEst f h x ζ 0 0 ∂uniformL1SphereMeasure d =
      ((d : ℝ) / h) • ∫ ζ, f (x + h • ζ) • signVec ζ ∂uniformL1SphereMeasure d := by
  have h1 := integrable_smul_signVec_sphere hd hL hf h x
  have h2 : Integrable (fun ζ ↦ f (x - h • ζ) • signVec ζ) (uniformL1SphereMeasure d) := by
    simpa [sub_eq_add_neg, neg_smul] using integrable_smul_signVec_sphere hd hL hf (-h) x
  have heq : (fun ζ ↦ l1TwoPointEst f h x ζ 0 0) =
      fun ζ ↦ ((d : ℝ) / (2 * h)) •
        (f (x + h • ζ) • signVec ζ - f (x - h • ζ) • signVec ζ) := by
    ext1 ζ
    rw [l1TwoPointEst_def, add_zero, add_zero, mul_smul, sub_smul]
  rw [heq, integral_smul, integral_sub h1 h2]
  have hneg : ∫ ζ, f (x - h • ζ) • signVec ζ ∂uniformL1SphereMeasure d =
      -∫ ζ, f (x + h • ζ) • signVec ζ ∂uniformL1SphereMeasure d := by
    have hfm : AEStronglyMeasurable
        (fun ζ : EuclideanSpace ℝ (Fin d) ↦ f (x - h • ζ) • signVec ζ)
        ((uniformL1SphereMeasure d).map fun ζ ↦ -ζ) :=
      (((hf.continuous hL).comp
        (continuous_const.sub (continuous_id.const_smul h))).measurable.smul
        measurable_signVec).aestronglyMeasurable
    have hmap : ∫ ζ, f (x - h • ζ) • signVec ζ ∂uniformL1SphereMeasure d =
        ∫ ζ, f (x - h • (-ζ)) • signVec (-ζ) ∂uniformL1SphereMeasure d := by
      conv_lhs => rw [← uniformL1SphereMeasure_map_neg hd]
      exact integral_map continuous_neg.measurable.aemeasurable hfm
    rw [hmap, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_coord_ne_zero_uniformL1SphereMeasure hd] with ζ hζ
    rw [smul_neg, sub_neg_eq_add, signVec_neg_of_forall_ne_zero hζ, smul_neg]
  rw [hneg, sub_neg_eq_add, ← two_smul ℝ, smul_smul]
  congr 1
  ring

/-! ### Differentiability and Gradient Formula (Lemma 1, `unb-est`) -/

private theorem ae_differentiableAt_comp_add_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} (hh : h ≠ 0) (z : EuclideanSpace ℝ (Fin d)) :
    ∀ᵐ u ∂volume, DifferentiableAt ℝ f (z + h • u) := by
  let T₁ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun u ↦ h • u
  let T₂ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := fun y ↦ z + y
  have hqmp : QuasiMeasurePreserving (T₂ ∘ T₁) volume volume :=
    (measurePreserving_add_left volume z).quasiMeasurePreserving.comp
      (Measure.quasiMeasurePreserving_smul volume hh)
  exact hqmp.ae (ae_differentiableAt_of_isLpLipschitz hL hf)

private theorem ae_uniformL1BallMeasure_of_ae_volume
    {P : EuclideanSpace ℝ (Fin d) → Prop} (hP : ∀ᵐ u ∂volume, P u) :
    ∀ᵐ u ∂uniformL1BallMeasure d, P u := by
  rw [ae_iff, uniformL1BallMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_l1OpenBall]
  have hnull : volume ({u | ¬ P u} ∩ l1OpenBall d) = 0 :=
    measure_mono_null Set.inter_subset_left (ae_iff.mp hP)
  rw [hnull, mul_zero]

private theorem integrable_gradient_comp_add_smul {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ}
    (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun u ↦ gradient f (z + h • u)) (uniformL1BallMeasure d) := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  have hm : Measurable (fun u : EuclideanSpace ℝ (Fin d) ↦ gradient f (z + h • u)) :=
    (TauCeti.measurable_gradient f).comp ((continuous_id.const_smul h).const_add z).measurable
  let M : ℝ := (Real.toNNReal (L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))) : ℝ)
  refine Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun u ↦ ?_)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ (hf.lipschitzWith_euclidean hL)

private theorem integral_gradient_comp_add_smul_eq (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) (z : EuclideanSpace ℝ (Fin d)) :
    ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d =
      ∫ ζ, l1TwoPointEst f h z ζ 0 0 ∂uniformL1SphereMeasure d := by
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun u ↦ f (z + h • u)
  have hg_lip : IsLpLipschitz q (h * L) g := by
    rw [isLpLipschitz_iff]
    intro u₁ u₂
    calc
      |g u₁ - g u₂| ≤ L * Convex.lpNorm q ((z + h • u₁) - (z + h • u₂)) :=
        ((isLpLipschitz_iff _ _ _).mp hf) _ _
      _ = L * Convex.lpNorm q (h • (u₁ - u₂)) := by rw [add_sub_add_left_eq_sub, ← smul_sub]
      _ = h * L * Convex.lpNorm q (u₁ - u₂) := by
        rw [Convex.lpNorm_smul Fact.out, abs_of_pos hh]
        ring
  have hae_grad : ∀ᵐ u ∂uniformL1BallMeasure d, gradient g u = h • gradient f (z + h • u) := by
    filter_upwards [ae_uniformL1BallMeasure_of_ae_volume
      (ae_differentiableAt_comp_add_smul hL hf hh.ne' z)] with u hu
    have hlin : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ z + h • w)
        (h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) u :=
      ((hasFDerivAt_id u).const_smul h).const_add z
    have hfderiv : HasFDerivAt g
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient f (z + h • u))).comp
          (h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))) u :=
      hu.hasGradientAt.hasFDerivAt.comp u hlin
    have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))
          (gradient f (z + h • u))).comp
          (h • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (h • gradient f (z + h • u)) := by
      ext v
      simp
    rw [hdual] at hfderiv
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfderiv).gradient
  have hmul : h • ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d =
      (d : ℝ) • ∫ ζ, f (z + h • ζ) • signVec ζ ∂uniformL1SphereMeasure d := by
    calc
      h • ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d
          = ∫ u, h • gradient f (z + h • u) ∂uniformL1BallMeasure d := (integral_smul h _).symm
      _ = ∫ u, gradient g u ∂uniformL1BallMeasure d :=
        integral_congr_ae (hae_grad.mono fun _ h' ↦ h'.symm)
      _ = (d : ℝ) • ∫ ζ, g ζ • signVec ζ ∂uniformL1SphereMeasure d :=
        integral_gradient_uniformL1BallMeasure hd (mul_nonneg hh.le hL) hg_lip
  have hinv := congrArg (fun v : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • v) hmul
  rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul, smul_smul, ← div_eq_inv_mul] at hinv
  exact hinv.trans (integral_l1TwoPointEst_sphere_eq hd hL hf h z).symm

private theorem continuous_integral_gradient_comp_add_smul {h : ℝ} (hh : 0 < h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) :
    Continuous (fun z ↦ ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d) := by
  let B : Set (EuclideanSpace ℝ (Fin d)) := h • l1OpenBall d
  have hB_open : IsOpen B := isOpen_l1OpenBall.smul₀ hh.ne'
  have hB_conv : Convex ℝ B := convex_l1OpenBall.smul h
  have hB_bdd : ∀ y ∈ B, ‖y‖ ≤ h := by
    rintro y ⟨u, hu, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh, ← Convex.lpNorm_two_eq]
    calc
      h * Convex.lpNorm 2 u ≤ h * Convex.lpNorm 1 u :=
        mul_le_mul_of_nonneg_left
          (Convex.lpNorm_le_of_le le_rfl (by norm_num : (1 : ℝ≥0∞) ≤ 2) u) hh.le
      _ ≤ h * 1 := mul_le_mul_of_nonneg_left (mem_l1OpenBall_iff.mp hu).le hh.le
      _ = h := mul_one h
  have hrepr : ∀ z : EuclideanSpace ℝ (Fin d),
      ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d =
        (((d.factorial : ℝ) / (2 : ℝ) ^ d) * (h ^ d)⁻¹) •
          ∫ y, (z +ᵥ B).indicator (gradient f) y ∂volume := by
    intro z
    rw [integral_uniformL1BallMeasure d,
      Measure.setIntegral_comp_smul_of_pos volume (fun y ↦ gradient f (z + y)) (l1OpenBall d) hh,
      finrank_euclideanSpace_fin, smul_smul]
    congr 1
    rw [← integral_indicator hB_open.measurableSet]
    have hcomp : B.indicator (fun y ↦ gradient f (z + y)) =
        fun y ↦ ((z +ᵥ B).indicator (gradient f)) (z + y) := by
      ext y
      by_cases hy : y ∈ B
      · have hy' : z + y ∈ z +ᵥ B := vadd_mem_vadd_set hy
        rw [indicator_of_mem hy, indicator_of_mem hy']
      · have hy' : z + y ∉ z +ᵥ B := fun hmem ↦ hy (vadd_mem_vadd_set_iff.mp hmem)
        rw [indicator_of_notMem hy, indicator_of_notMem hy']
    rw [hcomp]
    exact MeasureTheory.integral_add_left_eq_self ((z +ᵥ B).indicator (gradient f)) z
  simp_rw [hrepr]
  suffices hcont_ind : Continuous
      (fun z : EuclideanSpace ℝ (Fin d) ↦ ∫ y, (z +ᵥ B).indicator (gradient f) y ∂volume) from
    hcont_ind.const_smul (((d.factorial : ℝ) / (2 : ℝ) ^ d) * (h ^ d)⁻¹)
  rw [continuous_iff_continuousAt]
  intro z₀
  let M : ℝ := (Real.toNNReal (L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))) : ℝ)
  have hM_nonneg : 0 ≤ M := NNReal.coe_nonneg _
  have hgrad_bd : ∀ y, ‖gradient f y‖ ≤ M := fun y ↦ by
    rw [TauCeti.norm_gradient_eq_norm_fderiv]
    exact norm_fderiv_le_of_lipschitz ℝ (hf.lipschitzWith_euclidean hL)
  let bound : EuclideanSpace ℝ (Fin d) → ℝ :=
    (Metric.closedBall z₀ (h + 1)).indicator (fun _ ↦ M)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := measure_closedBall_lt_top.ne) (C := M)).integrable_indicator
      measurableSet_closedBall
  have hmeas : ∀ᶠ z in 𝓝 z₀,
      AEStronglyMeasurable (fun y ↦ (z +ᵥ B).indicator (gradient f) y) volume :=
    Filter.Eventually.of_forall fun z ↦
      ((TauCeti.measurable_gradient f).indicator
        (hB_open.vadd z).measurableSet).aestronglyMeasurable
  have hbd : ∀ᶠ z in 𝓝 z₀, ∀ᵐ y ∂volume,
      ‖(z +ᵥ B).indicator (gradient f) y‖ ≤ bound y := by
    filter_upwards [Metric.ball_mem_nhds z₀ one_pos] with z hz
    refine ae_of_all _ fun y ↦ ?_
    by_cases hy : y ∈ z +ᵥ B
    · rw [indicator_of_mem hy]
      obtain ⟨w, hw, rfl⟩ := hy
      dsimp only
      rw [vadd_eq_add]
      have hmem : z + w ∈ Metric.closedBall z₀ (h + 1) := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hzw : z + w - z₀ = (z - z₀) + w := by abel
        rw [hzw]
        have hz_lt : ‖z - z₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
        exact (norm_add_le (z - z₀) w).trans
          ((add_le_add hz_lt.le (hB_bdd w hw)).trans_eq (add_comm 1 h))
      dsimp only [bound]
      rw [indicator_of_mem hmem]
      exact hgrad_bd (z + w)
    · rw [indicator_of_notMem hy, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ hM_nonneg) y
  have hae_lim : ∀ᵐ y ∂volume,
      Tendsto (fun z ↦ (z +ᵥ B).indicator (gradient f) y) (𝓝 z₀)
        (𝓝 ((z₀ +ᵥ B).indicator (gradient f) y)) := by
    have hfront : volume (z₀ +ᵥ frontier B) = 0 := by
      rw [measure_vadd]
      exact hB_conv.addHaar_frontier volume
    have hae_not : ∀ᵐ y ∂volume, y ∉ z₀ +ᵥ frontier B := by
      rw [ae_iff]
      simpa using hfront
    filter_upwards [hae_not] with y hy
    have hy_not_fr : y - z₀ ∉ frontier B := fun hmem ↦ by
      apply hy
      refine ⟨y - z₀, hmem, ?_⟩
      simp
    have hcases : y - z₀ ∈ B ∨ y - z₀ ∈ (closure B)ᶜ := by
      by_cases hmem : y - z₀ ∈ B
      · exact Or.inl hmem
      · right
        intro hcl
        exact hy_not_fr ⟨hcl, by rwa [hB_open.interior_eq]⟩
    rcases hcases with hmem | hnot
    · have hy0 : y ∈ z₀ +ᵥ B := ⟨y - z₀, hmem, by simp⟩
      rw [indicator_of_mem hy0]
      refine tendsto_const_nhds.congr' ?_
      have hcont_sub : ContinuousAt (fun z ↦ y - z) z₀ :=
        (continuous_const.sub continuous_id).continuousAt
      filter_upwards [hcont_sub (hB_open.mem_nhds hmem)] with z hz
      have hmem_z : y ∈ z +ᵥ B := ⟨y - z, hz, by simp⟩
      exact (indicator_of_mem hmem_z (gradient f)).symm
    · have hy0 : y ∉ z₀ +ᵥ B := by
        intro ⟨w, hw, hzw⟩
        apply hnot
        refine subset_closure ?_
        have : y - z₀ = w := by rw [← hzw]; simp
        rwa [this]
      rw [indicator_of_notMem hy0]
      refine tendsto_const_nhds.congr' ?_
      have hcont_sub : ContinuousAt (fun z ↦ y - z) z₀ :=
        (continuous_const.sub continuous_id).continuousAt
      filter_upwards [hcont_sub (isClosed_closure.isOpen_compl.mem_nhds hnot)] with z hz
      have hnot_z : y ∉ z +ᵥ B := by
        intro ⟨w, hw, hzw⟩
        change y - z ∈ (closure B)ᶜ at hz
        apply hz
        refine subset_closure ?_
        have : y - z = w := by rw [← hzw]; simp
        rwa [this]
      exact (indicator_of_notMem hnot_z (gradient f)).symm
  exact tendsto_integral_filter_of_dominated_convergence bound hmeas hbd hbound_int hae_lim

private theorem sub_l1Smoothed_eq_intervalIntegral {h : ℝ} (hh : h ≠ 0)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) (x v : EuclideanSpace ℝ (Fin d)) :
    l1Smoothed f h (x + v) - l1Smoothed f h x =
      ∫ s in (0 : ℝ)..1,
        ⟪∫ u, gradient f ((x + s • v) + h • u) ∂uniformL1BallMeasure d, v⟫ := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  obtain ⟨N, hsub_N, hN_ms, hN_vol⟩ :=
    exists_measurable_superset_of_null (ae_iff.mp (ae_differentiableAt_of_isLpLipschitz hL hf))
  let Φ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun p ↦ x + p.1 • v + h • p.2
  have hΦ_meas : Measurable Φ :=
    (((continuous_fst.smul continuous_const).const_add x).add
      (continuous_snd.const_smul h)).measurable
  have hsec_null : ∀ s : ℝ, (uniformL1BallMeasure d) (Prod.mk s ⁻¹' (Φ ⁻¹' N)) = 0 := by
    intro s
    have hqmp : QuasiMeasurePreserving (fun u ↦ Φ (s, u)) volume volume := by
      have heq : (fun u ↦ Φ (s, u)) = (fun y ↦ (x + s • v) + y) ∘ (fun u ↦ h • u) := rfl
      rw [heq]
      exact (measurePreserving_add_left volume (x + s • v)).quasiMeasurePreserving.comp
        (Measure.quasiMeasurePreserving_smul volume hh)
    have hvol0 : volume (Prod.mk s ⁻¹' (Φ ⁻¹' N)) = 0 :=
      hqmp.preimage_null hN_vol
    rw [uniformL1BallMeasure_def, smul_apply, smul_eq_mul,
      Measure.restrict_apply' measurableSet_l1OpenBall]
    rw [measure_mono_null Set.inter_subset_left hvol0, mul_zero]
  have hprod_null : ((volume : Measure ℝ).prod (uniformL1BallMeasure d)) (Φ ⁻¹' N) = 0 := by
    rw [Measure.prod_apply (hΦ_meas hN_ms)]
    simp_rw [hsec_null]
    simp
  have hswap_null :
      ((uniformL1BallMeasure d).prod (volume : Measure ℝ)) (Prod.swap ⁻¹' (Φ ⁻¹' N)) = 0 := by
    rw [← Measure.map_apply measurable_swap (hΦ_meas hN_ms), Measure.prod_swap, hprod_null]
  have hae_prod : ∀ᵐ p ∂((uniformL1BallMeasure d).prod (volume : Measure ℝ)),
      DifferentiableAt ℝ f (x + p.2 • v + h • p.1) := by
    have hae_N : ∀ᵐ p ∂((uniformL1BallMeasure d).prod (volume : Measure ℝ)),
        Φ (Prod.swap p) ∉ N := by
      rw [ae_iff]
      have hset : {a : EuclideanSpace ℝ (Fin d) × ℝ | ¬ Φ (Prod.swap a) ∉ N} =
          Prod.swap ⁻¹' (Φ ⁻¹' N) := by
        ext a
        simp
      rw [hset]
      exact hswap_null
    filter_upwards [hae_N] with p hp
    by_contra hnd
    exact hp (hsub_N hnd)
  have hae_u : ∀ᵐ u ∂uniformL1BallMeasure d,
      ∀ᵐ s ∂(volume : Measure ℝ), DifferentiableAt ℝ f (x + s • v + h • u) :=
    Measure.ae_ae_of_ae_prod hae_prod
  have hline : ∀ᵐ u ∂uniformL1BallMeasure d,
      f ((x + v) + h • u) - f (x + h • u) =
        ∫ s in (0 : ℝ)..1, ⟪gradient f ((x + s • v) + h • u), v⟫ := by
    filter_upwards [hae_u] with u hu
    let φ : ℝ → ℝ := fun s ↦ f (x + s • v + h • u)
    let Kv : ℝ≥0 := Real.toNNReal (L * Convex.lpNorm q v)
    have hφ_lip : LipschitzWith Kv φ := by
      refine LipschitzWith.of_dist_le_mul fun s₁ s₂ ↦ ?_
      rw [Real.dist_eq, Real.dist_eq,
        Real.coe_toNNReal _ (mul_nonneg hL (Convex.lpNorm_nonneg q v))]
      calc
        |φ s₁ - φ s₂| ≤ L * Convex.lpNorm q ((x + s₁ • v + h • u) - (x + s₂ • v + h • u)) :=
          ((isLpLipschitz_iff _ _ _).mp hf) _ _
        _ = L * Convex.lpNorm q ((s₁ - s₂) • v) := by
          congr 2
          rw [add_sub_add_right_eq_sub, add_sub_add_left_eq_sub, ← sub_smul]
        _ = L * Convex.lpNorm q v * |s₁ - s₂| := by
          rw [Convex.lpNorm_smul Fact.out]
          ring
    have hftc := lipschitzWith_intervalIntegral_deriv_eq_sub hφ_lip 0 1
    have hae_deriv : ∀ᵐ s ∂volume.restrict (Set.uIoc (0 : ℝ) 1),
        deriv φ s = ⟪gradient f ((x + s • v) + h • u), v⟫ := by
      filter_upwards [ae_restrict_of_ae hu] with s hs
      have hγ : HasDerivAt (fun t : ℝ ↦ (x + t • v) + h • u) v s := by
        simpa using (((hasDerivAt_id s).smul_const v).const_add x).add_const (h • u)
      have hcomp := hs.hasFDerivAt.comp_hasDerivAt s hγ
      have h1 : ⟪gradient f ((x + s • v) + h • u), v⟫ =
          fderiv ℝ f ((x + s • v) + h • u) v := inner_gradient_left
      rw [h1, ← hcomp.deriv]
      rfl
    have hφ1 : φ 1 = f ((x + v) + h • u) := by simp [φ]
    have hφ0 : φ 0 = f (x + h • u) := by simp [φ]
    rw [hφ1, hφ0] at hftc
    rw [← hftc]
    exact intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae_deriv)
  rw [l1Smoothed_def, l1Smoothed_def,
    ← integral_sub (integrable_l1Smoothed_integrand hL hf h (x + v))
      (integrable_l1Smoothed_integrand hL hf h x),
    integral_congr_ae hline]
  simp_rw [intervalIntegral.integral_of_le zero_le_one]
  let M : ℝ := (Real.toNNReal (L * (d : ℝ) ^ ((min q 2)⁻¹.toReal - (1 / 2 : ℝ))) : ℝ)
  have hprod_int : Integrable
      (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ ⟪gradient f ((x + p.2 • v) + h • p.1), v⟫)
      ((uniformL1BallMeasure d).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
    have hm : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        ⟪gradient f ((x + p.2 • v) + h • p.1), v⟫) := by
      have hcont_p : Continuous
          (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (x + p.2 • v) + h • p.1) :=
        ((continuous_snd.smul continuous_const).const_add x).add (continuous_fst.const_smul h)
      exact continuous_inner.measurable.comp
        (((TauCeti.measurable_gradient f).comp hcont_p.measurable).prodMk measurable_const)
    refine Integrable.of_bound hm.aestronglyMeasurable (M * ‖v‖) (ae_of_all _ fun p ↦ ?_)
    have hg_bd : ‖gradient f ((x + p.2 • v) + h • p.1)‖ ≤ M := by
      rw [TauCeti.norm_gradient_eq_norm_fderiv]
      exact norm_fderiv_le_of_lipschitz ℝ (hf.lipschitzWith_euclidean hL)
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg_bd (norm_nonneg v))
  rw [← MeasureTheory.integral_prod _ hprod_int, MeasureTheory.integral_prod_symm _ hprod_int]
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  have hint_s := integrable_gradient_comp_add_smul hL hf h (x + s • v)
  have hcomm := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) v).integral_comp_comm hint_s
  simpa [real_inner_comm] using hcomm

/-- Lemma 1 (`unb-est`, `neurips_submission.tex:452-454`): for `0 < d`, `0 < h`, and any
$\ell_q$-Lipschitz function $f$, `l1Smoothed f h` has gradient at `x` equal to
$\mathbb{E}_{\zeta \sim \mathrm{Unif}(\partial B_1^d)}\left[\frac{d}{2h}(f(x + h\zeta) -
f(x - h\zeta))\mathrm{sign}(\zeta)\right]$. -/
theorem hasGradientAt_l1Smoothed (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (l1Smoothed f h)
      (∫ ζ, l1TwoPointEst f h x ζ 0 0 ∂uniformL1SphereMeasure d) x := by
  let G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ ∫ u, gradient f (z + h • u) ∂uniformL1BallMeasure d
  have hG_eq : G x = ∫ ζ, l1TwoPointEst f h x ζ 0 0 ∂uniformL1SphereMeasure d :=
    integral_gradient_comp_add_smul_eq hd hh hL hf x
  rw [← hG_eq, hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hcontG : ContinuousAt G x :=
    (continuous_integral_gradient_comp_add_smul hh hL hf).continuousAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hcontG c hc
  filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin d)) hδ] with v hv
  have hv_norm : ‖v‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hv
  have hsub := sub_l1Smoothed_eq_intervalIntegral hh.ne' hL hf x v
  have hconst : ⟪G x, v⟫ = ∫ _s in (0 : ℝ)..1, ⟪G x, v⟫ := by
    simp
  have hcont_xsv : Continuous (fun s : ℝ ↦ x + s • v) :=
    (continuous_id.smul continuous_const).const_add x
  have hcont_int1 : Continuous (fun s : ℝ ↦ ⟪G (x + s • v), v⟫) :=
    ((continuous_integral_gradient_comp_add_smul hh hL hf).comp hcont_xsv).inner
      continuous_const
  have hcont_int2 : Continuous (fun _s : ℝ ↦ ⟪G x, v⟫) := continuous_const
  have heq_int : l1Smoothed f h (x + v) - l1Smoothed f h x -
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (G x)) v =
      ∫ s in (0 : ℝ)..1, ⟪G (x + s • v) - G x, v⟫ := by
    change l1Smoothed f h (x + v) - l1Smoothed f h x - ⟪G x, v⟫ = _
    rw [hsub]
    conv_lhs => rw [hconst]
    rw [← intervalIntegral.integral_sub (hcont_int1.intervalIntegrable 0 1)
      (hcont_int2.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [inner_sub_left]
  rw [heq_int]
  have hbound_s : ∀ s ∈ Set.uIoc (0 : ℝ) 1, ‖⟪G (x + s • v) - G x, v⟫‖ ≤ c * ‖v‖ := by
    intro s hs
    rw [Set.uIoc_of_le zero_le_one] at hs
    have hdist : dist (x + s • v) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs.1]
      exact (mul_le_of_le_one_left (norm_nonneg v) hs.2).trans_lt hv_norm
    have hG_diff : ‖G (x + s • v) - G x‖ ≤ c := by
      rw [← dist_eq_norm]
      exact (hball hdist).le
    exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hG_diff (norm_nonneg v))
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const hbound_s
  simpa using hle

/-- Lemma 1 (`unb-est`): for `0 < d`, `0 < h`, and any $\ell_q$-Lipschitz function $f$,
`l1Smoothed f h` is everywhere differentiable. -/
theorem differentiable_l1Smoothed (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) :
    Differentiable ℝ (l1Smoothed f h) :=
  fun x ↦ (hasGradientAt_l1Smoothed hd hh hL hf x).differentiableAt

/-- Lemma 1 (`unb-est`, `neurips_submission.tex:452-454`): exact gradient formula for
`l1Smoothed f h`. -/
theorem gradient_l1Smoothed_eq (hd : 0 < d) {h : ℝ} (hh : 0 < h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (l1Smoothed f h) x =
      ∫ ζ, l1TwoPointEst f h x ζ 0 0 ∂uniformL1SphereMeasure d :=
  (hasGradientAt_l1Smoothed hd hh hL hf x).gradient

/-! ### Lipschitz, Bias, and Convexity Properties (Lemma 1) -/

/-- The $\ell_1$-ball smoothed function `l1Smoothed f h` inherits $\ell_q$-Lipschitz continuity
with constant $L$. -/
theorem isLpLipschitz_l1Smoothed {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f) (h : ℝ) :
    IsLpLipschitz q L (l1Smoothed f h) := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  rw [isLpLipschitz_iff]
  intro x y
  rw [l1Smoothed_def, l1Smoothed_def,
    ← integral_sub (integrable_l1Smoothed_integrand hL hf h x)
      (integrable_l1Smoothed_integrand hL hf h y)]
  calc
    |∫ u, (f (x + h • u) - f (y + h • u)) ∂uniformL1BallMeasure d|
        ≤ ∫ u, |f (x + h • u) - f (y + h • u)| ∂uniformL1BallMeasure d := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun u ↦ f (x + h • u) - f (y + h • u))
    _ ≤ ∫ _u, L * Convex.lpNorm q (x - y) ∂uniformL1BallMeasure d := by
      refine integral_mono
        ((integrable_l1Smoothed_integrand hL hf h x).sub
          (integrable_l1Smoothed_integrand hL hf h y)).abs
        (integrable_const _) fun u ↦ ?_
      calc
        |f (x + h • u) - f (y + h • u)| ≤ L * Convex.lpNorm q ((x + h • u) - (y + h • u)) :=
          ((isLpLipschitz_iff _ _ _).mp hf) _ _
        _ = L * Convex.lpNorm q (x - y) := by rw [add_sub_add_right_eq_sub]
    _ = L * Convex.lpNorm q (x - y) := by simp

/-- Lemma 1 (`eq:lem1`, `neurips_submission.tex:459-463`): for `3 ≤ d`, `0 ≤ h`, and any
$\ell_q$-Lipschitz function $f$, $|\mathsf{f}_h(x) - f(x)| \le \mathrm{b}_q(d) L h$. -/
theorem abs_l1Smoothed_sub_le (hd : 3 ≤ d) {h : ℝ} (hh : 0 ≤ h)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : IsLpLipschitz q L f) (x : EuclideanSpace ℝ (Fin d)) :
    |l1Smoothed f h x - f x| ≤ bSeq q d * L * h := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  have hd_pos : 0 < d := lt_of_lt_of_le (by norm_num) hd
  have hsub : l1Smoothed f h x - f x = ∫ u, (f (x + h • u) - f x) ∂uniformL1BallMeasure d := by
    have hfx : ∫ _u : EuclideanSpace ℝ (Fin d), f x ∂uniformL1BallMeasure d = f x := by simp
    conv_lhs => rw [l1Smoothed_def, ← hfx]
    rw [← integral_sub (integrable_l1Smoothed_integrand hL hf h x) (integrable_const _)]
  have hstep1 : |l1Smoothed f h x - f x| ≤
      (L * h) * ∫ u, Convex.lpNorm q u ∂uniformL1BallMeasure d := by
    rw [hsub, ← integral_const_mul]
    calc
      |∫ u, (f (x + h • u) - f x) ∂uniformL1BallMeasure d|
          ≤ ∫ u, |f (x + h • u) - f x| ∂uniformL1BallMeasure d := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun u ↦ f (x + h • u) - f x)
      _ ≤ ∫ u, (L * h) * Convex.lpNorm q u ∂uniformL1BallMeasure d := by
        refine integral_mono
          ((integrable_l1Smoothed_integrand hL hf h x).sub (integrable_const _)).abs
          ((integrable_lpNorm_uniformL1BallMeasure d q).const_mul (L * h)) fun u ↦ ?_
        calc
          |f (x + h • u) - f x| ≤ L * Convex.lpNorm q ((x + h • u) - x) :=
            ((isLpLipschitz_iff _ _ _).mp hf) _ _
          _ = (L * h) * Convex.lpNorm q u := by
            rw [add_sub_cancel_left, Convex.lpNorm_smul Fact.out, abs_of_nonneg hh, mul_assoc]
  by_cases hq : q < ENNReal.ofReal (Real.log d)
  · have hq_top : q ≠ ⊤ := ne_top_of_lt (lt_of_lt_of_le hq le_top)
    have hmom := integral_lpNorm_uniformL1BallMeasure_le hd_pos q hq_top
    have hmul := mul_le_mul_of_nonneg_left hmom (mul_nonneg hL hh)
    refine hstep1.trans (hmul.trans_eq ?_)
    rw [bSeq_of_lt_log hq]
    ring
  · have hq_le : ENNReal.ofReal (Real.log d) ≤ q := not_lt.mp hq
    let pLog : ℝ≥0∞ := ENNReal.ofReal (Real.log d)
    have hlog_ge1 : (1 : ℝ) ≤ Real.log d := one_le_log_of_three_le hd
    have hpLog_ge1 : (1 : ℝ≥0∞) ≤ pLog := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hlog_ge1
    let _ : Fact (1 ≤ pLog) := ⟨hpLog_ge1⟩
    have hmono_int : ∫ u, Convex.lpNorm q u ∂uniformL1BallMeasure d ≤
        ∫ u, Convex.lpNorm pLog u ∂uniformL1BallMeasure d :=
      integral_mono (integrable_lpNorm_uniformL1BallMeasure d q)
        (integrable_lpNorm_uniformL1BallMeasure d pLog)
        fun u ↦ Convex.lpNorm_le_of_le hpLog_ge1 hq_le u
    have hmom := integral_lpNorm_uniformL1BallMeasure_le hd_pos pLog ENNReal.ofReal_ne_top
    have hlog_pos : 0 < Real.log d := lt_of_lt_of_le zero_lt_one hlog_ge1
    have hd_real_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hpLog_eq : pLog.toReal * (d : ℝ) ^ pLog⁻¹.toReal / ((d : ℝ) + 1) =
        ((d : ℝ) + 1)⁻¹ * (Real.exp 1 * Real.log d) := by
      have hp1 : pLog.toReal = Real.log d := ENNReal.toReal_ofReal hlog_pos.le
      have hp2 : pLog⁻¹.toReal = (Real.log d)⁻¹ := by rw [ENNReal.toReal_inv, hp1]
      have hdrpow : (d : ℝ) ^ (Real.log d)⁻¹ = Real.exp 1 := by
        rw [Real.rpow_def_of_pos hd_real_pos, mul_inv_cancel₀ hlog_pos.ne']
      rw [hp1, hp2, hdrpow]
      ring
    rw [hpLog_eq, ← bSeq_of_log_le hq_le] at hmom
    have hmul := mul_le_mul_of_nonneg_left (hmono_int.trans hmom) (mul_nonneg hL hh)
    refine hstep1.trans (hmul.trans_eq ?_)
    ring

/-- Lemma 1 (`neurips_submission.tex:464`): if $\Theta$ is convex and $f$ is convex on
$\Theta + h B_1^d$ (and $\ell_q$-Lipschitz so the expectation is integrable), then `l1Smoothed f h`
is convex on $\Theta$. -/
theorem convexOn_l1Smoothed {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))} (hΘ : Convex ℝ Θ)
    (hf_conv : ConvexOn ℝ (Θ + h • l1OpenBall d) f) :
    ConvexOn ℝ Θ (l1Smoothed f h) := by
  refine ⟨hΘ, fun x hx y hy a b ha hb hab ↦ ?_⟩
  rw [l1Smoothed_def, l1Smoothed_def, l1Smoothed_def, smul_eq_mul, smul_eq_mul,
    ← integral_const_mul a, ← integral_const_mul b,
    ← integral_add ((integrable_l1Smoothed_integrand hL hf h x).const_mul a)
      ((integrable_l1Smoothed_integrand hL hf h y).const_mul b)]
  refine integral_mono_ae (integrable_l1Smoothed_integrand hL hf h (a • x + b • y))
    (((integrable_l1Smoothed_integrand hL hf h x).const_mul a).add
      ((integrable_l1Smoothed_integrand hL hf h y).const_mul b)) ?_
  filter_upwards [ae_mem_l1OpenBall_uniformL1BallMeasure] with u hu
  have hx_mem : x + h • u ∈ Θ + h • l1OpenBall d :=
    Set.add_mem_add hx (Set.smul_mem_smul_set hu)
  have hy_mem : y + h • u ∈ Θ + h • l1OpenBall d :=
    Set.add_mem_add hy (Set.smul_mem_smul_set hu)
  have hcomb : (a • x + b • y) + h • u = a • (x + h • u) + b • (y + h • u) := by
    calc
      (a • x + b • y) + h • u = (a • x + b • y) + (a + b) • (h • u) := by rw [hab, one_smul]
      _ = a • (x + h • u) + b • (y + h • u) := by
        rw [add_smul, smul_add, smul_add]
        abel
  rw [hcomb]
  simpa [smul_eq_mul] using hf_conv.2 hx_mem hy_mem ha hb hab

/-- Lemma 1 (`neurips_submission.tex:464`): if $f$ is convex on $\Theta + h B_1^d$ (and
$\ell_q$-Lipschitz so the expectation is integrable), then $f(x) \le \mathsf{f}_h(x)$ for all
$x \in \Theta$. -/
theorem le_l1Smoothed {q : ℝ≥0∞} [Fact (1 ≤ q)] {L : ℝ} (hL : 0 ≤ L)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLpLipschitz q L f)
    {h : ℝ} {Θ : Set (EuclideanSpace ℝ (Fin d))}
    (hf_conv : ConvexOn ℝ (Θ + h • l1OpenBall d) f)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ Θ) :
    f x ≤ l1Smoothed f h x := by
  let _ : IsProbabilityMeasure (uniformL1BallMeasure d) :=
    isProbabilityMeasure_uniformL1BallMeasure d
  have hneg_eq : l1Smoothed f h x = ∫ u, f (x - h • u) ∂uniformL1BallMeasure d := by
    rw [l1Smoothed_def]
    have hfm : AEStronglyMeasurable (fun u : EuclideanSpace ℝ (Fin d) ↦ f (x + h • u))
        ((uniformL1BallMeasure d).map fun u ↦ -u) :=
      ((hf.continuous hL).comp ((continuous_id.const_smul h).const_add x)).aestronglyMeasurable
    conv_lhs => rw [← uniformL1BallMeasure_map_neg]
    rw [integral_map continuous_neg.measurable.aemeasurable hfm]
    refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
    dsimp only
    rw [smul_neg, sub_eq_add_neg]
  have h1 := integrable_l1Smoothed_integrand hL hf h x
  have h2 : Integrable (fun u ↦ f (x - h • u)) (uniformL1BallMeasure d) := by
    simpa [sub_eq_add_neg, neg_smul] using integrable_l1Smoothed_integrand hL hf (-h) x
  have havg : l1Smoothed f h x =
      ∫ u, ((1 / 2 : ℝ) * f (x + h • u) + (1 / 2 : ℝ) * f (x - h • u))
        ∂uniformL1BallMeasure d := by
    rw [integral_add (h1.const_mul _) (h2.const_mul _), integral_const_mul, integral_const_mul,
      ← l1Smoothed_def, ← hneg_eq]
    ring
  have hfx : ∫ _u : EuclideanSpace ℝ (Fin d), f x ∂uniformL1BallMeasure d = f x := by simp
  rw [havg]
  conv_lhs => rw [← hfx]
  refine integral_mono_ae (integrable_const (f x))
    ((h1.const_mul _).add (h2.const_mul _)) ?_
  filter_upwards [ae_mem_l1OpenBall_uniformL1BallMeasure] with u hu
  have hplus : x + h • u ∈ Θ + h • l1OpenBall d :=
    Set.add_mem_add hx (Set.smul_mem_smul_set hu)
  have hminus : x - h • u ∈ Θ + h • l1OpenBall d := by
    rw [sub_eq_add_neg, ← smul_neg]
    exact Set.add_mem_add hx (Set.smul_mem_smul_set (neg_mem_l1OpenBall_iff.mpr hu))
  have hmid : (1 / 2 : ℝ) • (x + h • u) + (1 / 2 : ℝ) • (x - h • u) = x := by
    rw [smul_add, smul_sub]
    module
  have hconv := hf_conv.2 hplus hminus (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hconv
  simpa [smul_eq_mul] using hconv

end

end Papers.arxiv_2205_13910

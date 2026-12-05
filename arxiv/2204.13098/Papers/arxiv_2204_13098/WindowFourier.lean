module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Farbod Hassani, Julian Adamek, Martin Kunz,
   Pan Shi, Peter Wittwer, "A new instability in clustering dark energy?", arXiv:2204.13098
   (v1), https://arxiv.org/abs/2204.13098v1, DOI: https://doi.org/10.1088/1361-6382/ace148.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import TauCeti.Probability.Distributions.Gumbel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.Probability.Distributions.Gumbel.Moments

/-!
# 3D Spherical Top-Hat Window Fourier Transform, Isotropic Variance, and Gumbel Scaling

This module formalizes Appendix A.2 of Hassani, Adamek, Kunz, Shi, and Wittwer,
*"A new instability in clustering dark energy?"* (`arXiv:2204.13098v1`), using standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions and results

* `Papers.arxiv_2204_13098.topHatWindow3D`,
  `Papers.arxiv_2204_13098.topHatWindow3D_integral_eq_one`: the normalized 3D spherical
  top-hat window $w_R$ on `EuclideanSpace ℝ (Fin 3)` and its unit-mass normalization
  $\int w_R(x)\,dx = 1$.
* `Papers.arxiv_2204_13098.topHatWindowFT`,
  `Papers.arxiv_2204_13098.topHatWindowFT_tendsto_zero`,
  `Papers.arxiv_2204_13098.abs_topHatWindowFT_le_one`: the window Fourier transform
  $W(k, R) = 3[\sin(kR) - kR\cos(kR)]/(kR)^3$ (extended continuously by $1$ at $kR = 0$), its
  continuity and limit $W(k, R) \to 1$ as $k \to 0$, and the universal bound $|W(k, R)| \le 1$.
* `Papers.arxiv_2204_13098.topHatWindow3D_fourierTransform_eq`,
  `Papers.arxiv_2204_13098.topHatWindow3D_cos_integral_eq`: exact 3D Fourier transform identity
  and real cosine form via orthonormal-basis rotation, Fubini slicing, 2D disk area, and the
  fundamental theorem of calculus.
* `Papers.arxiv_2204_13098.topHatVariance`,
  `Papers.arxiv_2204_13098.volume_toSphere_univ_fin_three`,
  `Papers.arxiv_2204_13098.topHatVariance_eq_threeD_fourierIntegral`,
  `Papers.arxiv_2204_13098.topHatVariance_nonneg`: the isotropic 3D variance $\sigma_R^2$,
  unit 2-sphere surface area $4\pi$, equivalence with the 3D Fourier integral via polar
  coordinates, nonnegativity, and unfiltered upper bound.
* `Papers.arxiv_2204_13098.gumbelApproxMax`: the asymptotic Gumbel maximum estimate
  $\mu + \sigma\sqrt{2\ln N}$ with positivity, monotonicity, scaling, and connection to
  `TauCeti.Probability.gumbelMeasure` via `TauCeti.Probability.gumbelMeasure_Iic` and
  `TauCeti.Probability.integral_id_gumbelMeasure`, together with joint non-vacuity witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13098

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace

/-! ### Section 1: 3D Spherical Top-Hat Window Function -/

/-- Normalized 3D spherical top-hat window function $w_R(x)$ of radius $R$ on
`EuclideanSpace ℝ (Fin 3)`, taking the constant value $\frac{3}{4 \pi R^3}$ on the open ball
$B(0, R)$ and $0$ outside. -/
def topHatWindow3D (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Set.indicator (Metric.ball 0 R) (fun _ ↦ 3 / (4 * Real.pi * R ^ 3)) x

/-- Unapplied definitional equality for `topHatWindow3D`. -/
theorem topHatWindow3D_def :
    topHatWindow3D =
      fun R x ↦ Set.indicator (Metric.ball 0 R) (fun _ ↦ 3 / (4 * Real.pi * R ^ 3)) x := by rfl

/-- Pointwise evaluation of `topHatWindow3D`. -/
@[simp]
theorem topHatWindow3D_apply (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    topHatWindow3D R x =
      Set.indicator (Metric.ball 0 R) (fun _ ↦ 3 / (4 * Real.pi * R ^ 3)) x := by rfl

/-- Evaluation of `topHatWindow3D` strictly inside the ball of radius `R`. -/
theorem topHatWindow3D_of_mem {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ < R) :
    topHatWindow3D R x = 3 / (4 * Real.pi * R ^ 3) := by
  rw [topHatWindow3D_apply, Set.indicator_of_mem (mem_ball_zero_iff.mpr hx)]

/-- Evaluation of `topHatWindow3D` outside the open ball of radius `R`. -/
theorem topHatWindow3D_of_notMem {R : ℝ} {x : EuclideanSpace ℝ (Fin 3)} (hx : R ≤ ‖x‖) :
    topHatWindow3D R x = 0 := by
  rw [topHatWindow3D_apply, Set.indicator_of_notMem (by simpa [mem_ball_zero_iff] using hx)]

/-- The 3D spherical top-hat window function is nonnegative for `0 ≤ R`. -/
theorem topHatWindow3D_nonneg {R : ℝ} (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ topHatWindow3D R x := by
  rw [topHatWindow3D_apply]
  exact Set.indicator_nonneg (fun _ _ ↦ by positivity) x

/-- The 3D spherical top-hat window function is radial and hence even. -/
theorem topHatWindow3D_neg (R : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    topHatWindow3D R (-x) = topHatWindow3D R x := by
  simp only [topHatWindow3D_apply, Set.indicator, Metric.mem_ball, dist_zero_right, norm_neg]

/-- The 3D spherical top-hat window function is Lebesgue integrable on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem integrable_topHatWindow3D (R : ℝ) : Integrable (topHatWindow3D R) := by
  rw [topHatWindow3D_def]
  exact (integrableOn_const (C := 3 / (4 * Real.pi * R ^ 3))
    measure_ball_lt_top.ne).integrable_indicator measurableSet_ball

/-- The 3D spherical top-hat window function of radius `R > 0` integrates to `1` over space. -/
theorem topHatWindow3D_integral_eq_one {R : ℝ} (hR : 0 < R) :
    ∫ x : EuclideanSpace ℝ (Fin 3), topHatWindow3D R x = 1 := by
  simp_rw [topHatWindow3D_apply]
  rw [integral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, Measure.real_def,
    EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal (by positivity)]
  field_simp [Real.pi_ne_zero, hR.ne']

/-! ### Section 2: Top-Hat Window Fourier Transform and Analytical Properties -/

/-- Fourier transform of the 3D spherical top-hat window function:
$W(k, R) = \frac{3[\sin(kR) - kR\cos(kR)]}{(kR)^3}$ for $kR \neq 0$, extended continuously by
$1$ at $kR = 0$. -/
def topHatWindowFT (k R : ℝ) : ℝ :=
  if k * R = 0 then 1
  else 3 * (Real.sin (k * R) - (k * R) * Real.cos (k * R)) / (k * R) ^ 3

/-- Unapplied definitional equality for `topHatWindowFT`. -/
theorem topHatWindowFT_def :
    topHatWindowFT = fun k R ↦
      if k * R = 0 then 1
      else 3 * (Real.sin (k * R) - (k * R) * Real.cos (k * R)) / (k * R) ^ 3 := by rfl

/-- Pointwise evaluation of `topHatWindowFT`. -/
@[simp]
theorem topHatWindowFT_apply (k R : ℝ) :
    topHatWindowFT k R =
      if k * R = 0 then 1
      else 3 * (Real.sin (k * R) - (k * R) * Real.cos (k * R)) / (k * R) ^ 3 := by rfl

/-- Value of `topHatWindowFT` at `k = 0`. -/
theorem topHatWindowFT_zero_left (R : ℝ) : topHatWindowFT 0 R = 1 := by simp

/-- Value of `topHatWindowFT` at `R = 0`. -/
theorem topHatWindowFT_zero_right (k : ℝ) : topHatWindowFT k 0 = 1 := by simp

/-- Closed-form expression for `topHatWindowFT` when `k * R ≠ 0`. -/
theorem topHatWindowFT_of_ne_zero {k R : ℝ} (hkR : k * R ≠ 0) :
    topHatWindowFT k R =
      3 * (Real.sin (k * R) - (k * R) * Real.cos (k * R)) / (k * R) ^ 3 := by
  rw [topHatWindowFT_apply, ite_eq_right_iff.mpr]
  exact fun h ↦ absurd h hkR

/-- `topHatWindowFT` is even in the wavenumber `k`. -/
theorem topHatWindowFT_neg_left (k R : ℝ) : topHatWindowFT (-k) R = topHatWindowFT k R := by
  by_cases h : k * R = 0
  · have hneg : (-k) * R = 0 := by linarith
    simp [topHatWindowFT_apply, h, hneg]
  · have hneg : (-k) * R ≠ 0 := fun hz ↦ h (by linarith)
    rw [topHatWindowFT_of_ne_zero hneg, topHatWindowFT_of_ne_zero h, neg_mul, Real.sin_neg,
      Real.cos_neg]
    ring

/-- Symmetry of `topHatWindowFT` in `k` and `R`. -/
theorem topHatWindowFT_comm (k R : ℝ) : topHatWindowFT k R = topHatWindowFT R k := by
  simp only [topHatWindowFT_apply, mul_comm]

private def ballSliceAntideriv (a u t : ℝ) : ℝ :=
  (a ^ 2 - t ^ 2) * Real.sin (u * t) / u - 2 * t * Real.cos (u * t) / u ^ 2 +
    2 * Real.sin (u * t) / u ^ 3

private lemma hasDerivAt_ballSliceAntideriv (a : ℝ) {u : ℝ} (hu : u ≠ 0) (t : ℝ) :
    HasDerivAt (ballSliceAntideriv a u) ((a ^ 2 - t ^ 2) * Real.cos (u * t)) t := by
  have ht1 : HasDerivAt (fun s : ℝ ↦ a ^ 2 - s ^ 2) (-2 * t) t := by
    convert (hasDerivAt_const t (a ^ 2)).fun_sub (hasDerivAt_pow 2 t) using 1
    ring
  have hut : HasDerivAt (fun s : ℝ ↦ u * s) u t := by simpa using (hasDerivAt_id t).const_mul u
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (u * s)) (Real.cos (u * t) * u) t :=
    (Real.hasDerivAt_sin (u * t)).comp t hut
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (u * s)) (-Real.sin (u * t) * u) t :=
    (Real.hasDerivAt_cos (u * t)).comp t hut
  have ht2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
    simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
  have hd1 := (ht1.mul hsin).div_const u
  have hd2 := (ht2.mul hcos).div_const (u ^ 2)
  have hd3 := (hsin.const_mul 2).div_const (u ^ 3)
  refine (hd1.fun_sub hd2 |>.fun_add hd3).congr_deriv ?_
  field_simp [hu]
  ring

private lemma intervalIntegral_one_sub_sq_mul_cos (u : ℝ) :
    (3 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.cos (u * s) =
      if u = 0 then 1 else 3 * (Real.sin u - u * Real.cos u) / u ^ 3 := by
  by_cases hu : u = 0
  · subst hu
    have hzero : (fun s : ℝ ↦ (1 - s ^ 2) * Real.cos (0 * s)) = fun s ↦ (1 : ℝ) - s ^ 2 := by
      ext s; simp
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hzero,
      intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    have hint : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2) * Real.cos (u * s)) volume 0 1 :=
      ((continuous_const.sub (continuous_pow 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable 0 1
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (ballSliceAntideriv 1 u) ((1 - s ^ 2) * Real.cos (u * s)) s := fun s _ ↦ by
      simpa using hasDerivAt_ballSliceAntideriv 1 hu s
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hF0 : ballSliceAntideriv 1 u 0 = 0 := by simp [ballSliceAntideriv]
    have hF1 : ballSliceAntideriv 1 u 1 = 2 * (Real.sin u - u * Real.cos u) / u ^ 3 := by
      dsimp only [ballSliceAntideriv]; field_simp [hu]; ring
    rw [hF1, hF0, sub_zero]
    ring

/-- Integral representation of `topHatWindowFT`: for all `k, R : ℝ`,
`topHatWindowFT k R = (3 / 2) * ∫ s in 0..1, (1 - s^2) cos(k R s)`. -/
theorem topHatWindowFT_eq_intervalIntegral (k R : ℝ) :
    topHatWindowFT k R = (3 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.cos (k * R * s) := by
  rw [topHatWindowFT_apply, intervalIntegral_one_sub_sq_mul_cos (k * R)]

/-- Joint continuity of `(k, R) ↦ topHatWindowFT k R` on `ℝ × ℝ`. -/
theorem continuous_topHatWindowFT_uncurry : Continuous (Function.uncurry topHatWindowFT) := by
  have heq : Function.uncurry topHatWindowFT =
      fun p : ℝ × ℝ ↦ (3 / 2 : ℝ) * ∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.cos (p.1 * p.2 * s) := by
    ext ⟨k, R⟩; exact topHatWindowFT_eq_intervalIntegral k R
  rw [heq]
  refine continuous_const.mul
    (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1)
  exact (continuous_const.sub (continuous_snd.pow 2)).mul
    (Real.continuous_cos.comp ((continuous_fst.fst.mul continuous_fst.snd).mul continuous_snd))

/-- Continuity of `k ↦ topHatWindowFT k R` on all of `ℝ`. -/
theorem continuous_topHatWindowFT (R : ℝ) : Continuous (fun k ↦ topHatWindowFT k R) :=
  continuous_topHatWindowFT_uncurry.comp (continuous_id.prodMk continuous_const)

/-- Limit of `topHatWindowFT k R` as `k → 0` equals `1`. -/
theorem topHatWindowFT_tendsto_zero (R : ℝ) (_hR : 0 < R) :
    Filter.Tendsto (fun k ↦ topHatWindowFT k R) (𝓝 0) (𝓝 1) := by
  have h := (continuous_topHatWindowFT R).tendsto 0
  rwa [topHatWindowFT_zero_left] at h

/-- Universal bound `|topHatWindowFT k R| ≤ 1` for all `k, R : ℝ`. -/
theorem abs_topHatWindowFT_le_one (k R : ℝ) : |topHatWindowFT k R| ≤ 1 := by
  rw [topHatWindowFT_eq_intervalIntegral, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3 / 2)]
  have hint_bnd : IntervalIntegrable (fun s : ℝ ↦ (1 - s ^ 2)) volume 0 1 :=
    (continuous_const.sub (continuous_pow 2)).intervalIntegrable 0 1
  have hnorm :
      ‖∫ s in (0 : ℝ)..1, (1 - s ^ 2) * Real.cos (k * R * s)‖ ≤
        ∫ s in (0 : ℝ)..1, (1 - s ^ 2) := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun s hs ↦ ?_) hint_bnd
    have hs0 : 0 ≤ s := hs.1.le
    have hs1 : s ≤ 1 := hs.2
    have h1s : 0 ≤ 1 - s ^ 2 := by nlinarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1s]
    exact mul_le_of_le_one_right h1s (Real.abs_cos_le_one _)
  have hval : ∫ s in (0 : ℝ)..1, (1 - s ^ 2) = 2 / 3 := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
        ((continuous_pow 2).intervalIntegrable 0 1),
      intervalIntegral.integral_const, integral_pow]
    norm_num
  rw [Real.norm_eq_abs] at hnorm
  linarith [hnorm, hval]

private lemma measurableEquiv_rotSlice (ξ : EuclideanSpace ℝ (Fin 3)) (hξ : ξ ≠ 0) :
    ∃ e : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ (Fin 3),
      MeasurePreserving e volume volume ∧
        (∀ p : ℝ × EuclideanSpace ℝ (Fin 2), ⟪ξ, e p⟫_ℝ = ‖ξ‖ * p.1) ∧
        (∀ p : ℝ × EuclideanSpace ℝ (Fin 2), ‖e p‖ ^ 2 = p.1 ^ 2 + ‖p.2‖ ^ 2) := by
  have hk_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  let u : EuclideanSpace ℝ (Fin 3) := ‖ξ‖⁻¹ • ξ
  have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hk_pos.ne']
  have hv_ortho : Orthonormal ℝ (({(0 : Fin 3)} : Set (Fin 3)).domRestrict
      (fun i : Fin 3 ↦ if i = 0 then u else 0)) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hi : i.1 = 0 := Set.mem_singleton_iff.mp i.2
    have hj : j.1 = 0 := Set.mem_singleton_iff.mp j.2
    have hij : i = j := Subtype.ext (hi.trans hj.symm)
    subst hij
    simp [Set.domRestrict_apply, hi, hu_norm]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3)) (ι := Fin 3)
    (by simp) (v := fun i : Fin 3 ↦ if i = 0 then u else 0) (s := {(0 : Fin 3)}) hv_ortho
  have hb0 : b 0 = u := by simpa using hb 0 (Set.mem_singleton 0)
  let e₁ : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ (ℝ × (Fin 2 → ℝ)) :=
    (MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  let e₂ : (ℝ × (Fin 2 → ℝ)) ≃ᵐ (Fin 3 → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm
  let e₃ : (Fin 3 → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 3) := MeasurableEquiv.toLp 2 (Fin 3 → ℝ)
  let e₄ : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) := b.repr.symm.toMeasurableEquiv
  let e : (ℝ × EuclideanSpace ℝ (Fin 2)) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    (e₁.trans e₂).trans (e₃.trans e₄)
  have hmpe : MeasurePreserving e volume volume :=
    ((b.repr.symm.measurePreserving).comp (PiLp.volume_preserving_toLp (Fin 3))).comp
      (((MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 0).symm).comp
        ((MeasurePreserving.id volume).prod (PiLp.volume_preserving_ofLp (Fin 2))))
  have he_eq : ∀ t y, e (t, y) = b.repr.symm (WithLp.toLp 2 (Fin.cons t y.ofLp)) := fun t y ↦ by
    change e₄ (e₃ (e₂ (e₁ (t, y)))) = _
    have he1 : e₁ (t, y) = (t, y.ofLp) := rfl
    have he2 : e₂ (t, y.ofLp) = Fin.cons t y.ofLp :=
      MeasurableEquiv.piFinSuccAbove_zero_symm_apply_eq_cons t y.ofLp
    rw [he1, he2]
    rfl
  refine ⟨e, hmpe, ?_, ?_⟩
  · intro ⟨t, y⟩
    have hξu : ξ = ‖ξ‖ • b 0 := by rw [hb0]; simp [u, smul_smul, hk_pos.ne']
    nth_rw 1 [hξu]
    rw [he_eq t y, real_inner_smul_left, ← b.repr_apply_apply _ 0,
      LinearIsometryEquiv.apply_symm_apply]
    simp
  · intro ⟨t, y⟩
    rw [he_eq t y, b.repr.symm.norm_map, ← real_inner_self_eq_norm_sq, PiLp.inner_apply,
      Fin.sum_univ_succ]
    have hy_sq : ‖y‖ ^ 2 = ∑ i : Fin 2, y.ofLp i * y.ofLp i := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; rfl
    rw [hy_sq]
    simp [Fin.cons_zero, Fin.cons_succ, sq]

private lemma intervalIntegral_Rsq_sub_sq_mul_exp_neg_I (k R : ℝ) (hk : k ≠ 0) :
    ∫ t in (-R)..R, Complex.exp (-Complex.I * ↑(k * t)) * ↑(R ^ 2 - t ^ 2) =
      ((4 * (Real.sin (k * R) - (k * R) * Real.cos (k * R)) / k ^ 3 : ℝ) : ℂ) := by
  have hint_re : IntervalIntegrable (fun t : ℝ ↦ (R ^ 2 - t ^ 2) * Real.cos (k * t))
      volume (-R) R :=
    ((continuous_const.sub (continuous_pow 2)).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).intervalIntegrable (-R) R
  have hint_reC : IntervalIntegrable (fun t : ℝ ↦ (((R ^ 2 - t ^ 2) * Real.cos (k * t) : ℝ) : ℂ))
      volume (-R) R :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_pow 2)).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).intervalIntegrable
      (-R) R
  have hint_imC : IntervalIntegrable
      (fun t : ℝ ↦ ((-((R ^ 2 - t ^ 2) * Real.sin (k * t)) : ℝ) : ℂ)) volume (-R) R :=
    (Complex.continuous_ofReal.comp
      ((continuous_const.sub (continuous_pow 2)).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).intervalIntegrable
      (-R) R
  have heq : (fun t : ℝ ↦ Complex.exp (-Complex.I * ↑(k * t)) * ↑(R ^ 2 - t ^ 2)) =
      fun t : ℝ ↦ (↑((R ^ 2 - t ^ 2) * Real.cos (k * t)) : ℂ) +
        Complex.I * ↑(-((R ^ 2 - t ^ 2) * Real.sin (k * t))) := by
    ext t
    have harg : -Complex.I * ↑(k * t) = ↑(-(k * t)) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  rw [heq, intervalIntegral.integral_add hint_reC (hint_imC.const_mul Complex.I),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral.integral_ofReal]
  have hodd : Function.Odd (fun t : ℝ ↦ -((R ^ 2 - t ^ 2) * Real.sin (k * t))) := by
    intro t; simp only [neg_sq, mul_neg, Real.sin_neg]
  rw [intervalIntegral.integral_eq_zero_of_odd hodd R, Complex.ofReal_zero, mul_zero, add_zero]
  have hderiv : ∀ t ∈ Set.uIcc (-R) R,
      HasDerivAt (ballSliceAntideriv R k) ((R ^ 2 - t ^ 2) * Real.cos (k * t)) t :=
    fun t _ ↦ hasDerivAt_ballSliceAntideriv R hk t
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_re]
  congr 1
  dsimp only [ballSliceAntideriv]
  have hcos_neg : Real.cos (k * -R) = Real.cos (k * R) := by rw [mul_neg, Real.cos_neg]
  have hsin_neg : Real.sin (k * -R) = -Real.sin (k * R) := by rw [mul_neg, Real.sin_neg]
  rw [neg_sq, hcos_neg, hsin_neg]
  field_simp [hk]
  ring

private lemma integrable_topHatWindow3D_fourierIntegrand {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * (topHatWindow3D R x : ℂ)) := by
  refine (integrable_topHatWindow3D R).mono' ?_ ?_
  · refine (Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp
          (continuous_const.inner continuous_id)))).aestronglyMeasurable.mul ?_
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable
      (integrable_topHatWindow3D R).aestronglyMeasurable
  · filter_upwards with x
    have harg : -Complex.I * ↑⟪ξ, x⟫_ℝ = ↑(-⟪ξ, x⟫_ℝ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, harg, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (topHatWindow3D_nonneg hR.le x)]

private lemma integral_complex_ofReal {E : Type*} [MeasurableSpace E] {μ : Measure E}
    (f : E → ℝ) : ∫ x, (f x : ℂ) ∂μ = ↑(∫ x, f x ∂μ) :=
  integral_ofReal

/-- **Exact 3D Fourier transform of the spherical top-hat window function**: for every radius
`R > 0` and wavevector `ξ : EuclideanSpace ℝ (Fin 3)`,
$$\int_{\mathbb{R}^3} e^{-i \xi \cdot x} w_R(x)\,dx = W(\|\xi\|, R).$$ -/
theorem topHatWindow3D_fourierTransform_eq {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * (topHatWindow3D R x : ℂ) =
      (topHatWindowFT ‖ξ‖ R : ℂ) := by
  by_cases hξ : ξ = 0
  · subst hξ
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_mul, norm_zero, topHatWindowFT_zero_left, Complex.ofReal_one]
    rw [integral_complex_ofReal, topHatWindow3D_integral_eq_one hR, Complex.ofReal_one]
  · obtain ⟨e, hmpe, he_inner, he_norm⟩ := measurableEquiv_rotSlice ξ hξ
    let c : ℝ := 3 / (4 * Real.pi * R ^ 3)
    let f : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦
      Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * (topHatWindow3D R x : ℂ)
    have hf_int : Integrable f := integrable_topHatWindow3D_fourierIntegrand hR ξ
    have hcomp_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ f (e p)) :=
      (hmpe.integrable_comp_emb e.measurableEmbedding).mpr hf_int
    have hvol_prod : (volume : Measure (ℝ × EuclideanSpace ℝ (Fin 2))) = volume.prod volume := rfl
    rw [← hmpe.integral_comp' f, hvol_prod, MeasureTheory.integral_prod _ hcomp_int]
    have hslice : ∀ t : ℝ,
        (∫ y : EuclideanSpace ℝ (Fin 2), f (e (t, y))) =
          Set.indicator (Set.Ioo (-R) R)
            (fun s ↦ (3 / (4 * R ^ 3) : ℂ) *
              (Complex.exp (-Complex.I * ↑(‖ξ‖ * s)) * ↑(R ^ 2 - s ^ 2))) t := by
      intro t
      have hsub : (fun y : EuclideanSpace ℝ (Fin 2) ↦ f (e (t, y))) =
          fun y ↦ Complex.exp (-Complex.I * ↑(‖ξ‖ * t)) *
            ((Set.indicator {y : EuclideanSpace ℝ (Fin 2) | t ^ 2 + ‖y‖ ^ 2 < R ^ 2}
              (fun _ ↦ c) y : ℝ) : ℂ) := by
        ext y
        dsimp only [f]
        rw [he_inner (t, y), topHatWindow3D_apply]
        congr 2
        have hmem : e (t, y) ∈ Metric.ball 0 R ↔ t ^ 2 + ‖y‖ ^ 2 < R ^ 2 := by
          rw [mem_ball_zero_iff, ← he_norm (t, y)]
          exact sq_lt_sq₀ (norm_nonneg _) hR.le |>.symm
        by_cases hm : e (t, y) ∈ Metric.ball 0 R
        · rw [Set.indicator_of_mem hm, Set.indicator_of_mem (hmem.mp hm)]
        · rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem (mt hmem.mpr hm)]
      rw [hsub, integral_const_mul, integral_complex_ofReal]
      by_cases ht : t ∈ Set.Ioo (-R) R
      · have ht2 : t ^ 2 < R ^ 2 := by nlinarith [ht.1, ht.2]
        have hr_pos : 0 < R ^ 2 - t ^ 2 := sub_pos.mpr ht2
        let r : ℝ := √(R ^ 2 - t ^ 2)
        have hr_nonneg : 0 ≤ r := Real.sqrt_nonneg _
        have hr_sq : r ^ 2 = R ^ 2 - t ^ 2 := Real.sq_sqrt hr_pos.le
        have hset : {y : EuclideanSpace ℝ (Fin 2) | t ^ 2 + ‖y‖ ^ 2 < R ^ 2} =
            Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
          ext y
          rw [Set.mem_ofPred_eq, mem_ball_zero_iff]
          have h1 : t ^ 2 + ‖y‖ ^ 2 < R ^ 2 ↔ ‖y‖ ^ 2 < r ^ 2 := by
            rw [hr_sq]
            constructor <;> intro h <;> linarith
          exact h1.trans (sq_lt_sq₀ (norm_nonneg y) hr_nonneg)
        rw [Set.indicator_of_mem ht, hset, integral_indicator measurableSet_ball,
          setIntegral_const, smul_eq_mul, Measure.real_def, EuclideanSpace.volume_ball_fin_two,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr_nonneg,
          ENNReal.toReal_ofReal Real.pi_pos.le, hr_sq]
        have hcalc : ((R ^ 2 - t ^ 2) * Real.pi * c : ℝ) =
            (3 / (4 * R ^ 3)) * (R ^ 2 - t ^ 2) := by
          dsimp only [c]
          field_simp [Real.pi_ne_zero]
        rw [hcalc]
        push_cast
        ring
      · have hset : {y : EuclideanSpace ℝ (Fin 2) | t ^ 2 + ‖y‖ ^ 2 < R ^ 2} = ∅ := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
          have hR2 : R ^ 2 ≤ t ^ 2 := by
            rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at ht
            rcases ht with h | h <;> nlinarith
          linarith [sq_nonneg ‖y‖]
        rw [Set.indicator_of_notMem ht, hset, Set.indicator_empty, integral_zero,
          Complex.ofReal_zero, mul_zero]
    simp_rw [hslice]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith : -R ≤ R),
      intervalIntegral.integral_const_mul,
      intervalIntegral_Rsq_sub_sq_mul_exp_neg_I ‖ξ‖ R (norm_ne_zero_iff.mpr hξ),
      topHatWindowFT_of_ne_zero (mul_ne_zero (norm_ne_zero_iff.mpr hξ) hR.ne')]
    have hR_c : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hxi_c : (‖ξ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξ)
    push_cast
    field_simp [hR_c, hxi_c]

/-- Real-part cosine form of the 3D top-hat Fourier transform identity:
$\int_{\mathbb{R}^3} \cos(\xi \cdot x)\, w_R(x)\,dx = W(\|\xi\|, R)$. -/
theorem topHatWindow3D_cos_integral_eq {R : ℝ} (hR : 0 < R)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.cos ⟪ξ, x⟫_ℝ * topHatWindow3D R x =
      topHatWindowFT ‖ξ‖ R := by
  have hf_int := integrable_topHatWindow3D_fourierIntegrand hR ξ
  have hre := congrArg Complex.reCLM (topHatWindow3D_fourierTransform_eq hR ξ)
  rw [← Complex.reCLM.integral_comp_comm hf_int] at hre
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 3) ↦
      Complex.reCLM (Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * (topHatWindow3D R x : ℂ))) =
      fun x ↦ Real.cos ⟪ξ, x⟫_ℝ * topHatWindow3D R x := by
    ext x
    have harg : -Complex.I * ↑⟪ξ, x⟫_ℝ = ↑(-⟪ξ, x⟫_ℝ) * Complex.I := by
      push_cast; ring
    rw [Complex.reCLM_apply, harg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    ring
  rw [hcongr] at hre
  simpa [Complex.reCLM_apply] using hre

/-! ### Section 3: 3D Isotropic Variance $\sigma_R^2$ -/

/-- Cosmological 3D isotropic density-contrast variance $\sigma_R^2$ smoothed with a spherical
top-hat window of radius $R$:
$$\sigma_R^2 = \frac{1}{2\pi^2} \int_0^\infty P(k) W(k, R)^2 k^2 \, dk.$$ -/
def topHatVariance (P : ℝ → ℝ) (R : ℝ) : ℝ :=
  (1 / (2 * Real.pi ^ 2)) *
    ∫ k in Set.Ioi (0 : ℝ), P k * topHatWindowFT k R ^ 2 * k ^ 2

/-- Unapplied definitional equality for `topHatVariance`. -/
theorem topHatVariance_def :
    topHatVariance = fun P R ↦
      (1 / (2 * Real.pi ^ 2)) *
        ∫ k in Set.Ioi (0 : ℝ), P k * topHatWindowFT k R ^ 2 * k ^ 2 := by rfl

/-- Pointwise evaluation of `topHatVariance`. -/
@[simp]
theorem topHatVariance_apply (P : ℝ → ℝ) (R : ℝ) :
    topHatVariance P R =
      (1 / (2 * Real.pi ^ 2)) *
        ∫ k in Set.Ioi (0 : ℝ), P k * topHatWindowFT k R ^ 2 * k ^ 2 := by rfl

/-- The total surface measure of the unit 2-sphere in `EuclideanSpace ℝ (Fin 3)` is `4 * π`. -/
theorem volume_toSphere_univ_fin_three :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.real Set.univ = 4 * Real.pi := by
  have h := TauCeti.integral_Ioo_pow_mul_toSphere_real_univ
    (E := EuclideanSpace ℝ (Fin 3)) (μ := volume) (R := 1)
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have hint : ∫ s in Set.Ioo (0 : ℝ) 1, s ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) =
      1 / 3 := by
    rw [hfin, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    norm_num
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) =
      Real.pi * 4 / 3 := by
    rw [Measure.real_def, EuclideanSpace.volume_ball_fin_three, ENNReal.toReal_mul,
      ENNReal.toReal_pow, ENNReal.toReal_ofReal zero_le_one,
      ENNReal.toReal_ofReal (by positivity)]
    ring
  rw [hint, hvol] at h
  linarith

/-- Equivalence between the 3D Fourier-space integral and the 1D isotropic radial integral
`topHatVariance P R`:
$$\frac{1}{(2\pi)^3} \int_{\mathbb{R}^3} P(\|\xi\|) W(\|\xi\|, R)^2 \, d\xi = \sigma_R^2.$$ -/
theorem topHatVariance_eq_threeD_fourierIntegral (P : ℝ → ℝ) (R : ℝ)
    (hInt : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) ↦ P ‖ξ‖ * topHatWindowFT ‖ξ‖ R ^ 2)) :
    (1 / (2 * Real.pi) ^ 3) *
        ∫ ξ : EuclideanSpace ℝ (Fin 3), P ‖ξ‖ * topHatWindowFT ‖ξ‖ R ^ 2 =
      topHatVariance P R := by
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere _ hInt]
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  rw [hfin]
  have hinner : ∀ k ∈ Set.Ioi (0 : ℝ),
      k ^ (3 - 1) • ∫ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        P ‖k • (u : EuclideanSpace ℝ (Fin 3))‖ *
          topHatWindowFT ‖k • (u : EuclideanSpace ℝ (Fin 3))‖ R ^ 2
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (4 * Real.pi) * (P k * topHatWindowFT k R ^ 2 * k ^ 2) := by
    intro k hk
    have hk_pos : 0 < k := hk
    have hnorm : ∀ u : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ‖k • (u : EuclideanSpace ℝ (Fin 3))‖ = k := fun u ↦ by
      rw [norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hk_pos.le]
    simp_rw [hnorm, integral_const, smul_eq_mul, volume_toSphere_univ_fin_three]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_const_mul, topHatVariance_apply]
  field_simp [Real.pi_ne_zero]
  ring

/-- Nonnegativity of `topHatVariance P R` whenever `0 ≤ P k` for all `k > 0`. -/
theorem topHatVariance_nonneg {P : ℝ → ℝ} (hP : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ P k) (R : ℝ) :
    0 ≤ topHatVariance P R := by
  rw [topHatVariance_apply]
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun k hk ↦ ?_)
  exact mul_nonneg (mul_nonneg (hP k hk) (sq_nonneg _)) (sq_nonneg _)

/-- Monotonicity of `topHatVariance` in the power spectrum `P`. -/
theorem topHatVariance_mono {P Q : ℝ → ℝ} {R : ℝ}
    (hPQ : ∀ k ∈ Set.Ioi (0 : ℝ), P k ≤ Q k)
    (hP : IntegrableOn (fun k ↦ P k * topHatWindowFT k R ^ 2 * k ^ 2) (Set.Ioi 0))
    (hQ : IntegrableOn (fun k ↦ Q k * topHatWindowFT k R ^ 2 * k ^ 2) (Set.Ioi 0)) :
    topHatVariance P R ≤ topHatVariance Q R := by
  rw [topHatVariance_apply, topHatVariance_apply]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hP hQ measurableSet_Ioi fun k hk ↦ ?_) (by positivity)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hPQ k hk) (sq_nonneg _)) (sq_nonneg _)

private lemma variance_integrand_le_unfiltered {P : ℝ → ℝ} {k R : ℝ} (hk : 0 ≤ P k) :
    P k * topHatWindowFT k R ^ 2 * k ^ 2 ≤ P k * k ^ 2 := by
  have hw : topHatWindowFT k R ^ 2 ≤ 1 := by
    rw [← sq_abs]
    exact pow_le_one₀ (abs_nonneg _) (abs_topHatWindowFT_le_one k R)
  calc
    P k * topHatWindowFT k R ^ 2 * k ^ 2 = (P k * k ^ 2) * topHatWindowFT k R ^ 2 := by ring
    _ ≤ (P k * k ^ 2) * 1 := mul_le_mul_of_nonneg_left hw (mul_nonneg hk (sq_nonneg _))
    _ = P k * k ^ 2 := mul_one _

/-- Any nonnegative power spectrum satisfies the unfiltered upper bound
`topHatVariance P R ≤ (2 π^2)⁻¹ ∫_0^∞ P(k) k^2 dk`. -/
theorem topHatVariance_le_unfiltered {P : ℝ → ℝ} {R : ℝ}
    (hP : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ P k)
    (hInt : IntegrableOn (fun k ↦ P k * k ^ 2) (Set.Ioi 0)) :
    topHatVariance P R ≤ (1 / (2 * Real.pi ^ 2)) * ∫ k in Set.Ioi (0 : ℝ), P k * k ^ 2 := by
  have hIntW : IntegrableOn (fun k ↦ P k * topHatWindowFT k R ^ 2 * k ^ 2) (Set.Ioi 0) := by
    refine hInt.mono' ?_ ?_
    · refine (hInt.aestronglyMeasurable.mul
        ((continuous_topHatWindowFT R).pow 2).aestronglyMeasurable).congr ?_
      filter_upwards with k
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
      rw [Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (mul_nonneg (hP k hk) (sq_nonneg _)) (sq_nonneg _))]
      exact variance_integrand_le_unfiltered (hP k hk)
  rw [topHatVariance_apply]
  refine mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hIntW hInt measurableSet_Ioi fun k hk ↦
      variance_integrand_le_unfiltered (hP k hk)) (by positivity)

/-- As the smoothing radius `R → 0`, `topHatVariance P R` converges to the unfiltered variance
`(2 π^2)⁻¹ ∫_0^∞ P(k) k^2 dk`. -/
theorem topHatVariance_tendsto_zero_radius {P : ℝ → ℝ}
    (hP : ∀ k ∈ Set.Ioi (0 : ℝ), 0 ≤ P k)
    (hInt : IntegrableOn (fun k ↦ P k * k ^ 2) (Set.Ioi 0)) :
    Filter.Tendsto (fun R ↦ topHatVariance P R) (𝓝 0)
      (𝓝 ((1 / (2 * Real.pi ^ 2)) * ∫ k in Set.Ioi (0 : ℝ), P k * k ^ 2)) := by
  simp_rw [topHatVariance_apply]
  refine tendsto_const_nhds.mul ?_
  refine tendsto_integral_filter_of_dominated_convergence (fun k ↦ P k * k ^ 2) ?_ ?_ hInt ?_
  · filter_upwards with R
    refine (hInt.aestronglyMeasurable.mul
      ((continuous_topHatWindowFT R).pow 2).aestronglyMeasurable).congr ?_
    filter_upwards with k
    simp only [Pi.mul_apply, Pi.pow_apply]
    ring
  · filter_upwards with R
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (mul_nonneg (hP k hk) (sq_nonneg _)) (sq_nonneg _))]
    exact variance_integrand_le_unfiltered (hP k hk)
  · filter_upwards with k
    have hcontR : Continuous (fun R ↦ topHatWindowFT k R) :=
      continuous_topHatWindowFT_uncurry.comp (continuous_const.prodMk continuous_id)
    have htend : Filter.Tendsto (fun R ↦ topHatWindowFT k R) (𝓝 0) (𝓝 1) := by
      simpa [topHatWindowFT_zero_right] using hcontR.tendsto 0
    simpa using (tendsto_const_nhds.mul (htend.pow 2)).mul tendsto_const_nhds

/-! ### Section 4: Extreme-Value Gumbel Estimate and `gumbelMeasure` Connection -/

/-- Approximate expected sample maximum of `N` Gaussian draws with mean `μ` and standard
deviation `σ` from the Fisher--Tippett--Gnedenko Gumbel limit: `μ + σ * √(2 * ln N)`. -/
def gumbelApproxMax (μ σ : ℝ) (N : ℕ) : ℝ :=
  μ + σ * √(2 * Real.log N)

/-- Unapplied definitional equality for `gumbelApproxMax`. -/
theorem gumbelApproxMax_def :
    gumbelApproxMax = fun μ σ (N : ℕ) ↦ μ + σ * √(2 * Real.log N) := by rfl

/-- Pointwise evaluation of `gumbelApproxMax`. -/
@[simp]
theorem gumbelApproxMax_apply (μ σ : ℝ) (N : ℕ) :
    gumbelApproxMax μ σ N = μ + σ * √(2 * Real.log N) := by rfl

/-- For a single draw `N = 1`, `gumbelApproxMax` equals the mean `μ`. -/
theorem gumbelApproxMax_one (μ σ : ℝ) : gumbelApproxMax μ σ 1 = μ := by simp [gumbelApproxMax_apply]

/-- Zero-mean specialization `μ = 0` of `gumbelApproxMax`. -/
theorem gumbelApproxMax_zero_mean (σ : ℝ) (N : ℕ) :
    gumbelApproxMax 0 σ N = σ * √(2 * Real.log N) := by simp [gumbelApproxMax_apply]

/-- `gumbelApproxMax` dominates the mean `μ` whenever `0 ≤ σ`. -/
theorem gumbelApproxMax_ge_mean {μ σ : ℝ} (hσ : 0 ≤ σ) (N : ℕ) :
    μ ≤ gumbelApproxMax μ σ N := by
  rw [gumbelApproxMax_apply]
  exact le_add_of_nonneg_right (mul_nonneg hσ (Real.sqrt_nonneg _))

/-- Nonnegativity of `gumbelApproxMax` when `0 ≤ μ` and `0 ≤ σ`. -/
theorem gumbelApproxMax_nonneg {μ σ : ℝ} (hμ : 0 ≤ μ) (hσ : 0 ≤ σ) (N : ℕ) :
    0 ≤ gumbelApproxMax μ σ N :=
  hμ.trans (gumbelApproxMax_ge_mean hσ N)

/-- Strict positivity of `gumbelApproxMax` when `0 ≤ μ`, `0 < σ`, and `2 ≤ N`. -/
theorem gumbelApproxMax_pos {μ σ : ℝ} (hμ : 0 ≤ μ) (hσ : 0 < σ) {N : ℕ} (hN : 2 ≤ N) :
    0 < gumbelApproxMax μ σ N := by
  rw [gumbelApproxMax_apply]
  have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hlog : 0 < Real.log N := Real.log_pos h1N
  have hterm : 0 < σ * √(2 * Real.log N) := mul_pos hσ (Real.sqrt_pos.mpr (by positivity))
  linarith

/-- Monotonicity of `gumbelApproxMax` in the sample size `N ≥ 1` for `0 ≤ σ`. -/
theorem gumbelApproxMax_mono_N {μ σ : ℝ} (hσ : 0 ≤ σ) {M N : ℕ} (hM : 1 ≤ M) (hMN : M ≤ N) :
    gumbelApproxMax μ σ M ≤ gumbelApproxMax μ σ N := by
  rw [gumbelApproxMax_apply, gumbelApproxMax_apply]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMN_r : (M : ℝ) ≤ N := by exact_mod_cast hMN
  gcongr

/-- Strict monotonicity of `gumbelApproxMax` in the sample size `N ≥ 1` for `0 < σ`. -/
theorem gumbelApproxMax_strictMono_N {μ σ : ℝ} (hσ : 0 < σ) {M N : ℕ}
    (hM : 1 ≤ M) (hMN : M < N) :
    gumbelApproxMax μ σ M < gumbelApproxMax μ σ N := by
  rw [gumbelApproxMax_apply, gumbelApproxMax_apply]
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hMN_r : (M : ℝ) < N := by exact_mod_cast hMN
  have hlog : Real.log M < Real.log N := Real.log_lt_log hM0 hMN_r
  have hsqrt : √(2 * Real.log M) < √(2 * Real.log N) := Real.sqrt_lt_sqrt (by
    have h1M : (1 : ℝ) ≤ M := by exact_mod_cast hM
    exact mul_nonneg (by norm_num) (Real.log_nonneg h1M)) (by linarith)
  linarith [mul_lt_mul_of_pos_left hsqrt hσ]

/-- Monotonicity of `gumbelApproxMax` in the standard deviation `σ`. -/
theorem gumbelApproxMax_mono_sigma {μ σ₁ σ₂ : ℝ} (hσ : σ₁ ≤ σ₂) (N : ℕ) :
    gumbelApproxMax μ σ₁ N ≤ gumbelApproxMax μ σ₂ N := by
  rw [gumbelApproxMax_apply, gumbelApproxMax_apply]
  exact add_le_add_right (mul_le_mul_of_nonneg_right hσ (Real.sqrt_nonneg _)) μ

/-- Affine scaling law for `gumbelApproxMax`. -/
theorem gumbelApproxMax_affine (μ σ a b : ℝ) (N : ℕ) :
    a + b * gumbelApproxMax μ σ N = gumbelApproxMax (a + b * μ) (b * σ) N := by
  rw [gumbelApproxMax_apply, gumbelApproxMax_apply]
  ring

/-- Antitonicity of the simulation grid smoothing radius `R = √3 * L / N_grid^(1/3)` in the
3D grid count `N_grid ≥ 1`. -/
theorem simTopHatRadius_antitone {L : ℝ} (hL : 0 ≤ L) {N₁ N₂ : ℕ}
    (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N₂) :
    √3 * (L / (N₂ : ℝ) ^ ((1 : ℝ) / 3)) ≤ √3 * (L / (N₁ : ℝ) ^ ((1 : ℝ) / 3)) := by
  have h1 : (0 : ℝ) < N₁ := by exact_mod_cast (by omega : 0 < N₁)
  have h12 : (N₁ : ℝ) ≤ N₂ := by exact_mod_cast hN
  have hrpow : (N₁ : ℝ) ^ ((1 : ℝ) / 3) ≤ (N₂ : ℝ) ^ ((1 : ℝ) / 3) :=
    Real.rpow_le_rpow h1.le h12 (by norm_num)
  have hrpos : 0 < (N₁ : ℝ) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos h1 _
  gcongr

/-- Variance-driven extreme-value estimate using `σ = √(topHatVariance P R)`. -/
theorem gumbelApproxMax_topHatVariance (P : ℝ → ℝ) (R : ℝ) (N : ℕ) :
    gumbelApproxMax 0 √(topHatVariance P R) N = √(topHatVariance P R) * √(2 * Real.log N) :=
  gumbelApproxMax_zero_mean _ N

/-- Exact Gumbel CDF relation for `TauCeti.Probability.gumbelMeasure` centered at
`gumbelApproxMax μ σ N` with positive scale `s`, via `TauCeti.Probability.gumbelMeasure_Iic`. -/
theorem gumbelApproxMax_gumbelMeasure_Iic {s : ℝ} (hs : 0 < s) (μ σ : ℝ) (N : ℕ) (x : ℝ) :
    TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s (Set.Iic x) =
      ENNReal.ofReal (Real.exp (-Real.exp (-((x - gumbelApproxMax μ σ N) / s)))) :=
  TauCeti.Probability.gumbelMeasure_Iic hs (gumbelApproxMax μ σ N) x

/-- Evaluating `TauCeti.Probability.gumbelMeasure` at its location `x = gumbelApproxMax μ σ N`
yields the canonical Gumbel mode probability `exp(-1)`. -/
theorem gumbelApproxMax_gumbelMeasure_Iic_mode {s : ℝ} (hs : 0 < s) (μ σ : ℝ) (N : ℕ) :
    TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s
        (Set.Iic (gumbelApproxMax μ σ N)) =
      ENNReal.ofReal (Real.exp (-1)) := by
  rw [gumbelApproxMax_gumbelMeasure_Iic hs, sub_self, zero_div, neg_zero, Real.exp_zero]

/-- Real-valued CDF of `TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s`. -/
theorem gumbelApproxMax_gumbelMeasure_cdf_eq {s : ℝ} (hs : 0 < s) (μ σ : ℝ) (N : ℕ) (x : ℝ) :
    ProbabilityTheory.cdf (TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s) x =
      Real.exp (-Real.exp (-((x - gumbelApproxMax μ σ N) / s))) :=
  TauCeti.Probability.cdf_gumbelMeasure_eq hs (gumbelApproxMax μ σ N) x

/-- Exact expectation of `TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s`, showing
that `gumbelApproxMax μ σ N` matches the Gumbel mean up to `s * γ`. -/
theorem gumbelApproxMax_gumbelMeasure_mean {s : ℝ} (hs : 0 < s) (μ σ : ℝ) (N : ℕ) :
    ∫ x, x ∂(TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s) =
      gumbelApproxMax μ σ N + s * Real.eulerMascheroniConstant :=
  TauCeti.Probability.integral_id_gumbelMeasure hs (gumbelApproxMax μ σ N)

/-- With the Gaussian extreme-value Gumbel scale `s = σ / √(2 * ln N)` (`σ > 0`, `N ≥ 2`),
`TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s` is a genuine probability measure
whose CDF satisfies `gumbelMeasure_Iic` and whose mean equals
`gumbelApproxMax μ σ N + (σ / √(2 * ln N)) * γ`. -/
theorem gumbelApproxMax_gumbelMeasure_gaussianScale {σ : ℝ} (hσ : 0 < σ)
    (μ : ℝ) {N : ℕ} (hN : 2 ≤ N) :
    let s : ℝ := σ / √(2 * Real.log N)
    0 < s ∧
      IsProbabilityMeasure (TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s) ∧
      (∀ x : ℝ, TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s (Set.Iic x) =
        ENNReal.ofReal (Real.exp (-Real.exp (-((x - gumbelApproxMax μ σ N) / s))))) ∧
      ∫ x, x ∂(TauCeti.Probability.gumbelMeasure (gumbelApproxMax μ σ N) s) =
        gumbelApproxMax μ σ N + s * Real.eulerMascheroniConstant := by
  dsimp only
  have h1N : (1 : ℝ) < N := by exact_mod_cast (by omega : 1 < N)
  have hsqrt : 0 < √(2 * Real.log N) := Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos h1N))
  have hs : 0 < σ / √(2 * Real.log N) := div_pos hσ hsqrt
  exact ⟨hs, TauCeti.Probability.isProbabilityMeasure_gumbelMeasure hs _,
    fun x ↦ gumbelApproxMax_gumbelMeasure_Iic hs μ σ N x,
    gumbelApproxMax_gumbelMeasure_mean hs μ σ N⟩

/-! ### Section 5: Joint Non-Vacuity Witness -/

/-- Joint non-vacuity witness instantiating the analytical hypothesis bundles across this module
for the smooth strictly positive Gaussian power spectrum `P(k) = exp(-k^2)`, radius `R = 1`,
wavevector `ξ = e₀`, and grid size `N = 1000`. -/
theorem windowFourier_joint_nonvacuity_witness :
    let R : ℝ := 1
    let ξ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let P : ℝ → ℝ := fun k ↦ Real.exp (-k ^ 2)
    let N : ℕ := 1000
    0 < R ∧ ξ ≠ 0 ∧ (∀ k : ℝ, 0 < P k) ∧
      (∫ x : EuclideanSpace ℝ (Fin 3), topHatWindow3D R x = 1) ∧
      (∫ x : EuclideanSpace ℝ (Fin 3),
        Complex.exp (-Complex.I * ↑⟪ξ, x⟫_ℝ) * (topHatWindow3D R x : ℂ) =
          (topHatWindowFT ‖ξ‖ R : ℂ)) ∧
      Integrable (fun η : EuclideanSpace ℝ (Fin 3) ↦ P ‖η‖ * topHatWindowFT ‖η‖ R ^ 2) ∧
      0 < topHatVariance P R ∧
      ((1 / (2 * Real.pi) ^ 3) *
        ∫ η : EuclideanSpace ℝ (Fin 3), P ‖η‖ * topHatWindowFT ‖η‖ R ^ 2 =
          topHatVariance P R) ∧
      0 < gumbelApproxMax 0 √(topHatVariance P R) N ∧
      TauCeti.Probability.gumbelMeasure (gumbelApproxMax 0 √(topHatVariance P R) N)
        (√(topHatVariance P R) / √(2 * Real.log N))
        (Set.Iic (gumbelApproxMax 0 √(topHatVariance P R) N)) = ENNReal.ofReal (Real.exp (-1)) := by
  dsimp only
  have hR : (0 : ℝ) < 1 := one_pos
  have hξ : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ≠ 0 := by
    intro h; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
  have hP_pos : ∀ k : ℝ, 0 < Real.exp (-k ^ 2) := fun k ↦ Real.exp_pos _
  have hP_int : Integrable (fun η : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-‖η‖ ^ 2)) := by
    have hpi : Integrable (fun x : Fin 3 → ℝ ↦ ∏ i : Fin 3, Real.exp (-(x i) ^ 2)) :=
      Integrable.fintype_prod (fun _ ↦ by
        simpa [neg_one_mul] using integrable_exp_neg_mul_sq one_pos)
    have hcomp := (PiLp.volume_preserving_ofLp (Fin 3)).integrable_comp_emb
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.measurableEmbedding |>.mpr hpi
    refine hcomp.congr ?_
    filter_upwards with η
    have hsq : ‖η‖ ^ 2 = ∑ i : Fin 3, (η.ofLp i) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [sq]
    rw [Function.comp_apply, hsq, ← Finset.sum_neg_distrib, Real.exp_sum]
  have hInt : Integrable (fun η : EuclideanSpace ℝ (Fin 3) ↦
      Real.exp (-‖η‖ ^ 2) * topHatWindowFT ‖η‖ 1 ^ 2) := by
    refine hP_int.mono' ?_ ?_
    · exact ((Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul
        ((continuous_topHatWindowFT 1).comp continuous_norm |>.pow 2)).aestronglyMeasurable
    · filter_upwards with η
      have hW : topHatWindowFT ‖η‖ 1 ^ 2 ≤ 1 := by
        rw [← sq_abs]
        exact pow_le_one₀ (abs_nonneg _) (abs_topHatWindowFT_le_one _ _)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))]
      exact mul_le_of_le_one_right (Real.exp_pos _).le hW
  have h3D_pos :
      0 < ∫ η : EuclideanSpace ℝ (Fin 3), Real.exp (-‖η‖ ^ 2) * topHatWindowFT ‖η‖ 1 ^ 2 := by
    refine MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero (x := 0) ?_ hInt ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_norm.pow 2).neg).mul
        ((continuous_topHatWindowFT 1).comp continuous_norm |>.pow 2)
    · intro η
      exact mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
    · simp
  have hvar_eq := topHatVariance_eq_threeD_fourierIntegral (fun k ↦ Real.exp (-k ^ 2)) 1 hInt
  have hvar_pos : 0 < topHatVariance (fun k ↦ Real.exp (-k ^ 2)) 1 := by
    rw [← hvar_eq]
    exact mul_pos (by positivity) h3D_pos
  have hσ_pos : 0 < √(topHatVariance (fun k ↦ Real.exp (-k ^ 2)) 1) :=
    Real.sqrt_pos.mpr hvar_pos
  have h1000 : (2 : ℕ) ≤ 1000 := by decide
  have h1k : (1 : ℝ) < (1000 : ℕ) := by norm_num
  have hs_pos : 0 < √(topHatVariance (fun k ↦ Real.exp (-k ^ 2)) 1) / √(2 * Real.log 1000) :=
    div_pos hσ_pos (Real.sqrt_pos.mpr (mul_pos two_pos (Real.log_pos h1k)))
  refine ⟨hR, hξ, hP_pos, topHatWindow3D_integral_eq_one hR,
    topHatWindow3D_fourierTransform_eq hR _, hInt, hvar_pos, hvar_eq,
    gumbelApproxMax_pos le_rfl hσ_pos h1000, ?_⟩
  simpa using gumbelApproxMax_gumbelMeasure_Iic_mode hs_pos 0
    √(topHatVariance (fun k ↦ Real.exp (-k ^ 2)) 1) 1000

end Papers.arxiv_2204_13098

end

end

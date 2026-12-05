module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wei Guo, Jing-Mei Qiu, "A conservative low
   rank tensor method for the Vlasov dynamics", arXiv:2201.10397,
   https://arxiv.org/abs/2201.10397, DOI: https://doi.org/10.1137/22m1473960. Original paper
   copyright (c) 2022 Wei Guo, Jing-Mei Qiu, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_10397.ContinuousBalance
public import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
public import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# Continuous Weighted $L^2_w(\mathbb{R})$ Space and Gaussian Moments

Formalizes Gaussian weights $w_a(v) = \exp(-a v^2)$, weighted $L^2_w(\mathbb{R})$ inner
products and norms, rescaled distributions $\tilde{f} = f / w$ (`\label{eq: rescale_f}`),
`TauCeti.weightL2Isometry` bridges, and Gaussian moments/orthogonality relations from Guo--Qiu
(arXiv:2201.10397, Section 3.2).

## Main declarations

* Gaussian weights and weighted measure: `gaussianWeight`, `stdGaussianWeight`,
  `gaussianWeightedMeasure`.
* Weighted inner product, norm, and rescaling: `contWeightedInner`, `contWeightedNormSq`,
  `contWeightedNorm`, `contWeightedRescale`.
* $L^2_w(\mathbb{R})$ bridges and integrability: `integrable_poly_mul_gaussianWeight`,
  `memLp_poly_gaussianWeightedMeasure`, `memLp_gaussianWeightedMeasure_iff_sqrt_mul`,
  `contWeightedInner_eq_inner_weightL2Isometry`, `integrable_poly_mul_of_memLp_rescale`,
  `integrable_moments_of_memLp_rescale`.
* Gaussian moments and orthogonality: `hermite_eval_012`, `contWeightedMoments_std`,
  `contWeightedMoments_gaussianWeight`.
-/

@[expose] public section

namespace Papers.arxiv_2201_10397

open MeasureTheory Polynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology

section WeightedL2AndMoments

/-- Gaussian weight $w_a(v) = \exp(-a v^2)$. -/
noncomputable def gaussianWeight (a v : ℝ) : ℝ := Real.exp (-(a * v ^ 2))

theorem gaussianWeight_def (a v : ℝ) : gaussianWeight a v = Real.exp (-(a * v ^ 2)) := rfl

@[simp, grind =] theorem gaussianWeight_zero_arg (a : ℝ) : gaussianWeight a 0 = 1 := by
  simp [gaussianWeight_def]

@[simp, grind =] theorem gaussianWeight_neg (a v : ℝ) :
    gaussianWeight a (-v) = gaussianWeight a v := by simp [gaussianWeight_def]

theorem gaussianWeight_pos (a v : ℝ) : 0 < gaussianWeight a v := Real.exp_pos _

theorem gaussianWeight_ne_zero (a v : ℝ) : gaussianWeight a v ≠ 0 := (gaussianWeight_pos a v).ne'

theorem continuous_gaussianWeight (a : ℝ) : Continuous (gaussianWeight a) := by
  have heq : gaussianWeight a = fun v ↦ Real.exp (-(a * v ^ 2)) := funext (gaussianWeight_def a)
  rw [heq]; fun_prop

theorem measurable_gaussianWeight (a : ℝ) : Measurable (gaussianWeight a) :=
  (continuous_gaussianWeight a).measurable

/-- Standard Gaussian weight $w_{1/2}(v) = \exp(-v^2 / 2)$. -/
noncomputable def stdGaussianWeight : ℝ → ℝ := gaussianWeight (1 / 2)

theorem stdGaussianWeight_def : stdGaussianWeight = gaussianWeight (1 / 2) := rfl

theorem stdGaussianWeight_apply (v : ℝ) : stdGaussianWeight v = Real.exp (-(v ^ 2 / 2)) := by
  rw [stdGaussianWeight_def, gaussianWeight_def]; ring_nf

/-- Weighted Gaussian measure $w_a(v)\, dv$ on $\mathbb{R}$. -/
noncomputable def gaussianWeightedMeasure (a : ℝ) : Measure ℝ :=
  volume.withDensity fun v ↦ ENNReal.ofReal (gaussianWeight a v)

theorem gaussianWeightedMeasure_def (a : ℝ) : gaussianWeightedMeasure a =
    volume.withDensity fun v ↦ ENNReal.ofReal (gaussianWeight a v) := rfl

/-- Weighted $L^2_w(\mathbb{R})$ inner product
$\langle f, g \rangle_w = \int f(v) g(v) w(v)\, dv$. -/
noncomputable def contWeightedInner (w f g : ℝ → ℝ) : ℝ := ∫ v, f v * g v * w v

theorem contWeightedInner_def (w f g : ℝ → ℝ) :
    contWeightedInner w f g = ∫ v, f v * g v * w v := rfl

@[simp, grind =] theorem contWeightedInner_zero_left (w g : ℝ → ℝ) :
    contWeightedInner w 0 g = 0 := by simp [contWeightedInner_def]

@[simp, grind =] theorem contWeightedInner_zero_right (w f : ℝ → ℝ) :
    contWeightedInner w f 0 = 0 := by simp [contWeightedInner_def]

@[simp, grind =] theorem contWeightedInner_neg_left (w f g : ℝ → ℝ) :
    contWeightedInner w (-f) g = -contWeightedInner w f g := by
  simp [contWeightedInner_def, integral_neg]

@[simp, grind =] theorem contWeightedInner_neg_right (w f g : ℝ → ℝ) :
    contWeightedInner w f (-g) = -contWeightedInner w f g := by
  simp [contWeightedInner_def, integral_neg]

theorem contWeightedInner_symm (w f g : ℝ → ℝ) :
    contWeightedInner w f g = contWeightedInner w g f := by
  simp only [contWeightedInner_def, mul_comm (f _) (g _)]

theorem contWeightedInner_add_left {w f₁ f₂ g : ℝ → ℝ}
    (hf₁ : Integrable (fun v ↦ f₁ v * g v * w v)) (hf₂ : Integrable (fun v ↦ f₂ v * g v * w v)) :
    contWeightedInner w (f₁ + f₂) g = contWeightedInner w f₁ g + contWeightedInner w f₂ g := by
  simp only [contWeightedInner_def, Pi.add_apply, add_mul]; exact integral_add hf₁ hf₂

theorem contWeightedInner_add_right {w f g₁ g₂ : ℝ → ℝ}
    (hg₁ : Integrable (fun v ↦ f v * g₁ v * w v)) (hg₂ : Integrable (fun v ↦ f v * g₂ v * w v)) :
    contWeightedInner w f (g₁ + g₂) = contWeightedInner w f g₁ + contWeightedInner w f g₂ := by
  rw [contWeightedInner_symm, contWeightedInner_add_left
    (by simpa only [mul_comm (g₁ _) (f _)] using hg₁)
    (by simpa only [mul_comm (g₂ _) (f _)] using hg₂),
    contWeightedInner_symm w g₁ f, contWeightedInner_symm w g₂ f]

theorem contWeightedInner_smul_left (w : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    contWeightedInner w (c • f) g = c * contWeightedInner w f g := by
  simp only [contWeightedInner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem contWeightedInner_smul_right (w : ℝ → ℝ) (c : ℝ) (f g : ℝ → ℝ) :
    contWeightedInner w f (c • g) = c * contWeightedInner w f g := by
  rw [contWeightedInner_symm, contWeightedInner_smul_left, contWeightedInner_symm]

/-- Weighted $L^2_w(\mathbb{R})$ squared norm $\|f\|_w^2 = \langle f, f \rangle_w$. -/
noncomputable def contWeightedNormSq (w f : ℝ → ℝ) : ℝ := contWeightedInner w f f

theorem contWeightedNormSq_def (w f : ℝ → ℝ) :
    contWeightedNormSq w f = contWeightedInner w f f := rfl

@[simp, grind =] theorem contWeightedNormSq_zero (w : ℝ → ℝ) : contWeightedNormSq w 0 = 0 := by
  rw [contWeightedNormSq_def, contWeightedInner_zero_left]

@[simp, grind =] theorem contWeightedNormSq_neg (w f : ℝ → ℝ) :
    contWeightedNormSq w (-f) = contWeightedNormSq w f := by
  rw [contWeightedNormSq_def, contWeightedInner_neg_left, contWeightedInner_neg_right, neg_neg,
    contWeightedNormSq_def]

@[simp, grind =] theorem contWeightedNormSq_smul (w : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    contWeightedNormSq w (c • f) = c ^ 2 * contWeightedNormSq w f := by
  rw [contWeightedNormSq_def, contWeightedInner_smul_left, contWeightedInner_smul_right,
    contWeightedNormSq_def]; ring

/-- Weighted $L^2_w(\mathbb{R})$ norm $\|f\|_w = \sqrt{\|f\|_w^2}$. -/
noncomputable def contWeightedNorm (w f : ℝ → ℝ) : ℝ := Real.sqrt (contWeightedNormSq w f)

theorem contWeightedNorm_def (w f : ℝ → ℝ) :
    contWeightedNorm w f = Real.sqrt (contWeightedNormSq w f) := rfl

@[simp, grind =] theorem contWeightedNorm_zero (w : ℝ → ℝ) : contWeightedNorm w 0 = 0 := by
  rw [contWeightedNorm_def, contWeightedNormSq_zero, Real.sqrt_zero]

@[simp, grind =] theorem contWeightedNorm_neg (w f : ℝ → ℝ) :
    contWeightedNorm w (-f) = contWeightedNorm w f := by
  rw [contWeightedNorm_def, contWeightedNormSq_neg, contWeightedNorm_def]

@[simp, grind =] theorem contWeightedNorm_smul (w : ℝ → ℝ) (c : ℝ) (f : ℝ → ℝ) :
    contWeightedNorm w (c • f) = |c| * contWeightedNorm w f := by
  rw [contWeightedNorm_def, contWeightedNormSq_smul, Real.sqrt_mul (sq_nonneg c),
    Real.sqrt_sq_eq_abs, contWeightedNorm_def]

/-- Rescaled distribution $\tilde{f}(v) = f(v) / w(v)$ (`\label{eq: rescale_f}`). -/
noncomputable def contWeightedRescale (w f : ℝ → ℝ) (v : ℝ) : ℝ := f v / w v

theorem contWeightedRescale_def (w f : ℝ → ℝ) (v : ℝ) :
    contWeightedRescale w f v = f v / w v := rfl

@[simp, grind =] theorem contWeightedRescale_zero (w : ℝ → ℝ) (v : ℝ) :
    contWeightedRescale w 0 v = 0 := by simp [contWeightedRescale_def]

@[simp, grind =] theorem contWeightedRescale_neg (w f : ℝ → ℝ) (v : ℝ) :
    contWeightedRescale w (-f) v = -contWeightedRescale w f v := by
  simp [contWeightedRescale_def, neg_div]

/-- Polynomial integrability against `gaussianWeight a` (`0 < a`) via
`TauCeti.integrable_eval_mul_gaussianEnvelope`. -/
theorem integrable_poly_mul_gaussianWeight {a : ℝ} (ha : 0 < a) (q : ℝ[X]) :
    Integrable (fun v ↦ q.eval v * gaussianWeight a v) := by
  let w₀ : ℝ≥0 := ⟨(2 * a)⁻¹, by positivity⟩
  have hw₀ : w₀ ≠ 0 := fun h ↦
    (inv_pos.mpr (by positivity : 0 < 2 * a)).ne' (congrArg NNReal.toReal h)
  refine (TauCeti.integrable_eval_mul_gaussianEnvelope 0 q hw₀).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [gaussianWeight_def, show -(v - 0) ^ 2 / (2 * (w₀ : ℝ)) = -(a * v ^ 2) by
    change -(v - 0) ^ 2 / (2 * (2 * a)⁻¹) = -(a * v ^ 2); simp only [sub_zero]; field_simp]

/-- Every polynomial lies in $L^2(\mathrm{gaussianWeightedMeasure}\; a)$ for $0 < a$. -/
theorem memLp_poly_gaussianWeightedMeasure {a : ℝ} (ha : 0 < a) (q : ℝ[X]) :
    MemLp (fun v ↦ q.eval v) 2 (gaussianWeightedMeasure a) := by
  rw [memLp_two_iff_integrable_sq (q.continuous.aestronglyMeasurable),
    gaussianWeightedMeasure_def, integrable_withDensity_iff
      (measurable_gaussianWeight a).ennreal_ofReal (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine (integrable_poly_mul_gaussianWeight ha (q ^ 2)).congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight_pos a v).le, Polynomial.eval_pow, mul_comm]

/-- Bridge to `TauCeti.weightL2Isometry`: $L^2(w_a\,dv)$ membership is equivalent to
Lebesgue $L^2$ membership of $\sqrt{w_a} \cdot h$. -/
theorem memLp_gaussianWeightedMeasure_iff_sqrt_mul {a : ℝ} {h : ℝ → ℝ}
    (hm : AEStronglyMeasurable h volume) :
    MemLp h 2 (gaussianWeightedMeasure a) ↔
      MemLp (fun v ↦ Real.sqrt (gaussianWeight a v) * h v) 2 volume := by
  have hwm : AEMeasurable (gaussianWeight a) volume := (continuous_gaussianWeight a).aemeasurable
  have hnorm : eLpNorm (fun v ↦ Real.sqrt (gaussianWeight a v) * h v) 2 volume =
      eLpNorm h 2 (gaussianWeightedMeasure a) := by
    simpa only [smul_eq_mul, gaussianWeightedMeasure_def] using
      TauCeti.eLpNorm_sqrt_smul_eq_eLpNorm_withDensity volume (gaussianWeight a) hwm hm
  rw [memLp_iff, memLp_iff, hnorm]

/-- Inner-product bridge via `TauCeti.weightL2Isometry`. -/
theorem contWeightedInner_eq_inner_weightL2Isometry (a : ℝ) {g₁ g₂ : ℝ → ℝ}
    (hg₁ : MemLp g₁ 2 (gaussianWeightedMeasure a))
    (hg₂ : MemLp g₂ 2 (gaussianWeightedMeasure a)) :
    contWeightedInner (gaussianWeight a) g₁ g₂ =
      ⟪TauCeti.weightL2Isometry ℝ volume (gaussianWeight a)
          (ae_of_all _ (gaussianWeight_pos a)) (continuous_gaussianWeight a).aemeasurable
          (hg₁.toLp g₁),
        TauCeti.weightL2Isometry ℝ volume (gaussianWeight a)
          (ae_of_all _ (gaussianWeight_pos a)) (continuous_gaussianWeight a).aemeasurable
          (hg₂.toLp g₂)⟫ := by
  have hinner :
      ⟪TauCeti.weightL2Isometry (E := ℝ) ℝ volume (gaussianWeight a)
          (ae_of_all _ (gaussianWeight_pos a)) (continuous_gaussianWeight a).aemeasurable
          (hg₁.toLp g₁),
        TauCeti.weightL2Isometry (E := ℝ) ℝ volume (gaussianWeight a)
          (ae_of_all _ (gaussianWeight_pos a)) (continuous_gaussianWeight a).aemeasurable
          (hg₂.toLp g₂)⟫ =
        ⟪(hg₁.toLp g₁ : Lp ℝ 2 (gaussianWeightedMeasure a)),
          (hg₂.toLp g₂ : Lp ℝ 2 (gaussianWeightedMeasure a))⟫ :=
    (TauCeti.weightL2Isometry (E := ℝ) ℝ volume (gaussianWeight a)
      (ae_of_all _ (gaussianWeight_pos a))
      (continuous_gaussianWeight a).aemeasurable).inner_map_map (hg₁.toLp g₁) (hg₂.toLp g₂)
  have hcongr : ∫ v, ⟪(hg₁.toLp g₁) v, (hg₂.toLp g₂) v⟫ ∂gaussianWeightedMeasure a =
      ∫ v, g₁ v * g₂ v ∂gaussianWeightedMeasure a := by
    refine integral_congr_ae ?_
    filter_upwards [hg₁.coeFn_toLp, hg₂.coeFn_toLp] with v h1 h2
    simp only [RCLike.inner_apply, conj_trivial, h1, h2, mul_comm]
  rw [hinner, L2.inner_def, hcongr, gaussianWeightedMeasure_def,
    integral_withDensity_eq_integral_toReal_smul (measurable_gaussianWeight a).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), contWeightedInner_def]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (gaussianWeight_pos a v).le]; ring

/-- Any $g$ with $\tilde{g} = g / w_a \in L^2_{w_a}(\mathbb{R})$ ($a > 0$) has all polynomial
moments Lebesgue-integrable (`q * g ∈ L¹(ℝ)`). -/
theorem integrable_poly_mul_of_memLp_rescale {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : MemLp (contWeightedRescale (gaussianWeight a) g) 2 (gaussianWeightedMeasure a))
    (q : ℝ[X]) : Integrable (fun v ↦ q.eval v * g v) := by
  have hmul := (memLp_poly_gaussianWeightedMeasure ha q).integrable_mul hg
  rw [gaussianWeightedMeasure_def, integrable_withDensity_iff
    (measurable_gaussianWeight a).ennreal_ofReal
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hmul
  refine hmul.congr (ae_of_all _ fun v ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gaussianWeight_pos a v).le, Pi.mul_apply, contWeightedRescale_def]
  have hw := gaussianWeight_ne_zero a v; field_simp

theorem integrable_moments_of_memLp_rescale {a : ℝ} (ha : 0 < a) {g : ℝ → ℝ}
    (hg : MemLp (contWeightedRescale (gaussianWeight a) g) 2 (gaussianWeightedMeasure a)) :
    Integrable g ∧ Integrable (fun v ↦ v * g v) ∧ Integrable (fun v ↦ v ^ 2 * g v) := by
  have h0 := integrable_poly_mul_of_memLp_rescale ha hg 1
  have h1 := integrable_poly_mul_of_memLp_rescale ha hg X
  have h2 := integrable_poly_mul_of_memLp_rescale ha hg (X ^ 2)
  exact ⟨h0.congr (ae_of_all _ fun v ↦ by simp),
    h1.congr (ae_of_all _ fun v ↦ by simp),
    h2.congr (ae_of_all _ fun v ↦ by simp)⟩

/-- Evaluation of the first three probabilists' Hermite polynomials $H_0, H_1, H_2$. -/
theorem hermite_eval_012 (v : ℝ) :
    aeval v (hermite 0) = (1 : ℝ) ∧ aeval v (hermite 1) = v ∧ aeval v (hermite 2) = v ^ 2 - 1 := by
  have h2 : hermite 2 = X ^ 2 - 1 := by
    rw [show (2 : ℕ) = 1 + 1 by rfl, hermite_succ, hermite_one, derivative_X]; ring
  refine ⟨by simp [hermite_zero], by simp, ?_⟩
  rw [h2]; simp

/-- Standard Gaussian (`a = 1 / 2`) moments and mutual orthogonality of `{1, v, v² - 1}`
via `TauCeti.integral_hermite_mul_hermite_mul_gaussian`. -/
theorem contWeightedMoments_std :
    contWeightedNormSq stdGaussianWeight (fun _ ↦ 1) = Real.sqrt (2 * Real.pi) ∧
      contWeightedNormSq stdGaussianWeight id = Real.sqrt (2 * Real.pi) ∧
      contWeightedInner stdGaussianWeight (fun _ ↦ 1) (fun v ↦ v ^ 2) = Real.sqrt (2 * Real.pi) ∧
      contWeightedNormSq stdGaussianWeight (fun v ↦ v ^ 2 - 1) = 2 * Real.sqrt (2 * Real.pi) ∧
      contWeightedInner stdGaussianWeight (fun _ ↦ 1) id = 0 ∧
      contWeightedInner stdGaussianWeight (fun _ ↦ 1) (fun v ↦ v ^ 2 - 1) = 0 ∧
      contWeightedInner stdGaussianWeight id (fun v ↦ v ^ 2 - 1) = 0 := by
  have h00 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 0
  have h11 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 1 1
  have h22 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 2 2
  have h01 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 1
  have h02 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 0 2
  have h12 := TauCeti.integral_hermite_mul_hermite_mul_gaussian 1 2
  simp_rw [fun x ↦ (hermite_eval_012 x).1, fun x ↦ (hermite_eval_012 x).2.1,
    fun x ↦ (hermite_eval_012 x).2.2] at h00 h11 h22 h01 h02 h12
  simp only [↓reduceIte, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, one_mul, Nat.reduceEqDiff, zero_ne_one] at h00 h11 h22 h01 h02 h12
  have h1sq : contWeightedInner stdGaussianWeight (fun _ ↦ 1) (fun v ↦ v ^ 2) =
      Real.sqrt (2 * Real.pi) := by
    have heq : (fun v ↦ (1 : ℝ) * v ^ 2 * stdGaussianWeight v) =
        fun v ↦ ((1 : ℝ) * (v ^ 2 - 1) * stdGaussianWeight v) +
          ((1 : ℝ) * 1 * stdGaussianWeight v) := by ext v; ring
    have hi1 : Integrable (fun v ↦ (1 : ℝ) * (v ^ 2 - 1) * stdGaussianWeight v) :=
      (integrable_poly_mul_gaussianWeight (a := 1 / 2) (by norm_num) (X ^ 2 - 1)).congr
        (ae_of_all _ fun v ↦ by simp [stdGaussianWeight_def])
    have hi2 : Integrable (fun v ↦ (1 : ℝ) * 1 * stdGaussianWeight v) :=
      (integrable_poly_mul_gaussianWeight (a := 1 / 2) (by norm_num) 1).congr
        (ae_of_all _ fun v ↦ by simp [stdGaussianWeight_def])
    rw [contWeightedInner_def, heq, integral_add hi1 hi2]
    simp_rw [stdGaussianWeight_apply, one_mul] at h02 h00 ⊢; linarith
  refine ⟨?_, ?_, h1sq, ?_, ?_, ?_, ?_⟩
  · simpa only [contWeightedNormSq_def, contWeightedInner_def, stdGaussianWeight_apply, one_mul]
      using h00
  · simpa only [contWeightedNormSq_def, contWeightedInner_def, stdGaussianWeight_apply, id_eq]
      using h11
  · simpa only [contWeightedNormSq_def, contWeightedInner_def, stdGaussianWeight_apply] using h22
  · simpa only [contWeightedInner_def, stdGaussianWeight_apply, one_mul, id_eq] using h01
  · simpa only [contWeightedInner_def, stdGaussianWeight_apply, one_mul] using h02
  · simpa only [contWeightedInner_def, stdGaussianWeight_apply, id_eq] using h12

private lemma integral_gaussian_scale {a : ℝ} (ha : 0 < a) (g : ℝ → ℝ) :
    (∫ v, g (Real.sqrt (2 * a) * v) * gaussianWeight a v) =
      (Real.sqrt (2 * a))⁻¹ * ∫ u, g u * stdGaussianWeight u := by
  let s : ℝ := Real.sqrt (2 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hscale : ∀ v, gaussianWeight a v = stdGaussianWeight (s * v) := fun v ↦ by
    rw [gaussianWeight_def, stdGaussianWeight_apply, mul_pow, hs_sq]; congr 1; ring
  simp_rw [hscale]
  rw [Measure.integral_comp_mul_left (fun u ↦ g u * stdGaussianWeight u) s, smul_eq_mul, abs_inv,
    abs_of_pos hs_pos]

/-- General Gaussian (`0 < a`) moments and mutual orthogonality of `{1, v, v² - 1 / (2 * a)}`. -/
theorem contWeightedMoments_gaussianWeight {a : ℝ} (ha : 0 < a) :
    contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1) = Real.sqrt (Real.pi / a) ∧
      contWeightedNormSq (gaussianWeight a) id = Real.sqrt (Real.pi / a) / (2 * a) ∧
      contWeightedInner (gaussianWeight a) (fun _ ↦ 1) (fun v ↦ v ^ 2) =
        Real.sqrt (Real.pi / a) / (2 * a) ∧
      contWeightedNormSq (gaussianWeight a) (fun v ↦ v ^ 2 - 1 / (2 * a)) =
        Real.sqrt (Real.pi / a) / (2 * a ^ 2) ∧
      contWeightedInner (gaussianWeight a) (fun _ ↦ 1) id = 0 ∧
      contWeightedInner (gaussianWeight a) (fun _ ↦ 1) (fun v ↦ v ^ 2 - 1 / (2 * a)) = 0 ∧
      contWeightedInner (gaussianWeight a) id (fun v ↦ v ^ 2 - 1 / (2 * a)) = 0 := by
  let s : ℝ := Real.sqrt (2 * a)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_sq : s ^ 2 = 2 * a := Real.sq_sqrt (by positivity)
  have hsqrt_div : s⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / a) := by
    rw [show 2 * Real.pi = 2 * a * (Real.pi / a) by field_simp,
      Real.sqrt_mul (by positivity : 0 ≤ 2 * a), ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
  obtain ⟨h00, h11, _, h22, h01, h02, h12⟩ := contWeightedMoments_std
  simp only [contWeightedNormSq_def, contWeightedInner_def, one_mul, id_eq]
    at h00 h11 h22 h01 h02 h12
  have h_1 : contWeightedNormSq (gaussianWeight a) (fun _ ↦ 1) = Real.sqrt (Real.pi / a) := by
    have hsc := integral_gaussian_scale ha (fun _ ↦ 1)
    simp only [one_mul] at hsc
    rw [contWeightedNormSq_def, contWeightedInner_def]
    simp only [one_mul]
    rw [hsc, h00]; exact hsqrt_div
  have h_id : contWeightedNormSq (gaussianWeight a) id = Real.sqrt (Real.pi / a) / (2 * a) := by
    have hfun : (fun v ↦ v * v * gaussianWeight a v) =
        fun v ↦ (2 * a)⁻¹ * ((s * v) * (s * v) * gaussianWeight a v) := by
      ext v; rw [← hs_sq]; field_simp
    rw [contWeightedNormSq_def, contWeightedInner_def]
    simp only [id_eq]
    rw [hfun, integral_const_mul, integral_gaussian_scale ha (fun u ↦ u * u), h11,
      show (Real.sqrt (2 * a))⁻¹ * Real.sqrt (2 * Real.pi) = Real.sqrt (Real.pi / a) from hsqrt_div]
    ring
  have h_1sq : contWeightedInner (gaussianWeight a) (fun _ ↦ 1) (fun v ↦ v ^ 2) =
      Real.sqrt (Real.pi / a) / (2 * a) := by
    rw [← h_id, contWeightedNormSq_def, contWeightedInner_def, contWeightedInner_def]
    congr 1; ext v; simp [sq]
  have h_b2 : contWeightedNormSq (gaussianWeight a) (fun v ↦ v ^ 2 - 1 / (2 * a)) =
      Real.sqrt (Real.pi / a) / (2 * a ^ 2) := by
    have hfun : (fun v ↦ (v ^ 2 - 1 / (2 * a)) * (v ^ 2 - 1 / (2 * a)) * gaussianWeight a v) =
        fun v ↦ (2 * a)⁻¹ ^ 2 * (((s * v) ^ 2 - 1) * ((s * v) ^ 2 - 1) * gaussianWeight a v) := by
      ext v; rw [mul_pow, hs_sq]; field_simp
    rw [contWeightedNormSq_def, contWeightedInner_def, hfun, integral_const_mul,
      integral_gaussian_scale ha (fun u ↦ (u ^ 2 - 1) * (u ^ 2 - 1)), h22]
    rw [show (Real.sqrt (2 * a))⁻¹ * (2 * Real.sqrt (2 * Real.pi)) =
        2 * (s⁻¹ * Real.sqrt (2 * Real.pi)) by dsimp [s]; ring, hsqrt_div]; field_simp
  have h_01 : contWeightedInner (gaussianWeight a) (fun _ ↦ 1) id = 0 := by
    have hfun : (fun v ↦ (1 : ℝ) * id v * gaussianWeight a v) =
        fun v ↦ s⁻¹ * (id (s * v) * gaussianWeight a v) := by ext v; dsimp; field_simp
    rw [contWeightedInner_def, hfun, integral_const_mul, integral_gaussian_scale ha id]
    simp only [id_eq, h01, mul_zero]
  have h_02 : contWeightedInner (gaussianWeight a) (fun _ ↦ 1)
      (fun v ↦ v ^ 2 - 1 / (2 * a)) = 0 := by
    have hfun : (fun v ↦ 1 * (v ^ 2 - 1 / (2 * a)) * gaussianWeight a v) =
        fun v ↦ (2 * a)⁻¹ * (((s * v) ^ 2 - 1) * gaussianWeight a v) := by
      ext v; rw [mul_pow, hs_sq]; field_simp
    rw [contWeightedInner_def, hfun, integral_const_mul,
      integral_gaussian_scale ha (fun u ↦ u ^ 2 - 1), h02, mul_zero, mul_zero]
  have h_12 : contWeightedInner (gaussianWeight a) id (fun v ↦ v ^ 2 - 1 / (2 * a)) = 0 := by
    have hfun : (fun v ↦ v * (v ^ 2 - 1 / (2 * a)) * gaussianWeight a v) =
        fun v ↦ (s * (2 * a))⁻¹ * ((s * v) * ((s * v) ^ 2 - 1) * gaussianWeight a v) := by
      ext v; rw [mul_pow, hs_sq]; field_simp
    rw [contWeightedInner_def]; simp only [id_eq]
    rw [hfun, integral_const_mul, integral_gaussian_scale ha (fun u ↦ u * (u ^ 2 - 1)), h12,
      mul_zero, mul_zero]
  exact ⟨h_1, h_id, h_1sq, h_b2, h_01, h_02, h_12⟩

end WeightedL2AndMoments

end Papers.arxiv_2201_10397

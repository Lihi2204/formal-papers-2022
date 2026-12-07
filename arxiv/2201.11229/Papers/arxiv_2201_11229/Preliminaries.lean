module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Munirah Alotaibi, Mohamed Jleli, Maria
   Alessandra Ragusa, Bessem Samet, "On the absence of global weak solutions for a nonlinear
   time-fractional Schr\"odinger equation", arXiv:2201.11229v1, https://arxiv.org/abs/2201.11229.
   Public domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HadamardFractional
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic

import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Fractional Calculus Preliminaries for Time-Fractional Schrödinger Equations

Formalizes the fractional calculus preliminaries from Section 2 of Alotaibi, Jleli, Ragusa, and
Samet (`arXiv:2201.11229`):

- left-sided and right-sided Hadamard fractional integrals `hadamardIntegralComplex` and
  `hadamardIntegralRightComplex`, and left-sided Hadamard--Caputo fractional derivative
  `hadamardCaputoDerivComplex` for complex-valued functions via real and imaginary parts;
- Riemann--Liouville fractional integration by parts on $(a, T)$ (`lemma_2_1`), right- and
  left-endpoint vanishing limits for continuous functions (`remark_2_1`), and Hadamard fractional
  integration by parts against the scale-invariant measure $t^{-1}\,\mathrm{d}t$ (`lemma_2_2`);
- exact Euler Beta/Gamma evaluation and differentiation of the right-sided Hadamard fractional
  integral on the normalized logarithmic profile `muProfile` (`lemma_2_3`).

## Main declarations

- `Papers.arxiv_2201_11229.hadamardIntegralComplex`,
  `Papers.arxiv_2201_11229.hadamardIntegralRightComplex`,
  `Papers.arxiv_2201_11229.hadamardCaputoDerivComplex`: complex-valued Hadamard fractional
  integrals and Hadamard--Caputo fractional derivative via real and imaginary parts.
- `Papers.arxiv_2201_11229.lemma_2_1`, `Papers.arxiv_2201_11229.lemma_2_1_of_continuousOn`,
  `Papers.arxiv_2201_11229.remark_2_1`, `Papers.arxiv_2201_11229.hadamardMeasure`,
  `Papers.arxiv_2201_11229.lemma_2_2`, `Papers.arxiv_2201_11229.lemma_2_2_of_continuousOn`:
  Riemann--Liouville and Hadamard fractional integration by parts on $(a, T)$ and endpoint limits.
- `Papers.arxiv_2201_11229.muProfile`, `Papers.arxiv_2201_11229.lemma_2_3_pp1`,
  `Papers.arxiv_2201_11229.lemma_2_3_pp2`, `Papers.arxiv_2201_11229.lemma_2_3`: normalized
  logarithmic profile and exact right-sided Hadamard integral and derivative identities.

## Source correspondence

* `main.tex`, Section 2:
  - Lemma 2.1: `lemma_2_1`, `lemma_2_1_of_continuousOn`.
  - Remark 2.1: `remark_2_1`.
  - Lemma 2.2: `hadamardMeasure`, `lemma_2_2`, `lemma_2_2_of_continuousOn`.
  - Lemma 2.3 (equations `(2.3)`, `(2.4)`): `muProfile`, `lemma_2_3_pp1`, `lemma_2_3_pp2`,
    `lemma_2_3`.
  - Complex-valued Hadamard operators (Section 2, end): `hadamardIntegralComplex`,
    `hadamardIntegralRightComplex`, `hadamardCaputoDerivComplex`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2201_11229

/-! ### Complex-Valued Hadamard Fractional Operators -/

section ComplexHadamard

/-- Left-sided Hadamard fractional integral of order $\sigma > 0$ of a complex-valued function
$u : \mathbb{R} \to \mathbb{C}$, defined via real and imaginary parts as
$(J_{a^+}^\sigma u)(t) = (J_{a^+}^\sigma \Re u)(t) + i (J_{a^+}^\sigma \Im u)(t)$. -/
@[expose] noncomputable def hadamardIntegralComplex (σ a : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).re) t : ℝ) : ℂ) +
    Complex.I * ((MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).im) t : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardIntegralComplex`. -/
lemma hadamardIntegralComplex_def (σ a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    hadamardIntegralComplex σ a u t =
      ((MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).re) t : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).im) t : ℝ) : ℂ) := rfl

@[simp, grind =] lemma hadamardIntegralComplex_re (σ a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardIntegralComplex σ a u t).re =
      MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).re) t := by
  rw [hadamardIntegralComplex_def]; simp

@[simp, grind =] lemma hadamardIntegralComplex_im (σ a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardIntegralComplex σ a u t).im =
      MeasureTheory.hadamardIntegral σ a (fun s ↦ (u s).im) t := by
  rw [hadamardIntegralComplex_def]; simp

/-- Agreement of `hadamardIntegralComplex` with the Bochner-valued `MeasureTheory.hadamardIntegral`
for Hadamard-integrable complex-valued functions. -/
theorem hadamardIntegralComplex_eq_hadamardIntegral {σ a t : ℝ} {u : ℝ → ℂ}
    (hu : MeasureTheory.HadamardIntegrable σ a u t) :
    hadamardIntegralComplex σ a u t = MeasureTheory.hadamardIntegral σ a u t := by
  apply Complex.ext
  · rw [hadamardIntegralComplex_re, MeasureTheory.hadamardIntegral_def,
      MeasureTheory.hadamardIntegral_def]
    change _ = Complex.reCLM (∫ s in Ioo a t, _)
    rw [← Complex.reCLM.integral_comp_comm hu]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]
  · rw [hadamardIntegralComplex_im, MeasureTheory.hadamardIntegral_def,
      MeasureTheory.hadamardIntegral_def]
    change _ = Complex.imCLM (∫ s in Ioo a t, _)
    rw [← Complex.imCLM.integral_comp_comm hu]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul, smul_eq_mul]

/-- Right-sided Hadamard fractional integral of order $\sigma > 0$ of a complex-valued function
$u : \mathbb{R} \to \mathbb{C}$, defined via real and imaginary parts as
$(J_{T^-}^\sigma u)(t) = (J_{T^-}^\sigma \Re u)(t) + i (J_{T^-}^\sigma \Im u)(t)$. -/
@[expose] noncomputable def hadamardIntegralRightComplex (σ T : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).re) t : ℝ) : ℂ) +
    Complex.I * ((MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).im) t : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardIntegralRightComplex`. -/
lemma hadamardIntegralRightComplex_def (σ T : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    hadamardIntegralRightComplex σ T u t =
      ((MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).re) t : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).im) t : ℝ) : ℂ) := rfl

@[simp, grind =] lemma hadamardIntegralRightComplex_re (σ T : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardIntegralRightComplex σ T u t).re =
      MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).re) t := by
  rw [hadamardIntegralRightComplex_def]; simp

@[simp, grind =] lemma hadamardIntegralRightComplex_im (σ T : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardIntegralRightComplex σ T u t).im =
      MeasureTheory.hadamardIntegralRight σ T (fun s ↦ (u s).im) t := by
  rw [hadamardIntegralRightComplex_def]; simp

/-- Agreement of `hadamardIntegralRightComplex` with the Bochner-valued
`MeasureTheory.hadamardIntegralRight` for right-Hadamard-integrable complex-valued functions. -/
theorem hadamardIntegralRightComplex_eq_hadamardIntegralRight {σ T t : ℝ} {u : ℝ → ℂ}
    (hu : MeasureTheory.HadamardIntegrableRight σ T u t) :
    hadamardIntegralRightComplex σ T u t = MeasureTheory.hadamardIntegralRight σ T u t := by
  apply Complex.ext
  · rw [hadamardIntegralRightComplex_re, MeasureTheory.hadamardIntegralRight_def,
      MeasureTheory.hadamardIntegralRight_def]
    change _ = Complex.reCLM (∫ s in Ioo t T, _)
    rw [← Complex.reCLM.integral_comp_comm hu]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Complex.reCLM_apply, Complex.real_smul, Complex.re_ofReal_mul, smul_eq_mul]
  · rw [hadamardIntegralRightComplex_im, MeasureTheory.hadamardIntegralRight_def,
      MeasureTheory.hadamardIntegralRight_def]
    change _ = Complex.imCLM (∫ s in Ioo t T, _)
    rw [← Complex.imCLM.integral_comp_comm hu]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [Complex.imCLM_apply, Complex.real_smul, Complex.im_ofReal_mul, smul_eq_mul]

/-- Left/forward Hadamard--Caputo fractional derivative of order $\alpha \in (0, 1)$ of a
complex-valued function $u : \mathbb{R} \to \mathbb{C}$, defined via real and imaginary parts as
$(\mathcal{D}_{a^+}^\alpha u)(t) =
(\mathcal{D}_{a^+}^\alpha \Re u)(t) + i (\mathcal{D}_{a^+}^\alpha \Im u)(t)$. -/
@[expose] noncomputable def hadamardCaputoDerivComplex (α a : ℝ) (u : ℝ → ℂ) (t : ℝ) : ℂ :=
  ((MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).re) t : ℝ) : ℂ) +
    Complex.I * ((MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).im) t : ℝ) : ℂ)

/-- Definitional unfolding of `hadamardCaputoDerivComplex`. -/
lemma hadamardCaputoDerivComplex_def (α a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    hadamardCaputoDerivComplex α a u t =
      ((MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).re) t : ℝ) : ℂ) +
        Complex.I * ((MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).im) t : ℝ) : ℂ) := rfl

@[simp, grind =] lemma hadamardCaputoDerivComplex_re (α a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardCaputoDerivComplex α a u t).re =
      MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).re) t := by
  rw [hadamardCaputoDerivComplex_def]; simp

@[simp, grind =] lemma hadamardCaputoDerivComplex_im (α a : ℝ) (u : ℝ → ℂ) (t : ℝ) :
    (hadamardCaputoDerivComplex α a u t).im =
      MeasureTheory.hadamardCaputoDeriv α a (fun s ↦ (u s).im) t := by
  rw [hadamardCaputoDerivComplex_def]; simp

/-- Agreement of `hadamardCaputoDerivComplex` with `MeasureTheory.hadamardCaputoDeriv` when $u$
is differentiable on $(a, t)$ with Hadamard-integrable scale derivative. -/
theorem hadamardCaputoDerivComplex_eq_hadamardCaputoDeriv {α a t : ℝ} {u : ℝ → ℂ}
    (hu_diff : ∀ s ∈ Ioo a t, DifferentiableAt ℝ u s)
    (hu_int : MeasureTheory.HadamardIntegrable (1 - α) a (fun s ↦ s • deriv u s) t) :
    hadamardCaputoDerivComplex α a u t = MeasureTheory.hadamardCaputoDeriv α a u t := by
  rw [MeasureTheory.hadamardCaputoDeriv_def, ← hadamardIntegralComplex_eq_hadamardIntegral hu_int]
  apply Complex.ext
  · rw [hadamardCaputoDerivComplex_re, hadamardIntegralComplex_re,
      MeasureTheory.hadamardCaputoDeriv_def]
    refine MeasureTheory.hadamardIntegral_congr fun s hs ↦ ?_
    have hd : HasDerivAt (fun r ↦ (u r).re) (deriv u s).re s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hu_diff s hs).hasDerivAt
    simp [hd.deriv, smul_eq_mul]
  · rw [hadamardCaputoDerivComplex_im, hadamardIntegralComplex_im,
      MeasureTheory.hadamardCaputoDeriv_def]
    refine MeasureTheory.hadamardIntegral_congr fun s hs ↦ ?_
    have hd : HasDerivAt (fun r ↦ (u r).im) (deriv u s).im s :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (hu_diff s hs).hasDerivAt
    simp [hd.deriv, smul_eq_mul]

end ComplexHadamard

/-! ### Fractional Integration by Parts and Endpoint Limits -/

section FractionalIBP

private def orderedSimplex (a T : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ∈ Ioo a T ∧ p.2 ∈ Ioo p.1 T}

private lemma measurableSet_orderedSimplex (a T : ℝ) : MeasurableSet (orderedSimplex a T) := by
  have h1 : MeasurableSet {p : ℝ × ℝ | p.1 ∈ Ioo a T} := measurableSet_Ioo.preimage measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | p.1 < p.2} :=
    (isOpen_lt continuous_fst continuous_snd).measurableSet
  have h3 : MeasurableSet {p : ℝ × ℝ | p.2 < T} :=
    (isOpen_lt continuous_snd continuous_const).measurableSet
  convert h1.inter (h2.inter h3) using 1
  ext ⟨s, t⟩
  simp [orderedSimplex, and_assoc]

private lemma orderedSimplex_subset_prod (a T : ℝ) :
    orderedSimplex a T ⊆ Ioo a T ×ˢ Ioo a T :=
  fun _ hp ↦ ⟨hp.1, ⟨hp.1.1.trans hp.2.1, hp.2.2⟩⟩

private lemma aestronglyMeasurable_rlKernel {σ a T : ℝ} {f g : ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a T)))
    (hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a T))) :
    AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      (volume.restrict (orderedSimplex a T)) := by
  have hS_meas := measurableSet_orderedSimplex a T
  have hS_sub := orderedSimplex_subset_prod a T
  have hker : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (σ - 1) / Real.Gamma σ)
      (orderedSimplex a T) :=
    ((continuousOn_snd.sub continuousOn_fst).rpow_const fun _ hp ↦ by
      change _ ∈ Ioo a T ∧ _ ∈ Ioo _ T at hp
      exact Or.inl (sub_ne_zero.mpr hp.2.1.ne')).div_const _
  have hf1 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f p.1)
      (volume.restrict (Ioo a T ×ˢ Ioo a T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hf_meas.comp_fst
  have hg2 : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ g p.2)
      (volume.restrict (Ioo a T ×ˢ Ioo a T)) := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]; exact hg_meas.comp_snd
  exact ((hker.aestronglyMeasurable hS_meas).mul (hf1.mono_measure
    (Measure.restrict_mono hS_sub le_rfl))).mul
    (hg2.mono_measure (Measure.restrict_mono hS_sub le_rfl))

private lemma lintegral_young_three {K F G : ℝ → ℝ≥0∞} {m q r : ℝ}
    (hK_meas : Measurable K) (hF_meas : Measurable F) (hG_meas : Measurable G)
    (hm : 1 < m) (hq : 1 < q) (hr : 1 < r)
    (hmqr : 1 / m + 1 / q + 1 / r = 2)
    (hKm : ∫⁻ u, K u ^ m < ⊤) (hFq : ∫⁻ x, F x ^ q < ⊤) (hGr : ∫⁻ y, G y ^ r < ⊤) :
    ∫⁻ p : ℝ × ℝ, K (p.2 - p.1) * F p.1 * G p.2 < ⊤ := by
  have hm0 : 0 < m := zero_lt_one.trans hm
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hr0 : 0 < r := zero_lt_one.trans hr
  let m' : ℝ := (1 - 1 / m)⁻¹
  let q' : ℝ := (1 - 1 / q)⁻¹
  let r' : ℝ := (1 - 1 / r)⁻¹
  have hm'1 : 1 < m' := by
    rw [one_lt_inv₀ (sub_pos.mpr ((div_lt_one hm0).mpr hm))]; linarith [div_pos one_pos hm0]
  have hq'1 : 1 < q' := by
    rw [one_lt_inv₀ (sub_pos.mpr ((div_lt_one hq0).mpr hq))]; linarith [div_pos one_pos hq0]
  have hr'1 : 1 < r' := by
    rw [one_lt_inv₀ (sub_pos.mpr ((div_lt_one hr0).mpr hr))]; linarith [div_pos one_pos hr0]
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hq'0 : 0 < q' := zero_lt_one.trans hq'1
  have hm'0 : 0 < m' := zero_lt_one.trans hm'1
  let s : ℝ := r' / (r' - 1)
  have hs0 : 0 < s := div_pos hr'0 (sub_pos.mpr hr'1)
  have hconj12 : r'.HolderConjugate s :=
    Real.holderConjugate_iff.mpr ⟨hr'1, by
      have hr'sub : 0 < r' - 1 := sub_pos.mpr hr'1
      dsimp [s]; field_simp [hr'0.ne', hr'sub.ne']; ring⟩
  have hs_inv : 1 / s = 1 / q' + 1 / m' := by
    have hmqr' : m⁻¹ + q⁻¹ + r⁻¹ = 2 := by simpa [one_div] using hmqr
    have hsum : 1 / r' + 1 / q' + 1 / m' = 1 := by
      simp only [r', q', m', one_div, inv_inv]; linarith
    have h1 : 1 / s = 1 - 1 / r' := by
      dsimp [s]; field_simp [hr'0.ne']
    linarith
  have hconj23 : (q' / s).HolderConjugate (m' / s) := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hs0).mpr ?_, ?_⟩
    · rw [← one_div_lt_one_div hq'0 hs0]; linarith [div_pos one_pos hm'0]
    · rw [inv_div, inv_div]
      calc s / q' + s / m' = s * (1 / q' + 1 / m') := by ring
        _ = s * (1 / s) := by rw [← hs_inv]
        _ = 1 := mul_one_div_cancel hs0.ne'
  let A : ℝ × ℝ → ℝ≥0∞ := fun p ↦ K (p.2 - p.1) ^ (m / r') * F p.1 ^ (q / r')
  let B : ℝ × ℝ → ℝ≥0∞ := fun p ↦ K (p.2 - p.1) ^ (m / q') * G p.2 ^ (r / q')
  let C : ℝ × ℝ → ℝ≥0∞ := fun p ↦ F p.1 ^ (q / m') * G p.2 ^ (r / m')
  have hK_sub_meas : Measurable (fun p : ℝ × ℝ ↦ K (p.2 - p.1)) :=
    hK_meas.comp (measurable_snd.sub measurable_fst)
  have hF_fst_meas : Measurable (fun p : ℝ × ℝ ↦ F p.1) := hF_meas.comp measurable_fst
  have hG_snd_meas : Measurable (fun p : ℝ × ℝ ↦ G p.2) := hG_meas.comp measurable_snd
  have hA_meas : AEMeasurable A (volume.prod volume) :=
    ((hK_sub_meas.pow_const _).mul (hF_fst_meas.pow_const _)).aemeasurable
  have hB_meas : AEMeasurable B (volume.prod volume) :=
    ((hK_sub_meas.pow_const _).mul (hG_snd_meas.pow_const _)).aemeasurable
  have hC_meas : AEMeasurable C (volume.prod volume) :=
    ((hF_fst_meas.pow_const _).mul (hG_snd_meas.pow_const _)).aemeasurable
  have hpoint : ∀ p : ℝ × ℝ, K (p.2 - p.1) * F p.1 * G p.2 = A p * (B p * C p) := fun p ↦ by
    dsimp [A, B, C]
    have hK_exp : K (p.2 - p.1) ^ (m / r') * K (p.2 - p.1) ^ (m / q') = K (p.2 - p.1) := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have h1 : m / r' + m / q' = m * (2 - (1 / r + 1 / q)) := by
        simp only [r', q', div_eq_mul_inv, inv_inv]; ring
      have h2 : 2 - (1 / r + 1 / q) = 1 / m := by linarith
      rw [h1, h2, one_div, mul_inv_cancel₀ hm0.ne', ENNReal.rpow_one]
    have hF_exp : F p.1 ^ (q / r') * F p.1 ^ (q / m') = F p.1 := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have h1 : q / r' + q / m' = q * (2 - (1 / r + 1 / m)) := by
        simp only [r', m', div_eq_mul_inv, inv_inv]; ring
      have h2 : 2 - (1 / r + 1 / m) = 1 / q := by linarith
      rw [h1, h2, one_div, mul_inv_cancel₀ hq0.ne', ENNReal.rpow_one]
    have hG_exp : G p.2 ^ (r / q') * G p.2 ^ (r / m') = G p.2 := by
      rw [← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity)]
      have h1 : r / q' + r / m' = r * (2 - (1 / q + 1 / m)) := by
        simp only [q', m', div_eq_mul_inv, inv_inv]; ring
      have h2 : 2 - (1 / q + 1 / m) = 1 / r := by linarith
      rw [h1, h2, one_div, mul_inv_cancel₀ hr0.ne', ENNReal.rpow_one]
    calc K (p.2 - p.1) * F p.1 * G p.2
        = (K (p.2 - p.1) ^ (m / r') * K (p.2 - p.1) ^ (m / q')) *
            (F p.1 ^ (q / r') * F p.1 ^ (q / m')) *
            (G p.2 ^ (r / q') * G p.2 ^ (r / m')) := by rw [hK_exp, hF_exp, hG_exp]
      _ = (K (p.2 - p.1) ^ (m / r') * F p.1 ^ (q / r')) *
            ((K (p.2 - p.1) ^ (m / q') * G p.2 ^ (r / q')) *
              (F p.1 ^ (q / m') * G p.2 ^ (r / m'))) := by ring
  have hAr' : (∫⁻ p : ℝ × ℝ, A p ^ r') ^ (1 / r') < ⊤ := by
    have hrew : (fun p : ℝ × ℝ ↦ A p ^ r') = fun p ↦ F p.1 ^ q * K (p.2 - p.1) ^ m := by
      ext p; dsimp [A]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hr'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hr'0.ne', div_mul_cancel₀ _ hr'0.ne', mul_comm]
    rw [hrew, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × ℝ ↦ F p.1 ^ q * K (p.2 - p.1) ^ m)
        ((hF_fst_meas.pow_const _).mul (hK_sub_meas.pow_const _)).aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, F x ^ q * K (y - x) ^ m) = F x ^ q * ∫⁻ u : ℝ, K u ^ m := by
      intro x
      have hmeas_y : Measurable (fun y : ℝ ↦ K (y - x) ^ m) :=
        (hK_meas.comp (measurable_id.sub_const x)).pow_const m
      rw [lintegral_const_mul _ hmeas_y, lintegral_sub_right_eq_self (fun u ↦ K u ^ m) x]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hF_meas.pow_const _)]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.mul_ne_top hFq.ne hKm.ne)
  have hBq' : ∫⁻ p : ℝ × ℝ, (B p ^ s) ^ (q' / s) < ⊤ := by
    have hrew : (fun p : ℝ × ℝ ↦ (B p ^ s) ^ (q' / s)) =
        fun p ↦ K (p.2 - p.1) ^ m * G p.2 ^ r := by
      ext p; dsimp [B]
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne',
        ENNReal.mul_rpow_of_nonneg _ _ hq'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hq'0.ne', div_mul_cancel₀ _ hq'0.ne']
    rw [hrew, Measure.volume_eq_prod,
      lintegral_prod_symm (fun p : ℝ × ℝ ↦ K (p.2 - p.1) ^ m * G p.2 ^ r)
        ((hK_sub_meas.pow_const _).mul (hG_snd_meas.pow_const _)).aemeasurable]
    have hinner : ∀ y : ℝ, (∫⁻ x : ℝ, K (y - x) ^ m * G y ^ r) = G y ^ r * ∫⁻ u : ℝ, K u ^ m := by
      intro y
      have hmeas_x : Measurable (fun x : ℝ ↦ K (y - x) ^ m) :=
        (hK_meas.comp (measurable_const.sub measurable_id)).pow_const m
      rw [lintegral_mul_const _ hmeas_x, lintegral_sub_left_eq_self (fun u ↦ K u ^ m) y, mul_comm]
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hG_meas.pow_const _)]
    exact ENNReal.mul_lt_top hGr hKm
  have hCm' : ∫⁻ p : ℝ × ℝ, (C p ^ s) ^ (m' / s) < ⊤ := by
    have hrew : (fun p : ℝ × ℝ ↦ (C p ^ s) ^ (m' / s)) = fun p ↦ F p.1 ^ q * G p.2 ^ r := by
      ext p; dsimp [C]
      rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hs0.ne',
        ENNReal.mul_rpow_of_nonneg _ _ hm'0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        div_mul_cancel₀ _ hm'0.ne', div_mul_cancel₀ _ hm'0.ne']
    rw [hrew, Measure.volume_eq_prod,
      lintegral_prod (fun p : ℝ × ℝ ↦ F p.1 ^ q * G p.2 ^ r)
        ((hF_fst_meas.pow_const _).mul (hG_snd_meas.pow_const _)).aemeasurable]
    have hinner : ∀ x : ℝ, (∫⁻ y : ℝ, F x ^ q * G y ^ r) = F x ^ q * ∫⁻ y : ℝ, G y ^ r :=
      fun x ↦ lintegral_const_mul _ (hG_meas.pow_const r)
    simp_rw [hinner]
    rw [lintegral_mul_const _ (hF_meas.pow_const _)]
    exact ENNReal.mul_lt_top hFq hGr
  have hBCs : (∫⁻ p : ℝ × ℝ, (B p * C p) ^ s) ^ (1 / s) < ⊤ := by
    have hrew : (∫⁻ p : ℝ × ℝ, (B p * C p) ^ s) = ∫⁻ p : ℝ × ℝ, B p ^ s * C p ^ s :=
      lintegral_congr fun p ↦ ENNReal.mul_rpow_of_nonneg _ _ hs0.le
    rw [hrew]
    have hhold2 := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) hconj23
      (hB_meas.pow_const s) (hC_meas.pow_const s)
    refine ENNReal.rpow_lt_top_of_nonneg (by positivity) (hhold2.trans_lt ?_).ne
    exact ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hBq'.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCm'.ne)
  simp_rw [hpoint]
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.prod volume) hconj12
    hA_meas (hB_meas.mul hC_meas)).trans_lt (ENNReal.mul_lt_top hAr' hBCs)

private lemma riemannLiouville_kernel_integrableOn_of_strict {σ a T q r : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (hσ1 : σ < 1) (haT : a < T) (hq : 1 < q) (hr : 1 < r)
    (hqr_lo : 1 < 1 / q + 1 / r) (hqr_hi : 1 / q + 1 / r < 1 + σ)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Ioo a T)))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict (Ioo a T))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      (orderedSimplex a T) := by
  let S : Set (ℝ × ℝ) := orderedSimplex a T
  have hS_sub : S ⊆ Ioo a T ×ˢ Ioo a T := orderedSimplex_subset_prod a T
  have hS_meas : MeasurableSet S := measurableSet_orderedSimplex a T
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a T)) := hf.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a T)) := hg.aestronglyMeasurable
  refine ⟨aestronglyMeasurable_rlKernel hf_meas hg_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  let f₀ : ℝ → ℝ := hf_meas.mk f
  let g₀ : ℝ → ℝ := hg_meas.mk g
  let K : ℝ → ℝ≥0∞ := (Ioo 0 (T - a)).indicator fun u ↦ ENNReal.ofReal (u ^ (σ - 1))
  let F : ℝ → ℝ≥0∞ := (Ioo a T).indicator fun x ↦ ‖f₀ x‖ₑ
  let G : ℝ → ℝ≥0∞ := (Ioo a T).indicator fun y ↦ ‖g₀ y‖ₑ
  have hK_meas : Measurable K :=
    (measurable_id.pow_const (σ - 1)).ennreal_ofReal.indicator measurableSet_Ioo
  have hF_meas : Measurable F := hf_meas.measurable_mk.eNorm.indicator measurableSet_Ioo
  have hG_meas : Measurable G := hg_meas.measurable_mk.eNorm.indicator measurableSet_Ioo
  let m : ℝ := (2 - (1 / q + 1 / r))⁻¹
  have hm_den : 0 < 2 - (1 / q + 1 / r) := by linarith
  have hm1 : 1 < m := by rw [one_lt_inv₀ hm_den]; linarith
  have hm0 : 0 < m := zero_lt_one.trans hm1
  have hmqr : 1 / m + 1 / q + 1 / r = 2 := by simp only [m, one_div, inv_inv]; ring
  have hKm : ∫⁻ u, K u ^ m < ⊤ := by
    have hrew : (fun u : ℝ ↦ K u ^ m) =
        (Ioo 0 (T - a)).indicator fun u ↦ ENNReal.ofReal (u ^ (m * (σ - 1))) := by
      ext u
      by_cases hu : u ∈ Ioo 0 (T - a)
      · simp only [K, indicator_of_mem hu]
        rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu.1 _),
          ← Real.rpow_mul hu.1.le, mul_comm]
      · simp [K, indicator_of_notMem hu, ENNReal.zero_rpow_of_pos hm0]
    rw [hrew, lintegral_indicator measurableSet_Ioo]
    have hexp : -1 < m * (σ - 1) := by
      have h2 : (1 - σ) * m < 1 := (mul_inv_lt_iff₀ hm_den).mpr (by linarith)
      linarith
    have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (m * (σ - 1))) (Ioo 0 (T - a)) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr haT).le).mp
        (intervalIntegral.intervalIntegrable_rpow' hexp)
    have hcongr : (∫⁻ u in Ioo 0 (T - a), ENNReal.ofReal (u ^ (m * (σ - 1)))) =
        ∫⁻ u in Ioo 0 (T - a), ‖u ^ (m * (σ - 1))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    rw [hcongr]; exact hint_u.2
  have hFq : ∫⁻ x, F x ^ q < ⊤ := by
    have hq0 : 0 < q := zero_lt_one.trans hq
    have hrew : (fun x : ℝ ↦ F x ^ q) = (Ioo a T).indicator fun x ↦ ‖f₀ x‖ₑ ^ q := by
      ext x; by_cases hx : x ∈ Ioo a T <;> simp [F, hx, ENNReal.zero_rpow_of_pos hq0]
    rw [hrew, lintegral_indicator measurableSet_Ioo]
    have hmem : MemLp f₀ (ENNReal.ofReal q) (volume.restrict (Ioo a T)) :=
      hf.ae_eq hf_meas.ae_eq_mk
    have hnorm := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq0).ne'
      ENNReal.coe_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hq0.le] at hnorm
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp hnorm
  have hGr : ∫⁻ y, G y ^ r < ⊤ := by
    have hr0 : 0 < r := zero_lt_one.trans hr
    have hrew : (fun y : ℝ ↦ G y ^ r) = (Ioo a T).indicator fun y ↦ ‖g₀ y‖ₑ ^ r := by
      ext y; by_cases hy : y ∈ Ioo a T <;> simp [G, hy, ENNReal.zero_rpow_of_pos hr0]
    rw [hrew, lintegral_indicator measurableSet_Ioo]
    have hmem : MemLp g₀ (ENNReal.ofReal r) (volume.restrict (Ioo a T)) :=
      hg.ae_eq hg_meas.ae_eq_mk
    have hnorm := hmem.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.coe_ne_top hmem.aestronglyMeasurable, ENNReal.toReal_ofReal hr0.le] at hnorm
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr0)).mp hnorm
  have hyoung := lintegral_young_three hK_meas hF_meas hG_meas hm1 hq hr hmqr hKm hFq hGr
  have hf1_S : (fun p : ℝ × ℝ ↦ f p.1) =ᵐ[volume.restrict S] fun p ↦ f₀ p.1 := by
    refine ae_mono (Measure.restrict_mono hS_sub le_rfl) ?_
    change {p : ℝ × ℝ | f p.1 = f₀ p.1} ∈ ae (volume.restrict (Ioo a T ×ˢ Ioo a T))
    rw [mem_ae_iff, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hsub : {p : ℝ × ℝ | f p.1 = f₀ p.1}ᶜ ⊆ {x | f x ≠ f₀ x} ×ˢ univ :=
      fun p hp ↦ ⟨hp, trivial⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, ae_iff.mp hf_meas.ae_eq_mk, zero_mul]
  have hg2_S : (fun p : ℝ × ℝ ↦ g p.2) =ᵐ[volume.restrict S] fun p ↦ g₀ p.2 := by
    refine ae_mono (Measure.restrict_mono hS_sub le_rfl) ?_
    change {p : ℝ × ℝ | g p.2 = g₀ p.2} ∈ ae (volume.restrict (Ioo a T ×ˢ Ioo a T))
    rw [mem_ae_iff, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hsub : {p : ℝ × ℝ | g p.2 = g₀ p.2}ᶜ ⊆ univ ×ˢ {y | g y ≠ g₀ y} :=
      fun p hp ↦ ⟨trivial, hp⟩
    refine measure_mono_null hsub ?_
    rw [Measure.prod_prod, ae_iff.mp hg_meas.ae_eq_mk, mul_zero]
  have hae_eq : (fun p : ℝ × ℝ ↦ ‖((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2‖ₑ) =ᵐ[
      volume.restrict S]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.Gamma σ)⁻¹ * (K (p.2 - p.1) * F p.1 * G p.2) := by
    filter_upwards [ae_restrict_mem hS_meas, hf1_S, hg2_S] with p hp hfp hgp
    have hdiff : p.2 - p.1 ∈ Ioo 0 (T - a) := ⟨sub_pos.mpr hp.2.1, by linarith [hp.1.1, hp.2.2]⟩
    have hp2 : p.2 ∈ Ioo a T := ⟨hp.1.1.trans hp.2.1, hp.2.2⟩
    rw [hfp, hgp, eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs,
      abs_div, abs_of_pos (Real.rpow_pos_of_pos hdiff.1 _),
      abs_of_pos (Real.Gamma_pos_of_pos hσ), div_eq_mul_inv,
      ENNReal.ofReal_mul (Real.rpow_nonneg hdiff.1.le _)]
    simp only [K, F, G, indicator_of_mem hdiff, indicator_of_mem hp.1, indicator_of_mem hp2]
    ring
  rw [lintegral_congr_ae hae_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((setLIntegral_le_lintegral S _).trans_lt hyoung)

private lemma riemannLiouville_kernel_integrableOn_of_one_left {σ a T r : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (haT : a < T) (hr : 1 < r) (hrσ : 1 / r < σ)
    (hf : MemLp f 1 (volume.restrict (Ioo a T)))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict (Ioo a T))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      (orderedSimplex a T) := by
  let S : Set (ℝ × ℝ) := orderedSimplex a T
  have hS_sub : S ⊆ Ioo a T ×ˢ Ioo a T := orderedSimplex_subset_prod a T
  have hS_meas : MeasurableSet S := measurableSet_orderedSimplex a T
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a T)) := hf.aestronglyMeasurable
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Ioo a T)) := hg.aestronglyMeasurable
  refine ⟨aestronglyMeasurable_rlKernel hf_meas hg_meas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hr0 : 0 < r := zero_lt_one.trans hr
  let r' : ℝ := (1 - 1 / r)⁻¹
  have hr'1 : 1 < r' := by
    rw [one_lt_inv₀ (sub_pos.mpr ((div_lt_one hr0).mpr hr))]; linarith [div_pos one_pos hr0]
  have hr'0 : 0 < r' := zero_lt_one.trans hr'1
  have hconj : r.HolderConjugate r' :=
    Real.holderConjugate_iff.mpr ⟨hr, by simp only [r', one_div, inv_inv]; ring⟩
  have hexp : -1 < r' * (σ - 1) := by
    have h2 : (1 - σ) * r' < 1 :=
      (mul_inv_lt_iff₀ (sub_pos.mpr ((div_lt_one hr0).mpr hr))).mpr (by linarith)
    linarith
  have hint_u : IntegrableOn (fun u : ℝ ↦ u ^ (r' * (σ - 1))) (Ioo 0 (T - a)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (sub_pos.mpr haT).le).mp
      (intervalIntegral.intervalIntegrable_rpow' hexp)
  let CK : ℝ≥0∞ := ∫⁻ u in Ioo 0 (T - a), ENNReal.ofReal (u ^ (r' * (σ - 1)))
  have hCK : CK < ⊤ := by
    have hcongr : CK = ∫⁻ u in Ioo 0 (T - a), ‖u ^ (r' * (σ - 1))‖ₑ := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_pos (Real.rpow_pos_of_pos hu.1 _)]
    rw [hcongr]; exact hint_u.2
  let CG : ℝ≥0∞ := ∫⁻ y in Ioo a T, ‖g y‖ₑ ^ r
  have hCG : CG < ⊤ := by
    have hnorm := hg.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hr0).ne'
      ENNReal.coe_ne_top hg_meas, ENNReal.toReal_ofReal hr0.le] at hnorm
    exact (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hr0)).mp hnorm
  have hdom : ∫⁻ p in Ioo a T ×ˢ Ioo a T,
      S.indicator (fun p ↦ ENNReal.ofReal (Real.Gamma σ)⁻¹ *
        ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ) p < ⊤ := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hmeas_ind : AEMeasurable (S.indicator fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.Gamma σ)⁻¹ * ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) *
          ‖f p.1‖ₑ * ‖g p.2‖ₑ) ((volume.restrict (Ioo a T)).prod (volume.restrict (Ioo a T))) := by
      refine AEMeasurable.indicator ?_ hS_meas
      exact (((aemeasurable_const.mul ((measurable_snd.sub measurable_fst).pow_const (σ - 1)
        |>.ennreal_ofReal.aemeasurable)).mul hf_meas.eNorm.comp_fst).mul
        hg_meas.eNorm.comp_snd)
    rw [lintegral_prod _ hmeas_ind]
    have hinner : ∀ x ∈ Ioo a T, (∫⁻ y in Ioo a T, S.indicator (fun p : ℝ × ℝ ↦
        ENNReal.ofReal (Real.Gamma σ)⁻¹ * ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) *
          ‖f p.1‖ₑ * ‖g p.2‖ₑ) (x, y)) ≤
        (ENNReal.ofReal (Real.Gamma σ)⁻¹ * (CG ^ (1 / r) * CK ^ (1 / r'))) * ‖f x‖ₑ := by
      intro x hx
      have hrew : (∫⁻ y in Ioo a T, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.Gamma σ)⁻¹ * ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) *
            ‖f p.1‖ₑ * ‖g p.2‖ₑ) (x, y)) =
          (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) *
            ∫⁻ y in Ioo x T, ‖g y‖ₑ * ENNReal.ofReal ((y - x) ^ (σ - 1)) := by
        have hslice : ∀ y ∈ Ioo a T, S.indicator (fun p : ℝ × ℝ ↦
            ENNReal.ofReal (Real.Gamma σ)⁻¹ * ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) *
              ‖f p.1‖ₑ * ‖g p.2‖ₑ) (x, y) =
            (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) *
              (Ioo x T).indicator (fun y ↦ ‖g y‖ₑ * ENNReal.ofReal ((y - x) ^ (σ - 1))) y := by
          intro y hy
          by_cases hxy : x < y
          · have hmem : (x, y) ∈ S := ⟨hx, ⟨hxy, hy.2⟩⟩
            simp [indicator_of_mem hmem, indicator_of_mem (show y ∈ Ioo x T from ⟨hxy, hy.2⟩)]
            ring
          · have hnotS : (x, y) ∉ S := fun h ↦ hxy h.2.1
            have hnotI : y ∉ Ioo x T := fun h ↦ hxy h.1
            simp [indicator_of_notMem hnotS, indicator_of_notMem hnotI]
        have hmul_meas : AEMeasurable
            ((Ioo x T).indicator fun y ↦ ‖g y‖ₑ * ENNReal.ofReal ((y - x) ^ (σ - 1)))
            (volume.restrict (Ioo a T)) :=
          (hg_meas.eNorm.mul ((measurable_id.sub_const x).pow_const (σ - 1)
            |>.ennreal_ofReal.aemeasurable)).indicator measurableSet_Ioo
        rw [setLIntegral_congr_fun measurableSet_Ioo hslice,
          lintegral_const_mul'' (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) hmul_meas,
          lintegral_indicator measurableSet_Ioo,
          Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hx.1.le)]
      rw [hrew]
      have hhold : (∫⁻ y in Ioo x T, ‖g y‖ₑ * ENNReal.ofReal ((y - x) ^ (σ - 1))) ≤
          (∫⁻ y in Ioo x T, ‖g y‖ₑ ^ r) ^ (1 / r) *
            (∫⁻ y in Ioo x T, ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r') ^ (1 / r') :=
        ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict (Ioo x T)) hconj
          (hg_meas.eNorm.mono_measure (Measure.restrict_mono (Ioo_subset_Ioo_left hx.1.le) le_rfl))
          ((measurable_id.sub_const x).pow_const (σ - 1) |>.ennreal_ofReal.aemeasurable)
      have hG_le : (∫⁻ y in Ioo x T, ‖g y‖ₑ ^ r) ^ (1 / r) ≤ CG ^ (1 / r) :=
        ENNReal.rpow_le_rpow (lintegral_mono_set (Ioo_subset_Ioo_left hx.1.le)) (by positivity)
      have hK_le : (∫⁻ y in Ioo x T, ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r') ^ (1 / r') ≤
          CK ^ (1 / r') := by
        refine ENNReal.rpow_le_rpow ?_ (by positivity)
        have hpt : ∀ y : ℝ,
            (Ioo x T).indicator (fun y ↦ ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r') y ≤
              (Ioo 0 (T - a)).indicator
                (fun u ↦ ENNReal.ofReal (u ^ (r' * (σ - 1)))) (y - x) := by
          intro y
          by_cases hy : y ∈ Ioo x T
          · have hyx : y - x ∈ Ioo 0 (T - a) := ⟨sub_pos.mpr hy.1, by linarith [hx.1, hy.2]⟩
            simp only [indicator_of_mem hy, indicator_of_mem hyx]
            rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hyx.1 _),
              ← Real.rpow_mul hyx.1.le, mul_comm]
          · simp [indicator_of_notMem hy]
        calc (∫⁻ y in Ioo x T, ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r')
            = ∫⁻ y, (Ioo x T).indicator
                (fun y ↦ ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r') y :=
              (lintegral_indicator measurableSet_Ioo _).symm
          _ ≤ ∫⁻ y, (Ioo 0 (T - a)).indicator
                (fun u ↦ ENNReal.ofReal (u ^ (r' * (σ - 1)))) (y - x) := lintegral_mono hpt
          _ = ∫⁻ u, (Ioo 0 (T - a)).indicator
                (fun u ↦ ENNReal.ofReal (u ^ (r' * (σ - 1)))) u :=
              lintegral_sub_right_eq_self _ x
          _ = CK := lintegral_indicator measurableSet_Ioo _
      calc (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) *
              ∫⁻ y in Ioo x T, ‖g y‖ₑ * ENNReal.ofReal ((y - x) ^ (σ - 1))
          ≤ (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) *
              ((∫⁻ y in Ioo x T, ‖g y‖ₑ ^ r) ^ (1 / r) *
                (∫⁻ y in Ioo x T, ENNReal.ofReal ((y - x) ^ (σ - 1)) ^ r') ^ (1 / r')) :=
            mul_le_mul_right hhold _
        _ ≤ (ENNReal.ofReal (Real.Gamma σ)⁻¹ * ‖f x‖ₑ) * (CG ^ (1 / r) * CK ^ (1 / r')) :=
            mul_le_mul_right (mul_le_mul' hG_le hK_le) _
        _ = (ENNReal.ofReal (Real.Gamma σ)⁻¹ * (CG ^ (1 / r) * CK ^ (1 / r'))) * ‖f x‖ₑ := by ring
    let M : ℝ≥0∞ := ENNReal.ofReal (Real.Gamma σ)⁻¹ * (CG ^ (1 / r) * CK ^ (1 / r'))
    have hM_lt : M < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCG.ne)
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) hCK.ne))
    have hF1 : ∫⁻ x in Ioo a T, ‖f x‖ₑ < ⊤ := by
      have hnorm := hf.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top hf_meas] at hnorm
      simpa using hnorm
    calc (∫⁻ x in Ioo a T, ∫⁻ y in Ioo a T, S.indicator (fun p : ℝ × ℝ ↦
          ENNReal.ofReal (Real.Gamma σ)⁻¹ * ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) *
            ‖f p.1‖ₑ * ‖g p.2‖ₑ) (x, y))
        ≤ ∫⁻ x in Ioo a T, M * ‖f x‖ₑ := by
          refine lintegral_mono_ae (μ := volume.restrict (Ioo a T)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
          exact hinner x hx
      _ = M * ∫⁻ x in Ioo a T, ‖f x‖ₑ := lintegral_const_mul'' _ hf_meas.eNorm
      _ < ⊤ := ENNReal.mul_lt_top hM_lt hF1
  have hae_le : (fun p : ℝ × ℝ ↦ ‖((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2‖ₑ) ≤ᵐ[
      volume.restrict S]
      fun p : ℝ × ℝ ↦ ENNReal.ofReal (Real.Gamma σ)⁻¹ *
        ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ := by
    filter_upwards [ae_restrict_mem hS_meas] with p hp
    have hdiff : 0 < p.2 - p.1 := sub_pos.mpr hp.2.1
    rw [eNorm_mul, eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hdiff _), abs_of_pos (Real.Gamma_pos_of_pos hσ),
      div_eq_mul_inv, ENNReal.ofReal_mul (Real.rpow_nonneg hdiff.le _)]
    apply le_of_eq; ring
  have hind_eq : ∫⁻ p in Ioo a T ×ˢ Ioo a T, S.indicator (fun p ↦ ENNReal.ofReal (Real.Gamma σ)⁻¹ *
      ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ) p =
      ∫⁻ p in S, ENNReal.ofReal (Real.Gamma σ)⁻¹ *
        ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ := by
    rw [lintegral_indicator hS_meas, Measure.restrict_restrict_of_subset hS_sub]
  calc (∫⁻ p in S, ‖((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2‖ₑ)
      ≤ ∫⁻ p in S, ENNReal.ofReal (Real.Gamma σ)⁻¹ *
          ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ :=
        lintegral_mono_ae hae_le
    _ = ∫⁻ p in Ioo a T ×ˢ Ioo a T, S.indicator (fun p ↦ ENNReal.ofReal (Real.Gamma σ)⁻¹ *
          ENNReal.ofReal ((p.2 - p.1) ^ (σ - 1)) * ‖f p.1‖ₑ * ‖g p.2‖ₑ) p := hind_eq.symm
    _ < ⊤ := hdom

private lemma memLp_sub_left_Ioo {a T : ℝ} {p : ℝ≥0∞} {h : ℝ → ℝ}
    (hh : MemLp h p (volume.restrict (Ioo a T))) :
    MemLp (fun u ↦ h (a + T - u)) p (volume.restrict (Ioo a T)) := by
  have hmp : MeasurePreserving (fun u : ℝ ↦ a + T - u)
      (volume.restrict (Ioo a T)) (volume.restrict (Ioo a T)) := by
    have h1 := Measure.measurePreserving_sub_left volume (a + T)
    have hpre : (fun u : ℝ ↦ a + T - u) ⁻¹' Ioo a T = Ioo a T := by
      ext u; simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    simpa [hpre] using h1.restrict_preimage (s := Ioo a T) measurableSet_Ioo
  exact hh.comp_measurePreserving hmp

private lemma riemannLiouville_kernel_integrableOn_of_one_right {σ a T q : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (haT : a < T) (hq : 1 < q) (hqσ : 1 / q < σ)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Ioo a T)))
    (hg : MemLp g 1 (volume.restrict (Ioo a T))) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      (orderedSimplex a T) := by
  let S : Set (ℝ × ℝ) := orderedSimplex a T
  have hS_meas : MeasurableSet S := measurableSet_orderedSimplex a T
  let ψ : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    (Homeomorph.prodComm ℝ ℝ).trans
      ((Homeomorph.subLeft (a + T : ℝ)).prodCongr (Homeomorph.subLeft (a + T : ℝ)))
  have hψ_apply : ∀ p : ℝ × ℝ, ψ p = (a + T - p.2, a + T - p.1) := fun _ ↦ rfl
  have hmp_base : MeasurePreserving ψ volume volume := by
    have hsub := Measure.measurePreserving_sub_left volume (a + T)
    have hprod : MeasurePreserving (fun p : ℝ × ℝ ↦ (a + T - p.1, a + T - p.2)) volume volume := by
      rw [Measure.volume_eq_prod]; exact hsub.prod hsub
    have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    exact hprod.comp hswap
  have hpreS : ψ ⁻¹' S = S := by
    ext ⟨s, t⟩
    simp only [hψ_apply, S, orderedSimplex, mem_preimage, mem_ofPred_eq, mem_Ioo]
    constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have hleft := riemannLiouville_kernel_integrableOn_of_one_left hσ haT hq hqσ
    (memLp_sub_left_Ioo hg) (memLp_sub_left_Ioo hf)
  have hcomp := (hmp_base.integrableOn_comp_preimage ψ.measurableEmbedding).mpr hleft
  rw [hpreS] at hcomp
  refine hcomp.congr_fun (fun p _ ↦ ?_) hS_meas
  simp only [Function.comp_apply, hψ_apply]
  rw [show a + T - p.1 - (a + T - p.2) = p.2 - p.1 by ring]
  ring_nf

/-- **Riemann--Liouville fractional integration by parts**: for $\sigma > 0$, $a \le T$,
$q, r \ge 1$ with $\frac{1}{q} + \frac{1}{r} \le 1 + \sigma$ ($q = r = 1$ when equality holds),
and $f \in L^q(a, T)$, $g \in L^r(a, T)$,
$\int_a^T (I_{a^+}^\sigma f)(t) g(t)\,\mathrm{d}t =
\int_a^T f(t) (I_{T^-}^\sigma g)(t)\,\mathrm{d}t$. -/
theorem lemma_2_1 {σ a T q r : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (haT : a ≤ T) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : 1 / q + 1 / r ≤ 1 + σ) (heq : 1 / q + 1 / r = 1 + σ → q = 1 ∧ r = 1)
    (hf : MemLp f (ENNReal.ofReal q) (volume.restrict (Ioo a T)))
    (hg : MemLp g (ENNReal.ofReal r) (volume.restrict (Ioo a T))) :
    ∫ t in Ioo a T, MeasureTheory.riemannLiouvilleIntegral σ a f t * g t =
      ∫ t in Ioo a T, f t * MeasureTheory.riemannLiouvilleIntegralRight σ T g t := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · simp
  · refine MeasureTheory.integral_riemannLiouvilleIntegral_mul hσ haT ?_
    change IntegrableOn (fun p : ℝ × ℝ ↦ ((p.2 - p.1) ^ (σ - 1) / Real.Gamma σ) * f p.1 * g p.2)
      (orderedSimplex a T)
    rcases le_or_gt 1 σ with hσ1 | hσ1
    · have hf1 : IntegrableOn f (Ioo a T) := by
        rw [IntegrableOn, ← memLp_one_iff_integrable]
        simpa using hf.mono_exponent (ENNReal.ofReal_le_ofReal hq)
      have hg1 : IntegrableOn g (Ioo a T) := by
        rw [IntegrableOn, ← memLp_one_iff_integrable]
        simpa using hg.mono_exponent (ENNReal.ofReal_le_ofReal hr)
      have hfg : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (orderedSimplex a T) := by
        have hprod : IntegrableOn (fun p : ℝ × ℝ ↦ f p.1 * g p.2) (Ioo a T ×ˢ Ioo a T) := by
          rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
          exact hf1.mul_prod hg1
        exact hprod.mono_set (orderedSimplex_subset_prod a T)
      have hS_meas := measurableSet_orderedSimplex a T
      have hbdd : ∀ᵐ p ∂volume.restrict (orderedSimplex a T),
          ‖(p.2 - p.1) ^ (σ - 1) / Real.Gamma σ‖ ≤ (T - a) ^ (σ - 1) / Real.Gamma σ := by
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        have hdiff : 0 < p.2 - p.1 := sub_pos.mpr hp.2.1
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.rpow_pos_of_pos hdiff _),
          abs_of_pos (Real.Gamma_pos_of_pos hσ)]
        exact div_le_div_of_nonneg_right
          (Real.rpow_le_rpow hdiff.le (by linarith [hp.1.1, hp.2.2]) (sub_nonneg.mpr hσ1))
          (Real.Gamma_pos_of_pos hσ).le
      have hker_meas : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ (p.2 - p.1) ^ (σ - 1) / Real.Gamma σ)
          (volume.restrict (orderedSimplex a T)) :=
        (((continuousOn_snd.sub continuousOn_fst).rpow_const fun _ hp ↦ by
          change _ ∈ Ioo a T ∧ _ ∈ Ioo _ T at hp
          exact Or.inl (sub_ne_zero.mpr hp.2.1.ne')).div_const _).aestronglyMeasurable
          hS_meas
      have hmul := Integrable.bdd_mul hfg hker_meas hbdd
      simpa only [IntegrableOn, mul_assoc] using hmul
    · have hqr_strict : 1 / q + 1 / r < 1 + σ := by
        refine lt_of_le_of_ne hqr fun h ↦ ?_
        obtain ⟨rfl, rfl⟩ := heq h
        linarith
      have hfin : IsFiniteMeasure (volume.restrict (Ioo a T)) := ⟨by simp⟩
      rcases lt_or_ge 1 (1 / q + 1 / r) with hqr_gt | hqr_le
      · rcases eq_or_lt_of_le hq with rfl | hq_gt
        · have hr_gt : 1 < r := by
            by_contra hr_le
            have hr_eq : r = 1 := le_antisymm (not_lt.mp hr_le) hr
            simp only [hr_eq, one_div, inv_one] at hqr_strict; linarith
          have hrσ : 1 / r < σ := by
            have h := hqr_strict; simp only [one_div, inv_one] at h; linarith
          exact riemannLiouville_kernel_integrableOn_of_one_left hσ hlt hr_gt hrσ
            (by simpa using hf) hg
        · rcases eq_or_lt_of_le hr with rfl | hr_gt
          · have hqσ : 1 / q < σ := by
              have h := hqr_strict; simp only [one_div, inv_one] at h; linarith
            exact riemannLiouville_kernel_integrableOn_of_one_right hσ hlt hq_gt hqσ
              hf (by simpa using hg)
          · exact riemannLiouville_kernel_integrableOn_of_strict hσ hσ1 hlt hq_gt hr_gt
              hqr_gt hqr_strict hf hg
      · have hq0 : 0 < q := zero_lt_one.trans_le hq
        have hr0 : 0 < r := zero_lt_one.trans_le hr
        have hq_gt : 1 < q := by
          by_contra hq_le
          have hq_eq : q = 1 := le_antisymm (not_lt.mp hq_le) hq
          have hr_pos : 0 < 1 / r := div_pos one_pos hr0
          simp only [hq_eq, one_div, inv_one] at hqr_le hr_pos; linarith
        have hr_gt : 1 < r := by
          by_contra hr_le
          have hr_eq : r = 1 := le_antisymm (not_lt.mp hr_le) hr
          have hq_pos : 0 < 1 / q := div_pos one_pos hq0
          simp only [hr_eq, one_div, inv_one] at hqr_le hq_pos; linarith
        let s0 : ℝ := 1 / q + 1 / r
        have hs0_pos : 0 < s0 := by dsimp [s0]; positivity
        let θ : ℝ := (1 - s0 + σ / 2) / (2 - s0)
        have h2s_pos : 0 < 2 - s0 := by linarith
        have hθ_pos : 0 < θ := div_pos (by linarith) h2s_pos
        have hθ_lt : θ < 1 := (div_lt_one h2s_pos).mpr (by linarith)
        let q₀ : ℝ := ((1 - θ) * (1 / q) + θ)⁻¹
        let r₀ : ℝ := ((1 - θ) * (1 / r) + θ)⁻¹
        have hq_inv_lt : 1 / q < 1 := (div_lt_one hq0).mpr hq_gt
        have hr_inv_lt : 1 / r < 1 := (div_lt_one hr0).mpr hr_gt
        have hq₀_gt : 1 < q₀ := by rw [one_lt_inv₀ (by positivity)]; nlinarith
        have hr₀_gt : 1 < r₀ := by rw [one_lt_inv₀ (by positivity)]; nlinarith
        have hq₀_le : q₀ ≤ q := by
          rw [inv_le_comm₀ (by positivity) hq0]; simp only [one_div] at hq_inv_lt ⊢; nlinarith
        have hr₀_le : r₀ ≤ r := by
          rw [inv_le_comm₀ (by positivity) hr0]; simp only [one_div] at hr_inv_lt ⊢; nlinarith
        have hsum_eq : 1 / q₀ + 1 / r₀ = 1 + σ / 2 := by
          have h1 : 1 / q₀ + 1 / r₀ = s0 + θ * (2 - s0) := by
            simp only [q₀, r₀, s0, one_div, inv_inv]; ring
          have h2 : θ * (2 - s0) = 1 - s0 + σ / 2 := div_mul_cancel₀ _ h2s_pos.ne'
          linarith
        exact riemannLiouville_kernel_integrableOn_of_strict hσ hσ1 hlt hq₀_gt hr₀_gt
          (by linarith) (by linarith)
          (hf.mono_exponent (ENNReal.ofReal_le_ofReal hq₀_le))
          (hg.mono_exponent (ENNReal.ofReal_le_ofReal hr₀_le))

/-- Continuous-function specialization of `lemma_2_1`: for $\sigma > 0$, $a \le T$, and
$f, g \in C([a, T], \mathbb{R})$,
$\int_a^T (I_{a^+}^\sigma f)(t) g(t)\,\mathrm{d}t =
\int_a^T f(t) (I_{T^-}^\sigma g)(t)\,\mathrm{d}t$. -/
theorem lemma_2_1_of_continuousOn {σ a T : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (haT : a ≤ T) (hf : ContinuousOn f (Icc a T)) (hg : ContinuousOn g (Icc a T)) :
    ∫ t in Ioo a T, MeasureTheory.riemannLiouvilleIntegral σ a f t * g t =
      ∫ t in Ioo a T, f t * MeasureTheory.riemannLiouvilleIntegralRight σ T g t :=
  MeasureTheory.integral_riemannLiouvilleIntegral_mul_of_continuousOn hσ haT hf hg

/-- **Endpoint vanishing of left- and right-sided Hadamard fractional integrals**: for $0 < a < T$,
$\sigma > 0$, and $f \in C([a, T], \mathbb{R})$,
$\lim_{t \to a^+} (J_{a^+}^\sigma f)(t) = \lim_{t \to T^-} (J_{T^-}^\sigma f)(t) = 0$. -/
theorem remark_2_1 {σ a T : ℝ} {f : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a < T) (hf : ContinuousOn f (Icc a T)) :
    Tendsto (MeasureTheory.hadamardIntegral σ a f) (𝓝[>] a) (𝓝 0) ∧
      Tendsto (MeasureTheory.hadamardIntegralRight σ T f) (𝓝[<] T) (𝓝 0) :=
  ⟨MeasureTheory.tendsto_hadamardIntegral_nhdsGT hσ ha haT hf,
    MeasureTheory.tendsto_hadamardIntegralRight_nhdsLT hσ ha haT hf⟩

/-- The scale-invariant weighted Lebesgue measure $t^{-1}\,\mathrm{d}t$ on $(a, T)$. -/
@[expose] noncomputable def hadamardMeasure (a T : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo a T)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹)

/-- Definitional unfolding of `hadamardMeasure`. -/
lemma hadamardMeasure_def (a T : ℝ) :
    hadamardMeasure a T = (volume.restrict (Ioo a T)).withDensity (fun t ↦ ENNReal.ofReal t⁻¹) :=
  rfl

private lemma image_exp_Ioo_log {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    Real.exp '' Ioo (Real.log x) (Real.log y) = Ioo x y := by
  ext s
  simp only [mem_image, mem_Ioo]
  constructor
  · rintro ⟨u, ⟨hxu, huy⟩, rfl⟩
    exact ⟨by simpa [Real.exp_log hx] using Real.exp_strictMono hxu,
      by simpa [Real.exp_log (hx.trans hxy)] using Real.exp_strictMono huy⟩
  · rintro ⟨hxs, hsy⟩
    have hs : 0 < s := hx.trans hxs
    exact ⟨Real.log s, ⟨Real.log_lt_log hx hxs, Real.log_lt_log hs hsy⟩, Real.exp_log hs⟩

private lemma memLp_comp_exp_of_memLp_hadamardMeasure {a T q : ℝ} {f : ℝ → ℝ}
    (ha : 0 < a) (haT : a < T) (hq : 1 ≤ q)
    (hf : MemLp f (ENNReal.ofReal q) (hadamardMeasure a T)) :
    MemLp (f ∘ Real.exp) (ENNReal.ofReal q) (volume.restrict (Ioo (Real.log a) (Real.log T))) := by
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  have hq_ne : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.mpr hq0).ne'
  have hT : 0 < T := ha.trans haT
  have hac : volume.restrict (Ioo a T) ≪ hadamardMeasure a T := by
    refine Measure.AbsolutelyContinuous.mk fun s hs_meas hs_zero ↦ ?_
    rw [hadamardMeasure, withDensity_apply _ hs_meas] at hs_zero
    have hle : (volume.restrict (Ioo a T)) s ≤
        ENNReal.ofReal T * ∫⁻ t in s, ENNReal.ofReal t⁻¹ ∂volume.restrict (Ioo a T) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← setLIntegral_one,
        Measure.restrict_restrict hs_meas]
      refine setLIntegral_mono' (hs_meas.inter measurableSet_Ioo) fun t ht ↦ ?_
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_mul hT.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have ht_pos : 0 < t := ha.trans ht.2.1
      rw [le_mul_inv_iff₀ ht_pos, one_mul]
      exact ht.2.2.le
    rw [hs_zero, mul_zero] at hle
    exact nonpos_iff_eq_zero.mp hle
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioo a T)) :=
    hf.aestronglyMeasurable.mono_ac hac
  have hcomp_meas : AEStronglyMeasurable (f ∘ Real.exp)
      (volume.restrict (Ioo (Real.log a) (Real.log T))) := by
    let f₀ : ℝ → ℝ := hf_meas.mk f
    refine (hf_meas.measurable_mk.comp Real.measurable_exp).aestronglyMeasurable.congr ?_
    obtain ⟨B, hB_sub, hB_meas, hB_null⟩ :=
      exists_measurable_superset_of_null (ae_iff.mp hf_meas.ae_eq_mk)
    have hpre_null : volume.restrict (Ioo (Real.log a) (Real.log T))
        {τ | f₀ (Real.exp τ) ≠ (f ∘ Real.exp) τ} = 0 := by
      rw [Measure.restrict_apply' measurableSet_Ioo]
      let N : Set ℝ := B ∩ Ioo a T
      have hN_meas : MeasurableSet N := hB_meas.inter measurableSet_Ioo
      have hN_null : volume N = 0 := by
        simpa [N, Measure.restrict_apply' measurableSet_Ioo] using hB_null
      have hsub : {τ | f₀ (Real.exp τ) ≠ (f ∘ Real.exp) τ} ∩ Ioo (Real.log a) (Real.log T) ⊆
          Real.exp ⁻¹' N := by
        rintro τ ⟨hτ1, hτ2⟩
        refine ⟨hB_sub fun h ↦ hτ1 h.symm, ?_⟩
        rw [← image_exp_Ioo_log ha haT]
        exact mem_image_of_mem _ hτ2
      refine measure_mono_null hsub ?_
      have hpre_meas : MeasurableSet (Real.exp ⁻¹' N) :=
        measurableSet_preimage Real.measurable_exp hN_meas
      have hzero : ∫⁻ τ in Real.exp ⁻¹' N, ENNReal.ofReal (Real.exp τ) = 0 := by
        have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hpre_meas
          (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn
          (fun _ ↦ (1 : ℝ≥0∞))
        simpa [abs_of_pos (Real.exp_pos _), mul_one,
          setLIntegral_measure_zero _ _ (measure_mono_null (image_preimage_subset _ _) hN_null)]
          using h1.symm
      rw [setLIntegral_eq_zero_iff hpre_meas Real.measurable_exp.ennreal_ofReal] at hzero
      have h_ae_notMem : ∀ᵐ τ : ℝ, τ ∉ Real.exp ⁻¹' N :=
        hzero.mono fun τ hτ hmem ↦
          absurd (hτ hmem) (ENNReal.ofReal_pos.mpr (Real.exp_pos τ)).ne'
      have h0 := ae_iff.mp h_ae_notMem
      convert h0 using 2
      ext τ
      simp
    exact ae_iff.mpr hpre_null
  rw [MemLp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top hcomp_meas,
    ENNReal.toReal_ofReal hq0.le]
  refine ENNReal.rpow_lt_top_of_nonneg (by positivity) ?_
  have himg : (∫⁻ τ in Ioo (Real.log a) (Real.log T), ‖(f ∘ Real.exp) τ‖ₑ ^ q) =
      ∫⁻ t in Ioo a T, ‖f t‖ₑ ^ q * ENNReal.ofReal t⁻¹ := by
    rw [← image_exp_Ioo_log ha haT,
      lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
        (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
    refine setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    have hexp : 0 < Real.exp u := Real.exp_pos u
    rw [abs_of_pos hexp, Function.comp_apply, mul_comm (ENNReal.ofReal (Real.exp u)),
      mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hexp.le), inv_mul_cancel₀ hexp.ne',
      ENNReal.ofReal_one, mul_one]
  have hhad : (∫⁻ t in Ioo a T, ‖f t‖ₑ ^ q * ENNReal.ofReal t⁻¹) =
      ∫⁻ t, ‖f t‖ₑ ^ q ∂hadamardMeasure a T := by
    rw [hadamardMeasure,
      lintegral_withDensity_eq_lintegral_mul₀ (by fun_prop) (hf_meas.eNorm.pow_const q)]
    simp_rw [Pi.mul_apply, mul_comm]
  rw [himg, hhad]
  have hnorm := hf.eLpNorm_lt_top
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq_ne ENNReal.coe_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal hq0.le] at hnorm
  exact ((ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.mpr hq0)).mp hnorm).ne

/-- **Hadamard fractional integration by parts**: for $\sigma > 0$, $0 < a \le T$,
$q, r \ge 1$ with $\frac{1}{q} + \frac{1}{r} \le 1 + \sigma$ ($q = r = 1$ when equality holds),
and $f \in L^q((a, T), t^{-1}\,\mathrm{d}t)$, $g \in L^r((a, T), t^{-1}\,\mathrm{d}t)$,
$\int_a^T (J_{a^+}^\sigma f)(t) g(t) t^{-1}\,\mathrm{d}t =
\int_a^T f(t) (J_{T^-}^\sigma g)(t) t^{-1}\,\mathrm{d}t$. -/
theorem lemma_2_2 {σ a T q r : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a ≤ T) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hqr : 1 / q + 1 / r ≤ 1 + σ) (heq : 1 / q + 1 / r = 1 + σ → q = 1 ∧ r = 1)
    (hf : MemLp f (ENNReal.ofReal q) (hadamardMeasure a T))
    (hg : MemLp g (ENNReal.ofReal r) (hadamardMeasure a T)) :
    ∫ t in Ioo a T, MeasureTheory.hadamardIntegral σ a f t * g t * t⁻¹ =
      ∫ t in Ioo a T, f t * MeasureTheory.hadamardIntegralRight σ T g t * t⁻¹ := by
  rcases eq_or_lt_of_le haT with rfl | hlt
  · simp
  · have hlhs : ∫ t in Ioo a T, MeasureTheory.hadamardIntegral σ a f t * g t * t⁻¹ =
        ∫ τ in Ioo (Real.log a) (Real.log T),
          MeasureTheory.riemannLiouvilleIntegral σ (Real.log a) (f ∘ Real.exp) τ *
            (g ∘ Real.exp) τ := by
      rw [← image_exp_Ioo_log ha hlt,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hexp_ge : a ≤ Real.exp u := by
        simpa [Real.exp_log ha] using Real.exp_le_exp.mpr hu.1.le
      rw [abs_of_pos hexp, smul_eq_mul,
        MeasureTheory.hadamardIntegral_eq_riemannLiouvilleIntegral σ ha hexp_ge f, Real.log_exp,
        Function.comp_apply]
      field_simp [hexp.ne']
    have hrhs : ∫ t in Ioo a T, f t * MeasureTheory.hadamardIntegralRight σ T g t * t⁻¹ =
        ∫ τ in Ioo (Real.log a) (Real.log T),
          (f ∘ Real.exp) τ *
            MeasureTheory.riemannLiouvilleIntegralRight σ (Real.log T) (g ∘ Real.exp) τ := by
      rw [← image_exp_Ioo_log ha hlt,
        integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
          (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt) Real.exp_injective.injOn]
      refine setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ ?_
      have hexp : 0 < Real.exp u := Real.exp_pos u
      have hexp_le : Real.exp u ≤ T := by
        simpa [Real.exp_log (ha.trans hlt)] using Real.exp_le_exp.mpr hu.2.le
      rw [abs_of_pos hexp, smul_eq_mul,
        MeasureTheory.hadamardIntegralRight_eq_riemannLiouvilleIntegralRight σ hexp hexp_le g,
        Real.log_exp, Function.comp_apply]
      field_simp [hexp.ne']
    rw [hlhs, hrhs]
    exact lemma_2_1 hσ (Real.log_le_log ha hlt.le) hq hr hqr heq
      (memLp_comp_exp_of_memLp_hadamardMeasure ha hlt hq hf)
      (memLp_comp_exp_of_memLp_hadamardMeasure ha hlt hr hg)

/-- Continuous-function specialization of `lemma_2_2`: for $\sigma > 0$, $0 < a \le T$, and
$f, g \in C([a, T], \mathbb{R})$,
$\int_a^T (J_{a^+}^\sigma f)(t) g(t) t^{-1}\,\mathrm{d}t =
\int_a^T f(t) (J_{T^-}^\sigma g)(t) t^{-1}\,\mathrm{d}t$. -/
theorem lemma_2_2_of_continuousOn {σ a T : ℝ} {f g : ℝ → ℝ}
    (hσ : 0 < σ) (ha : 0 < a) (haT : a ≤ T)
    (hf : ContinuousOn f (Icc a T)) (hg : ContinuousOn g (Icc a T)) :
    ∫ t in Ioo a T, MeasureTheory.hadamardIntegral σ a f t * g t * t⁻¹ =
      ∫ t in Ioo a T, f t * MeasureTheory.hadamardIntegralRight σ T g t * t⁻¹ :=
  MeasureTheory.integral_hadamardIntegral_mul_inv_of_continuousOn hσ ha haT hf hg

end FractionalIBP

/-! ### Normalized Logarithmic Profile and Right-Sided Hadamard Evaluation -/

section LogProfile

/-- Normalized logarithmic cutoff profile
$\mu(t) = (\log(T / a))^{-\kappa} (\log(T / t))^\kappa$. -/
@[expose] noncomputable def muProfile (a T κ t : ℝ) : ℝ :=
  (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ κ

/-- Definitional unfolding of `muProfile`. -/
lemma muProfile_def (a T κ t : ℝ) :
    muProfile a T κ t = (Real.log (T / a)) ^ (-κ) * (Real.log (T / t)) ^ κ := rfl

/-- Nonnegativity of `muProfile` on $[a, T]$ for $0 < a < T$. -/
theorem muProfile_nonneg {a T κ t : ℝ} (ha : 0 < a) (haT : a < T) (ht : t ∈ Icc a T) :
    0 ≤ muProfile a T κ t := by
  have hTa : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  have hTt : 0 ≤ Real.log (T / t) := Real.log_nonneg ((one_le_div (ha.trans_le ht.1)).mpr ht.2)
  exact mul_nonneg (Real.rpow_nonneg hTa.le _) (Real.rpow_nonneg hTt _)

/-- Evaluation of `muProfile` at the left endpoint $t = a$ for $0 < a < T$. -/
@[simp] theorem muProfile_at_a {a T κ : ℝ} (ha : 0 < a) (haT : a < T) :
    muProfile a T κ a = 1 := by
  have hTa : 0 < Real.log (T / a) := Real.log_pos ((one_lt_div ha).mpr haT)
  rw [muProfile_def, ← Real.rpow_add hTa, neg_add_cancel, Real.rpow_zero]

/-- Evaluation of `muProfile` at the right endpoint $t = T$ for $0 < T$ and $\kappa > 0$. -/
@[simp] theorem muProfile_at_T {a T κ : ℝ} (hT : 0 < T) (hκ : 0 < κ) :
    muProfile a T κ T = 0 := by
  rw [muProfile_def, div_self hT.ne', Real.log_one, Real.zero_rpow hκ.ne', mul_zero]

/-- Exact evaluation of the right-sided Hadamard fractional integral on `muProfile` for
$t \in [a, T]$:
$(J_{T^-}^\sigma \mu)(t) =
\frac{\Gamma(\kappa + 1)}{\Gamma(\sigma + \kappa + 1)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\sigma + \kappa}$. -/
theorem lemma_2_3_pp1 {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Icc a T) :
    MeasureTheory.hadamardIntegralRight σ T (muProfile a T κ) t =
      (Real.Gamma (κ + 1) / Real.Gamma (σ + κ + 1)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ) :=
  MeasureTheory.hadamardIntegralRight_log_div_rpow hσ hκ ha haT ht

/-- Exact logarithmic-derivative identity for the right-sided Hadamard fractional integral on
`muProfile` for $t \in (a, T)$:
$t\,(J_{T^-}^\sigma \mu)'(t) =
-\frac{\Gamma(\kappa + 1)}{\Gamma(\sigma + \kappa)}
(\log(T / a))^{-\kappa} (\log(T / t))^{\sigma + \kappa - 1}$. -/
theorem lemma_2_3_pp2 {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hσκ : 1 < σ + κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Ioo a T) :
    t * deriv (MeasureTheory.hadamardIntegralRight σ T (muProfile a T κ)) t =
      -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ - 1) :=
  MeasureTheory.mul_deriv_hadamardIntegralRight_log_div_rpow hσ hκ hσκ ha haT ht

/-- Combined statement of `lemma_2_3_pp1` and `lemma_2_3_pp2` on $(a, T)$. -/
theorem lemma_2_3 {σ κ a T t : ℝ}
    (hσ : 0 < σ) (hκ : 0 < κ) (hσκ : 1 < σ + κ) (ha : 0 < a) (haT : a < T) (ht : t ∈ Ioo a T) :
    MeasureTheory.hadamardIntegralRight σ T (muProfile a T κ) t =
      (Real.Gamma (κ + 1) / Real.Gamma (σ + κ + 1)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ) ∧
    t * deriv (MeasureTheory.hadamardIntegralRight σ T (muProfile a T κ)) t =
      -(Real.Gamma (κ + 1) / Real.Gamma (σ + κ)) * (Real.log (T / a)) ^ (-κ) *
        (Real.log (T / t)) ^ (σ + κ - 1) :=
  ⟨lemma_2_3_pp1 hσ hκ ha haT (Ioo_subset_Icc_self ht),
    lemma_2_3_pp2 hσ hκ hσκ ha haT ht⟩

end LogProfile

end Papers.arxiv_2201_11229

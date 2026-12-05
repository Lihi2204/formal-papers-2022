module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey Bobkov, Gennadiy Chistyakov,
   Friedrich Götze, "Richter's local limit theorem, its refinement, and related results",
   arXiv:2208.09534 (arXiv:2208.09534v2), https://arxiv.org/abs/2208.09534, DOI:
   https://doi.org/10.1007/s10986-023-09598-9. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2208_09534.ConvolvedMaxDensity

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Density
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Symmetrized Characteristic-Function $L^{2m}$ Norms (Proposition 3.1)

Formalizes Proposition 3.1 (Equation (3.1)), the symmetrized density identity, the exterior
$L^{4m}$ characteristic-function decay bound, and convolution-power moment helpers of Section 3
of S. G. Bobkov, G. P. Chistyakov, and F. Götze, *Richter's local limit theorem, its refinement,
and related results* (`arXiv:2208.09534v2`), under standard Lean axioms.

## Main declarations

- `charFun_symmSum_eq_norm_sq_pow`, `maxDensity_symmSum_eq_charFunDensity_zero`: symmetrized-sum
  characteristic function and zero-point density identity.
- `ennreal_integral_norm_charFun_pow_two_mul_le`, `integral_norm_charFun_pow_two_mul_le`,
  `integral_norm_charFun_map_pow_two_mul_le`: Proposition 3.1 ((3.1)) $L^{2m}$ characteristic
  function bound.
- `setIntegral_norm_charFun_pow_four_mul_le`, `setIntegral_norm_charFun_pow_four_mul_le_of_var`:
  Section 3 exterior $L^{4m}$ characteristic-function decay bounds.
- `maxDensity_convPower_le_div_sqrt`, `convPower_memLp_variance`,
  `prod_sub_mean_variance_and_norm_sq`: convolution-power density and symmetrized variance APIs.

## Source correspondence

- `main.tex`, Section 3 (lines 559–638):
  - Proposition 3.1 & Equation (3.1) (lines 559–585): `charFun_symmSum_eq_norm_sq_pow`,
    `maxDensity_symmSum_eq_charFunDensity_zero`, `ennreal_integral_norm_charFun_pow_two_mul_le`,
    `integral_norm_charFun_pow_two_mul_le`, `integral_norm_charFun_map_pow_two_mul_le`.
  - Exterior $L^{4m}$ decay bound (lines 630–638):
    `setIntegral_norm_charFun_pow_four_mul_le`, `setIntegral_norm_charFun_pow_four_mul_le_of_var`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### Proposition 3.1: $L^{2m}$-norm bounds and exterior $L^{4m}$ decay -/

section Proposition31

/-- The symmetrized convolution power `μ^{*m} ∗ (-μ)^{*m}` is a probability measure. -/
theorem isProbabilityMeasure_symmSum {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m) := by
  have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
  infer_instance

/-- Characteristic function of `μ.map Neg.neg` equals the complex conjugate of `charFun μ`. -/
theorem charFun_map_neg (μ : Measure ℝ) (t : ℝ) :
    charFun (μ.map Neg.neg) t = starRingEnd ℂ (charFun μ t) := by
  rw [← charFun_neg, charFun_apply_real, charFun_apply_real,
    integral_map measurable_neg.aemeasurable (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp ((t : ℂ) * x * Complex.I)).aestronglyMeasurable]
  congr 1 with x; congr 1; push_cast; ring

/-- Characteristic function of `μ^{*m} ∗ (-μ)^{*m}` equals `‖charFun μ t‖ ^ (2 * m)`. -/
theorem charFun_symmSum_eq_norm_sq_pow (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) (t : ℝ) :
    charFun (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m) t =
      ((‖charFun μ t‖ ^ (2 * m) : ℝ) : ℂ) := by
  have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
  rw [charFun_conv, Measure.charFun_convolutionPower, Measure.charFun_convolutionPower,
    charFun_map_neg, ← mul_pow, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_pow,
    ← pow_mul, mul_comm 2 m]

private lemma integrable_symmSum_charFun {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : μ.maxDensity ≤ ENNReal.ofReal M) {m : ℕ} (hm : 1 ≤ m) :
    Integrable (charFun (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m)) volume := by
  have := isProbabilityMeasure_symmSum (μ := μ) m
  have hint := integrable_norm_charFun_pow_of_maxDensity_le hM (show 2 ≤ 2 * m by omega)
  refine (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
    (hint.congr (ae_of_all _ fun t ↦ ?_))
  dsimp only
  rw [charFun_symmSum_eq_norm_sq_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma symmSum_charFunDensity_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] (m : ℕ) :
    (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).charFunDensity 0 =
      (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * m) := by
  simp only [Measure.charFunDensity_def, charFun_symmSum_eq_norm_sq_pow, Complex.ofReal_zero,
    mul_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  rw [integral_complex_ofReal, Complex.ofReal_re]

private lemma symmSum_charFunDensity_le_zero {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}
    (x : ℝ) :
    (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).charFunDensity x ≤
      (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).charFunDensity 0 := by
  rw [symmSum_charFunDensity_zero]
  refine (Measure.charFunDensity_le _ x).trans_eq ?_
  congr 1; refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only; rw [charFun_symmSum_eq_norm_sq_pow, Complex.norm_real,
    Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]

/-- **Symmetrized-sum maximum density identity**: for `1 ≤ m` and `μ.maxDensity ≤ ENNReal.ofReal M`,
`M(μ^{*m} ∗ (-μ)^{*m}) = q_m(0) = (2 * π)⁻¹ * ∫ t, ‖charFun μ t‖ ^ (2 * m)`. -/
theorem maxDensity_symmSum_eq_charFunDensity_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M : ℝ} (hM : μ.maxDensity ≤ ENNReal.ofReal M) {m : ℕ} (hm : 1 ≤ m) :
    (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).maxDensity =
      ENNReal.ofReal
        ((μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).charFunDensity 0) ∧
      (μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).charFunDensity 0 =
        (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * m) := by
  let ν := μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m
  have := isProbabilityMeasure_symmSum (μ := μ) m
  have hint := integrable_symmSum_charFun hM hm
  have hwd : ν = volume.withDensity fun x ↦ ENNReal.ofReal (ν.charFunDensity x) :=
    Measure.eq_withDensity_charFunDensity hint
  have hcont : Continuous ν.charFunDensity := Measure.continuous_charFunDensity
  have hmax_le : ν.maxDensity ≤ ENNReal.ofReal (ν.charFunDensity 0) := by
    conv_lhs => rw [hwd]
    rw [Measure.maxDensity_withDensity hcont.measurable.aemeasurable.ennreal_ofReal]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ by
      simpa using ENNReal.ofReal_le_ofReal (symmSum_charFunDensity_le_zero x))
  have hmax_ge : ENNReal.ofReal (ν.charFunDensity 0) ≤ ν.maxDensity := by
    conv_rhs => rw [hwd]
    rw [Measure.maxDensity_withDensity hcont.measurable.aemeasurable.ennreal_ofReal]
    refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    let c : ℝ := ν.charFunDensity 0 - (ε : ℝ)
    have hε_pos : (0 : ℝ) < ε := hε
    have hpos : 0 < volume {x : ℝ | c < ν.charFunDensity x} :=
      (isOpen_lt continuous_const hcont).measure_pos volume ⟨0, by dsimp [c]; linarith⟩
    have hle_c : ENNReal.ofReal c ≤
        eLpNormEssSup (fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) volume := by
      by_contra! hlt
      refine hpos.ne' (measure_mono_null (fun x hx ↦ ?_)
        (ae_iff.mp (eNorm_ae_le_eLpNormEssSup
          (fun y ↦ ENNReal.ofReal (ν.charFunDensity y)) volume)))
      exact fun h ↦ hlt.not_ge ((ENNReal.ofReal_le_ofReal (Set.mem_ofPred_eq.mp hx).le).trans
        (by simpa using h))
    refine (ENNReal.ofReal_le_ofReal (show ν.charFunDensity 0 ≤ c + (ε : ℝ) by
      dsimp [c]; linarith)).trans (ENNReal.ofReal_add_le.trans ?_)
    rw [ENNReal.ofReal_coe_nnreal]; exact add_le_add hle_c le_rfl
  exact ⟨le_antisymm hmax_le hmax_ge, symmSum_charFunDensity_zero m⟩

private lemma symmSum_maxDensity_inv_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ}
    (hm : 1 ≤ m) :
    (m : ℝ≥0∞) * (μ.maxDensity ^ 2)⁻¹ ≤
      ((μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m).maxDensity ^ 2)⁻¹ := by
  let P' : Measure (Fin (2 * m) → ℝ) := Measure.pi fun _ ↦ μ
  have : IsProbabilityMeasure P' := Measure.pi.instIsProbabilityMeasure _
  let ξ : Fin (2 * m) → (Fin (2 * m) → ℝ) → ℝ := fun i ω ↦ if i.1 < m then ω i else -(ω i)
  have hm_ξ : ∀ i : Fin (2 * m), AEMeasurable (ξ i) P' := fun i ↦ by
    dsimp [ξ]; split_ifs
    · exact (measurable_pi_apply i).aemeasurable
    · exact (measurable_pi_apply i).neg.aemeasurable
  have hindep : iIndepFun ξ P' := by
    let g : (Fin (2 * m)) → ℝ → ℝ := fun i x ↦ if i.1 < m then x else -x
    have hg : ∀ i, Measurable (g i) := fun i ↦ by dsimp [g]; split_ifs <;> fun_prop
    exact (iIndepFun_pi (μ := fun _ : Fin (2 * m) ↦ μ) (X := fun _ ↦ (id : ℝ → ℝ))
      fun _ ↦ aemeasurable_id).comp g hg
  have hlaw_i : ∀ i : Fin (2 * m), maxDensity (ξ i) P' = μ.maxDensity := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (2 * m) ↦ μ) i
    dsimp [ξ]; split_ifs
    · exact hmp.hasLaw.maxDensity_eq
    · rw [maxDensity_neg, hmp.hasLaw.maxDensity_eq]
  have hlaw_sum : P'.map (fun ω ↦ ∑ i : Fin (2 * m), ξ i ω) =
      μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m := by
    have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have := isProbabilityMeasure_symmSum (μ := μ) m
    have := (Measure.isProbabilityMeasure_map_iff
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm_ξ i)).mpr ‹_›
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf := congrFun (hindep.charFun_map_fun_sum_eq_prod hm_ξ) t
    simp only [Finset.prod_apply] at hcf
    rw [hcf, charFun_symmSum_eq_norm_sq_pow]
    have hterm : ∀ i : Fin (2 * m), charFun (P'.map (ξ i)) t =
        if i.1 < m then charFun μ t else starRingEnd ℂ (charFun μ t) := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin (2 * m) ↦ μ) i).map_eq
      dsimp [ξ]; split_ifs with hi
      · rw [show (fun ω : Fin (2 * m) → ℝ ↦ ω i) = eval i from rfl, hmp]
      · have hev : P'.map (Neg.neg ∘ fun ω : Fin (2 * m) → ℝ ↦ ω i) =
            (P'.map (eval i)).map Neg.neg :=
          (Measure.map_map measurable_neg (measurable_pi_apply i)).symm
        change charFun (P'.map (Neg.neg ∘ fun ω : Fin (2 * m) → ℝ ↦ ω i)) t = _
        rw [hev, hmp, charFun_map_neg]
    simp_rw [hterm]
    let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
      { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨m + j.1, by omega⟩)
        invFun := fun i ↦ if h : i.1 < m then Sum.inl ⟨i.1, h⟩
          else Sum.inr ⟨i.1 - m, by omega⟩
        left_inv := fun s ↦ by rcases s with j | j <;> simp
        right_inv := fun i ↦ by
          by_cases h : i.1 < m
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]; omega }
    have hsplit : (∏ i : Fin (2 * m),
          if i.1 < m then charFun μ t else starRingEnd ℂ (charFun μ t)) =
        (∏ _i : Fin m, charFun μ t) * ∏ _i : Fin m, starRingEnd ℂ (charFun μ t) := by
      rw [← Fintype.prod_equiv e (Sum.elim (fun _ ↦ charFun μ t)
        (fun _ ↦ starRingEnd ℂ (charFun μ t))) _ fun s ↦ by rcases s with j | j <;> simp [e],
        Fintype.prod_sum_type]
      simp [Sum.elim]
    rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 m]
  have h22 := inv_maxDensity_sq_sum_le hm_ξ hindep
  simp_rw [hlaw_i, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    maxDensity_eq_map_maxDensity (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm_ξ i),
    hlaw_sum] at h22
  refine le_trans ?_ h22
  rw [← mul_assoc, Nat.cast_mul, Nat.cast_two, ← mul_assoc,
    show (1 / 2 : ℝ≥0∞) * 2 = 1 by rw [one_div, ENNReal.inv_mul_cancel two_ne_zero (by simp)],
    one_mul]

/-- **Proposition 3.1 ((3.1)) in `ℝ≥0∞`**: for every probability measure `μ` on `ℝ` and `1 ≤ m`,
`ENNReal.ofReal ((2 * π)⁻¹) * ∫⁻ t, ENNReal.ofReal (‖charFun μ t‖ ^ (2 * m)) ≤`
`μ.maxDensity / ENNReal.ofReal √m`. -/
theorem ennreal_integral_norm_charFun_pow_two_mul_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {m : ℕ} (hm : 1 ≤ m) :
    ENNReal.ofReal ((2 * Real.pi)⁻¹) * ∫⁻ t : ℝ, ENNReal.ofReal (‖charFun μ t‖ ^ (2 * m)) ≤
      μ.maxDensity / ENNReal.ofReal (Real.sqrt m) := by
  have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  rcases eq_or_ne μ.maxDensity ⊤ with htop | hfin
  · rw [htop, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]; exact le_top
  set M : ℝ := μ.maxDensity.toReal
  have hM_le : μ.maxDensity ≤ ENNReal.ofReal M := (ENNReal.ofReal_toReal hfin).symm.le
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM_le
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hac hrn
  have hint := integrable_norm_charFun_pow_of_maxDensity_le hM_le (show 2 ≤ 2 * m by omega)
  let ν := μ.convolutionPower m ∗ (μ.map Neg.neg).convolutionPower m
  have := isProbabilityMeasure_symmSum (μ := μ) m
  obtain ⟨hν_max, hν_zero⟩ := maxDensity_symmSum_eq_charFunDensity_zero hM_le hm
  have hinv := symmSum_maxDensity_inv_le (μ := μ) hm
  rw [hν_max, ← ENNReal.ofReal_toReal hfin] at hinv
  have hpow_le : ENNReal.ofReal (m : ℝ) * (ENNReal.ofReal M ^ 2)⁻¹ ≤
      (ENNReal.ofReal (ν.charFunDensity 0) ^ 2)⁻¹ := by
    simpa [M] using hinv
  have hν_pos : 0 ≤ ν.charFunDensity 0 := Measure.charFunDensity_nonneg 0
  have hsq_le : ENNReal.ofReal (ν.charFunDensity 0 ^ 2) ≤ ENNReal.ofReal (M ^ 2 / m) := by
    have h1 := ENNReal.inv_le_inv' hpow_le
    rw [inv_inv] at h1
    calc ENNReal.ofReal (ν.charFunDensity 0 ^ 2)
        = ENNReal.ofReal (ν.charFunDensity 0) ^ 2 := by
          rw [sq, ENNReal.ofReal_mul hν_pos, ← sq]
      _ ≤ (ENNReal.ofReal (m : ℝ) * (ENNReal.ofReal M ^ 2)⁻¹)⁻¹ := h1
      _ = ENNReal.ofReal (M ^ 2 / m) := by
          rw [sq, ← ENNReal.ofReal_mul hM_pos.le, ← sq,
            ← ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hM_pos),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg m),
            ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (m : ℝ) * (M ^ 2)⁻¹)]
          congr 1; field_simp [hM_pos.ne']
  have hν_sq : ν.charFunDensity 0 ^ 2 ≤ M ^ 2 / m :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq_le
  have hreal : (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * m) ≤ M / Real.sqrt m := by
    rw [← hν_zero]
    calc ν.charFunDensity 0 ≤ Real.sqrt (M ^ 2 / m) := Real.le_sqrt_of_sq_le hν_sq
      _ = M / Real.sqrt m := by rw [Real.sqrt_div (sq_nonneg M), Real.sqrt_sq hM_pos.le]
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hfin,
    ← ENNReal.ofReal_div_of_pos hm_pos]
  exact ENNReal.ofReal_le_ofReal hreal

/-- **Proposition 3.1 ((3.1))**: for `μ.maxDensity ≤ ENNReal.ofReal M` and `1 ≤ m`,
`(2 * π)⁻¹ * ∫ t, ‖charFun μ t‖ ^ (2 * m) ≤ M / √m`. -/
theorem integral_norm_charFun_pow_two_mul_le {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : μ.maxDensity ≤ ENNReal.ofReal M) {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * m) ≤ M / Real.sqrt m := by
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hM_pos : 0 < M := pos_of_rnDeriv_ae_le hac hrn
  have hm_pos : 0 < Real.sqrt m := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hint := integrable_norm_charFun_pow_of_maxDensity_le hM (show 2 ≤ 2 * m by omega)
  have henn := (ennreal_integral_norm_charFun_pow_two_mul_le (μ := μ) hm).trans
    (ENNReal.div_le_div_right hM _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hm_pos] at henn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn

/-- **Proposition 3.1 ((3.1)) for a random variable `ξ`**. -/
theorem integral_norm_charFun_map_pow_two_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {M : ℝ} (hM : maxDensity ξ P ≤ ENNReal.ofReal M)
    {m : ℕ} (hm : 1 ≤ m) :
    (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun (P.map ξ) t‖ ^ (2 * m) ≤ M / Real.sqrt m := by
  have hm_ξ := mem_maxDensity_aemeasurable hM
  have := (Measure.isProbabilityMeasure_map_iff hm_ξ).mpr ‹_›
  rw [maxDensity_eq_map_maxDensity hm_ξ] at hM
  exact integral_norm_charFun_pow_two_mul_le hM hm

/-- Exterior $L^{4m}$ characteristic-function bound (Section 3): for `1 ≤ m` and `ε > 0`,
`∫ t in {t | ε ≤ |t|}, ‖charFun (P.map ξ) t‖ ^ (4 * m) ≤ (2 * π * M / √m) * exp (...)`. -/
theorem setIntegral_norm_charFun_pow_four_mul_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ξ : Ω → ℝ} {M ε : ℝ} (hM : maxDensity ξ P ≤ ENNReal.ofReal M)
    (hξ : MemLp ξ 2 P) (hε : 0 < ε) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map ξ) t‖ ^ (4 * m) ≤
      (2 * Real.pi * M / Real.sqrt m) *
        Real.exp (-((m : ℝ) * ε ^ 2 /
          (48 * M ^ 2 * (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ^ 2))) := by
  have hm_ξ := mem_maxDensity_aemeasurable hM
  have := (Measure.isProbabilityMeasure_map_iff hm_ξ).mpr ‹_›
  obtain ⟨_, hpdf_le⟩ := (maxDensity_le_ofReal_iff (X := ξ) (P := P)).mp hM
  have hM_pos : 0 < M := pos_of_maxDensity_le hM
  have hint_2m : Integrable (fun t : ℝ ↦ ‖charFun (P.map ξ) t‖ ^ (2 * m)) volume := by
    rw [maxDensity_eq_map_maxDensity hm_ξ] at hM
    exact integrable_norm_charFun_pow_of_maxDensity_le hM (show 2 ≤ 2 * m by omega)
  have hint_4m : Integrable (fun t : ℝ ↦ ‖charFun (P.map ξ) t‖ ^ (4 * m)) volume := by
    rw [maxDensity_eq_map_maxDensity hm_ξ] at hM
    exact integrable_norm_charFun_pow_of_maxDensity_le hM (show 2 ≤ 4 * m by omega)
  set δ : ℝ := charFunSupAway (P.map ξ) ε
  have hδ_nn : 0 ≤ δ := charFunSupAway_nonneg _ _
  have hpt : ∀ t ∈ {t : ℝ | ε ≤ |t|},
      ‖charFun (P.map ξ) t‖ ^ (4 * m) ≤ δ ^ (2 * m) * ‖charFun (P.map ξ) t‖ ^ (2 * m) := by
    intro t ht
    rw [show 4 * m = 2 * m + 2 * m by ring, pow_add]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (norm_nonneg _) (norm_charFun_le_charFunSupAway ht) _) (by positivity)
  have hstat := charFunSupAway_map_le_exp_statuljavicus hpdf_le hξ hε
  have hδ_pow : δ ^ (2 * m) ≤ Real.exp (-((m : ℝ) * ε ^ 2 /
      (48 * M ^ 2 * (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ^ 2))) := by
    refine (pow_le_pow_left₀ hδ_nn hstat (2 * m)).trans_eq ?_
    rw [← Real.exp_nat_mul]; congr 1; push_cast
    have hden_ne : (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ≠ 0 := by positivity
    field_simp [hM_pos.ne', hden_ne]; ring
  have h2m_int : ∫ t : ℝ, ‖charFun (P.map ξ) t‖ ^ (2 * m) ≤ 2 * Real.pi * M / Real.sqrt m := by
    have h1 := integral_norm_charFun_map_pow_two_mul_le hM hm
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, mul_div_assoc'] at h2
  calc ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map ξ) t‖ ^ (4 * m)
      ≤ ∫ t in {t : ℝ | ε ≤ |t|}, δ ^ (2 * m) * ‖charFun (P.map ξ) t‖ ^ (2 * m) :=
        setIntegral_mono_on hint_4m.integrableOn (hint_2m.const_mul _).integrableOn
          (measurableSet_le measurable_const (by fun_prop)) hpt
    _ = δ ^ (2 * m) * ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map ξ) t‖ ^ (2 * m) :=
        integral_const_mul _ _
    _ ≤ δ ^ (2 * m) * ∫ t : ℝ, ‖charFun (P.map ξ) t‖ ^ (2 * m) := by
        refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hδ_nn _)
        conv_rhs => rw [← Measure.restrict_univ (μ := volume)]
        exact setIntegral_mono_set hint_2m.integrableOn (ae_of_all _ fun _ ↦ by positivity)
          (Eventually.of_forall (Set.subset_univ _))
    _ ≤ Real.exp (-((m : ℝ) * ε ^ 2 /
          (48 * M ^ 2 * (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ^ 2))) *
          (2 * Real.pi * M / Real.sqrt m) :=
        mul_le_mul hδ_pow h2m_int (integral_nonneg fun _ ↦ by positivity) (Real.exp_pos _).le
    _ = _ := mul_comm _ _

/-- Simplified exterior $L^{4m}$ bound when `variance ξ P ≤ 1` and `ε ≤ 1` (`C = 1270`). -/
theorem setIntegral_norm_charFun_pow_four_mul_le_of_var {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ξ : Ω → ℝ} {M ε : ℝ}
    (hM : maxDensity ξ P ≤ ENNReal.ofReal M) (hξ : MemLp ξ 2 P) (hvar : variance ξ P ≤ 1)
    (hε : 0 < ε) (hε1 : ε ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∫ t in {t : ℝ | ε ≤ |t|}, ‖charFun (P.map ξ) t‖ ^ (4 * m) ≤
      (2 * Real.pi * M / Real.sqrt m) * Real.exp (-((m : ℝ) * ε ^ 2 / (1270 * M ^ 2))) := by
  have hM_pos : 0 < M := pos_of_maxDensity_le hM
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  refine (setIntegral_norm_charFun_pow_four_mul_le hM hξ hε hm).trans ?_
  have hsqrt : Real.sqrt (variance ξ P) ≤ 1 := Real.sqrt_le_one.mpr hvar
  have hpi := Real.pi_lt_d4
  have hden : 48 * M ^ 2 * (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ^ 2 ≤ 1270 * M ^ 2 := by
    have h1 : 2 * Real.sqrt (variance ξ P) * ε + Real.pi ≤ 2 + 3.1416 := by
      nlinarith [Real.sqrt_nonneg (variance ξ P)]
    have h2 : (2 * Real.sqrt (variance ξ P) * ε + Real.pi) ^ 2 ≤ (2 + 3.1416 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    nlinarith [sq_nonneg M]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (div_le_div_of_nonneg_left (mul_nonneg hm_pos.le (sq_nonneg ε)) (by positivity) hden)))
    (by positivity)

end Proposition31

/-! ### Corollary 3.3: exterior $L^n$ characteristic-function decay with exact `C = 5200` -/

section Corollary33

/-- Maximal density bound for the unnormalized `n₀`-fold convolution power `(P.map X)^{*n₀}`. -/
theorem maxDensity_convPower_le_div_sqrt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) :
    ((P.map X).convolutionPower n₀).maxDensity ≤ ENNReal.ofReal (M / Real.sqrt n₀) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn₀)
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have := isProbabilityMeasure_normalizedSumLaw hX n₀
  have hlaw_eq : (P.map X).convolutionPower n₀ =
      (normalizedSumLaw X P n₀).map (Real.sqrt n₀ * ·) := by
    rw [normalizedSumLaw_def, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
    have hid : ((fun x : ℝ ↦ Real.sqrt n₀ * x) ∘ fun x : ℝ ↦ (Real.sqrt n₀)⁻¹ * x) = id := by
      ext x; exact mul_inv_cancel_left₀ hs0.ne' x
    rw [hid, Measure.map_id]
  have hhas : HasLaw (fun x : ℝ ↦ Real.sqrt n₀ * x) ((P.map X).convolutionPower n₀)
      (normalizedSumLaw X P n₀) := ⟨(measurable_const_mul _).aemeasurable, hlaw_eq.symm⟩
  rw [← hhas.maxDensity_eq, maxDensity_const_mul hs0.ne', abs_of_pos hs0,
    show maxDensity (fun x : ℝ ↦ x) (normalizedSumLaw X P n₀) =
      maxDensity (id : ℝ → ℝ) (normalizedSumLaw X P n₀) from rfl,
    maxDensity_eq_map_maxDensity aemeasurable_id, Measure.map_id]
  calc (ENNReal.ofReal (Real.sqrt n₀))⁻¹ * (normalizedSumLaw X P n₀).maxDensity
      ≤ (ENNReal.ofReal (Real.sqrt n₀))⁻¹ * ENNReal.ofReal M := mul_le_mul_right hM _
    _ = ENNReal.ofReal (M / Real.sqrt n₀) := by
        rw [← ENNReal.ofReal_inv_of_pos hs0, ← ENNReal.ofReal_mul (inv_nonneg.mpr hs0.le),
          div_eq_inv_mul, mul_comm]

/-- Square-integrability and variance `n₀` for `(P.map X)^{*n₀}` under unit variance of `X`. -/
theorem convPower_memLp_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : MemLp X 2 P) (hvar : variance X P = 1)
    {n₀ : ℕ} (hn₀ : 0 < n₀) :
    MemLp id 2 ((P.map X).convolutionPower n₀) ∧
      variance id ((P.map X).convolutionPower n₀) = n₀ := by
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hs0 : 0 < Real.sqrt n₀ := Real.sqrt_pos.mpr hn₀_pos
  have := (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).mpr ‹_›
  have := isProbabilityMeasure_normalizedSumLaw hX.aemeasurable n₀
  have hmem : MemLp id 2 ((P.map X).convolutionPower n₀) := by
    obtain ⟨P', Xseq, _, hindep, _, hident, hmem⟩ := canonical_iid_seq hX
    have hsum := hindep.hasLaw_finset_sum_convolutionPower
      (fun k ↦ ⟨(hident k).aemeasurable_fst, (hident k).map_eq⟩) (Finset.range n₀)
    rw [Finset.card_range] at hsum
    rw [← hsum.map_eq]
    exact (memLp_map_measure_iff aestronglyMeasurable_id hsum.aemeasurable).mpr
      (memLp_finsetSum' (Finset.range n₀) fun k _ ↦ hmem k)
  have hvar_eq : variance id ((P.map X).convolutionPower n₀) = n₀ := by
    have heq : (P.map X).convolutionPower n₀ =
        (normalizedSumLaw X P n₀).map (Real.sqrt n₀ * ·) := by
      rw [normalizedSumLaw_def, Measure.map_map (measurable_const_mul _) (measurable_const_mul _)]
      have hid : ((fun x : ℝ ↦ Real.sqrt n₀ * x) ∘ fun x : ℝ ↦ (Real.sqrt n₀)⁻¹ * x) = id := by
        ext x; exact mul_inv_cancel_left₀ hs0.ne' x
      rw [hid, Measure.map_id]
    rw [heq, variance_map aemeasurable_id (measurable_const_mul _).aemeasurable]
    change variance (fun x : ℝ ↦ Real.sqrt n₀ * x) (normalizedSumLaw X P n₀) = n₀
    rw [show (fun x : ℝ ↦ Real.sqrt n₀ * x) = Real.sqrt n₀ • id from rfl, variance_smul,
      Real.sq_sqrt hn₀_pos.le, variance_id_normalizedSumLaw hX hvar hn₀, mul_one]
  exact ⟨hmem, hvar_eq⟩

/-- Symmetrized pair mean, variance, and cosine/sine characteristic-function identity. -/
theorem prod_sub_mean_variance_and_norm_sq {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hmem : MemLp id 2 μ) (t : ℝ) :
    (∫ p : ℝ × ℝ, p.1 - p.2 ∂(μ.prod μ) = 0 ∧
      variance (fun p : ℝ × ℝ ↦ p.1 - p.2) (μ.prod μ) = 2 * variance id μ) ∧
      ‖charFun μ t‖ ^ 2 =
        1 - 2 * ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
  have hfst := hmem.comp_measurePreserving (measurePreserving_fst (μ := μ) (ν := μ))
  have hsnd := hmem.comp_measurePreserving (measurePreserving_snd (μ := μ) (ν := μ))
  have hmean : ∫ p : ℝ × ℝ, p.1 - p.2 ∂(μ.prod μ) = 0 := by
    change ∫ p : ℝ × ℝ, (id ∘ Prod.fst) p - (id ∘ Prod.snd) p ∂(μ.prod μ) = 0
    rw [integral_sub (hfst.integrable one_le_two) (hsnd.integrable one_le_two)]
    have hi1 : ∫ p : ℝ × ℝ, (id ∘ Prod.fst) p ∂(μ.prod μ) = ∫ x : ℝ, x ∂μ := by
      simpa using (integral_map measurable_fst.aemeasurable aestronglyMeasurable_id).symm.trans
        (congrArg (∫ x, x ∂·) (measurePreserving_fst (μ := μ) (ν := μ)).map_eq)
    have hi2 : ∫ p : ℝ × ℝ, (id ∘ Prod.snd) p ∂(μ.prod μ) = ∫ y : ℝ, y ∂μ := by
      simpa using (integral_map measurable_snd.aemeasurable aestronglyMeasurable_id).symm.trans
        (congrArg (∫ y, y ∂·) (measurePreserving_snd (μ := μ) (ν := μ)).map_eq)
    rw [hi1, hi2, sub_self]
  have hvar : variance (fun p : ℝ × ℝ ↦ p.1 - p.2) (μ.prod μ) = 2 * variance id μ := by
    rw [show (fun p : ℝ × ℝ ↦ p.1 - p.2) = fun p : ℝ × ℝ ↦ id p.1 + (-id) p.2 by
        ext p; simp [sub_eq_add_neg],
      variance_add_prod hmem hmem.neg, variance_neg, two_mul]
  have hprod_eq : ((‖charFun μ t‖ : ℂ) ^ 2) =
      ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
    have hconj : starRingEnd ℂ (charFun μ t) =
        ∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ := by
      rw [← charFun_neg, charFun_apply_real]; congr 1 with y; push_cast; ring_nf
    calc ((‖charFun μ t‖ : ℂ) ^ 2)
        = charFun μ t * starRingEnd ℂ (charFun μ t) := (Complex.mul_conj' (charFun μ t)).symm
      _ = (∫ x : ℝ, Complex.exp ((t * x : ℝ) * Complex.I) ∂μ) *
            (∫ y : ℝ, Complex.exp ((-(t * y) : ℝ) * Complex.I) ∂μ) := by
          rw [hconj, charFun_apply_real]; congr 2 with x; push_cast; ring_nf
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * p.1 : ℝ) * Complex.I) *
            Complex.exp ((-(t * p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := (integral_prod_mul _ _).symm
      _ = ∫ p : ℝ × ℝ, Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I) ∂(μ.prod μ) := by
          congr 1 with p; rw [← Complex.exp_add]; push_cast; ring_nf
  have hint_diff : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t * (p.1 - p.2) : ℝ) * Complex.I)) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hint_sin : Integrable (fun p : ℝ × ℝ ↦ Real.sin (t * (p.1 - p.2) / 2) ^ 2) (μ.prod μ) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; nlinarith [Real.sin_sq_le_one (t * (p.1 - p.2) / 2)])
  have hre : ‖charFun μ t‖ ^ 2 = ∫ p : ℝ × ℝ, Real.cos (t * (p.1 - p.2)) ∂(μ.prod μ) := by
    have h1 := congrArg RCLike.re hprod_eq
    rw [show RCLike.re ((‖charFun μ t‖ : ℂ) ^ 2) = ‖charFun μ t‖ ^ 2 by
        rw [← Complex.ofReal_pow]; rfl, ← integral_re hint_diff] at h1
    rw [h1]; congr 1 with p; exact Complex.exp_ofReal_mul_I_re (t * (p.1 - p.2))
  have hchar_sq : ‖charFun μ t‖ ^ 2 =
      1 - 2 * ∫ p : ℝ × ℝ, Real.sin (t * (p.1 - p.2) / 2) ^ 2 ∂(μ.prod μ) := by
    rw [hre]; simp_rw [fun p : ℝ × ℝ ↦ show Real.cos (t * (p.1 - p.2)) =
        1 - 2 * Real.sin (t * (p.1 - p.2) / 2) ^ 2 by
      conv_lhs =>
        rw [show t * (p.1 - p.2) = 2 * (t * (p.1 - p.2) / 2) by ring, Real.cos_two_mul',
          Real.cos_sq']
      ring]
    rw [integral_sub (integrable_const 1) (hint_sin.const_mul 2),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  exact ⟨⟨hmean, hvar⟩, hchar_sq⟩

end Corollary33

end Papers.arxiv_2208_09534

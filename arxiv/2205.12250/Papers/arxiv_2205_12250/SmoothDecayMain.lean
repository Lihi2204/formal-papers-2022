module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nilin Abrahamsen, Lin Lin, "Efficient
   anti-symmetrization of a neural network layer by taming the sign problem", arXiv:2205.12250
   (v1), https://arxiv.org/abs/2205.12250. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2205_12250.SmoothDecay

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# High-Pass Bound, Corollary 1, and Theorem 1 for Smooth Activations

Formalizes the squared `L^2(𝒩_n)` upper bound for high-pass single neurons (`lem:hpbound`),
Corollary 1 (`cor:smooth`), and Theorem 1 (`thm:smooththm`) establishing super-polynomial decay
of antisymmetrized smooth two-layer neural networks in Lean with standard axioms.

## Main declarations

* `rhoNormSq_antisym_highPass_gaussEnv_le`: squared `L^2(𝒩_n)` upper bound for high-pass single
  neurons (`lem:hpbound`).
* `rhoNormSq_antisym_singleNeuron_gaussEnv_finiteDecay_bound`: polynomial-decay upper bound
  `O((n / log n)^{-K/2})` (`cor:smooth`).
* `smooth_activation_superpoly_decay_typical`, `smooth_activation_superpoly_decay`: Theorem 1
  (`thm:smooththm`) for smooth activations under Xavier/He initialization with arbitrary biases.

## Source correspondence

Sections 4 (`thm:smooththm`) and 7 (`\eqref{depends_on_product}`, `\eqref{diagonalconcentration}`,
`lem:hpbound`, `cor:smooth`) of `arXiv:2205.12250v2`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2205_12250

open MeasureTheory ProbabilityTheory Filter
open scoped InnerProductSpace Matrix Topology NNReal ENNReal BigOperators

/-! ### 1. Off-Diagonal Gaussian Overlap Kernel Concentration -/
section OffDiagConcentration

private lemma overlapLine_gaussEnv_gm {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    overlapLine (gaussEnv d) w θ θ' =
      Complex.exp (-(((configNormSq w / 2) * (|θ| - |θ'|) ^ 2 : ℝ) : ℂ)) *
        overlapLine (gaussEnv d) w (Real.sqrt |θ * θ'|)
          ((if 0 ≤ θ * θ' then (1 : ℝ) else -1) * Real.sqrt |θ * θ'|) := by
  set θgm : ℝ := Real.sqrt |θ * θ'|
  set sgn : ℝ := if 0 ≤ θ * θ' then (1 : ℝ) else -1
  have hgm_sq : θgm ^ 2 = |θ * θ'| := Real.sq_sqrt (abs_nonneg _)
  have hsgn_sq : sgn ^ 2 = 1 := by
    dsimp only [sgn]; split_ifs <;> norm_num
  have hprod_eq : θgm * (sgn * θgm) = θ * θ' := by
    have h1 : θgm * (sgn * θgm) = sgn * θgm ^ 2 := by ring
    rw [h1, hgm_sq]
    dsimp only [sgn]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · push Not at h; rw [abs_of_neg h]; ring
  have hmat_eq : expInnerMatrix (θ • w) (θ' • w) = expInnerMatrix (θgm • w) ((sgn * θgm) • w) := by
    ext i j
    simp only [expInnerMatrix_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right]
    congr 1
    calc θ' * (θ * ⟪w i, w j⟫_ℝ) = (θ * θ') * ⟪w i, w j⟫_ℝ := by ring
      _ = (θgm * (sgn * θgm)) * ⟪w i, w j⟫_ℝ := by rw [hprod_eq]
      _ = sgn * θgm * (θgm * ⟪w i, w j⟫_ℝ) := by ring
  have hsum_sq :
      (θ ^ 2 + θ' ^ 2) / 2 =
        (|θ| - |θ'|) ^ 2 / 2 + (θgm ^ 2 + (sgn * θgm) ^ 2) / 2 := by
    have h1 : (θgm ^ 2 + (sgn * θgm) ^ 2) / 2 = |θ| * |θ'| := by
      have : (sgn * θgm) ^ 2 = sgn ^ 2 * θgm ^ 2 := mul_pow _ _ _
      rw [this, hsgn_sq, one_mul, hgm_sq, abs_mul]
      ring
    rw [h1, sub_sq, sq_abs, sq_abs]
    ring
  rw [overlapLine_gaussEnv_eq w θ θ', overlapLine_gaussEnv_eq w θgm (sgn * θgm), hmat_eq,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  rw [← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_add]
  congr 1
  rw [show ((θ ^ 2 + θ' ^ 2) / 2 * configNormSq w) =
      (configNormSq w / 2) * (|θ| - |θ'|) ^ 2 +
        (θgm ^ 2 + (sgn * θgm) ^ 2) / 2 * configNormSq w by
    rw [hsum_sq]; ring]
  ring

private lemma norm_overlapLine_gaussEnv_le {n d : ℕ} (w : Config n d) (θ θ' : ℝ) :
    ‖overlapLine (gaussEnv d) w θ θ'‖ ≤
      Real.exp (-(configNormSq w / 2) * (|θ| - |θ'|) ^ 2) := by
  rw [overlapLine_gaussEnv_gm w θ θ', norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  calc
    Real.exp (-((configNormSq w / 2) * (|θ| - |θ'|) ^ 2)) *
        ‖overlapLine (gaussEnv d) w (Real.sqrt |θ * θ'|)
          ((if 0 ≤ θ * θ' then (1 : ℝ) else -1) * Real.sqrt |θ * θ'|)‖
      ≤ Real.exp (-((configNormSq w / 2) * (|θ| - |θ'|) ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left (norm_overlapLine_le_one (gaussEnv d) w _ _)
            (Real.exp_nonneg _)
    _ = Real.exp (-(configNormSq w / 2) * (|θ| - |θ'|) ^ 2) := by rw [mul_one, neg_mul]

end OffDiagConcentration

/-! ### 2. High-Pass Squared Norm Bound (`lem:hpbound`) -/
section HighPassBound

private lemma integral_Ioi_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s ^ 2)) =
      Real.sqrt (Real.pi / a) / 2 := by
  have heven : (∫ s in Set.Iic (0 : ℝ), Real.exp (-a * s ^ 2)) =
      ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s ^ 2) := by
    have hpre : Neg.neg ⁻¹' Set.Iic (0 : ℝ) = Set.Ici (0 : ℝ) := by
      ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ ↦ Real.exp (-a * s ^ 2))
      (Set.Iic (0 : ℝ))
    rw [hpre] at hmp
    simpa [neg_sq, setIntegral_congr_set Ioi_ae_eq_Ici] using hmp.symm
  have hint_all : Integrable (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) := by
    simpa [neg_mul] using integrable_exp_neg_mul_sq ha
  have hsplit : (∫ s : ℝ, Real.exp (-a * s ^ 2)) =
      (∫ s in Set.Iic (0 : ℝ), Real.exp (-a * s ^ 2)) +
        ∫ s in Set.Ioi (0 : ℝ), Real.exp (-a * s ^ 2) := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_all.integrableOn hint_all.integrableOn]
  have hgauss : (∫ s : ℝ, Real.exp (-a * s ^ 2)) = Real.sqrt (Real.pi / a) := by
    simpa [neg_mul] using integral_gaussian a
  linarith

private lemma lintegral_Ioi_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) :
    (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * s ^ 2))) =
      ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) := by
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) (Set.Ioi 0) :=
    (by simpa [neg_mul] using integrable_exp_neg_mul_sq ha :
      Integrable (fun s : ℝ ↦ Real.exp (-a * s ^ 2))).integrableOn
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ Real.exp_nonneg _),
    integral_Ioi_exp_neg_mul_sq ha]

private lemma setLIntegral_preimage_emb' {e : ℝ → ℝ}
    (hmp : MeasurePreserving e volume volume) (hemb : MeasurableEmbedding e)
    (g : ℝ → ℝ≥0∞) (s : Set ℝ) (hs : MeasurableSet s) :
    ∫⁻ x in e ⁻¹' s, g (e x) = ∫⁻ x in s, g x := by
  rw [← lintegral_indicator (hemb.measurable hs), ← lintegral_indicator hs,
    ← hmp.lintegral_comp_emb hemb (s.indicator g)]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ e ⁻¹' s
  · simp [Set.indicator_of_mem hx, Set.indicator_of_mem (Set.mem_preimage.mp hx)]
  · simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem (Set.mem_preimage.not.mp hx)]

private lemma lintegral_Ioi_add_le_freqTail {f : ℝ → ℝ}
    (hf_nn : ∀ θ, 0 ≤ f θ) {t s : ℝ} (hs : 0 ≤ s)
    (hint : IntegrableOn f {θ : ℝ | t ≤ |θ|}) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    (∫⁻ θ in Set.Ioi t, ENNReal.ofReal (f (σ * (θ + s)))) ≤
      ENNReal.ofReal (∫ θ in {θ : ℝ | t ≤ |θ|}, f θ) := by
  have hofReal_int : (∫⁻ θ in {θ : ℝ | t ≤ |θ|}, ENNReal.ofReal (f θ)) =
      ENNReal.ofReal (∫ θ in {θ : ℝ | t ≤ |θ|}, f θ) :=
    (ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hf_nn)).symm
  rw [← hofReal_int]
  have hsub_pos : Set.Ioi (t + s) ⊆ {θ : ℝ | t ≤ |θ|} := fun θ hθ ↦
    le_trans (by have : t + s < θ := hθ; linarith) (le_abs_self θ)
  have hsub_neg : Set.Iio (-(t + s)) ⊆ {θ : ℝ | t ≤ |θ|} := fun θ hθ ↦
    le_trans (by have : θ < -(t + s) := hθ; linarith) (neg_le_abs θ)
  rcases hσ with rfl | rfl
  · simp only [one_mul]
    have hpre : (fun θ : ℝ ↦ θ + s) ⁻¹' Set.Ioi (t + s) = Set.Ioi t := by
      ext θ; simp
    have hmp := setLIntegral_preimage_emb' (measurePreserving_add_right volume s)
      (MeasurableEquiv.addRight s).measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal (f u)) (Set.Ioi (t + s)) measurableSet_Ioi
    rw [hpre] at hmp
    rw [hmp]
    exact lintegral_mono_set hsub_pos
  · simp only [neg_one_mul]
    let e : ℝ ≃ᵐ ℝ := (MeasurableEquiv.addRight s).trans (MeasurableEquiv.neg ℝ)
    have hmp_e : MeasurePreserving e volume volume :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).comp
        (measurePreserving_add_right volume s)
    have hpre : e ⁻¹' Set.Iio (-(t + s)) = Set.Ioi t := by
      ext θ
      simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_Ioi, e]
      change -(θ + s) < -(t + s) ↔ t < θ
      constructor <;> intro h <;> linarith
    have hmp := setLIntegral_preimage_emb' hmp_e e.measurableEmbedding
      (fun u : ℝ ↦ ENNReal.ofReal (f u)) (Set.Iio (-(t + s))) measurableSet_Iio
    rw [hpre] at hmp
    change (∫⁻ θ in Set.Ioi t, ENNReal.ofReal (f (-(θ + s)))) =
      ∫⁻ x in Set.Iio (-(t + s)), ENNReal.ofReal (f x) at hmp
    rw [hmp]
    exact lintegral_mono_set hsub_neg

private lemma lintegral_Ioi_upperTri_le {τhat : ℝ → ℂ} (hτhat : Measurable τhat)
    {t a : ℝ} (ha : 0 < a)
    (hint_sq : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t,
      if p.1 ≤ p.2 then
        ENNReal.ofReal (‖τhat (σ₁ * p.1)‖ * ‖τhat (σ₂ * p.2)‖ * Real.exp (-a * (p.1 - p.2) ^ 2))
      else 0) ≤
      ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t) := by
  let Φ : ℝ → ℝ → ℝ≥0∞ := fun θ θ' ↦
    ENNReal.ofReal (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * θ')‖ * Real.exp (-a * (θ - θ') ^ 2))
  have hΦ_meas : Measurable (Function.uncurry Φ) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ ‖τhat (σ₁ * p.1)‖ :=
      (hτhat.comp (measurable_const.mul measurable_fst)).norm
    have hm2 : Measurable fun p : ℝ × ℝ ↦ ‖τhat (σ₂ * p.2)‖ :=
      (hτhat.comp (measurable_const.mul measurable_snd)).norm
    have hm3 : Measurable fun p : ℝ × ℝ ↦ Real.exp (-a * (p.1 - p.2) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.sub continuous_snd).pow 2))).measurable
    exact ((hm1.mul hm2).mul hm3).ennreal_ofReal
  let Ψ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 ≤ p.2 then Φ p.1 p.2 else 0
  have hΨ_meas : Measurable Ψ :=
    Measurable.ite (measurableSet_le measurable_fst measurable_snd) hΦ_meas measurable_const
  have hprod1 : (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Ψ p) =
      ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, Ψ (θ, θ') := by
    rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact lintegral_prod Ψ hΨ_meas.aemeasurable
  have hshift_inner : ∀ θ ∈ Set.Ioi t,
      (∫⁻ θ' in Set.Ioi t, Ψ (θ, θ')) = ∫⁻ s in Set.Ioi (0 : ℝ), Φ θ (θ + s) := by
    intro θ hθ
    have htθ : t < θ := Set.mem_Ioi.mp hθ
    have hIci : (∫⁻ θ' in Set.Ioi t, Ψ (θ, θ')) = ∫⁻ θ' in Set.Ici θ, Φ θ θ' := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ici]
      refine lintegral_congr fun θ' ↦ ?_
      by_cases h1 : t < θ' <;> by_cases h2 : θ ≤ θ' <;> simp [Ψ, h1, h2]
      linarith
    have hpre : (fun s : ℝ ↦ θ + s) ⁻¹' Set.Ici θ = Set.Ici (0 : ℝ) := by
      ext s; simp
    have hmp := setLIntegral_preimage_emb' (measurePreserving_add_left volume θ)
      (MeasurableEquiv.addLeft θ).measurableEmbedding (fun θ' : ℝ ↦ Φ θ θ')
      (Set.Ici θ) measurableSet_Ici
    rw [hpre] at hmp
    rw [hIci, ← hmp, Measure.restrict_congr_set Ioi_ae_eq_Ici]
  have hΦ_shift_meas : Measurable fun p : ℝ × ℝ ↦ Φ p.1 (p.1 + p.2) :=
    hΦ_meas.comp (measurable_fst.prodMk (measurable_fst.add measurable_snd))
  have hswap : (∫⁻ θ in Set.Ioi t, ∫⁻ s in Set.Ioi (0 : ℝ), Φ θ (θ + s)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioi t, Φ θ (θ + s) := by
    let Θ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ Φ p.1 (p.1 + p.2)
    have hΘ_meas : Measurable Θ := hΦ_shift_meas
    rw [← lintegral_prod Θ hΘ_meas.aemeasurable, lintegral_prod_symm Θ hΘ_meas.aemeasurable]
  have hinner_s : ∀ s ∈ Set.Ioi (0 : ℝ),
      (∫⁻ θ in Set.Ioi t, Φ θ (θ + s)) ≤
        ENNReal.ofReal (Real.exp (-a * s ^ 2)) * ENNReal.ofReal (freqTail τhat t) := by
    intro s hs
    have hs_pos : 0 < s := Set.mem_Ioi.mp hs
    have hfactor : ∀ θ : ℝ, Φ θ (θ + s) =
        ENNReal.ofReal (Real.exp (-a * s ^ 2)) *
          ENNReal.ofReal (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * (θ + s))‖) := fun θ ↦ by
      dsimp only [Φ]
      have hsq : (θ - (θ + s)) ^ 2 = s ^ 2 := by ring
      rw [hsq, mul_comm (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * (θ + s))‖) _,
        ENNReal.ofReal_mul (Real.exp_nonneg _)]
    have hm_inner : Measurable fun θ : ℝ ↦
        ENNReal.ofReal (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * (θ + s))‖) :=
      (((hτhat.comp (measurable_const_mul σ₁)).norm).mul
        ((hτhat.comp (measurable_const.mul (measurable_id.add_const s))).norm)).ennreal_ofReal
    have hm_sq1 : Measurable fun θ : ℝ ↦ ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₁ * θ)‖ ^ 2) :=
      (measurable_const.mul
        ((hτhat.comp (measurable_const_mul σ₁)).norm.pow_const 2)).ennreal_ofReal
    have hpt_amgm : ∀ θ : ℝ,
        ENNReal.ofReal (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * (θ + s))‖) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₁ * θ)‖ ^ 2) +
            ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₂ * (θ + s))‖ ^ 2) := fun θ ↦ by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 := two_mul_le_add_sq ‖τhat (σ₁ * θ)‖ ‖τhat (σ₂ * (θ + s))‖
      linarith
    have hb1 : (∫⁻ θ in Set.Ioi t, ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₁ * θ)‖ ^ 2)) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (freqTail τhat t) := by
      have hm1 : Measurable fun θ : ℝ ↦ ENNReal.ofReal (‖τhat (σ₁ * θ)‖ ^ 2) :=
        ((hτhat.comp (measurable_const_mul σ₁)).norm.pow_const 2).ennreal_ofReal
      simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
      rw [lintegral_const_mul _ hm1]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simpa [add_zero, freqTail_def] using
        lintegral_Ioi_add_le_freqTail (fun θ ↦ sq_nonneg ‖τhat θ‖) le_rfl hint_sq hσ₁
    have hb2 : (∫⁻ θ in Set.Ioi t, ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₂ * (θ + s))‖ ^ 2)) ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (freqTail τhat t) := by
      have hm2 : Measurable fun θ : ℝ ↦ ENNReal.ofReal (‖τhat (σ₂ * (θ + s))‖ ^ 2) :=
        ((hτhat.comp
          (measurable_const.mul (measurable_id.add_const s))).norm.pow_const 2).ennreal_ofReal
      simp_rw [ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 1 / 2)]
      rw [lintegral_const_mul _ hm2]
      refine mul_le_mul_of_nonneg_left ?_ zero_le
      simpa [freqTail_def] using
        lintegral_Ioi_add_le_freqTail (fun θ ↦ sq_nonneg ‖τhat θ‖) hs_pos.le hint_sq hσ₂
    simp_rw [hfactor]
    rw [lintegral_const_mul _ hm_inner]
    refine mul_le_mul_of_nonneg_left ?_ zero_le
    calc
      (∫⁻ θ in Set.Ioi t, ENNReal.ofReal (‖τhat (σ₁ * θ)‖ * ‖τhat (σ₂ * (θ + s))‖))
        ≤ ∫⁻ θ in Set.Ioi t,
            (ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₁ * θ)‖ ^ 2) +
              ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₂ * (θ + s))‖ ^ 2)) :=
          lintegral_mono hpt_amgm
      _ = (∫⁻ θ in Set.Ioi t, ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₁ * θ)‖ ^ 2)) +
            ∫⁻ θ in Set.Ioi t, ENNReal.ofReal ((1 / 2 : ℝ) * ‖τhat (σ₂ * (θ + s))‖ ^ 2) :=
          lintegral_add_left hm_sq1 _
      _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (freqTail τhat t) +
            ENNReal.ofReal (1 / 2) * ENNReal.ofReal (freqTail τhat t) :=
          add_le_add hb1 hb2
      _ = (ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2)) * ENNReal.ofReal (freqTail τhat t) :=
          (add_mul _ _ _).symm
      _ = ENNReal.ofReal (freqTail τhat t) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          norm_num
  have hm_exp : Measurable fun s : ℝ ↦ ENNReal.ofReal (Real.exp (-a * s ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul (continuous_pow 2))).measurable.ennreal_ofReal
  calc
    (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Ψ p)
      = ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, Ψ (θ, θ') := hprod1
    _ = ∫⁻ θ in Set.Ioi t, ∫⁻ s in Set.Ioi (0 : ℝ), Φ θ (θ + s) :=
        setLIntegral_congr_fun measurableSet_Ioi hshift_inner
    _ = ∫⁻ s in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioi t, Φ θ (θ + s) := hswap
    _ ≤ ∫⁻ s in Set.Ioi (0 : ℝ),
          ENNReal.ofReal (Real.exp (-a * s ^ 2)) * ENNReal.ofReal (freqTail τhat t) :=
        setLIntegral_mono' measurableSet_Ioi hinner_s
    _ = (∫⁻ s in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-a * s ^ 2))) *
          ENNReal.ofReal (freqTail τhat t) :=
        lintegral_mul_const _ hm_exp
    _ = ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t) := by
        rw [lintegral_Ioi_exp_neg_mul_sq ha]

private lemma lintegral_Ioi_prod_quadrant_le {τhat : ℝ → ℂ} (hτhat : Measurable τhat)
    {t a : ℝ} (ha : 0 < a)
    (hint_sq : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    {σ₁ σ₂ : ℝ} (hσ₁ : σ₁ = 1 ∨ σ₁ = -1) (hσ₂ : σ₂ = 1 ∨ σ₂ = -1) :
    (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t,
      ENNReal.ofReal (‖τhat (σ₁ * p.1)‖ * ‖τhat (σ₂ * p.2)‖ *
        Real.exp (-a * (p.1 - p.2) ^ 2))) ≤
      2 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t)) := by
  let Φ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
    ENNReal.ofReal (‖τhat (σ₁ * p.1)‖ * ‖τhat (σ₂ * p.2)‖ * Real.exp (-a * (p.1 - p.2) ^ 2))
  let Φ₁ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.1 ≤ p.2 then Φ p else 0
  let Φ₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if p.2 ≤ p.1 then Φ p else 0
  have hΦ₁_meas : Measurable Φ₁ := by
    refine Measurable.ite (measurableSet_le measurable_fst measurable_snd) ?_ measurable_const
    exact (((hτhat.comp (measurable_const.mul measurable_fst)).norm.mul
      (hτhat.comp (measurable_const.mul measurable_snd)).norm).mul
      (Real.continuous_exp.comp (continuous_const.mul
        ((continuous_fst.sub continuous_snd).pow 2))).measurable).ennreal_ofReal
  have hsplit : (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ p) ≤
      (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₁ p) +
        ∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₂ p := by
    calc
      (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ p)
        ≤ ∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, (Φ₁ p + Φ₂ p) :=
          lintegral_mono fun p ↦ by
            rcases le_total p.1 p.2 with h | h <;> simp [Φ₁, Φ₂, h]
      _ = (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₁ p) +
            ∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₂ p :=
          lintegral_add_left hΦ₁_meas _
  have hswap_Φ₂ : (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₂ p) =
      ∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t,
        if p.1 ≤ p.2 then
          ENNReal.ofReal (‖τhat (σ₂ * p.1)‖ * ‖τhat (σ₁ * p.2)‖ * Real.exp (-a * (p.1 - p.2) ^ 2))
        else 0 := by
    let Ψ₂ : ℝ × ℝ → ℝ≥0∞ := fun p ↦
      if p.1 ≤ p.2 then
        ENNReal.ofReal (‖τhat (σ₂ * p.1)‖ * ‖τhat (σ₁ * p.2)‖ * Real.exp (-a * (p.1 - p.2) ^ 2))
      else 0
    have hΦ₂_eq : Φ₂ = fun p : ℝ × ℝ ↦ Ψ₂ (p.2, p.1) := by
      ext p
      dsimp only [Φ₂, Ψ₂, Φ]
      split_ifs <;> simp [mul_comm, sub_sq]
      congr 2
      ring
    have hswap := Measure.measurePreserving_swap
      (μ := (volume : Measure ℝ).restrict (Set.Ioi t))
      (ν := (volume : Measure ℝ).restrict (Set.Ioi t))
    rw [hΦ₂_eq, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    exact hswap.lintegral_comp_emb MeasurableEquiv.prodComm.measurableEmbedding Ψ₂
  calc
    (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ p)
      ≤ (∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₁ p) +
          ∫⁻ p : ℝ × ℝ in Set.Ioi t ×ˢ Set.Ioi t, Φ₂ p := hsplit
    _ ≤ ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t) +
          ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t) := by
        refine add_le_add (lintegral_Ioi_upperTri_le hτhat ha hint_sq hσ₁ hσ₂) ?_
        rw [hswap_Φ₂]
        exact lintegral_Ioi_upperTri_le hτhat ha hint_sq hσ₂ hσ₁
    _ = 2 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t)) :=
        (two_mul _).symm

private lemma lintegral_abs_gt_split {h : ℝ → ℝ≥0∞} (_hm : Measurable h) {t : ℝ} (ht : 0 ≤ t) :
    (∫⁻ θ in {θ : ℝ | t < |θ|}, h θ) =
      (∫⁻ θ in Set.Ioi t, h (1 * θ)) + ∫⁻ θ in Set.Ioi t, h (-1 * θ) := by
  have hset : {θ : ℝ | t < |θ|} = Set.Ioi t ∪ Set.Iio (-t) := by
    ext θ; simp [lt_abs, lt_neg]
  have hdisj : Disjoint (Set.Ioi t) (Set.Iio (-t)) :=
    Set.disjoint_left.mpr fun θ h1 h2 ↦ by
      have : t < θ := h1
      have : θ < -t := h2
      linarith
  have hneg : (∫⁻ θ in Set.Iio (-t), h θ) = ∫⁻ θ in Set.Ioi t, h (-1 * θ) := by
    have hpre : Neg.neg ⁻¹' Set.Iio (-t) = Set.Ioi t := by ext θ; simp
    have hmp := setLIntegral_preimage_emb' (Measure.measurePreserving_neg (volume : Measure ℝ))
      (MeasurableEquiv.neg ℝ).measurableEmbedding h (Set.Iio (-t)) measurableSet_Iio
    rw [hpre] at hmp
    simpa [neg_one_mul] using hmp.symm
  rw [hset, lintegral_union measurableSet_Iio hdisj, hneg]
  simp [one_mul]

/-- Squared `L^2(𝒩_n)` upper bound for high-pass single neurons (`lem:hpbound`):
`‖𝒜((HP_t τ)_{w,b})‖_𝒩^2 ≤ (4 / (√(2π) ‖w‖)) Tail_{τ̂}(t)`. -/
theorem rhoNormSq_antisym_highPass_gaussEnv_le {n d : ℕ}
    {τhat : ℝ → ℂ} (hτhat : Measurable τhat) {t : ℝ} (ht : 0 < t)
    (hint : IntegrableOn τhat {θ : ℝ | t < |θ|})
    (hint_sq : IntegrableOn (fun θ : ℝ ↦ ‖τhat θ‖ ^ 2) {θ : ℝ | t ≤ |θ|})
    {w : Config n d} (hw : 0 < configNormSq w) (b : ℝ) :
    rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b)) ≤
      4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) * freqTail τhat t := by
  let S : Set ℝ := {θ : ℝ | t < |θ|}
  have hS : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
  let a : ℝ := configNormSq w / 2
  have ha : 0 < a := by positivity
  let F : ℝ → ℝ → ℝ := fun θ θ' ↦
    ‖τhat θ‖ * ‖τhat θ'‖ * Real.exp (-a * (|θ| - |θ'|) ^ 2)
  have hF_meas : Measurable (Function.uncurry F) := by
    have hm1 : Measurable fun p : ℝ × ℝ ↦ ‖τhat p.1‖ :=
      (hτhat.comp measurable_fst).norm
    have hm2 : Measurable fun p : ℝ × ℝ ↦ ‖τhat p.2‖ :=
      (hτhat.comp measurable_snd).norm
    have hm3 : Measurable fun p : ℝ × ℝ ↦ Real.exp (-a * (|p.1| - |p.2|) ^ 2) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (((continuous_abs.comp continuous_fst).sub
          (continuous_abs.comp continuous_snd)).pow 2))).measurable
    exact (hm1.mul hm2).mul hm3
  have hF_int : IntegrableOn (Function.uncurry F) (S ×ˢ S) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine (hint.norm.mul_prod hint.norm).mono' hF_meas.aestronglyMeasurable
      (ae_of_all _ fun p ↦ ?_)
    have hnn : 0 ≤ F p.1 p.2 := mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (Real.exp_nonneg _)
    dsimp only [Function.uncurry] at *
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    refine mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _)) ?_
    exact Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (sq_nonneg _))
  have hK_cont : Continuous (fun p : ℝ × ℝ ↦ overlapLine (gaussEnv d) w p.1 p.2) :=
    continuous_overlapKernel_smul (gaussEnv d) w w
  have hL_int : IntegrableOn (fun p : ℝ × ℝ ↦
      ‖starRingEnd ℂ (shiftedHat τhat b p.1) * shiftedHat τhat b p.2 *
        overlapLine (gaussEnv d) w p.1 p.2‖) (S ×ˢ S) := by
    rw [IntegrableOn, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
    refine (hint.norm.mul_prod hint.norm).mono' ?_ (ae_of_all _ fun p ↦ ?_)
    · have hm_e : Continuous (fun p : ℝ × ℝ ↦
          starRingEnd ℂ (Complex.exp (Complex.I * (p.1 : ℂ) * (b : ℂ))) *
            Complex.exp (Complex.I * (p.2 : ℂ) * (b : ℂ))) := by fun_prop
      have hm_τ : AEStronglyMeasurable
          (fun p : ℝ × ℝ ↦ starRingEnd ℂ (τhat p.1) * τhat p.2)
          ((volume.restrict S).prod (volume.restrict S)) :=
        (hint.aestronglyMeasurable.comp_quasiMeasurePreserving
          Measure.quasiMeasurePreserving_fst).star.mul
          (hint.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd)
      exact ((hm_τ.mul (hm_e.aestronglyMeasurable.mul
        hK_cont.aestronglyMeasurable)).norm).congr (ae_of_all _ fun p ↦
          congrArg norm (by simp only [Pi.mul_apply, shiftedHat_def, map_mul]; ring))
    · simp only [norm_norm, norm_mul, Complex.norm_conj, norm_shiftedHat]
      exact mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (norm_overlapLine_le_one (gaussEnv d) w p.1 p.2)
  have hinner := rhoInner_antisym_singleNeuron_highPass (gaussEnv d) hint hint w w b b
  rw [rhoInner_self_eq_ofReal_rhoNormSq] at hinner
  have hnorm_le : rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b)) ≤
      (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ in S ×ˢ S, F p.1 p.2 := by
    have hre := congrArg Complex.re hinner
    rw [Complex.ofReal_re] at hre
    rw [hre]
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.pi)), one_div]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (norm_integral_le_integral_norm _).trans ?_
    refine setIntegral_mono_on hL_int hF_int (hS.prod hS) fun p _ ↦ ?_
    simp only [norm_mul, Complex.norm_conj, norm_shiftedHat]
    exact mul_le_mul_of_nonneg_left (norm_overlapLine_gaussEnv_le w p.1 p.2)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h4quad : (∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (F p.1 p.2)) ≤
      8 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t)) := by
    have hprod : (∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (F p.1 p.2)) =
        ∫⁻ θ in S, ∫⁻ θ' in S, ENNReal.ofReal (F θ θ') := by
      rw [Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict]
      exact lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F p.1 p.2))
        hF_meas.ennreal_ofReal.aemeasurable
    have hquad_fn : ∀ (σ₁ σ₂ : ℝ), σ₁ = 1 ∨ σ₁ = -1 → σ₂ = 1 ∨ σ₂ = -1 →
        (∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (σ₂ * θ'))) ≤
          2 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) *
            ENNReal.ofReal (freqTail τhat t)) := by
      intro σ₁ σ₂ hσ₁ hσ₂
      have hm_q : Measurable fun p : ℝ × ℝ ↦ ENNReal.ofReal (F (σ₁ * p.1) (σ₂ * p.2)) :=
        (hF_meas.comp ((measurable_const_mul σ₁).prodMap (measurable_const_mul σ₂))).ennreal_ofReal
      rw [← lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F (σ₁ * p.1) (σ₂ * p.2)))
        hm_q.aemeasurable, Measure.prod_restrict, ← Measure.volume_eq_prod ℝ ℝ]
      have habs_eq : Set.EqOn
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (F (σ₁ * p.1) (σ₂ * p.2)))
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (‖τhat (σ₁ * p.1)‖ * ‖τhat (σ₂ * p.2)‖ *
            Real.exp (-a * (p.1 - p.2) ^ 2)))
          (Set.Ioi t ×ˢ Set.Ioi t) := by
        intro p hp
        have hp1 : 0 < p.1 := ht.trans (Set.mem_Ioi.mp hp.1)
        have hp2 : 0 < p.2 := ht.trans (Set.mem_Ioi.mp hp.2)
        have h1 : |σ₁ * p.1| = p.1 := by
          rcases hσ₁ with rfl | rfl <;> simp [abs_of_pos hp1]
        have h2 : |σ₂ * p.2| = p.2 := by
          rcases hσ₂ with rfl | rfl <;> simp [abs_of_pos hp2]
        dsimp only [F]
        rw [h1, h2]
      rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) habs_eq]
      exact lintegral_Ioi_prod_quadrant_le hτhat ha hint_sq hσ₁ hσ₂
    have houter : (∫⁻ θ in S, ∫⁻ θ' in S, ENNReal.ofReal (F θ θ')) =
        (∫⁻ θ in Set.Ioi t, ∫⁻ θ' in S, ENNReal.ofReal (F (1 * θ) θ')) +
          ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in S, ENNReal.ofReal (F (-1 * θ) θ') :=
      lintegral_abs_gt_split (Measurable.lintegral_prod_right' hF_meas.ennreal_ofReal) ht.le
    have hinner_split : ∀ σ₁ : ℝ,
        (∫⁻ θ in Set.Ioi t, ∫⁻ θ' in S, ENNReal.ofReal (F (σ₁ * θ) θ')) =
          (∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (1 * θ'))) +
            ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (-1 * θ')) := by
      intro σ₁
      have hm1 : Measurable fun θ : ℝ ↦
          ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (1 * θ')) :=
        Measurable.lintegral_prod_right'
          (hF_meas.comp ((measurable_const_mul σ₁).prodMap (measurable_const_mul 1))).ennreal_ofReal
      have hpt : ∀ θ : ℝ,
          (∫⁻ θ' in S, ENNReal.ofReal (F (σ₁ * θ) θ')) =
            (∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (1 * θ'))) +
              ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (σ₁ * θ) (-1 * θ')) := fun θ ↦
        lintegral_abs_gt_split
          (hF_meas.ennreal_ofReal.comp
            ((measurable_const : Measurable fun _ : ℝ ↦ σ₁ * θ).prodMk measurable_id))
          ht.le
      simp_rw [hpt]
      exact lintegral_add_left hm1 _
    let B : ℝ≥0∞ :=
      2 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t))
    calc
      (∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (F p.1 p.2))
        = ∫⁻ θ in S, ∫⁻ θ' in S, ENNReal.ofReal (F θ θ') := hprod
      _ = ((∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (1 * θ) (1 * θ'))) +
            ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (1 * θ) (-1 * θ'))) +
          ((∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (-1 * θ) (1 * θ'))) +
            ∫⁻ θ in Set.Ioi t, ∫⁻ θ' in Set.Ioi t, ENNReal.ofReal (F (-1 * θ) (-1 * θ'))) := by
          rw [houter, hinner_split 1, hinner_split (-1)]
      _ ≤ (B + B) + (B + B) :=
          add_le_add
            (add_le_add (hquad_fn 1 1 (Or.inl rfl) (Or.inl rfl))
              (hquad_fn 1 (-1) (Or.inl rfl) (Or.inr rfl)))
            (add_le_add (hquad_fn (-1) 1 (Or.inr rfl) (Or.inl rfl))
              (hquad_fn (-1) (-1) (Or.inr rfl) (Or.inr rfl)))
      _ = 8 * (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) *
            ENNReal.ofReal (freqTail τhat t)) := by
          dsimp only [B]
          ring
  have hF_nn : ∀ p : ℝ × ℝ, 0 ≤ F p.1 p.2 := fun p ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  have hint_eq : (∫ p : ℝ × ℝ in S ×ˢ S, F p.1 p.2) =
      (∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (F p.1 p.2)).toReal := by
    change (∫ p : ℝ × ℝ in S ×ˢ S, Function.uncurry F p) =
      (∫⁻ p : ℝ × ℝ in S ×ˢ S, ENNReal.ofReal (Function.uncurry F p)).toReal
    rw [← ofReal_integral_eq_lintegral_ofReal hF_int (ae_of_all _ hF_nn), ENNReal.toReal_ofReal]
    exact setIntegral_nonneg (hS.prod hS) fun p _ ↦ hF_nn p
  have hfin : (8 : ℝ≥0∞) *
      (ENNReal.ofReal (Real.sqrt (Real.pi / a) / 2) * ENNReal.ofReal (freqTail τhat t)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
  have hint_le_real : (∫ p : ℝ × ℝ in S ×ˢ S, F p.1 p.2) ≤
      8 * (Real.sqrt (Real.pi / a) / 2 * freqTail τhat t) := by
    rw [hint_eq]
    refine (ENNReal.toReal_le_toReal
      (ne_top_of_le_ne_top hfin h4quad) hfin).mpr h4quad |>.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (freqTail_nonneg τhat t)]
  have hsqrt_div : Real.sqrt (Real.pi / a) =
      Real.sqrt (2 * Real.pi) / Real.sqrt (configNormSq w) := by
    dsimp only [a]
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity)]
  have h2pi_sq : Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi) = 2 * Real.pi :=
    Real.mul_self_sqrt (by positivity)
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hw_ne : Real.sqrt (configNormSq w) ≠ 0 := (Real.sqrt_pos.mpr hw).ne'
  have hinv : (2 * Real.pi)⁻¹ =
      (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ := by
    rw [← mul_inv, h2pi_sq]
  calc
    rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b))
      ≤ (2 * Real.pi)⁻¹ * ∫ p : ℝ × ℝ in S ×ˢ S, F p.1 p.2 := hnorm_le
    _ ≤ (2 * Real.pi)⁻¹ * (8 * (Real.sqrt (Real.pi / a) / 2 * freqTail τhat t)) :=
        mul_le_mul_of_nonneg_left hint_le_real (by positivity)
    _ = 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) * freqTail τhat t := by
        rw [hsqrt_div, hinv]
        field_simp [hpi_ne, hw_ne]
        ring

end HighPassBound

/-! ### 3. Corollary 1 (`cor:smooth`) and Theorem 1 (`thm:smooththm`) -/
section SmoothMainResults

private lemma exp_neg_rpow_le_rpow_neg {d : ℕ} {c K : ℝ} (hc : 0 < c) (hK : 0 ≤ K) :
    ∃ C_exp > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤
        C_exp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
  let a : ℝ := c * Real.log 2
  have ha : 0 < a := mul_pos hc (Real.log_pos one_lt_two)
  let k : ℕ := Nat.ceil (K / 2) + 1
  let C_exp : ℝ := (Nat.factorial k : ℝ) / a ^ k
  refine ⟨C_exp, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 3] with n hn3
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hratio_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
  have hratio_le : (n : ℝ) / Real.log (n : ℝ) ≤ (n : ℝ) := div_le_self hn_pos.le hlog_ge1
  have hrpow_le_nk : ((n : ℝ) / Real.log (n : ℝ)) ^ (K / 2) ≤ (n : ℝ) ^ k := by
    calc ((n : ℝ) / Real.log (n : ℝ)) ^ (K / 2)
        ≤ (n : ℝ) ^ (K / 2) := Real.rpow_le_rpow hratio_pos.le hratio_le (by positivity)
      _ ≤ (n : ℝ) ^ (k : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          have hceil : K / 2 ≤ (Nat.ceil (K / 2) : ℝ) := Nat.le_ceil (K / 2)
          have hk_cast : (k : ℝ) = (Nat.ceil (K / 2) : ℝ) + 1 := by simp [k]
          linarith
      _ = (n : ℝ) ^ k := Real.rpow_natCast (n : ℝ) k
  have hfact_bound : (n : ℝ) ^ k * Real.exp (-(a * (n : ℝ))) ≤ C_exp := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg ha.le hn_pos.le) (k + 1)
    have hterm : (a * (n : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp (a * (n : ℝ)) :=
      (Finset.single_le_sum (f := fun i ↦ (a * (n : ℝ)) ^ i / (Nat.factorial i : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans hsum
    rw [mul_pow] at hterm
    have h1 : (n : ℝ) ^ k ≤ C_exp * Real.exp (a * (n : ℝ)) := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos k))] at hterm
      have hmul : (n : ℝ) ^ k * a ^ k ≤ Real.exp (a * (n : ℝ)) * (Nat.factorial k : ℝ) := by
        linarith
      dsimp only [C_exp]
      rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ha k)]
      linarith
    calc (n : ℝ) ^ k * Real.exp (-(a * (n : ℝ)))
        ≤ (C_exp * Real.exp (a * (n : ℝ))) * Real.exp (-(a * (n : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)
      _ = C_exp := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
  have hexp_mon : (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤
      Real.exp (-(a * (n : ℝ))) := by
    have h1 : (n : ℝ) ≤ (n : ℝ) ^ (1 + 1 / (d : ℝ)) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + 1 / (d : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le hn_ge1
              (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 1 / (d : ℝ)))
    have h2 : (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤ (2 : ℝ) ^ (-(c * (n : ℝ))) :=
      Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg (mul_le_mul_of_nonneg_left h1 hc.le))
    have h3 : (2 : ℝ) ^ (-(c * (n : ℝ))) = Real.exp (-(a * (n : ℝ))) := by
      rw [Real.rpow_def_of_pos zero_lt_two]
      congr 1
      dsimp only [a]
      ring
    exact h2.trans_eq h3
  have hprod_le :
      ((n : ℝ) / Real.log (n : ℝ)) ^ (K / 2) *
        (2 : ℝ) ^ (-(c * (n : ℝ) ^ (1 + 1 / (d : ℝ)))) ≤ C_exp :=
    (mul_le_mul hrpow_le_nk hexp_mon (by positivity) (by positivity)).trans hfact_bound
  have hrpow_neg :
      ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) =
        (((n : ℝ) / Real.log (n : ℝ)) ^ (K / 2))⁻¹ := by
    rw [show -K / 2 = -(K / 2) by ring, Real.rpow_neg hratio_pos.le]
  rw [hrpow_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hratio_pos _)]
  linarith

/-- Corollary 1 (`cor:smooth`, finite tail decay `K ≥ 0`): if `τ̂` has upper tail decay
`Tail_{τ̂}(t) = O(t^{-K})`, then for all typical weights `w` and arbitrary biases `b : ℝ`,
`‖𝒜(τ_{w,b})‖_𝒩^2 = O((n / log n)^{-K/2})`. -/
theorem rhoNormSq_antisym_singleNeuron_gaussEnv_finiteDecay_bound {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) {K : ℝ} (hK : 0 ≤ K)
    (htail : HasUpperTailDecay τhat K) {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde) :
    ∃ C_cor > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ (w : Config n d) (b : ℝ), IsTypicalSingleWeight C ctilde w →
        rhoNormSq (gaussEnv d) (antisym (singleNeuron τ w b)) ≤
          C_cor * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
  rcases (hasFourierInversionDeg_def τ τhat deg).mp hfi with ⟨_, hτhat, hint_abs, _⟩
  rcases (hasUpperTailDecay_def τhat K).mp htail with ⟨hint_sq, C_tail, hC_tail, t₀, _, htail_bd⟩
  obtain ⟨c_exp, hc_exp, c_t, hc_t, C_lp, hC_lp, hlp_ev⟩ :=
    exists_lowPass_exp_decay_typical hd hfi horig hC hct
  obtain ⟨C_exp, hC_exp, hexp_ev⟩ := exp_neg_rpow_le_rpow_neg (d := d) hc_exp hK
  let C_hp : ℝ := 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) * C_tail * c_t ^ (-K)
  let C_cor : ℝ := 2 * C_lp * C_exp + 2 * C_hp
  have hC_hp : 0 < C_hp := by positivity
  have ht_ev : ∀ᶠ n : ℕ in atTop, max 1 t₀ ≤ c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
    have htend_lb : Tendsto (fun n : ℕ ↦ c_t * ((n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2))
        atTop atTop :=
      (((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / 4)).comp
        tendsto_natCast_atTop_atTop).atTop_div_const
          (by positivity : (0 : ℝ) < Real.sqrt 2)).const_mul_atTop hc_t
    filter_upwards [htend_lb.eventually_ge_atTop (max 1 t₀), eventually_gt_atTop 1] with n hn_lb hn1
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have hsq := Real.log_sqrt hn_pos.le
      have hsub := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hn_pos)
      linarith
    have hdiv_ge : Real.sqrt (n : ℝ) / 2 ≤ (n : ℝ) / Real.log (n : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num) hlog_pos]
      calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
          ≤ Real.sqrt (n : ℝ) * (2 * Real.sqrt (n : ℝ)) := by gcongr
        _ = (n : ℝ) * 2 := by
            rw [mul_left_comm, Real.mul_self_sqrt hn_pos.le]
            ring
    have hsqrt_ge : (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2 ≤
        Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := by
      calc (n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt 2
          = Real.sqrt (Real.sqrt (n : ℝ) / 2) := by
              rw [Real.sqrt_div (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
                Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
              norm_num
        _ ≤ Real.sqrt ((n : ℝ) / Real.log (n : ℝ)) := Real.sqrt_le_sqrt hdiv_ge
    exact hn_lb.trans (mul_le_mul_of_nonneg_left hsqrt_ge hc_t.le)
  refine ⟨C_cor, by positivity, ?_⟩
  filter_upwards [hlp_ev, hexp_ev, ht_ev, eventually_gt_atTop 1] with n hlp_n hexp_n ht_n hn1
  intro w b hw_typ
  obtain ⟨ht_lb, hlp_bd⟩ := hlp_n w b hw_typ
  set t : ℝ := (2 * Real.sqrt (d : ℝ) * configSupNorm w)⁻¹
  have ht_ge_max : max 1 t₀ ≤ t := ht_n.trans ht_lb
  have ht_pos : 0 < t := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_left 1 t₀)) ht_ge_max
  have ht_ge_t₀ : t₀ ≤ t := le_trans (le_max_right 1 t₀) ht_ge_max
  have hw_sq_ge : ctilde / 2 ≤ configNormSq w := hw_typ.1
  have hw_sq_pos : 0 < configNormSq w := lt_of_lt_of_le (by positivity) hw_sq_ge
  have hhp_bd : rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b)) ≤
      C_hp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
    have h1 := rhoNormSq_antisym_highPass_gaussEnv_le hτhat ht_pos (hint_abs t ht_pos)
      (hint_sq t ht_pos) hw_sq_pos b
    have hw_sqrt : Real.sqrt (ctilde / 2) ≤ Real.sqrt (configNormSq w) := Real.sqrt_le_sqrt hw_sq_ge
    have hpref : 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) ≤
        4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) := by
      gcongr
    have hn_pos : (0 : ℝ) < n := by positivity
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hratio_pos : 0 < (n : ℝ) / Real.log (n : ℝ) := div_pos hn_pos hlog_pos
    have htail_t : freqTail τhat t ≤
        C_tail * c_t ^ (-K) * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
      have ht_rpow : t ^ (-K) ≤ (c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) ^ (-K) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) ht_lb (neg_nonpos.mpr hK)
      have hsplit_rpow : (c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) ^ (-K) =
          c_t ^ (-K) * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
        rw [Real.mul_rpow hc_t.le (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
          ← Real.rpow_mul hratio_pos.le]
        congr 2
        ring
      calc freqTail τhat t ≤ C_tail * t ^ (-K) := htail_bd t ht_ge_t₀
        _ ≤ C_tail * (c_t * Real.sqrt ((n : ℝ) / Real.log (n : ℝ))) ^ (-K) :=
            mul_le_mul_of_nonneg_left ht_rpow hC_tail.le
        _ = C_tail * c_t ^ (-K) * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
            rw [hsplit_rpow, mul_assoc]
    calc rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b))
        ≤ 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (configNormSq w)) * freqTail τhat t := h1
      _ ≤ 4 / (Real.sqrt (2 * Real.pi) * Real.sqrt (ctilde / 2)) *
            (C_tail * c_t ^ (-K) * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)) :=
          mul_le_mul hpref htail_t (freqTail_nonneg τhat t) (by positivity)
      _ = C_hp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
          dsimp only [C_hp]
          ring
  have hmem_hp :
      MemLp (antisym (singleNeuron (highPass τhat t) w b)) 2 (prodMeasure (gaussEnv d)) := by
    have h_eq : singleNeuron (highPass τhat t) w b =
        singleNeuron (highPassOn τhat {θ : ℝ | t < |θ|}) w b := by
      ext x; simp only [singleNeuron_apply, highPass_eq_highPassOn]
    rw [h_eq]
    exact memLp_two_antisym (gaussEnv d)
      (memLp_singleNeuron_highPassOn (gaussEnv d) (hint_abs t ht_pos) w b)
  have hmem_tot : MemLp (antisym (singleNeuron τ w b)) 2 (prodMeasure (gaussEnv d)) :=
    memLp_two_antisym (gaussEnv d)
      (memLp_singleNeuron_of_hasFourierInversion_gaussEnv
        ((hasFourierInversion_iff_exists_deg τ τhat).mpr ⟨deg, hfi⟩) w b)
  have hmem_lp :
      MemLp (antisym (singleNeuron (lowPass τ τhat t) w b)) 2 (prodMeasure (gaussEnv d)) := by
    have heq : antisym (singleNeuron (lowPass τ τhat t) w b) =
        fun x ↦
          antisym (singleNeuron τ w b) x - antisym (singleNeuron (highPass τhat t) w b) x := by
      ext x
      simp only [antisym_def, singleNeuron_apply, lowPass_def, permAct_def, mul_sub,
        Finset.sum_sub_distrib]
    rw [heq]
    exact hmem_tot.sub hmem_hp
  have has_split : antisym (singleNeuron τ w b) =
      fun x ↦ antisym (singleNeuron (lowPass τ τhat t) w b) x +
        antisym (singleNeuron (highPass τhat t) w b) x := by
    ext x
    simp only [antisym_def, singleNeuron_apply, lowPass_def, permAct_def, mul_sub,
      Finset.sum_sub_distrib]
    ring
  rw [has_split]
  calc
    rhoNormSq (gaussEnv d) (fun x ↦ antisym (singleNeuron (lowPass τ τhat t) w b) x +
        antisym (singleNeuron (highPass τhat t) w b) x)
      ≤ 2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (lowPass τ τhat t) w b)) +
          2 * rhoNormSq (gaussEnv d) (antisym (singleNeuron (highPass τhat t) w b)) :=
        rhoNormSq_add_le_two_mul (gaussEnv d) hmem_lp hmem_hp
    _ ≤ 2 * (C_lp * (2 : ℝ) ^ (-(c_exp * (n : ℝ) ^ (1 + 1 / (d : ℝ))))) +
          2 * (C_hp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)) :=
        add_le_add (mul_le_mul_of_nonneg_left hlp_bd zero_le_two)
          (mul_le_mul_of_nonneg_left hhp_bd zero_le_two)
    _ ≤ 2 * (C_lp * (C_exp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2))) +
          2 * (C_hp * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)) := by
        gcongr
    _ = C_cor * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) := by
        dsimp only [C_cor]
        ring

/-- Theorem 1 (`thm:smooththm`, conditional expectation on typical weight matrices): for any
smooth activation `τ` (`IsSmoothActivation τhat`) and every exponent `M : ℝ`, the conditional
expectation `𝔼_{a|W}[‖𝒜 f_{W,a,b}‖_𝒩^2]` decays faster than `O(n^{-M})` uniformly over all
typical weight matrices `W` and arbitrary biases `b`. -/
theorem smooth_activation_superpoly_decay_typical {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) (hsmooth : IsSmoothActivation τhat)
    {C ctilde : ℝ} (hC : 0 < C) (hct : 0 < ctilde) (M : ℝ) :
    ∃ C_M > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ {m : ℕ}, 0 < m → ∀ (W : Fin m → Config n d) (b : Fin m → ℝ) {δ : ℕ → ℝ},
        IsTypicalWeightMat C ctilde δ W →
        (∫ a : Fin m → ℝ,
          rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a b))
            ∂(xavierHeAMeasure m ctilde)) ≤
          C_M * (n : ℝ) ^ (-M) := by
  let K : ℝ := max (4 * M) 0
  have hK : 0 ≤ K := le_max_right _ _
  obtain ⟨C_cor, hC_cor, hcor_ev⟩ :=
    rhoNormSq_antisym_singleNeuron_gaussEnv_finiteDecay_bound hd hfi horig hK
      ((isSmoothActivation_def τhat).mp hsmooth K) hC hct
  refine ⟨ctilde * C_cor, mul_pos hct hC_cor, ?_⟩
  filter_upwards [hcor_ev, eventually_ge_atTop 256] with n hcor_n hn256
  intro m hm W b δ hW
  have hmem : ∀ k : Fin m, MemLp (singleNeuron τ (W k) (b k)) 2 (prodMeasure (gaussEnv d)) :=
    fun k ↦ memLp_singleNeuron_of_hasFourierInversion_gaussEnv
      ((hasFourierInversion_iff_exists_deg τ τhat).mpr ⟨deg, hfi⟩) (W k) (b k)
  rw [condExp_antisym_twoLayerNN (gaussEnv d) W b hmem hct.le]
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_ge256 : (256 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn256
  have hlog_ge1 : 1 ≤ Real.log (n : ℝ) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by linarith))
  have hlog_pos : 0 < Real.log (n : ℝ) := zero_lt_one.trans_le hlog_ge1
  have hlog_le_sqrt : Real.log (n : ℝ) ≤ Real.sqrt (n : ℝ) := by
    have hq : (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (Real.sqrt (n : ℝ)) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
      norm_num
    have hlog4 : Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := by
      rw [Real.log_rpow hn_pos]
      ring
    have hsub : Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) ≤ (n : ℝ) ^ (1 / 4 : ℝ) :=
      (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos _)).trans (by linarith)
    have h4_le : (4 : ℝ) ≤ (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [hq]
      have h16 : (16 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 16)]
        exact Real.sqrt_le_sqrt (by linarith)
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]
      exact Real.sqrt_le_sqrt (by linarith)
    have hmul_sq : (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) = Real.sqrt (n : ℝ) := by
      rw [← Real.rpow_add hn_pos, Real.sqrt_eq_rpow]
      norm_num
    calc Real.log (n : ℝ) = 4 * Real.log ((n : ℝ) ^ (1 / 4 : ℝ)) := hlog4
      _ ≤ 4 * (n : ℝ) ^ (1 / 4 : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
          exact mul_le_mul_of_nonneg_right h4_le (Real.rpow_nonneg hn_pos.le _)
      _ = Real.sqrt (n : ℝ) := hmul_sq
  have hsqrt_le_ratio : Real.sqrt (n : ℝ) ≤ (n : ℝ) / Real.log (n : ℝ) := by
    rw [le_div_iff₀ hlog_pos]
    calc Real.sqrt (n : ℝ) * Real.log (n : ℝ)
        ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_le_sqrt (Real.sqrt_nonneg _)
      _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
  have hrpow_le : ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2) ≤ (n : ℝ) ^ (-M) := by
    calc ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)
        ≤ (Real.sqrt (n : ℝ)) ^ (-K / 2) :=
          Real.rpow_le_rpow_of_nonpos (Real.sqrt_pos.mpr hn_pos) hsqrt_le_ratio (by linarith)
      _ = (n : ℝ) ^ (-K / 4) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hn_pos.le]
          congr 1
          ring
      _ ≤ (n : ℝ) ^ (-M) := by
          refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
          have h4M : 4 * M ≤ K := le_max_left _ _
          linarith
  have hsum_le :
      ∑ k : Fin m, rhoNormSq (gaussEnv d) (antisym (singleNeuron τ (W k) (b k))) ≤
        (m : ℝ) * (C_cor * (n : ℝ) ^ (-M)) := by
    calc
      ∑ k : Fin m, rhoNormSq (gaussEnv d) (antisym (singleNeuron τ (W k) (b k)))
        ≤ ∑ _k : Fin m, (C_cor * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)) :=
          Finset.sum_le_sum fun k _ ↦ hcor_n (W k) (b k) (hW.1 k)
      _ = (m : ℝ) * (C_cor * ((n : ℝ) / Real.log (n : ℝ)) ^ (-K / 2)) := by simp
      _ ≤ (m : ℝ) * (C_cor * (n : ℝ) ^ (-M)) := by gcongr
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  calc
    (ctilde / (m : ℝ)) *
        ∑ k : Fin m, rhoNormSq (gaussEnv d) (antisym (singleNeuron τ (W k) (b k)))
      ≤ (ctilde / (m : ℝ)) * ((m : ℝ) * (C_cor * (n : ℝ) ^ (-M))) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = (ctilde * C_cor) * (n : ℝ) ^ (-M) := by field_simp [hm_ne]

/-- Theorem 1 (`thm:smooththm`, full high-probability statement under Xavier/He initialization):
for any smooth activation `τ` (`IsSmoothActivation τhat`), polynomially bounded network width
`m(n) ≤ C_m n^{C'}`, arbitrary biases `b`, and every exponent `M : ℝ`, with probability tending
to `1` over `W` under Xavier (`ctilde = 1`) or He (`ctilde = 2`) initialization,
`𝔼_{a|W}[‖𝒜 f_{W,a,b}‖_𝒩^2] ≤ C_M n^{-M}`. -/
theorem smooth_activation_superpoly_decay {d deg : ℕ} (hd : 0 < d)
    {τ τhat : ℝ → ℂ} (hfi : HasFourierInversionDeg τ τhat deg)
    (horig : HasPolyOriginBound τhat) (hsmooth : IsSmoothActivation τhat)
    {ctilde : ℝ} (hct : 0 < ctilde) {m : ℕ → ℕ} (hm_pos : ∀ n, 0 < m n)
    {C' : ℝ} (hm_poly : ∃ C_m : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ C_m * (n : ℝ) ^ C')
    (b : ∀ n, Fin (m n) → ℝ) (M : ℝ) :
    ∃ (C_typ : ℝ) (C_M : ℝ), 1 < C_typ ∧ 0 < C_M ∧
      Filter.Tendsto (fun n ↦ (xavierHeWMeasure (m n) n d ctilde).real
        {W | IsTypicalWeightMat C_typ ctilde (concreteDelta d) W}) atTop (𝓝 1) ∧
      ∀ᶠ n : ℕ in atTop,
        ∀ W : Fin (m n) → Config n d,
          IsTypicalWeightMat C_typ ctilde (concreteDelta d) W →
          (∫ a : Fin (m n) → ℝ,
            rhoNormSq (gaussEnv d) (antisym (twoLayerNN τ W a (b n)))
              ∂(xavierHeAMeasure (m n) ctilde)) ≤
            C_M * (n : ℝ) ^ (-M) := by
  obtain ⟨C_typ, hC_typ, htend⟩ :=
    exists_const_tendsto_measureReal_isTypicalWeightMat hd hct C'
  obtain ⟨C_M, hC_M, hdecay⟩ :=
    smooth_activation_superpoly_decay_typical hd hfi horig hsmooth (zero_lt_one.trans hC_typ) hct M
  refine ⟨C_typ, C_M, hC_typ, hC_M, htend m hm_poly, ?_⟩
  filter_upwards [hdecay] with n hn W hW
  exact hn (hm_pos n) W (b n) hW

end SmoothMainResults

end Papers.arxiv_2205_12250

end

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

public import Papers.arxiv_2208_09534.SymmCharFunNorm

import PaperLib.Analysis.SpecialFunctions.Sinc
import PaperLib.Analysis.SpecialFunctions.SincLp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Density
import TauCeti.Probability.Distributions.Affine
import TauCeti.Probability.Independence.ConvolutionPower
import TauCeti.Probability.Independence.InfinitePi

/-!
# Tight $L^n$ Characteristic-Function Bounds via Sinc $L^{2k}$ Interpolation

Combines Rogozin's rearrangement inequality (`maxDensity_sum_le_uniform`), Ball's sinc $L^p$
inequality (`Real.integrable_abs_sinc_rpow` and `Real.sinc_le_exp_neg_sq_div_six`), and
Hölder interpolation to establish the tightened full-line $L^n$ characteristic-function bound
`integral_norm_charFun_rpow_stepA` with explicit leading factors $0.995$ ($4 n_0 \le n < 16 n_0$)
and $0.9790$ ($n \ge 16 n_0$) relative to $4 \pi M / \sqrt{2 n}$, under standard Lean axioms.

## Main declarations

- `integral_norm_charFun_rpow_stepA`: tightened full-line $L^n$ characteristic-function upper
  bound for `normalizedSumLaw X P n₀` with `n ≥ 4 * n₀`.

## Source correspondence

- `main.tex`, Section 3, Corollary 3.3 (lines 641–686):
  `integral_norm_charFun_rpow_stepA` supplies the tightened full-line $L^n$ integral bound used in
  establishing the sharp prefactor $4 \pi M / \sqrt{2 n}$ in Corollary 3.3.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2208_09534

open Complex Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! #### Step A: Rogozin + sinc $L^{2k}$ bound and Hölder interpolation -/

private lemma charFun_uniformMeasure_symm_half (t : ℝ) :
    charFun (TauCeti.Probability.uniformMeasure (-(1 / 2)) (1 / 2)) t = Real.sinc (t / 2) := by
  by_cases ht : t = 0
  · subst ht; rw [TauCeti.Probability.charFun_uniformMeasure_zero (by norm_num)]; simp
  · rw [TauCeti.Probability.charFun_uniformMeasure (by norm_num) ht,
      show Complex.exp (Complex.I * (1 / 2 : ℝ) * (t : ℂ)) -
          Complex.exp (Complex.I * (-(1 / 2 : ℝ) : ℝ) * (t : ℂ)) =
        2 * Complex.I * Complex.sin ((t / 2 : ℝ) : ℂ) by
        rw [Complex.sin, show ((t / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (1 / 2 : ℝ) * (t : ℂ) by
            push_cast; ring,
          show -((t / 2 : ℝ) : ℂ) * Complex.I = Complex.I * (-(1 / 2 : ℝ) : ℝ) * (t : ℂ) by
            push_cast; ring]
        ring_nf; simp only [Complex.I_sq]; ring,
      ← Complex.ofReal_sin, Real.sinc_of_ne_zero (div_ne_zero ht two_ne_zero), Complex.ofReal_div]
    push_cast; field_simp [Complex.I_ne_zero, ht]; ring

private lemma integral_abs_sinc_two_mul_le (k : ℕ) (hk : 2 ≤ k) :
    ∫ u : ℝ, |Real.sinc u| ^ (2 * k) ≤
      Real.sqrt (3 * Real.pi / k) + 2 * Real.pi ^ (1 - (2 * k : ℝ)) / (2 * (k : ℝ) - 1) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hint : Integrable (fun u : ℝ ↦ |Real.sinc u| ^ (2 * k)) volume := by
    have h := Real.integrable_abs_sinc_rpow (p := (2 * k : ℝ))
      (by exact_mod_cast (by omega : 1 < 2 * k))
    simpa [← Real.rpow_natCast] using h
  have hint_Ioi : IntegrableOn (fun u : ℝ ↦ |Real.sinc u| ^ (2 * k)) (Set.Ioi 0) volume :=
    hint.integrableOn
  have hsymm : ∫ u : ℝ, |Real.sinc u| ^ (2 * k) =
      2 * ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ (2 * k) := by
    have heq : (fun u : ℝ ↦ |Real.sinc u| ^ (2 * k)) =
        fun u : ℝ ↦ |Real.sinc (|u|)| ^ (2 * k) := by
      ext u; rcases le_total 0 u with hu | hu <;>
        simp [abs_of_nonneg, abs_of_nonpos, Real.sinc_neg, *]
    conv_lhs => rw [heq]
    exact integral_comp_abs (f := fun u : ℝ ↦ |Real.sinc u| ^ (2 * k))
  have hsplit : ∫ u in Set.Ioi (0 : ℝ), |Real.sinc u| ^ (2 * k) =
      (∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ (2 * k)) +
        ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ (2 * k) := by
    rw [← setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
      (hint_Ioi.mono_set (Set.Ioi_subset_Ioi Real.pi_pos.le)),
      Set.Ioc_union_Ioi_eq_Ioi Real.pi_pos.le]
  have hgauss_int : IntegrableOn (fun u : ℝ ↦ Real.exp (-((k : ℝ) / 3) * u ^ 2))
      (Set.Ioi 0) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < (k : ℝ) / 3)).integrableOn
  have hhead : 2 * ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ (2 * k) ≤
      Real.sqrt (3 * Real.pi / k) := by
    have h1 : ∫ u in Set.Ioc 0 Real.pi, |Real.sinc u| ^ (2 * k) ≤
        ∫ u in Set.Ioc 0 Real.pi, Real.exp (-((k : ℝ) / 3) * u ^ 2) := by
      refine setIntegral_mono_on (hint_Ioi.mono_set Set.Ioc_subset_Ioi_self)
        (hgauss_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu ↦ ?_
      have habs : |u| ≤ Real.pi := by rw [abs_of_pos hu.1]; exact hu.2
      rw [Real.abs_sinc_eq_sinc_of_abs_le_pi habs]
      calc Real.sinc u ^ (2 * k)
          ≤ (Real.exp (-u ^ 2 / 6)) ^ (2 * k) :=
            pow_le_pow_left₀ (Real.sinc_nonneg_of_abs_le_pi habs)
              (Real.sinc_le_exp_neg_sq_div_six habs) (2 * k)
        _ = Real.exp (-((k : ℝ) / 3) * u ^ 2) := by
            rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h2 : ∫ u in Set.Ioc 0 Real.pi, Real.exp (-((k : ℝ) / 3) * u ^ 2) ≤
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((k : ℝ) / 3) * u ^ 2) :=
      setIntegral_mono_set hgauss_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
        (Eventually.of_forall Set.Ioc_subset_Ioi_self)
    have h3 : 2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((k : ℝ) / 3) * u ^ 2) =
        Real.sqrt (3 * Real.pi / k) := by
      rw [integral_gaussian_Ioi ((k : ℝ) / 3)]; field_simp [hk_pos.ne']
    linarith [mul_le_mul_of_nonneg_left (h1.trans h2) zero_le_two]
  have htail : 2 * ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ (2 * k) ≤
      2 * Real.pi ^ (1 - (2 * k : ℝ)) / (2 * (k : ℝ) - 1) := by
    have hrpow_int := integrableOn_Ioi_rpow_of_lt
      (a := -(2 * k : ℝ)) (c := Real.pi) (by exact_mod_cast (by omega : -(2 * k : ℤ) < -1))
      Real.pi_pos
    have h1 : ∫ u in Set.Ioi Real.pi, |Real.sinc u| ^ (2 * k) ≤
        ∫ u in Set.Ioi Real.pi, u ^ (-(2 * k : ℝ)) := by
      refine setIntegral_mono_on (hint_Ioi.mono_set (Set.Ioi_subset_Ioi Real.pi_pos.le))
        hrpow_int measurableSet_Ioi fun u (hu : Real.pi < u) ↦ ?_
      have hu₀ : 0 < u := Real.pi_pos.trans hu
      have habs : |Real.sinc u| ≤ u⁻¹ := by
        rw [Real.sinc_of_ne_zero hu₀.ne', abs_div, abs_of_pos hu₀, ← one_div]
        exact div_le_div_of_nonneg_right (Real.abs_sin_le_one u) hu₀.le
      calc |Real.sinc u| ^ (2 * k)
          ≤ (u⁻¹) ^ (2 * k) := pow_le_pow_left₀ (abs_nonneg _) habs (2 * k)
        _ = u ^ (-(2 * k : ℝ)) := by
            rw [← Real.rpow_natCast, Real.inv_rpow hu₀.le, ← Real.rpow_neg hu₀.le, Nat.cast_mul,
              Nat.cast_ofNat]
    have h2 : ∫ u in Set.Ioi Real.pi, u ^ (-(2 * k : ℝ)) =
        Real.pi ^ (1 - (2 * k : ℝ)) / (2 * (k : ℝ) - 1) := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [integral_Ioi_rpow_of_lt (by linarith : -(2 * (k : ℝ)) < -1) Real.pi_pos]
      have hne : (1 - 2 * (k : ℝ)) ≠ 0 := by linarith
      have hne' : (2 * (k : ℝ) - 1) ≠ 0 := by linarith
      rw [show -(2 * (k : ℝ)) + 1 = 1 - 2 * (k : ℝ) by ring]
      field_simp [hne, hne']; ring
    exact (mul_le_mul_of_nonneg_left (h1.trans_eq h2) zero_le_two).trans_eq (by ring)
  rw [hsymm, hsplit, mul_add]; exact add_le_add hhead htail

private noncomputable def sincCk (k : ℕ) : ℝ :=
  Real.sqrt (3 / Real.pi) + 2 * Real.sqrt k / ((2 * (k : ℝ) - 1) * Real.pi ^ (2 * k))

private lemma sincCk_nonneg (k : ℕ) (hk : 1 ≤ k) : 0 ≤ sincCk k := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : (0 : ℝ) < 2 * (k : ℝ) - 1 := by linarith
  dsimp only [sincCk]; positivity

private lemma sincCk_two_le : sincCk 2 ≤ 0.987 := by
  have hpi := Real.pi_gt_d4
  have hsqrt3 : Real.sqrt (3 / Real.pi) ≤ 0.97725 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have hsqrt2 : Real.sqrt 2 ≤ 1.4143 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hpi4 : (3.1415 : ℝ) ^ 4 ≤ Real.pi ^ 4 := by gcongr
  have htail : 2 * Real.sqrt (2 : ℕ) / ((2 * ((2 : ℕ) : ℝ) - 1) * Real.pi ^ (2 * 2)) ≤ 0.00975 := by
    push_cast; rw [div_le_iff₀ (by positivity : 0 < (2 * (2 : ℝ) - 1) * Real.pi ^ 4)]
    have : 2 * Real.sqrt 2 ≤ 2 * 1.4143 := by linarith
    nlinarith
  dsimp only [sincCk]; linarith

private lemma sincCk_le_of_three_le {k : ℕ} (hk : 3 ≤ k) : sincCk k ≤ 0.978 := by
  have hpi := Real.pi_gt_d4
  have hsqrt3 : Real.sqrt (3 / Real.pi) ≤ 0.97725 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hratio : 2 * Real.sqrt k / (2 * (k : ℝ) - 1) ≤ 7 / 10 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * k - 1)]
    have hsq : (2 * Real.sqrt k) ^ 2 ≤ ((7 / 10 : ℝ) * (2 * k - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      nlinarith [sq_nonneg ((k : ℝ) - 3)]
    exact le_of_sq_le_sq hsq (by linarith)
  have hpi_pow : (3.1415 : ℝ) ^ 6 ≤ Real.pi ^ (2 * k) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans (pow_le_pow_left₀ (by norm_num) hpi.le _)
  have htail : 2 * Real.sqrt k / ((2 * (k : ℝ) - 1) * Real.pi ^ (2 * k)) ≤ 0.00075 := by
    rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < Real.pi ^ (2 * k))]
    have : (0.00075 : ℝ) * (3.1415 : ℝ) ^ 6 ≥ 7 / 10 := by norm_num
    nlinarith
  dsimp only [sincCk]; linarith

private lemma sincCk_le_of_eight_le {k : ℕ} (hk : 8 ≤ k) : sincCk k ≤ 0.9773 := by
  have hpi := Real.pi_gt_d4
  have hsqrt3 : Real.sqrt (3 / Real.pi) ≤ 0.97725 := by
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    rw [div_le_iff₀ Real.pi_pos]; nlinarith
  have hk_real : (3 : ℝ) ≤ k := by exact_mod_cast (by omega : 3 ≤ k)
  have hratio : 2 * Real.sqrt k / (2 * (k : ℝ) - 1) ≤ 7 / 10 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 2 * k - 1)]
    have hsq : (2 * Real.sqrt k) ^ 2 ≤ ((7 / 10 : ℝ) * (2 * k - 1)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      nlinarith [sq_nonneg ((k : ℝ) - 3)]
    exact le_of_sq_le_sq hsq (by linarith)
  have hpi_pow : (3 : ℝ) ^ 16 ≤ Real.pi ^ (2 * k) :=
    (pow_le_pow_right₀ (by norm_num) (by omega)).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith : (3 : ℝ) ≤ Real.pi) _)
  have htail : 2 * Real.sqrt k / ((2 * (k : ℝ) - 1) * Real.pi ^ (2 * k)) ≤ 0.00005 := by
    rw [div_mul_eq_div_div, div_le_iff₀ (by positivity : 0 < Real.pi ^ (2 * k))]
    have : (0.00005 : ℝ) * (3 : ℝ) ^ 16 ≥ 7 / 10 := by norm_num
    nlinarith
  dsimp only [sincCk]; linarith

private lemma integral_norm_charFun_pow_two_mul_tight {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {M₁ : ℝ} (hM : μ.maxDensity ≤ ENNReal.ofReal M₁) {k : ℕ} (hk : 2 ≤ k) :
    ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * k) ≤ sincCk k * (2 * Real.pi * M₁ / Real.sqrt k) := by
  obtain ⟨hac, hrn⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
  have hM_pos : 0 < M₁ := pos_of_rnDeriv_ae_le hac hrn
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let ν := μ.convolutionPower k ∗ (μ.map Neg.neg).convolutionPower k
  have := isProbabilityMeasure_symmSum (μ := μ) k
  obtain ⟨hν_max, hν_zero⟩ := maxDensity_symmSum_eq_charFunDensity_zero hM (by omega : 1 ≤ k)
  let P' : Measure (Fin (2 * k) → ℝ) := Measure.pi fun _ ↦ μ
  have : IsProbabilityMeasure P' := Measure.pi.instIsProbabilityMeasure _
  let ξ : Fin (2 * k) → (Fin (2 * k) → ℝ) → ℝ := fun i ω ↦ if i.1 < k then ω i else -(ω i)
  have hm_ξ : ∀ i : Fin (2 * k), AEMeasurable (ξ i) P' := fun i ↦ by
    dsimp [ξ]; split_ifs
    · exact (measurable_pi_apply i).aemeasurable
    · exact (measurable_pi_apply i).neg.aemeasurable
  have hindep : iIndepFun ξ P' := by
    let g : (Fin (2 * k)) → ℝ → ℝ := fun i x ↦ if i.1 < k then x else -x
    have hg : ∀ i, Measurable (g i) := fun i ↦ by dsimp [g]; split_ifs <;> fun_prop
    exact (iIndepFun_pi (μ := fun _ : Fin (2 * k) ↦ μ) (X := fun _ ↦ (id : ℝ → ℝ))
      fun _ ↦ aemeasurable_id).comp g hg
  have hξ_max : ∀ i : Fin (2 * k), maxDensity (ξ i) P' ≤ ENNReal.ofReal M₁ := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin (2 * k) ↦ μ) i
    dsimp [ξ]; split_ifs
    · rwa [hmp.hasLaw.maxDensity_eq]
    · rwa [maxDensity_neg, hmp.hasLaw.maxDensity_eq]
  have hlaw_sum : P'.map (fun ω ↦ ∑ i : Fin (2 * k), ξ i ω) = ν := by
    have := (Measure.isProbabilityMeasure_map_iff measurable_neg.aemeasurable).mpr ‹_›
    have := (Measure.isProbabilityMeasure_map_iff
      (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm_ξ i)).mpr ‹_›
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    have hcf := congrFun (hindep.charFun_map_fun_sum_eq_prod hm_ξ) t
    simp only [Finset.prod_apply] at hcf
    rw [hcf, charFun_symmSum_eq_norm_sq_pow]
    have hterm : ∀ i : Fin (2 * k), charFun (P'.map (ξ i)) t =
        if i.1 < k then charFun μ t else starRingEnd ℂ (charFun μ t) := fun i ↦ by
      have hmp := (measurePreserving_eval (fun _ : Fin (2 * k) ↦ μ) i).map_eq
      dsimp [ξ]; split_ifs
      · rw [show (fun ω : Fin (2 * k) → ℝ ↦ ω i) = eval i from rfl, hmp]
      · have hev : P'.map (Neg.neg ∘ fun ω : Fin (2 * k) → ℝ ↦ ω i) =
            (P'.map (eval i)).map Neg.neg :=
          (Measure.map_map measurable_neg (measurable_pi_apply i)).symm
        change charFun (P'.map (Neg.neg ∘ fun ω : Fin (2 * k) → ℝ ↦ ω i)) t = _
        rw [hev, hmp, charFun_map_neg]
    simp_rw [hterm]
    let e : Fin k ⊕ Fin k ≃ Fin (2 * k) :=
      { toFun := Sum.elim (fun j ↦ ⟨j.1, by omega⟩) (fun j ↦ ⟨k + j.1, by omega⟩)
        invFun := fun i ↦ if h : i.1 < k then Sum.inl ⟨i.1, h⟩ else Sum.inr ⟨i.1 - k, by omega⟩
        left_inv := fun s ↦ by rcases s with j | j <;> simp
        right_inv := fun i ↦ by
          by_cases h : i.1 < k
          · simp [h]
          · simp only [h, ↓reduceDIte, Sum.elim_inr, Fin.ext_iff]; omega }
    have hsplit : (∏ i : Fin (2 * k),
          if i.1 < k then charFun μ t else starRingEnd ℂ (charFun μ t)) =
        (∏ _i : Fin k, charFun μ t) * ∏ _i : Fin k, starRingEnd ℂ (charFun μ t) := by
      rw [← Fintype.prod_equiv e (Sum.elim (fun _ ↦ charFun μ t)
        (fun _ ↦ starRingEnd ℂ (charFun μ t))) _ fun s ↦ by rcases s with j | j <;> simp [e],
        Fintype.prod_sum_type]
      simp [Sum.elim]
    rw [hsplit, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← mul_pow, Complex.mul_conj',
      ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← pow_mul, mul_comm 2 k]
  let Pη : Measure (Fin (2 * k) → ℝ) :=
    Measure.pi fun _ ↦ TauCeti.Probability.uniformMeasure 0 1
  have : IsProbabilityMeasure Pη := Measure.pi.instIsProbabilityMeasure _
  let η : Fin (2 * k) → (Fin (2 * k) → ℝ) → ℝ := fun i x ↦ x i
  have hη_indep : iIndepFun η Pη := iIndepFun_pi (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hη_law : ∀ i : Fin (2 * k),
      HasLaw (η i) (TauCeti.Probability.uniformMeasure 0 1) Pη := fun i ↦
    (measurePreserving_eval (fun _ : Fin (2 * k) ↦ TauCeti.Probability.uniformMeasure 0 1) i).hasLaw
  have hrog := maxDensity_sum_le_uniform hindep (fun _ ↦ hM_pos) hξ_max hη_indep hη_law
  rw [maxDensity_eq_map_maxDensity (Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ hm_ξ i),
    hlaw_sum, hν_max] at hrog
  let Sη : (Fin (2 * k) → ℝ) → ℝ := fun ω ↦ ∑ i : Fin (2 * k), M₁⁻¹ * (η i ω - 1 / 2)
  have hm_Sη : AEMeasurable Sη Pη :=
    Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
      ((measurable_pi_apply i).sub_const _).const_mul _ |>.aemeasurable
  have hSη_shift : (fun ω ↦ ∑ i : Fin (2 * k), M₁⁻¹ * η i ω) =
      fun ω ↦ Sη ω + (2 * k : ℝ) * (M₁⁻¹ / 2) := by
    ext ω; dsimp only [Sη]
    rw [show (2 * k : ℝ) * (M₁⁻¹ / 2) = ∑ _i : Fin (2 * k), M₁⁻¹ * (1 / 2 : ℝ) by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun _ _ ↦ ?_; ring
  have hSη_cf : ∀ t : ℝ, charFun (Pη.map Sη) t = (Real.sinc (t / (2 * M₁)) : ℂ) ^ (2 * k) := by
    intro t
    have hind_S : iIndepFun (fun i ω ↦ M₁⁻¹ * (η i ω - 1 / 2)) Pη :=
      hη_indep.comp (fun _ x ↦ M₁⁻¹ * (x - 1 / 2)) fun _ ↦ by fun_prop
    have hm_i : ∀ i, AEMeasurable (fun ω ↦ M₁⁻¹ * (η i ω - 1 / 2)) Pη := fun i ↦
      ((measurable_pi_apply i).sub_const _).const_mul _ |>.aemeasurable
    have hcf := congrFun (hind_S.charFun_map_fun_sum_eq_prod hm_i) t
    simp only [Finset.prod_apply] at hcf
    rw [show Sη = fun ω ↦ ∑ i : Fin (2 * k), M₁⁻¹ * (η i ω - 1 / 2) from rfl, hcf]
    have hterm : ∀ i : Fin (2 * k),
        charFun (Pη.map fun ω ↦ M₁⁻¹ * (η i ω - 1 / 2)) t = (Real.sinc (t / (2 * M₁)) : ℂ) := by
      intro i
      have hmap : (Pη.map fun ω ↦ M₁⁻¹ * (η i ω - 1 / 2)) =
          (TauCeti.Probability.uniformMeasure 0 1).map fun x ↦ -(2 * M₁)⁻¹ + M₁⁻¹ * x := by
        rw [show (fun ω ↦ M₁⁻¹ * (η i ω - 1 / 2)) =
            (fun x : ℝ ↦ -(2 * M₁)⁻¹ + M₁⁻¹ * x) ∘ η i from by ext ω; dsimp; ring,
          ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hη_law i).aemeasurable,
          (hη_law i).map_eq]
      rw [hmap, TauCeti.Probability.charFun_map_affine]
      have hshift : (TauCeti.Probability.uniformMeasure (-(1 / 2 : ℝ)) (1 / 2)) =
          (TauCeti.Probability.uniformMeasure 0 1).map (fun x : ℝ ↦ -(1 / 2) + 1 * x) := by
        rw [← TauCeti.Probability.map_uniformMeasure_affine (a := -(1 / 2 : ℝ)) (b := 1 / 2)
          (by norm_num)]
        congr 3; ext x; ring
      have hcf_sym := charFun_uniformMeasure_symm_half (M₁⁻¹ * t)
      rw [hshift, TauCeti.Probability.charFun_map_affine, one_mul] at hcf_sym
      have hsinc : Real.sinc (M₁⁻¹ * t / 2) = Real.sinc (t / (2 * M₁)) := by
        congr 1; ring
      rw [← hsinc, ← hcf_sym]
      congr 2; push_cast; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hint_sinc : Integrable (fun t : ℝ ↦ |Real.sinc (t / (2 * M₁))| ^ (2 * k)) volume := by
    have h0 := Real.integrable_abs_sinc_rpow (p := (2 * k : ℝ))
      (by exact_mod_cast (by omega : 1 < 2 * k))
    have h0' : Integrable (fun u : ℝ ↦ |Real.sinc u| ^ (2 * k)) volume := by
      simpa [← Real.rpow_natCast] using h0
    have h1 := (integrable_comp_mul_left_iff (fun u ↦ |Real.sinc u| ^ (2 * k))
      (inv_ne_zero (by positivity : (2 * M₁) ≠ 0))).mpr h0'
    exact h1.congr (ae_of_all _ fun t ↦ by dsimp only; rw [inv_mul_eq_div])
  have hint_Sη : Integrable (charFun (Pη.map Sη)) volume := by
    have := (Measure.isProbabilityMeasure_map_iff hm_Sη).mpr ‹_›
    refine (integrable_norm_iff continuous_charFun.aestronglyMeasurable).mp
      (hint_sinc.congr (ae_of_all _ fun t ↦ ?_))
    dsimp only; rw [hSη_cf, norm_pow, Complex.norm_real, Real.norm_eq_abs]
  have hSη_int_eq : (2 * Real.pi)⁻¹ * ∫ t : ℝ, ‖charFun (Pη.map Sη) t‖ =
      (M₁ / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ (2 * k) := by
    have hcomp := Measure.integral_comp_mul_left (fun u ↦ |Real.sinc u| ^ (2 * k)) (2 * M₁)⁻¹
    simp only [inv_mul_eq_div] at hcomp
    have heq : ∫ t : ℝ, ‖charFun (Pη.map Sη) t‖ =
        ∫ t : ℝ, |Real.sinc (t / (2 * M₁))| ^ (2 * k) := by
      congr 1 with t; rw [hSη_cf, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    rw [heq, hcomp, abs_inv, abs_inv, abs_of_pos (by positivity : 0 < 2 * M₁), inv_inv, smul_eq_mul]
    field_simp [Real.pi_ne_zero]
  have hSη_max : maxDensity Sη Pη ≤
      ENNReal.ofReal ((M₁ / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ (2 * k)) := by
    have := (Measure.isProbabilityMeasure_map_iff hm_Sη).mpr ‹_›
    refine maxDensity_withDensity_ofReal_le
      (Measure.continuous_charFunDensity.measurable.aemeasurable)
      ⟨hm_Sη, Measure.eq_withDensity_charFunDensity hint_Sη⟩ (ae_of_all _ fun x ↦ ?_)
    exact (Measure.charFunDensity_le _ x).trans_eq hSη_int_eq
  rw [hSη_shift, maxDensity_add_const] at hrog
  have hν_le : ν.charFunDensity 0 ≤ (M₁ / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ (2 * k) :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hrog.trans hSη_max)
  have h1 := hν_zero ▸ hν_le
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at h2
  refine h2.trans ?_
  calc 2 * Real.pi * ((M₁ / Real.pi) * ∫ u : ℝ, |Real.sinc u| ^ (2 * k))
      = 2 * M₁ * ∫ u : ℝ, |Real.sinc u| ^ (2 * k) := by field_simp [Real.pi_ne_zero]
    _ ≤ 2 * M₁ * (Real.sqrt (3 * Real.pi / k) +
          2 * Real.pi ^ (1 - (2 * k : ℝ)) / (2 * (k : ℝ) - 1)) :=
        mul_le_mul_of_nonneg_left (integral_abs_sinc_two_mul_le k hk) (by positivity)
    _ = sincCk k * (2 * Real.pi * M₁ / Real.sqrt k) := by
        dsimp only [sincCk]
        have hs_pi : Real.sqrt (3 * Real.pi / k) =
            Real.pi * Real.sqrt (3 / Real.pi) / Real.sqrt k := by
          have hs_p := Real.sqrt_pos.mpr Real.pi_pos
          have hs_k := Real.sqrt_pos.mpr hk_pos
          rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
            Real.sqrt_mul (by positivity)]
          field_simp [hs_p.ne', hs_k.ne']
          rw [Real.sq_sqrt Real.pi_pos.le]
        have hrpow : Real.pi ^ (1 - (2 * k : ℝ)) = Real.pi / Real.pi ^ (2 * k) := by
          rw [Real.rpow_sub Real.pi_pos, Real.rpow_one,
            show (2 * (k : ℝ)) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
        rw [hs_pi, hrpow]
        field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr hk_pos).ne']

private lemma two_thirds_le_exp_neg_two_fifths : (2 / 3 : ℝ) ≤ Real.exp (-(2 / 5)) := by
  have hb := Real.exp_bound' (x := (2 / 5 : ℝ)) (by norm_num) (by norm_num) (n := 3) (by norm_num)
  have hnum : (∑ m ∈ Finset.range 3, (2 / 5 : ℝ) ^ m / m.factorial +
      (2 / 5 : ℝ) ^ 3 * (3 + 1) / (Nat.factorial 3 * 3)) ≤ 3 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]; norm_num
  have hexp : Real.exp (2 / 5) ≤ 3 / 2 := hb.trans hnum
  have := inv_anti₀ (Real.exp_pos _) hexp
  rwa [← Real.exp_neg, show (3 / 2 : ℝ)⁻¹ = 2 / 3 by norm_num] at this

/-- Tight full-line $L^n$ characteristic-function integral bound via Rogozin rearrangement,
Ball's cube slicing, Ball's sinc $L^p$ inequality, and Hölder interpolation. -/
theorem integral_norm_charFun_rpow_stepA {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) {n₀ n : ℕ} {M : ℝ}
    (hM : (normalizedSumLaw X P n₀).maxDensity ≤ ENNReal.ofReal M) (hn : 4 * n₀ ≤ n) :
    ∫ t : ℝ, ‖charFun (P.map X) t‖ ^ n ≤
      (if n < 16 * n₀ then (0.995 : ℝ) else (0.9790 : ℝ)) *
        (4 * Real.pi * M / Real.sqrt (2 * n)) := by
  have hn₀ := pos_of_maxDensity_normalizedSumLaw_le hM
  have hn₀_pos : (0 : ℝ) < n₀ := Nat.cast_pos.mpr hn₀
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have := isProbabilityMeasure_normalizedSumLaw hX n₀
  have hM_pos : 0 < M := by
    obtain ⟨hac₀, hrn₀⟩ := (Measure.maxDensity_le_iff ENNReal.ofReal_ne_top).mp hM
    exact pos_of_rnDeriv_ae_le hac₀ hrn₀
  let μ := (P.map X).convolutionPower n₀
  have hμ_max := maxDensity_convPower_le_div_sqrt hX hM
  set M₁ : ℝ := M / Real.sqrt n₀
  set R : ℝ := (n : ℝ) / n₀
  have hR_ge : 4 ≤ R := (le_div_iff₀ hn₀_pos).mpr (by exact_mod_cast hn)
  set P0 : ℝ := 4 * Real.pi * M / Real.sqrt (2 * n)
  have hP0_pos : 0 < P0 := by positivity
  have hP0_eq : ∀ {c k : ℝ}, 0 < k → c * (2 * Real.pi * M₁ / Real.sqrt k) =
      c * Real.sqrt (R / (2 * k)) * P0 := by
    intro c k hk
    dsimp only [P0, M₁, R]
    rw [Real.sqrt_div (by positivity), Real.sqrt_div (by positivity),
      Real.sqrt_mul zero_le_two, Real.sqrt_mul zero_le_two]
    field_simp [hn₀_pos.ne', hn_pos.ne', hk.ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have hg_eq : ∀ t : ℝ, ‖charFun (P.map X) t‖ ^ n = ‖charFun μ t‖ ^ R := fun t ↦ by
    rw [Measure.charFun_convolutionPower, norm_pow, ← Real.rpow_natCast, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show (n₀ : ℝ) * R = n by
        dsimp only [R]; field_simp [hn₀_pos.ne']]
  let k : ℕ := ⌊R / 2⌋₊
  have hk_ge : 2 ≤ k := Nat.le_floor (by linarith)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_le : (k : ℝ) ≤ R / 2 := Nat.floor_le (by positivity)
  have hk_lt : R / 2 < (k : ℝ) + 1 := Nat.lt_floor_add_one (R / 2)
  let θ : ℝ := R / 2 - k
  have hθ_nn : 0 ≤ θ := by dsimp [θ]; linarith
  have hθ_lt : θ < 1 := by dsimp [θ]; linarith
  have hcf_int : ∀ m : ℕ, 2 ≤ m → Integrable (fun t : ℝ ↦ ‖charFun μ t‖ ^ (2 * m)) volume :=
    fun m hm ↦ integrable_norm_charFun_pow_of_maxDensity_le hμ_max (by omega)
  have hI_k : ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * k) ≤
      sincCk k * Real.sqrt (R / (2 * k)) * P0 := by
    rw [← hP0_eq hk_pos]; exact integral_norm_charFun_pow_two_mul_tight hμ_max hk_ge
  have hI_k1 : ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * (k + 1)) ≤
      sincCk (k + 1) * Real.sqrt (R / (2 * (k + 1 : ℝ))) * P0 := by
    have heq : (k + 1 : ℝ) = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [heq, ← hP0_eq (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))]
    exact integral_norm_charFun_pow_two_mul_tight hμ_max (by omega : 2 ≤ k + 1)
  have hint_R : Integrable (fun t : ℝ ↦ ‖charFun μ t‖ ^ R) volume := by
    simpa only [← hg_eq] using
      (integrable_norm_charFun_pow_of_normalizedSumLaw hX hM (by omega : 2 * n₀ ≤ n)).1
  have hHolder : ∫ t : ℝ, ‖charFun μ t‖ ^ R ≤
      (sincCk k ^ (1 - θ) * sincCk (k + 1) ^ θ) *
        Real.sqrt (R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ)) * P0 := by
    rcases eq_or_lt_of_le hθ_nn with hθ0 | hθ_pos
    · have hR_eq : R = (2 * k : ℕ) := by dsimp [θ] at hθ0; push_cast; linarith
      rw [← hθ0, sub_zero, Real.rpow_one, Real.rpow_zero, mul_one, Real.rpow_one,
        Real.rpow_zero, mul_one, ← div_eq_mul_inv, show R / 2 / k = R / (2 * k) by ring]
      rw [hR_eq] at hI_k ⊢
      simpa only [Real.rpow_natCast] using hI_k
    · have hpq : ((1 - θ)⁻¹).HolderConjugate (θ⁻¹) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_inv₀ (by linarith)).mpr (by linarith), ?_⟩
        rw [inv_inv, inv_inv]; ring
      let f : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖charFun μ t‖ ^ (2 * (k : ℝ) * (1 - θ)))
      let g : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (‖charFun μ t‖ ^ (2 * ((k : ℝ) + 1) * θ))
      have hfm : AEMeasurable f volume :=
        (ENNReal.measurable_ofReal.comp ((continuous_charFun (μ := μ)).norm.rpow_const
          fun _ ↦ Or.inr (by positivity)).measurable).aemeasurable
      have hgm : AEMeasurable g volume :=
        (ENNReal.measurable_ofReal.comp ((continuous_charFun (μ := μ)).norm.rpow_const
          fun _ ↦ Or.inr (by positivity)).measurable).aemeasurable
      have hfg : (fun t ↦ (f * g) t) = fun t ↦ ENNReal.ofReal (‖charFun μ t‖ ^ R) := by
        ext t; dsimp only [Pi.mul_apply, f, g]
        rw [← ENNReal.ofReal_mul (by positivity)]
        rcases eq_or_lt_of_le (norm_nonneg (charFun μ t)) with h0 | hpos
        · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (by positivity), zero_mul,
            Real.zero_rpow (by positivity)]
        · rw [← Real.rpow_add hpos]; congr 2; dsimp only [θ]; ring
      have hfp : ∫⁻ t : ℝ, f t ^ (1 - θ)⁻¹ =
          ENNReal.ofReal (∫ t : ℝ, ‖charFun μ t‖ ^ (2 * k)) := by
        have hfeq : (fun t : ℝ ↦ f t ^ (1 - θ)⁻¹) =
            fun t ↦ ENNReal.ofReal (‖charFun μ t‖ ^ (2 * k)) := by
          ext t; dsimp only [f]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (norm_nonneg _), mul_assoc (2 * (k : ℝ)), mul_inv_cancel₀ (by linarith),
            mul_one, ← Real.rpow_natCast, Nat.cast_mul, Nat.cast_ofNat]
        rw [hfeq, ← ofReal_integral_eq_lintegral_ofReal (hcf_int k hk_ge)
          (ae_of_all _ fun _ ↦ by positivity)]
      have hgq : ∫⁻ t : ℝ, g t ^ θ⁻¹ =
          ENNReal.ofReal (∫ t : ℝ, ‖charFun μ t‖ ^ (2 * (k + 1))) := by
        have hgeq : (fun t : ℝ ↦ g t ^ θ⁻¹) =
            fun t ↦ ENNReal.ofReal (‖charFun μ t‖ ^ (2 * (k + 1))) := by
          ext t; dsimp only [g]
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← Real.rpow_mul (norm_nonneg _), mul_assoc (2 * ((k : ℝ) + 1)),
            mul_inv_cancel₀ hθ_pos.ne', mul_one, ← Real.rpow_natCast, Nat.cast_mul,
            Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
        rw [hgeq, ← ofReal_integral_eq_lintegral_ofReal (hcf_int (k + 1) (by omega))
          (ae_of_all _ fun _ ↦ by positivity)]
      have hle_enn := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hpq hfm hgm
      simp_rw [hfg, hfp, hgq, one_div, inv_inv] at hle_enn
      have h1nn : 0 ≤ ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * k) := integral_nonneg fun _ ↦ by positivity
      have h2nn : 0 ≤ ∫ t : ℝ, ‖charFun μ t‖ ^ (2 * (k + 1)) :=
        integral_nonneg fun _ ↦ by positivity
      rw [← ofReal_integral_eq_lintegral_ofReal hint_R (ae_of_all _ fun _ ↦ by positivity),
        ENNReal.ofReal_rpow_of_nonneg h1nn (by linarith : 0 ≤ 1 - θ),
        ENNReal.ofReal_rpow_of_nonneg h2nn hθ_pos.le, ← ENNReal.ofReal_mul (by positivity)]
        at hle_enn
      have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_enn
      refine hreal.trans ?_
      have hpow1 := Real.rpow_le_rpow h1nn hI_k (by linarith : 0 ≤ 1 - θ)
      have hpow2 := Real.rpow_le_rpow h2nn hI_k1 hθ_pos.le
      have hck1 := sincCk_nonneg k (by omega)
      have hck2 := sincCk_nonneg (k + 1) (by omega)
      refine (mul_le_mul hpow1 hpow2 (Real.rpow_nonneg h2nn _)
        (Real.rpow_nonneg
          (mul_nonneg (mul_nonneg hck1 (Real.sqrt_nonneg _)) hP0_pos.le) _)).trans_eq ?_
      rw [Real.mul_rpow (mul_nonneg hck1 (Real.sqrt_nonneg _)) hP0_pos.le,
        Real.mul_rpow hck1 (Real.sqrt_nonneg _),
        Real.mul_rpow (mul_nonneg hck2 (Real.sqrt_nonneg _)) hP0_pos.le,
        Real.mul_rpow hck2 (Real.sqrt_nonneg _)]
      have hP0_comb : P0 ^ (1 - θ) * P0 ^ θ = P0 := by
        rw [← Real.rpow_add hP0_pos, sub_add_cancel, Real.rpow_one]
      have hsqrt_comb :
          Real.sqrt (R / (2 * k)) ^ (1 - θ) * Real.sqrt (R / (2 * (k + 1 : ℝ))) ^ θ =
          Real.sqrt (R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ)) := by
        have hR2 : (0 : ℝ) < R / 2 := by positivity
        have hk_i0 : (0 : ℝ) ≤ (k : ℝ)⁻¹ := by positivity
        have hk1_i0 : (0 : ℝ) ≤ ((k : ℝ) + 1)⁻¹ := by positivity
        rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
          show R / (2 * (k : ℝ)) = (R / 2) * (k : ℝ)⁻¹ by ring,
          show R / (2 * ((k : ℝ) + 1)) = (R / 2) * ((k : ℝ) + 1)⁻¹ by
            rw [← div_div, div_eq_mul_inv],
          Real.mul_rpow hR2.le hk_i0, Real.mul_rpow hR2.le hk1_i0,
          Real.mul_rpow hR2.le (mul_nonneg (Real.rpow_nonneg hk_i0 _) (Real.rpow_nonneg hk1_i0 _)),
          Real.mul_rpow (Real.rpow_nonneg hk_i0 _) (Real.rpow_nonneg hk1_i0 _),
          ← Real.rpow_mul hk_i0, ← Real.rpow_mul hk1_i0]
        calc (R / 2) ^ (1 / 2 * (1 - θ)) * (k : ℝ)⁻¹ ^ (1 / 2 * (1 - θ)) *
              ((R / 2) ^ (1 / 2 * θ) * ((k : ℝ) + 1)⁻¹ ^ (1 / 2 * θ))
            = ((R / 2) ^ (1 / 2 * (1 - θ)) * (R / 2) ^ (1 / 2 * θ)) *
                ((k : ℝ)⁻¹ ^ (1 / 2 * (1 - θ)) * ((k : ℝ) + 1)⁻¹ ^ (1 / 2 * θ)) := by ring
          _ = (R / 2) ^ (1 / 2 : ℝ) *
                ((k : ℝ)⁻¹ ^ ((1 - θ) * (1 / 2)) * ((k : ℝ) + 1)⁻¹ ^ (θ * (1 / 2))) := by
              rw [← Real.rpow_add hR2, show (1 / 2 : ℝ) * (1 - θ) + 1 / 2 * θ = 1 / 2 by ring,
                mul_comm (1 / 2 : ℝ) (1 - θ), mul_comm (1 / 2 : ℝ) θ]
      calc (sincCk k ^ (1 - θ) * Real.sqrt (R / (2 * k)) ^ (1 - θ) * P0 ^ (1 - θ)) *
              (sincCk (k + 1) ^ θ * Real.sqrt (R / (2 * (k + 1 : ℝ))) ^ θ * P0 ^ θ)
          = (sincCk k ^ (1 - θ) * sincCk (k + 1) ^ θ) *
              (Real.sqrt (R / (2 * k)) ^ (1 - θ) * Real.sqrt (R / (2 * (k + 1 : ℝ))) ^ θ) *
              (P0 ^ (1 - θ) * P0 ^ θ) := by ring
        _ = _ := by rw [hP0_comb, hsqrt_comb]
  simp_rw [hg_eq]
  refine hHolder.trans (mul_le_mul_of_nonneg_right ?_ hP0_pos.le)
  split_ifs with hlt
  · have hR16 : R < 16 := (div_lt_iff₀ hn₀_pos).mpr (by exact_mod_cast hlt)
    rcases Nat.eq_or_lt_of_le hk_ge with hk2 | hk3
    · rw [← hk2]
      have hck2 : sincCk 2 ≤ 0.987 := sincCk_two_le
      have hck3 : sincCk 3 ≤ 0.978 := sincCk_le_of_three_le le_rfl
      have hck2_nn : 0 ≤ sincCk 2 ^ (1 - θ) := Real.rpow_nonneg (sincCk_nonneg 2 (by norm_num)) _
      have hck3_nn : 0 ≤ sincCk 3 ^ θ := Real.rpow_nonneg (sincCk_nonneg 3 (by norm_num)) _
      have hck_am : sincCk 2 ^ (1 - θ) * sincCk 3 ^ θ ≤ 0.987 - 0.009 * θ := by
        have h1 : sincCk 2 ^ (1 - θ) ≤ (0.987 : ℝ) ^ (1 - θ) :=
          Real.rpow_le_rpow (sincCk_nonneg 2 (by norm_num)) hck2 (by linarith)
        have h2 : sincCk 3 ^ θ ≤ (0.978 : ℝ) ^ θ :=
          Real.rpow_le_rpow (sincCk_nonneg 3 (by norm_num)) hck3 hθ_nn
        refine (mul_le_mul h1 h2 hck3_nn (by positivity)).trans ?_
        refine (Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ_nn (by norm_num)
          (by norm_num) (by ring)).trans_eq (by ring)
      have hgm : (2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ ≤
          (1 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * θ) := by
        have hpow : (2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ =
            (1 / 2 : ℝ) * (2 / 3 : ℝ) ^ θ := by
          rw [show (2 : ℝ)⁻¹ = (1 / 2 : ℝ) by norm_num,
            show ((2 : ℝ) + 1)⁻¹ = (1 / 2 : ℝ) * (2 / 3 : ℝ) by norm_num,
            Real.mul_rpow (by norm_num) (by norm_num), ← mul_assoc,
            ← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), sub_add_cancel, Real.rpow_one]
        rw [hpow]
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        calc (2 / 3 : ℝ) ^ θ ≤ (Real.exp (-(2 / 5))) ^ θ :=
              Real.rpow_le_rpow (by norm_num) two_thirds_le_exp_neg_two_fifths hθ_nn
          _ = Real.exp (-(2 / 5) * θ) := by rw [← Real.exp_mul]
      have hR2 : R / 2 = 2 + θ := by dsimp [θ]; rw [← hk2]; push_cast; ring
      have hexp_ge : 1 + 0.4 * θ + 0.08 * θ ^ 2 ≤ Real.exp (0.4 * θ) := by
        have hs := Real.sum_le_exp_of_nonneg (x := 0.4 * θ) (by positivity) 3
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.factorial] at hs
        linarith
      have hpoly : (0.987 - 0.009 * θ) ^ 2 * (1 + 0.5 * θ) ≤
          (0.995 : ℝ) ^ 2 * (1 + 0.4 * θ + 0.08 * θ ^ 2) := by
        have hθ3 : θ ^ 3 ≤ θ ^ 2 := by nlinarith only [hθ_nn, hθ_lt]
        have hsq : (0 : ℝ) ≤ (22001 / 250000 - 81 / 2000000) * θ ^ 2 -
            146617 / 2000000 * θ + 991 / 62500 := by
          have hcomp : (22001 / 250000 - 81 / 2000000) * θ ^ 2 - 146617 / 2000000 * θ +
              991 / 62500 =
              (22001 / 250000 - 81 / 2000000) *
                (θ - (146617 / 2000000) / (2 * (22001 / 250000 - 81 / 2000000))) ^ 2 +
              (991 / 62500 - (146617 / 2000000) ^ 2 / (4 * (22001 / 250000 - 81 / 2000000))) := by
            ring
          rw [hcomp]
          have h1 : (0 : ℝ) ≤ 22001 / 250000 - 81 / 2000000 := by norm_num
          have h2 : (0 : ℝ) ≤ 991 / 62500 -
              (146617 / 2000000) ^ 2 / (4 * (22001 / 250000 - 81 / 2000000)) := by norm_num
          nlinarith only [h1, h2,
            sq_nonneg (θ - (146617 / 2000000) / (2 * (22001 / 250000 - 81 / 2000000)))]
        linarith
      have hsq_final :
          ((sincCk 2 ^ (1 - θ) * sincCk 3 ^ θ) *
            Real.sqrt (R / 2 * ((2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ))) ^ 2 ≤
          (0.995 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), hR2]
        have h1 : (sincCk 2 ^ (1 - θ) * sincCk 3 ^ θ) ^ 2 ≤ (0.987 - 0.009 * θ) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hck2_nn hck3_nn) hck_am 2
        have h2 : (2 + θ) * ((2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ) ≤
            (1 + 0.5 * θ) * Real.exp (-(2 / 5 : ℝ) * θ) := by
          calc (2 + θ) * ((2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ)
              ≤ (2 + θ) * ((1 / 2 : ℝ) * Real.exp (-(2 / 5 : ℝ) * θ)) :=
                mul_le_mul_of_nonneg_left hgm (by linarith)
            _ = (1 + 0.5 * θ) * Real.exp (-(2 / 5 : ℝ) * θ) := by ring
        calc (sincCk 2 ^ (1 - θ) * sincCk 3 ^ θ) ^ 2 *
                ((2 + θ) * ((2 : ℝ)⁻¹ ^ (1 - θ) * ((2 : ℝ) + 1)⁻¹ ^ θ))
            ≤ (0.987 - 0.009 * θ) ^ 2 * ((1 + 0.5 * θ) * Real.exp (-(2 / 5 : ℝ) * θ)) :=
              mul_le_mul h1 h2 (by positivity) (by positivity)
          _ = ((0.987 - 0.009 * θ) ^ 2 * (1 + 0.5 * θ)) * Real.exp (-(2 / 5 : ℝ) * θ) := by ring
          _ ≤ ((0.995 : ℝ) ^ 2 * Real.exp (0.4 * θ)) * Real.exp (-(2 / 5 : ℝ) * θ) :=
              mul_le_mul_of_nonneg_right (hpoly.trans (mul_le_mul_of_nonneg_left hexp_ge
                (by norm_num))) (Real.exp_pos _).le
          _ = (0.995 : ℝ) ^ 2 * (Real.exp (0.4 * θ) * Real.exp (-(2 / 5 : ℝ) * θ)) := by ring
          _ = (0.995 : ℝ) ^ 2 := by
              rw [← Real.exp_add, show 0.4 * θ + -(2 / 5 : ℝ) * θ = 0 by ring, Real.exp_zero,
                mul_one]
      simpa using le_of_sq_le_sq hsq_final (by norm_num)
    · have hk3' : 3 ≤ k := by omega
      have hck1 := sincCk_le_of_three_le hk3'
      have hck2 := sincCk_le_of_three_le (by omega : 3 ≤ k + 1)
      have hck_am : sincCk k ^ (1 - θ) * sincCk (k + 1) ^ θ ≤ 0.978 := by
        have h1 : sincCk k ^ (1 - θ) ≤ (0.978 : ℝ) ^ (1 - θ) :=
          Real.rpow_le_rpow (sincCk_nonneg k (by omega)) hck1 (by linarith)
        have h2 : sincCk (k + 1) ^ θ ≤ (0.978 : ℝ) ^ θ :=
          Real.rpow_le_rpow (sincCk_nonneg (k + 1) (by omega)) hck2 hθ_nn
        have hk1_nn : 0 ≤ sincCk (k + 1) ^ θ :=
          Real.rpow_nonneg (sincCk_nonneg (k + 1) (by omega)) _
        refine (mul_le_mul h1 h2 hk1_nn (by positivity)).trans_eq ?_
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 0.978), sub_add_cancel, Real.rpow_one]
      have hamgm : R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ) ≤ 49 / 48 := by
        have hR2 : R / 2 = k + θ := by dsimp [θ]; ring
        have hgm : (k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ ≤
            (1 - θ) * (k : ℝ)⁻¹ + θ * ((k : ℝ) + 1)⁻¹ :=
          Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ_nn (by positivity)
            (by positivity) (by ring)
        refine (mul_le_mul_of_nonneg_left hgm (by positivity)).trans ?_
        rw [hR2]
        have hid : ((k : ℝ) + θ) * ((1 - θ) * (k : ℝ)⁻¹ + θ * ((k : ℝ) + 1)⁻¹) =
            1 + θ * (1 - θ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
          field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < k + 1)]; ring
        rw [hid]
        have hθ4 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (θ - 1 / 2)]
        have hk3_r : (3 : ℝ) ≤ k := by exact_mod_cast hk3'
        have hkk : (12 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk3_r]
        have hdiv : θ * (1 - θ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (1 / 4 : ℝ) / 12 :=
          div_le_div₀ (by norm_num) hθ4 (by norm_num) hkk
        linarith
      have hsqrt_le : Real.sqrt (R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ)) ≤
          Real.sqrt (49 / 48) := Real.sqrt_le_sqrt hamgm
      have hnum : (0.978 : ℝ) * Real.sqrt (49 / 48) ≤ 0.995 := by
        have hsq : ((0.978 : ℝ) * Real.sqrt (49 / 48)) ^ 2 ≤ (0.995 : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
        exact le_of_sq_le_sq hsq (by norm_num)
      exact (mul_le_mul hck_am hsqrt_le (by positivity) (by norm_num)).trans hnum
  · push Not at hlt
    have hR16 : (16 : ℝ) ≤ R := (le_div_iff₀ hn₀_pos).mpr (by exact_mod_cast hlt)
    have hk8 : 8 ≤ k := Nat.le_floor (by linarith)
    have hck1 := sincCk_le_of_eight_le hk8
    have hck2 := sincCk_le_of_eight_le (by omega : 8 ≤ k + 1)
    have hck_am : sincCk k ^ (1 - θ) * sincCk (k + 1) ^ θ ≤ 0.9773 := by
      have h1 : sincCk k ^ (1 - θ) ≤ (0.9773 : ℝ) ^ (1 - θ) :=
        Real.rpow_le_rpow (sincCk_nonneg k (by omega)) hck1 (by linarith)
      have h2 : sincCk (k + 1) ^ θ ≤ (0.9773 : ℝ) ^ θ :=
        Real.rpow_le_rpow (sincCk_nonneg (k + 1) (by omega)) hck2 hθ_nn
      have hk1_nn : 0 ≤ sincCk (k + 1) ^ θ :=
        Real.rpow_nonneg (sincCk_nonneg (k + 1) (by omega)) _
      refine (mul_le_mul h1 h2 hk1_nn (by positivity)).trans_eq ?_
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 0.9773), sub_add_cancel, Real.rpow_one]
    have hamgm : R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ) ≤ 289 / 288 := by
      have hR2 : R / 2 = k + θ := by dsimp [θ]; ring
      have hgm : (k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ ≤
          (1 - θ) * (k : ℝ)⁻¹ + θ * ((k : ℝ) + 1)⁻¹ :=
        Real.geom_mean_le_arith_mean2_weighted (by linarith) hθ_nn (by positivity)
          (by positivity) (by ring)
      refine (mul_le_mul_of_nonneg_left hgm (by positivity)).trans ?_
      rw [hR2]
      have hid : ((k : ℝ) + θ) * ((1 - θ) * (k : ℝ)⁻¹ + θ * ((k : ℝ) + 1)⁻¹) =
          1 + θ * (1 - θ) / ((k : ℝ) * ((k : ℝ) + 1)) := by
        field_simp [hk_pos.ne', (by positivity : (0 : ℝ) < k + 1)]; ring
      rw [hid]
      have hθ4 : θ * (1 - θ) ≤ 1 / 4 := by nlinarith only [sq_nonneg (θ - 1 / 2)]
      have hk8_r : (8 : ℝ) ≤ k := by exact_mod_cast hk8
      have hkk : (72 : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith only [hk8_r]
      have hdiv : θ * (1 - θ) / ((k : ℝ) * ((k : ℝ) + 1)) ≤ (1 / 4 : ℝ) / 72 :=
        div_le_div₀ (by norm_num) hθ4 (by norm_num) hkk
      linarith
    have hsqrt_le : Real.sqrt (R / 2 * ((k : ℝ)⁻¹ ^ (1 - θ) * ((k : ℝ) + 1)⁻¹ ^ θ)) ≤
        Real.sqrt (289 / 288) := Real.sqrt_le_sqrt hamgm
    have hnum : (0.9773 : ℝ) * Real.sqrt (289 / 288) ≤ 0.9790 := by
      have hsq : ((0.9773 : ℝ) * Real.sqrt (289 / 288)) ^ 2 ≤ (0.9790 : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact le_of_sq_le_sq hsq (by norm_num)
    exact (mul_le_mul hck_am hsqrt_le (by positivity) (by norm_num)).trans hnum


end Papers.arxiv_2208_09534

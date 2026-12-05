module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gordon W. Semenoff, "Boundary
   ferromagnetism in zigzag edged graphene", arXiv:2211.09282, https://arxiv.org/abs/2211.09282,
   DOI: https://doi.org/10.1063/5.0135165. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.CircleIntegral
public import Papers.arxiv_2211_09282.Wavefunctions
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Lebesgue Completeness Relations and Appendix B Cauchy Evaluation

Exact Lebesgue completeness relations on $\Omega^+$,
Appendix B full-Brillouin-zone deficit formula, and unit-circle Cauchy integral
and trigonometric evaluation for Gordon W. Semenoff, *Boundary Ferromagnetism
in Zigzag Edged Graphene*, *J. Math. Phys.* 64, 072301 (2023) (`arXiv:2211.09282v1`).

Continuum quadratic bulk contractions (–, Erratum 4a) and discrete
cylinder edge-projector contractions are formalized in
`Papers.arxiv_2211_09282.Contractions`.

## Main declarations

* `integrableOn_completeness_B`, `integrableOn_completeness_A`,
  `integrableOn_completeness_AB`, `integrableOn_edgeWaveA_mul_star`:
  Lebesgue integrability on $\Omega^+$ and `edgeK2Zone`.
* `completeness_B`, `completeness_B_zero_left`: $B$-sublattice
  completeness on $\Omega^+$ for columns $1 \le n, n'$, plus vanishing at $n = 0$.
* `completeness_AB`: vanishing off-diagonal $A$–$B$ completeness integral on
  $\Omega^+$.
* `completeness_A_deficit_eq`, `circleIntegral_rational_trig`,
  `intervalIntegral_rational_trig`, `completeness_A`: Appendix B
  full-zone deficit reduction, Cauchy unit-circle evaluation, and $A$-sublattice completeness
  with the zero-energy edge band on `edgeK2Zone`.

## Source correspondence

* Completeness relations – (lines 281–295): `completeness_B`,
  `completeness_B_zero_left`, `completeness_A`, `completeness_AB`.
* Appendix B ,  (lines 809–859): `completeness_A_deficit_eq`,
  `circleIntegral_rational_trig`, `intervalIntegral_rational_trig`.

## Formalization Notes

None (see `Wavefunctions.lean` for Erratum 1 and `Contractions.lean` for Erratum 4a).
-/

@[expose] public section

namespace Papers.arxiv_2211_09282

open scoped InnerProductSpace Real
open MeasureTheory

/-! ### 1. Measure-theoretic and integrability helpers -/

private lemma intervalIntegral_brillouin_k1_exp_sub (d : ℤ) :
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi / 3),
        (Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))) +
          Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))) =
      if d = 0 then (4 * Real.pi / 3 : ℂ) else 0 := by
  have hhalf := intervalIntegral.integral_comp_neg
    (fun k₁ : ℝ ↦ Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))
    (a := 0) (b := 2 * Real.pi / 3)
  rw [neg_zero, show -(2 * Real.pi / 3) = -2 * Real.pi / 3 by ring] at hhalf
  have hneg_eq :
      (fun k₁ : ℝ ↦ Complex.exp (Complex.I * (((-k₁ : ℝ) : ℂ) * (3 / 2 * (d : ℤ) : ℂ)))) =
      fun k₁ : ℝ ↦ Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))) := by
    ext k₁; congr 1; push_cast; ring
  have hint_pos : IntervalIntegrable
      (fun k₁ : ℝ ↦ Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))
      volume 0 (2 * Real.pi / 3) := (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_neg : IntervalIntegrable
      (fun k₁ : ℝ ↦ Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))
      volume 0 (2 * Real.pi / 3) := (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint_left : IntervalIntegrable
      (fun k₁ : ℝ ↦ Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))
      volume (-2 * Real.pi / 3) 0 := (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hint_pos hint_neg, ← hneg_eq, hhalf, add_comm,
    intervalIntegral.integral_add_adjacent_intervals hint_left hint_pos]
  by_cases hd : d = 0
  · subst hd; rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]; simp; ring
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hd)]
    have hne : Complex.I * (3 / 2 * (d : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (mul_ne_zero (by norm_num) (Int.cast_ne_zero.2 hd))
    have hmul_comm : (fun x : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) * (3 / 2 * (d : ℤ) : ℂ)))) =
        fun x : ℝ ↦ Complex.exp ((Complex.I * (3 / 2 * (d : ℂ))) * (x : ℂ)) := by
      ext x; congr 1; ring
    rw [hmul_comm, integral_exp_mul_complex hne]
    have harg : Complex.I * (3 / 2 * (d : ℂ)) * ((2 * Real.pi / 3 : ℝ) : ℂ) =
        Complex.I * (3 / 2 * (d : ℂ)) * ((-2 * Real.pi / 3 : ℝ) : ℂ) +
          (d : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private lemma norm_bulkWaveB_le (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    ‖bulkWaveB k m n‖ ≤ 2 / Real.sqrt (2 * brillouinVolume) := by
  rw [bulkWaveB_def, norm_mul, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_real, Real.norm_eq_abs]
  have hexp1 : ‖Complex.exp (Complex.I * ((k 1 : ℂ) * (siteB m n 1 : ℂ)))‖ = 1 := by
    rw [show Complex.I * ((k 1 : ℂ) * (siteB m n 1 : ℂ)) =
        ((k 1 * siteB m n 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  rw [hexp1, mul_one]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)

private lemma norm_bulkWavePosA_le (k : EuclideanSpace ℝ (Fin 2)) (m n : ℤ) :
    ‖bulkWavePosA k m n‖ ≤ 2 / Real.sqrt (2 * brillouinVolume) := by
  by_cases hk : structureFactor k = 0
  · rw [bulkWavePosA_of_structureFactor_eq_zero hk, norm_zero]; positivity
  · rw [bulkWavePosA_def, norm_mul, norm_div, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Complex.norm_I, mul_one]
    have hexp1 : ‖Complex.exp (Complex.I * ((k 1 : ℂ) * (siteA m n 1 : ℂ)))‖ = 1 := by
      rw [show Complex.I * ((k 1 : ℂ) * (siteA m n 1 : ℂ)) =
          ((k 1 * siteA m n 1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I]
    rw [hexp1, one_div]
    have hnorm_pos : 0 < ‖structureFactor k‖ := norm_pos_iff.2 hk
    have hu1 : ‖Complex.exp (Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
        (structureFactor k / ‖structureFactor k‖)‖ = 1 := by
      rw [norm_mul,
        show Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ)) =
          ((k 0 * siteA m n 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos hnorm_pos, div_self hnorm_pos.ne']
    have hu2 : ‖Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
        (star (structureFactor k) / ‖structureFactor k‖)‖ = 1 := by
      rw [norm_mul]
      have hexp0 : ‖Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ)))‖ = 1 := by
        rw [show -Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ)) =
            ((-(k 0 * siteA m n 0) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [hexp0, one_mul, norm_div, norm_star, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hnorm_pos, div_self hnorm_pos.ne']
    have hsub : ‖Complex.exp (Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
        (structureFactor k / ‖structureFactor k‖) -
        Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
          (star (structureFactor k) / ‖structureFactor k‖)‖ ≤ 2 := by
      calc
        ‖_ - _‖ ≤ ‖Complex.exp (Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
            (structureFactor k / ‖structureFactor k‖)‖ +
            ‖Complex.exp (-Complex.I * ((k 0 : ℂ) * (siteA m n 0 : ℂ))) *
              (star (structureFactor k) / ‖structureFactor k‖)‖ := norm_sub_le _ _
        _ = 2 := by rw [hu1, hu2]; norm_num
    calc
      (Real.sqrt (2 * brillouinVolume))⁻¹ * ‖_‖
        ≤ (Real.sqrt (2 * brillouinVolume))⁻¹ * 2 := by gcongr
      _ = 2 / Real.sqrt (2 * brillouinVolume) := by ring

private lemma continuous_structureFactor : Continuous structureFactor := by
  have heq : structureFactor = fun k ↦
      Complex.exp (-Complex.I * (k 0 : ℂ)) +
        Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
    ext k; exact structureFactor_eq_real_cos k
  rw [heq]
  have hc0 : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ k 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ k 1) := PiLp.continuous_apply 2 _ 1
  fun_prop

private lemma continuousOn_bulkWavePosA (m n : ℤ) :
    ContinuousOn (fun k : EuclideanSpace ℝ (Fin 2) ↦ bulkWavePosA k m n)
      {k | 0 < k 0 ∧ k 0 < 2 * Real.pi / 3} := by
  intro k hk
  refine ContinuousAt.continuousWithinAt ?_
  have hS_ne : structureFactor k ≠ 0 := structureFactor_ne_zero_of_mem_Ioo hk.1 hk.2
  have hc0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) := PiLp.continuous_apply 2 _ 1
  have hnorm_ne : (‖structureFactor k‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hS_ne)
  have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (q 1 * siteA m n 1)) /
        (Real.sqrt (2 * brillouinVolume) * Complex.I)) k :=
    Continuous.continuousAt (by fun_prop)
  have hnorm_cont : Continuous (fun q : EuclideanSpace ℝ (Fin 2) ↦ (‖structureFactor q‖ : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_norm.comp continuous_structureFactor)
  have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (q 0 * siteA m n 0)) *
        (structureFactor q / ‖structureFactor q‖)) k :=
    (Continuous.continuousAt (by fun_prop)).mul
      (continuous_structureFactor.continuousAt.div hnorm_cont.continuousAt hnorm_ne)
  have h3 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * (q 0 * siteA m n 0)) *
        (star (structureFactor q) / ‖structureFactor q‖)) k :=
    (Continuous.continuousAt (by fun_prop)).mul
      ((Complex.continuous_conj.comp continuous_structureFactor).continuousAt.div
        hnorm_cont.continuousAt hnorm_ne)
  have h123 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (q 1 * siteA m n 1)) /
          (Real.sqrt (2 * brillouinVolume) * Complex.I) *
        (Complex.exp (Complex.I * (q 0 * siteA m n 0)) *
            (structureFactor q / ‖structureFactor q‖) -
          Complex.exp (-Complex.I * (q 0 * siteA m n 0)) *
            (star (structureFactor q) / ‖structureFactor q‖))) k :=
    h1.mul (h2.sub h3)
  simpa only [bulkWavePosA_def] using h123

private lemma volume_brillouinHalfZone_ne_top : volume brillouinHalfZone ≠ ⊤ := by
  have hvol : volume.real brillouinHalfZone = brillouinVolume / 2 := volume_real_brillouinHalfZone
  intro htop
  rw [Measure.real, htop, ENNReal.toReal_top] at hvol
  linarith [brillouinVolume_pos]

private lemma volume_brillouinZone_ne_top : volume brillouinZone ≠ ⊤ := by
  have hvol : volume.real brillouinZone = brillouinVolume := volume_real_brillouinZone
  intro htop
  rw [Measure.real, htop, ENNReal.toReal_top] at hvol
  linarith [brillouinVolume_pos]

private lemma volume_k0_eq_zero (c : ℝ) :
    volume {k : EuclideanSpace ℝ (Fin 2) | k 0 = c} = 0 := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).symm
  have he_apply : ∀ p : ℝ × ℝ, e.symm p = vec2 p.1 p.2 := fun p ↦ by
    have h0 : (e.symm p) 0 = p.1 := rfl
    have h1 : (e.symm p) 1 = p.2 := rfl
    rw [← vec2_eta (e.symm p), h0, h1]
  have hpre : e.symm ⁻¹' {k : EuclideanSpace ℝ (Fin 2) | k 0 = c} =
      ({c} : Set ℝ) ×ˢ Set.univ := by
    ext ⟨x, y⟩; simp [he_apply]
  have hm : MeasurableSet ({k : EuclideanSpace ℝ (Fin 2) | k 0 = c}) :=
    (measurableSet_singleton c).preimage (PiLp.continuous_apply 2 _ 0).measurable
  rw [← hmp.measure_preimage hm.nullMeasurableSet, hpre, Measure.volume_eq_prod,
    Measure.prod_prod, Real.volume_singleton, zero_mul]

private lemma ae_k0_mem_Ioo_brillouinHalfZone :
    ∀ᵐ k ∂(volume.restrict brillouinHalfZone), k 0 ∈ Set.Ioo 0 (2 * Real.pi / 3) := by
  rw [ae_restrict_iff' measurableSet_brillouinHalfZone]
  have h0 : ∀ᵐ k : EuclideanSpace ℝ (Fin 2) ∂volume, k 0 ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact volume_k0_eq_zero 0
  refine h0.mono fun k hk0 hk ↦ ?_
  rw [mem_brillouinHalfZone] at hk
  exact ⟨lt_of_le_of_ne hk.1.1 hk0.symm, hk.1.2⟩

private lemma ae_k0_mem_Ioo_abs_brillouinZone :
    ∀ᵐ k ∂(volume.restrict brillouinZone),
      (0 < k 0 ∧ k 0 < 2 * Real.pi / 3) ∨ (-2 * Real.pi / 3 < k 0 ∧ k 0 < 0) := by
  rw [ae_restrict_iff' measurableSet_brillouinZone]
  have h0 : ∀ᵐ k : EuclideanSpace ℝ (Fin 2) ∂volume, k 0 ≠ 0 := by
    rw [ae_iff]; simp only [not_not]; exact volume_k0_eq_zero 0
  have htop : ∀ᵐ k : EuclideanSpace ℝ (Fin 2) ∂volume, k 0 ≠ 2 * Real.pi / 3 := by
    rw [ae_iff]; simp only [not_not]; exact volume_k0_eq_zero (2 * Real.pi / 3)
  refine (h0.and htop).mono fun k ⟨hk0, hktop⟩ hk ↦ ?_
  rw [mem_brillouinZone] at hk
  rcases lt_or_gt_of_ne hk0 with hneg | hpos
  · exact Or.inr ⟨hk.1.1, hneg⟩
  · exact Or.inl ⟨hpos, lt_of_le_of_ne hk.1.2 hktop⟩

private lemma aesm_brillouinHalfZone_of_continuousOn_open {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContinuousOn f {k | 0 < k 0 ∧ k 0 < 2 * Real.pi / 3}) :
    AEStronglyMeasurable f (volume.restrict brillouinHalfZone) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := {k | 0 < k 0 ∧ k 0 < 2 * Real.pi / 3}
  have hU_open : IsOpen U := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have hm_f : Measurable (Set.indicator U f) := by
    have hp := hf.measurable_piecewise continuous_zero.continuousOn hU_open.measurableSet
    have heq : Set.indicator U f = U.piecewise f 0 := by
      ext k; by_cases hk : k ∈ U <;> simp [Set.piecewise, hk]
    rw [heq]; exact hp
  refine hm_f.aestronglyMeasurable.congr ?_
  refine ae_k0_mem_Ioo_brillouinHalfZone.mono fun k hk ↦ ?_
  have hkU : k ∈ U := hk
  exact Set.indicator_of_mem hkU f

private lemma aesm_brillouinZone_of_continuousOn_open {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : ContinuousOn f
      {k | (0 < k 0 ∧ k 0 < 2 * Real.pi / 3) ∨ (-2 * Real.pi / 3 < k 0 ∧ k 0 < 0)}) :
    AEStronglyMeasurable f (volume.restrict brillouinZone) := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {k | (0 < k 0 ∧ k 0 < 2 * Real.pi / 3) ∨ (-2 * Real.pi / 3 < k 0 ∧ k 0 < 0)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)).union
      (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0))
  have hm_f : Measurable (Set.indicator U f) := by
    have hp := hf.measurable_piecewise continuous_zero.continuousOn hU_open.measurableSet
    have heq : Set.indicator U f = U.piecewise f 0 := by
      ext k; by_cases hk : k ∈ U <;> simp [Set.piecewise, hk]
    rw [heq]; exact hp
  refine hm_f.aestronglyMeasurable.congr ?_
  refine ae_k0_mem_Ioo_abs_brillouinZone.mono fun k hk ↦ ?_
  have hkU : k ∈ U := hk
  exact Set.indicator_of_mem hkU f

/-- Exact Lebesgue integrability of `bulkWavePosB * star bulkWavePosB + bulkWaveNegB *
star bulkWaveNegB` over `brillouinHalfZone`. -/
theorem integrableOn_completeness_B (m n m' n' : ℤ) :
    IntegrableOn (fun k ↦
      bulkWavePosB k m n * star (bulkWavePosB k m' n') +
        bulkWaveNegB k m n * star (bulkWaveNegB k m' n')) brillouinHalfZone volume := by
  have hc : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦
      bulkWavePosB k m n * star (bulkWavePosB k m' n') +
        bulkWaveNegB k m n * star (bulkWaveNegB k m' n')) := by
    have hcb : ∀ a b : ℤ, Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ bulkWaveB k a b) := by
      intro a b
      have hc0 : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ k 0) := PiLp.continuous_apply 2 _ 0
      have hc1 : Continuous (fun k : EuclideanSpace ℝ (Fin 2) ↦ k 1) := PiLp.continuous_apply 2 _ 1
      simp only [bulkWaveB_def]
      fun_prop
    simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveNegB_eq_bulkWaveB]
    exact ((hcb m n).mul (Complex.continuous_conj.comp (hcb m' n'))).add
      ((hcb m n).mul (Complex.continuous_conj.comp (hcb m' n')))
  refine Measure.integrableOn_of_bounded volume_brillouinHalfZone_ne_top hc.aestronglyMeasurable
    (M := 2 * (2 / Real.sqrt (2 * brillouinVolume)) ^ 2) ?_
  refine ae_of_all _ fun k ↦ ?_
  simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveNegB_eq_bulkWaveB]
  have h1 := norm_bulkWaveB_le k m n
  have h2 := norm_bulkWaveB_le k m' n'
  calc
    ‖bulkWaveB k m n * star (bulkWaveB k m' n') + bulkWaveB k m n * star (bulkWaveB k m' n')‖
      ≤ ‖bulkWaveB k m n * star (bulkWaveB k m' n')‖ +
          ‖bulkWaveB k m n * star (bulkWaveB k m' n')‖ := norm_add_le _ _
    _ = 2 * (‖bulkWaveB k m n‖ * ‖bulkWaveB k m' n'‖) := by rw [norm_mul, norm_star]; ring
    _ ≤ 2 * (2 / Real.sqrt (2 * brillouinVolume) * (2 / Real.sqrt (2 * brillouinVolume))) := by
        gcongr
    _ = 2 * (2 / Real.sqrt (2 * brillouinVolume)) ^ 2 := by ring

/-- Exact Lebesgue integrability of `bulkWavePosA * star bulkWavePosA` over `brillouinHalfZone`. -/
theorem integrableOn_bulkWavePosA_mul_star (m n m' n' : ℤ) :
    IntegrableOn (fun k ↦ bulkWavePosA k m n * star (bulkWavePosA k m' n'))
      brillouinHalfZone volume := by
  have haesm : AEStronglyMeasurable
      (fun k : EuclideanSpace ℝ (Fin 2) ↦ bulkWavePosA k m n * star (bulkWavePosA k m' n'))
      (volume.restrict brillouinHalfZone) :=
    aesm_brillouinHalfZone_of_continuousOn_open
      ((continuousOn_bulkWavePosA m n).mul
        (Complex.continuous_conj.comp_continuousOn (continuousOn_bulkWavePosA m' n')))
  refine ⟨haesm, .restrict_of_bounded (C := (2 / Real.sqrt (2 * brillouinVolume)) ^ 2)
    volume_brillouinHalfZone_ne_top.lt_top (ae_of_all _ fun k ↦ ?_)⟩
  have h1 := norm_bulkWavePosA_le k m n
  have h2 := norm_bulkWavePosA_le k m' n'
  rw [norm_mul, norm_star, sq]
  exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)

/-- Exact Lebesgue integrability of `bulkWavePosA * star bulkWavePosA + bulkWaveNegA *
star bulkWaveNegA` over `brillouinHalfZone`. -/
theorem integrableOn_completeness_A (m n m' n' : ℤ) :
    IntegrableOn (fun k ↦
      bulkWavePosA k m n * star (bulkWavePosA k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegA k m' n')) brillouinHalfZone volume := by
  have heq : (fun k ↦
      bulkWavePosA k m n * star (bulkWavePosA k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegA k m' n')) =
      fun k ↦ 2 * (bulkWavePosA k m n * star (bulkWavePosA k m' n')) := by
    ext k; simp only [bulkWaveNegA_eq_neg_bulkWavePosA, RCLike.star_def, map_neg, neg_mul,
      mul_neg, neg_neg]; ring
  rw [heq]
  exact (integrableOn_bulkWavePosA_mul_star m n m' n').const_mul 2

/-- Exact Lebesgue integrability of `bulkWavePosA * star bulkWavePosB + bulkWaveNegA *
star bulkWaveNegB` over `brillouinHalfZone`. -/
theorem integrableOn_completeness_AB (m n m' n' : ℤ) :
    IntegrableOn (fun k ↦
      bulkWavePosA k m n * star (bulkWavePosB k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegB k m' n')) brillouinHalfZone volume := by
  have heq : (fun k ↦
      bulkWavePosA k m n * star (bulkWavePosB k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegB k m' n')) = fun _ ↦ (0 : ℂ) := by
    ext k
    simp only [bulkWaveNegA_eq_neg_bulkWavePosA, bulkWaveNegB_eq_bulkWavePosB, neg_mul,
      add_neg_cancel]
  rw [heq]
  exact integrableOn_zero

/-- Exact Lebesgue integrability of `edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')` over
`edgeK2Zone`. -/
theorem integrableOn_edgeWaveA_mul_star (m : ℤ) (n : ℕ) (m' : ℤ) (n' : ℕ) :
    IntegrableOn (fun k₂ ↦ edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')) edgeK2Zone volume := by
  have hmeas : Measurable (fun k₂ : ℝ ↦ edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')) := by
    have hm_single : ∀ a : ℤ, ∀ b : ℕ, Measurable (fun k₂ : ℝ ↦ edgeWaveA k₂ a b) := fun a b ↦ by
      have hs : MeasurableSet {k₂ : ℝ | |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1} :=
        measurableSet_lt (by fun_prop) measurable_const
      simpa only [edgeWaveA_def] using Measurable.ite hs (by fun_prop) measurable_const
    exact (hm_single m n).mul (Complex.continuous_conj.measurable.comp (hm_single m' n'))
  have hne_top : volume edgeK2Zone ≠ ⊤ := by
    rw [edgeK2Zone_def, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
  have hbound_sq :
      ∀ (k₂ : ℝ) (a : ℤ) (b : ℕ), ‖edgeWaveA k₂ a b‖ ^ 2 ≤ Real.sqrt 3 / (2 * Real.pi) := by
    intro k₂ a b
    by_cases h : |2 * Real.cos (Real.sqrt 3 * k₂ / 2)| < 1
    · rw [norm_sq_edgeWaveA_of_lt h a b]
      have h1 : 1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2 ≤ 1 := by
        linarith [sq_nonneg (2 * Real.cos (Real.sqrt 3 * k₂ / 2))]
      have hq_nn : 0 ≤ 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2 := by positivity
      have hq_lt : 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2 < 1 := by
        have h' := (sq_lt_one_iff_abs_lt_one _).2 h; nlinarith
      have hpow_le : (4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) ^ b ≤ 1 :=
        pow_le_one₀ hq_nn hq_lt.le
      calc
        Real.sqrt 3 / (2 * Real.pi) * (1 - 4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) *
            (4 * Real.cos (Real.sqrt 3 * k₂ / 2) ^ 2) ^ b
          ≤ Real.sqrt 3 / (2 * Real.pi) * 1 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left h1 (by positivity)) hpow_le
              (pow_nonneg hq_nn _) (by positivity)
        _ = Real.sqrt 3 / (2 * Real.pi) := by ring
    · rw [edgeWaveA_of_not_lt h, norm_zero, zero_pow two_ne_zero]; positivity
  refine Measure.integrableOn_of_bounded hne_top hmeas.aestronglyMeasurable
    (M := Real.sqrt 3 / (2 * Real.pi)) ?_
  refine ae_of_all _ fun k₂ ↦ ?_
  rw [norm_mul, norm_star]
  have h1 := hbound_sq k₂ m n
  have h2 := hbound_sq k₂ m' n'
  nlinarith [sq_nonneg (‖edgeWaveA k₂ m n‖ - ‖edgeWaveA k₂ m' n'‖)]

/-! ### 2. Completeness on the B sublattice and off-diagonal A-B sector -/

private lemma integral_cos_k1_exp_k2_siteB (m m' d : ℤ) :
    (∫ k₁ in (0 : ℝ)..(2 * Real.pi / 3),
        (Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))) +
          Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (d : ℤ) : ℂ))))) *
      (∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
        Complex.exp (Complex.I *
          (((Real.sqrt 3 * (m - m' : ℤ) - Real.sqrt 3 / 2 * (d : ℤ) : ℝ) : ℂ) * (k₂ : ℂ)))) =
      if m = m' ∧ d = 0 then (brillouinVolume : ℂ) else 0 := by
  rw [intervalIntegral_brillouin_k1_exp_sub d]
  by_cases hd : d = 0
  · subst hd
    rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
    simp only [Int.cast_zero, mul_zero, sub_zero, and_true]
    by_cases hm : m = m'
    · subst hm
      rw [ite_eq_left_iff.2 (fun h ↦ absurd rfl h)]
      simp only [sub_self, Int.cast_zero, mul_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero, intervalIntegral.integral_const, Complex.real_smul]
      have hsqrt : (Real.sqrt 3 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
      rw [brillouinVolume_def]; push_cast; field_simp [hsqrt]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hm)]
      have hsqrt_ne : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
      have hne : Complex.I * ((Real.sqrt 3 * ((m - m' : ℤ) : ℝ) : ℝ) : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero
          (Complex.ofReal_ne_zero.2 (mul_ne_zero hsqrt_ne (Int.cast_ne_zero.2 (sub_ne_zero.2 hm))))
      have hmul_comm : (fun k₂ : ℝ ↦
          Complex.exp (Complex.I * (((Real.sqrt 3 * (m - m' : ℤ) : ℝ) : ℂ) * (k₂ : ℂ)))) =
          fun k₂ : ℝ ↦ Complex.exp
            ((Complex.I * ((Real.sqrt 3 * ((m - m' : ℤ) : ℝ) : ℝ) : ℂ)) * (k₂ : ℂ)) := by
        ext k₂; congr 1; ring
      rw [hmul_comm, integral_exp_mul_complex hne]
      have harg : Complex.I * ((Real.sqrt 3 * ((m - m' : ℤ) : ℝ) : ℝ) : ℂ) *
          ((4 * Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) =
          Complex.I * ((Real.sqrt 3 * ((m - m' : ℤ) : ℝ) : ℝ) : ℂ) *
            ((-2 * Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) +
            ((m - m' : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [Complex.ofReal_ne_zero.2 hsqrt_ne]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div,
        mul_zero]
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hd), ite_eq_right_iff.2 (fun h ↦ absurd h.2 hd),
      zero_mul]

/-- **Completeness relation `(\ref{c1})` on the $B$ sublattice**:
for all active half-plane columns $1 \le n, n'$ and $m, m' \in \mathbb{Z}$,
$$\int_{\Omega^+} \bigl[\phi^{(+)}(k; B(m, n))\phi^{(+)*}(k; B(m', n')) +
\phi^{(-)}(k; B(m, n))\phi^{(-)*}(k; B(m', n'))\bigr]\, d^2k = \delta_{m,m'}\delta_{n,n'}.$$ -/
theorem completeness_B {m m' n n' : ℤ} (_hn : 1 ≤ n) (_hn' : 1 ≤ n') :
    (∫ k in brillouinHalfZone,
        (bulkWavePosB k m n * star (bulkWavePosB k m' n') +
          bulkWaveNegB k m n * star (bulkWaveNegB k m' n'))) =
      if m = m' ∧ n = n' then 1 else 0 := by
  rw [setIntegral_brillouinHalfZone (integrableOn_completeness_B m n m' n')]
  have hsqrt_ne : (Real.sqrt (2 * brillouinVolume) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [brillouinVolume_pos]))
  have hbr_ne : (brillouinVolume : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 brillouinVolume_ne_zero
  let A : ℝ → ℂ := fun k₁ ↦
    Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (n - n' : ℤ) : ℂ))) +
      Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (n - n' : ℤ) : ℂ)))
  let B : ℝ → ℂ := fun k₁ ↦
    Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (n + n' : ℤ) : ℂ))) +
      Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (n + n' : ℤ) : ℂ)))
  let C : ℝ → ℂ := fun k₂ ↦
    Complex.exp (Complex.I *
      (((Real.sqrt 3 * (m - m' : ℤ) - Real.sqrt 3 / 2 * (n - n' : ℤ) : ℝ) : ℂ) * (k₂ : ℂ)))
  have hintegrand : ∀ k₁ k₂ : ℝ,
      bulkWavePosB (vec2 k₁ k₂) m n * star (bulkWavePosB (vec2 k₁ k₂) m' n') +
        bulkWaveNegB (vec2 k₁ k₂) m n * star (bulkWaveNegB (vec2 k₁ k₂) m' n') =
      (1 / (brillouinVolume : ℂ) * (A k₁ - B k₁)) * C k₂ := fun k₁ k₂ ↦ by
    simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveNegB_eq_bulkWaveB, bulkWaveB_def,
      vec2_zero_apply, vec2_one_apply, RCLike.star_def, map_mul, map_div₀, Complex.conj_ofReal,
      map_ofNat]
    have hexp_conj :
        (starRingEnd ℂ) (Complex.exp (Complex.I * ((k₂ : ℂ) * (siteB m' n' 1 : ℂ)))) =
          Complex.exp (-Complex.I * ((k₂ : ℂ) * (siteB m' n' 1 : ℂ))) := by
      rw [← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
    rw [hexp_conj, Complex.ofReal_sin, Complex.ofReal_sin, Complex.sin, Complex.sin,
      siteB_zero_apply, siteB_zero_apply, siteB_one_apply, siteB_one_apply]
    have hsq : ((Real.sqrt (2 * brillouinVolume) : ℝ) : ℂ) ^ 2 =
        ((2 * brillouinVolume : ℝ) : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [brillouinVolume_pos])]
    have hk2 : Complex.exp (Complex.I * ((k₂ : ℂ) *
          (Real.sqrt 3 * (m : ℂ) - Real.sqrt 3 / 2 * (n : ℂ)))) *
        Complex.exp (-Complex.I * ((k₂ : ℂ) *
          (Real.sqrt 3 * (m' : ℂ) - Real.sqrt 3 / 2 * (n' : ℂ)))) = C k₂ := by
      dsimp [C]; rw [← Complex.exp_add]; congr 1; push_cast; ring
    have hsin_prod :
        (Complex.exp (-((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)) *
          (Complex.exp (-((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) -
            Complex.exp (((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I)) =
        -(A k₁ - B k₁) := by
      have hc1 : Complex.exp (((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (n - n' : ℤ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hc2 : Complex.exp (-((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (n - n' : ℤ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hc3 : Complex.exp (((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (Complex.I * ((k₁ : ℂ) * (3 / 2 * (n + n' : ℤ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hc4 : Complex.exp (-((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) *
          Complex.exp (-((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) =
          Complex.exp (-Complex.I * ((k₁ : ℂ) * (3 / 2 * (n + n' : ℤ) : ℂ))) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      dsimp [A, B]; linear_combination -(hc1 + hc2 - hc3 - hc4)
    push_cast
    set s1 := Complex.exp (-((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((k₁ * (3 / 2 * (n : ℝ)) : ℝ) : ℂ) * Complex.I)
    set s2 := Complex.exp (-((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I) -
      Complex.exp (((k₁ * (3 / 2 * (n' : ℝ)) : ℝ) : ℂ) * Complex.I)
    set e2 := Complex.exp (Complex.I * ((k₂ : ℂ) *
      (Real.sqrt 3 * (m : ℂ) - Real.sqrt 3 / 2 * (n : ℂ))))
    set e2' := Complex.exp (-Complex.I * ((k₂ : ℂ) *
      (Real.sqrt 3 * (m' : ℂ) - Real.sqrt 3 / 2 * (n' : ℂ))))
    have hsimp : (2 / (Real.sqrt (2 * brillouinVolume) : ℂ) * e2 * (s1 * Complex.I / 2)) *
          (2 / (Real.sqrt (2 * brillouinVolume) : ℂ) * e2' * (s2 * Complex.I / 2)) +
        (2 / (Real.sqrt (2 * brillouinVolume) : ℂ) * e2 * (s1 * Complex.I / 2)) *
          (2 / (Real.sqrt (2 * brillouinVolume) : ℂ) * e2' * (s2 * Complex.I / 2)) =
        (1 / (brillouinVolume : ℂ) * (-(s1 * s2))) * (e2 * e2') := by
      field_simp [hsqrt_ne, hbr_ne]; rw [hsq, Complex.I_sq]; push_cast; ring
    have hsin1 : (Complex.exp (-((k₁ : ℂ) * (3 / 2 * (n : ℂ))) * Complex.I) -
        Complex.exp ((k₁ : ℂ) * (3 / 2 * (n : ℂ)) * Complex.I)) = s1 := by
      dsimp [s1]; push_cast; rfl
    have hsin2 : (Complex.exp (-((k₁ : ℂ) * (3 / 2 * (n' : ℂ))) * Complex.I) -
        Complex.exp ((k₁ : ℂ) * (3 / 2 * (n' : ℂ)) * Complex.I)) = s2 := by
      dsimp [s2]; push_cast; rfl
    rw [hsin1, hsin2, hsimp, hsin_prod, hk2, neg_neg]
  simp_rw [hintegrand, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const]
  have hA_int : IntervalIntegrable A volume 0 (2 * Real.pi / 3) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hB_int : IntervalIntegrable B volume 0 (2 * Real.pi / 3) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hA_int hB_int,
    show ∫ k₁ in (0 : ℝ)..(2 * Real.pi / 3), B k₁ = 0 from by
      have h := intervalIntegral_brillouin_k1_exp_sub (n + n')
      simpa [B, show n + n' ≠ 0 by omega] using h,
    sub_zero, mul_assoc, integral_cos_k1_exp_k2_siteB m m' (n - n')]
  by_cases hmn : m = m' ∧ n = n'
  · have h1 : m = m' ∧ n - n' = 0 := ⟨hmn.1, sub_eq_zero.2 hmn.2⟩
    rw [ite_eq_left_iff.2 (fun h ↦ absurd h1 h), ite_eq_left_iff.2 (fun h ↦ absurd hmn h),
      one_div_mul_cancel hbr_ne]
  · have h1 : ¬(m = m' ∧ n - n' = 0) := fun h ↦ hmn ⟨h.1, sub_eq_zero.1 h.2⟩
    rw [ite_eq_right_iff.2 (fun h ↦ absurd h h1), ite_eq_right_iff.2 (fun h ↦ absurd h hmn),
      mul_zero]

/-- At the Dirichlet boundary $n = 0$, the $B$-sublattice completeness integral vanishes. -/
theorem completeness_B_zero_left (m m' n' : ℤ) :
    (∫ k in brillouinHalfZone,
        (bulkWavePosB k m 0 * star (bulkWavePosB k m' n') +
          bulkWaveNegB k m 0 * star (bulkWaveNegB k m' n'))) = 0 := by
  simp only [bulkWavePosB_eq_bulkWaveB, bulkWaveNegB_eq_bulkWaveB, bulkWaveB_zero_right, zero_mul,
    add_zero, integral_zero]

/-- **Completeness relation `(\ref{c3})` (off-diagonal $A$–$B$ sector)**:
for all $m, m', n, n' \in \mathbb{Z}$,
$$\int_{\Omega^+} \bigl[\phi^{(+)}(k; A(m, n))\phi^{(+)*}(k; B(m', n')) +
\phi^{(-)}(k; A(m, n))\phi^{(-)*}(k; B(m', n'))\bigr]\, d^2k = 0.$$ -/
theorem completeness_AB (m n m' n' : ℤ) :
    (∫ k in brillouinHalfZone,
        (bulkWavePosA k m n * star (bulkWavePosB k m' n') +
          bulkWaveNegA k m n * star (bulkWaveNegB k m' n'))) = 0 := by
  have hzero : (fun k : EuclideanSpace ℝ (Fin 2) ↦
      bulkWavePosA k m n * star (bulkWavePosB k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegB k m' n')) = fun _ ↦ 0 := by
    ext k
    simp only [bulkWaveNegA_eq_neg_bulkWavePosA, bulkWaveNegB_eq_bulkWavePosB, neg_mul,
      add_neg_cancel]
  rw [hzero, integral_zero]

/-! ### 3. Appendix B: Full-Brillouin-zone deficit formula and Cauchy evaluation -/

private lemma real_inner_eq_coord (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma structureFactor_mul_conj_eq_norm_sq (k : EuclideanSpace ℝ (Fin 2)) :
    structureFactor k * star (structureFactor k) = (‖structureFactor k‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma integrableOn_brillouinZone_exp_deficit (m n m' n' : ℤ) :
    IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (brillouinVolume : ℂ)) *
        (Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k))))
      brillouinZone volume := by
  have hcontOn : ContinuousOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (brillouinVolume : ℂ)) *
        (Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k))))
      {k | (0 < k 0 ∧ k 0 < 2 * Real.pi / 3) ∨ (-2 * Real.pi / 3 < k 0 ∧ k 0 < 0)} := by
    intro k hk
    have hS_ne : structureFactor k ≠ 0 := by
      rcases hk with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact structureFactor_ne_zero_of_mem_Ioo h1 h2
      · have hne := structureFactor_ne_zero_of_mem_Ioo (k := vec2 (-k 0) (k 1))
          (by rw [vec2_zero_apply]; linarith) (by rw [vec2_zero_apply]; linarith)
        rw [structureFactor_reflect_x] at hne
        exact fun h ↦ hne (by rw [h, star_zero])
    have hstar_ne : star (structureFactor k) ≠ 0 := star_ne_zero.2 hS_ne
    refine ContinuousAt.continuousWithinAt ?_
    have hd : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        structureFactor q / star (structureFactor q)) k :=
      continuous_structureFactor.continuousAt.div
        (Complex.continuous_conj.comp continuous_structureFactor).continuousAt hstar_ne
    have h1 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (⟪q, siteA m n - siteA m' n'⟫_ℝ : ℂ))) k :=
      Continuous.continuousAt (by fun_prop)
    have h2 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (⟪q, vec2 (siteA m n 0 + siteA m' n' 0)
          (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ))) k :=
      Continuous.continuousAt (by fun_prop)
    have h12 : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪q, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪q, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
              (structureFactor q / star (structureFactor q)))) k :=
      continuousAt_const.mul (h1.sub (h2.mul hd))
    exact h12
  refine ⟨aesm_brillouinZone_of_continuousOn_open hcontOn,
    .restrict_of_bounded (C := 2 / brillouinVolume) volume_brillouinZone_ne_top.lt_top
      (ae_of_all _ fun k ↦ ?_)⟩
  have hexp_norm : ∀ v : EuclideanSpace ℝ (Fin 2),
      ‖Complex.exp (Complex.I * (⟪k, v⟫_ℝ : ℂ))‖ = 1 := fun v ↦ by
    rw [show Complex.I * (⟪k, v⟫_ℝ : ℂ) = (⟪k, v⟫_ℝ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  have hS_norm : ‖structureFactor k / star (structureFactor k)‖ ≤ 1 := by
    by_cases hS : structureFactor k = 0
    · rw [hS, zero_div, norm_zero]; norm_num
    · rw [norm_div, norm_star, div_self (norm_ne_zero_iff.2 hS)]
  rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos brillouinVolume_pos]
  have hle : ‖Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
        (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
        (structureFactor k / star (structureFactor k))‖ ≤ 2 := by
    calc
      ‖_ - _‖ ≤ ‖Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ))‖ +
          ‖Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
            (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k))‖ := norm_sub_le _ _
      _ = ‖Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ))‖ +
          ‖Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
            (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ))‖ *
            ‖structureFactor k / star (structureFactor k)‖ := by rw [norm_mul]
      _ ≤ 1 + 1 * 1 := by rw [hexp_norm, hexp_norm]; gcongr
      _ = 2 := by norm_num
  have hvol_nn : 0 ≤ 1 / brillouinVolume := div_nonneg zero_le_one brillouinVolume_pos.le
  calc
    1 / brillouinVolume * ‖_‖ ≤ 1 / brillouinVolume * 2 := mul_le_mul_of_nonneg_left hle hvol_nn
    _ = 2 / brillouinVolume := by ring

private lemma structureFactor_div_star_eq_ratio (k : EuclideanSpace ℝ (Fin 2)) :
    (Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
        Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) /
      (Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
        ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) =
      Complex.exp (Complex.I * (2 * (k 0 : ℂ))) *
        (structureFactor k / star (structureFactor k)) := by
  have hS := structureFactor_eq_real_cos k
  have hstar : star (structureFactor k) =
      Complex.exp (Complex.I * (k 0 : ℂ)) +
        Complex.exp (-Complex.I * ((k 0 : ℂ) / 2)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
    rw [← structureFactor_reflect_x, structureFactor_eq_real_cos, vec2_zero_apply, vec2_one_apply]
    simp [mul_neg, neg_div]
  have hnum : Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
      Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
        ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) =
      Complex.exp (Complex.I * (5 / 2 * (k 0 : ℂ))) * structureFactor k := by
    rw [hS, mul_add]
    have h1 : Complex.exp (Complex.I * (5 / 2 * (k 0 : ℂ))) *
        Complex.exp (-Complex.I * (k 0 : ℂ)) =
        Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * (5 / 2 * (k 0 : ℂ))) *
        (Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
      rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
    rw [h1, h2]
  have hden : Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
      ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) =
      Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) * star (structureFactor k) := by
    rw [hstar, mul_add]
    have h1 : Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) * Complex.exp (Complex.I * (k 0 : ℂ)) =
        Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (Complex.I * ((k 0 : ℂ) / 2)) *
        (Complex.exp (-Complex.I * ((k 0 : ℂ) / 2)) *
          ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) =
        ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ) := by
      rw [← mul_assoc, ← Complex.exp_add,
        show Complex.I * ((k 0 : ℂ) / 2) + -Complex.I * ((k 0 : ℂ) / 2) = 0 by ring,
        Complex.exp_zero, one_mul]
    rw [h1, h2]
  rw [hnum, hden, mul_div_mul_comm, ← Complex.exp_sub]
  congr 1; congr 1; ring

private lemma deficit_integrand_pair_eq (m n m' n' : ℤ) {k₁ k₂ : ℝ}
    (hk1 : k₁ ∈ Set.Ioo 0 (2 * Real.pi / 3)) :
    (1 / (brillouinVolume : ℂ)) *
        (Complex.exp (Complex.I * (⟪vec2 k₁ k₂, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪vec2 k₁ k₂, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor (vec2 k₁ k₂) / star (structureFactor (vec2 k₁ k₂)))) +
      (1 / (brillouinVolume : ℂ)) *
        (Complex.exp (Complex.I * (⟪vec2 (-k₁) k₂, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪vec2 (-k₁) k₂, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor (vec2 (-k₁) k₂) / star (structureFactor (vec2 (-k₁) k₂)))) =
      bulkWavePosA (vec2 k₁ k₂) m n * star (bulkWavePosA (vec2 k₁ k₂) m' n') +
        bulkWaveNegA (vec2 k₁ k₂) m n * star (bulkWaveNegA (vec2 k₁ k₂) m' n') := by
  have hS_ne : structureFactor (vec2 k₁ k₂) ≠ 0 :=
    structureFactor_ne_zero_of_mem_Ioo
      (by rw [vec2_zero_apply]; exact hk1.1) (by rw [vec2_zero_apply]; exact hk1.2)
  have hnorm : (‖structureFactor (vec2 k₁ k₂)‖ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hS_ne)
  have hstar_ne : star (structureFactor (vec2 k₁ k₂)) ≠ 0 := star_ne_zero.2 hS_ne
  set S : ℂ := structureFactor (vec2 k₁ k₂)
  set Ss : ℂ := star S
  set nS : ℂ := (‖S‖ : ℂ)
  have hSSs : S * Ss = nS ^ 2 := structureFactor_mul_conj_eq_norm_sq (vec2 k₁ k₂)
  have hrefl_S : structureFactor (vec2 (-k₁) k₂) / star (structureFactor (vec2 (-k₁) k₂)) =
      Ss / S := by
    have hr := structureFactor_reflect_x (vec2 k₁ k₂)
    rw [vec2_zero_apply, vec2_one_apply] at hr; rw [hr, star_star]
  rw [hrefl_S]
  simp only [bulkWaveNegA_eq_neg_bulkWavePosA, RCLike.star_def, map_neg, neg_mul, mul_neg,
    neg_neg, bulkWavePosA_def, vec2_zero_apply, vec2_one_apply]
  have hsq : ((Real.sqrt (2 * brillouinVolume) : ℝ) : ℂ) ^ 2 =
      ((2 * brillouinVolume : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith [brillouinVolume_pos])]
  have hbr_ne : (brillouinVolume : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 brillouinVolume_ne_zero
  have hsqrt_ne : ((Real.sqrt (2 * brillouinVolume) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by linarith [brillouinVolume_pos]))
  have hstar_y :
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((k₂ : ℂ) * (siteA m' n' 1 : ℂ)))) =
        Complex.exp (-Complex.I * ((k₂ : ℂ) * (siteA m' n' 1 : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hstar_x1 :
      (starRingEnd ℂ) (Complex.exp (Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ)))) =
        Complex.exp (-Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  have hstar_x2 :
      (starRingEnd ℂ) (Complex.exp (-(Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ))))) =
        Complex.exp (Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ))) := by
    rw [← Complex.exp_conj]; congr 1
    simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_neg]
  rw [map_mul, map_div₀, map_sub, map_mul, map_mul, map_mul, map_div₀, map_div₀,
    Complex.conj_ofReal, Complex.conj_I, hstar_y, hstar_x1, hstar_x2,
    show (starRingEnd ℂ) S = Ss from rfl, show (starRingEnd ℂ) Ss = S from star_star S]
  set eY : ℂ := Complex.exp (Complex.I * ((k₂ : ℂ) * (siteA m n 1 : ℂ)))
  set eY' : ℂ := Complex.exp (-Complex.I * ((k₂ : ℂ) * (siteA m' n' 1 : ℂ)))
  set eX : ℂ := Complex.exp (Complex.I * ((k₁ : ℂ) * (siteA m n 0 : ℂ)))
  set emX : ℂ := Complex.exp (-Complex.I * ((k₁ : ℂ) * (siteA m n 0 : ℂ)))
  set eX' : ℂ := Complex.exp (Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ)))
  set emX' : ℂ := Complex.exp (-Complex.I * ((k₁ : ℂ) * (siteA m' n' 0 : ℂ)))
  have he1 : Complex.exp (Complex.I * (⟪vec2 k₁ k₂, siteA m n - siteA m' n'⟫_ℝ : ℂ)) =
      eY * eY' * eX * emX' := by
    rw [real_inner_eq_coord, PiLp.sub_apply, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
    dsimp [eY, eY', eX, emX']; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he2 : Complex.exp (Complex.I * (⟪vec2 (-k₁) k₂, siteA m n - siteA m' n'⟫_ℝ : ℂ)) =
      eY * eY' * emX * eX' := by
    rw [real_inner_eq_coord, PiLp.sub_apply, PiLp.sub_apply, vec2_zero_apply, vec2_one_apply]
    dsimp [eY, eY', emX, eX']; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he3 : Complex.exp (Complex.I * (⟪vec2 k₁ k₂, vec2 (siteA m n 0 + siteA m' n' 0)
        (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) =
      eY * eY' * eX * eX' := by
    rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply]
    dsimp [eY, eY', eX, eX']; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have he4 : Complex.exp (Complex.I * (⟪vec2 (-k₁) k₂, vec2 (siteA m n 0 + siteA m' n' 0)
        (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) =
      eY * eY' * emX * emX' := by
    rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, vec2_zero_apply, vec2_one_apply]
    dsimp [eY, eY', emX, emX']; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hemX_def : Complex.exp (-(Complex.I * ((k₁ : ℂ) * (siteA m n 0 : ℂ)))) = emX := by
    dsimp [emX]; congr 1; ring
  have hnS_conj : (starRingEnd ℂ) (‖S‖ : ℂ) = nS := Complex.conj_ofReal _
  have hS_def : structureFactor (vec2 k₁ k₂) = S := rfl
  have hnS_def : (‖structureFactor (vec2 k₁ k₂)‖ : ℂ) = nS := rfl
  rw [he1, he2, he3, he4, hemX_def, hnS_conj, hS_def, hnS_def]
  have hden : (↑√(2 * brillouinVolume) * Complex.I) *
      (↑√(2 * brillouinVolume) * -Complex.I) = 2 * (brillouinVolume : ℂ) := by
    calc
      (↑√(2 * brillouinVolume) * Complex.I) * (↑√(2 * brillouinVolume) * -Complex.I)
        = -(↑√(2 * brillouinVolume) ^ 2 * Complex.I ^ 2) := by ring
      _ = 2 * (brillouinVolume : ℂ) := by rw [hsq, Complex.I_sq]; push_cast; ring
  have h1 : (S / nS) * (Ss / nS) = 1 := by
    rw [div_mul_div_comm, hSSs, ← sq, div_self (pow_ne_zero 2 hnorm)]
  have h2 : (S / nS) * (S / nS) = S / Ss := by
    rw [div_mul_div_comm, ← sq, ← sq, ← hSSs, sq, mul_div_mul_left _ _ hS_ne]
  have h3 : (Ss / nS) * (Ss / nS) = Ss / S := by
    rw [div_mul_div_comm, ← sq, ← sq, ← hSSs, sq, mul_div_mul_right _ _ hstar_ne]
  have hprod : (eX * (S / nS) - emX * (Ss / nS)) * (emX' * (Ss / nS) - eX' * (S / nS)) =
      (eX * emX' + emX * eX') - eX * eX' * (S / Ss) - emX * emX' * (Ss / S) := by
    linear_combination eX * emX' * h1 + emX * eX' * h1 - eX * eX' * h2 - emX * emX' * h3
  calc
    1 / (brillouinVolume : ℂ) * (eY * eY' * eX * emX' - eY * eY' * eX * eX' * (S / Ss)) +
        1 / (brillouinVolume : ℂ) * (eY * eY' * emX * eX' - eY * eY' * emX * emX' * (Ss / S))
      = 2 * ((eY * eY' / (2 * (brillouinVolume : ℂ))) *
          ((eX * emX' + emX * eX') - eX * eX' * (S / Ss) - emX * emX' * (Ss / S))) := by ring
    _ = 2 * ((eY * eY' / ((↑√(2 * brillouinVolume) * Complex.I) *
          (↑√(2 * brillouinVolume) * -Complex.I))) *
          ((eX * (S / nS) - emX * (Ss / nS)) * (emX' * (Ss / nS) - eX' * (S / nS)))) := by
        rw [hden, hprod]
    _ = eY / (↑√(2 * brillouinVolume) * Complex.I) * (eX * (S / nS) - emX * (Ss / nS)) *
          (eY' / (↑√(2 * brillouinVolume) * -Complex.I) * (emX' * (Ss / nS) - eX' * (S / nS))) +
        eY / (↑√(2 * brillouinVolume) * Complex.I) * (eX * (S / nS) - emX * (Ss / nS)) *
          (eY' / (↑√(2 * brillouinVolume) * -Complex.I) * (emX' * (Ss / nS) - eX' * (S / nS))) := by
        ring

private lemma integrableOn_brillouinProd {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : IntegrableOn g brillouinZone volume) :
    IntegrableOn (fun p : ℝ × ℝ ↦ g (vec2 p.1 p.2))
      (Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) ×ˢ
        Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)))
      volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
    (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  have hmp : MeasurePreserving e.symm volume volume :=
    ((MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))).symm
  have he_apply : ∀ p : ℝ × ℝ, e.symm p = vec2 p.1 p.2 := fun p ↦ by
    have h0 : (e.symm p) 0 = p.1 := rfl
    have h1 : (e.symm p) 1 = p.2 := rfl
    rw [← vec2_eta (e.symm p), h0, h1]
  have hpre : e.symm ⁻¹' brillouinZone =
      Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3) ×ˢ
        Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) := by
    ext ⟨x, y⟩; simp [he_apply]
  have hcomp := (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).2 hg
  rw [hpre] at hcomp
  refine hcomp.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioc.prod measurableSet_Ioc)
  simp [he_apply]

/-- **Appendix B identity `(\ref{comp})`**:
for all $m, m' \in \mathbb{Z}$ and $n, n' \in \mathbb{N}$,
$$\int_{\Omega^+} \bigl[\phi^{(+)}(k; A(m, n))\phi^{(+)*}(k; A(m', n')) +
\phi^{(-)}(k; A(m, n))\phi^{(-)*}(k; A(m', n'))\bigr]\, d^2k =
\delta_{m,m'}\delta_{n,n'} - \text{deficit}.$$ -/
theorem completeness_A_deficit_eq (m m' : ℤ) (n n' : ℕ) :
    (∫ k in brillouinHalfZone,
        (bulkWavePosA k m n * star (bulkWavePosA k m' n') +
          bulkWaveNegA k m n * star (bulkWaveNegA k m' n'))) =
      (if m = m' ∧ n = n' then (1 : ℂ) else 0) -
        (1 / (brillouinVolume : ℂ)) *
          ∫ k in brillouinZone,
            Complex.exp (Complex.I * ((k 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
              Complex.exp (Complex.I * ((3 / 2 * k 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
              ((Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
                  Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
                    ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) /
                (Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
                  ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ))) := by
  have hint_half := integrableOn_completeness_A m (n : ℤ) m' (n' : ℤ)
  have hint_full := integrableOn_brillouinZone_exp_deficit m n m' n'
  let f : EuclideanSpace ℝ (Fin 2) → ℂ := fun k ↦
    (1 / (brillouinVolume : ℂ)) *
      (Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
        Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
            (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
          (structureFactor k / star (structureFactor k)))
  have h1 : (∫ k in brillouinHalfZone,
      (bulkWavePosA k m n * star (bulkWavePosA k m' n') +
        bulkWaveNegA k m n * star (bulkWaveNegA k m' n'))) =
      ∫ k in brillouinZone, f k := by
    rw [setIntegral_brillouinHalfZone hint_half, setIntegral_brillouinZone hint_full]
    have hcomp_prod := integrableOn_brillouinProd hint_full
    have hi_bounds : ∀ a b : ℝ, -2 * Real.pi / 3 ≤ a → a ≤ b → b ≤ 2 * Real.pi / 3 →
        IntervalIntegrable (fun k₁ ↦
          ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
            f (vec2 k₁ k₂)) volume a b := by
      intro a b ha hab hb
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      have hsub : IntegrableOn (fun p : ℝ × ℝ ↦ f (vec2 p.1 p.2))
          (Set.Ioc a b ×ˢ
            Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)))
          volume := hcomp_prod.mono_set (Set.prod_mono_left (Set.Ioc_subset_Ioc ha hb))
      rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsub
      have hp := hsub.integral_prod_left
      rw [← IntegrableOn] at hp
      exact hp.congr_fun (fun k₁ _ ↦ (intervalIntegral.integral_of_le edgeK2Zone_le).symm)
        measurableSet_Ioc
    have hi1 := hi_bounds (-2 * Real.pi / 3) 0 le_rfl (by linarith [Real.pi_pos]) (by positivity)
    have hi2 := hi_bounds 0 (2 * Real.pi / 3) (by linarith [Real.pi_pos]) (by positivity) le_rfl
    have hi2_neg : IntervalIntegrable (fun k₁ ↦
        ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
          f (vec2 (-k₁) k₂)) volume 0 (2 * Real.pi / 3) := by
      have hneg := hi_bounds (-2 * Real.pi / 3) 0 le_rfl (by linarith [Real.pi_pos]) (by positivity)
      rw [show (-2 * Real.pi / 3 : ℝ) = -(2 * Real.pi / 3) by ring,
        show (0 : ℝ) = -0 by ring] at hneg
      have hneg' := ((IntervalIntegrable.iff_comp_neg).1 hneg).symm
      simpa only [neg_neg] using hneg'
    have hcomp_neg := intervalIntegral.integral_comp_neg
      (fun k₁ ↦ ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
        f (vec2 k₁ k₂)) (a := 0) (b := 2 * Real.pi / 3)
    rw [neg_zero, show -(2 * Real.pi / 3) = -2 * Real.pi / 3 by ring] at hcomp_neg
    rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← hcomp_neg, add_comm,
      ← intervalIntegral.integral_add hi2 hi2_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have h0_ae : ∀ᵐ k₁ ∂volume, k₁ ≠ 0 ∧ k₁ ≠ 2 * Real.pi / 3 := by
      rw [ae_iff]; simp only [not_and, not_not]
      refine measure_mono_null (fun x hx ↦ ?_)
        (measure_union_null (Real.volume_singleton (a := (0 : ℝ)))
          (Real.volume_singleton (a := 2 * Real.pi / 3)))
      rcases eq_or_ne x 0 with h0 | h0
      · exact Or.inl h0
      · exact Or.inr (hx h0)
    refine h0_ae.mono fun k₁ ⟨hk0, hktop⟩ hk1_mem ↦ ?_
    rw [Set.uIoc_of_le (by positivity)] at hk1_mem
    have hk1_ioo : k₁ ∈ Set.Ioo 0 (2 * Real.pi / 3) :=
      ⟨hk1_mem.1, lt_of_le_of_ne hk1_mem.2 hktop⟩
    have hcont_S_k2 : ∀ c : ℝ, (0 < c ∧ c < 2 * Real.pi / 3) ∨ (-2 * Real.pi / 3 < c ∧ c < 0) →
        Continuous (fun k₂ : ℝ ↦ f (vec2 c k₂)) := fun c hc ↦ by
      have hS_c : ∀ k₂ : ℝ, structureFactor (vec2 c k₂) ≠ 0 := fun k₂ ↦ by
        rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact structureFactor_ne_zero_of_mem_Ioo
            (by rw [vec2_zero_apply]; exact h1) (by rw [vec2_zero_apply]; exact h2)
        · have hne := structureFactor_ne_zero_of_mem_Ioo (k := vec2 (-c) k₂)
            (by rw [vec2_zero_apply]; linarith) (by rw [vec2_zero_apply]; linarith)
          have hr := structureFactor_reflect_x (vec2 c k₂)
          rw [vec2_zero_apply, vec2_one_apply] at hr; rw [hr] at hne
          exact fun h ↦ hne (by rw [h, star_zero])
      have hS_cont : Continuous (fun k₂ : ℝ ↦ structureFactor (vec2 c k₂)) := by
        have heq : (fun k₂ : ℝ ↦ structureFactor (vec2 c k₂)) = fun k₂ ↦
            Complex.exp (-Complex.I * (c : ℂ)) +
              Complex.exp (Complex.I * ((c : ℂ) / 2)) *
                ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) := by
          ext k₂; rw [structureFactor_eq_real_cos, vec2_zero_apply, vec2_one_apply]
        rw [heq]; fun_prop
      dsimp only [f]
      refine Continuous.mul continuous_const (Continuous.sub ?_ (Continuous.mul ?_ ?_))
      · have heq : (fun k₂ : ℝ ↦
            Complex.exp (Complex.I * (⟪vec2 c k₂, siteA m n - siteA m' n'⟫_ℝ : ℂ))) =
            fun k₂ ↦ Complex.exp (Complex.I *
              ((c * (siteA m n - siteA m' n') 0 + k₂ * (siteA m n - siteA m' n') 1 : ℝ) : ℂ)) := by
          ext k₂; rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply]
        rw [heq]; fun_prop
      · have heq : (fun k₂ : ℝ ↦ Complex.exp (Complex.I * (⟪vec2 c k₂,
            vec2 (siteA m n 0 + siteA m' n' 0) (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ))) =
            fun k₂ ↦ Complex.exp (Complex.I *
              ((c * (siteA m n 0 + siteA m' n' 0) +
                k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) := by
          ext k₂; rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, vec2_zero_apply,
            vec2_one_apply]
        rw [heq]; fun_prop
      · refine hS_cont.div (Complex.continuous_conj.comp hS_cont) fun k₂ ↦ ?_
        exact star_ne_zero.2 (hS_c k₂)
    have hf_int1 : IntervalIntegrable (fun k₂ : ℝ ↦ f (vec2 k₁ k₂)) volume
        (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) :=
      (hcont_S_k2 k₁ (Or.inl hk1_ioo)).intervalIntegrable _ _
    have hf_int2 : IntervalIntegrable (fun k₂ : ℝ ↦ f (vec2 (-k₁) k₂)) volume
        (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)) :=
      (hcont_S_k2 (-k₁)
        (Or.inr ⟨by linarith [hk1_ioo.2], by linarith [hk1_ioo.1]⟩)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add hf_int1 hf_int2]
    exact intervalIntegral.integral_congr fun k₂ _ ↦
      (deficit_integrand_pair_eq m (n : ℤ) m' (n' : ℤ) hk1_ioo).symm
  rw [h1]
  have hfirst : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (brillouinVolume : ℂ)) *
        Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)))
      brillouinZone volume := by
    refine Measure.integrableOn_of_bounded volume_brillouinZone_ne_top ?_
      (M := 1 / brillouinVolume) ?_
    · exact (Continuous.const_mul (by fun_prop) _).aestronglyMeasurable
    · refine ae_of_all _ fun k ↦ ?_
      rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos brillouinVolume_pos,
        show Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ) =
          (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ) * Complex.I by ring,
        Complex.norm_exp_ofReal_mul_I, mul_one]
  have hsecond : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
      (1 / (brillouinVolume : ℂ)) *
        (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
            (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
          (structureFactor k / star (structureFactor k)))) brillouinZone volume := by
    have hsub_eq : (fun k : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k)))) =
        fun k ↦ (1 / (brillouinVolume : ℂ)) *
          Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) - f k := by
      ext k; dsimp [f]; ring
    rw [hsub_eq]; exact hfirst.sub hint_full
  have hsub_f : (fun k : EuclideanSpace ℝ (Fin 2) ↦ f k) =
      fun k ↦ (1 / (brillouinVolume : ℂ)) *
        Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
        (1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k))) := by
    ext k; dsimp [f]; ring
  rw [hsub_f, integral_sub hfirst hsecond, integral_const_mul, integral_const_mul,
    integral_exp_inner_siteA_sub]
  congr 1
  · have hbr_ne : (brillouinVolume : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 brillouinVolume_ne_zero
    by_cases hmn : m = m' ∧ n = n'
    · have hmn' : m = m' ∧ (n : ℤ) = (n' : ℤ) := ⟨hmn.1, congrArg Int.ofNat hmn.2⟩
      rw [ite_eq_left_iff.2 (fun h ↦ absurd hmn' h), ite_eq_left_iff.2 (fun h ↦ absurd hmn h),
        one_div_mul_cancel hbr_ne]
    · have hmn' : ¬(m = m' ∧ (n : ℤ) = (n' : ℤ)) := fun h ↦ hmn ⟨h.1, Int.ofNat.inj h.2⟩
      rw [ite_eq_right_iff.2 (fun h ↦ absurd h hmn'), ite_eq_right_iff.2 (fun h ↦ absurd h hmn),
        mul_zero]
  · refine congrArg (fun g ↦ (1 / (brillouinVolume : ℂ)) * g) ?_
    refine setIntegral_congr_fun measurableSet_brillouinZone fun k _ ↦ ?_
    rw [structureFactor_div_star_eq_ratio]
    have hinner_eq : Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
          (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) =
        Complex.exp (Complex.I * ((k 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((3 / 2 * k 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (2 * (k 0 : ℂ))) := by
      rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, siteA_zero_apply, siteA_zero_apply,
        ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [hinner_eq]; ring

/-- **Appendix B contour integral `(\ref{comp1})` on the unit circle** $C(0, 1)$:
for any $M \in \mathbb{N}$ and $c \in \mathbb{R}$ with $|2c| \neq 1$,
$$\oint_{|z|=1} \frac{z^M (z + 2c z^2)}{z (z + 2c)}\, dz =
\begin{cases} 2\pi i (1 - 4c^2)(-2c)^M & |2c| < 1,\\ 0 & |2c| > 1. \end{cases}$$ -/
theorem circleIntegral_rational_trig (M : ℕ) {c : ℝ} (hc : |2 * c| ≠ 1) :
    (∮ z in C((0 : ℂ), (1 : ℝ)),
        z ^ M * ((z + ((2 * c : ℝ) : ℂ) * z ^ 2) / (z * (z + ((2 * c : ℝ) : ℂ))))) =
      if |2 * c| < 1 then
        (2 * Real.pi * Complex.I) * (1 - 4 * (c : ℂ) ^ 2) * (-2 * (c : ℂ)) ^ M
      else 0 := by
  set w : ℂ := -((2 * c : ℝ) : ℂ)
  have hw_sphere : w ∉ Metric.sphere (0 : ℂ) |(1 : ℝ)| := by
    rw [Metric.mem_sphere, dist_zero_right, abs_one]
    dsimp [w]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hc
  have hfn_eq : ∀ z ∈ Metric.sphere (0 : ℂ) (1 : ℝ),
      z ^ M * ((z + ((2 * c : ℝ) : ℂ) * z ^ 2) / (z * (z + ((2 * c : ℝ) : ℂ)))) =
      ((2 * c : ℝ) : ℂ) * z ^ M + (1 - 4 * (c : ℂ) ^ 2) * (z ^ M / (z - w)) := fun z hz ↦ by
    have hz_ne : z ≠ 0 := by
      intro h0; rw [Metric.mem_sphere, dist_zero_right, h0, norm_zero] at hz; norm_num at hz
    have hzw_ne : z - w ≠ 0 := sub_ne_zero.2 fun h ↦
      hw_sphere (by rw [← h, abs_one]; exact hz)
    have hzw : z + ((2 * c : ℝ) : ℂ) * z ^ 2 =
        z * (((2 * c : ℝ) : ℂ) * (z - w) + (1 - 4 * (c : ℂ) ^ 2)) := by
      dsimp [w]; push_cast; ring
    have hden : z + ((2 * c : ℝ) : ℂ) = z - w := by dsimp [w]; ring
    rw [hzw, hden, mul_div_mul_left _ _ hz_ne]
    field_simp [hzw_ne]
  rw [circleIntegral.integral_congr zero_le_one hfn_eq]
  have hci1 : CircleIntegrable (fun z : ℂ ↦ ((2 * c : ℝ) : ℂ) * z ^ M) 0 1 :=
    (Continuous.continuousOn (by fun_prop)).circleIntegrable zero_le_one
  have hci2 : CircleIntegrable (fun z : ℂ ↦ (1 - 4 * (c : ℂ) ^ 2) * (z ^ M / (z - w))) 0 1 := by
    have hcont : ContinuousOn (fun z : ℂ ↦ (1 - 4 * (c : ℂ) ^ 2) * (z ^ M / (z - w)))
        (Metric.sphere (0 : ℂ) 1) := by
      refine ContinuousOn.mul continuousOn_const
        ((continuousOn_id.pow M).div (continuousOn_id.sub continuousOn_const) fun z hz ↦ ?_)
      exact sub_ne_zero.2 fun h ↦ hw_sphere (by rw [← h, abs_one]; exact hz)
    exact hcont.circleIntegrable zero_le_one
  rw [circleIntegral.integral_add hci1 hci2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul]
  have hterm1 : (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ M) = 0 := by
    have h := circleIntegral.integral_sub_zpow_of_ne (n := (M : ℤ)) (by omega) 0 0 1
    simpa only [sub_zero, zpow_natCast] using h
  rw [hterm1, mul_zero, zero_add]
  rcases lt_or_gt_of_ne hc with hlt | hgt
  · rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt h)]
    have hw_ball : w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [w]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hlt
    have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z ^ M) (Metric.closedBall 0 1) :=
      (differentiable_pow M).differentiableOn
    have hcf := hdiff.circleIntegral_sub_inv_smul hw_ball
    have hcongr : (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ M / (z - w)) =
        ∮ z in C((0 : ℂ), (1 : ℝ)), (z - w)⁻¹ • z ^ M := by
      refine circleIntegral.integral_congr zero_le_one fun z _ ↦ ?_
      rw [smul_eq_mul, div_eq_inv_mul]
    rw [hcongr, hcf, smul_eq_mul]; dsimp [w]; push_cast; ring
  · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hgt.not_gt)]
    have hw_norm : 1 < ‖w‖ := by
      dsimp [w]; rw [norm_neg, Complex.norm_real, Real.norm_eq_abs]; exact hgt
    have hball_sub : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, z - w ≠ 0 := fun z hz heq ↦ by
      have hz1 : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hzw : z = w := sub_eq_zero.1 heq
      subst hzw; linarith
    have hc_goursat : (∮ z in C((0 : ℂ), (1 : ℝ)), z ^ M / (z - w)) = 0 := by
      refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable zero_le_one
        Set.countable_empty ?_ ?_
      · exact (continuousOn_id.pow M).div (continuousOn_id.sub continuousOn_const) hball_sub
      · intro z hz
        exact (differentiableAt_id.pow M).div (differentiableAt_id.sub_const w)
          (hball_sub z (Metric.ball_subset_closedBall hz.1))
    rw [hc_goursat, mul_zero]

/-- **Appendix B trigonometric integral `(\ref{comp1})`**:
for any $M \in \mathbb{N}$ and $c \in \mathbb{R}$ with $|2c| \neq 1$,
$$\int_{-\pi}^{\pi} e^{i M \theta} \frac{e^{i\theta} + 2c e^{2 i\theta}}{e^{i\theta} + 2c}\,
d\theta =
\begin{cases} 2\pi (1 - 4c^2)(-2c)^M & |2c| < 1,\\ 0 & |2c| > 1. \end{cases}$$ -/
theorem intervalIntegral_rational_trig (M : ℕ) {c : ℝ} (hc : |2 * c| ≠ 1) :
    (∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((M : ℝ) * θ)) *
          ((Complex.exp (Complex.I * θ) + ((2 * c : ℝ) : ℂ) * Complex.exp (2 * Complex.I * θ)) /
            (Complex.exp (Complex.I * θ) + ((2 * c : ℝ) : ℂ)))) =
      if |2 * c| < 1 then
        (2 * Real.pi : ℂ) * (1 - 4 * (c : ℂ) ^ 2) * (-2 * (c : ℂ)) ^ M
      else 0 := by
  let g : ℝ → ℂ := fun θ ↦
    Complex.exp (Complex.I * ((M : ℝ) * θ)) *
      ((Complex.exp (Complex.I * θ) + ((2 * c : ℝ) : ℂ) * Complex.exp (2 * Complex.I * θ)) /
        (Complex.exp (Complex.I * θ) + ((2 * c : ℝ) : ℂ)))
  have hper : Function.Periodic g (2 * Real.pi) := fun θ ↦ by
    dsimp [g]
    have h1 : Complex.exp (Complex.I * ((M : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((M : ℂ) * (θ : ℂ))) := by
      rw [show Complex.I * ((M : ℂ) * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
          Complex.I * ((M : ℂ) * (θ : ℂ)) + (M : ℂ) * (2 * Real.pi * Complex.I) by
          push_cast; ring, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    have h2 : Complex.exp (Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (θ : ℂ)) := by
      rw [show Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          Complex.I * (θ : ℂ) + 2 * Real.pi * Complex.I by push_cast; ring,
        Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have h3 : Complex.exp (2 * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.exp (2 * Complex.I * (θ : ℂ)) := by
      rw [show 2 * Complex.I * ((θ + 2 * Real.pi : ℝ) : ℂ) =
          2 * Complex.I * (θ : ℂ) + (2 : ℕ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, mul_one]
    rw [h1, h2, h3]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  change ∫ θ in (-Real.pi)..Real.pi, g θ = _
  rw [hshift]
  have hci := circleIntegral_rational_trig M hc
  have hcircle_eq : (∮ z in C((0 : ℂ), (1 : ℝ)),
      z ^ M * ((z + ((2 * c : ℝ) : ℂ) * z ^ 2) / (z * (z + ((2 * c : ℝ) : ℂ))))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [deriv_circleMap, smul_eq_mul, circleMap_zero, Complex.ofReal_one, one_mul]
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hz_ne : z ≠ 0 := Complex.exp_ne_zero _
    have hpow : z ^ M = Complex.exp (Complex.I * ((M : ℂ) * (θ : ℂ))) := by
      dsimp [z]; rw [← Complex.exp_nat_mul]; congr 1; ring
    have hz1 : z = Complex.exp (Complex.I * (θ : ℂ)) := by dsimp [z]; congr 1; ring
    have hz2 : z ^ 2 = Complex.exp (2 * Complex.I * (θ : ℂ)) := by
      dsimp [z]; rw [sq, ← Complex.exp_add]; congr 1; ring
    dsimp [g]
    have hpow' : Complex.exp (Complex.I * ((M : ℂ) * (θ : ℂ))) = z ^ M := hpow.symm
    rw [hpow', ← hz1, ← hz2]
    field_simp [hz_ne]
  have hmul := hcircle_eq.symm.trans hci
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [hmul]
  split_ifs <;> ring

/-- **Completeness relation `(\ref{c2})` on the $A$ sublattice**:
for all $m, m' \in \mathbb{Z}$ and $n, n' \in \mathbb{N}$,
$$\int_{\Omega^+} \bigl[\phi^{(+)}(k; A(m, n))\phi^{(+)*}(k; A(m', n')) +
\phi^{(-)}(k; A(m, n))\phi^{(-)*}(k; A(m', n'))\bigr]\, d^2k +
\int_{\mathrm{edgeK2Zone}} \phi^{(0)}(k_2; A(m, n))\phi^{(0)*}(k_2; A(m', n'))\, dk_2 =
\delta_{m,m'}\delta_{n,n'}.$$ -/
theorem completeness_A (m m' : ℤ) (n n' : ℕ) :
    (∫ k in brillouinHalfZone,
        (bulkWavePosA k m n * star (bulkWavePosA k m' n') +
          bulkWaveNegA k m n * star (bulkWaveNegA k m' n'))) +
      (∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')) =
      if m = m' ∧ n = n' then 1 else 0 := by
  rw [completeness_A_deficit_eq m m' n n']
  have hdef_int : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * ((k 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((3 / 2 * k 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
        ((Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
            Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
              ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) /
          (Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
            ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ))))
      brillouinZone volume := by
    have heq : (fun k : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * ((k 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((3 / 2 * k 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
          ((Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
              Complex.exp (Complex.I * ((3 * k 0 : ℝ) : ℂ)) *
                ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)) /
            (Complex.exp (Complex.I * ((3 / 2 * k 0 : ℝ) : ℂ)) +
              ((2 * Real.cos (Real.sqrt 3 / 2 * k 1) : ℝ) : ℂ)))) =
        fun k ↦ (brillouinVolume : ℂ) * ((1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k)))) := by
      ext k
      have hbr_ne : (brillouinVolume : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 brillouinVolume_ne_zero
      rw [structureFactor_div_star_eq_ratio]
      have hinner_eq : Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
            (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) =
          Complex.exp (Complex.I * ((k 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((3 / 2 * k 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (2 * (k 0 : ℂ))) := by
        rw [real_inner_eq_coord, vec2_zero_apply, vec2_one_apply, siteA_zero_apply,
          siteA_zero_apply, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hinner_eq]; field_simp [hbr_ne]
    rw [heq]
    have hbase := integrableOn_brillouinZone_exp_deficit m n m' n'
    have hfirst : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (brillouinVolume : ℂ)) *
          Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)))
        brillouinZone volume := by
      refine Measure.integrableOn_of_bounded volume_brillouinZone_ne_top ?_
        (M := 1 / brillouinVolume) ?_
      · exact (Continuous.const_mul (by fun_prop) _).aestronglyMeasurable
      · refine ae_of_all _ fun k ↦ ?_
        rw [norm_mul, norm_div, norm_one, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos brillouinVolume_pos,
          show Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ) =
            (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
    have hdiff : (fun k : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k)))) =
        (fun k : EuclideanSpace ℝ (Fin 2) ↦
          (1 / (brillouinVolume : ℂ)) *
            Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ))) -
          fun k : EuclideanSpace ℝ (Fin 2) ↦
            (1 / (brillouinVolume : ℂ)) *
              (Complex.exp (Complex.I * (⟪k, siteA m n - siteA m' n'⟫_ℝ : ℂ)) -
                Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
                    (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
                  (structureFactor k / star (structureFactor k))) := by
      ext k; dsimp; ring
    have hpart : IntegrableOn (fun k : EuclideanSpace ℝ (Fin 2) ↦
        (1 / (brillouinVolume : ℂ)) *
          (Complex.exp (Complex.I * (⟪k, vec2 (siteA m n 0 + siteA m' n' 0)
              (siteA m n 1 - siteA m' n' 1)⟫_ℝ : ℂ)) *
            (structureFactor k / star (structureFactor k)))) brillouinZone volume := by
      rw [hdiff]; exact hfirst.sub hbase
    exact hpart.const_mul (brillouinVolume : ℂ)
  rw [setIntegral_brillouinZone hdef_int]
  have hcomp_prod := integrableOn_brillouinProd hdef_int
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hcomp_prod
  let F : ℝ → ℝ → ℂ := fun k₁ k₂ ↦
    Complex.exp (Complex.I * ((k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
      Complex.exp (Complex.I * ((3 / 2 * k₁ * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
      ((Complex.exp (Complex.I * ((3 / 2 * k₁ : ℝ) : ℂ)) +
          Complex.exp (Complex.I * ((3 * k₁ : ℝ) : ℂ)) *
            ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ)) /
        (Complex.exp (Complex.I * ((3 / 2 * k₁ : ℝ) : ℂ)) +
          ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ)))
  have hF_int : Integrable (Function.uncurry F)
      ((volume.restrict (Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3))).prod
        (volume.restrict (Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3))
          (4 * Real.pi / (3 * Real.sqrt 3))))) := by
    convert hcomp_prod using 1
    ext p
    simp [F, Function.uncurry]
  have hswap := MeasureTheory.integral_integral_swap hF_int
  change ∫ k₁ in Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3),
      ∫ k₂ in Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)),
        F k₁ k₂ =
      ∫ k₂ in Set.Ioc (-2 * Real.pi / (3 * Real.sqrt 3)) (4 * Real.pi / (3 * Real.sqrt 3)),
        ∫ k₁ in Set.Ioc (-2 * Real.pi / 3) (2 * Real.pi / 3), F k₁ k₂ at hswap
  simp_rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] :
      -2 * Real.pi / 3 ≤ 2 * Real.pi / 3),
    ← intervalIntegral.integral_of_le edgeK2Zone_le] at hswap
  have hinner_eval : ∀ k₂ : ℝ, |2 * Real.cos (Real.sqrt 3 / 2 * k₂)| ≠ 1 →
      (∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3), F k₁ k₂) =
      (brillouinVolume : ℂ) * (edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n')) := fun k₂ hk₂ ↦ by
    have hc_pull : (fun k₁ : ℝ ↦ F k₁ k₂) = fun k₁ : ℝ ↦
        Complex.exp (Complex.I * ((k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
          (Complex.exp (Complex.I * (((n + n' : ℕ) : ℝ) * ↑(3 / 2 * k₁))) *
            ((Complex.exp (Complex.I * ↑(3 / 2 * k₁)) +
                ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) *
                  Complex.exp (2 * Complex.I * ↑(3 / 2 * k₁))) /
              (Complex.exp (Complex.I * ↑(3 / 2 * k₁)) +
                ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ)))) := by
      ext k₁; dsimp [F]
      rw [show (3 * k₁ : ℝ) = 2 * (3 / 2 * k₁) by ring,
        show 3 / 2 * k₁ * ((n + n' : ℕ) : ℝ) = ((n + n' : ℕ) : ℝ) * (3 / 2 * k₁) by ring]
      push_cast; ring_nf
    rw [hc_pull, intervalIntegral.integral_const_mul]
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun θ : ℝ ↦
        Complex.exp (Complex.I * (((n + n' : ℕ) : ℝ) * θ)) *
          ((Complex.exp (Complex.I * θ) +
              ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) *
                Complex.exp (2 * Complex.I * θ)) /
            (Complex.exp (Complex.I * θ) +
              ((2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ))))
      (show (3 / 2 : ℝ) ≠ 0 by norm_num) (a := -2 * Real.pi / 3) (b := 2 * Real.pi / 3)
    rw [show 3 / 2 * (-2 * Real.pi / 3) = -Real.pi by ring,
      show 3 / 2 * (2 * Real.pi / 3) = Real.pi by ring,
      show (3 / 2 : ℝ)⁻¹ = (2 / 3 : ℝ) by norm_num, Complex.real_smul] at hsub
    rw [hsub, intervalIntegral_rational_trig (n + n') hk₂]
    have hcos_eq : Real.sqrt 3 * k₂ / 2 = Real.sqrt 3 / 2 * k₂ := by ring
    by_cases hlt : |2 * Real.cos (Real.sqrt 3 / 2 * k₂)| < 1
    · rw [ite_eq_left_iff.2 (fun h ↦ absurd hlt h)]
      rw [edgeWaveA_of_lt (by rwa [hcos_eq]), edgeWaveA_of_lt (by rwa [hcos_eq]), hcos_eq]
      have h1m : 0 ≤ 1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2 := by
        have h' := (sq_lt_one_iff_abs_lt_one _).2 hlt; linarith
      have h2pi_pos : 0 < 2 * Real.pi / Real.sqrt 3 := by positivity
      have hsqrt_ne : (Real.sqrt 3 : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 (by norm_num))
      have hstar_exp :
          (starRingEnd ℂ) (Complex.exp (Complex.I * ((k₂ * siteA m' (n' : ℤ) 1 : ℝ) : ℂ))) =
          Complex.exp (-Complex.I * ((k₂ * siteA m' (n' : ℤ) 1 : ℝ) : ℂ)) := by
        rw [← Complex.exp_conj]; congr 1
        simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      rw [RCLike.star_def, map_mul, map_mul, map_pow, Complex.conj_ofReal, Complex.conj_ofReal,
        hstar_exp]
      have hamp :
          (((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
                Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
              ((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
                Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ)) =
            ((1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
              (2 * Real.pi / Real.sqrt 3) : ℝ) := by
        rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt h1m,
          Real.mul_self_sqrt h2pi_pos.le]
      have hexp_k2 :
          Complex.exp (Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((k₂ * siteA m' (n' : ℤ) 1 : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hpow_sum :
          ((-2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) ^ n *
            ((-2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) ^ n' =
          (-2 * (Real.cos (Real.sqrt 3 / 2 * k₂) : ℂ)) ^ (n + n') := by
        rw [pow_add]; push_cast; ring
      rw [brillouinVolume_def]
      calc
        Complex.exp (Complex.I * ((k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
            ((2 / 3 : ℝ) *
              ((2 * Real.pi : ℂ) * (1 - 4 * (Real.cos (Real.sqrt 3 / 2 * k₂) : ℂ) ^ 2) *
                (-2 * (Real.cos (Real.sqrt 3 / 2 * k₂) : ℂ)) ^ (n + n')))
          = ((4 * Real.pi / 3 * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
              (((1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
                (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
              (-2 * (Real.cos (Real.sqrt 3 / 2 * k₂) : ℂ)) ^ (n + n') *
              Complex.exp (Complex.I * ((k₂ * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) := by
              push_cast; field_simp [hsqrt_ne, Complex.ofReal_ne_zero.2 Real.pi_ne_zero]; ring
        _ = ((4 * Real.pi / 3 * (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
              (((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
                  Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
                ((-2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) ^ n *
                Complex.exp (Complex.I * ((k₂ * siteA m (n : ℤ) 1 : ℝ) : ℂ)) *
              (((Real.sqrt (1 - 4 * Real.cos (Real.sqrt 3 / 2 * k₂) ^ 2) /
                  Real.sqrt (2 * Real.pi / Real.sqrt 3) : ℝ) : ℂ) *
                ((-2 * Real.cos (Real.sqrt 3 / 2 * k₂) : ℝ) : ℂ) ^ n' *
                Complex.exp (-Complex.I * ((k₂ * siteA m' (n' : ℤ) 1 : ℝ) : ℂ)))) := by
              rw [← hamp, ← hexp_k2, ← hpow_sum]; ring
    · rw [ite_eq_right_iff.2 (fun h ↦ absurd h hlt),
        edgeWaveA_of_not_lt (by rwa [hcos_eq]), edgeWaveA_of_not_lt (by rwa [hcos_eq])]
      simp
  have hae_k2 : ∀ᵐ k₂ ∂volume, |2 * Real.cos (Real.sqrt 3 / 2 * k₂)| ≠ 1 := by
    have hcount : Set.Countable {k₂ : ℝ | |2 * Real.cos (Real.sqrt 3 / 2 * k₂)| = 1} := by
      have hsub : {k₂ : ℝ | |2 * Real.cos (Real.sqrt 3 / 2 * k₂)| = 1} ⊆
          (fun z : ℤ ↦ 2 / Real.sqrt 3 * (Real.pi / 3 + (z : ℝ) * Real.pi)) '' Set.univ ∪
          (fun z : ℤ ↦ 2 / Real.sqrt 3 * (2 * Real.pi / 3 + (z : ℝ) * Real.pi)) '' Set.univ := by
        intro k₂ hk₂
        have hsqrt_ne : (Real.sqrt 3 : ℝ) ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
        set θ := Real.sqrt 3 / 2 * k₂
        have hcos_sq : Real.cos θ = 1 / 2 ∨ Real.cos θ = -1 / 2 := by
          rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.1 hk₂ with h | h
          · left; linarith
          · right; linarith
        have hcos_eq : ∀ α : ℝ, Real.cos θ = Real.cos α →
            ∃ z : ℤ, θ = α + (z : ℝ) * (2 * Real.pi) ∨ θ = -α + (z : ℝ) * (2 * Real.pi) := by
          intro α h
          rcases Real.cos_eq_cos_iff.1 h.symm with ⟨z, hz | hz⟩
          · exact ⟨z, Or.inl (by linarith)⟩
          · exact ⟨z, Or.inr (by linarith)⟩
        rcases hcos_sq with hpos | hneg
        · rw [← Real.cos_pi_div_three] at hpos
          obtain ⟨z, hz | hz⟩ := hcos_eq (Real.pi / 3) hpos
          · left; refine ⟨2 * z, Set.mem_univ _, ?_⟩
            have hk : k₂ = 2 / Real.sqrt 3 * θ := by dsimp [θ]; field_simp [hsqrt_ne]
            rw [hk, hz]; push_cast; ring
          · right; refine ⟨2 * z - 1, Set.mem_univ _, ?_⟩
            have hk : k₂ = 2 / Real.sqrt 3 * θ := by dsimp [θ]; field_simp [hsqrt_ne]
            rw [hk, hz]; push_cast; ring
        · have h2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
              Real.cos_pi_div_three]; ring
          rw [← h2pi3] at hneg
          obtain ⟨z, hz | hz⟩ := hcos_eq (2 * Real.pi / 3) hneg
          · right; refine ⟨2 * z, Set.mem_univ _, ?_⟩
            have hk : k₂ = 2 / Real.sqrt 3 * θ := by dsimp [θ]; field_simp [hsqrt_ne]
            rw [hk, hz]; push_cast; ring
          · left; refine ⟨2 * z - 1, Set.mem_univ _, ?_⟩
            have hk : k₂ = 2 / Real.sqrt 3 * θ := by dsimp [θ]; field_simp [hsqrt_ne]
            rw [hk, hz]; push_cast; ring
      exact ((Set.countable_univ.image _).union (Set.countable_univ.image _)).mono hsub
    rw [ae_iff]; simp only [not_not]; exact hcount.measure_zero volume
  have hcongr_k2 :
      (∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
        ∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3), F k₁ k₂) =
      (brillouinVolume : ℂ) *
        ∫ k₂ in edgeK2Zone, edgeWaveA k₂ m n * star (edgeWaveA k₂ m' n') := by
    rw [edgeK2Zone_def, ← intervalIntegral.integral_of_le edgeK2Zone_le,
      ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr_ae (hae_k2.mono fun k₂ hk₂ _ ↦ hinner_eval k₂ hk₂)
  have hgoal_eq :
      (∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)),
          Complex.exp (Complex.I * (((vec2 k₁ k₂) 1 * (siteA m n 1 - siteA m' n' 1) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * ((3 / 2 * (vec2 k₁ k₂) 0 * ((n + n' : ℕ) : ℝ) : ℝ) : ℂ)) *
            ((Complex.exp (Complex.I * ((3 / 2 * (vec2 k₁ k₂) 0 : ℝ) : ℂ)) +
                Complex.exp (Complex.I * ((3 * (vec2 k₁ k₂) 0 : ℝ) : ℂ)) *
                  ((2 * Real.cos (Real.sqrt 3 / 2 * (vec2 k₁ k₂) 1) : ℝ) : ℂ)) /
              (Complex.exp (Complex.I * ((3 / 2 * (vec2 k₁ k₂) 0 : ℝ) : ℂ)) +
                ((2 * Real.cos (Real.sqrt 3 / 2 * (vec2 k₁ k₂) 1) : ℝ) : ℂ)))) =
      ∫ k₁ in (-2 * Real.pi / 3)..(2 * Real.pi / 3),
        ∫ k₂ in (-2 * Real.pi / (3 * Real.sqrt 3))..(4 * Real.pi / (3 * Real.sqrt 3)), F k₁ k₂ := by
    simp only [vec2_zero_apply, vec2_one_apply, F]
  rw [hgoal_eq, hswap, hcongr_k2]
  have hbr_ne : (brillouinVolume : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 brillouinVolume_ne_zero
  rw [← mul_assoc, one_div_mul_cancel hbr_ne, one_mul]; ring

end Papers.arxiv_2211_09282

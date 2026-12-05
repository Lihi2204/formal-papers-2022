module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Nualart, Bhargobjyoti Saikia, "Error
   Distribution Of The Euler Approximation Scheme For Stochastic Volterra Integral Equations",
   arXiv:2203.02460, https://arxiv.org/abs/2203.02460. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2203_02460.ModifiedErrorBounds

import PaperLib.Analysis.IntegralEquation.Volterra.FractionalGronwall
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Probability.Process.Predictable.Basic

/-!
# Reformed Error Equation, Proposition `propY`, Decomposed Equation `\eqref{dnr2}`, and `Lemma Hol`

Formalizes the reformed linear Volterra error equation `\eqref{reformed_error}`
(`main.tex:421–424`), `Proposition propY` (`main.tex:428–445`), the decomposed processes
$\widetilde{A}^{n,1}_t$ and $\widetilde{Y}^{n,1}_t$ satisfying `\eqref{dnr1}`–`\eqref{dnr3}`
(`main.tex:524–547`), and the $L^2$ Hölder estimates `Lemma Hol` (`\eqref{h1}`, `\eqref{h2}`,
`main.tex:1806–1833`) of Nualart–Saikia (`arXiv:2203.02460v1`). Note that `main.tex:1803, 1807`
contains the typographical shorthand `\wC_t` for $\widetilde{C}^n_t$ and `\eqref{dn3}` for
`\eqref{dnr3}`.

## Main declarations

* `Papers.«arxiv-2203.02460».IsReformedErrorSolution`, `isReformedErrorSolution_ae_eq`,
  `exists_isReformedErrorSolution`, `integral_sq_tildeY_le_unif`: well-posedness, uniform
  $L^{2k}(P)$ bounds ($k \ge 1$), and $L^2(P)$ boundedness for `\eqref{reformed_error}`.
* `Papers.«arxiv-2203.02460».tendsto_sup_integral_sq_tildeY_sub_normalizedError`:
  `Proposition propY`,
  $\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|\widetilde{Y}^n_t - Y^n_t|^2] = 0$.
* `Papers.«arxiv-2203.02460».tildeA1`, `tildeA1_ae_eq_of_mod_ae_eq`,
  `memLp_tildeA1_two_mul_and_le`, `exists_stronglyPredictable_mod_tildeA`, `tildeY1`,
  `tendsto_sup_integral_sq_tildeY1_sub_errorRemY1`, `tildeY1_eq_dnr1_ae`,
  `isGeneralVolterraSolution_tildeY1`, `integral_sq_tildeY1_le_unif`: decomposed error process
  `\eqref{dnr1}`–`\eqref{dnr3}`, uniform $L^{2k}(P)$/$L^2(P)$ estimates, and convergence to
  $Y^{n,1}_t$.
* `Papers.«arxiv-2203.02460».integral_sq_tildeA1_sub_le`, `integral_sq_tildeC_sub_le`: Appendix
  `Lemma Hol` (`\eqref{h1}`, `\eqref{h2}`).

## Source correspondence (`main.tex`, `arXiv:2203.02460v1`)

* Section 4.1 (`\eqref{reformed_error}`, `Proposition propY`, `L421–445`), Section 4.3
  (`\eqref{dnr1}`–`\eqref{dnr3}`, `L523–548`), and Appendix (`Lemma Hol`, `\eqref{h1}`–`\eqref{h2}`,
  `L1802–1834`).
-/

namespace Papers.arxiv_2203_02460

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

/-! ### 1. Private measurability, moment, and fractional Gronwall helpers -/

private lemma measurable_deriv_of_hasDerivAt {σ σ' : ℝ → ℝ} (hσ : Continuous σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) : Measurable σ' := by
  let f : ℕ → ℝ → ℝ := fun m x ↦ (σ (x + ((m + 1 : ℕ) : ℝ)⁻¹) - σ x) * ((m + 1 : ℕ) : ℝ)
  refine measurable_of_tendsto_metrizable (f := f) (fun m ↦
    (((hσ.comp (continuous_id.add continuous_const)).sub hσ).mul continuous_const).measurable)
    (tendsto_pi_nhds.mpr fun x ↦ ?_)
  have hm_atTop : Tendsto (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have h0 : Tendsto (fun m : ℕ ↦ x + ((m + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝[≠] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun m ↦ ?_⟩
    · simpa only [add_zero, Function.comp_def] using
        tendsto_const_nhds.add (tendsto_inv_atTop_zero.comp hm_atTop)
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, add_eq_left, inv_eq_zero]; positivity
  exact ((hasDerivAt_iff_tendsto_slope.mp (hσ' x)).comp h0).congr fun m ↦ by
    simp [f, slope_def_field, div_eq_mul_inv, mul_comm]

private lemma exists_nat_ge_and_mul_gt' {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (k : ℕ) :
    ∃ k₀ : ℕ, max k 1 ≤ k₀ ∧ 1 < 2 * (k₀ : ℝ) * (α + 1 / 2) := by
  have hpos : 0 < 2 * (α + 1 / 2) := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (2 * (α + 1 / 2)))
  refine ⟨max m (max k 1), le_max_right _ _, ?_⟩
  have hm_lt : 1 / (2 * (α + 1 / 2)) < ((max m (max k 1) : ℕ) : ℝ) :=
    lt_of_lt_of_le hm (by exact_mod_cast le_max_left m (max k 1))
  linarith [(div_lt_iff₀ hpos).mp hm_lt]

private lemma eLpNorm_two_toReal_sq_eq_integral_sq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {g : Ω → ℝ} (hg : MemLp g 2 P) :
    (eLpNorm g 2 P).toReal ^ 2 = ∫ ω, g ω ^ 2 ∂P := by
  have hL2 : eLpNorm g 2 P ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, g ω ^ 2 ∂P) := by
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (OfNat.ofNat_ne_zero 2)
      ENNReal.ofNat_ne_top hg.aestronglyMeasurable
    rw [ENNReal.toReal_ofNat, one_div] at he
    rw [he, ← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
    have hcongr : (fun ω ↦ ‖g ω‖ₑ ^ (2 : ℝ)) = fun ω ↦ ENNReal.ofReal (g ω ^ 2) := by
      ext ω
      rw [ENNReal.rpow_two, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _) 2,
        sq_abs]
    rw [hcongr,
      ofReal_integral_eq_lintegral_ofReal hg.integrable_sq (.of_forall fun _ ↦ sq_nonneg _)]
  rw [ENNReal.rpow_two] at hL2
  have htr := congrArg ENNReal.toReal hL2
  rwa [ENNReal.toReal_pow, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)] at htr

private lemma rpow_sq_of_nonneg {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a) ^ 2 = x ^ (2 * a) := by
  rw [← Real.rpow_two, ← Real.rpow_mul hx, mul_comm a 2]

private lemma integral_sq_add_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω + g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  have hint1 : Integrable (fun ω ↦ 2 * f ω ^ 2) P := hf.integrable_sq.const_mul 2
  have hint2 : Integrable (fun ω ↦ 2 * g ω ^ 2) P := hg.integrable_sq.const_mul 2
  have hmono := integral_mono (hf.add hg).integrable_sq (hint1.fun_add hint2) fun ω ↦ by
    dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (f ω - g ω)]
  dsimp only [Pi.add_apply] at hmono
  rwa [integral_add hint1 hint2, integral_const_mul, integral_const_mul] at hmono

private lemma integral_sq_sub_le_two_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    ∫ ω, (f ω - g ω) ^ 2 ∂P ≤ 2 * ∫ ω, f ω ^ 2 ∂P + 2 * ∫ ω, g ω ^ 2 ∂P := by
  simpa only [sub_eq_add_neg, Pi.neg_apply, neg_sq] using integral_sq_add_le_two_mul hf hg.neg

private lemma integral_sq_add3_le_three_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f g h : Ω → ℝ} (hf : MemLp f 2 P) (hg : MemLp g 2 P)
    (hh : MemLp h 2 P) :
    ∫ ω, (f ω + g ω + h ω) ^ 2 ∂P ≤
      3 * ∫ ω, f ω ^ 2 ∂P + 3 * ∫ ω, g ω ^ 2 ∂P + 3 * ∫ ω, h ω ^ 2 ∂P := by
  have hf3 : Integrable (fun ω ↦ 3 * f ω ^ 2) P := hf.integrable_sq.const_mul 3
  have hg3 : Integrable (fun ω ↦ 3 * g ω ^ 2) P := hg.integrable_sq.const_mul 3
  have hh3 : Integrable (fun ω ↦ 3 * h ω ^ 2) P := hh.integrable_sq.const_mul 3
  have hmono := integral_mono ((hf.add hg).add hh).integrable_sq
    ((hf3.fun_add hg3).fun_add hh3) fun ω ↦ by
      dsimp only [Pi.add_apply]
      nlinarith [sq_nonneg (f ω - g ω), sq_nonneg (f ω - h ω), sq_nonneg (g ω - h ω)]
  dsimp only [Pi.add_apply] at hmono
  rwa [integral_add (hf3.fun_add hg3) hh3, integral_add hf3 hg3,
    integral_const_mul, integral_const_mul, integral_const_mul] at hmono

private lemma isStronglyPredictable_deriv_comp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {X : ℝ≥0 → Ω → ℝ}
    (hX : IsStronglyPredictable ℱ X) :
    IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω)) :=
  ((measurable_deriv_of_hasDerivAt hσ.continuous hσ').comp hX.measurable).stronglyMeasurable

private lemma deriv_mul_lipschitz {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) (x a b : ℝ) :
    |σ' x * a - σ' x * b| ≤ (L : ℝ) * |a - b| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' x)) (abs_nonneg _)

private lemma sigma_comp_memLp_two_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P] {L : ℝ≥0} {σ : ℝ → ℝ}
    (hσ : LipschitzWith L σ) {U : ℝ≥0 → Ω → ℝ} (hU_pred : IsStronglyPredictable ℱ U) {s : ℝ≥0}
    (hU_lp : MemLp (U s) (2 * 1 : ℕ) P) {M : ℝ}
    (hU_le : (eLpNorm (U s) (2 * 1 : ℕ) P).toReal ≤ M) :
    MemLp (fun ω ↦ σ (U s ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (U s ω)) (2 * 1 : ℕ) P).toReal ≤ |σ 0| + (L : ℝ) * M := by
  have he := memLp_sigma_comp_and_le hσ (k := 1) le_rfl hU_pred hU_lp
  exact ⟨he.1, he.2.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hU_le L.coe_nonneg))⟩

private lemma deriv_mul_memLp_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {L : ℝ≥0} {σ σ' : ℝ → ℝ}
    (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {k : ℕ} {X U : ℝ≥0 → Ω → ℝ}
    (hσ'U_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * U s ω))
    {s : ℝ≥0} (hU_lp : MemLp (U s) (2 * k : ℕ) P) {M : ℝ}
    (hU_le : (eLpNorm (U s) (2 * k : ℕ) P).toReal ≤ M) :
    MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P).toReal ≤ (L : ℝ) * M := by
  have hsm : AEStronglyMeasurable (fun ω ↦ σ' (X s ω) * U s ω) P :=
    ((hσ'U_pred.stronglyAdapted s).mono (ℱ.le s)).aestronglyMeasurable
  have hnorm : ∀ ω, ‖σ' (X s ω) * U s ω‖ ≤ ‖((L : ℝ) • U s) ω‖ := fun ω ↦ by
    rw [Real.norm_eq_abs, abs_mul, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg L.coe_nonneg]
    exact mul_le_mul_of_nonneg_right (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) (abs_nonneg _)
  have hmem : MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P :=
    (hU_lp.const_smul (L : ℝ)).mono hsm (.of_forall hnorm)
  have hle : eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * k : ℕ) P ≤
      eLpNorm ((L : ℝ) • U s) (2 * k : ℕ) P := eLpNorm_mono hsm hnorm
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg L.coe_nonneg] at hle
  have htr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hU_lp.eLpNorm_ne_top) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal L.coe_nonneg] at htr
  exact ⟨hmem, htr.trans (mul_le_mul_of_nonneg_left hU_le L.coe_nonneg)⟩

private lemma brownianIntegrable_volterraKernel_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P) {M : ℝ}
    (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') :=
  brownianIntegrable_kernel_mul_const (measurable_volterraKernel α (t : ℝ))
    (fun _ hs ↦ by simp [volterraKernel_def, not_lt.mpr hs]) hG_pred (k := 1) le_rfl
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) (fun s hs ↦ hG_le s (hs.2.trans ht))
    (intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg)

private lemma brownianIntegrable_volterraKernel_deriv_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X U : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hU_pred : IsStronglyPredictable ℱ U)
    (hU_lp : ∀ s ≤ T, MemLp (U s) 2 P)
    {M : ℝ} (hU_le : ∀ s ≤ T, (eLpNorm (U s) 2 P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * U s ω')) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hG_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * U s ω) :=
    (isStronglyPredictable_deriv_comp hσ hσ' hX_pred).mul hU_pred
  have hbd : ∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ' (X s ω) * U s ω) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * M := fun s hs ↦
    deriv_mul_memLp_and_le hσ hσ' hG_pred (h2_eq ▸ hU_lp s hs) (h2_eq ▸ hU_le s hs)
  exact brownianIntegrable_volterraKernel_mul hα_lo hG_pred
    (fun s hs ↦ (hbd s hs).1) (fun s hs ↦ (hbd s hs).2) ht

private lemma integral_volterraKernel_sq_le {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α)
    {t T : ℝ≥0} (ht : t ≤ T) :
    ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 ≤
      (T : ℝ) ^ (2 * α + 1) / (2 * α + 1) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have heq : ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), ((t : ℝ) - s) ^ (2 * α) := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg,
      ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_of_nonneg (sub_nonneg.mpr hs.2.le),
      mul_comm 2 α]
  rw [heq, TauCeti.integral_sub_rpow (by linarith) 0 (t : ℝ), sub_zero]
  exact div_le_div_of_nonneg_right
    (Real.rpow_le_rpow t.coe_nonneg (by exact_mod_cast ht) h2α1.le) h2α1.le

private lemma memLp_volterraItoIntegral_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * k : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M)
    {t : ℝ≥0} (ht : t ≤ T) :
    MemLp (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t) (2 * k : ℕ) P ∧
    (eLpNorm (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t) (2 * k : ℕ) P).toReal ≤
      Real.sqrt (k * (2 * k - 1)) * M *
        Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) := by
  have hf_meas := measurable_volterraKernel α (t : ℝ)
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → volterraKernel α (t : ℝ) s = 0 := fun _ hs ↦ by
    simp [volterraKernel_def, not_lt.mpr hs]
  have hf_int := intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg
  refine ⟨memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc hk hf_meas hf_zero hG_pred
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) measurable_const
    (fun s hs ↦ hG_le s (hs.2.trans ht))
    (by simpa only [mul_pow] using hf_int.mul_const (M ^ 2)), ?_⟩
  exact (eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc hk hf_meas hf_zero hG_pred
    (fun s hs ↦ hG_lp s (hs.2.trans ht)) hM (fun s hs ↦ hG_le s (hs.2.trans ht)) hf_int).trans
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (integral_volterraKernel_sq_le hα_lo ht))
      (by positivity))

private lemma normalizedError_isStronglyPredictable_memLp {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    (n : ℕ) (α : ℝ) {T : ℝ≥0} {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n_pred : IsStronglyPredictable ℱ X_n) (hX_pred : IsStronglyPredictable ℱ X)
    (hX_n_lp : ∀ t ≤ T, MemLp (X_n t) 2 P) (hX_lp : ∀ t ≤ T, MemLp (X t) 2 P) :
    IsStronglyPredictable ℱ (normalizedError n α X_n X) ∧
      ∀ t ≤ T, MemLp (normalizedError n α X_n X t) 2 P := by
  have hY_eq : normalizedError n α X_n X = fun t ω ↦ (n : ℝ) ^ (α + 1 / 2) * (X_n t ω - X t ω) :=
    funext fun t ↦ funext fun ω ↦ normalizedError_apply n α X_n X t ω
  refine ⟨by rw [hY_eq]; exact (hX_n_pred.sub hX_pred).const_mul _, fun t ht ↦ ?_⟩
  have heq : normalizedError n α X_n X t = (n : ℝ) ^ (α + 1 / 2) • fun ω ↦ X_n t ω - X t ω := by
    ext ω; rw [normalizedError_apply]; rfl
  rw [heq]; exact ((hX_n_lp t ht).sub (hX_lp t ht)).const_smul _

private lemma memLp_tildeA_two_mul_and_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {X : ℝ≥0 → Ω → ℝ},
      IsVolterraSolution ℱ P hW α T X₀ σ X → ∀ t ≤ T,
        MemLp (tildeA hW n α σ X t) (2 * k : ℕ) P ∧
          (eLpNorm (tildeA hW n α σ X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨X_ref, hX_ref, _⟩ := exists_isVolterraSolution hW hc hα_lo hα_hi T X₀ hσ
  obtain ⟨M, hM_pos, hbd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX_ref hk
  refine ⟨M, hM_pos, fun {n} hn {X} hX t ht ↦ ?_⟩
  have hae_A : tildeA hW n α σ X t =ᵐ[P] tildeA hW n α σ X_ref t := by
    filter_upwards [isVolterraSolution_ae_eq hW hc hα_lo hσ hX hX_ref t ht] with ω hω
    rw [tildeA_def, tildeA_def, hω]
  obtain ⟨hmem, hle⟩ := hbd hn ht
  exact ⟨hmem.ae_eq hae_A.symm, by rwa [eLpNorm_congr_ae hae_A]⟩

private lemma deriv_mul_gridDiff_unif_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B₀ > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n → IsStronglyPredictable ℱ X →
      IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) ∧
      (∀ s ≤ T,
        MemLp (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)) (2 * k : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω))
          (2 * k : ℕ) P).toReal ≤ B₀ * (n : ℝ) ^ (-(α + 1 / 2))) := by
  obtain ⟨_, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) hk
  obtain ⟨C_g, _, hgrid⟩ :=
    eLpNorm_sub_grid_two_mul_le_of_isEulerVolterraSolution hW hc hα_lo hα_hi (T := T) X₀ hσ hk
  refine ⟨(L : ℝ) * C_g + 1, by positivity, fun {n} hn {X_n X} hX_n hX_pred ↦ ?_⟩
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)
  have hG_pred : IsStronglyPredictable ℱ G :=
    (isStronglyPredictable_deriv_comp hσ hσ' hX_pred).mul (hZ_E.sub hX_n.stronglyPredictable)
  refine ⟨hG_pred, fun s hs ↦ ?_⟩
  obtain ⟨hX_n_lp, _⟩ := hM_E hn hX_n
  have hdiff_lp := (hX_n_lp _ ((etaLeft_le n s).trans hs)).sub (hX_n_lp s hs)
  have hdiff_le : (eLpNorm (fun ω ↦ X_n (etaLeft n s) ω - X_n s ω) (2 * k : ℕ) P).toReal ≤
      C_g * (n : ℝ) ^ (-(α + 1 / 2)) := by
    rw [show (fun ω ↦ X_n (etaLeft n s) ω - X_n s ω) =
        -(fun ω ↦ X_n s ω - X_n (etaLeft n s) ω) from funext fun ω ↦ by simp, eLpNorm_neg]
    exact (hgrid hn hX_n s hs).2
  obtain ⟨hmem, hle⟩ := deriv_mul_memLp_and_le hσ hσ' hG_pred hdiff_lp hdiff_le
  refine ⟨hmem, hle.trans ?_⟩
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)

private lemma memLp_tildeC_two_mul_and_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n → IsStronglyPredictable ℱ X →
      ∀ t ≤ T, MemLp (tildeC hW n α σ' X_n X t) (2 * k : ℕ) P ∧
        (eLpNorm (tildeC hW n α σ' X_n X t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨B₀, hB₀_pos, hG_unif⟩ :=
    deriv_mul_gridDiff_unif_bd hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' hk
  let K_ker : ℝ := (T : ℝ) ^ (2 * α + 1) / (2 * α + 1)
  refine ⟨Real.sqrt (k * (2 * k - 1)) * B₀ * Real.sqrt K_ker + 1, by positivity,
    fun {n} hn {X_n X} hX_n hX_pred t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hG_pred, hG_bd⟩ := hG_unif hn hX_n hX_pred
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)
  have hbd := memLp_volterraItoIntegral_two_mul_and_le hW hc hα_lo hk hG_pred
    (fun s hs ↦ (hG_bd s hs).1) (by positivity) (fun s hs ↦ (hG_bd s hs).2) ht
  have htildeC_eq : tildeC hW n α σ' X_n X t = (n : ℝ) ^ (α + 1 / 2) •
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t := by
    ext ω; rw [tildeC_def]; rfl
  refine ⟨by rw [htildeC_eq]; exact hbd.1.const_smul _, ?_⟩
  rw [htildeC_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
    ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
  calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm _ (2 * k : ℕ) P).toReal
      ≤ (n : ℝ) ^ (α + 1 / 2) * (Real.sqrt (k * (2 * k - 1)) *
          (B₀ * (n : ℝ) ^ (-(α + 1 / 2))) * Real.sqrt K_ker) :=
        mul_le_mul_of_nonneg_left hbd.2 (Real.rpow_nonneg hn_pos.le (α + 1 / 2))
    _ = ((n : ℝ) ^ (α + 1 / 2) * (n : ℝ) ^ (-(α + 1 / 2))) *
          (Real.sqrt (k * (2 * k - 1)) * B₀ * Real.sqrt K_ker) := by ring
    _ ≤ Real.sqrt (k * (2 * k - 1)) * B₀ * Real.sqrt K_ker + 1 := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
        exact le_add_of_nonneg_right zero_le_one

private lemma isGeneralVolterraSolution_of_forcing_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {α : ℝ} {T : ℝ≥0}
    {F₁ F₂ : ℝ≥0 → Ω → ℝ} {b : ℝ≥0 → Ω → ℝ → ℝ} {Y : ℝ≥0 → Ω → ℝ}
    (hF : ∀ t ≤ T, F₁ t =ᵐ[P] F₂ t)
    (hY : IsGeneralVolterraSolution ℱ P hW α T F₁ b Y) :
    IsGeneralVolterraSolution ℱ P hW α T F₂ b Y :=
  ⟨hY.stronglyPredictable, hY.memLp_two, hY.eLpNorm_two_bdd, fun t ht ↦ by
    filter_upwards [hY.eq_ae t ht, hF t ht] with ω h1 h2; rw [h1, h2]⟩

private lemma integral_sq_le_mittagLeffler_of_volterra_rem {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X R Z : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X) (hZ_pred : IsStronglyPredictable ℱ Z)
    (hZ_lp : ∀ t ≤ T, MemLp (Z t) 2 P)
    (hZ_bdd : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (Z t) 2 P).toReal ≤ M)
    (hR_lp : ∀ t ≤ T, MemLp (R t) 2 P) {ε : ℝ} (hε_nn : 0 ≤ ε)
    (hR_sq : ∀ t ≤ T, ∫ ω, R t ω ^ 2 ∂P ≤ ε)
    (hZ_eq : ∀ t ≤ T, Z t =ᵐ[P] fun ω ↦ R t ω +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Z s ω'))
        t ω) :
    ∀ t ≤ T, ∫ ω, Z t ω ^ 2 ∂P ≤ 2 * ε * Real.mittagLeffler (2 * α + 1) 1
      (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1)) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_raw, hM_raw⟩ := hZ_bdd
  let M : ℝ := max M_raw 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hZ_le : ∀ t ≤ T, (eLpNorm (Z t) 2 P).toReal ≤ M := fun t ht ↦
    (hM_raw t ht).trans (le_max_left _ _)
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * Z s ω
  have hG_pred : IsStronglyPredictable ℱ G :=
    (isStronglyPredictable_deriv_comp hσ hσ' hX_pred).mul hZ_pred
  have hG_bd : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P ∧
      (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * M := fun s hs ↦
    deriv_mul_memLp_and_le hσ hσ' hG_pred (h2_eq ▸ hZ_lp s hs) (h2_eq ▸ hZ_le s hs)
  have hbi : ∀ t ≤ T, BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') := fun t ht ↦
    brownianIntegrable_volterraKernel_mul hα_lo hG_pred
      (fun s hs ↦ (hG_bd s hs).1) (fun s hs ↦ (hG_bd s hs).2) ht
  let u : ℝ → ℝ := fun r ↦ (eLpNorm (Z (Real.toNNReal r)) 2 P).toReal ^ 2
  have hu_nn_meas : Measurable (fun s ↦ (eLpNorm (Z s) 2 P).toReal) := by
    simpa only [show ((2 * 1 : ℕ) : ℝ≥0∞) = 2 by norm_num] using
      measurable_eLpNorm_toReal_of_isStronglyPredictable (P := P) hZ_pred (k := 1) le_rfl
  have hu_meas : Measurable u := (hu_nn_meas.comp continuous_real_toNNReal.measurable).pow_const 2
  have hu_eval : ∀ s ≤ T, u (s : ℝ) = ∫ ω, Z s ω ^ 2 ∂P := fun s hs ↦ by
    dsimp only [u]; rw [Real.toNNReal_coe]
    exact eLpNorm_two_toReal_sq_eq_integral_sq (hZ_lp s hs)
  have hu_bdd : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), u r ≤ M ^ 2 := fun r hr ↦
    pow_le_pow_left₀ ENNReal.toReal_nonneg (hZ_le _ (Real.toNNReal_le_iff_le_coe.mpr hr.2)) 2
  have hu_int : IntervalIntegrable u volume 0 (T : ℝ) :=
    (intervalIntegrable_const (c := M ^ 2)).mono_fun' hu_meas.aestronglyMeasurable (by
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
      rw [uIoc_of_le T.coe_nonneg] at hr; rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hu_bdd r ⟨hr.1.le, hr.2⟩)
  have hgron_step : ∀ r ∈ Ioc (0 : ℝ) (T : ℝ),
      u r ≤ (2 * ε) * r ^ ((1 : ℝ) - 1) +
        (2 * (L : ℝ) ^ 2) * ∫ s in (0 : ℝ)..r, (r - s) ^ ((2 * α + 1) - 1) * u s := by
    intro r hr
    let t : ℝ≥0 := Real.toNNReal r
    have ht_coe : (t : ℝ) = r := Real.coe_toNNReal r hr.1.le
    have htT : t ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    let I_ito : Ω → ℝ := hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G s ω') t
    have hae_sq : (fun ω ↦ Z t ω ^ 2) =ᵐ[P] fun ω ↦ (R t ω + I_ito ω) ^ 2 := by
      filter_upwards [hZ_eq t htT] with ω hω; rw [hω]
    have hZ_split : ∫ ω, Z t ω ^ 2 ∂P ≤ 2 * ∫ ω, R t ω ^ 2 ∂P + 2 * ∫ ω, I_ito ω ^ 2 ∂P := by
      rw [integral_congr_ae hae_sq]
      exact integral_sq_add_le_two_mul (hR_lp t htT) (hW.memLp_itoIntegral hc (hbi t htT) t)
    have hG_sq : ∀ s ∈ Ioc 0 t, ∫ ω, G s ω ^ 2 ∂P ≤ (L : ℝ) ^ 2 * u (s : ℝ) := fun s hs ↦ by
      have hsT : s ≤ T := hs.2.trans htT
      have hmono := integral_mono (h2_eq ▸ (hG_bd s hsT).1).integrable_sq
        ((hZ_lp s hsT).integrable_sq.const_mul _) fun ω ↦ by
          dsimp only [G]; rw [mul_pow]
          have hsq := pow_le_pow_left₀ (abs_nonneg _) (abs_deriv_le_of_lipschitz hσ (hσ' (X s ω))) 2
          rw [sq_abs] at hsq
          exact mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
      rwa [integral_const_mul, ← hu_eval s hsT] at hmono
    have hfg_int : IntervalIntegrable
        (fun s ↦ volterraKernel α (t : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * u s)) volume 0 (t : ℝ) := by
      have hm : Measurable (fun s ↦ volterraKernel α (t : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * u s)) :=
        ((measurable_volterraKernel α (t : ℝ)).pow_const 2).mul (measurable_const.mul hu_meas)
      refine ((intervalIntegrable_volterraKernel_sq hα_lo t.coe_nonneg).const_mul
        ((L : ℝ) ^ 2 * M ^ 2)).mono_fun' hm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with s hs
      rw [uIoc_of_le t.coe_nonneg] at hs
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))),
        mul_comm ((L : ℝ) ^ 2 * M ^ 2) _]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (hu_bdd s ⟨hs.1.le, hs.2.trans (ht_coe ▸ hr.2)⟩) (sq_nonneg _)) (sq_nonneg _)
    have hito_bd := integral_sq_itoIntegral_kernel_mul_le hW hc
      (measurable_volterraKernel α (t : ℝ)) (measurable_const.mul hu_meas) (hbi t htT)
      hG_sq hfg_int
    have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), volterraKernel α (t : ℝ) s ^ 2 * ((L : ℝ) ^ 2 * u s) =
        (L : ℝ) ^ 2 * ∫ s in (0 : ℝ)..r, (r - s) ^ ((2 * α + 1) - 1) * u s := by
      rw [← intervalIntegral.integral_const_mul, ht_coe,
        intervalIntegral.integral_of_le hr.1.le, intervalIntegral.integral_of_le hr.1.le,
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      rw [volterraKernel_def, ite_eq_left hs.2, rpow_sq_of_nonneg (sub_nonneg.mpr hs.2.le),
        show 2 * α = (2 * α + 1) - 1 by ring]
      ring
    rw [sub_self, Real.rpow_zero, mul_one, ← ht_coe, hu_eval t htT, ht_coe]
    have h2 := mul_le_mul_of_nonneg_left (hR_sq t htT) zero_le_two
    have h3 := mul_le_mul_of_nonneg_left (hito_bd.trans_eq hint_eq) zero_le_two
    linarith
  have hml_mono : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), Real.mittagLeffler (2 * α + 1) 1
        (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * r ^ (2 * α + 1)) ≤
      Real.mittagLeffler (2 * α + 1) 1
        (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1)) := fun r hr ↦ by
    have hG := Real.Gamma_pos_of_pos h2α1
    refine mittagLeffler_mono_of_nonneg h2α1 zero_lt_one
      (mul_nonneg (by positivity) (Real.rpow_nonneg hr.1 _)) ?_
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr.1 hr.2 h2α1.le) (by positivity)
  intro t ht
  rcases eq_or_lt_of_le (t.coe_nonneg : (0 : ℝ) ≤ (t : ℝ)) with ht0_r | ht_pos
  · have ht0 : t = 0 := NNReal.eq ht0_r.symm
    subst ht0
    have hae0 : (fun ω ↦ Z 0 ω ^ 2) =ᵐ[P] fun ω ↦ R 0 ω ^ 2 := by
      filter_upwards [hZ_eq 0 bot_le, hW.itoIntegral_zero_ae_eq hc (hbi 0 bot_le)] with ω h1 h2
      simp only [NNReal.coe_zero, Pi.zero_apply] at h1 h2; rw [h1, h2, add_zero]
    rw [integral_congr_ae hae0]
    have hml0 := hml_mono 0 ⟨le_rfl, T.coe_nonneg⟩
    rw [Real.zero_rpow h2α1.ne', mul_zero, Real.mittagLeffler_zero, Real.Gamma_one, inv_one]
      at hml0
    have hml_mul : 2 * ε * 1 ≤ 2 * ε * _ :=
      mul_le_mul_of_nonneg_left hml0 (mul_nonneg zero_le_two hε_nn)
    exact (hR_sq 0 bot_le).trans (by linarith)
  · have hgron := fractional_gronwall_rpow_mittagLeffler (β := 2 * α + 1) (γ := 1)
      (b := (T : ℝ)) (c := 2 * ε) (w := 2 * (L : ℝ) ^ 2) (g := fun _ ↦ 2 * (L : ℝ) ^ 2)
      h2α1 zero_lt_one (by linarith) (fun _ _ ↦ sq_nonneg _) hu_int
      (fun _ _ ↦ by positivity) (fun _ _ _ _ _ ↦ le_rfl) hgron_step
      (t := (t : ℝ)) ⟨ht_pos, by exact_mod_cast ht⟩ le_rfl
    rw [← hu_eval t ht]
    refine hgron.trans ?_
    rw [Real.Gamma_one, mul_one, sub_self, Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_left (hml_mono (t : ℝ) ⟨t.coe_nonneg, by exact_mod_cast ht⟩)
      (by linarith)

/-! ### 2. Reformed error equation `\eqref{reformed_error}` (`main.tex:421–424`) -/

/-- Solution predicate for the reformed linear Volterra error equation `\eqref{reformed_error}`
(`main.tex:421–424`):
$\widetilde{Y}^n_t = \widetilde{A}^n_t + \widetilde{C}^n_t +
\int_0^t (t - s)^\alpha \sigma'(X_s)\,\widetilde{Y}^n_s\,dW_s$. -/
def IsReformedErrorSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (T : ℝ≥0)
    (σ σ' : ℝ → ℝ) (X_n X tildeY : ℝ≥0 → Ω → ℝ) : Prop :=
  IsGeneralVolterraSolution ℱ P hW α T
    (fun t ω ↦ tildeA hW n α σ X t ω + tildeC hW n α σ' X_n X t ω)
    (fun s ω y ↦ σ' (X s ω) * y) tildeY

theorem isReformedErrorSolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) {W : ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredPreBrownianReal ℱ W P) (n : ℕ) (α : ℝ) (T : ℝ≥0)
    (σ σ' : ℝ → ℝ) (X_n X tildeY : ℝ≥0 → Ω → ℝ) :
    IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY ↔
      IsGeneralVolterraSolution ℱ P hW α T
        (fun t ω ↦ tildeA hW n α σ X t ω + tildeC hW n α σ' X_n X t ω)
        (fun s ω y ↦ σ' (X s ω) * y) tildeY := by rfl

theorem IsReformedErrorSolution.toGeneral {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {n : ℕ} {α : ℝ} {T : ℝ≥0}
    {σ σ' : ℝ → ℝ} {X_n X tildeY : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY) :
    IsGeneralVolterraSolution ℱ P hW α T
      (fun t ω ↦ tildeA hW n α σ X t ω + tildeC hW n α σ' X_n X t ω)
      (fun s ω y ↦ σ' (X s ω) * y) tildeY := hY

theorem IsReformedErrorSolution.stronglyPredictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {n : ℕ} {α : ℝ} {T : ℝ≥0}
    {σ σ' : ℝ → ℝ} {X_n X tildeY : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY) :
    IsStronglyPredictable ℱ tildeY := hY.1

theorem IsReformedErrorSolution.memLp_two {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {n : ℕ} {α : ℝ} {T : ℝ≥0}
    {σ σ' : ℝ → ℝ} {X_n X tildeY : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY) :
    ∀ t ≤ T, MemLp (tildeY t) 2 P := hY.2

theorem IsReformedErrorSolution.eLpNorm_two_bdd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {n : ℕ} {α : ℝ} {T : ℝ≥0}
    {σ σ' : ℝ → ℝ} {X_n X tildeY : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY) :
    ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (tildeY t) 2 P).toReal ≤ M := hY.3

theorem IsReformedErrorSolution.eq_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ}
    {hW : IsFilteredPreBrownianReal ℱ W P} {n : ℕ} {α : ℝ} {T : ℝ≥0}
    {σ σ' : ℝ → ℝ} {X_n X tildeY : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY) :
    ∀ t ≤ T, tildeY t =ᵐ[P] fun ω ↦
      (tildeA hW n α σ X t ω + tildeC hW n α σ' X_n X t ω) +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * tildeY s ω'))
        t ω := hY.4

/-- Pathwise `P`-a.e. uniqueness for solutions of `\eqref{reformed_error}` on `[0, T]`. -/
theorem isReformedErrorSolution_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X Y₁ Y₂ : ℝ≥0 → Ω → ℝ} (hX_pred : IsStronglyPredictable ℱ X)
    (hY₁ : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X Y₁)
    (hY₂ : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X Y₂) :
    ∀ t ≤ T, Y₁ t =ᵐ[P] Y₂ t :=
  isGeneralVolterraSolution_ae_eq hW hc hα_lo (b := fun s ω y ↦ σ' (X s ω) * y)
    (fun Z hZ ↦ ((isStronglyPredictable_deriv_comp hσ hσ' hX_pred).mul hZ :
      IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * Z s ω)))
    (fun s ω x y ↦ deriv_mul_lipschitz hσ hσ' (X s ω) x y)
    (fun _ _ ↦ by simpa only [mul_zero] using memLp_const (0 : ℝ)) (M₀ := 0)
    (fun _ _ ↦ by simp) hY₁.toGeneral hY₂.toGeneral

/-- Existence of a solution $\widetilde{Y}^n$ to `\eqref{reformed_error}` on `[0, T]` together
with uniform $L^{2k}(P)$ bounds on `[0, T]` for every $k \ge 1$. -/
theorem exists_isReformedErrorSolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ tildeY : ℝ≥0 → Ω → ℝ,
      IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (tildeY t) (2 * k : ℕ) P ∧ (eLpNorm (tildeY t) (2 * k : ℕ) P).toReal ≤ M) := by
  obtain ⟨F_mod, hF_pred, hF_ae, hF_lp⟩ :=
    exists_stronglyPredictable_mod_tildeA_add_tildeC hW hc hn hα_lo hα_hi hσ hσ' hX_n hX
  have hσ'X_pred := isStronglyPredictable_deriv_comp hσ hσ' hX.stronglyPredictable
  have hb_pred : ∀ Z : ℝ≥0 → Ω → ℝ, IsStronglyPredictable ℱ Z →
      IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * Z s ω) := fun _ hZ ↦ hσ'X_pred.mul hZ
  have hb_lip : ∀ s ω x y, |σ' (X s ω) * x - σ' (X s ω) * y| ≤ (L : ℝ) * |x - y| :=
    fun s ω x y ↦ deriv_mul_lipschitz hσ hσ' (X s ω) x y
  have solve_at : ∀ m : ℕ, ∃ k₀ : ℕ, max m 1 ≤ k₀ ∧
      ∃ Y : ℝ≥0 → Ω → ℝ, IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X Y ∧
        (∀ t ≤ T, MemLp (Y t) (2 * k₀ : ℕ) P) ∧
        (∃ M : ℝ, ∀ t ≤ T, (eLpNorm (Y t) (2 * k₀ : ℕ) P).toReal ≤ M) := by
    intro m
    obtain ⟨k₀, hk₀_ge, hq⟩ := exists_nat_ge_and_mul_gt' hα_lo m
    have hk₀1 : 1 ≤ k₀ := le_trans (le_max_right m 1) hk₀_ge
    obtain ⟨M₀, _, hF_bd⟩ := hF_lp hk₀1
    obtain ⟨Y, hY_mod, _, hY_lp, ⟨M_Y, _, hY_le⟩⟩ := exists_generalVolterraSVE_of_memLp hW hc
      hα_lo hα_hi hk₀1 hq hF_pred (fun t ht ↦ (hF_bd t ht).1) (M_F := M₀)
      (fun t ht ↦ (hF_bd t ht).2) hb_pred hb_lip
      (fun _ _ ↦ by simpa only [mul_zero] using memLp_const (0 : ℝ)) (M₀ := 0) (fun _ _ ↦ by simp)
    exact ⟨k₀, hk₀_ge, Y, isGeneralVolterraSolution_of_forcing_ae_eq hF_ae hY_mod,
      hY_lp, M_Y, hY_le⟩
  obtain ⟨_, _, tildeY, htildeY_sol, _, _⟩ := solve_at 1
  refine ⟨tildeY, htildeY_sol, fun {k} hk ↦ ?_⟩
  obtain ⟨k', hk'_ge, tildeY', htildeY'_sol, htildeY'_lp, M_Y, htildeY'_le⟩ := solve_at k
  have hk_le : k ≤ k' := le_trans (le_max_left k 1) hk'_ge
  have h2k_le : ((2 * k : ℕ) : ℝ≥0∞) ≤ (2 * k' : ℕ) := by
    exact_mod_cast (by omega : 2 * k ≤ 2 * k')
  have hae := isReformedErrorSolution_ae_eq hW hc hα_lo hσ hσ' hX.stronglyPredictable
    htildeY_sol htildeY'_sol
  refine ⟨M_Y + 1, by
    have : 0 ≤ M_Y := (htildeY'_le 0 bot_le).trans' ENNReal.toReal_nonneg; linarith, fun t ht ↦ ?_⟩
  refine ⟨((htildeY'_lp t ht).mono_exponent h2k_le).ae_eq (hae t ht).symm, ?_⟩
  rw [eLpNorm_congr_ae (hae t ht)]
  exact (ENNReal.toReal_mono (htildeY'_lp t ht).eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le h2k_le)).trans
    ((htildeY'_le t ht).trans (le_add_of_nonneg_right zero_le_one))

/-- Uniform-in-`n` and uniform-in-`t` $L^2(P)$ bound on $[0, T]$ for any solution of
`\eqref{reformed_error}`. -/
theorem integral_sq_tildeY_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X tildeY : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY →
      ∀ t ≤ T, ∫ ω, tildeY t ω ^ 2 ∂P ≤ C := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_A, _, hA_unif⟩ :=
    memLp_tildeA_two_mul_and_le_unif hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  obtain ⟨M_C, _, hC_unif⟩ :=
    memLp_tildeC_two_mul_and_le_unif hW hc hα_lo hα_hi X₀ hσ hσ' (k := 1) le_rfl
  let ε : ℝ := (M_A + M_C) ^ 2
  let ML_T : ℝ := Real.mittagLeffler (2 * α + 1) 1
    (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1))
  have hML_pos : 0 < ML_T := Real.mittagLeffler_pos h2α1 zero_lt_one (by
    have := Real.Gamma_pos_of_pos h2α1; positivity)
  refine ⟨2 * ε * ML_T + 1, by positivity, fun {n} hn {X_n X tildeY} hX_n hX hY t ht ↦ ?_⟩
  let R : ℝ≥0 → Ω → ℝ := fun s ω ↦ tildeA hW n α σ X s ω + tildeC hW n α σ' X_n X s ω
  have hR_lp : ∀ s ≤ T, MemLp (R s) 2 P := fun s hs ↦
    h2_eq ▸ ((hA_unif hn hX s hs).1.add (hC_unif hn hX_n hX.stronglyPredictable s hs).1)
  have hR_sq : ∀ s ≤ T, ∫ ω, R s ω ^ 2 ∂P ≤ ε := fun s hs ↦ by
    have htri : (eLpNorm (R s) 2 P).toReal ≤ M_A + M_C := by
      have h1 := eLpNorm_add_toReal_le (p := 2) one_le_two
        (h2_eq ▸ (hA_unif hn hX s hs).1) (h2_eq ▸ (hC_unif hn hX_n hX.stronglyPredictable s hs).1)
      rw [h2_eq]
      exact h1.trans (add_le_add (h2_eq ▸ (hA_unif hn hX s hs).2)
        (h2_eq ▸ (hC_unif hn hX_n hX.stronglyPredictable s hs).2))
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq (hR_lp s hs)]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htri 2
  exact (integral_sq_le_mittagLeffler_of_volterra_rem hW hc hα_lo hσ hσ'
    hX.stronglyPredictable hY.stronglyPredictable hY.memLp_two hY.eLpNorm_two_bdd
    hR_lp (sq_nonneg _) hR_sq hY.eq_ae t ht).trans (le_add_of_nonneg_right zero_le_one)

/-! ### 3. Proposition `propY` (`main.tex:428–445`) -/

private lemma integral_sq_termA_sub_tildeA_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ) :
    ∃ B > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      ∀ t ≤ T,
        MemLp (termA hW n α σ X_n t) 2 P ∧ MemLp (tildeA hW n α σ X t) 2 P ∧
        ∫ ω, (termA hW n α σ X_n t ω - tildeA hW n α σ X t ω) ^ 2 ∂P ≤ B := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_E, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1)
      le_rfl
  obtain ⟨C₁, _, h_ineq1⟩ := lema2_psi1 hα_lo hα_hi
  obtain ⟨M_A, _, hA_unif⟩ :=
    memLp_tildeA_two_mul_and_le_unif hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  let M_σE : ℝ := |σ 0| + (L : ℝ) * M_E
  let M_tA : ℝ := M_σE * Real.sqrt C₁
  refine ⟨2 * M_tA ^ 2 + 2 * M_A ^ 2 + 1, by positivity, fun {n} hn {X_n X} hX_n hX t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn hX_n
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_E_bd : ∀ s ≤ T, MemLp (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P ∧
      (eLpNorm (fun ω ↦ σ (X_n (etaLeft n s) ω)) (2 * 1 : ℕ) P).toReal ≤ M_σE := fun s hs ↦
    sigma_comp_memLp_two_le hσ hZ_E (hX_n_lp _ ((etaLeft_le n s).trans hs))
      (hX_n_le _ ((etaLeft_le n s).trans hs))
  have hf_meas := measurable_psi1Kernel n α (t : ℝ)
  have hf_zero : ∀ s : ℝ, (t : ℝ) ≤ s → psi1Kernel n α (t : ℝ) s = 0 := fun _ hs ↦
    psi1Kernel_eq_zero_of_le hs
  have hf_int := intervalIntegrable_psi1Kernel_sq hn hα_lo t.coe_nonneg
  have hmem_raw := memLp_kernel_itoIntegral_two_mul_of_le (t := t) hW hc (k := 1) le_rfl
    hf_meas hf_zero hσ_E (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).1) measurable_const
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).2)
    (by simpa only [mul_pow] using hf_int.mul_const (M_σE ^ 2))
  have hbd_raw := eLpNorm_kernel_itoIntegral_two_mul_le_const (t := t) hW hc (k := 1) le_rfl
    hf_meas hf_zero hσ_E (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).1) (by positivity)
    (fun s hs ↦ (hσ_E_bd s (hs.2.trans ht)).2) hf_int
  have htA_eq : termA hW n α σ X_n t = (n : ℝ) ^ (α + 1 / 2) • hW.itoIntegral
      (fun s ω' ↦ psi1Kernel n α (t : ℝ) (s : ℝ) * σ (X_n (etaLeft n s) ω')) t := by
    ext ω; rw [termA_def]; rfl
  have htA_lp : MemLp (termA hW n α σ X_n t) 2 P := by
    rw [htA_eq, h2_eq]; exact hmem_raw.const_smul _
  have hA_lp : MemLp (tildeA hW n α σ X t) 2 P := h2_eq ▸ (hA_unif hn hX t ht).1
  have hint_eq : ∫ s in (0 : ℝ)..(t : ℝ), psi1Kernel n α (t : ℝ) s ^ 2 =
      ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_of_le t.coe_nonneg,
      intervalIntegral.integral_of_le t.coe_nonneg, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by rw [psi1Kernel_eq_of_lt hs.2]
  have htA_eLp : (eLpNorm (termA hW n α σ X_n t) 2 P).toReal ≤ M_tA := by
    rw [htA_eq, eLpNorm_const_smul, ENNReal.toReal_mul, Real.eNorm_eq_ofReal_abs,
      ENNReal.toReal_ofReal (abs_nonneg _), abs_of_nonneg (Real.rpow_nonneg hn_pos.le _), h2_eq]
    rw [show Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 by norm_num,
      one_mul, hint_eq] at hbd_raw
    calc (n : ℝ) ^ (α + 1 / 2) * (eLpNorm _ (2 * 1 : ℕ) P).toReal
        ≤ (n : ℝ) ^ (α + 1 / 2) *
            (M_σE * Real.sqrt (∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hbd_raw (Real.rpow_nonneg hn_pos.le _)
      _ = M_σE * Real.sqrt ((n : ℝ) ^ (2 * α + 1) *
            ∫ s in (0 : ℝ)..(t : ℝ), psi1 n α s (t : ℝ) ^ 2) := by
          rw [Real.sqrt_mul (Real.rpow_nonneg hn_pos.le _),
            Real.sqrt_eq_rpow ((n : ℝ) ^ (2 * α + 1)), ← Real.rpow_mul hn_pos.le,
            show (2 * α + 1) * (1 / 2 : ℝ) = α + 1 / 2 by ring]; ring
      _ ≤ M_tA := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (h_ineq1 n hn (t : ℝ) t.coe_nonneg)) (by positivity)
  have htA_sq : ∫ ω, termA hW n α σ X_n t ω ^ 2 ∂P ≤ M_tA ^ 2 := by
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq htA_lp]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg htA_eLp 2
  have hA_sq : ∫ ω, tildeA hW n α σ X t ω ^ 2 ∂P ≤ M_A ^ 2 := by
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq hA_lp]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (h2_eq ▸ (hA_unif hn hX t ht).2) 2
  refine ⟨htA_lp, hA_lp, (integral_sq_sub_le_two_mul htA_lp hA_lp).trans (by linarith)⟩

private lemma memLp_tildeZ_and_termC_termZ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X : ℝ≥0 → Ω → ℝ}
    (hX_n : IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n)
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    (∀ t ≤ T, MemLp (termC hW n α σ X_n t) 2 P) ∧
    (∀ t ≤ T, MemLp (termZ hW n α σ X_n X t) 2 P) ∧
    (∀ t ≤ T, MemLp (tildeZ hW n α σ' X_n X t) 2 P) ∧
    (∀ t ≤ T, tildeZ hW n α σ' X_n X t =ᵐ[P]
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * normalizedError n α X_n X s ω')) t) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨M_E, _, hM_E⟩ :=
    eLpNorm_two_mul_le_unif_of_isEulerVolterraSolution hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1)
      le_rfl
  obtain ⟨hX_n_lp, hX_n_le⟩ := hM_E hn hX_n
  obtain ⟨hX_lp, M_X, _, hX_le⟩ := memLp_two_mul_of_isVolterraSolution hW hc hα_lo hα_hi hσ hX 1
  have hZ_E := isStronglyPredictable_etaLeft_comp hX_n.stronglyPredictable.stronglyAdapted n
  have hσ_E := isStronglyPredictable_comp_of_continuous hσ.continuous hZ_E
  have hσ_En := isStronglyPredictable_comp_of_continuous hσ.continuous hX_n.stronglyPredictable
  have hσ_X := isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  have hMσE := fun s hs ↦ sigma_comp_memLp_two_le hσ hZ_E (hX_n_lp _ ((etaLeft_le n s).trans hs))
    (hX_n_le _ ((etaLeft_le n s).trans hs))
  have hMσEn := fun s hs ↦ sigma_comp_memLp_two_le hσ hX_n.stronglyPredictable (hX_n_lp s hs)
    (hX_n_le s hs)
  have hMσX := fun s hs ↦ sigma_comp_memLp_two_le hσ hX.stronglyPredictable (hX_lp s hs)
    (hX_le s hs)
  have hCD : IsStronglyPredictable ℱ (fun s ω ↦ σ (X_n (etaLeft n s) ω) - σ (X_n s ω)) :=
    hσ_E.sub hσ_En
  have hZD : IsStronglyPredictable ℱ (fun s ω ↦ σ (X_n s ω) - σ (X s ω)) := hσ_En.sub hσ_X
  have hbi_C : ∀ t ≤ T, BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) := fun t ht ↦
    brownianIntegrable_volterraKernel_mul hα_lo hCD (fun s hs ↦ (hMσE s hs).1.sub (hMσEn s hs).1)
      (fun s hs ↦ (eLpNorm_sub_toReal_le (by norm_num) (hMσE s hs).1 (hMσEn s hs).1).trans
        (add_le_add (hMσE s hs).2 (hMσEn s hs).2)) ht
  have hbi_Z : ∀ t ≤ T, BrownianIntegrable ℱ P (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ (X_n s ω') - σ (X s ω'))) := fun t ht ↦
    brownianIntegrable_volterraKernel_mul hα_lo hZD (fun s hs ↦ (hMσEn s hs).1.sub (hMσX s hs).1)
      (fun s hs ↦ (eLpNorm_sub_toReal_le (by norm_num) (hMσEn s hs).1 (hMσX s hs).1).trans
        (add_le_add (hMσEn s hs).2 (hMσX s hs).2)) ht
  let G_z : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n s ω - X s ω)
  have hGz_pred : IsStronglyPredictable ℱ G_z :=
    (isStronglyPredictable_deriv_comp hσ hσ' hX.stronglyPredictable).mul
      (hX_n.stronglyPredictable.sub hX.stronglyPredictable)
  have hGz_bd : ∀ s ≤ T, MemLp (G_z s) (2 * 1 : ℕ) P ∧
      (eLpNorm (G_z s) (2 * 1 : ℕ) P).toReal ≤ (L : ℝ) * (M_E + M_X) := fun s hs ↦
    deriv_mul_memLp_and_le hσ hσ' hGz_pred (h2_eq ▸ ((hX_n_lp s hs).sub (hX_lp s hs)))
      ((eLpNorm_sub_toReal_le (by norm_num) (hX_n_lp s hs) (hX_lp s hs)).trans
        (add_le_add (hX_n_le s hs) (hX_le s hs)))
  have hbi_tZ : ∀ t ≤ T, BrownianIntegrable ℱ P
      (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_z s ω') := fun t ht ↦
    brownianIntegrable_volterraKernel_mul hα_lo hGz_pred
      (fun s hs ↦ (hGz_bd s hs).1) (fun s hs ↦ (hGz_bd s hs).2) ht
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [show termC hW n α σ X_n t = (n : ℝ) ^ (α + 1 / 2) •
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ (X_n (etaLeft n s) ω') - σ (X_n s ω'))) t from funext fun ω ↦ by rw [termC_def]; rfl]
    exact (hW.memLp_itoIntegral hc (hbi_C t ht) t).const_smul _
  · rw [show termZ hW n α σ X_n X t = (n : ℝ) ^ (α + 1 / 2) •
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ (X_n s ω') - σ (X s ω'))) t from funext fun ω ↦ by rw [termZ_def]; rfl]
    exact (hW.memLp_itoIntegral hc (hbi_Z t ht) t).const_smul _
  · rw [show tildeZ hW n α σ' X_n X t = (n : ℝ) ^ (α + 1 / 2) •
        hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * G_z s ω') t from
        funext fun ω ↦ by rw [tildeZ_def]; rfl]
    exact (hW.memLp_itoIntegral hc (hbi_tZ t ht) t).const_smul _
  · have hmul := (hW.itoIntegral_const_mul_indist hc (hbi_tZ t ht)
      ((n : ℝ) ^ (α + 1 / 2))).ae_eq_eval t
    have hfn : (fun (s : ℝ≥0) ω' ↦ (n : ℝ) ^ (α + 1 / 2) *
        (volterraKernel α (t : ℝ) (s : ℝ) * G_z s ω')) =
        fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ' (X s ω') * normalizedError n α X_n X s ω') := by
      ext s ω'; dsimp only [G_z]; rw [normalizedError_apply]; ring
    rw [hfn] at hmul
    filter_upwards [hmul] with ω hω; rw [tildeZ_def]; exact hω.symm

/-- `Proposition propY` (`main.tex:428–445`):
$\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|\widetilde{Y}^n_t - Y^n_t|^2] = 0$. -/
theorem tendsto_sup_integral_sq_tildeY_sub_normalizedError {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution ℱ P hW n α T σ σ' (X_n n) X (tildeY n)) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
        ∫ ω, (tildeY n t.1 ω - normalizedError n α (X_n n) X t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h2α1 : 0 < 2 * α + 1 := by linarith
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨B_A, _, hbd_A⟩ := integral_sq_termA_sub_tildeA_le_unif hW hc hα_lo hα_hi (T := T) X₀ hσ
  obtain ⟨C_C, _, hbd_C⟩ :=
    integral_sq_termC_sub_tildeC_le hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' hβ0 hβ1 hσ'_hol
  obtain ⟨C_Z, _, hbd_Z⟩ :=
    integral_sq_termZ_sub_tildeZ_le hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' hβ0 hβ1 hσ'_hol
  obtain ⟨_, _, hC_unif⟩ := memLp_tildeC_two_mul_and_le hW hc hα_lo hα_hi hσ hσ' hX (k := 1) le_rfl
  obtain ⟨M_Y, _, hY_unif⟩ :=
    eLpNorm_normalizedError_two_mul_le hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1) le_rfl
  let a : ℕ → ℝ := fun n ↦ ⨆ t : Set.Iic T,
    ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P
  let c : ℕ → ℝ := fun n ↦ ⨆ t : Set.Iic T,
    ∫ ω, (termC hW n α σ (X_n n) t.1 ω - tildeC hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P
  let z : ℕ → ℝ := fun n ↦ ⨆ t : Set.Iic T,
    ∫ ω, (termZ hW n α σ (X_n n) X t.1 ω - tildeZ hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P
  let ε : ℕ → ℝ := fun n ↦ 3 * a n + 3 * c n + 3 * z n
  let ML_T : ℝ := Real.mittagLeffler (2 * α + 1) 1
    (2 * (L : ℝ) ^ 2 * Real.Gamma (2 * α + 1) * (T : ℝ) ^ (2 * α + 1))
  have ha_lim := tendsto_sup_integral_sq_termA_sub_tildeA hW hc hα_lo hα_hi hσ hX_n hX
  have hc_lim := tendsto_sup_integral_sq_termC_sub_tildeC hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX
  have hz_lim := tendsto_sup_integral_sq_termZ_sub_tildeZ hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
    hX_n hX
  have hε_lim : Tendsto (fun n ↦ 2 * ε n * ML_T) atTop (𝓝 0) := by
    have h1 : Tendsto ε atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        ((ha_lim.const_mul 3).add (hc_lim.const_mul 3)).add (hz_lim.const_mul 3)
    simpa only [mul_zero, zero_mul] using (h1.const_mul 2).mul_const ML_T
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hε_lim
    (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  obtain ⟨hC_lp, hZ_lp, htZ_lp, htZ_ae⟩ :=
    memLp_tildeZ_and_termC_termZ hW hc hn_pos hα_lo hα_hi hσ hσ' (hX_n hn_pos) hX
  have ha_bdd : BddAbove (Set.range fun t : Set.Iic T ↦
      ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P) :=
    ⟨B_A, by rintro _ ⟨t, rfl⟩; exact (hbd_A hn_pos (hX_n hn_pos) hX t.1 t.2).2.2⟩
  have hc_bdd : BddAbove (Set.range fun t : Set.Iic T ↦
      ∫ ω, (termC hW n α σ (X_n n) t.1 ω - tildeC hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P) :=
    ⟨C_C * (n : ℝ) ^ (-(β * (2 * α + 1))), by
      rintro _ ⟨t, rfl⟩; exact hbd_C hn_pos (hX_n hn_pos) hX t.2⟩
  have hz_bdd : BddAbove (Set.range fun t : Set.Iic T ↦
      ∫ ω, (termZ hW n α σ (X_n n) X t.1 ω - tildeZ hW n α σ' (X_n n) X t.1 ω) ^ 2 ∂P) :=
    ⟨C_Z * (n : ℝ) ^ (-(β * (2 * α + 1))), by
      rintro _ ⟨t, rfl⟩; exact hbd_Z hn_pos (hX_n hn_pos) hX t.2⟩
  have hε_nn : 0 ≤ ε n := by
    dsimp only [ε]; linarith [
      show 0 ≤ a n from Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
      show 0 ≤ c n from Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _,
      show 0 ≤ z n from Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
  let Z_n : ℝ≥0 → Ω → ℝ := fun t ω ↦ tildeY n t ω - normalizedError n α (X_n n) X t ω
  let R_n : ℝ≥0 → Ω → ℝ := fun t ω ↦
    (tildeA hW n α σ X t ω - termA hW n α σ (X_n n) t ω) +
    (tildeC hW n α σ' (X_n n) X t ω - termC hW n α σ (X_n n) t ω) +
    (tildeZ hW n α σ' (X_n n) X t ω - termZ hW n α σ (X_n n) X t ω)
  obtain ⟨hY_pred, hY_lp⟩ := normalizedError_isStronglyPredictable_memLp n α
    (hX_n hn_pos).stronglyPredictable hX.stronglyPredictable
    (hX_n hn_pos).memLp_two hX.memLp_two
  have hZn_pred : IsStronglyPredictable ℱ Z_n := (htildeY hn_pos).stronglyPredictable.sub hY_pred
  have hZn_lp : ∀ t ≤ T, MemLp (Z_n t) 2 P := fun t ht ↦
    ((htildeY hn_pos).memLp_two t ht).sub (hY_lp t ht)
  have hZn_bdd : ∃ M : ℝ, ∀ t ≤ T, (eLpNorm (Z_n t) 2 P).toReal ≤ M := by
    obtain ⟨M_tY, hM_tY⟩ := (htildeY hn_pos).eLpNorm_two_bdd
    exact ⟨M_tY + M_Y, fun t ht ↦ (eLpNorm_sub_toReal_le (p := 2) one_le_two
      ((htildeY hn_pos).memLp_two t ht) (hY_lp t ht)).trans
      (add_le_add (hM_tY t ht) (h2_eq ▸ hY_unif hn_pos (hX_n hn_pos) hX t ht))⟩
  have htC_lp : ∀ t ≤ T, MemLp (tildeC hW n α σ' (X_n n) X t) 2 P := fun t ht ↦
    h2_eq ▸ (hC_unif hn_pos (hX_n hn_pos) ht).1
  have hRn_lp : ∀ t ≤ T, MemLp (R_n t) 2 P := fun t ht ↦
    (((hbd_A hn_pos (hX_n hn_pos) hX t ht).2.1.sub
      (hbd_A hn_pos (hX_n hn_pos) hX t ht).1).add
      ((htC_lp t ht).sub (hC_lp t ht))).add ((htZ_lp t ht).sub (hZ_lp t ht))
  have hRn_sq : ∀ t ≤ T, ∫ ω, R_n t ω ^ 2 ∂P ≤ ε n := fun t ht ↦ by
    obtain ⟨htA_lp, hA_lp, _⟩ := hbd_A hn_pos (hX_n hn_pos) hX t ht
    have hbd3 := integral_sq_add3_le_three_mul (hA_lp.sub htA_lp) ((htC_lp t ht).sub (hC_lp t ht))
      ((htZ_lp t ht).sub (hZ_lp t ht))
    have hneg_sq : ∀ (f g : Ω → ℝ), ∫ ω, (f ω - g ω) ^ 2 ∂P = ∫ ω, (g ω - f ω) ^ 2 ∂P :=
      fun f g ↦ integral_congr_ae (.of_forall fun ω ↦ by ring)
    dsimp only [Pi.sub_apply] at hbd3
    rw [hneg_sq (tildeA hW n α σ X t), hneg_sq (tildeC hW n α σ' (X_n n) X t),
      hneg_sq (tildeZ hW n α σ' (X_n n) X t)] at hbd3
    have ha_t := le_ciSup ha_bdd ⟨t, ht⟩
    have hc_t := le_ciSup hc_bdd ⟨t, ht⟩
    have hz_t := le_ciSup hz_bdd ⟨t, ht⟩
    exact hbd3.trans (by dsimp only [ε]; linarith)
  have hZn_eq : ∀ t ≤ T, Z_n t =ᵐ[P] fun ω ↦ R_n t ω +
      hW.itoIntegral (fun s ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Z_n s ω'))
        t ω := by
    intro t ht
    have hbi_tY := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ'
      hX.stronglyPredictable (htildeY hn_pos).stronglyPredictable (htildeY hn_pos).memLp_two
      (htildeY hn_pos).eLpNorm_two_bdd.choose_spec ht
    have hbi_Y := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ'
      hX.stronglyPredictable hY_pred hY_lp
      (fun s hs ↦ h2_eq ▸ hY_unif hn_pos (hX_n hn_pos) hX s hs) ht
    have hsub_i := (hW.itoIntegral_sub_indist hc hbi_tY hbi_Y).ae_eq_eval t
    have hsub_fn : (fun (s : ℝ≥0) ω' ↦
          volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * tildeY n s ω')) -
        (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
          (σ' (X s ω') * normalizedError n α (X_n n) X s ω')) =
        fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * Z_n s ω') := by
      ext s ω'; dsimp only [Pi.sub_apply, Z_n]; ring
    rw [hsub_fn] at hsub_i
    have hnorm_ae := normalizedError_eq_termA_add_errorRemY1_ae hW hc hn_pos hα_lo hα_hi hσ
      (hX_n hn_pos) hX ht
    have hrem_ae := errorRemY1_eq_termC_add_termZ_ae hW hc hn_pos hα_lo hα_hi hσ
      (hX_n hn_pos) hX ht
    filter_upwards [(htildeY hn_pos).eq_ae t ht, hnorm_ae, hrem_ae, htZ_ae t ht, hsub_i] with
      ω h_tY h_Y h_rem h_tZ h_sub
    dsimp only [Z_n, R_n]; simp only [Pi.sub_apply] at h_sub
    linarith [h_tY, h_Y, h_rem, h_tZ, h_sub]
  exact ciSup_le fun t ↦ integral_sq_le_mittagLeffler_of_volterra_rem hW hc hα_lo hσ hσ'
    hX.stronglyPredictable hZn_pred hZn_lp hZn_bdd hRn_lp hε_nn hRn_sq hZn_eq t.1 t.2

/-! ### 4. Decomposed error processes `\eqref{dnr1}`–`\eqref{dnr3}` (`main.tex:524–547`) -/

/-- Decomposed modified discrepancy integral $\widetilde{A}^{n,1}_t$ (`\eqref{dnr3}`,
`main.tex:541–542`), using a strongly predictable modification `A_mod` of $\widetilde{A}^n$. -/
def tildeA1 {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) (σ' : ℝ → ℝ)
    (X A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
    volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod s ω')) t ω

theorem tildeA1_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ) (σ' : ℝ → ℝ)
    (X A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA1 hW α σ' X A_mod t ω =
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod s ω')) t ω := by rfl

@[simp]
theorem tildeA1_apply {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P) (α : ℝ)
    (σ' : ℝ → ℝ) (X A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeA1 hW α σ' X A_mod t ω =
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod s ω')) t ω := by rfl

/-- Invariance of $\widetilde{A}^{n,1}_t$ on `[0, T]` across strongly predictable
$L^2$-bounded modifications matching `P`-a.e. at each time in `[0, T]`. -/
theorem tildeA1_ae_eq_of_mod_ae_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X A_mod₁ A_mod₂ : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hA₁_pred : IsStronglyPredictable ℱ A_mod₁) (hA₂_pred : IsStronglyPredictable ℱ A_mod₂)
    (hA₁_lp : ∀ t ≤ T, MemLp (A_mod₁ t) 2 P) (hA₂_lp : ∀ t ≤ T, MemLp (A_mod₂ t) 2 P)
    (hA₁_bdd : ∃ M₁ : ℝ, ∀ t ≤ T, (eLpNorm (A_mod₁ t) 2 P).toReal ≤ M₁)
    (hA₂_bdd : ∃ M₂ : ℝ, ∀ t ≤ T, (eLpNorm (A_mod₂ t) 2 P).toReal ≤ M₂)
    (hA_ae : ∀ t ≤ T, A_mod₁ t =ᵐ[P] A_mod₂ t) :
    ∀ t ≤ T, tildeA1 hW α σ' X A_mod₁ t =ᵐ[P] tildeA1 hW α σ' X A_mod₂ t := by
  obtain ⟨M₁, hA₁_le⟩ := hA₁_bdd
  obtain ⟨M₂, hA₂_le⟩ := hA₂_bdd
  let D : ℝ≥0 → Ω → ℝ := fun s ω ↦ A_mod₁ s ω - A_mod₂ s ω
  have hD_pred : IsStronglyPredictable ℱ D := hA₁_pred.sub hA₂_pred
  have hD_lp : ∀ s ≤ T, MemLp (D s) 2 P := fun s hs ↦ (hA₁_lp s hs).sub (hA₂_lp s hs)
  have hD_ae0 : ∀ s ≤ T, D s =ᵐ[P] 0 := fun s hs ↦ by
    filter_upwards [hA_ae s hs] with ω hω; simp [D, hω]
  have hD_le : ∀ s ≤ T, (eLpNorm (D s) 2 P).toReal ≤ 0 := fun s hs ↦ by
    rw [eLpNorm_congr_ae (hD_ae0 s hs), eLpNorm_zero, ENNReal.toReal_zero]
  intro t ht
  have hbi₁ := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ' hX_pred hA₁_pred
    hA₁_lp hA₁_le ht
  have hbi₂ := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ' hX_pred hA₂_pred
    hA₂_lp hA₂_le ht
  have hbi_D := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ' hX_pred hD_pred
    hD_lp hD_le ht
  have hsub := (hW.itoIntegral_sub_indist hc hbi₁ hbi₂).ae_eq_eval t
  have hsub_fn : (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod₁ s ω')) -
      (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod₂ s ω')) =
      fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * D s ω') := by
    ext s ω'; dsimp only [Pi.sub_apply, D]; ring
  rw [hsub_fn] at hsub
  have hG_sq : ∀ s ∈ Ioc 0 t, ∫ ω, (σ' (X s ω) * D s ω) ^ 2 ∂P ≤ (0 : ℝ) := fun s hs ↦ by
    have hae0 : (fun ω ↦ (σ' (X s ω) * D s ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hD_ae0 s (hs.2.trans ht)] with ω hω; simp [hω]
    rw [integral_congr_ae hae0, integral_zero]
  have hsq_le := integral_sq_itoIntegral_kernel_mul_le hW hc
    (measurable_volterraKernel α (t : ℝ)) measurable_const hbi_D hG_sq
    (by simp only [mul_zero]; exact intervalIntegrable_const)
  simp only [mul_zero, intervalIntegral.integral_zero] at hsq_le
  have hsq_ae0 : (fun ω ↦ hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * D s ω')) t ω ^ 2) =ᵐ[P] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      (hW.memLp_itoIntegral hc hbi_D t).integrable_sq).mp
      (le_antisymm hsq_le (integral_nonneg fun _ ↦ sq_nonneg _))
  filter_upwards [hsub, hsq_ae0] with ω h1 h2
  have h0 : hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ' (X s ω') * D s ω')) t ω = 0 := sq_eq_zero_iff.mp h2
  simp only [Pi.sub_apply] at h1
  rw [tildeA1_def, tildeA1_def]; linarith [h1, h0]

/-- Constructs a strongly predictable modification on `[0, T]` of $\widetilde{A}^n_t$ from a
strongly predictable modification of the normalized $\psi_{n,1}$-integral, inheriting uniform
$L^{2k}(P)$ bounds on `[0, T]` for every $k \ge 1$. -/
theorem exists_stronglyPredictable_mod_tildeA {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} (hn : 0 < n) {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ : ℝ → ℝ} (hσ : LipschitzWith L σ)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X) :
    ∃ A_mod : ℝ≥0 → Ω → ℝ,
      IsStronglyPredictable ℱ A_mod ∧
      (∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t) ∧
      (∀ {k : ℕ}, 1 ≤ k → ∃ M > 0, ∀ t ≤ T,
        MemLp (A_mod t) (2 * k : ℕ) P ∧ (eLpNorm (A_mod t) (2 * k : ℕ) P).toReal ≤ M) := by
  obtain ⟨psi1Ito_mod, hpsi_pred, _, hpsi_ae, _⟩ :=
    exists_stronglyPredictable_mod_psi1Ito hW hc hn hα_lo hα_hi T
  let A_mod : ℝ≥0 → Ω → ℝ := fun t ω ↦ σ (X t ω) * psi1Ito_mod t ω
  have hσX_pred : IsStronglyPredictable ℱ (fun t ω ↦ σ (X t ω)) :=
    isStronglyPredictable_comp_of_continuous hσ.continuous hX.stronglyPredictable
  have hA_ae : ∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t := fun t ht ↦ by
    filter_upwards [hpsi_ae t ht] with ω hω
    dsimp only [A_mod]; rw [hω, tildeA_def]; ring
  refine ⟨A_mod, hσX_pred.mul hpsi_pred, hA_ae, fun {k} hk ↦ ?_⟩
  obtain ⟨M, hM_pos, hbd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX hk
  refine ⟨M, hM_pos, fun t ht ↦ ?_⟩
  obtain ⟨hmem, hle⟩ := hbd hn ht
  exact ⟨hmem.ae_eq (hA_ae t ht).symm, by rw [eLpNorm_congr_ae (hA_ae t ht)]; exact hle⟩

private lemma deriv_mul_tildeA_mod_bd {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M₀ > 0, ∀ {n : ℕ}, 0 < n →
      IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * A_mod n s ω) ∧
      (∀ s ≤ T, MemLp (fun ω ↦ σ' (X s ω) * A_mod n s ω) (2 * k : ℕ) P ∧
        (eLpNorm (fun ω ↦ σ' (X s ω) * A_mod n s ω) (2 * k : ℕ) P).toReal ≤ M₀) := by
  obtain ⟨M_A, hM_A_pos, hA_bd⟩ := memLp_tildeA_two_mul_and_le hW hc hα_lo hα_hi hσ hX hk
  have hσ'X_pred := isStronglyPredictable_deriv_comp hσ hσ' hX.stronglyPredictable
  refine ⟨(L : ℝ) * M_A + 1, by positivity, fun {n} hn ↦ ?_⟩
  have hG_pred : IsStronglyPredictable ℱ (fun s ω ↦ σ' (X s ω) * A_mod n s ω) :=
    hσ'X_pred.mul (hA_pred hn)
  refine ⟨hG_pred, fun s hs ↦ ?_⟩
  obtain ⟨hmem_A, hle_A⟩ := hA_bd hn hs
  have hAmod_mem : MemLp (A_mod n s) (2 * k : ℕ) P := hmem_A.ae_eq (hA_ae hn s hs).symm
  have hAmod_le : (eLpNorm (A_mod n s) (2 * k : ℕ) P).toReal ≤ M_A := by
    rw [eLpNorm_congr_ae (hA_ae hn s hs)]; exact hle_A
  obtain ⟨hmem, hle⟩ := deriv_mul_memLp_and_le hσ hσ' hG_pred hAmod_mem hAmod_le
  exact ⟨hmem, hle.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Uniform-in-`n` and uniform-in-`t` $L^{2k}(P)$ bound on `[0, T]` for $\widetilde{A}^{n,1}_t$
for every $k \ge 1$. -/
theorem memLp_tildeA1_two_mul_and_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t)
    {k : ℕ} (hk : 1 ≤ k) :
    ∃ M > 0, ∀ {n : ℕ}, 0 < n → ∀ t ≤ T,
      MemLp (tildeA1 hW α σ' X (A_mod n) t) (2 * k : ℕ) P ∧
        (eLpNorm (tildeA1 hW α σ' X (A_mod n) t) (2 * k : ℕ) P).toReal ≤ M := by
  obtain ⟨M₀, hM₀_pos, hG_unif⟩ :=
    deriv_mul_tildeA_mod_bd hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae hk
  have h2α1 : 0 < 2 * α + 1 := by linarith
  refine ⟨Real.sqrt (k * (2 * k - 1)) * M₀ *
      Real.sqrt ((T : ℝ) ^ (2 * α + 1) / (2 * α + 1)) + 1, by positivity,
    fun {n} hn t ht ↦ ?_⟩
  obtain ⟨hG_pred, hG_bd⟩ := hG_unif hn
  obtain ⟨hmem, hbd⟩ := memLp_volterraItoIntegral_two_mul_and_le hW hc hα_lo hk hG_pred
    (fun s hs ↦ (hG_bd s hs).1) hM₀_pos.le (fun s hs ↦ (hG_bd s hs).2) ht
  have heq : tildeA1 hW α σ' X (A_mod n) t =
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod n s ω')) t := by
    ext ω; exact tildeA1_def _ _ _ _ _ _ _
  rw [heq]
  exact ⟨hmem, hbd.trans (le_add_of_nonneg_right zero_le_one)⟩

/-- Decomposed modified error process
$\widetilde{Y}^{n,1}_t = \widetilde{Y}^n_t - \widetilde{A}^n_t$ (`main.tex:526, 535`), using a
modification `A_mod` of $\widetilde{A}^n$. -/
def tildeY1 {Ω : Type*} (tildeY A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  tildeY t ω - A_mod t ω

theorem tildeY1_def {Ω : Type*} (tildeY A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeY1 tildeY A_mod t ω = tildeY t ω - A_mod t ω := by rfl

@[simp]
theorem tildeY1_apply {Ω : Type*} (tildeY A_mod : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    tildeY1 tildeY A_mod t ω = tildeY t ω - A_mod t ω := by rfl

/-- Convergence of the decomposed modified error process to the remainder $Y^{n,1}_t$
(`main.tex:530`):
$\lim_{n \to \infty} \sup_{t \in [0, T]} \mathbb{E}[|\widetilde{Y}^{n,1}_t - Y^{n,1}_t|^2] = 0$. -/
theorem tendsto_sup_integral_sq_tildeY1_sub_errorRemY1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) {H β : ℝ} (hβ0 : 0 < β) (hβ1 : β ≤ 1)
    (hσ'_hol : ∀ x y, |σ' x - σ' y| ≤ H * |x - y| ^ β)
    {X_n : ℕ → ℝ≥0 → Ω → ℝ} {X : ℝ≥0 → Ω → ℝ} {tildeY A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hX_n : ∀ {n : ℕ}, 0 < n → IsEulerVolterraSolution ℱ P hW n α T X₀ σ (X_n n))
    (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    (htildeY : ∀ {n : ℕ}, 0 < n →
      IsReformedErrorSolution ℱ P hW n α T σ σ' (X_n n) X (tildeY n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t) :
    Tendsto (fun n : ℕ ↦ ⨆ t : Set.Iic T,
        ∫ ω, (tildeY1 (tildeY n) (A_mod n) t.1 ω -
          errorRemY1 hW n α σ (X_n n) X t.1 ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨B_A, _, hbd_A⟩ :=
    integral_sq_termA_sub_tildeA_le_unif hW hc hα_lo hα_hi (T := T) X₀ hσ
  obtain ⟨M_Y, _, hY_unif⟩ :=
    eLpNorm_normalizedError_two_mul_le hW hc hα_lo hα_hi X₀ hσ (T := T) (k := 1) le_rfl
  let y : ℕ → ℝ := fun n ↦ ⨆ t : Set.Iic T,
    ∫ ω, (tildeY n t.1 ω - normalizedError n α (X_n n) X t.1 ω) ^ 2 ∂P
  let a : ℕ → ℝ := fun n ↦ ⨆ t : Set.Iic T,
    ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P
  have hy_lim : Tendsto y atTop (𝓝 0) :=
    tendsto_sup_integral_sq_tildeY_sub_normalizedError hW hc hα_lo hα_hi hσ hσ' hβ0 hβ1 hσ'_hol
      hX_n hX htildeY
  have ha_lim : Tendsto a atTop (𝓝 0) :=
    tendsto_sup_integral_sq_termA_sub_tildeA hW hc hα_lo hα_hi hσ hX_n hX
  have hlim : Tendsto (fun n ↦ 2 * y n + 2 * a n) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (hy_lim.const_mul 2).add (ha_lim.const_mul 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ ↦ Real.iSup_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : 0 < n := hn
  have hnorm_lp := (normalizedError_isStronglyPredictable_memLp n α
    (hX_n hn_pos).stronglyPredictable hX.stronglyPredictable
    (hX_n hn_pos).memLp_two hX.memLp_two).2
  obtain ⟨M_tY, hM_tY⟩ := (htildeY hn_pos).eLpNorm_two_bdd
  have hy_bdd : BddAbove (Set.range fun t : Set.Iic T ↦
      ∫ ω, (tildeY n t.1 ω - normalizedError n α (X_n n) X t.1 ω) ^ 2 ∂P) := by
    refine ⟨(M_tY + M_Y) ^ 2, ?_⟩; rintro _ ⟨t, rfl⟩; dsimp only
    have hsub_lp : MemLp (fun ω ↦ tildeY n t.1 ω - normalizedError n α (X_n n) X t.1 ω) 2 P :=
      ((htildeY hn_pos).memLp_two t.1 t.2).sub (hnorm_lp t.1 t.2)
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq hsub_lp]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg
      ((eLpNorm_sub_toReal_le one_le_two ((htildeY hn_pos).memLp_two t.1 t.2)
        (hnorm_lp t.1 t.2)).trans
        (add_le_add (hM_tY t.1 t.2) (h2_eq ▸ hY_unif hn_pos (hX_n hn_pos) hX t.1 t.2))) 2
  have ha_bdd : BddAbove (Set.range fun t : Set.Iic T ↦
      ∫ ω, (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω) ^ 2 ∂P) :=
    ⟨B_A, by rintro _ ⟨t, rfl⟩; exact (hbd_A hn_pos (hX_n hn_pos) hX t.1 t.2).2.2⟩
  refine ciSup_le fun t ↦ ?_
  obtain ⟨htA_lp, hA_lp, _⟩ := hbd_A hn_pos (hX_n hn_pos) hX t.1 t.2
  have hnorm_ae := normalizedError_eq_termA_add_errorRemY1_ae hW hc hn_pos hα_lo hα_hi hσ
    (hX_n hn_pos) hX t.2
  have hae_sq : (fun ω ↦ (tildeY1 (tildeY n) (A_mod n) t.1 ω -
        errorRemY1 hW n α σ (X_n n) X t.1 ω) ^ 2) =ᵐ[P]
      fun ω ↦ ((tildeY n t.1 ω - normalizedError n α (X_n n) X t.1 ω) +
        (termA hW n α σ (X_n n) t.1 ω - tildeA hW n α σ X t.1 ω)) ^ 2 := by
    filter_upwards [hnorm_ae, hA_ae hn_pos t.1 t.2] with ω h1 h2
    rw [tildeY1_def, h1, h2]; ring
  rw [integral_congr_ae hae_sq]
  have hbd := integral_sq_add_le_two_mul
    (((htildeY hn_pos).memLp_two t.1 t.2).sub (hnorm_lp t.1 t.2)) (htA_lp.sub hA_lp)
  exact hbd.trans (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup hy_bdd t) zero_le_two)
    (mul_le_mul_of_nonneg_left (le_ciSup ha_bdd t) zero_le_two))

/-- Pathwise `P`-a.e. Volterra integral identity `\eqref{dnr1}` (`main.tex:537`) satisfied by
$\widetilde{Y}^{n,1}_t = \widetilde{Y}^n_t - \widetilde{A}^n_t$ on `[0, T]`. -/
theorem tildeY1_eq_dnr1_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {P : Measure Ω} {W : ℝ≥0 → Ω → ℝ} {hW : IsFilteredPreBrownianReal ℱ W P}
    {n : ℕ} {α : ℝ} {T : ℝ≥0} {σ σ' : ℝ → ℝ} {X_n X tildeY A_mod : ℝ≥0 → Ω → ℝ}
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY)
    (hA_ae : ∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t) :
    ∀ t ≤ T, tildeY1 tildeY A_mod t =ᵐ[P] fun ω ↦
      tildeC hW n α σ' X_n X t ω +
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * (tildeY1 tildeY A_mod s ω' + A_mod s ω'))) t ω := by
  intro t ht
  have hfun : (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
      (σ' (X s ω') * (tildeY1 tildeY A_mod s ω' + A_mod s ω'))) =
      fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * tildeY s ω') := by
    ext s ω'; rw [tildeY1_def]; ring
  rw [hfun]
  filter_upwards [hY.eq_ae t ht, hA_ae t ht] with ω h1 h2
  rw [tildeY1_def, h1, h2]; ring

/-- The decomposed modified error process $\widetilde{Y}^{n,1}_t$ solves the linear stochastic
Volterra equation `\eqref{dnr2}` (`main.tex:546`) with forcing
$\widetilde{A}^{n,1}_t + \widetilde{C}^n_t$ on `[0, T]`. -/
theorem isGeneralVolterraSolution_tildeY1 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {n : ℕ} {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0}
    {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ) (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X_n X tildeY A_mod : ℝ≥0 → Ω → ℝ}
    (hX_pred : IsStronglyPredictable ℱ X)
    (hY : IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY)
    (hA_pred : IsStronglyPredictable ℱ A_mod)
    (hA_ae : ∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t)
    (hA_lp : ∀ t ≤ T, MemLp (A_mod t) 2 P)
    (hA_bdd : ∃ M_A : ℝ, ∀ t ≤ T, (eLpNorm (A_mod t) 2 P).toReal ≤ M_A) :
    IsGeneralVolterraSolution ℱ P hW α T
      (fun t ω ↦ tildeA1 hW α σ' X A_mod t ω + tildeC hW n α σ' X_n X t ω)
      (fun s ω y ↦ σ' (X s ω) * y) (tildeY1 tildeY A_mod) := by
  obtain ⟨M_Y, hM_Y⟩ := hY.eLpNorm_two_bdd
  obtain ⟨M_A, hM_A⟩ := hA_bdd
  have hY1_eq : tildeY1 tildeY A_mod = fun t ω ↦ tildeY t ω - A_mod t ω := rfl
  have hY1_pred : IsStronglyPredictable ℱ (tildeY1 tildeY A_mod) := by
    rw [hY1_eq]; exact hY.stronglyPredictable.sub hA_pred
  have hY1_lp : ∀ t ≤ T, MemLp (tildeY1 tildeY A_mod t) 2 P := fun t ht ↦ by
    rw [congr_fun hY1_eq t]; exact (hY.memLp_two t ht).sub (hA_lp t ht)
  have hY1_bdd : ∀ t ≤ T, (eLpNorm (tildeY1 tildeY A_mod t) 2 P).toReal ≤ M_Y + M_A :=
    fun t ht ↦ by
      rw [congr_fun hY1_eq t]
      exact (eLpNorm_sub_toReal_le one_le_two (hY.memLp_two t ht) (hA_lp t ht)).trans
        (add_le_add (hM_Y t ht) (hM_A t ht))
  refine ⟨hY1_pred, hY1_lp, ⟨M_Y + M_A, hY1_bdd⟩, fun t ht ↦ ?_⟩
  have hbi₁ := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ' hX_pred hY1_pred
    hY1_lp hY1_bdd ht
  have hbi₂ := brownianIntegrable_volterraKernel_deriv_mul hα_lo hσ hσ' hX_pred hA_pred
    hA_lp hM_A ht
  have hadd := (hW.itoIntegral_add_indist hc hbi₁ hbi₂).ae_eq_eval t
  have hsum_fn : (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) *
        (σ' (X s ω') * tildeY1 tildeY A_mod s ω')) +
      (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * A_mod s ω')) =
      fun (s : ℝ≥0) ω' ↦ volterraKernel α (t : ℝ) (s : ℝ) * (σ' (X s ω') * tildeY s ω') := by
    ext s ω'; dsimp only [Pi.add_apply]; rw [tildeY1_def]; ring
  rw [hsum_fn] at hadd
  filter_upwards [hY.eq_ae t ht, hA_ae t ht, hadd] with ω h1 h2 h3
  dsimp only [Pi.add_apply] at h3
  rw [tildeY1_def, tildeA1_def, h1, h2, h3]; ring

/-- Uniform-in-`n` and uniform-in-`t` $L^2(P)$ bound on `[0, T]` for $\widetilde{Y}^{n,1}_t$. -/
theorem integral_sq_tildeY1_le_unif {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X tildeY A_mod : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsVolterraSolution ℱ P hW α T X₀ σ X →
      IsReformedErrorSolution ℱ P hW n α T σ σ' X_n X tildeY →
      (∀ t ≤ T, A_mod t =ᵐ[P] tildeA hW n α σ X t) →
      ∀ t ≤ T, ∫ ω, tildeY1 tildeY A_mod t ω ^ 2 ∂P ≤ C := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  obtain ⟨C_Y, hC_Y_pos, hY_bd⟩ := integral_sq_tildeY_le_unif hW hc hα_lo hα_hi X₀ hσ hσ'
  obtain ⟨M_A, _, hA_bd⟩ :=
    memLp_tildeA_two_mul_and_le_unif hW hc hα_lo hα_hi X₀ hσ (k := 1) le_rfl
  refine ⟨2 * C_Y + 2 * M_A ^ 2 + 1, by positivity,
    fun {n} hn {X_n X tildeY A_mod} hX_n hX hY hA_ae t ht ↦ ?_⟩
  have hA_lp : MemLp (A_mod t) 2 P :=
    (h2_eq ▸ (hA_bd hn hX t ht).1).ae_eq (hA_ae t ht).symm
  have hA_sq : ∫ ω, A_mod t ω ^ 2 ∂P ≤ M_A ^ 2 := by
    rw [← eLpNorm_two_toReal_sq_eq_integral_sq hA_lp, eLpNorm_congr_ae (hA_ae t ht), h2_eq]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (h2_eq ▸ (hA_bd hn hX t ht).2) 2
  have heq : (fun ω ↦ tildeY1 tildeY A_mod t ω ^ 2) = fun ω ↦ (tildeY t ω - A_mod t ω) ^ 2 :=
    funext fun ω ↦ by rw [tildeY1_def]
  rw [heq]
  linarith [integral_sq_sub_le_two_mul (hY.memLp_two t ht) hA_lp, hY_bd hn hX_n hX hY t ht, hA_sq]

/-! ### 5. Appendix `Lemma Hol` (`\eqref{h1}`, `\eqref{h2}`, `main.tex:1802–1834`) -/

private lemma integral_sq_volterraItoIntegral_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) {T : ℝ≥0} {C_V : ℝ} (hC_V : 0 ≤ C_V)
    (hker_V : ∀ {k : ℕ}, 1 ≤ k → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ t₂ →
      ∀ {G : ℝ≥0 → Ω → ℝ}, IsStronglyPredictable ℱ G →
      (∀ s ∈ Ioc 0 t₂, MemLp (G s) (2 * k : ℕ) P) →
      ∀ {M : ℝ}, 0 ≤ M → (∀ s ∈ Ioc 0 t₂, (eLpNorm (G s) (2 * k : ℕ) P).toReal ≤ M) →
      (eLpNorm (fun ω ↦
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω) t₂ ω -
          hW.itoIntegral (fun s ω ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω) t₁ ω)
        (2 * k : ℕ) P).toReal ≤
          Real.sqrt (k * (2 * k - 1)) * M * Real.sqrt C_V *
            ((t₂ : ℝ) - (t₁ : ℝ)) ^ (α + 1 / 2))
    {G : ℝ≥0 → Ω → ℝ} (hG_pred : IsStronglyPredictable ℱ G)
    (hG_lp : ∀ s ≤ T, MemLp (G s) (2 * 1 : ℕ) P)
    {M : ℝ} (hM : 0 ≤ M) (hG_le : ∀ s ≤ T, (eLpNorm (G s) (2 * 1 : ℕ) P).toReal ≤ M)
    {t₁ t₂ : ℝ≥0} (ht₁ : t₁ ≤ T) (ht₂ : t₂ ≤ T) :
    ∫ ω, (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) ^ 2
        ∂P ≤
      M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  have h2_eq : (2 : ℝ≥0∞) = ((2 * 1 : ℕ) : ℝ≥0∞) := by norm_num
  have hmem_t : ∀ r ≤ T, MemLp (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
      volterraKernel α (r : ℝ) (s : ℝ) * G s ω') r) 2 P := fun r hr ↦ h2_eq ▸
    (memLp_volterraItoIntegral_two_mul_and_le hW hc hα_lo (k := 1) le_rfl
      hG_pred hG_lp hM hG_le hr).1
  have hdiff_lp : MemLp (fun ω ↦
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) 2 P :=
    (hmem_t t₁ ht₁).sub (hmem_t t₂ ht₂)
  rw [← eLpNorm_two_toReal_sq_eq_integral_sq hdiff_lp]
  have hsqrt1 : Real.sqrt (((1 : ℕ) : ℝ) * (2 * ((1 : ℕ) : ℝ) - 1)) = 1 := by norm_num
  have hsq_rhs : (M * Real.sqrt C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (α + 1 / 2)) ^ 2 =
      M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hC_V, rpow_sq_of_nonneg (abs_nonneg _),
      show 2 * (α + 1 / 2) = 2 * α + 1 by ring]
  rw [← hsq_rhs]
  refine pow_le_pow_left₀ ENNReal.toReal_nonneg ?_ 2
  rcases le_total t₁ t₂ with h12 | h21
  · have hneg : (fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) =
        -(fun ω ↦
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω -
        hW.itoIntegral (fun (s : ℝ≥0) ω' ↦ volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω) := by
      ext ω; simp
    have hbd := hker_V (k := 1) le_rfl h12 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₂)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₂))
    rw [hsqrt1, one_mul, ← h2_eq] at hbd
    rw [hneg, eLpNorm_neg, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h12))]
    exact hbd
  · have hbd := hker_V (k := 1) le_rfl h21 hG_pred (fun s hs ↦ hG_lp s (hs.2.trans ht₁)) hM
      (fun s hs ↦ hG_le s (hs.2.trans ht₁))
    rw [hsqrt1, one_mul, ← h2_eq] at hbd
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h21))]
    exact hbd

/-- Appendix `Lemma Hol`, inequality `\eqref{h1}` (`main.tex:1811`): uniform-in-`n` $L^2$
Hölder continuity of $\widetilde{A}^{n,1}_t$ on `[0, T]` with exponent $2\alpha + 1$.
Note: `main.tex:1803, 1807` has typographical shorthand `\wC_t` for $\widetilde{C}^n_t$ and
`\eqref{dn3}` for `\eqref{dnr3}`. -/
theorem integral_sq_tildeA1_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} {X₀ : ℝ} {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x)
    {X : ℝ≥0 → Ω → ℝ} (hX : IsVolterraSolution ℱ P hW α T X₀ σ X)
    {A_mod : ℕ → ℝ≥0 → Ω → ℝ}
    (hA_pred : ∀ {n : ℕ}, 0 < n → IsStronglyPredictable ℱ (A_mod n))
    (hA_ae : ∀ {n : ℕ}, 0 < n → ∀ t ≤ T, A_mod n t =ᵐ[P] tildeA hW n α σ X t) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ T → t₂ ≤ T →
      ∫ ω, (tildeA1 hW α σ' X (A_mod n) t₁ ω - tildeA1 hW α σ' X (A_mod n) t₂ ω) ^ 2 ∂P ≤
        C * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  obtain ⟨M₀, hM₀_pos, hG_unif⟩ :=
    deriv_mul_tildeA_mod_bd hW hc hα_lo hα_hi hσ hσ' hX hA_pred hA_ae (k := 1) le_rfl
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  refine ⟨M₀ ^ 2 * C_V, by positivity, fun {n} hn {t₁ t₂} ht₁ ht₂ ↦ ?_⟩
  obtain ⟨hG_pred, hG_bd⟩ := hG_unif hn
  simp_rw [tildeA1_def]
  exact integral_sq_volterraItoIntegral_sub_le hW hc hα_lo hC_V_pos.le hker_V hG_pred
    (fun s hs ↦ (hG_bd s hs).1) hM₀_pos.le (fun s hs ↦ (hG_bd s hs).2) ht₁ ht₂

/-- Appendix `Lemma Hol`, inequality `\eqref{h2}` (`main.tex:1815`): uniform-in-`n` $L^2$
Hölder continuity of $\widetilde{C}^n_t$ on `[0, T]` with exponent $2\alpha + 1$.
Note: `main.tex:1803, 1807` has typographical shorthand `\wC_t` for $\widetilde{C}^n_t$ and
`\eqref{dn3}` for `\eqref{dnr3}`. -/
theorem integral_sq_tildeC_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ≥0 → Ω → ℝ} (hW : IsFilteredPreBrownianReal ℱ W P)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t ↦ W t ω))
    {α : ℝ} (hα_lo : -(1 / 2 : ℝ) < α) (hα_hi : α < 1 / 2)
    {T : ℝ≥0} (X₀ : ℝ) {L : ℝ≥0} {σ σ' : ℝ → ℝ} (hσ : LipschitzWith L σ)
    (hσ' : ∀ x, HasDerivAt σ (σ' x) x) :
    ∃ C > 0, ∀ {n : ℕ}, 0 < n → ∀ {X_n X : ℝ≥0 → Ω → ℝ},
      IsEulerVolterraSolution ℱ P hW n α T X₀ σ X_n →
      IsStronglyPredictable ℱ X →
      ∀ {t₁ t₂ : ℝ≥0}, t₁ ≤ T → t₂ ≤ T →
        ∫ ω, (tildeC hW n α σ' X_n X t₁ ω - tildeC hW n α σ' X_n X t₂ ω) ^ 2 ∂P ≤
          C * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by
  obtain ⟨B₀, hB₀_pos, hG_unif⟩ :=
    deriv_mul_gridDiff_unif_bd hW hc hα_lo hα_hi (T := T) X₀ hσ hσ' (k := 1) le_rfl
  obtain ⟨C_V, hC_V_pos, hker_V⟩ := eLpNorm_volterraItoIntegral_sub_two_mul_le hW hc hα_lo hα_hi
  refine ⟨B₀ ^ 2 * C_V, by positivity, fun {n} hn {X_n X} hX_n hX_pred {t₁ t₂} ht₁ ht₂ ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨hG_pred, hG_bd⟩ := hG_unif hn hX_n hX_pred
  let G : ℝ≥0 → Ω → ℝ := fun s ω ↦ σ' (X s ω) * (X_n (etaLeft n s) ω - X_n s ω)
  let M : ℝ := B₀ * (n : ℝ) ^ (-(α + 1 / 2))
  have hsub_eq : (fun ω ↦ (tildeC hW n α σ' X_n X t₁ ω - tildeC hW n α σ' X_n X t₂ ω) ^ 2) =
      fun ω ↦ (n : ℝ) ^ (2 * α + 1) * (hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t₁ : ℝ) (s : ℝ) * G s ω') t₁ ω -
      hW.itoIntegral (fun (s : ℝ≥0) ω' ↦
        volterraKernel α (t₂ : ℝ) (s : ℝ) * G s ω') t₂ ω) ^ 2 := by
    ext ω
    rw [tildeC_def, tildeC_def, ← mul_sub, mul_pow, rpow_sq_of_nonneg hn_pos.le,
      show 2 * (α + 1 / 2) = 2 * α + 1 by ring]
  rw [hsub_eq, integral_const_mul]
  have hinc := integral_sq_volterraItoIntegral_sub_le hW hc hα_lo hC_V_pos.le hker_V hG_pred
    (fun s hs ↦ (hG_bd s hs).1) (by positivity) (fun s hs ↦ (hG_bd s hs).2) ht₁ ht₂
  have hcancel : (n : ℝ) ^ (2 * α + 1) * M ^ 2 = B₀ ^ 2 := by
    dsimp only [M]
    rw [mul_pow, rpow_sq_of_nonneg hn_pos.le, show 2 * -(α + 1 / 2) = -(2 * α + 1) by ring,
      mul_left_comm, ← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, mul_one]
  calc (n : ℝ) ^ (2 * α + 1) * ∫ ω, _ ∂P
      ≤ (n : ℝ) ^ (2 * α + 1) * (M ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1)) :=
        mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg hn_pos.le _)
    _ = ((n : ℝ) ^ (2 * α + 1) * M ^ 2) * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by ring
    _ = B₀ ^ 2 * C_V * |(t₁ : ℝ) - (t₂ : ℝ)| ^ (2 * α + 1) := by rw [hcancel]

end

end

end Papers.arxiv_2203_02460

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michaël Lalancette, Robert Zimmerman, "A
   new family of smooth copulas with arbitrarily irregular densities", arXiv:2204.04336,
   https://arxiv.org/abs/2204.04336. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_04336.Construction
public import PaperLib.Probability.Copula.Multivariate.Calculus
public import PaperLib.Statistics.Dependence.Concordance.Spearman

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor

/-!
# Spearman's Rank Correlation for Cyclic Copulas

This module formalizes Proposition 3 and the signed bivariate
Spearman's $\rho$ remark from Section 4 of Lalancette and Zimmerman (`arXiv:2204.04336`).

## Main declarations

* `Papers.arxiv_2204_04336.bivariateCopulaOfDensity`,
  `Papers.arxiv_2204_04336.bivariateSignedCopulaOfDensity`: bivariate copulas $C_f$ and
  $C_{f, \mathrm{sgn}}$ viewed in `ProbabilityTheory.Copula`.
* `Papers.arxiv_2204_04336.spearmanRho_bivariateCopulaOfDensity`,
  `Papers.arxiv_2204_04336.spearmanRho_bivariateCopulaOfDensity_mem_Ioo`: exact formula
  $\rho_{C_f} = 6 \int_0^1 x(1 - x) f(x)\,dx - 1$ and strict range $\rho_{C_f} \in (-1, 1/2)$.
* `Papers.arxiv_2204_04336.concentratedZeroDensity`,
  `Papers.arxiv_2204_04336.concentratedHalfDensity`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_concentratedZeroDensity`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_concentratedHalfDensity`: explicit unit-density
  sequences approaching the endpoints $-1$ and $1/2$.
* `Papers.arxiv_2204_04336.spearmanRho_bivariateSignedCopulaOfDensity_of_ne`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_signed_concentratedZeroDensity`: signed bivariate
  Spearman's $\rho = 1 - 6 \int_0^1 x(1 - x) f(x)\,dx$ for opposite signs and convergence to $1$.

## Source correspondence

Corresponds to `copula_density.tex`:
* , :
  `Papers.arxiv_2204_04336.spearmanRho_bivariateCopulaOfDensity`,
  `Papers.arxiv_2204_04336.spearmanRho_bivariateCopulaOfDensity_mem_Ioo`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_concentratedZeroDensity`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_concentratedHalfDensity`.
* Section 4,  (bivariate opposite-sign remark):
  `Papers.arxiv_2204_04336.spearmanRho_bivariateSignedCopulaOfDensity_of_ne`,
  `Papers.arxiv_2204_04336.tendsto_spearmanRho_signed_concentratedZeroDensity`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Asymptotics ENNReal Topology

namespace Papers.arxiv_2204_04336

/-! ### 1. Bivariate Copula Views and Spearman's Rank Correlation -/

/-- The bivariate copula `C_f` (`d = 2`) induced by a univariate unit density `f`, viewed as a
`ProbabilityTheory.Copula`. -/
def bivariateCopulaOfDensity (f : ℝ → ℝ) (hf : IsUnitDensity f) : Copula :=
  MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf)

/-- Definitional unfolding of `bivariateCopulaOfDensity`. -/
theorem bivariateCopulaOfDensity_def (f : ℝ → ℝ) (hf : IsUnitDensity f) :
    bivariateCopulaOfDensity f hf =
      MultivariateCopula.equivBivariate (copulaOfDensity 2 le_rfl f hf) :=
  (rfl)

/-- Pointwise evaluation of `bivariateCopulaOfDensity`. -/
@[simp, grind =]
theorem bivariateCopulaOfDensity_apply (f : ℝ → ℝ) (hf : IsUnitDensity f)
    (u v : unitInterval) :
    bivariateCopulaOfDensity f hf u v = copulaOfDensity 2 le_rfl f hf ![u, v] :=
  MultivariateCopula.equivBivariate_apply _ u v

/-- The signed bivariate copula `C_{f, sgn}` (`d = 2`) induced by a sign vector
`sgn : Fin 2 → Bool` and a univariate unit density `f`, viewed as a `ProbabilityTheory.Copula`. -/
def bivariateSignedCopulaOfDensity (sgn : Fin 2 → Bool) (f : ℝ → ℝ)
    (hf : IsUnitDensity f) : Copula :=
  MultivariateCopula.equivBivariate (signedCopulaOfDensity 2 le_rfl sgn f hf)

/-- Definitional unfolding of `bivariateSignedCopulaOfDensity`. -/
theorem bivariateSignedCopulaOfDensity_def (sgn : Fin 2 → Bool) (f : ℝ → ℝ)
    (hf : IsUnitDensity f) :
    bivariateSignedCopulaOfDensity sgn f hf =
      MultivariateCopula.equivBivariate (signedCopulaOfDensity 2 le_rfl sgn f hf) :=
  (rfl)

/-- Pointwise evaluation of `bivariateSignedCopulaOfDensity`. -/
@[simp, grind =]
theorem bivariateSignedCopulaOfDensity_apply (sgn : Fin 2 → Bool) (f : ℝ → ℝ)
    (hf : IsUnitDensity f) (u v : unitInterval) :
    bivariateSignedCopulaOfDensity sgn f hf u v =
      signedCopulaOfDensity 2 le_rfl sgn f hf ![u, v] :=
  MultivariateCopula.equivBivariate_apply _ u v

/-- When `sgn = fun _ ↦ false`, `bivariateSignedCopulaOfDensity` coincides with
`bivariateCopulaOfDensity`. -/
@[simp]
theorem bivariateSignedCopulaOfDensity_false (f : ℝ → ℝ) (hf : IsUnitDensity f) :
    bivariateSignedCopulaOfDensity (fun _ ↦ false) f hf = bivariateCopulaOfDensity f hf := by
  ext u v
  simp

private def unitSquare : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1

private lemma measurableSet_unitSquare : MeasurableSet unitSquare :=
  measurableSet_Icc.prod measurableSet_Icc

private lemma volume_unitSquare : volume unitSquare = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, Measure.prod_prod]
  simp

private def signedBivDens (sgn : Fin 2 → Bool) (f : ℝ → ℝ) (v : ℝ × ℝ) : ℝ :=
  f (Int.fract ((if sgn 0 then (-1 : ℝ) else 1) * v.1 + (if sgn 1 then (-1 : ℝ) else 1) * v.2))

private lemma measurable_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (signedBivDens sgn f) :=
  hf.comp (Measurable.fract ((measurable_const.mul measurable_fst).add
    (measurable_const.mul measurable_snd)))

private lemma signedBivDens_nonneg (sgn : Fin 2 → Bool) {f : ℝ → ℝ} (hf : IsUnitDensity f)
    (v : ℝ × ℝ) : 0 ≤ signedBivDens sgn f v :=
  hf.nonneg ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩

private lemma signedCopulaDensityReal_finTwoArrow_symm (sgn : Fin 2 → Bool) (f : ℝ → ℝ)
    (v : ℝ × ℝ) :
    signedCopulaDensityReal sgn f (MeasurableEquiv.finTwoArrow.symm v) = signedBivDens sgn f v := by
  rw [signedCopulaDensityReal_apply, Fin.sum_univ_two]
  rfl

private lemma integrableOn_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    IntegrableOn (signedBivDens sgn f) unitSquare := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e.symm volume volume := by
    rw [Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).symm
  have hpre : e.symm ⁻¹' unitCube 2 = unitSquare := by
    ext ⟨x, y⟩
    simp only [e, Set.mem_preimage, MeasurableEquiv.finTwoArrow_symm_apply, mem_unitCube,
      Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, unitSquare, Set.mem_prod]
  have hint : IntegrableOn (fun v ↦ signedCopulaDensityReal sgn f (e.symm v)) unitSquare := by
    rw [← hpre]
    exact (hmp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr
      (integrableOn_signedCopulaDensityReal sgn hf)
  simpa only [e, signedCopulaDensityReal_finTwoArrow_symm] using hint

private lemma integrableOn_fst_mul_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    IntegrableOn (fun v : ℝ × ℝ ↦ v.1 * signedBivDens sgn f v) unitSquare := by
  refine (integrableOn_signedBivDens sgn hf).bdd_mul (c := 1) measurable_fst.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_unitSquare]
  exact Eventually.of_forall fun v hv ↦ by rw [Real.norm_of_nonneg hv.1.1]; exact hv.1.2

private lemma integrableOn_snd_mul_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    IntegrableOn (fun v : ℝ × ℝ ↦ v.2 * signedBivDens sgn f v) unitSquare := by
  refine (integrableOn_signedBivDens sgn hf).bdd_mul (c := 1) measurable_snd.aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_unitSquare]
  exact Eventually.of_forall fun v hv ↦ by rw [Real.norm_of_nonneg hv.2.1]; exact hv.2.2

private lemma integrableOn_fst_mul_snd_mul_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    IntegrableOn (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens sgn f v) unitSquare := by
  refine (integrableOn_signedBivDens sgn hf).bdd_mul (c := 1)
    (measurable_fst.mul measurable_snd).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_unitSquare]
  refine Eventually.of_forall fun v hv ↦ ?_
  rw [Real.norm_of_nonneg (mul_nonneg hv.1.1 hv.2.1)]
  exact (mul_le_mul hv.1.2 hv.2.2 hv.2.1 zero_le_one).trans_eq (one_mul 1)

private lemma cdf_bivariateSignedCopulaOfDensity (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    (bivariateSignedCopulaOfDensity sgn f hf).cdf x y =
      ∫ v in Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y, signedBivDens sgn f v := by
  rw [Copula.cdf_of_mem_Icc _ hx hy, bivariateSignedCopulaOfDensity_apply,
    signedCopulaOfDensity_apply, measureReal_def, signedCopulaMeasure_def,
    withDensity_apply _ (MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic)]
  have hint : Integrable ((unitCube 2).indicator (signedCopulaDensityReal sgn f)) volume :=
    (integrable_indicator_iff (measurableSet_unitCube 2)).mpr
      (integrableOn_signedCopulaDensityReal sgn hf)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.univ.pi fun j : Fin 2 ↦
      Set.Iic ((![(⟨x, hx⟩ : unitInterval), ⟨y, hy⟩] j : unitInterval) : ℝ))]
      (unitCube 2).indicator (signedCopulaDensityReal sgn f) :=
    Eventually.of_forall fun u ↦
      Set.indicator_nonneg (fun w _ ↦ signedCopulaDensityReal_nonneg sgn hf w) u
  rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn hnn,
    setIntegral_indicator (measurableSet_unitCube 2),
    ENNReal.toReal_ofReal (setIntegral_nonneg
      ((MeasurableSet.univ_pi fun _ ↦ measurableSet_Iic).inter (measurableSet_unitCube 2))
      fun w _ ↦ signedCopulaDensityReal_nonneg sgn hf w)]
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hmp : MeasurePreserving e.symm volume volume := by
    rw [Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).symm
  have hinter : (Set.univ.pi fun j : Fin 2 ↦
      Set.Iic ((![(⟨x, hx⟩ : unitInterval), ⟨y, hy⟩] j : unitInterval) : ℝ)) ∩ unitCube 2 =
      Set.univ.pi fun j : Fin 2 ↦ Set.Icc (0 : ℝ) (![x, y] j) := by
    ext u
    simp only [Set.mem_inter_iff, Set.mem_univ_pi, Set.mem_Iic, mem_unitCube, Set.mem_Icc,
      Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h3.1, h1⟩, ⟨h4.1, h2⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h2, h4⟩, ⟨⟨h1, h2.trans hx.2⟩, ⟨h3, h4.trans hy.2⟩⟩⟩⟩
  have hpre : e.symm ⁻¹' (Set.univ.pi fun j : Fin 2 ↦ Set.Icc (0 : ℝ) (![x, y] j)) =
      Set.Icc (0 : ℝ) x ×ˢ Set.Icc (0 : ℝ) y := by
    ext ⟨u₁, u₂⟩
    simp only [e, Set.mem_preimage, MeasurableEquiv.finTwoArrow_symm_apply, Set.mem_univ_pi,
      Set.mem_Icc, Fin.forall_fin_two, Fin.cons_zero, Fin.cons_one, Matrix.cons_val_zero,
      Matrix.cons_val_one, Set.mem_prod]
  rw [hinter, ← hmp.setIntegral_preimage_emb e.symm.measurableEmbedding
    (signedCopulaDensityReal sgn f) _, hpre]
  simp_rw [show ∀ v : ℝ × ℝ, signedCopulaDensityReal sgn f (e.symm v) = signedBivDens sgn f v from
    signedCopulaDensityReal_finTwoArrow_symm sgn f]

private lemma integral_cdf_bivariateSignedCopulaOfDensity (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (∫ z in unitSquare, (bivariateSignedCopulaOfDensity sgn f hf).cdf z.1 z.2) =
      ∫ v in unitSquare, (1 - v.1) * (1 - v.2) * signedBivDens sgn f v := by
  let μ := volume.restrict unitSquare
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ, volume_unitSquare]⟩
  have hcongr : EqOn (fun z : ℝ × ℝ ↦ (bivariateSignedCopulaOfDensity sgn f hf).cdf z.1 z.2)
      (fun z : ℝ × ℝ ↦ ∫ v in unitSquare,
        (Set.Iic z.1 ×ˢ Set.Iic z.2).indicator (signedBivDens sgn f) v)
      unitSquare := by
    intro z hz
    dsimp only
    rw [cdf_bivariateSignedCopulaOfDensity sgn hf hz.1 hz.2,
      setIntegral_indicator (measurableSet_Iic.prod measurableSet_Iic)]
    congr 2
    rw [unitSquare, Set.prod_inter_prod]
    rcases hz with ⟨⟨_, hz1⟩, ⟨_, hz2⟩⟩
    refine congr_arg₂ (· ×ˢ ·) ?_ ?_
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hz1⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
    · ext w
      simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hz2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  rw [setIntegral_congr_fun measurableSet_unitSquare hcongr]
  change ∫ z, ∫ v, (Set.Iic z.1 ×ˢ Set.Iic z.2).indicator (signedBivDens sgn f) v ∂μ ∂μ = _
  have haesm : AEStronglyMeasurable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (Set.Iic p.1.1 ×ˢ Set.Iic p.1.2).indicator (signedBivDens sgn f) p.2) (μ.prod μ) := by
    have hset : MeasurableSet {p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 ∈ Set.Iic p.1.1 ×ˢ Set.Iic p.1.2} :=
      (measurableSet_le (measurable_fst.comp measurable_snd)
        (measurable_fst.comp measurable_fst)).inter
        (measurableSet_le (measurable_snd.comp measurable_snd)
          (measurable_snd.comp measurable_fst))
    exact ((measurable_signedBivDens sgn hf.measurable).comp measurable_snd |>.indicator
      hset).aestronglyMeasurable
  have hint_prod : Integrable
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) ↦
        (Set.Iic p.1.1 ×ˢ Set.Iic p.1.2).indicator (signedBivDens sgn f) p.2) (μ.prod μ) := by
    refine ((integrableOn_signedBivDens sgn hf).comp_snd (μ := μ)).mono' haesm
      (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (Set.indicator_nonneg
      (fun v _ ↦ signedBivDens_nonneg sgn hf v) p.2)]
    exact Set.indicator_le_self' (fun v _ ↦ signedBivDens_nonneg sgn hf v) p.2
  rw [integral_integral_swap hint_prod]
  refine setIntegral_congr_fun measurableSet_unitSquare fun v hv ↦ ?_
  have hswap_ind : ∀ z : ℝ × ℝ,
      (Set.Iic z.1 ×ˢ Set.Iic z.2).indicator (signedBivDens sgn f) v =
        (Set.Ici v.1 ×ˢ Set.Ici v.2).indicator (fun _ ↦ signedBivDens sgn f v) z := by
    intro z
    by_cases hzv : v.1 ≤ z.1 ∧ v.2 ≤ z.2
    · have h1 : v ∈ Set.Iic z.1 ×ˢ Set.Iic z.2 := hzv
      have h2 : z ∈ Set.Ici v.1 ×ˢ Set.Ici v.2 := hzv
      rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    · have h1 : v ∉ Set.Iic z.1 ×ˢ Set.Iic z.2 := hzv
      have h2 : z ∉ Set.Ici v.1 ×ˢ Set.Ici v.2 := hzv
      rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp_rw [hswap_ind]
  rw [integral_indicator_const _ (measurableSet_Ici.prod measurableSet_Ici), smul_eq_mul]
  congr 1
  rw [measureReal_def, Measure.restrict_apply (measurableSet_Ici.prod measurableSet_Ici)]
  have hinter : (Set.Ici v.1 ×ˢ Set.Ici v.2) ∩ unitSquare =
      Set.Icc v.1 1 ×ˢ Set.Icc v.2 1 := by
    ext z
    simp only [unitSquare, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ici, Set.mem_Icc]
    exact ⟨fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3.2⟩, ⟨h2, h4.2⟩⟩,
      fun ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ ↦ ⟨⟨h1, h3⟩, ⟨⟨hv.1.1.trans h1, h2⟩, ⟨hv.2.1.trans h3, h4⟩⟩⟩⟩
  rw [hinter, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_mul (sub_nonneg.mpr hv.1.2),
    ENNReal.toReal_ofReal (mul_nonneg (sub_nonneg.mpr hv.1.2) (sub_nonneg.mpr hv.2.2))]

private lemma integral_signedBivDens_unitSquare (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (∫ v in unitSquare, signedBivDens sgn f v) = 1 := by
  rw [unitSquare, Measure.volume_eq_prod, setIntegral_prod _ (integrableOn_signedBivDens sgn hf)]
  have hinner : ∀ x : ℝ, (∫ y in Set.Icc (0 : ℝ) 1, signedBivDens sgn f (x, y)) = 1 := by
    intro x
    simp only [signedBivDens]
    cases h1 : sgn 1
    · simpa [add_comm] using
        (integral_Icc_fract_add_const hf.integrableOn ((if sgn 0 then (-1 : ℝ) else 1) * x)).trans
          hf.integral_eq_one
    · simpa [neg_one_mul, add_comm] using
        (integral_Icc_fract_neg_add_const hf.integrableOn
          ((if sgn 0 then (-1 : ℝ) else 1) * x)).trans hf.integral_eq_one
  simp_rw [hinner]
  simp [measureReal_def]

private lemma integral_fst_mul_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.1 * signedBivDens sgn f v) = 1 / 2 := by
  rw [unitSquare, Measure.volume_eq_prod,
    setIntegral_prod _ (integrableOn_fst_mul_signedBivDens sgn hf)]
  have hinner : ∀ x : ℝ, (∫ y in Set.Icc (0 : ℝ) 1, x * signedBivDens sgn f (x, y)) = x := by
    intro x
    rw [integral_const_mul]
    have hy : (∫ y in Set.Icc (0 : ℝ) 1, signedBivDens sgn f (x, y)) = 1 := by
      simp only [signedBivDens]
      cases h1 : sgn 1
      · simpa [add_comm] using
          (integral_Icc_fract_add_const hf.integrableOn ((if sgn 0 then (-1 : ℝ) else 1) * x)).trans
            hf.integral_eq_one
      · simpa [neg_one_mul, add_comm] using
          (integral_Icc_fract_neg_add_const hf.integrableOn
            ((if sgn 0 then (-1 : ℝ) else 1) * x)).trans hf.integral_eq_one
    rw [hy, mul_one]
  simp_rw [hinner]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma integral_snd_mul_signedBivDens (sgn : Fin 2 → Bool) {f : ℝ → ℝ}
    (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.2 * signedBivDens sgn f v) = 1 / 2 := by
  have hint : Integrable (fun v : ℝ × ℝ ↦ v.2 * signedBivDens sgn f v)
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← unitSquare]
    exact integrableOn_snd_mul_signedBivDens sgn hf
  rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm _ hint]
  have hinner : ∀ y : ℝ, (∫ x in Set.Icc (0 : ℝ) 1, y * signedBivDens sgn f (x, y)) = y := by
    intro y
    rw [integral_const_mul]
    have hx : (∫ x in Set.Icc (0 : ℝ) 1, signedBivDens sgn f (x, y)) = 1 := by
      simp only [signedBivDens]
      cases h0 : sgn 0
      · simpa using
          (integral_Icc_fract_add_const hf.integrableOn ((if sgn 1 then (-1 : ℝ) else 1) * y)).trans
            hf.integral_eq_one
      · simpa [neg_one_mul] using
          (integral_Icc_fract_neg_add_const hf.integrableOn
            ((if sgn 1 then (-1 : ℝ) else 1) * y)).trans hf.integral_eq_one
    rw [hx, mul_one]
  simp_rw [hinner]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_id]
  norm_num

private lemma spearmanRho_bivariateSignedCopulaOfDensity_eq_twelve_mul (sgn : Fin 2 → Bool)
    {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateSignedCopulaOfDensity sgn f hf).spearmanRho =
      12 * (∫ v in unitSquare, v.1 * v.2 * signedBivDens sgn f v) - 3 := by
  rw [Copula.spearmanRho_eq_setIntegral, ← unitSquare,
    integral_cdf_bivariateSignedCopulaOfDensity sgn hf]
  have hint_g := integrableOn_signedBivDens sgn hf
  have hint_1 := integrableOn_fst_mul_signedBivDens sgn hf
  have hint_2 := integrableOn_snd_mul_signedBivDens sgn hf
  have hint_12 := integrableOn_fst_mul_snd_mul_signedBivDens sgn hf
  have h1 : (∫ v in unitSquare, (1 - v.1) * (1 - v.2) * signedBivDens sgn f v) =
      ∫ v in unitSquare,
        (signedBivDens sgn f v - v.1 * signedBivDens sgn f v - v.2 * signedBivDens sgn f v) +
          v.1 * v.2 * signedBivDens sgn f v :=
    setIntegral_congr_fun measurableSet_unitSquare fun v _ ↦ by ring
  rw [h1, integral_add (f := fun v ↦ signedBivDens sgn f v - v.1 * signedBivDens sgn f v -
      v.2 * signedBivDens sgn f v) (g := fun v ↦ v.1 * v.2 * signedBivDens sgn f v)
      ((hint_g.sub hint_1).sub hint_2) hint_12,
    integral_sub (f := fun v ↦ signedBivDens sgn f v - v.1 * signedBivDens sgn f v)
      (g := fun v ↦ v.2 * signedBivDens sgn f v) (hint_g.sub hint_1) hint_2,
    integral_sub (f := signedBivDens sgn f) (g := fun v ↦ v.1 * signedBivDens sgn f v)
      hint_g hint_1,
    integral_signedBivDens_unitSquare sgn hf, integral_fst_mul_signedBivDens sgn hf,
    integral_snd_mul_signedBivDens sgn hf]
  ring

private lemma integrableOn_Icc_mul_pow_mul {f : ℝ → ℝ} (hf : IsUnitDensity f) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * f x) (Set.Icc (0 : ℝ) 1) := by
  refine hf.integrableOn.bdd_mul (c := 1) (measurable_id.pow_const k).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (pow_nonneg hx.1 k)]
  exact pow_le_one₀ hx.1 hx.2

private lemma integrableOn_Icc_linear_mul {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    IntegrableOn (fun x : ℝ ↦ x * (1 - x) * f x) (Set.Icc (0 : ℝ) 1) := by
  refine ((integrableOn_Icc_mul_pow_mul hf 1).sub (integrableOn_Icc_mul_pow_mul hf 2)).congr_fun
    (fun x _ ↦ ?_) measurableSet_Icc
  dsimp only [Pi.sub_apply]; ring

private lemma inner_mul_fract_add_eq {f : ℝ → ℝ} (hf : IsUnitDensity f) {u₁ : ℝ}
    (hu₁ : u₁ ∈ Set.Ioo (0 : ℝ) 1) :
    (∫ u₂ in Set.Icc (0 : ℝ) 1, u₂ * f (Int.fract (u₁ + u₂))) =
      (∫ w in Set.Icc (0 : ℝ) 1, w * f w) - u₁ + ∫ w in Set.Icc (0 : ℝ) u₁, f w := by
  have hint1 : IntegrableOn (fun w : ℝ ↦ w * f w) (Set.Icc (0 : ℝ) 1) := by
    simpa only [pow_one] using integrableOn_Icc_mul_pow_mul hf 1
  rw [integral_Icc_eq_integral_Ioc]
  have hunion : Set.Ioc (0 : ℝ) (1 - u₁) ∪ Set.Ioc (1 - u₁) 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc (by linarith [hu₁.2]) (by linarith [hu₁.1])
  have hint_full : IntegrableOn (fun u₂ : ℝ ↦ u₂ * f (Int.fract (u₁ + u₂)))
      (Set.Ioc (0 : ℝ) (1 - u₁) ∪ Set.Ioc (1 - u₁) 1) := by
    rw [hunion, ← integrableOn_Icc_iff_integrableOn_Ioc]
    have hshift : IntegrableOn (fun u₂ : ℝ ↦ f (Int.fract (u₁ + u₂))) (Set.Icc (0 : ℝ) 1) := by
      simpa only [add_comm] using integrableOn_Icc_fract_add_const hf.integrableOn u₁
    refine hshift.bdd_mul (c := 1) measurable_id.aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    exact Eventually.of_forall fun u₂ hu₂ ↦ by rw [Real.norm_of_nonneg hu₂.1]; exact hu₂.2
  rw [← hunion, setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
    hint_full.left_of_union hint_full.right_of_union]
  have hleft : (∫ u₂ in Set.Ioc (0 : ℝ) (1 - u₁), u₂ * f (Int.fract (u₁ + u₂))) =
      ∫ w in Set.Ioc u₁ 1, (w - u₁) * f w := by
    have hcongr : ∀ᵐ u₂ ∂volume, u₂ ∈ Set.Ioc (0 : ℝ) (1 - u₁) →
        u₂ * f (Int.fract (u₁ + u₂)) = ((u₂ + u₁) - u₁) * f (u₂ + u₁) := by
      filter_upwards [Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1 - u₁)] with u₂ hu₂ hu₂_mem
      have hu₂_oo : u₂ ∈ Set.Ioo (0 : ℝ) (1 - u₁) := hu₂.mpr hu₂_mem
      rw [Int.fract_eq_self.mpr ⟨by linarith [hu₁.1, hu₂_oo.1], by linarith [hu₂_oo.2]⟩,
        add_sub_cancel_right, add_comm u₁ u₂]
    have hpre : (· + u₁) ⁻¹' Set.Ioc u₁ 1 = Set.Ioc (0 : ℝ) (1 - u₁) := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [setIntegral_congr_ae measurableSet_Ioc hcongr, ← hpre,
      (measurePreserving_add_right volume u₁).setIntegral_preimage_emb
        (Homeomorph.addRight u₁).measurableEmbedding (fun w ↦ (w - u₁) * f w) (Set.Ioc u₁ 1)]
  have hright : (∫ u₂ in Set.Ioc (1 - u₁) 1, u₂ * f (Int.fract (u₁ + u₂))) =
      ∫ w in Set.Ioc (0 : ℝ) u₁, (w - u₁ + 1) * f w := by
    have hcongr : EqOn (fun u₂ : ℝ ↦ u₂ * f (Int.fract (u₁ + u₂)))
        (fun u₂ : ℝ ↦ ((u₂ + (u₁ - 1)) - u₁ + 1) * f (u₂ + (u₁ - 1)))
        (Set.Ioc (1 - u₁) 1) := by
      intro u₂ hu₂
      dsimp only
      have heq : u₁ + u₂ = (u₂ + (u₁ - 1)) + (1 : ℤ) := by push_cast; ring
      rw [heq, Int.fract_add_intCast,
        Int.fract_eq_self.mpr ⟨by linarith [hu₂.1], by linarith [hu₁.2, hu₂.2]⟩]
      ring
    have hpre : (· + (u₁ - 1)) ⁻¹' Set.Ioc (0 : ℝ) u₁ = Set.Ioc (1 - u₁) 1 := by
      ext x; simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> intro h <;> constructor <;> linarith
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr, ← hpre,
      (measurePreserving_add_right volume (u₁ - 1)).setIntegral_preimage_emb
        (Homeomorph.addRight (u₁ - 1)).measurableEmbedding
        (fun w ↦ (w - u₁ + 1) * f w) (Set.Ioc (0 : ℝ) u₁)]
  rw [hleft, hright]
  have hunion2 : Set.Ioc (0 : ℝ) u₁ ∪ Set.Ioc u₁ 1 = Set.Ioc (0 : ℝ) 1 :=
    Set.Ioc_union_Ioc_eq_Ioc hu₁.1.le hu₁.2.le
  have hint_sub_ioc : IntegrableOn (fun w : ℝ ↦ (w - u₁) * f w)
      (Set.Ioc (0 : ℝ) u₁ ∪ Set.Ioc u₁ 1) := by
    rw [hunion2, ← integrableOn_Icc_iff_integrableOn_Ioc]
    refine hf.integrableOn.bdd_mul (c := 1)
      (measurable_id.sub measurable_const).aestronglyMeasurable ?_
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun w hw ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hw.1, hw.2, hu₁.1, hu₁.2]
  have hint_f_u₁ : IntegrableOn f (Set.Ioc (0 : ℝ) u₁) :=
    ((integrableOn_Icc_iff_integrableOn_Ioc).mp hf.integrableOn).mono_set
      (Set.Ioc_subset_Ioc_right hu₁.2.le)
  have hsplit_r : (∫ w in Set.Ioc (0 : ℝ) u₁, (w - u₁ + 1) * f w) =
      (∫ w in Set.Ioc (0 : ℝ) u₁, (w - u₁) * f w) + ∫ w in Set.Ioc (0 : ℝ) u₁, f w := by
    rw [← integral_add hint_sub_ioc.left_of_union hint_f_u₁]
    exact setIntegral_congr_fun measurableSet_Ioc fun w _ ↦ by ring
  rw [hsplit_r, add_comm (∫ w in Set.Ioc u₁ 1, (w - u₁) * f w), add_right_comm,
    ← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint_sub_ioc.left_of_union hint_sub_ioc.right_of_union,
    hunion2, ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_congr_fun measurableSet_Icc
      (show EqOn (fun w : ℝ ↦ (w - u₁) * f w) (fun w : ℝ ↦ w * f w - u₁ * f w)
        (Set.Icc (0 : ℝ) 1) from fun w _ ↦ by ring),
    integral_sub hint1 (hf.integrableOn.const_mul u₁),
    integral_const_mul, hf.integral_eq_one, mul_one]

private lemma integral_unitSquare_mul_fract_add {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.1 * v.2 * signedBivDens (fun _ ↦ false) f v) =
      1 / 6 + (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
  have hint1 : IntegrableOn (fun w : ℝ ↦ w * f w) (Set.Icc (0 : ℝ) 1) := by
    simpa only [pow_one] using integrableOn_Icc_mul_pow_mul hf 1
  rw [unitSquare, Measure.volume_eq_prod,
    setIntegral_prod _ (integrableOn_fst_mul_snd_mul_signedBivDens (fun _ ↦ false) hf)]
  have houter_congr : ∀ᵐ u₁ ∂volume, u₁ ∈ Set.Icc (0 : ℝ) 1 →
      (∫ u₂ in Set.Icc (0 : ℝ) 1, u₁ * u₂ * signedBivDens (fun _ ↦ false) f (u₁, u₂)) =
        u₁ * ((∫ w in Set.Icc (0 : ℝ) 1, w * f w) - u₁ + ∫ w in Set.Icc (0 : ℝ) u₁, f w) := by
    filter_upwards [Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with u₁ hu₁ hu₁_mem
    have hsimp : (fun u₂ : ℝ ↦ u₁ * u₂ * signedBivDens (fun _ ↦ false) f (u₁, u₂)) =
        fun u₂ : ℝ ↦ u₁ * (u₂ * f (Int.fract (u₁ + u₂))) := by
      ext u₂; simp only [signedBivDens, Bool.false_eq_true, ↓reduceIte, one_mul]; ring
    rw [hsimp, integral_const_mul, inner_mul_fract_add_eq hf (hu₁.mpr hu₁_mem)]
  rw [setIntegral_congr_ae measurableSet_Icc houter_congr]
  set M₁ : ℝ := ∫ w in Set.Icc (0 : ℝ) 1, w * f w
  let μ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hfin : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hcongr3 : EqOn (fun u₁ : ℝ ↦ u₁ * ∫ w in Set.Icc (0 : ℝ) u₁, f w)
      (fun u₁ : ℝ ↦ ∫ w in Set.Icc (0 : ℝ) 1,
        (Set.Iic u₁).indicator (fun w ↦ u₁ * f w) w) (Set.Icc (0 : ℝ) 1) := by
    intro u₁ hu₁
    dsimp only
    rw [setIntegral_indicator measurableSet_Iic, ← integral_const_mul]
    congr 2; ext w; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
    exact ⟨fun h ↦ ⟨⟨h.1, h.2.trans hu₁.2⟩, h.2⟩, fun h ↦ ⟨h.1.1, h.2⟩⟩
  have hint_prod3 : Integrable
      (fun p : ℝ × ℝ ↦ (Set.Iic p.1).indicator (fun w ↦ p.1 * f w) p.2) (μ.prod μ) := by
    refine (hf.integrableOn.comp_snd (μ := μ)).mono'
      (((measurable_fst.mul (hf.measurable.comp measurable_snd)).indicator
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable) ?_
    dsimp only [μ]
    rw [Measure.prod_restrict, ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc)]
    refine Eventually.of_forall fun p hp ↦ ?_
    by_cases hwu : p.2 ≤ p.1
    · rw [Set.indicator_of_mem (a := p.2) hwu,
        Real.norm_of_nonneg (mul_nonneg hp.1.1 (hf.nonneg hp.2))]
      exact mul_le_of_le_one_left (hf.nonneg hp.2) hp.1.2
    · rw [Set.indicator_of_notMem (a := p.2) hwu, norm_zero]
      exact hf.nonneg hp.2
  rw [setIntegral_congr_fun measurableSet_Icc
      (show EqOn (fun u₁ : ℝ ↦ u₁ * (M₁ - u₁ + ∫ w in Set.Icc (0 : ℝ) u₁, f w))
        (fun u₁ : ℝ ↦ (u₁ * M₁ - u₁ ^ 2) + u₁ * ∫ w in Set.Icc (0 : ℝ) u₁, f w)
        (Set.Icc (0 : ℝ) 1) from fun u₁ _ ↦ by ring),
    integral_add (f := fun u₁ ↦ u₁ * M₁ - u₁ ^ 2)
      (g := fun u₁ ↦ u₁ * ∫ w in Set.Icc (0 : ℝ) u₁, f w)
      ((continuous_id.mul continuous_const).sub (continuous_pow 2)).integrableOn_Icc
      (IntegrableOn.congr_fun hint_prod3.integral_prod_left
        (fun u₁ hu₁ ↦ (hcongr3 hu₁).symm) measurableSet_Icc),
    integral_sub (f := fun u₁ ↦ u₁ * M₁) (g := fun u₁ ↦ u₁ ^ 2)
      (continuous_id.mul continuous_const).integrableOn_Icc (continuous_pow 2).integrableOn_Icc]
  have h_t1 : (∫ u₁ in Set.Icc (0 : ℝ) 1, u₁ * M₁) = (1 / 2) * M₁ := by
    rw [integral_mul_const, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num
  have h_t2 : (∫ u₁ in Set.Icc (0 : ℝ) 1, u₁ ^ 2) = 1 / 3 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, integral_pow]
    norm_num
  have h_t3 : (∫ u₁ in Set.Icc (0 : ℝ) 1, u₁ * ∫ w in Set.Icc (0 : ℝ) u₁, f w) =
      1 / 2 - (1 / 2) * ∫ w in Set.Icc (0 : ℝ) 1, w ^ 2 * f w := by
    rw [setIntegral_congr_fun measurableSet_Icc hcongr3]
    change ∫ u₁, ∫ w, (Set.Iic u₁).indicator (fun w ↦ u₁ * f w) w ∂μ ∂μ = _
    rw [integral_integral_swap hint_prod3]
    change ∫ w in Set.Icc (0 : ℝ) 1, ∫ u₁ in Set.Icc (0 : ℝ) 1,
        (Set.Iic u₁).indicator (fun w ↦ u₁ * f w) w =
      1 / 2 - (1 / 2) * ∫ w in Set.Icc (0 : ℝ) 1, w ^ 2 * f w
    have hinner3 : EqOn
        (fun w : ℝ ↦ ∫ u₁ in Set.Icc (0 : ℝ) 1, (Set.Iic u₁).indicator (fun w ↦ u₁ * f w) w)
        (fun w : ℝ ↦ (1 / 2) * f w - (1 / 2) * (w ^ 2 * f w))
        (Set.Icc (0 : ℝ) 1) := by
      intro w hw
      dsimp only
      have hswap3 : ∀ u₁ : ℝ,
          (Set.Iic u₁).indicator (fun w ↦ u₁ * f w) w =
            (Set.Ici w).indicator (fun u₁ ↦ u₁ * f w) u₁ := by
        intro u₁
        by_cases hwu : w ≤ u₁
        · have h1 : w ∈ Set.Iic u₁ := hwu
          have h2 : u₁ ∈ Set.Ici w := hwu
          rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
        · have h1 : w ∉ Set.Iic u₁ := hwu
          have h2 : u₁ ∉ Set.Ici w := hwu
          rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
      simp_rw [hswap3]
      rw [setIntegral_indicator (measurableSet_Ici (a := w))]
      have hinter3 : Set.Icc (0 : ℝ) 1 ∩ Set.Ici w = Set.Icc w 1 := by
        ext u₁; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
        exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hw.1.trans h.1, h.2⟩, h.1⟩⟩
      rw [hinter3, integral_mul_const, integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le hw.2, integral_id]; ring
    rw [setIntegral_congr_fun measurableSet_Icc hinner3,
      integral_sub (f := fun w ↦ (1 / 2) * f w) (g := fun w ↦ (1 / 2) * (w ^ 2 * f w))
        (hf.integrableOn.const_mul (1 / 2))
        ((integrableOn_Icc_mul_pow_mul hf 2).const_mul (1 / 2)),
      integral_const_mul, integral_const_mul, hf.integral_eq_one, mul_one]
  rw [h_t1, h_t2, h_t3,
    setIntegral_congr_fun measurableSet_Icc
      (show EqOn (fun w : ℝ ↦ w * (1 - w) * f w) (fun w : ℝ ↦ w * f w - w ^ 2 * f w)
        (Set.Icc (0 : ℝ) 1) from fun w _ ↦ by ring),
    integral_sub hint1 (integrableOn_Icc_mul_pow_mul hf 2)]
  ring

private lemma measurePreserving_sub_left (c : ℝ) :
    MeasurePreserving (fun x : ℝ ↦ c - x) volume volume := by
  have heq : (fun x : ℝ ↦ c - x) = (fun y : ℝ ↦ y + c) ∘ Neg.neg := by
    ext x; simp [sub_eq_neg_add]
  rw [heq]
  exact (measurePreserving_add_right volume c).comp (Measure.measurePreserving_neg volume)

private lemma preimage_subLeft_one_unitSquare :
    (Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft (1 : ℝ))) ⁻¹' unitSquare =
      unitSquare := by
  ext ⟨x, y⟩
  change (x, 1 - y) ∈ unitSquare ↔ (x, y) ∈ unitSquare
  simp only [unitSquare, Set.mem_prod, Set.mem_Icc]
  constructor <;> intro h <;> constructor <;> constructor <;> linarith [h.1.1, h.1.2, h.2.1, h.2.2]

private lemma integral_unitSquare_mul_signedBivDens_of_eq {sgn : Fin 2 → Bool}
    (hsgn : sgn 0 = sgn 1) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.1 * v.2 * signedBivDens sgn f v) =
      1 / 6 + (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
  cases h0 : sgn 0
  · have h1 : sgn 1 = false := by rw [← hsgn, h0]
    rw [setIntegral_congr_fun measurableSet_unitSquare
        (show EqOn (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens sgn f v)
          (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens (fun _ ↦ false) f v) unitSquare
          from fun v _ ↦ by simp [signedBivDens, h0, h1]),
      integral_unitSquare_mul_fract_add hf]
  · have h1 : sgn 1 = true := by rw [← hsgn, h0]
    let φ1 : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      Homeomorph.prodCongr (Homeomorph.subLeft (1 : ℝ)) (Homeomorph.refl ℝ)
    let φ2 : ℝ × ℝ ≃ₜ ℝ × ℝ :=
      Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft (1 : ℝ))
    have hmp1 : MeasurePreserving φ1 volume volume := by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_left 1).prod (MeasurePreserving.id volume)
    have hmp2 : MeasurePreserving φ2 volume volume := by
      rw [Measure.volume_eq_prod]
      exact (MeasurePreserving.id volume).prod (measurePreserving_sub_left 1)
    have hpre1 : φ1 ⁻¹' unitSquare = unitSquare := by
      ext ⟨x, y⟩; change (1 - x, y) ∈ unitSquare ↔ (x, y) ∈ unitSquare
      simp only [unitSquare, Set.mem_prod, Set.mem_Icc]
      constructor <;> intro h <;> constructor <;> constructor <;>
        linarith [h.1.1, h.1.2, h.2.1, h.2.2]
    have hstep1 := hmp1.setIntegral_preimage_emb φ1.measurableEmbedding
      (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens sgn f v) unitSquare
    have hstep2 := hmp2.setIntegral_preimage_emb φ2.measurableEmbedding
      (fun v : ℝ × ℝ ↦ (φ1 v).1 * (φ1 v).2 * signedBivDens sgn f (φ1 v)) unitSquare
    rw [hpre1] at hstep1; rw [preimage_subLeft_one_unitSquare] at hstep2; rw [← hstep1, ← hstep2]
    have hcongr : EqOn
        (fun v : ℝ × ℝ ↦ (φ1 (φ2 v)).1 * (φ1 (φ2 v)).2 * signedBivDens sgn f (φ1 (φ2 v)))
        (fun v : ℝ × ℝ ↦ (1 - v.1) * (1 - v.2) * signedBivDens (fun _ ↦ false) f v)
        unitSquare := by
      intro v _
      change (1 - v.1) * (1 - v.2) * signedBivDens sgn f (1 - v.1, 1 - v.2) = _
      simp only [signedBivDens, h0, h1, Bool.false_eq_true, ↓reduceIte, one_mul]
      congr 2
      have hfr : (-1 : ℝ) * (1 - v.1) + (-1 : ℝ) * (1 - v.2) = (v.1 + v.2) + (-2 : ℤ) := by
        push_cast; ring
      rw [hfr, Int.fract_add_intCast]
    rw [setIntegral_congr_fun measurableSet_unitSquare hcongr]
    have h_ident : 12 * (∫ v in unitSquare, (1 - v.1) * (1 - v.2) *
        signedBivDens (fun _ ↦ false) f v) - 3 =
        (bivariateSignedCopulaOfDensity (fun _ ↦ false) f hf).spearmanRho := by
      rw [Copula.spearmanRho_eq_setIntegral, ← unitSquare,
        integral_cdf_bivariateSignedCopulaOfDensity (fun _ ↦ false) hf]
    have h_ident2 := spearmanRho_bivariateSignedCopulaOfDensity_eq_twelve_mul (fun _ ↦ false) hf
    rw [integral_unitSquare_mul_fract_add hf] at h_ident2
    linarith

private lemma integral_unitSquare_mul_signedBivDens_false_true {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.1 * v.2 * signedBivDens ![false, true] f v) =
      1 / 3 - (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
  let φ2 : ℝ × ℝ ≃ₜ ℝ × ℝ :=
    Homeomorph.prodCongr (Homeomorph.refl ℝ) (Homeomorph.subLeft (1 : ℝ))
  have hmp2 : MeasurePreserving φ2 volume volume := by
    rw [Measure.volume_eq_prod]
    exact (MeasurePreserving.id volume).prod (measurePreserving_sub_left 1)
  have hstep2 := hmp2.setIntegral_preimage_emb φ2.measurableEmbedding
    (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens ![false, true] f v) unitSquare
  rw [preimage_subLeft_one_unitSquare] at hstep2; rw [← hstep2]
  have hcongr : EqOn
      (fun v : ℝ × ℝ ↦ (φ2 v).1 * (φ2 v).2 * signedBivDens ![false, true] f (φ2 v))
      (fun v : ℝ × ℝ ↦
        v.1 * signedBivDens (fun _ ↦ false) f v - v.1 * v.2 * signedBivDens (fun _ ↦ false) f v)
      unitSquare := by
    intro v _
    change v.1 * (1 - v.2) * signedBivDens ![false, true] f (v.1, 1 - v.2) = _
    simp only [signedBivDens, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_eq_true, ↓reduceIte, one_mul]
    have hfr : v.1 + (-1 : ℝ) * (1 - v.2) = (v.1 + v.2) + (-1 : ℤ) := by push_cast; ring
    rw [hfr, Int.fract_add_intCast]; ring
  rw [setIntegral_congr_fun measurableSet_unitSquare hcongr,
    integral_sub (f := fun v ↦ v.1 * signedBivDens (fun _ ↦ false) f v)
      (g := fun v ↦ v.1 * v.2 * signedBivDens (fun _ ↦ false) f v)
      (integrableOn_fst_mul_signedBivDens (fun _ ↦ false) hf)
      (integrableOn_fst_mul_snd_mul_signedBivDens (fun _ ↦ false) hf),
    integral_fst_mul_signedBivDens (fun _ ↦ false) hf, integral_unitSquare_mul_fract_add hf]
  ring

private lemma integral_unitSquare_mul_signedBivDens_of_ne {sgn : Fin 2 → Bool}
    (hsgn : sgn 0 ≠ sgn 1) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (∫ v in unitSquare, v.1 * v.2 * signedBivDens sgn f v) =
      1 / 3 - (1 / 2) * ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
  cases h0 : sgn 0
  · have h1 : sgn 1 = true := by cases h1' : sgn 1 <;> simp_all
    have hsgn_eq : sgn = ![false, true] := by ext i; fin_cases i <;> assumption
    rw [hsgn_eq]; exact integral_unitSquare_mul_signedBivDens_false_true hf
  · have h1 : sgn 1 = false := by cases h1' : sgn 1 <;> simp_all
    let sw : ℝ × ℝ ≃ₜ ℝ × ℝ := Homeomorph.prodComm ℝ ℝ
    have hmp : MeasurePreserving sw volume volume := by
      rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
    have hpre : sw ⁻¹' unitSquare = unitSquare := by
      ext ⟨x, y⟩; change (y, x) ∈ unitSquare ↔ (x, y) ∈ unitSquare
      simp only [unitSquare, Set.mem_prod, Set.mem_Icc]; tauto
    have hstep := hmp.setIntegral_preimage_emb sw.measurableEmbedding
      (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens sgn f v) unitSquare
    rw [hpre] at hstep; rw [← hstep]
    have hcongr : EqOn (fun v : ℝ × ℝ ↦ (sw v).1 * (sw v).2 * signedBivDens sgn f (sw v))
        (fun v : ℝ × ℝ ↦ v.1 * v.2 * signedBivDens ![false, true] f v) unitSquare := by
      intro v _
      change v.2 * v.1 * signedBivDens sgn f (v.2, v.1) = _
      simp only [signedBivDens, h0, h1, Matrix.cons_val_zero, Matrix.cons_val_one,
        Bool.false_eq_true, ↓reduceIte, one_mul]
      ring_nf
    rw [setIntegral_congr_fun measurableSet_unitSquare hcongr,
      integral_unitSquare_mul_signedBivDens_false_true hf]

/-- **Proposition, formula**: for any univariate density `f` on `[0, 1]`,
Spearman's rank correlation of the bivariate copula `C_f` is
`ρ_{C_f} = 6 * ∫_{x ∈ [0, 1]} x * (1 - x) * f(x) dx - 1`. -/
theorem spearmanRho_bivariateCopulaOfDensity {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateCopulaOfDensity f hf).spearmanRho =
      6 * (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x) - 1 := by
  rw [← bivariateSignedCopulaOfDensity_false,
    spearmanRho_bivariateSignedCopulaOfDensity_eq_twelve_mul,
    integral_unitSquare_mul_signedBivDens_of_eq rfl hf]
  ring

/-- **Section 4 signed bivariate Spearman's `\rho`**: when `sgn 0 ≠ sgn 1`, Spearman's rank
correlation of the signed bivariate copula `C_{f, sgn}` is
`ρ_{C_{f, sgn}} = 1 - 6 * ∫_{x ∈ [0, 1]} x * (1 - x) * f(x) dx`. -/
theorem spearmanRho_bivariateSignedCopulaOfDensity_of_ne {sgn : Fin 2 → Bool}
    (hsgn : sgn 0 ≠ sgn 1) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateSignedCopulaOfDensity sgn f hf).spearmanRho =
      1 - 6 * (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x) := by
  rw [spearmanRho_bivariateSignedCopulaOfDensity_eq_twelve_mul,
    integral_unitSquare_mul_signedBivDens_of_ne hsgn hf]
  ring

private lemma integral_Icc_linear_mul_pos {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    0 < ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun x : ℝ ↦ x * (1 - x) * f x :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
      mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (hf.nonneg hx)
  refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun heq ↦ ?_)
  have hae_zero :=
    (integral_eq_zero_iff_of_nonneg_ae hnn (integrableOn_Icc_linear_mul hf)).mp heq.symm
  have hae_f : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae_zero ⊢
    filter_upwards [hae_zero, Ioo_ae_eq_Icc (a := (0 : ℝ)) (b := 1)] with x hx_zero hx_oo hx_mem
    have hx_in : x ∈ Set.Ioo (0 : ℝ) 1 := hx_oo.mpr hx_mem
    exact (mul_eq_zero.mp (hx_zero hx_mem)).resolve_left
      (mul_ne_zero (ne_of_gt hx_in.1) (sub_ne_zero.mpr (ne_of_gt hx_in.2)))
  have h0 := integral_congr_ae hae_f
  simp [hf.integral_eq_one] at h0

private lemma integral_Icc_linear_mul_lt_quarter {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x) < 1 / 4 := by
  let g : ℝ → ℝ := fun x ↦ (x - 1 / 2) ^ 2 * f x
  have hint_g : IntegrableOn g (Set.Icc (0 : ℝ) 1) := by
    refine ((integrableOn_Icc_linear_mul hf).neg.add (hf.integrableOn.const_mul (1 / 4))).congr_fun
      (fun x _ ↦ ?_) measurableSet_Icc
    dsimp only [g, Pi.add_apply, Pi.neg_apply]; ring
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g :=
    ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦ mul_nonneg (sq_nonneg _) (hf.nonneg hx)
  have hpos : 0 < ∫ x in Set.Icc (0 : ℝ) 1, g x := by
    refine lt_of_le_of_ne (integral_nonneg_of_ae hnn) (fun heq ↦ ?_)
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hnn hint_g).mp heq.symm
    have hae_ne_half : ∀ᵐ x ∂volume, x ≠ (1 / 2 : ℝ) := by
      simp only [ae_iff, Classical.not_not]; exact Real.volume_singleton
    have hae_f : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 0 := by
      rw [EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae_zero ⊢
      filter_upwards [hae_zero, hae_ne_half] with x hx_zero hx_half hx_mem
      exact (mul_eq_zero.mp (hx_zero hx_mem)).resolve_left (pow_ne_zero 2 (sub_ne_zero.mpr hx_half))
    have h0 := integral_congr_ae hae_f
    simp [hf.integral_eq_one] at h0
  have hrel : (∫ x in Set.Icc (0 : ℝ) 1, g x) =
      1 / 4 - ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * f x := by
    rw [setIntegral_congr_fun measurableSet_Icc
        (show EqOn g (fun x : ℝ ↦ (1 / 4) * f x - x * (1 - x) * f x) (Set.Icc (0 : ℝ) 1)
          from fun x _ ↦ by dsimp only [g]; ring),
      integral_sub (f := fun x ↦ (1 / 4) * f x) (g := fun x ↦ x * (1 - x) * f x)
        (hf.integrableOn.const_mul (1 / 4)) (integrableOn_Icc_linear_mul hf),
      integral_const_mul, hf.integral_eq_one, mul_one]
  linarith

/-- **Proposition, strict bounds**: for every univariate density `f`
on `[0, 1]`, Spearman's rank correlation of `C_f` lies strictly in `(-1, 1/2)`. -/
theorem spearmanRho_bivariateCopulaOfDensity_mem_Ioo {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateCopulaOfDensity f hf).spearmanRho ∈ Set.Ioo (-1 : ℝ) (1 / 2) := by
  rw [spearmanRho_bivariateCopulaOfDensity hf, Set.mem_Ioo]
  have hpos := integral_Icc_linear_mul_pos hf
  have hlt := integral_Icc_linear_mul_lt_quarter hf
  constructor <;> linarith

/-- **Section 4 signed bivariate Spearman's `\rho` bounds**: when `sgn 0 ≠ sgn 1`, Spearman's
rank correlation of `C_{f, sgn}` lies strictly in `(-1/2, 1)`. -/
theorem spearmanRho_bivariateSignedCopulaOfDensity_of_ne_mem_Ioo {sgn : Fin 2 → Bool}
    (hsgn : sgn 0 ≠ sgn 1) {f : ℝ → ℝ} (hf : IsUnitDensity f) :
    (bivariateSignedCopulaOfDensity sgn f hf).spearmanRho ∈ Set.Ioo (-1 / 2 : ℝ) 1 := by
  rw [spearmanRho_bivariateSignedCopulaOfDensity_of_ne hsgn hf, Set.mem_Ioo]
  have hpos := integral_Icc_linear_mul_pos hf
  have hlt := integral_Icc_linear_mul_lt_quarter hf
  constructor <;> linarith

/-- Explicit sequence of univariate densities on `[0, 1]` concentrating mass near `0`:
`f_n(x) = (n + 1) * 1_{[0, 1 / (n + 1)]}(x)`. -/
def concentratedZeroDensity (n : ℕ) : ℝ → ℝ :=
  fun x ↦ if x ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) then (n : ℝ) + 1 else 0

/-- Definitional unfolding of `concentratedZeroDensity`. -/
theorem concentratedZeroDensity_def (n : ℕ) :
    concentratedZeroDensity n =
      fun x ↦ if x ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) then (n : ℝ) + 1 else 0 :=
  (rfl)

/-- Pointwise evaluation of `concentratedZeroDensity`. -/
@[simp, grind =]
theorem concentratedZeroDensity_apply (n : ℕ) (x : ℝ) :
    concentratedZeroDensity n x =
      if x ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) then (n : ℝ) + 1 else 0 :=
  (rfl)

/-- Each `concentratedZeroDensity n` is a valid univariate unit density on `[0, 1]`. -/
theorem isUnitDensity_concentratedZeroDensity (n : ℕ) :
    IsUnitDensity (concentratedZeroDensity n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) hn.le
  rw [isUnitDensity_iff]
  refine ⟨measurable_const.ite measurableSet_Icc measurable_const, fun x _ ↦ ?_, ?_⟩
  · dsimp only [concentratedZeroDensity]
    split_ifs <;> positivity
  · have heq : concentratedZeroDensity n =
        (Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1))).indicator (fun _ ↦ (n : ℝ) + 1) := by
      ext x; simp [concentratedZeroDensity, Set.indicator_apply]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) =
        Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨h.1, h.2.trans hle1⟩, h⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Icc, hinter, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
    field_simp

private lemma tendsto_integral_concentratedZeroDensity :
    Tendsto (fun n : ℕ ↦
        ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * concentratedZeroDensity n x)
      atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    tendsto_one_div_add_atTop_nhds_zero_nat
    (fun n ↦ le_of_lt (integral_Icc_linear_mul_pos (isUnitDensity_concentratedZeroDensity n)))
    (fun n ↦ ?_)
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hmono : (∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * concentratedZeroDensity n x) ≤
      ∫ x in Set.Icc (0 : ℝ) 1, (1 / ((n : ℝ) + 1)) * concentratedZeroDensity n x := by
    refine setIntegral_mono_on
      (integrableOn_Icc_linear_mul (isUnitDensity_concentratedZeroDensity n))
      ((isUnitDensity_concentratedZeroDensity n).integrableOn.const_mul _)
      measurableSet_Icc fun x hx ↦ ?_
    dsimp only [concentratedZeroDensity]
    split_ifs with hmem
    · refine mul_le_mul_of_nonneg_right ?_ hn.le
      nlinarith [hx.1, hmem.2]
    · simp
  rwa [integral_const_mul, (isUnitDensity_concentratedZeroDensity n).integral_eq_one,
    mul_one] at hmono

/-- **Proposition, lower endpoint sharpness**: Spearman's rank
correlation of `C_{f_n}` converges to `-1` as `n → ∞`. -/
theorem tendsto_spearmanRho_concentratedZeroDensity :
    Tendsto (fun n : ℕ ↦
        (bivariateCopulaOfDensity (concentratedZeroDensity n)
          (isUnitDensity_concentratedZeroDensity n)).spearmanRho)
      atTop (𝓝 (-1)) := by
  simp_rw [spearmanRho_bivariateCopulaOfDensity]
  simpa using (tendsto_const_nhds.mul tendsto_integral_concentratedZeroDensity).sub
    (tendsto_const_nhds (x := (1 : ℝ)))

/-- **Section 4 signed bivariate sharpness**: for opposite signs `![false, true]`, Spearman's
rank correlation of `C_{f_n, ![false, true]}` converges to `1` as `n → ∞`. -/
theorem tendsto_spearmanRho_signed_concentratedZeroDensity :
    Tendsto (fun n : ℕ ↦
        (bivariateSignedCopulaOfDensity ![false, true] (concentratedZeroDensity n)
          (isUnitDensity_concentratedZeroDensity n)).spearmanRho)
      atTop (𝓝 1) := by
  have hsgn : (![false, true] : Fin 2 → Bool) 0 ≠ ![false, true] 1 := by decide
  simp_rw [spearmanRho_bivariateSignedCopulaOfDensity_of_ne hsgn]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_const_nhds.mul tendsto_integral_concentratedZeroDensity)

/-- Explicit sequence of univariate densities on `[0, 1]` concentrating mass around `1 / 2`:
`g_n(x) = (n + 1) * 1_{[1/2 - 1/(2(n+1)), 1/2 + 1/(2(n+1))]}(x)`. -/
def concentratedHalfDensity (n : ℕ) : ℝ → ℝ :=
  fun x ↦
    if x ∈ Set.Icc ((1 : ℝ) / 2 - 1 / (2 * ((n : ℝ) + 1)))
        (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) then
      (n : ℝ) + 1
    else 0

/-- Definitional unfolding of `concentratedHalfDensity`. -/
theorem concentratedHalfDensity_def (n : ℕ) :
    concentratedHalfDensity n =
      fun x ↦
        if x ∈ Set.Icc ((1 : ℝ) / 2 - 1 / (2 * ((n : ℝ) + 1)))
            (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) then
          (n : ℝ) + 1
        else 0 :=
  (rfl)

/-- Pointwise evaluation of `concentratedHalfDensity`. -/
@[simp, grind =]
theorem concentratedHalfDensity_apply (n : ℕ) (x : ℝ) :
    concentratedHalfDensity n x =
      if x ∈ Set.Icc ((1 : ℝ) / 2 - 1 / (2 * ((n : ℝ) + 1)))
          (1 / 2 + 1 / (2 * ((n : ℝ) + 1))) then
        (n : ℝ) + 1
      else 0 :=
  (rfl)

/-- Each `concentratedHalfDensity n` is a valid univariate unit density on `[0, 1]`. -/
theorem isUnitDensity_concentratedHalfDensity (n : ℕ) :
    IsUnitDensity (concentratedHalfDensity n) := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set δ : ℝ := 1 / (2 * ((n : ℝ) + 1))
  have hδ0 : 0 < δ := by positivity
  have hδhalf : δ ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [isUnitDensity_iff]
  refine ⟨measurable_const.ite measurableSet_Icc measurable_const, fun x _ ↦ ?_, ?_⟩
  · dsimp only [concentratedHalfDensity]
    split_ifs <;> positivity
  · have heq : concentratedHalfDensity n =
        (Set.Icc ((1 : ℝ) / 2 - δ) (1 / 2 + δ)).indicator (fun _ ↦ (n : ℝ) + 1) := by
      ext x; simp [concentratedHalfDensity, δ, Set.indicator_apply]
    have hinter : Set.Icc (0 : ℝ) 1 ∩ Set.Icc ((1 : ℝ) / 2 - δ) (1 / 2 + δ) =
        Set.Icc ((1 : ℝ) / 2 - δ) (1 / 2 + δ) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by linarith [h.1], by linarith [h.2]⟩, h⟩⟩
    rw [heq, setIntegral_indicator measurableSet_Icc, hinter, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith),
      show (1 / 2 + δ) - ((1 : ℝ) / 2 - δ) = 1 / ((n : ℝ) + 1) by dsimp only [δ]; field_simp; ring]
    field_simp

private lemma tendsto_integral_concentratedHalfDensity :
    Tendsto (fun n : ℕ ↦
        ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * concentratedHalfDensity n x)
      atTop (𝓝 (1 / 4)) := by
  have hlow_lim : Tendsto
      (fun n : ℕ ↦ (1 : ℝ) / 4 - (1 / (2 * ((n : ℝ) + 1))) ^ 2) atTop (𝓝 (1 / 4)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul
        tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) ^ 2) =
        fun n : ℕ ↦ ((1 / 2 : ℝ) * (1 / ((n : ℝ) + 1))) ^ 2 := by
      ext n; congr 1; field_simp
    have h0 : Tendsto (fun n : ℕ ↦ (1 / (2 * ((n : ℝ) + 1))) ^ 2) atTop (𝓝 0) := by
      rw [h2]
      simpa using h1.pow 2
    simpa using (tendsto_const_nhds (x := (1 / 4 : ℝ))).sub h0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_lim tendsto_const_nhds
    (fun n ↦ ?_) (fun n ↦ ?_)
  · have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hmono : (∫ x in Set.Icc (0 : ℝ) 1,
        ((1 : ℝ) / 4 - (1 / (2 * ((n : ℝ) + 1))) ^ 2) * concentratedHalfDensity n x) ≤
        ∫ x in Set.Icc (0 : ℝ) 1, x * (1 - x) * concentratedHalfDensity n x := by
      refine setIntegral_mono_on
        ((isUnitDensity_concentratedHalfDensity n).integrableOn.const_mul _)
        (integrableOn_Icc_linear_mul (isUnitDensity_concentratedHalfDensity n))
        measurableSet_Icc fun x _ ↦ ?_
      dsimp only [concentratedHalfDensity]
      split_ifs with hmem
      · refine mul_le_mul_of_nonneg_right ?_ hn.le
        have hdiff : |(x - 1 / 2)| ≤ 1 / (2 * ((n : ℝ) + 1)) :=
          abs_le.mpr ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
        have hsq : (x - 1 / 2) ^ 2 ≤ (1 / (2 * ((n : ℝ) + 1))) ^ 2 := by
          nlinarith [abs_nonneg (x - 1 / 2), abs_le.mp hdiff]
        linarith [show x * (1 - x) = 1 / 4 - (x - 1 / 2) ^ 2 by ring]
      · simp
    rwa [integral_const_mul, (isUnitDensity_concentratedHalfDensity n).integral_eq_one,
      mul_one] at hmono
  · exact le_of_lt (integral_Icc_linear_mul_lt_quarter (isUnitDensity_concentratedHalfDensity n))

/-- **Proposition, upper endpoint sharpness**: Spearman's rank
correlation of `C_{g_n}` converges to `1 / 2` as `n → ∞`. -/
theorem tendsto_spearmanRho_concentratedHalfDensity :
    Tendsto (fun n : ℕ ↦
        (bivariateCopulaOfDensity (concentratedHalfDensity n)
          (isUnitDensity_concentratedHalfDensity n)).spearmanRho)
      atTop (𝓝 (1 / 2)) := by
  simp_rw [spearmanRho_bivariateCopulaOfDensity]
  have h := (tendsto_const_nhds (x := (6 : ℝ))).mul tendsto_integral_concentratedHalfDensity
  have hlim : (6 : ℝ) * (1 / 4) - 1 = 1 / 2 := by norm_num
  rw [← hlim]
  exact h.sub (tendsto_const_nhds (x := (1 : ℝ)))

end Papers.arxiv_2204_04336

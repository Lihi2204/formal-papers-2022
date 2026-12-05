module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Gitton, "Outer approximations of
   classical multi-network correlations", arXiv:2202.04103 (v1),
   https://arxiv.org/abs/2202.04103. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_04103.TensorNorms
public import Papers.arxiv_2202_04103.NetworkDefs
public import Papers.arxiv_2202_04103.PostselectedInflationDefs

import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Correlated Sleeper Problem: Strategies, Networks, and Parametrization

Formalizes the Correlated Sleeper optimization problem from `arXiv:2202.04103v1` (Sections 2,
4.1, 7.1, and Appendix C.1): measurable stochastic and deterministic strategies on `SourceSpace 2`,
induced distributions `sleeperDist1`, `sleeperDist2`, and `sleeperMarginal`, feasible sets
`sleeperStochasticFeasible` ($\mathcal{R}$) and `sleeperDetFeasible` ($\mathcal{L}$), optimal
values `pStar` and `pStarDet`, the example strategy achieving score $3/4$, the multi-network
causal-compatibility formulations `scScenario3` and `scScenario4`, the two-parameter
characterization (`lem:sc lambdas`), and the Cauchy–Schwarz lower bound $\lambda_c \ge 1/4$
(`lem:bound lambdas`).

## Main declarations

- `Papers.arxiv_2202_04103.IsMeasurableSleeperStrategy`,
  `Papers.arxiv_2202_04103.sleeperMarginal`, `Papers.arxiv_2202_04103.sleeperDist1`,
  `Papers.arxiv_2202_04103.sleeperDist2`: induced distributions for stochastic strategies.
- `Papers.arxiv_2202_04103.sleeperScore`,
  `Papers.arxiv_2202_04103.sleeperStochasticFeasible`,
  `Papers.arxiv_2202_04103.sleeperDetFeasible`, `Papers.arxiv_2202_04103.pStar`,
  `Papers.arxiv_2202_04103.pStarDet`: Correlated Sleeper optimization problem.
- `Papers.arxiv_2202_04103.exampleSleeperStrategy`,
  `Papers.arxiv_2202_04103.three_fourths_le_pStarDet`,
  `Papers.arxiv_2202_04103.three_fourths_le_pStar`: strategy achieving $3/4$.
- `Papers.arxiv_2202_04103.scNet1`, `Papers.arxiv_2202_04103.scNet2`,
  `Papers.arxiv_2202_04103.scNet3`, `Papers.arxiv_2202_04103.scNet4`,
  `Papers.arxiv_2202_04103.scScenario3`, `Papers.arxiv_2202_04103.scScenario4`:
  multi-network realizations and causal-compatibility equivalences.
- `Papers.arxiv_2202_04103.sleeper_param_eq`,
  `Papers.arxiv_2202_04103.sleeper_lambda_ge_quarter`: `lem:sc lambdas` and `lem:bound lambdas`.

## Source correspondence

In `general_convex_out_approx.tex` (`arXiv:2202.04103v1`):
- : `exampleSleeperStrategy`, `sleeperScore_example`,
  `three_fourths_le_pStarDet`, `three_fourths_le_pStar`.
- , :
  `sleeperStochasticFeasible`, `sleeperDetFeasible`, `pStar`, `pStarDet`.
- , , ,
  : `scNet1`, `scNet2`, `scNet3`, `scScenario3`,
  `mem_sleeperDetFeasible_iff_causalCompatible3`.
- : `scNet4`, `scScenario4`,
  `mem_sleeperDetFeasible_iff_causalCompatible4`.
- : `sleeper_param_eq`.
- : `sleeper_lambda_ge_quarter`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2202_04103

open scoped BigOperators ENNReal NNReal
open MeasureTheory Set

section SleeperStrategies

/-- Measurability condition for a stochastic Correlated Sleeper strategy
`pA : SourceSpace 2 → PMF (Fin 2)`. -/
def IsMeasurableSleeperStrategy (pA : SourceSpace 2 → PMF (Fin 2)) : Prop :=
  ∀ a : Fin 2, AEMeasurable (fun x ↦ pA x a) (sourceMeasure 2)

/-- Definitional unfolding of `IsMeasurableSleeperStrategy`. -/
theorem isMeasurableSleeperStrategy_def (pA : SourceSpace 2 → PMF (Fin 2)) :
    IsMeasurableSleeperStrategy pA =
      ∀ a : Fin 2, AEMeasurable (fun x ↦ pA x a) (sourceMeasure 2) := by rfl

/-- Characterization of `IsMeasurableSleeperStrategy`. -/
@[simp, grind =] theorem isMeasurableSleeperStrategy_iff (pA : SourceSpace 2 → PMF (Fin 2)) :
    IsMeasurableSleeperStrategy pA ↔
      ∀ a : Fin 2, AEMeasurable (fun x ↦ pA x a) (sourceMeasure 2) := Iff.rfl

/-- Every fiber-measurable deterministic strategy induces a measurable stochastic strategy via
`PMF.pure`. -/
theorem IsMeasurableFiber.isMeasurableSleeperStrategy {f : SourceSpace 2 → Fin 2}
    (hf : IsMeasurableFiber f) :
    IsMeasurableSleeperStrategy (fun x ↦ PMF.pure (f x)) := by
  classical
  rw [isMeasurableSleeperStrategy_iff]
  intro a
  have hfun : (fun x : SourceSpace 2 ↦ PMF.pure (f x) a) =
      ({x : SourceSpace 2 | f x = a}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : f x = a <;> simp [hx, Ne.symm]
  rw [hfun]
  exact (measurable_const.indicator ((isMeasurableFiber_iff f).mp hf a)).aemeasurable

private lemma measurePreserving_pair {i j : Fin 3} (hij : i ≠ j) :
    MeasurePreserving (fun x : SourceSpace 3 ↦ ![x i, x j])
      (sourceMeasure 3) (sourceMeasure 2) := by
  let e : Fin 2 ↪ Fin 3 :=
    ⟨![i, j], fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all [hij.symm]⟩
  rw [sourceMeasure_def, sourceMeasure_def]
  convert TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin 3 ↦ (volume : Measure unitInterval)) e using 1
  ext x k; fin_cases k <;> rfl

private lemma aemeas_pair {pA : SourceSpace 2 → PMF (Fin 2)}
    (hpA : IsMeasurableSleeperStrategy pA) {i j : Fin 3} (hij : i ≠ j) (a : Fin 2) :
    AEMeasurable (fun x : SourceSpace 3 ↦ pA ![x i, x j] a) (sourceMeasure 3) :=
  (hpA a).comp_quasiMeasurePreserving (measurePreserving_pair hij).quasiMeasurePreserving

private lemma measurePreserving_finTwoArrow_source :
    MeasurePreserving MeasurableEquiv.finTwoArrow (sourceMeasure 2)
      ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
  rw [sourceMeasure_def]
  exact measurePreserving_finTwoArrow (volume : Measure unitInterval)

private lemma measurePreserving_finThreeArrow_source :
    MeasurePreserving (TauCeti.finThreeArrow (β := unitInterval)) (sourceMeasure 3)
      ((volume : Measure unitInterval).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
  rw [sourceMeasure_def]
  exact TauCeti.measurePreserving_finThreeArrow (volume : Measure unitInterval)

private def finThreeSwap02Equiv : (Fin 3 → unitInterval) ≃ᵐ
    unitInterval × unitInterval × unitInterval :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ unitInterval) 2).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl unitInterval) MeasurableEquiv.finTwoArrow)

private lemma finThreeSwap02Equiv_apply (x : Fin 3 → unitInterval) :
    finThreeSwap02Equiv x = (x 2, x 0, x 1) := rfl

private lemma measurePreserving_finThreeSwap02 :
    MeasurePreserving finThreeSwap02Equiv (sourceMeasure 3)
      ((volume : Measure unitInterval).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
  rw [sourceMeasure_def]
  exact ((MeasurePreserving.id (volume : Measure unitInterval)).prod
    (measurePreserving_finTwoArrow (volume : Measure unitInterval))).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin 3 ↦ (volume : Measure unitInterval)) 2)

private lemma sleeperMarginal_sum_eq_one {pA : SourceSpace 2 → PMF (Fin 2)}
    (hpA : IsMeasurableSleeperStrategy pA) :
    ∑ a : Fin 2, ∫⁻ x, pA x a ∂(sourceMeasure 2) = 1 := by
  rw [← lintegral_finsetSum' Finset.univ (fun a _ ↦ hpA a)]
  have hsum : (fun x : SourceSpace 2 ↦ ∑ a : Fin 2, pA x a) = fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; exact (tsum_fintype (pA x)).symm.trans (pA x).tsum_coe
  rw [hsum, lintegral_one, measure_univ]

private lemma sleeper_prod_sum_eq_one {pA : SourceSpace 2 → PMF (Fin 2)}
    {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (h1 : ∀ a, AEMeasurable (fun x ↦ pA (π₁ x) a) (sourceMeasure 3))
    (h2 : ∀ a, AEMeasurable (fun x ↦ pA (π₂ x) a) (sourceMeasure 3)) :
    ∑ a : Fin 2 × Fin 2, ∫⁻ x, pA (π₁ x) a.1 * pA (π₂ x) a.2 ∂(sourceMeasure 3) = 1 := by
  rw [← lintegral_finsetSum' Finset.univ (fun a _ ↦ (h1 a.1).mul (h2 a.2))]
  have hsum :
      (fun x : SourceSpace 3 ↦ ∑ a : Fin 2 × Fin 2, pA (π₁ x) a.1 * pA (π₂ x) a.2) =
        fun _ ↦ (1 : ℝ≥0∞) := by
    ext x; rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum]
    have hones : ∀ y : SourceSpace 2, ∑ a : Fin 2, pA y a = 1 :=
      fun y ↦ (tsum_fintype (pA y)).symm.trans (pA y).tsum_coe
    simp_rw [hones, mul_one, hones]
  rw [hsum, lintegral_one, measure_univ]

/-- Single-round marginal outcome distribution induced by a measurable strategy `pA`. -/
def sleeperMarginal (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) : PMF (Fin 2) :=
  PMF.ofFintype (fun a ↦ ∫⁻ x, pA x a ∂(sourceMeasure 2)) (sleeperMarginal_sum_eq_one hpA)

/-- Pointwise evaluation of `sleeperMarginal`. -/
@[simp, grind =] theorem sleeperMarginal_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2) :
    sleeperMarginal pA hpA a = ∫⁻ x, pA x a ∂(sourceMeasure 2) := by rfl

/-- Definitional unfolding of `sleeperMarginal`. -/
theorem sleeperMarginal_def (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) :
    sleeperMarginal pA hpA = PMF.ofFintype (fun a ↦ ∫⁻ x, pA x a ∂(sourceMeasure 2))
      (by simpa [sleeperMarginal_apply, tsum_fintype] using (sleeperMarginal pA hpA).tsum_coe) := by
  ext a; rfl

/-- Two-round distribution `p₁` when the left input is faithful. -/
def sleeperDist1 (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun a ↦ ∫⁻ x, pA ![x 0, x 1] a.1 * pA ![x 0, x 2] a.2 ∂(sourceMeasure 3))
    (sleeper_prod_sum_eq_one (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide)))

/-- Pointwise evaluation of `sleeperDist1`. -/
@[simp, grind =] theorem sleeperDist1_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    sleeperDist1 pA hpA a =
      ∫⁻ x, pA ![x 0, x 1] a.1 * pA ![x 0, x 2] a.2 ∂(sourceMeasure 3) := by rfl

/-- Definitional unfolding of `sleeperDist1`. -/
theorem sleeperDist1_def (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) :
    sleeperDist1 pA hpA = PMF.ofFintype
      (fun a ↦ ∫⁻ x, pA ![x 0, x 1] a.1 * pA ![x 0, x 2] a.2 ∂(sourceMeasure 3))
      (by simpa [sleeperDist1_apply, tsum_fintype] using (sleeperDist1 pA hpA).tsum_coe) := by
  ext a; rfl

/-- Two-round distribution `p₂` when the right input is faithful. -/
def sleeperDist2 (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) : PMF (Fin 2 × Fin 2) :=
  PMF.ofFintype (fun a ↦ ∫⁻ x, pA ![x 0, x 2] a.1 * pA ![x 1, x 2] a.2 ∂(sourceMeasure 3))
    (sleeper_prod_sum_eq_one (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide)))

/-- Pointwise evaluation of `sleeperDist2`. -/
@[simp, grind =] theorem sleeperDist2_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    sleeperDist2 pA hpA a =
      ∫⁻ x, pA ![x 0, x 2] a.1 * pA ![x 1, x 2] a.2 ∂(sourceMeasure 3) := by rfl

/-- Definitional unfolding of `sleeperDist2`. -/
theorem sleeperDist2_def (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) :
    sleeperDist2 pA hpA = PMF.ofFintype
      (fun a ↦ ∫⁻ x, pA ![x 0, x 2] a.1 * pA ![x 1, x 2] a.2 ∂(sourceMeasure 3))
      (by simpa [sleeperDist2_apply, tsum_fintype] using (sleeperDist2 pA hpA).tsum_coe) := by
  ext a; rfl

/-- Real-valued integral formula for `sleeperMarginal` over `SourceSpace 2`. -/
theorem toReal_sleeperMarginal_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2) :
    (sleeperMarginal pA hpA a).toReal =
      ∫ x : SourceSpace 2, (pA x a).toReal ∂(sourceMeasure 2) := by
  rw [sleeperMarginal_apply]
  have h1 : (∫⁻ x, pA x a ∂(sourceMeasure 2)) =
      ∫⁻ x, ENNReal.ofReal (pA x a).toReal ∂(sourceMeasure 2) :=
    lintegral_congr fun x ↦ (ENNReal.ofReal_toReal (PMF.apply_ne_top (pA x) a)).symm
  rw [h1]
  exact (integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
    ((hpA a).ennreal_toReal).aestronglyMeasurable).symm

private lemma pmf_toReal_le_one {α : Type*} (p : PMF α) (a : α) : (p a).toReal ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using p.coe_le_one a)

private lemma norm_pmf_mul_le_one {α : Type*} (p q : PMF α) (a b : α) :
    ‖(p a).toReal * (q b).toReal‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)]
  calc (p a).toReal * (q b).toReal ≤ 1 * 1 :=
        mul_le_mul (pmf_toReal_le_one p a) (pmf_toReal_le_one q b) ENNReal.toReal_nonneg zero_le_one
    _ = 1 := one_mul 1

/-- Iterated unit-interval integral formula for `sleeperMarginal`. -/
theorem toReal_sleeperMarginal_eq_integral (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2) :
    (sleeperMarginal pA hpA a).toReal =
      ∫ α : unitInterval, ∫ β : unitInterval, (pA ![α, β] a).toReal := by
  rw [toReal_sleeperMarginal_apply]
  let g : unitInterval × unitInterval → ℝ := fun p ↦ (pA ![p.1, p.2] a).toReal
  have hrew : (fun x : SourceSpace 2 ↦ (pA x a).toReal) =
      fun x ↦ g (MeasurableEquiv.finTwoArrow x) := by
    ext x; exact congrArg (fun y ↦ (pA y a).toReal) (by funext i; fin_cases i <;> rfl)
  have hae : AEStronglyMeasurable g
      ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
    have heq : g = (fun x : SourceSpace 2 ↦ (pA x a).toReal) ∘
        MeasurableEquiv.finTwoArrow.symm := by
      ext p; exact congrArg (fun y ↦ (pA y a).toReal) (by funext i; fin_cases i <;> rfl)
    rw [heq]
    exact (((hpA a).ennreal_toReal).aestronglyMeasurable).comp_quasiMeasurePreserving
      measurePreserving_finTwoArrow_source.symm.quasiMeasurePreserving
  rw [hrew, measurePreserving_finTwoArrow_source.integral_comp' g]
  refine integral_prod g (Integrable.of_bound hae 1 (ae_of_all _ fun p ↦ ?_))
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact pmf_toReal_le_one _ _

private lemma toReal_lintegral_prod_pmf {pA : SourceSpace 2 → PMF (Fin 2)}
    {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (h1 : ∀ a, AEMeasurable (fun x ↦ pA (π₁ x) a) (sourceMeasure 3))
    (h2 : ∀ a, AEMeasurable (fun x ↦ pA (π₂ x) a) (sourceMeasure 3)) (a₁ a₂ : Fin 2) :
    (∫⁻ x, pA (π₁ x) a₁ * pA (π₂ x) a₂ ∂(sourceMeasure 3)).toReal =
      ∫ x : SourceSpace 3, (pA (π₁ x) a₁).toReal * (pA (π₂ x) a₂).toReal
        ∂(sourceMeasure 3) := by
  have hfm : AEStronglyMeasurable
      (fun x : SourceSpace 3 ↦ (pA (π₁ x) a₁).toReal * (pA (π₂ x) a₂).toReal)
      (sourceMeasure 3) :=
    (((h1 a₁).ennreal_toReal).mul ((h2 a₂).ennreal_toReal)).aestronglyMeasurable
  have hl : (∫⁻ x, pA (π₁ x) a₁ * pA (π₂ x) a₂ ∂(sourceMeasure 3)) =
      ∫⁻ x, ENNReal.ofReal ((pA (π₁ x) a₁).toReal * (pA (π₂ x) a₂).toReal)
        ∂(sourceMeasure 3) := by
    refine lintegral_congr fun x ↦ ?_
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal
      (ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _))]
  rw [hl]
  exact (integral_eq_lintegral_of_nonneg_ae
    (ae_of_all _ fun _ ↦ mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hfm).symm

/-- Real-valued integral formula for `sleeperDist1` over `SourceSpace 3`. -/
theorem toReal_sleeperDist1_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist1 pA hpA a).toReal =
      ∫ x : SourceSpace 3, (pA ![x 0, x 1] a.1).toReal * (pA ![x 0, x 2] a.2).toReal
        ∂(sourceMeasure 3) := by
  rw [sleeperDist1_apply]
  exact toReal_lintegral_prod_pmf (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    a.1 a.2

/-- Real-valued integral formula for `sleeperDist2` over `SourceSpace 3`. -/
theorem toReal_sleeperDist2_apply (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist2 pA hpA a).toReal =
      ∫ x : SourceSpace 3, (pA ![x 0, x 2] a.1).toReal * (pA ![x 1, x 2] a.2).toReal
        ∂(sourceMeasure 3) := by
  rw [sleeperDist2_apply]
  exact toReal_lintegral_prod_pmf (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    a.1 a.2

private lemma integral_source3_eq_prod
    (e : SourceSpace 3 ≃ᵐ unitInterval × unitInterval × unitInterval)
    (hmp : MeasurePreserving e (sourceMeasure 3)
      ((volume : Measure unitInterval).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))))
    {h : SourceSpace 3 → ℝ} (hh : AEStronglyMeasurable h (sourceMeasure 3))
    (g : unitInterval × unitInterval × unitInterval → ℝ)
    (heq : ∀ x, h x = g (e x)) (hle : ∀ z, ‖g z‖ ≤ 1) :
    ∫ x : SourceSpace 3, h x ∂(sourceMeasure 3) =
      ∫ t : unitInterval, ∫ y : unitInterval × unitInterval, g (t, y)
        ∂((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
  have hrew : h = fun x ↦ g (e x) := funext heq
  have hae : AEStronglyMeasurable g
      ((volume : Measure unitInterval).prod
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval))) := by
    have hcomp : g = h ∘ e.symm := funext fun z ↦
      (congrArg g (e.apply_symm_apply z)).symm.trans (heq (e.symm z)).symm
    rw [hcomp]
    exact hh.comp_quasiMeasurePreserving hmp.symm.quasiMeasurePreserving
  rw [hrew, hmp.integral_comp' g]
  exact integral_prod g (Integrable.of_bound hae 1 (ae_of_all _ hle))

/-- Factored integral representation of `sleeperDist1`:
`p₁(a₁, a₂) = ∫ dα, (∫ dβ₁, pA(a₁|α,β₁)) * (∫ dβ₂, pA(a₂|α,β₂))`. -/
theorem toReal_sleeperDist1_eq_integral_mul (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist1 pA hpA a).toReal =
      ∫ α : unitInterval,
        (∫ β₁ : unitInterval, (pA ![α, β₁] a.1).toReal) *
          (∫ β₂ : unitInterval, (pA ![α, β₂] a.2).toReal) := by
  rw [toReal_sleeperDist1_apply]
  have hh : AEStronglyMeasurable
      (fun x : SourceSpace 3 ↦ (pA ![x 0, x 1] a.1).toReal * (pA ![x 0, x 2] a.2).toReal)
      (sourceMeasure 3) :=
    (((aemeas_pair hpA (by decide) a.1).ennreal_toReal).mul
      ((aemeas_pair hpA (by decide) a.2).ennreal_toReal)).aestronglyMeasurable
  rw [integral_source3_eq_prod TauCeti.finThreeArrow measurePreserving_finThreeArrow_source hh
    (fun z ↦ (pA ![z.1, z.2.1] a.1).toReal * (pA ![z.1, z.2.2] a.2).toReal)
    (fun x ↦ by simp [TauCeti.finThreeArrow_apply])
    (fun z ↦ norm_pmf_mul_le_one _ _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  exact integral_prod_mul (fun β₁ : unitInterval ↦ (pA ![α, β₁] a.1).toReal)
    (fun β₂ : unitInterval ↦ (pA ![α, β₂] a.2).toReal)

/-- Iterated unit-interval integral formula for `sleeperDist1`. -/
theorem toReal_sleeperDist1_eq_integral (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist1 pA hpA a).toReal =
      ∫ α : unitInterval, ∫ β₁ : unitInterval, ∫ β₂ : unitInterval,
        (pA ![α, β₁] a.1).toReal * (pA ![α, β₂] a.2).toReal := by
  rw [toReal_sleeperDist1_eq_integral_mul]
  refine integral_congr_ae (ae_of_all _ fun α ↦ ?_)
  simp_rw [integral_const_mul, integral_mul_const]

/-- Factored integral representation of `sleeperDist2`:
`p₂(a₁, a₂) = ∫ dβ, (∫ dα₁, pA(a₁|α₁,β)) * (∫ dα₂, pA(a₂|α₂,β))`. -/
theorem toReal_sleeperDist2_eq_integral_mul (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist2 pA hpA a).toReal =
      ∫ β : unitInterval,
        (∫ α₁ : unitInterval, (pA ![α₁, β] a.1).toReal) *
          (∫ α₂ : unitInterval, (pA ![α₂, β] a.2).toReal) := by
  rw [toReal_sleeperDist2_apply]
  have hh : AEStronglyMeasurable
      (fun x : SourceSpace 3 ↦ (pA ![x 0, x 2] a.1).toReal * (pA ![x 1, x 2] a.2).toReal)
      (sourceMeasure 3) :=
    (((aemeas_pair hpA (by decide) a.1).ennreal_toReal).mul
      ((aemeas_pair hpA (by decide) a.2).ennreal_toReal)).aestronglyMeasurable
  rw [integral_source3_eq_prod finThreeSwap02Equiv measurePreserving_finThreeSwap02 hh
    (fun z ↦ (pA ![z.2.1, z.1] a.1).toReal * (pA ![z.2.2, z.1] a.2).toReal)
    (fun x ↦ by simp [finThreeSwap02Equiv_apply])
    (fun z ↦ norm_pmf_mul_le_one _ _ _ _)]
  refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
  exact integral_prod_mul (fun α₁ : unitInterval ↦ (pA ![α₁, β] a.1).toReal)
    (fun α₂ : unitInterval ↦ (pA ![α₂, β] a.2).toReal)

/-- Iterated unit-interval integral formula for `sleeperDist2`. -/
theorem toReal_sleeperDist2_eq_integral (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2 × Fin 2) :
    (sleeperDist2 pA hpA a).toReal =
      ∫ β : unitInterval, ∫ α₁ : unitInterval, ∫ α₂ : unitInterval,
        (pA ![α₁, β] a.1).toReal * (pA ![α₂, β] a.2).toReal := by
  rw [toReal_sleeperDist2_eq_integral_mul]
  refine integral_congr_ae (ae_of_all _ fun β ↦ ?_)
  simp_rw [integral_const_mul, integral_mul_const]

private lemma lintegral_swap_congr {pA : SourceSpace 2 → PMF (Fin 2)}
    {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (h1 : ∀ a, AEMeasurable (fun x ↦ pA (π₁ x) a) (sourceMeasure 3))
    (h2 : ∀ a, AEMeasurable (fun x ↦ pA (π₂ x) a) (sourceMeasure 3))
    (σ : Equiv.Perm (Fin 3)) (a₁ a₂ : Fin 2)
    (hswap : ∀ x : SourceSpace 3,
      π₁ (fun i ↦ x (σ.symm i)) = π₂ x ∧ π₂ (fun i ↦ x (σ.symm i)) = π₁ x) :
    (∫⁻ x, pA (π₁ x) a₁ * pA (π₂ x) a₂ ∂(sourceMeasure 3)) =
      ∫⁻ x, pA (π₁ x) a₂ * pA (π₂ x) a₁ ∂(sourceMeasure 3) := by
  let e : (Fin 3 → unitInterval) ≃ᵐ (Fin 3 → unitInterval) :=
    MeasurableEquiv.piCongrLeft (fun _ : Fin 3 ↦ unitInterval) σ
  have hmp : MeasurePreserving e (sourceMeasure 3) (sourceMeasure 3) := by
    rw [sourceMeasure_def]
    exact measurePreserving_piCongrLeft (fun _ : Fin 3 ↦ (volume : Measure unitInterval)) σ
  rw [← hmp.lintegral_comp' (f := fun x ↦ pA (π₁ x) a₁ * pA (π₂ x) a₂) ((h1 a₁).mul (h2 a₂))]
  refine lintegral_congr fun x ↦ ?_
  have he : e x = fun i ↦ x (σ.symm i) := by
    funext i; simp [e, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
  obtain ⟨hs1, hs2⟩ := hswap x
  rw [he, hs1, hs2, mul_comm]

/-- Symmetry of `sleeperDist1`: `p₁(a₁, a₂) = p₁(a₂, a₁)`. -/
theorem sleeperDist1_symm (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a₁ a₂ : Fin 2) :
    sleeperDist1 pA hpA (a₁, a₂) = sleeperDist1 pA hpA (a₂, a₁) := by
  rw [sleeperDist1_apply, sleeperDist1_apply]
  exact lintegral_swap_congr (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    (Equiv.swap (1 : Fin 3) 2) a₁ a₂ fun x ↦ ⟨by ext i; fin_cases i <;> rfl,
      by ext i; fin_cases i <;> rfl⟩

/-- Symmetry of `sleeperDist2`: `p₂(a₁, a₂) = p₂(a₂, a₁)`. -/
theorem sleeperDist2_symm (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) (a₁ a₂ : Fin 2) :
    sleeperDist2 pA hpA (a₁, a₂) = sleeperDist2 pA hpA (a₂, a₁) := by
  rw [sleeperDist2_apply, sleeperDist2_apply]
  exact lintegral_swap_congr (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    (Equiv.swap (0 : Fin 3) 1) a₁ a₂ fun x ↦ ⟨by ext i; fin_cases i <;> rfl,
      by ext i; fin_cases i <;> rfl⟩

private lemma map_fst_sleeperDist_aux {pA : SourceSpace 2 → PMF (Fin 2)}
    (hpA : IsMeasurableSleeperStrategy pA) {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (h1 : ∀ a, AEMeasurable (fun x ↦ pA (π₁ x) a) (sourceMeasure 3))
    (h2 : ∀ a, AEMeasurable (fun x ↦ pA (π₂ x) a) (sourceMeasure 3))
    (hmp : MeasurePreserving π₁ (sourceMeasure 3) (sourceMeasure 2))
    (q : PMF (Fin 2 × Fin 2))
    (hq : ∀ a : Fin 2 × Fin 2, q a = ∫⁻ x, pA (π₁ x) a.1 * pA (π₂ x) a.2 ∂(sourceMeasure 3)) :
    q.map Prod.fst = sleeperMarginal pA hpA := by
  classical
  ext a₁
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans ∑ y : Fin 2, q (a₁, y)
  · fin_cases a₁ <;> simp [Fin.sum_univ_two]
  rw [sleeperMarginal_apply]
  simp_rw [hq]
  rw [← lintegral_finsetSum' Finset.univ
    (f := fun a₂ x ↦ pA (π₁ x) a₁ * pA (π₂ x) a₂) (fun a₂ _ ↦ (h1 a₁).mul (h2 a₂))]
  have hcon : (fun x : SourceSpace 3 ↦ ∑ a₂ : Fin 2, pA (π₁ x) a₁ * pA (π₂ x) a₂) =
      fun x ↦ pA (π₁ x) a₁ := by
    ext x; rw [← Finset.mul_sum]
    rw [(tsum_fintype (pA (π₂ x))).symm.trans (pA (π₂ x)).tsum_coe, mul_one]
  rw [hcon]
  exact hmp.lintegral_comp' (hpA a₁)

/-- First marginal of `sleeperDist1 pA hpA` is `sleeperMarginal pA hpA`. -/
@[simp] theorem map_fst_sleeperDist1 (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) :
    (sleeperDist1 pA hpA).map Prod.fst = sleeperMarginal pA hpA :=
  map_fst_sleeperDist_aux hpA (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    (measurePreserving_pair (by decide)) _ (sleeperDist1_apply pA hpA)

/-- First marginal of `sleeperDist2 pA hpA` is `sleeperMarginal pA hpA`. -/
@[simp] theorem map_fst_sleeperDist2 (pA : SourceSpace 2 → PMF (Fin 2))
    (hpA : IsMeasurableSleeperStrategy pA) :
    (sleeperDist2 pA hpA).map Prod.fst = sleeperMarginal pA hpA :=
  map_fst_sleeperDist_aux hpA (aemeas_pair hpA (by decide)) (aemeas_pair hpA (by decide))
    (measurePreserving_pair (by decide)) _ (sleeperDist2_apply pA hpA)

/-- Exact measure formula for `sleeperMarginal` of a deterministic strategy. -/
theorem sleeperMarginal_pure {f : SourceSpace 2 → Fin 2} (hf : IsMeasurableFiber f)
    (a : Fin 2) :
    sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy a =
      sourceMeasure 2 {x | f x = a} := by
  classical
  rw [sleeperMarginal_apply]
  have hfun : (fun x : SourceSpace 2 ↦ PMF.pure (f x) a) =
      ({x : SourceSpace 2 | f x = a}).indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x; by_cases hx : f x = a <;> simp [hx, Ne.symm]
  rw [hfun, lintegral_indicator ((isMeasurableFiber_iff f).mp hf a), lintegral_one,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]

private lemma lintegral_pure_prod {f : SourceSpace 2 → Fin 2} (hf : IsMeasurableFiber f)
    {π₁ π₂ : SourceSpace 3 → SourceSpace 2}
    (h1 : Measurable π₁) (h2 : Measurable π₂) (a : Fin 2 × Fin 2) :
    (∫⁻ x, PMF.pure (f (π₁ x)) a.1 * PMF.pure (f (π₂ x)) a.2 ∂(sourceMeasure 3)) =
      sourceMeasure 3 {x | f (π₁ x) = a.1 ∧ f (π₂ x) = a.2} := by
  classical
  let S : Set (SourceSpace 3) := {x | f (π₁ x) = a.1 ∧ f (π₂ x) = a.2}
  have hS : MeasurableSet S :=
    (h1 ((isMeasurableFiber_iff f).mp hf a.1)).inter (h2 ((isMeasurableFiber_iff f).mp hf a.2))
  have hfun : (fun x : SourceSpace 3 ↦ PMF.pure (f (π₁ x)) a.1 * PMF.pure (f (π₂ x)) a.2) =
      S.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    by_cases h1x : f (π₁ x) = a.1 <;> by_cases h2x : f (π₂ x) = a.2 <;>
      simp [S, h1x, h2x, Ne.symm]
  rw [hfun, lintegral_indicator hS, lintegral_one, Measure.restrict_apply MeasurableSet.univ,
    Set.univ_inter]

/-- Exact measure formula for `sleeperDist1` of a deterministic strategy. -/
theorem sleeperDist1_pure {f : SourceSpace 2 → Fin 2} (hf : IsMeasurableFiber f)
    (a : Fin 2 × Fin 2) :
    sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy a =
      sourceMeasure 3 {x | f ![x 0, x 1] = a.1 ∧ f ![x 0, x 2] = a.2} := by
  rw [sleeperDist1_apply]
  exact lintegral_pure_prod hf (measurePreserving_pair (by decide)).measurable
    (measurePreserving_pair (by decide)).measurable a

/-- Exact measure formula for `sleeperDist2` of a deterministic strategy. -/
theorem sleeperDist2_pure {f : SourceSpace 2 → Fin 2} (hf : IsMeasurableFiber f)
    (a : Fin 2 × Fin 2) :
    sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy a =
      sourceMeasure 3 {x | f ![x 0, x 2] = a.1 ∧ f ![x 1, x 2] = a.2} := by
  rw [sleeperDist2_apply]
  exact lintegral_pure_prod hf (measurePreserving_pair (by decide)).measurable
    (measurePreserving_pair (by decide)).measurable a

end SleeperStrategies

section OptimizationProblem

/-- Objective score $\frac{1}{2}\sum_{a\in\{1,2\}} (p_1(a,a) + p_2(a,a))$ in the Correlated
Sleeper task. -/
def sleeperScore (p₁ p₂ : PMF (Fin 2 × Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∑ a : Fin 2, ((p₁ (a, a)).toReal + (p₂ (a, a)).toReal)

/-- Definitional unfolding of `sleeperScore`. -/
theorem sleeperScore_def (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    sleeperScore p₁ p₂ =
      (1 / 2 : ℝ) * ∑ a : Fin 2, ((p₁ (a, a)).toReal + (p₂ (a, a)).toReal) := by rfl

/-- Nonnegativity of `sleeperScore`. -/
theorem sleeperScore_nonneg (p₁ p₂ : PMF (Fin 2 × Fin 2)) : 0 ≤ sleeperScore p₁ p₂ := by
  rw [sleeperScore_def]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun _ _ ↦ add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)

/-- Upper bound `sleeperScore p₁ p₂ ≤ 1` for any pair of `PMF (Fin 2 × Fin 2)`s. -/
theorem sleeperScore_le_one (p₁ p₂ : PMF (Fin 2 × Fin 2)) : sleeperScore p₁ p₂ ≤ 1 := by
  rw [sleeperScore_def]
  have hdiag : ∀ p : PMF (Fin 2 × Fin 2), ∑ a : Fin 2, (p (a, a)).toReal ≤ 1 := by
    intro p
    have hsum1 : ∑ x : Fin 2 × Fin 2, (p x).toReal = 1 := by
      rw [← ENNReal.toReal_sum fun x _ ↦ p.apply_ne_top x,
        (tsum_fintype p).symm.trans p.tsum_coe, ENNReal.toReal_one]
    have hexp : ∑ x : Fin 2 × Fin 2, (p x).toReal = (p (0, 0)).toReal + (p (0, 1)).toReal +
        ((p (1, 0)).toReal + (p (1, 1)).toReal) := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rw [Fin.sum_univ_two]
    linarith [ENNReal.toReal_nonneg (a := p (0, 1)), ENNReal.toReal_nonneg (a := p (1, 0))]
  rw [Finset.sum_add_distrib]
  linarith [hdiag p₁, hdiag p₂]

/-- Feasible region $\mathcal{R}$ over measurable stochastic strategies. -/
def sleeperStochasticFeasible : Set (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :=
  {p | ∃ (pA : SourceSpace 2 → PMF (Fin 2)) (hpA : IsMeasurableSleeperStrategy pA),
    sleeperDist1 pA hpA = p.1 ∧ sleeperDist2 pA hpA = p.2 ∧
      sleeperMarginal pA hpA = PMF.uniformFintype (Fin 2)}

/-- Definitional unfolding of `sleeperStochasticFeasible`. -/
theorem sleeperStochasticFeasible_def :
    sleeperStochasticFeasible =
      {p | ∃ (pA : SourceSpace 2 → PMF (Fin 2)) (hpA : IsMeasurableSleeperStrategy pA),
        sleeperDist1 pA hpA = p.1 ∧ sleeperDist2 pA hpA = p.2 ∧
          sleeperMarginal pA hpA = PMF.uniformFintype (Fin 2)} := by rfl

/-- Membership characterization for `sleeperStochasticFeasible`. -/
@[simp, grind =] theorem mem_sleeperStochasticFeasible_iff
    (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperStochasticFeasible ↔
      ∃ (pA : SourceSpace 2 → PMF (Fin 2)) (hpA : IsMeasurableSleeperStrategy pA),
        sleeperDist1 pA hpA = p.1 ∧ sleeperDist2 pA hpA = p.2 ∧
          sleeperMarginal pA hpA = PMF.uniformFintype (Fin 2) := Iff.rfl

/-- Feasible region $\mathcal{L}$ over fiber-measurable deterministic strategies. -/
def sleeperDetFeasible : Set (PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :=
  {p | ∃ (f : SourceSpace 2 → Fin 2) (hf : IsMeasurableFiber f),
    sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.1 ∧
    sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.2 ∧
    sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy =
      PMF.uniformFintype (Fin 2)}

/-- Definitional unfolding of `sleeperDetFeasible`. -/
theorem sleeperDetFeasible_def :
    sleeperDetFeasible =
      {p | ∃ (f : SourceSpace 2 → Fin 2) (hf : IsMeasurableFiber f),
        sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.1 ∧
        sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.2 ∧
        sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy =
          PMF.uniformFintype (Fin 2)} := by rfl

/-- Membership characterization for `sleeperDetFeasible`. -/
@[simp, grind =] theorem mem_sleeperDetFeasible_iff
    (p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2)) :
    p ∈ sleeperDetFeasible ↔
      ∃ (f : SourceSpace 2 → Fin 2) (hf : IsMeasurableFiber f),
        sleeperDist1 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.1 ∧
        sleeperDist2 (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy = p.2 ∧
        sleeperMarginal (fun x ↦ PMF.pure (f x)) hf.isMeasurableSleeperStrategy =
          PMF.uniformFintype (Fin 2) := Iff.rfl

/-- Every deterministic Correlated Sleeper pair belongs to the stochastic feasible region
($\mathcal{L} \subseteq \mathcal{R}$). -/
theorem sleeperDetFeasible_subset_stochastic :
    sleeperDetFeasible ⊆ sleeperStochasticFeasible := by
  rintro p ⟨f, hf, h1, h2, hm⟩
  exact ⟨fun x ↦ PMF.pure (f x), hf.isMeasurableSleeperStrategy, h1, h2, hm⟩

/-- Optimal winning probability $p^*$ over measurable stochastic strategies. -/
def pStar : ℝ :=
  sSup ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
    sleeperStochasticFeasible)

/-- Definitional unfolding of `pStar`. -/
theorem pStar_def :
    pStar = sSup ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
      sleeperStochasticFeasible) := by rfl

/-- Optimal winning probability over fiber-measurable deterministic strategies. -/
def pStarDet : ℝ :=
  sSup ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
    sleeperDetFeasible)

/-- Definitional unfolding of `pStarDet`. -/
theorem pStarDet_def :
    pStarDet = sSup ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
      sleeperDetFeasible) := by rfl

/-- Boundedness above of the Correlated Sleeper objective over `sleeperStochasticFeasible`. -/
theorem bddAbove_sleeperScore :
    BddAbove ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
      sleeperStochasticFeasible) := by
  refine ⟨1, ?_⟩
  rintro y ⟨p, _, rfl⟩
  exact sleeperScore_le_one p.1 p.2

/-- Boundedness above of the Correlated Sleeper objective over `sleeperDetFeasible`. -/
theorem bddAbove_sleeperScore_det :
    BddAbove ((fun p : PMF (Fin 2 × Fin 2) × PMF (Fin 2 × Fin 2) ↦ sleeperScore p.1 p.2) ''
      sleeperDetFeasible) :=
  bddAbove_sleeperScore.mono (Set.image_mono sleeperDetFeasible_subset_stochastic)

end OptimizationProblem

section ExampleStrategy

/-- Example deterministic strategy ignoring the right input:
outputs `0` if $\alpha < 1/2$ and `1` if $\alpha \ge 1/2$. -/
def exampleSleeperStrategy : SourceSpace 2 → Fin 2 :=
  fun x ↦ if (x 0 : ℝ) < 1 / 2 then 0 else 1

/-- Definitional unfolding of `exampleSleeperStrategy`. -/
theorem exampleSleeperStrategy_def :
    exampleSleeperStrategy =
      fun x : SourceSpace 2 ↦ if (x 0 : ℝ) < 1 / 2 then 0 else 1 := by rfl

/-- Pointwise evaluation of `exampleSleeperStrategy`. -/
@[simp, grind =] theorem exampleSleeperStrategy_apply (x : SourceSpace 2) :
    exampleSleeperStrategy x = if (x 0 : ℝ) < 1 / 2 then 0 else 1 := by rfl

private def unitHalf : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

private def halfSet (b : Fin 2) : Set unitInterval :=
  if b = 0 then Set.Iio unitHalf else Set.Ici unitHalf

private lemma measurableSet_halfSet (b : Fin 2) : MeasurableSet (halfSet b) := by
  fin_cases b
  · exact measurableSet_Iio
  · exact measurableSet_Ici

private lemma volume_halfSet (b : Fin 2) :
    (volume : Measure unitInterval) (halfSet b) = (2 : ℝ≥0∞)⁻¹ := by
  fin_cases b
  · rw [show halfSet _ = Set.Iio unitHalf from rfl]
    simp [unitInterval.volume_Iio, unitHalf, one_div, ENNReal.ofReal_inv_of_pos]
  · rw [show halfSet _ = Set.Ici unitHalf from rfl, unitInterval.volume_Ici]
    have hsub : (1 : ℝ) - (unitHalf : ℝ) = 1 / 2 := by norm_num [unitHalf]
    rw [hsub, one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]

private lemma example_eq_iff (y : unitInterval) (b : Fin 2) :
    (if (y : ℝ) < 1 / 2 then (0 : Fin 2) else 1) = b ↔ y ∈ halfSet b := by
  fin_cases b <;> dsimp only [halfSet]
  · change (if (y : ℝ) < 1 / 2 then (0 : Fin 2) else 1) = 0 ↔ (y : ℝ) < (unitHalf : ℝ)
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · exact ⟨fun h0 ↦ absurd h0 (by decide), fun hlt ↦ absurd hlt h⟩
  · change (if (y : ℝ) < 1 / 2 then (0 : Fin 2) else 1) = 1 ↔ (unitHalf : ℝ) ≤ (y : ℝ)
    split_ifs with h
    · exact ⟨fun h1 ↦ absurd h1 (by decide), fun hle ↦ absurd h (not_lt_of_ge hle)⟩
    · exact ⟨fun _ ↦ le_of_not_gt h, fun _ ↦ rfl⟩

private lemma exampleSleeperStrategy_eq_iff (x : SourceSpace 2) (b : Fin 2) :
    exampleSleeperStrategy x = b ↔ x 0 ∈ halfSet b :=
  example_eq_iff (x 0) b

/-- `exampleSleeperStrategy` is fiber-measurable. -/
theorem isMeasurableFiber_exampleSleeperStrategy :
    IsMeasurableFiber exampleSleeperStrategy := by
  rw [isMeasurableFiber_iff]
  intro a
  have heq : {x : SourceSpace 2 | exampleSleeperStrategy x = a} =
      (fun x : SourceSpace 2 ↦ x 0) ⁻¹' halfSet a := by
    ext x; exact example_eq_iff (x 0) a
  rw [heq]
  exact (measurable_pi_apply 0) (measurableSet_halfSet a)

/-- The single-round marginal of `exampleSleeperStrategy` is uniform over `Fin 2`. -/
theorem sleeperMarginal_example :
    sleeperMarginal (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy =
      PMF.uniformFintype (Fin 2) := by
  ext a
  rw [sleeperMarginal_pure isMeasurableFiber_exampleSleeperStrategy, PMF.uniformFintype_apply,
    Fintype.card_fin]
  have heq : {x : SourceSpace 2 | exampleSleeperStrategy x = a} =
      Set.univ.pi ![halfSet a, Set.univ] := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      exampleSleeperStrategy_eq_iff]
    exact ⟨fun h i ↦ by fin_cases i <;> simp [h], fun h ↦ h 0⟩
  rw [heq, sourceMeasure_def, Measure.pi_pi, Fin.prod_univ_two]
  simp [volume_halfSet]

/-- Exact evaluation of `sleeperDist1` on `exampleSleeperStrategy`. -/
theorem sleeperDist1_example_apply (a : Fin 2 × Fin 2) :
    sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy a =
      if a.1 = a.2 then (2 : ℝ≥0∞)⁻¹ else 0 := by
  rw [sleeperDist1_pure isMeasurableFiber_exampleSleeperStrategy]
  rcases a with ⟨a₁, a₂⟩
  by_cases ha : a₁ = a₂
  · subst ha
    have heq : {x : SourceSpace 3 |
        exampleSleeperStrategy ![x 0, x 1] = a₁ ∧ exampleSleeperStrategy ![x 0, x 2] = a₁} =
        Set.univ.pi ![halfSet a₁, Set.univ, Set.univ] := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
        exampleSleeperStrategy_eq_iff, Matrix.cons_val_zero]
      exact ⟨fun h i ↦ by fin_cases i <;> [exact h.1; trivial; trivial],
        fun h ↦ ⟨by simpa using h 0, by simpa using h 0⟩⟩
    rw [heq, sourceMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
    simp [volume_halfSet]
  · have heq : {x : SourceSpace 3 |
        exampleSleeperStrategy ![x 0, x 1] = a₁ ∧ exampleSleeperStrategy ![x 0, x 2] = a₂} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2⟩; exact ha (h1.symm.trans h2)
    rw [heq, measure_empty, ite_eq_right_iff.mpr fun h ↦ absurd h ha]

/-- For `exampleSleeperStrategy`, `p₁(0, 0) = 1/2`. -/
theorem sleeperDist1_example :
    (sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy (0, 0)).toReal =
      1 / 2 := by
  rw [sleeperDist1_example_apply]; norm_num

/-- For `exampleSleeperStrategy`, `p₂` is the uniform distribution on `Fin 2 × Fin 2`. -/
theorem sleeperDist2_example_eq_uniform :
    sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy =
      PMF.uniformFintype (Fin 2 × Fin 2) := by
  ext ⟨a₁, a₂⟩
  rw [sleeperDist2_pure isMeasurableFiber_exampleSleeperStrategy, PMF.uniformFintype_apply]
  have heq : {x : SourceSpace 3 |
      exampleSleeperStrategy ![x 0, x 2] = a₁ ∧ exampleSleeperStrategy ![x 1, x 2] = a₂} =
      Set.univ.pi ![halfSet a₁, halfSet a₂, Set.univ] := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left,
      exampleSleeperStrategy_eq_iff, Matrix.cons_val_zero]
    exact ⟨fun ⟨h1, h2⟩ i ↦ by fin_cases i <;> [exact h1; exact h2; trivial],
      fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩⟩
  rw [heq, sourceMeasure_def, Measure.pi_pi, Fin.prod_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Fin.isValue,
    volume_halfSet, Fintype.card_prod, Fintype.card_fin]
  rw [← ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num))]
  norm_num

/-- For `exampleSleeperStrategy`, `p₂(0, 0) = 1/4`. -/
theorem sleeperDist2_example :
    (sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy (0, 0)).toReal =
      1 / 4 := by
  rw [sleeperDist2_example_eq_uniform, PMF.uniformFintype_apply]
  norm_num [Fintype.card_prod]

/-- The pair induced by `exampleSleeperStrategy` lies in `sleeperDetFeasible`. -/
theorem exampleSleeperPair_mem_detFeasible :
    (sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy,
      sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
        isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy) ∈
      sleeperDetFeasible :=
  ⟨exampleSleeperStrategy, isMeasurableFiber_exampleSleeperStrategy, rfl, rfl,
    sleeperMarginal_example⟩

/-- `exampleSleeperStrategy` achieves Correlated Sleeper score `3 / 4`. -/
theorem sleeperScore_example :
    sleeperScore
        (sleeperDist1 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
          isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy)
        (sleeperDist2 (fun x ↦ PMF.pure (exampleSleeperStrategy x))
          isMeasurableFiber_exampleSleeperStrategy.isMeasurableSleeperStrategy) =
      3 / 4 := by
  rw [sleeperScore_def, Fin.sum_univ_two]
  simp only [sleeperDist1_example_apply, sleeperDist2_example_eq_uniform, PMF.uniformFintype_apply,
    Fintype.card_prod, Fintype.card_fin, ↓reduceIte]
  norm_num

/-- Deterministic optimal score `pStarDet` is at most the stochastic optimum `pStar`. -/
theorem pStarDet_le_pStar : pStarDet ≤ pStar := by
  rw [pStarDet_def, pStar_def]
  refine csSup_le_csSup bddAbove_sleeperScore ?_
    (Set.image_mono sleeperDetFeasible_subset_stochastic)
  exact ⟨_, ⟨_, exampleSleeperPair_mem_detFeasible, rfl⟩⟩

/-- Lower bound `3 / 4 ≤ pStarDet` witnessed by `exampleSleeperStrategy`. -/
theorem three_fourths_le_pStarDet : (3 / 4 : ℝ) ≤ pStarDet := by
  rw [← sleeperScore_example, pStarDet_def]
  exact le_csSup bddAbove_sleeperScore_det ⟨_, exampleSleeperPair_mem_detFeasible, rfl⟩

/-- Lower bound `3 / 4 ≤ pStar` witnessed by `exampleSleeperStrategy`. -/
theorem three_fourths_le_pStar : (3 / 4 : ℝ) ≤ pStar :=
  three_fourths_le_pStarDet.trans pStarDet_le_pStar

end ExampleStrategy

section SleeperNetworks

/-- Correlated Sleeper configuration 1: two agents sharing input `0`. -/
@[expose] def scNet1 : SingleNetwork where
  numStrategies := 1
  numAgents := 2
  numSources := 3
  inputArity := fun _ ↦ 2
  strategyMap := fun _ ↦ 0
  connMap := fun p i ↦ match p with
    | ⟨0, _⟩ => if i.1 = 0 then 0 else 1
    | ⟨1, _⟩ => if i.1 = 0 then 0 else 2

/-- Correlated Sleeper configuration 2: two agents sharing input `2`. -/
@[expose] def scNet2 : SingleNetwork where
  numStrategies := 1
  numAgents := 2
  numSources := 3
  inputArity := fun _ ↦ 2
  strategyMap := fun _ ↦ 0
  connMap := fun p i ↦ match p with
    | ⟨0, _⟩ => if i.1 = 0 then 0 else 2
    | ⟨1, _⟩ => if i.1 = 0 then 1 else 2

/-- Correlated Sleeper configuration 3: a single isolated agent. -/
@[expose] def scNet3 : SingleNetwork where
  numStrategies := 1
  numAgents := 1
  numSources := 2
  inputArity := fun _ ↦ 2
  strategyMap := fun _ ↦ 0
  connMap := fun _ i ↦ if i.1 = 0 then 0 else 1

/-- Auxiliary disconnected Correlated Sleeper configuration 4. -/
@[expose] def scNet4 : SingleNetwork where
  numStrategies := 1
  numAgents := 5
  numSources := 8
  inputArity := fun _ ↦ 2
  strategyMap := fun _ ↦ 0
  connMap := fun p i ↦ match p with
    | ⟨0, _⟩ => if i.1 = 0 then 0 else 1
    | ⟨1, _⟩ => if i.1 = 0 then 0 else 2
    | ⟨2, _⟩ => if i.1 = 0 then 3 else 5
    | ⟨3, _⟩ => if i.1 = 0 then 4 else 5
    | ⟨4, _⟩ => if i.1 = 0 then 6 else 7

/-- Three-configuration Correlated Sleeper multi-network scenario `(scNet1, scNet2, scNet3)`. -/
@[expose] def scScenario3 : MultiNetworkScenario where
  numConfigs := 3
  numStrategies := 1
  inputArity := fun _ ↦ 2
  numAgents := fun c ↦ match c with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1
  numSources := fun c ↦ match c with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2
  strategyMap := fun _ _ ↦ 0
  connMap := fun c ↦ match c with
    | ⟨0, _⟩ => scNet1.connMap
    | ⟨1, _⟩ => scNet2.connMap
    | ⟨2, _⟩ => scNet3.connMap

/-- Four-configuration Correlated Sleeper multi-network scenario
`(scNet1, scNet2, scNet3, scNet4)`. -/
@[expose] def scScenario4 : MultiNetworkScenario where
  numConfigs := 4
  numStrategies := 1
  inputArity := fun _ ↦ 2
  numAgents := fun c ↦ match c with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 2 | ⟨2, _⟩ => 1 | ⟨3, _⟩ => 5
  numSources := fun c ↦ match c with | ⟨0, _⟩ => 3 | ⟨1, _⟩ => 3 | ⟨2, _⟩ => 2 | ⟨3, _⟩ => 8
  strategyMap := fun _ _ ↦ 0
  connMap := fun c ↦ match c with
    | ⟨0, _⟩ => scNet1.connMap
    | ⟨1, _⟩ => scNet2.connMap
    | ⟨2, _⟩ => scNet3.connMap
    | ⟨3, _⟩ => scNet4.connMap

instance instNeZeroScNet1Strategies : NeZero scNet1.numStrategies := ⟨by decide⟩
instance instNeZeroScNet1Agents : NeZero scNet1.numAgents := ⟨by decide⟩
instance instNeZeroScNet1Sources : NeZero scNet1.numSources := ⟨by decide⟩
instance instNeZeroScNet2Strategies : NeZero scNet2.numStrategies := ⟨by decide⟩
instance instNeZeroScNet2Agents : NeZero scNet2.numAgents := ⟨by decide⟩
instance instNeZeroScNet2Sources : NeZero scNet2.numSources := ⟨by decide⟩
instance instNeZeroScNet3Strategies : NeZero scNet3.numStrategies := ⟨by decide⟩
instance instNeZeroScNet3Agents : NeZero scNet3.numAgents := ⟨by decide⟩
instance instNeZeroScNet3Sources : NeZero scNet3.numSources := ⟨by decide⟩
instance instNeZeroScNet4Strategies : NeZero scNet4.numStrategies := ⟨by decide⟩
instance instNeZeroScNet4Agents : NeZero scNet4.numAgents := ⟨by decide⟩
instance instNeZeroScNet4Sources : NeZero scNet4.numSources := ⟨by decide⟩
instance instNeZeroScScenario3Configs : NeZero scScenario3.numConfigs := ⟨by decide⟩
instance instNeZeroScScenario3Strategies : NeZero scScenario3.numStrategies := ⟨by decide⟩
instance instNeZeroScScenario4Configs : NeZero scScenario4.numConfigs := ⟨by decide⟩
instance instNeZeroScScenario4Strategies : NeZero scScenario4.numStrategies := ⟨by decide⟩

/-- Canonical outcome equivalence `(Fin 2 → Fin 2) ≃ Fin 2 × Fin 2` for `scNet1` and `scNet2`. -/
def scOutcome12Equiv : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 where
  toFun x := (x 0, x 1)
  invFun p := ![p.1, p.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨a, b⟩; rfl

theorem scOutcome12Equiv_def (x : Fin 2 → Fin 2) : scOutcome12Equiv x = (x 0, x 1) := by rfl

@[simp, grind =] theorem scOutcome12Equiv_apply (x : Fin 2 → Fin 2) :
    scOutcome12Equiv x = (x 0, x 1) := by rfl

@[simp, grind =] theorem scOutcome12Equiv_symm_apply (p : Fin 2 × Fin 2) :
    scOutcome12Equiv.symm p = ![p.1, p.2] := by rfl

/-- Canonical outcome equivalence `(Fin 1 → Fin 2) ≃ Fin 2` for `scNet3`. -/
def scOutcome3Equiv : (Fin 1 → Fin 2) ≃ Fin 2 where
  toFun x := x 0
  invFun a := ![a]
  left_inv x := by funext i; fin_cases i; rfl
  right_inv _ := rfl

theorem scOutcome3Equiv_def (x : Fin 1 → Fin 2) : scOutcome3Equiv x = x 0 := by rfl

@[simp, grind =] theorem scOutcome3Equiv_apply (x : Fin 1 → Fin 2) :
    scOutcome3Equiv x = x 0 := by rfl

@[simp, grind =] theorem scOutcome3Equiv_symm_apply (a : Fin 2) :
    scOutcome3Equiv.symm a = ![a] := by rfl

/-- Canonical outcome equivalence `(Fin 5 → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Fin 2`
for `scNet4`. -/
def scOutcome4Equiv : (Fin 5 → Fin 2) ≃ (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Fin 2 where
  toFun x := ((x 0, x 1), (x 2, x 3), x 4)
  invFun p := ![p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv p := by rcases p with ⟨⟨a, b⟩, ⟨c, d⟩, e⟩; rfl

theorem scOutcome4Equiv_def (x : Fin 5 → Fin 2) :
    scOutcome4Equiv x = ((x 0, x 1), (x 2, x 3), x 4) := by rfl

@[simp, grind =] theorem scOutcome4Equiv_apply (x : Fin 5 → Fin 2) :
    scOutcome4Equiv x = ((x 0, x 1), (x 2, x 3), x 4) := by rfl

@[simp, grind =] theorem scOutcome4Equiv_symm_apply
    (p : (Fin 2 × Fin 2) × (Fin 2 × Fin 2) × Fin 2) :
    scOutcome4Equiv.symm p = ![p.1.1, p.1.2, p.2.1.1, p.2.1.2, p.2.2] := by rfl

/-- Multi-network target tuple `(p₁, p₂, U₂)` for `scScenario3`. -/
def scProfile3 (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    ∀ c : Fin scScenario3.numConfigs, PMF (ConfigOutcome scScenario3 (fun _ ↦ Fin 2) c)
  | ⟨0, _⟩ => p₁.map scOutcome12Equiv.symm
  | ⟨1, _⟩ => p₂.map scOutcome12Equiv.symm
  | ⟨2, _⟩ => (PMF.uniformFintype (Fin 2)).map scOutcome3Equiv.symm

@[simp, grind =] theorem scProfile3_zero (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile3 p₁ p₂ 0 = p₁.map scOutcome12Equiv.symm := by rfl

@[simp, grind =] theorem scProfile3_one (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile3 p₁ p₂ 1 = p₂.map scOutcome12Equiv.symm := by rfl

@[simp, grind =] theorem scProfile3_two (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile3 p₁ p₂ 2 = (PMF.uniformFintype (Fin 2)).map scOutcome3Equiv.symm := by rfl

/-- Multi-network target tuple `(p₁, p₂, U₂, p₁ ⊗ p₂ ⊗ U₂)` for `scScenario4`. -/
def scProfile4 (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    ∀ c : Fin scScenario4.numConfigs, PMF (ConfigOutcome scScenario4 (fun _ ↦ Fin 2) c)
  | ⟨0, _⟩ => p₁.map scOutcome12Equiv.symm
  | ⟨1, _⟩ => p₂.map scOutcome12Equiv.symm
  | ⟨2, _⟩ => (PMF.uniformFintype (Fin 2)).map scOutcome3Equiv.symm
  | ⟨3, _⟩ => (p₁.prod (p₂.prod (PMF.uniformFintype (Fin 2)))).map scOutcome4Equiv.symm

@[simp, grind =] theorem scProfile4_zero (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile4 p₁ p₂ 0 = p₁.map scOutcome12Equiv.symm := by rfl

@[simp, grind =] theorem scProfile4_one (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile4 p₁ p₂ 1 = p₂.map scOutcome12Equiv.symm := by rfl

@[simp, grind =] theorem scProfile4_two (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile4 p₁ p₂ 2 = (PMF.uniformFintype (Fin 2)).map scOutcome3Equiv.symm := by rfl

@[simp, grind =] theorem scProfile4_three (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    scProfile4 p₁ p₂ 3 =
      (p₁.prod (p₂.prod (PMF.uniformFintype (Fin 2)))).map scOutcome4Equiv.symm := by rfl

private lemma pmf_map_equiv_apply {α β : Type*} (q : PMF α) (e : α ≃ β) (b : β) :
    (q.map e) b = q (e.symm b) := by
  classical
  rw [PMF.map_apply]
  refine (tsum_eq_single (e.symm b) fun a ha ↦ ?_).trans (by simp)
  have hne : b ≠ e a := fun h ↦ ha (e.injective (by simp [h]))
  simp [hne]

private lemma pmf_map_equiv_inj {α β : Type*} (e : α ≃ β) {p q : PMF α}
    (h : p.map e = q.map e) : p = q := by
  ext a
  have h' := congrArg (fun r : PMF β ↦ r (e a)) h
  rw [pmf_map_equiv_apply, pmf_map_equiv_apply, e.symm_apply_apply] at h'
  exact h'

private lemma multiNetworkPMF_eq_single (M : MultiNetworkScenario)
    {Out : Fin M.numStrategies → Type*} [∀ k, Fintype (Out k)] (c : Fin M.numConfigs)
    (f : ∀ k, (Fin (M.inputArity k) → unitInterval) → Out k)
    (hf : ∀ k, IsMeasurableFiber (f k)) :
    multiNetworkPMF M c f hf = singleNetworkPMF (M.config c) f hf := by
  ext a; rw [multiNetworkPMF_apply, singleNetworkPMF_apply]
  congr 1; ext x
  simp only [Set.mem_ofPred_eq, funext_iff, multiNetworkEval_apply, singleNetworkEval_apply]

private lemma fin_pair_vec {S : ℕ} (x : Fin S → unitInterval) (i j : Fin S) :
    (fun k : Fin 2 ↦ x (if k.1 = 0 then i else j)) = ![x i, x j] := by
  funext k; fin_cases k <;> rfl

private lemma scNet1_pmf_eq {F : ∀ k : Fin scNet1.numStrategies,
    (Fin (scNet1.inputArity k) → unitInterval) → Fin 2} (hF : ∀ k, IsMeasurableFiber (F k)) :
    singleNetworkPMF scNet1 F hF =
      (sleeperDist1 (fun x ↦ PMF.pure (F 0 x))
        (hF 0).isMeasurableSleeperStrategy).map scOutcome12Equiv.symm := by
  ext x
  refine (singleNetworkPMF_apply scNet1 F hF x).trans ?_
  refine Eq.trans ?_ (pmf_map_equiv_apply _ scOutcome12Equiv.symm x).symm
  rw [Equiv.symm_symm, sleeperDist1_pure (hF 0)]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h ⟨0, by decide⟩; rw [singleNetworkEval_apply] at h0
      exact (congrArg (F 0) (fin_pair_vec y 0 1)).symm.trans h0
    · have h1 := h ⟨1, by decide⟩; rw [singleNetworkEval_apply] at h1
      exact (congrArg (F 0) (fin_pair_vec y 0 2)).symm.trans h1
  · rintro ⟨h0, h1⟩ p
    fin_cases p <;> rw [singleNetworkEval_apply]
    · exact (congrArg (F 0) (fin_pair_vec y 0 1)).trans h0
    · exact (congrArg (F 0) (fin_pair_vec y 0 2)).trans h1

private lemma scNet2_pmf_eq {F : ∀ k : Fin scNet2.numStrategies,
    (Fin (scNet2.inputArity k) → unitInterval) → Fin 2} (hF : ∀ k, IsMeasurableFiber (F k)) :
    singleNetworkPMF scNet2 F hF =
      (sleeperDist2 (fun x ↦ PMF.pure (F 0 x))
        (hF 0).isMeasurableSleeperStrategy).map scOutcome12Equiv.symm := by
  ext x
  refine (singleNetworkPMF_apply scNet2 F hF x).trans ?_
  refine Eq.trans ?_ (pmf_map_equiv_apply _ scOutcome12Equiv.symm x).symm
  rw [Equiv.symm_symm, sleeperDist2_pure (hF 0)]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, funext_iff]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h ⟨0, by decide⟩; rw [singleNetworkEval_apply] at h0
      exact (congrArg (F 0) (fin_pair_vec y 0 2)).symm.trans h0
    · have h1 := h ⟨1, by decide⟩; rw [singleNetworkEval_apply] at h1
      exact (congrArg (F 0) (fin_pair_vec y 1 2)).symm.trans h1
  · rintro ⟨h0, h1⟩ p
    fin_cases p <;> rw [singleNetworkEval_apply]
    · exact (congrArg (F 0) (fin_pair_vec y 0 2)).trans h0
    · exact (congrArg (F 0) (fin_pair_vec y 1 2)).trans h1

private lemma scNet3_pmf_eq {F : ∀ k : Fin scNet3.numStrategies,
    (Fin (scNet3.inputArity k) → unitInterval) → Fin 2} (hF : ∀ k, IsMeasurableFiber (F k)) :
    singleNetworkPMF scNet3 F hF =
      (sleeperMarginal (fun x ↦ PMF.pure (F 0 x))
        (hF 0).isMeasurableSleeperStrategy).map scOutcome3Equiv.symm := by
  ext x
  refine (singleNetworkPMF_apply scNet3 F hF x).trans ?_
  refine Eq.trans ?_ (pmf_map_equiv_apply _ scOutcome3Equiv.symm x).symm
  rw [Equiv.symm_symm, sleeperMarginal_pure (hF 0)]
  congr 1; ext y
  simp only [Set.mem_ofPred_eq, funext_iff]
  have hy : (fun i : Fin (scNet3.inputArity 0) ↦ y (scNet3.connMap 0 i)) = y := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h
    have h0 := h ⟨0, by decide⟩; rw [singleNetworkEval_apply] at h0
    exact (congrArg (F 0) hy).symm.trans h0
  · intro h0 p
    fin_cases p; rw [singleNetworkEval_apply]
    exact (congrArg (F 0) hy).trans h0

private def source8SplitEquiv : SourceSpace 8 ≃ᵐ SourceSpace 3 × SourceSpace 3 × SourceSpace 2 where
  toFun x := (![x 0, x 1, x 2], ![x 3, x 4, x 5], ![x 6, x 7])
  invFun y := ![y.1 0, y.1 1, y.1 2, y.2.1 0, y.2.1 1, y.2.1 2, y.2.2 0, y.2.2 1]
  left_inv x := by funext i; fin_cases i <;> rfl
  right_inv y := by rcases y with ⟨y1, y2, y3⟩; ext i <;> fin_cases i <;> rfl
  measurable_toFun :=
    (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_pi_apply _).prodMk
      ((measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_pi_apply _).prodMk
        (measurable_pi_iff.mpr fun i ↦ by fin_cases i <;> exact measurable_pi_apply _))
  measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
    fin_cases i <;> dsimp
    · exact (measurable_pi_apply 0).comp measurable_fst
    · exact (measurable_pi_apply 1).comp measurable_fst
    · exact (measurable_pi_apply 2).comp measurable_fst
    · exact (measurable_pi_apply 0).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply 1).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply 2).comp (measurable_fst.comp measurable_snd)
    · exact (measurable_pi_apply 0).comp (measurable_snd.comp measurable_snd)
    · exact (measurable_pi_apply 1).comp (measurable_snd.comp measurable_snd)

private lemma measurePreserving_source8SplitEquiv :
    MeasurePreserving source8SplitEquiv (sourceMeasure 8)
      ((sourceMeasure 3).prod ((sourceMeasure 3).prod (sourceMeasure 2))) := by
  refine MeasurePreserving.symm _ ⟨source8SplitEquiv.symm.measurable, ?_⟩
  simp_rw [sourceMeasure_def]
  refine (Measure.pi_eq fun s _ ↦ ?_).symm
  have hpre : source8SplitEquiv.symm ⁻¹' Set.univ.pi s =
      (Set.univ.pi ![s 0, s 1, s 2]) ×ˢ
        ((Set.univ.pi ![s 3, s 4, s 5]) ×ˢ (Set.univ.pi ![s 6, s 7])) := by
    ext ⟨y1, y2, y3⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · fin_cases i <;> [exact h 0; exact h 1; exact h 2]
      · fin_cases i <;> [exact h 3; exact h 4; exact h 5]
      · fin_cases i <;> [exact h 6; exact h 7]
    · rintro ⟨h1, h2, h3⟩ i
      fin_cases i <;> first
        | exact h1 0 | exact h1 1 | exact h1 2
        | exact h2 0 | exact h2 1 | exact h2 2
        | exact h3 0 | exact h3 1
  rw [source8SplitEquiv.symm.map_apply, hpre, Measure.prod_prod, Measure.prod_prod]
  simp_rw [Measure.pi_pi]
  rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.prod_univ_two, Fin.prod_univ_eight]
  simp [mul_assoc]

private lemma scNet4_pmf_eq {F : ∀ k : Fin scNet4.numStrategies,
    (Fin (scNet4.inputArity k) → unitInterval) → Fin 2} (hF : ∀ k, IsMeasurableFiber (F k)) :
    singleNetworkPMF scNet4 F hF =
      ((sleeperDist1 (fun x ↦ PMF.pure (F 0 x)) (hF 0).isMeasurableSleeperStrategy).prod
        ((sleeperDist2 (fun x ↦ PMF.pure (F 0 x)) (hF 0).isMeasurableSleeperStrategy).prod
          (sleeperMarginal (fun x ↦ PMF.pure (F 0 x))
            (hF 0).isMeasurableSleeperStrategy))).map scOutcome4Equiv.symm := by
  ext x
  refine (singleNetworkPMF_apply scNet4 F hF x).trans ?_
  refine Eq.trans ?_ (pmf_map_equiv_apply _ scOutcome4Equiv.symm x).symm
  rw [Equiv.symm_symm, PMF.prod_apply, PMF.prod_apply,
    sleeperDist1_pure (hF 0), sleeperDist2_pure (hF 0), sleeperMarginal_pure (hF 0)]
  let E₁ : Set (SourceSpace 3) :=
    {u | F 0 ![u 0, u 1] = x ⟨0, by decide⟩ ∧ F 0 ![u 0, u 2] = x ⟨1, by decide⟩}
  let E₂ : Set (SourceSpace 3) :=
    {v | F 0 ![v 0, v 2] = x ⟨2, by decide⟩ ∧ F 0 ![v 1, v 2] = x ⟨3, by decide⟩}
  let E₃ : Set (SourceSpace 2) := {w | F 0 w = x ⟨4, by decide⟩}
  have heq : {y : SourceSpace scNet4.numSources | singleNetworkEval scNet4 F y = x} =
      source8SplitEquiv ⁻¹' (E₁ ×ˢ (E₂ ×ˢ E₃)) := by
    ext y
    simp only [Set.mem_ofPred_eq, E₁, E₂, E₃, funext_iff]
    constructor
    · intro h
      refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
      · have h0 := h ⟨0, by decide⟩; rw [singleNetworkEval_apply] at h0
        exact (congrArg (F 0) (fin_pair_vec y 0 1)).symm.trans h0
      · have h1 := h ⟨1, by decide⟩; rw [singleNetworkEval_apply] at h1
        exact (congrArg (F 0) (fin_pair_vec y 0 2)).symm.trans h1
      · have h2 := h ⟨2, by decide⟩; rw [singleNetworkEval_apply] at h2
        exact (congrArg (F 0) (fin_pair_vec y 3 5)).symm.trans h2
      · have h3 := h ⟨3, by decide⟩; rw [singleNetworkEval_apply] at h3
        exact (congrArg (F 0) (fin_pair_vec y 4 5)).symm.trans h3
      · have h4 := h ⟨4, by decide⟩; rw [singleNetworkEval_apply] at h4
        exact (congrArg (F 0) (fin_pair_vec y 6 7)).symm.trans h4
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩, h4⟩ p
      fin_cases p <;> rw [singleNetworkEval_apply]
      · exact (congrArg (F 0) (fin_pair_vec y 0 1)).trans h0
      · exact (congrArg (F 0) (fin_pair_vec y 0 2)).trans h1
      · exact (congrArg (F 0) (fin_pair_vec y 3 5)).trans h2
      · exact (congrArg (F 0) (fin_pair_vec y 4 5)).trans h3
      · exact (congrArg (F 0) (fin_pair_vec y 6 7)).trans h4
  rw [show {y : SourceSpace scNet4.numSources | singleNetworkEval scNet4 F y = x} =
      source8SplitEquiv ⁻¹' (E₁ ×ˢ (E₂ ×ˢ E₃)) from heq]
  change (sourceMeasure 8) (source8SplitEquiv ⁻¹' (E₁ ×ˢ (E₂ ×ˢ E₃))) = _
  rw [measurePreserving_source8SplitEquiv.measure_preimage]
  · rw [Measure.prod_prod, Measure.prod_prod]; rfl
  · have hf' := (isMeasurableFiber_iff (F 0)).mp (hF 0)
    have hE1 : MeasurableSet E₁ :=
      ((measurePreserving_pair (by decide)).measurable (hf' (x ⟨0, by decide⟩))).inter
        ((measurePreserving_pair (by decide)).measurable (hf' (x ⟨1, by decide⟩)))
    have hE2 : MeasurableSet E₂ :=
      ((measurePreserving_pair (by decide)).measurable (hf' (x ⟨2, by decide⟩))).inter
        ((measurePreserving_pair (by decide)).measurable (hf' (x ⟨3, by decide⟩)))
    exact (hE1.prod (hE2.prod (hf' (x ⟨4, by decide⟩)))).nullMeasurableSet

/-- Causal-compatibility equivalence:
`(p₁, p₂) ∈ sleeperDetFeasible` iff `(p₁, p₂, U₂) ∈ causalCompatibleSet scScenario3`. -/
theorem mem_sleeperDetFeasible_iff_causalCompatible3 (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    (p₁, p₂) ∈ sleeperDetFeasible ↔
      scProfile3 p₁ p₂ ∈ causalCompatibleSet scScenario3 (fun _ ↦ Fin 2) := by
  rw [mem_sleeperDetFeasible_iff, mem_causalCompatibleSet_iff]
  constructor
  · rintro ⟨f, hf, h1, h2, hm⟩
    refine ⟨(fun _ ↦ f : ∀ k : Fin scScenario3.numStrategies,
        (Fin (scScenario3.inputArity k) → unitInterval) → Fin 2), fun _ ↦ hf, fun c ↦ ?_⟩
    fin_cases c
    · exact (multiNetworkPMF_eq_single scScenario3 ⟨0, by decide⟩ _ _).trans
        ((scNet1_pmf_eq _).trans (by rw [h1]; rfl))
    · exact (multiNetworkPMF_eq_single scScenario3 ⟨1, by decide⟩ _ _).trans
        ((scNet2_pmf_eq _).trans (by rw [h2]; rfl))
    · exact (multiNetworkPMF_eq_single scScenario3 ⟨2, by decide⟩ _ _).trans
        ((scNet3_pmf_eq _).trans (by rw [hm]; rfl))
  · rintro ⟨F, hF, hc⟩
    refine ⟨F 0, hF 0, ?_, ?_, ?_⟩
    · have h0 := (scNet1_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario3 ⟨0, by decide⟩ F hF).symm.trans (hc 0))
      exact pmf_map_equiv_inj scOutcome12Equiv.symm h0
    · have h1 := (scNet2_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario3 ⟨1, by decide⟩ F hF).symm.trans (hc 1))
      exact pmf_map_equiv_inj scOutcome12Equiv.symm h1
    · have h2 := (scNet3_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario3 ⟨2, by decide⟩ F hF).symm.trans (hc 2))
      exact pmf_map_equiv_inj scOutcome3Equiv.symm h2

/-- Four-network causal-compatibility equivalence:
`(p₁, p₂) ∈ sleeperDetFeasible` iff `(p₁, p₂, U₂, p₁ ⊗ p₂ ⊗ U₂) ∈ causalCompatibleSet
scScenario4`. -/
theorem mem_sleeperDetFeasible_iff_causalCompatible4 (p₁ p₂ : PMF (Fin 2 × Fin 2)) :
    (p₁, p₂) ∈ sleeperDetFeasible ↔
      scProfile4 p₁ p₂ ∈ causalCompatibleSet scScenario4 (fun _ ↦ Fin 2) := by
  rw [mem_sleeperDetFeasible_iff, mem_causalCompatibleSet_iff]
  constructor
  · rintro ⟨f, hf, h1, h2, hm⟩
    refine ⟨(fun _ ↦ f : ∀ k : Fin scScenario4.numStrategies,
        (Fin (scScenario4.inputArity k) → unitInterval) → Fin 2), fun _ ↦ hf, fun c ↦ ?_⟩
    fin_cases c
    · exact (multiNetworkPMF_eq_single scScenario4 ⟨0, by decide⟩ _ _).trans
        ((scNet1_pmf_eq _).trans (by rw [h1]; rfl))
    · exact (multiNetworkPMF_eq_single scScenario4 ⟨1, by decide⟩ _ _).trans
        ((scNet2_pmf_eq _).trans (by rw [h2]; rfl))
    · exact (multiNetworkPMF_eq_single scScenario4 ⟨2, by decide⟩ _ _).trans
        ((scNet3_pmf_eq _).trans (by rw [hm]; rfl))
    · exact (multiNetworkPMF_eq_single scScenario4 ⟨3, by decide⟩ _ _).trans
        ((scNet4_pmf_eq _).trans (by rw [h1, h2, hm]; rfl))
  · rintro ⟨F, hF, hc⟩
    refine ⟨F 0, hF 0, ?_, ?_, ?_⟩
    · have h0 := (scNet1_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario4 ⟨0, by decide⟩ F hF).symm.trans (hc 0))
      exact pmf_map_equiv_inj scOutcome12Equiv.symm h0
    · have h1 := (scNet2_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario4 ⟨1, by decide⟩ F hF).symm.trans (hc 1))
      exact pmf_map_equiv_inj scOutcome12Equiv.symm h1
    · have h2 := (scNet3_pmf_eq hF).symm.trans
        ((multiNetworkPMF_eq_single scScenario4 ⟨2, by decide⟩ F hF).symm.trans (hc 2))
      exact pmf_map_equiv_inj scOutcome3Equiv.symm h2

end SleeperNetworks

section Parametrization

private lemma toReal_map_fst_eq_sum {p : PMF (Fin 2 × Fin 2)} (a : Fin 2) :
    ((p.map Prod.fst) a).toReal = (p (a, 0)).toReal + (p (a, 1)).toReal := by
  classical
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type]
  trans (p (a, 0) + p (a, 1)).toReal
  · congr 1; fin_cases a <;> simp [Fin.sum_univ_two]
  · exact ENNReal.toReal_add (p.apply_ne_top _) (p.apply_ne_top _)

/-- **Lemma `lem:sc lambdas`**: any `(p₁, p₂) ∈ sleeperStochasticFeasible` is parametrized by
$\lambda_1 = p_1(0, 0)$ and $\lambda_2 = p_2(0, 0)$ in $[0, 1/2]$, with $p_c(1, 1) = \lambda_c$ and
$p_c(0, 1) = p_c(1, 0) = 1/2 - \lambda_c$. -/
theorem sleeper_param_eq {p₁ p₂ : PMF (Fin 2 × Fin 2)}
    (hp : (p₁, p₂) ∈ sleeperStochasticFeasible) :
    ((p₁ (1, 1)).toReal = (p₁ (0, 0)).toReal ∧
      (p₁ (0, 1)).toReal = 1 / 2 - (p₁ (0, 0)).toReal ∧
      (p₁ (1, 0)).toReal = 1 / 2 - (p₁ (0, 0)).toReal ∧
      0 ≤ (p₁ (0, 0)).toReal ∧ (p₁ (0, 0)).toReal ≤ 1 / 2) ∧
    ((p₂ (1, 1)).toReal = (p₂ (0, 0)).toReal ∧
      (p₂ (0, 1)).toReal = 1 / 2 - (p₂ (0, 0)).toReal ∧
      (p₂ (1, 0)).toReal = 1 / 2 - (p₂ (0, 0)).toReal ∧
      0 ≤ (p₂ (0, 0)).toReal ∧ (p₂ (0, 0)).toReal ≤ 1 / 2) := by
  rcases hp with ⟨pA, hpA, h1, h2, hm⟩
  dsimp only at h1 h2
  have hmarg : ∀ p : PMF (Fin 2 × Fin 2), p.map Prod.fst = PMF.uniformFintype (Fin 2) →
      (p (0, 1)).toReal = (p (1, 0)).toReal →
      (p (1, 1)).toReal = (p (0, 0)).toReal ∧ (p (0, 1)).toReal = 1 / 2 - (p (0, 0)).toReal ∧
        (p (1, 0)).toReal = 1 / 2 - (p (0, 0)).toReal ∧
        0 ≤ (p (0, 0)).toReal ∧ (p (0, 0)).toReal ≤ 1 / 2 := by
    intro p hmf hsym
    have hm0 : (p (0, 0)).toReal + (p (0, 1)).toReal = 1 / 2 := by
      rw [← toReal_map_fst_eq_sum 0, hmf, PMF.uniformFintype_apply]; norm_num [Fintype.card_fin]
    have hm1 : (p (1, 0)).toReal + (p (1, 1)).toReal = 1 / 2 := by
      rw [← toReal_map_fst_eq_sum 1, hmf, PMF.uniformFintype_apply]; norm_num [Fintype.card_fin]
    refine ⟨by linarith, by linarith, by linarith, ENNReal.toReal_nonneg,
      by linarith [ENNReal.toReal_nonneg (a := p (0, 1))]⟩
  exact ⟨hmarg p₁ (by rw [← h1, map_fst_sleeperDist1, hm])
      (by rw [← h1, sleeperDist1_symm pA hpA 0 1]),
    hmarg p₂ (by rw [← h2, map_fst_sleeperDist2, hm])
      (by rw [← h2, sleeperDist2_symm pA hpA 0 1])⟩

/-- Simplification of `sleeperScore` to $\lambda_1 + \lambda_2$ on `sleeperStochasticFeasible`. -/
theorem sleeperScore_eq_add_diag {p₁ p₂ : PMF (Fin 2 × Fin 2)}
    (hp : (p₁, p₂) ∈ sleeperStochasticFeasible) :
    sleeperScore p₁ p₂ = (p₁ (0, 0)).toReal + (p₂ (0, 0)).toReal := by
  obtain ⟨⟨h1, _⟩, ⟨h2, _⟩⟩ := sleeper_param_eq hp
  rw [sleeperScore_def, Fin.sum_univ_two, h1, h2]
  ring

private lemma memLp_sleeper_slice {pA : SourceSpace 2 → PMF (Fin 2)}
    (hpA : IsMeasurableSleeperStrategy pA) (a : Fin 2) :
    MemLp (fun α : unitInterval ↦ ∫ β : unitInterval, (pA ![α, β] a).toReal) 2 volume ∧
    MemLp (fun β : unitInterval ↦ ∫ α : unitInterval, (pA ![α, β] a).toReal) 2 volume := by
  have hae_prod :
      AEStronglyMeasurable (fun p : unitInterval × unitInterval ↦ (pA ![p.1, p.2] a).toReal)
        ((volume : Measure unitInterval).prod (volume : Measure unitInterval)) := by
    have heq : (fun p : unitInterval × unitInterval ↦ (pA ![p.1, p.2] a).toReal) =
        (fun x : SourceSpace 2 ↦ (pA x a).toReal) ∘ MeasurableEquiv.finTwoArrow.symm := by
      ext p; exact congrArg (fun y ↦ (pA y a).toReal) (by funext i; fin_cases i <;> rfl)
    rw [heq]
    exact ((hpA a).ennreal_toReal).aestronglyMeasurable.comp_quasiMeasurePreserving
      measurePreserving_finTwoArrow_source.symm.quasiMeasurePreserving
  have hbd : ∀ (f : unitInterval → ℝ), (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ‖∫ x : unitInterval, f x‖ ≤ 1 := by
    intro f hf
    by_cases hi : Integrable f volume
    · calc ‖∫ x : unitInterval, f x‖
          ≤ ∫ x : unitInterval, ‖f x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _ : unitInterval, (1 : ℝ) :=
            integral_mono hi.norm (integrable_const 1) fun x ↦ by
              rw [Real.norm_of_nonneg (hf x).1]; exact (hf x).2
        _ = 1 := by simp
    · rw [integral_undef hi, norm_zero]; norm_num
  have hprob : ∀ α β : unitInterval, 0 ≤ (pA ![α, β] a).toReal ∧ (pA ![α, β] a).toReal ≤ 1 :=
    fun α β ↦ ⟨ENNReal.toReal_nonneg, pmf_toReal_le_one _ _⟩
  exact ⟨MemLp.of_bound hae_prod.integral_prod_right' 1
      (ae_of_all _ fun α ↦ hbd _ fun β ↦ hprob α β),
    MemLp.of_bound hae_prod.prod_swap.integral_prod_right' 1
      (ae_of_all _ fun β ↦ hbd _ fun α ↦ hprob α β)⟩

/-- **Lemma `lem:bound lambdas`**: for any `(p₁, p₂) ∈ sleeperStochasticFeasible`, both
diagonal parameters satisfy $1/4 \le p_1(0, 0)$ and $1/4 \le p_2(0, 0)$. -/
theorem sleeper_lambda_ge_quarter {p₁ p₂ : PMF (Fin 2 × Fin 2)}
    (hp : (p₁, p₂) ∈ sleeperStochasticFeasible) :
    1 / 4 ≤ (p₁ (0, 0)).toReal ∧ 1 / 4 ≤ (p₂ (0, 0)).toReal := by
  obtain ⟨⟨h11_1, h01_1, _⟩, ⟨h11_2, h01_2, _⟩⟩ := sleeper_param_eq hp
  rcases hp with ⟨pA, hpA, h1, h2, _⟩
  dsimp only at h1 h2
  have hcs1 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_sleeper_slice hpA 0).1 (memLp_sleeper_slice hpA 1).1
  have hp1_01 : (∫ α : unitInterval, (∫ β : unitInterval, (pA ![α, β] 0).toReal) *
      (∫ β : unitInterval, (pA ![α, β] 1).toReal)) = (p₁ (0, 1)).toReal :=
    (toReal_sleeperDist1_eq_integral_mul pA hpA (0, 1)).symm.trans
      (congrArg (fun r ↦ (r (0, 1)).toReal) h1)
  have hp1_00 : (∫ α : unitInterval, (∫ β : unitInterval, (pA ![α, β] 0).toReal) ^ 2) =
      (p₁ (0, 0)).toReal := by
    simp_rw [sq]; exact (toReal_sleeperDist1_eq_integral_mul pA hpA (0, 0)).symm.trans
      (congrArg (fun r ↦ (r (0, 0)).toReal) h1)
  have hp1_11 : (∫ α : unitInterval, (∫ β : unitInterval, (pA ![α, β] 1).toReal) ^ 2) =
      (p₁ (1, 1)).toReal := by
    simp_rw [sq]; exact (toReal_sleeperDist1_eq_integral_mul pA hpA (1, 1)).symm.trans
      (congrArg (fun r ↦ (r (1, 1)).toReal) h1)
  rw [hp1_01, hp1_00, hp1_11, h01_1, h11_1] at hcs1
  have hcs2 := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq
    (memLp_sleeper_slice hpA 0).2 (memLp_sleeper_slice hpA 1).2
  have hp2_01 : (∫ β : unitInterval, (∫ α : unitInterval, (pA ![α, β] 0).toReal) *
      (∫ α : unitInterval, (pA ![α, β] 1).toReal)) = (p₂ (0, 1)).toReal :=
    (toReal_sleeperDist2_eq_integral_mul pA hpA (0, 1)).symm.trans
      (congrArg (fun r ↦ (r (0, 1)).toReal) h2)
  have hp2_00 : (∫ β : unitInterval, (∫ α : unitInterval, (pA ![α, β] 0).toReal) ^ 2) =
      (p₂ (0, 0)).toReal := by
    simp_rw [sq]; exact (toReal_sleeperDist2_eq_integral_mul pA hpA (0, 0)).symm.trans
      (congrArg (fun r ↦ (r (0, 0)).toReal) h2)
  have hp2_11 : (∫ β : unitInterval, (∫ α : unitInterval, (pA ![α, β] 1).toReal) ^ 2) =
      (p₂ (1, 1)).toReal := by
    simp_rw [sq]; exact (toReal_sleeperDist2_eq_integral_mul pA hpA (1, 1)).symm.trans
      (congrArg (fun r ↦ (r (1, 1)).toReal) h2)
  rw [hp2_01, hp2_00, hp2_11, h01_2, h11_2] at hcs2
  exact ⟨by nlinarith, by nlinarith⟩

end Parametrization

end Papers.arxiv_2202_04103

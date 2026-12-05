module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkan Andreasson, Markus Kunze, "Static
   Solutions to the Spherically Symmetric Einstein–Vlasov System: A Particle Number–Casimir
   Approach", arXiv:2202.01835, https://arxiv.org/abs/2202.01835, DOI:
   https://doi.org/10.1137/22m1522887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.DirectMethod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2202_01835.PolytropicAnsatz

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.StrictConvex
import TauCeti.MeasureTheory.Function.Lp.UniformConvex

/-!
# Reduced Phase-Fiber Variational Problem and Pointwise Lagrangian Minimization

This module formalizes the reduced phase-fiber cone `\Xi_r \subset L^{1 + 1/\sigma}`, the Casimir
and particle-energy functionals `H` and `F`, existence and uniqueness of the constrained minimizer
`\chi(\cdot, \cdot; r, a)` via Tonelli's direct method in reflexive `L^p` spaces, the phase-fiber
potential `\Psi(\varepsilon, r)` with its integration-by-parts representation, and unconstrained
pointwise Young minimization of the penalized Lagrangian `h = H + \varepsilon F`, following
Håkan Andréasson and Markus Kunze, *Static solutions to the spherically symmetric Einstein-Vlasov
system: a particle-number-Casimir approach* (arXiv:2202.01835).

## Main declarations

- **Phase-fiber carrier and functionals**: `phaseFiberMeasure`, `particleWeight`, `lpExp`, `xiSet`,
  `functionalH`, `functionalF`, `xiConstraintSet`.
- **Constrained variational minimizer**: `existsUnique_isMinOn_xiConstraintSet`, `variationalChi`,
  `variationalChi_mem`, `functionalF_variationalChi`, `isMinOn_variationalChi`,
  `sInf_functionalH_xiConstraintSet`, `eq_variationalChi_of_isMinOn`, `variationalChi_zero`.
- **Phase-fiber potential `\Psi` and Lagrangian minimization**: `polytropicPsi`,
  `polytropicPsi_eq_weighted_phi`, `chiStar`, `chiStarLp`, `lagrangianH`, `infLagrangianH`,
  `neg_polytropicPsi_sub_le_lagrangianH`, `lagrangianH_chiStarLp`, `infLagrangianH_eq`,
  `isMinOn_chiStarLp`.

## Source correspondence

- Section 3 (, , lines 320--359): `polytropicPsi`,
  `integrable_polytropicPsi_integrand`, `polytropicPsi_of_ge`, `integrable_weighted_polytropicPhi`,
  `polytropicPsi_eq_weighted_phi`.
- Section 5 (, lines 1231--1246): `phaseFiberMeasure`, `particleWeight`, `lpExp`,
  `xiSet`, `isClosed_xiSet`, `convex_xiSet`, `functionalH`, `functionalF`,
  `functionalH_eq_integral_of_mem_xiSet`, `ae_polytropicLegendre_eq_of_mem_xiSet`.
- Section 5 (, , , lines 1247--1312):
  `xiConstraintSet`, `xiConstraintSet_nonempty`, `isClosed_xiConstraintSet`,
  `convex_xiConstraintSet`, `strictConvexOn_functionalH`, `continuousOn_functionalH`,
  `isNormCoerciveOn_functionalH`, `existsUnique_isMinOn_xiConstraintSet`, `variationalChi`,
  `variationalChi_mem`, `functionalF_variationalChi`, `isMinOn_variationalChi`,
  `sInf_functionalH_xiConstraintSet`, `eq_variationalChi_of_isMinOn`, `variationalChi_zero`.
- Section 5 (, , , , ,
  lines 1381--1460): `chiStar`, `memLp_chiStar`, `chiStarLp`, `coeFn_chiStarLp`,
  `chiStarLp_mem_xiSet`, `lagrangianH`, `lagrangianH_eq_integral_of_mem_xiSet`,
  `infLagrangianH`, `neg_polytropicPsi_sub_le_lagrangianH`, `lagrangianH_chiStarLp`,
  `lagrangianH_chiStarLp_eq_infLagrangianH`, `infLagrangianH_eq`, `isMinOn_chiStarLp`.

## Formalization Notes

None.
-/

public section

open Bornology Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2202_01835

/-! ### Part 1: Phase-fiber carrier `\Xi_r` and functionals `H`, `F` -/

section CarrierAndFunctionals

/-- Product Lebesgue measure `dw \otimes d\beta|_{[0, \infty)}` on `\mathbb{R}^2`. -/
noncomputable def phaseFiberMeasure : Measure (ℝ × ℝ) :=
  volume.prod (volume.restrict (Set.Ici (0 : ℝ)))
theorem phaseFiberMeasure_def :
    phaseFiberMeasure = volume.prod (volume.restrict (Set.Ici (0 : ℝ))) := (rfl)
/-- `phaseFiberMeasure` is `\sigma`-finite as a product of `\sigma`-finite Lebesgue measures. -/
instance instSigmaFinitePhaseFiberMeasure : SigmaFinite phaseFiberMeasure := by
  rw [phaseFiberMeasure_def]; infer_instance
/-- Almost every point `p = (w, \beta)` under `phaseFiberMeasure` satisfies `0 \le \beta`. -/
theorem ae_snd_nonneg_phaseFiberMeasure : ∀ᵐ p ∂phaseFiberMeasure, 0 ≤ p.2 := by
  rw [phaseFiberMeasure_def]
  exact Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ici)

/-- Relativistic fiber energy weight `\sqrt{1 + w^2 + \beta / r^2}` at `p = (w, \beta)`. -/
noncomputable def particleWeight (r : ℝ) (p : ℝ × ℝ) : ℝ := Real.sqrt (1 + p.1 ^ 2 + p.2 / r ^ 2)
theorem particleWeight_def (r : ℝ) (p : ℝ × ℝ) :
    particleWeight r p = Real.sqrt (1 + p.1 ^ 2 + p.2 / r ^ 2) := (rfl)
/-- The particle energy weight is nonnegative everywhere. -/
theorem particleWeight_nonneg (r : ℝ) (p : ℝ × ℝ) : 0 ≤ particleWeight r p := Real.sqrt_nonneg _
/-- Whenever `0 \le p.2`, the particle energy weight satisfies `1 \le particleWeight r p`. -/
theorem one_le_particleWeight {r : ℝ} {p : ℝ × ℝ} (hp : 0 ≤ p.2) : 1 ≤ particleWeight r p := by
  rw [particleWeight_def]
  exact Real.le_sqrt_of_sq_le (by linarith [sq_nonneg p.1, div_nonneg hp (sq_nonneg r)])
/-- For fixed `r \in \mathbb{R}`, `particleWeight r` is continuous on `\mathbb{R}^2`. -/
theorem continuous_particleWeight (r : ℝ) : Continuous (particleWeight r) := by
  rw [funext (particleWeight_def r)]; fun_prop

/-- Variational Lebesgue exponent `1 + 1 / \sigma \in [0, \infty]` associated to `\sigma`. -/
noncomputable def lpExp (σ : ℝ) : ℝ≥0∞ := ENNReal.ofReal (1 + 1 / σ)
theorem lpExp_def (σ : ℝ) : lpExp σ = ENNReal.ofReal (1 + 1 / σ) := (rfl)
/-- For `\sigma > 0`, the Lebesgue exponent `1 + 1 / \sigma` strictly exceeds `1`. -/
theorem one_lt_lpExp {σ : ℝ} (hσ : 0 < σ) : 1 < lpExp σ := by
  rw [lpExp_def, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 (lt_add_of_pos_right 1 (one_div_pos.2 hσ))
/-- The exponent `lpExp \sigma` is finite for every `\sigma \in \mathbb{R}`. -/
@[simp] theorem lpExp_ne_top (σ : ℝ) : lpExp σ ≠ ⊤ := ENNReal.ofReal_ne_top
/-- For `\sigma > 0`, `lpExp \sigma` is nonzero. -/
theorem lpExp_ne_zero {σ : ℝ} (hσ : 0 < σ) : lpExp σ ≠ 0 :=
  (zero_lt_one.trans (one_lt_lpExp hσ)).ne'
/-- For `\sigma > 0`, `(lpExp \sigma).toReal = 1 + 1 / \sigma`. -/
@[simp, grind =] theorem toReal_lpExp {σ : ℝ} (hσ : 0 < σ) : (lpExp σ).toReal = 1 + 1 / σ := by
  rw [lpExp_def, ENNReal.toReal_ofReal (by positivity)]
private lemma fact_one_le_lpExp {σ : ℝ} (hσ : 0 < σ) : Fact (1 ≤ lpExp σ) := ⟨(one_lt_lpExp hσ).le⟩
private lemma coeFn_linComb_lp {σ : ℝ} (a b : ℝ) (χ₁ χ₂ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    (⇑(a • χ₁ + b • χ₂) : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure] fun p ↦ a * χ₁ p + b * χ₂ p := by
  filter_upwards [Lp.coeFn_add (a • χ₁) (b • χ₂), Lp.coeFn_smul a χ₁, Lp.coeFn_smul b χ₂]
    with p hadd hs₁ hs₂
  rw [hadd, Pi.add_apply, hs₁, hs₂, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Truncated phase-fiber cone `\Xi_r` of a.e. nonnegative `L^{1 + 1/\sigma}` functions vanishing
almost everywhere where `2 \le \sqrt{1 + w^2 + \beta / r^2}`. -/
def xiSet (σ r : ℝ) : Set (Lp ℝ (lpExp σ) phaseFiberMeasure) :=
  {χ : Lp ℝ (lpExp σ) phaseFiberMeasure | (0 ≤ᵐ[phaseFiberMeasure] (χ : ℝ × ℝ → ℝ)) ∧
    (∀ᵐ p ∂phaseFiberMeasure, 2 ≤ particleWeight r p → χ p = 0)}
theorem xiSet_def (σ r : ℝ) :
    xiSet σ r = {χ : Lp ℝ (lpExp σ) phaseFiberMeasure | (0 ≤ᵐ[phaseFiberMeasure] (χ : ℝ × ℝ → ℝ)) ∧
      (∀ᵐ p ∂phaseFiberMeasure, 2 ≤ particleWeight r p → χ p = 0)} := (rfl)
@[simp, grind =] theorem mem_xiSet_iff {σ r : ℝ} {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} :
    χ ∈ xiSet σ r ↔ (0 ≤ᵐ[phaseFiberMeasure] (χ : ℝ × ℝ → ℝ)) ∧
      (∀ᵐ p ∂phaseFiberMeasure, 2 ≤ particleWeight r p → χ p = 0) := Iff.rfl
/-- The zero `L^{1 + 1/\sigma}` class belongs to `\Xi_r` for all `\sigma, r \in \mathbb{R}`. -/
theorem zero_mem_xiSet (σ r : ℝ) : (0 : Lp ℝ (lpExp σ) phaseFiberMeasure) ∈ xiSet σ r := by
  rw [mem_xiSet_iff]; refine ⟨?_, ?_⟩
  · filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure] with p hp
    dsimp only [Pi.zero_apply] at hp ⊢; linarith
  · filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure] with p hp _
    dsimp only [Pi.zero_apply] at hp; exact hp

private lemma measurableSet_particleWeight_lt_two (r : ℝ) :
    MeasurableSet {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} :=
  (measurableSet_Ici.preimage measurable_snd).inter
    (isOpen_lt (continuous_particleWeight r) continuous_const).measurableSet

private lemma particleWeight_lt_two_subset_box {r : ℝ} (hr : 0 < r) :
    {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} ⊆
      Set.Icc (-Real.sqrt 3) (Real.sqrt 3) ×ˢ Set.Icc 0 (3 * r ^ 2) := by
  intro p ⟨hp2, hlt⟩; rw [particleWeight_def, Real.sqrt_lt' two_pos] at hlt
  have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
  have hw2 : p.1 ^ 2 ≤ (Real.sqrt 3) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; linarith [div_nonneg hp2 hr2.le]
  have hw_abs : |p.1| ≤ Real.sqrt 3 :=
    (sq_le_sq.1 hw2).trans_eq (abs_of_nonneg (Real.sqrt_nonneg 3))
  exact ⟨abs_le.1 hw_abs, hp2, ((div_lt_iff₀ hr2).1 (by linarith [sq_nonneg p.1])).le⟩
private lemma box_subset_particleWeight_lt_two {r : ℝ} (hr : 0 < r) :
    Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Ioo 0 (r ^ 2) ⊆
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} := by
  intro p ⟨hw, hb⟩; refine ⟨hb.1.le, ?_⟩; rw [particleWeight_def, Real.sqrt_lt' two_pos]
  linarith [(sq_lt_one_iff_abs_lt_one p.1).2 (abs_lt.2 hw), (div_lt_one (sq_pos_of_pos hr)).2 hb.2]
/-- For `r > 0`, `\{0 \le p.2 \wedge \mathrm{particleWeight}\; r\; p < 2\}` has finite measure. -/
theorem phaseFiberMeasure_particleWeight_lt_two_lt_top {r : ℝ} (hr : 0 < r) :
    phaseFiberMeasure {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} < ⊤ := by
  refine (measure_mono (particleWeight_lt_two_subset_box hr)).trans_lt ?_
  rw [phaseFiberMeasure_def, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top
    ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top)
private lemma phaseFiberMeasure_particleWeight_lt_two_pos {r : ℝ} (hr : 0 < r) :
    0 < phaseFiberMeasure {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} := by
  have hsub : Set.Ioo (0 : ℝ) (r ^ 2) ⊆ Set.Ici 0 := fun _ hx ↦ hx.1.le
  refine lt_of_lt_of_le ?_ (measure_mono (box_subset_particleWeight_lt_two hr))
  rw [phaseFiberMeasure_def, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioo,
    Set.inter_eq_left.2 hsub, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_pos (ENNReal.ofReal_pos.2 (by norm_num)).ne'
    (ENNReal.ofReal_pos.2 (sub_pos.2 (sq_pos_of_pos hr))).ne'

/-- The cone `\Xi_r` is convex for all `\sigma, r \in \mathbb{R}`. -/
theorem convex_xiSet (σ r : ℝ) : Convex ℝ (xiSet σ r) := by
  intro χ₁ hχ₁ χ₂ hχ₂ a b ha hb _; rw [mem_xiSet_iff] at hχ₁ hχ₂ ⊢; refine ⟨?_, ?_⟩
  · filter_upwards [coeFn_linComb_lp a b χ₁ χ₂, hχ₁.1, hχ₂.1] with p hp h₁ h₂
    dsimp only [Pi.zero_apply] at h₁ h₂ ⊢; rw [hp]; positivity
  · filter_upwards [coeFn_linComb_lp a b χ₁ χ₂, hχ₁.2, hχ₂.2] with p hp h₁ h₂ hge
    rw [hp, h₁ hge, h₂ hge, mul_zero, mul_zero, add_zero]

/-- Whenever `1 \le lpExp \sigma`, `\Xi_r` is norm-closed in `L^{1 + 1/\sigma}`. -/
theorem isClosed_xiSet (σ : ℝ) [Fact (1 ≤ lpExp σ)] (r : ℝ) : IsClosed (xiSet σ r) := by
  have heq : xiSet σ r = Set.Ici (0 : Lp ℝ (lpExp σ) phaseFiberMeasure) ∩
      {χ | ∀ᵐ p ∂phaseFiberMeasure, 2 ≤ particleWeight r p → χ p = 0} := by
    ext χ; simp only [mem_inter_iff, mem_Ici, ← Lp.coeFn_nonneg, mem_xiSet_iff, mem_ofPred_eq]
  rw [heq]; refine isClosed_Ici.inter (IsSeqClosed.isClosed fun f f₀ hf h_tendsto ↦ ?_)
  obtain ⟨φ, -, hφ⟩ := (tendstoInMeasure_of_tendsto_Lp h_tendsto).exists_seq_tendsto_ae
  filter_upwards [countable_iInter_mem.2 hf, hφ] with p hp hφp hge
  exact tendsto_nhds_unique hφp
    (tendsto_const_nhds.congr fun n ↦ ((Set.mem_iInter.1 hp (φ n)) hge).symm)

private noncomputable def xiUnitIndicator (σ r : ℝ) (hr : 0 < r) :
    Lp ℝ (lpExp σ) phaseFiberMeasure :=
  indicatorConstLp (lpExp σ) (measurableSet_particleWeight_lt_two r)
    (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne 1
private lemma xiUnitIndicator_mem_xiSet {σ r : ℝ} (hr : 0 < r) :
    xiUnitIndicator σ r hr ∈ xiSet σ r := by
  rw [xiUnitIndicator, mem_xiSet_iff]
  have hcoe := indicatorConstLp_coeFn (p := lpExp σ) (μ := phaseFiberMeasure)
    (hs := measurableSet_particleWeight_lt_two r)
    (hμs := (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne) (c := (1 : ℝ))
  refine ⟨?_, ?_⟩
  · filter_upwards [hcoe] with p hp; dsimp only [Pi.zero_apply]; rw [hp]
    by_cases hpS : p ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ particleWeight r q < 2} <;> simp [hpS]
  · filter_upwards [hcoe] with p hp hge
    rw [hp, Set.indicator_of_notMem]; exact fun hpS ↦ not_lt_of_ge hge hpS.2
private lemma xiUnitIndicator_ne_zero {r : ℝ} (σ : ℝ) (hr : 0 < r) :
    xiUnitIndicator σ r hr ≠ 0 := by
  intro h0
  have hcoe := indicatorConstLp_coeFn (p := lpExp σ) (μ := phaseFiberMeasure)
    (hs := measurableSet_particleWeight_lt_two r)
    (hμs := (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne) (c := (1 : ℝ))
  have hae0 := hcoe.symm.trans (Lp.eq_zero_iff_ae_eq_zero.1 h0)
  have hnull : phaseFiberMeasure {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]; filter_upwards [hae0] with p hp hpS; simp [hpS] at hp
  exact (phaseFiberMeasure_particleWeight_lt_two_pos hr).ne' hnull

/-- For every `\sigma \in \mathbb{R}`, `L^{1 + 1/\sigma}(phaseFiberMeasure)` is nontrivial. -/
theorem nontrivial_lp_phaseFiberMeasure (σ : ℝ) : Nontrivial (Lp ℝ (lpExp σ) phaseFiberMeasure) :=
  ⟨⟨xiUnitIndicator σ 1 zero_lt_one, 0, xiUnitIndicator_ne_zero σ zero_lt_one⟩⟩
/-- Positive nontrivial witness: for `r > 0`, `\Xi_r` contains a nonzero element. -/
theorem exists_ne_zero_mem_xiSet (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ χ : Lp ℝ (lpExp σ) phaseFiberMeasure, χ ≠ 0 ∧ χ ∈ xiSet σ r :=
  ⟨xiUnitIndicator σ r hr, xiUnitIndicator_ne_zero σ hr, xiUnitIndicator_mem_xiSet hr⟩
/-- Negative witness: for `r > 0`, `L^{1 + 1/\sigma}` contains elements outside `\Xi_r`. -/
theorem exists_notMem_xiSet (σ : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ χ : Lp ℝ (lpExp σ) phaseFiberMeasure, χ ∉ xiSet σ r := by
  refine ⟨-xiUnitIndicator σ r hr, fun hmem ↦ xiUnitIndicator_ne_zero σ hr ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  filter_upwards [(xiUnitIndicator_mem_xiSet (σ := σ) hr).1, hmem.1,
    Lp.coeFn_neg (xiUnitIndicator σ r hr)] with p hpos hneg hpneg
  dsimp only [Pi.zero_apply, Pi.neg_apply] at hpos hneg hpneg ⊢; linarith

private lemma ae_eq_indicator_of_mem_xiSet {σ r : ℝ}
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    (χ : ℝ × ℝ → ℝ) =ᵐ[phaseFiberMeasure]
      {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2}.indicator χ := by
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hχ.2] with p hp2 hzero
  by_cases hpS : p ∈ {q : ℝ × ℝ | 0 ≤ q.2 ∧ particleWeight r q < 2}
  · exact (Set.indicator_of_mem hpS χ).symm
  · rw [Set.indicator_of_notMem hpS]; exact hzero (le_of_not_gt fun hlt ↦ hpS ⟨hp2, hlt⟩)

/-- Every `\chi \in \Xi_r` (`\sigma > 0`, `r > 0`) is integrable under `phaseFiberMeasure`. -/
theorem integrable_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    Integrable χ phaseFiberMeasure := by
  have hint_on : IntegrableOn χ {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2} phaseFiberMeasure :=
    (Lp.memLp χ).restrict Set.univ |>.integrableOn_of_subset (one_lt_lpExp hσ).le (subset_univ _)
      (by simpa using (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne)
  exact ((integrable_indicator_iff (measurableSet_particleWeight_lt_two r)).2 hint_on).congr
    (ae_eq_indicator_of_mem_xiSet hχ).symm
/-- For `\sigma > 0`, `r > 0`, and `\chi \in \Xi_r`, `particleWeight r \cdot \chi` is integrable. -/
theorem integrable_particleWeight_mul_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    Integrable (fun p ↦ particleWeight r p * χ p) phaseFiberMeasure := by
  refine ((integrable_of_mem_xiSet hσ hr hχ).norm.const_mul 2).mono'
    ((continuous_particleWeight r).aestronglyMeasurable.mul (Lp.aestronglyMeasurable χ)) ?_
  filter_upwards [hχ.2] with p hzero
  by_cases hlt : particleWeight r p < 2
  · rw [norm_mul, Real.norm_of_nonneg (particleWeight_nonneg r p)]
    exact mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _)
  · rw [hzero (le_of_not_gt hlt), mul_zero, norm_zero]; positivity

/-- For `\sigma > 0` and `\chi \in L^{1 + 1/\sigma}`, `\hat{\Phi}_{\mathbb{R}}(\max(\chi, 0))` is
integrable under `phaseFiberMeasure`. -/
theorem integrable_polytropicLegendreReal_max {σ : ℝ} (hσ : 0 < σ)
    (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    Integrable (fun p ↦ polytropicLegendreReal σ (max (χ p) 0)) phaseFiberMeasure := by
  have hcont : Continuous (fun u : ℝ ↦ polytropicLegendreReal σ (max u 0)) := by
    rw [funext fun u ↦ polytropicLegendreReal_def σ (max u 0)]
    exact continuous_const.mul ((continuous_id.max continuous_const).rpow_const
      fun _ ↦ Or.inr (by positivity))
  have hrpow := (Lp.memLp χ).integrable_norm_rpow (lpExp_ne_zero hσ) (lpExp_ne_top σ)
  refine (hrpow.const_mul (σ / (σ + 1))).mono'
    (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable χ)) (Eventually.of_forall fun p ↦ ?_)
  rw [Real.norm_of_nonneg (polytropicLegendreReal_nonneg hσ (le_max_right _ _)),
    polytropicLegendreReal_def, toReal_lpExp hσ]
  refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _) ?_ (by positivity))
    (by positivity)
  rw [Real.norm_eq_abs]; exact max_le (le_abs_self _) (abs_nonneg _)

/-- For `\sigma > 0`, `r > 0`, and `\chi \in \Xi_r`, the `H`-integrand is integrable. -/
theorem integrable_functionalH_integrand_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r)
    (α : ℝ) {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    Integrable (fun p ↦ polytropicLegendreReal σ (max (χ p) 0) - α * χ p) phaseFiberMeasure :=
  (integrable_polytropicLegendreReal_max hσ χ).sub ((integrable_of_mem_xiSet hσ hr hχ).const_mul α)

/-- Reduced Casimir energy functional `H(\chi) = \int (\hat{\Phi}(\max(\chi, 0)) - \alpha \chi)`. -/
noncomputable def functionalH (σ α : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) : ℝ :=
  ∫ p, (polytropicLegendreReal σ (max (χ p) 0) - α * χ p) ∂phaseFiberMeasure
theorem functionalH_def (σ α : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    functionalH σ α χ =
      ∫ p, (polytropicLegendreReal σ (max (χ p) 0) - α * χ p) ∂phaseFiberMeasure := (rfl)
/-- Reduced energy-density constraint functional
`F(\chi, r, a) = \int \sqrt{1 + w^2 + \beta / r^2}\, \chi - \frac{r^2}{\pi} a`. -/
noncomputable def functionalF (σ r a : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) : ℝ :=
  (∫ p, particleWeight r p * χ p ∂phaseFiberMeasure) - (r ^ 2 / Real.pi) * a
theorem functionalF_def (σ r a : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    functionalF σ r a χ =
      (∫ p, particleWeight r p * χ p ∂phaseFiberMeasure) - (r ^ 2 / Real.pi) * a := (rfl)

@[simp, grind =] theorem functionalH_zero {σ : ℝ} (hσ : 0 < σ) (α : ℝ) :
    functionalH σ α (0 : Lp ℝ (lpExp σ) phaseFiberMeasure) = 0 := by
  rw [functionalH_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure] with p hp
  dsimp only [Pi.zero_apply] at hp ⊢
  rw [hp, max_self, polytropicLegendreReal_zero hσ, mul_zero, sub_zero]
@[simp, grind =] theorem functionalF_zero (σ r a : ℝ) :
    functionalF σ r a (0 : Lp ℝ (lpExp σ) phaseFiberMeasure) = -(r ^ 2 / Real.pi) * a := by
  rw [functionalF_def, integral_eq_zero_of_ae]
  · ring
  · filter_upwards [Lp.coeFn_zero ℝ (lpExp σ) phaseFiberMeasure] with p hp
    dsimp only [Pi.zero_apply] at hp ⊢; rw [hp, mul_zero]

/-- On `\Xi_r`, `H(\chi) = \int (\hat{\Phi}_{\mathbb{R}}(\chi) - \alpha \chi)`. -/
theorem functionalH_eq_integral_of_mem_xiSet {σ r : ℝ} (α : ℝ)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    functionalH σ α χ = ∫ p, (polytropicLegendreReal σ (χ p) - α * χ p) ∂phaseFiberMeasure := by
  rw [functionalH_def]; refine integral_congr_ae ?_
  filter_upwards [hχ.1] with p hp; dsimp only [Pi.zero_apply] at hp; rw [max_eq_left hp]
/-- Almost everywhere on `\Xi_r` (`\sigma > 0`), `\hat{\Phi}(\chi(p)) - \alpha \chi(p)` coincides
with the finite integrand of `functionalH`. -/
theorem ae_polytropicLegendre_eq_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (α : ℝ)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    ∀ᵐ p ∂phaseFiberMeasure, polytropicLegendre σ (χ p) - ((α * χ p : ℝ) : EReal) =
      ((polytropicLegendreReal σ (max (χ p) 0) - α * χ p : ℝ) : EReal) := by
  filter_upwards [hχ.1] with p hp; dsimp only [Pi.zero_apply] at hp
  rw [polytropicLegendre_of_nonneg hσ hp, max_eq_left hp, EReal.coe_sub]
/-- On `\Xi_r` (`\sigma > 0`, `r > 0`),
`H(\chi) = \frac{\sigma}{\sigma + 1} \|\chi\|_{L^{1+1/\sigma}}^{1+1/\sigma} - \alpha \int \chi`. -/
theorem functionalH_eq_norm_rpow_sub_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    functionalH σ α χ = (σ / (σ + 1)) * ‖χ‖ ^ (1 + 1 / σ) - α * ∫ p, χ p ∂phaseFiberMeasure := by
  rw [functionalH_def, integral_sub (integrable_polytropicLegendreReal_max hσ χ)
    ((integrable_of_mem_xiSet hσ hr hχ).const_mul α), integral_const_mul]
  have hnorm_ae : (fun p ↦ polytropicLegendreReal σ (max (χ p) 0)) =ᵐ[phaseFiberMeasure]
      fun p ↦ (σ / (σ + 1)) * ‖χ p‖ ^ (lpExp σ).toReal := by
    filter_upwards [hχ.1] with p hp; dsimp only [Pi.zero_apply] at hp
    rw [max_eq_left hp, polytropicLegendreReal_def, Real.norm_of_nonneg hp, toReal_lpExp hσ]
  rw [integral_congr_ae hnorm_ae, integral_const_mul,
    Lp.integral_norm_rpow_eq_norm_rpow (lpExp_ne_zero hσ) (lpExp_ne_top σ) χ, toReal_lpExp hσ]

end CarrierAndFunctionals

/-! ### Part 2: Constrained minimization on `\Xi_r` -/

section ConstrainedMinimization

/-- Energy-constrained subset `\{\chi \in \Xi_r : F(\chi, r, a) = 0\}`. -/
def xiConstraintSet (σ r a : ℝ) : Set (Lp ℝ (lpExp σ) phaseFiberMeasure) :=
  {χ ∈ xiSet σ r | functionalF σ r a χ = 0}
theorem xiConstraintSet_def (σ r a : ℝ) :
    xiConstraintSet σ r a = {χ ∈ xiSet σ r | functionalF σ r a χ = 0} := (rfl)
@[simp, grind =] theorem mem_xiConstraintSet_iff {σ r a : ℝ}
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} :
    χ ∈ xiConstraintSet σ r a ↔ χ ∈ xiSet σ r ∧ functionalF σ r a χ = 0 := Iff.rfl

/-- For `\sigma > 0`, `r > 0`, and `a \ge 0`, `xiConstraintSet \sigma r a` is nonempty. -/
theorem xiConstraintSet_nonempty {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (ha : 0 ≤ a) :
    (xiConstraintSet σ r a).Nonempty := by
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.2 ∧ particleWeight r p < 2}
  let u : Lp ℝ (lpExp σ) phaseFiberMeasure := xiUnitIndicator σ r hr
  have hu_mem : u ∈ xiSet σ r := xiUnitIndicator_mem_xiSet hr
  have hcoe := indicatorConstLp_coeFn (p := lpExp σ) (μ := phaseFiberMeasure)
    (hs := measurableSet_particleWeight_lt_two r)
    (hμs := (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne) (c := (1 : ℝ))
  have hIu_ge : phaseFiberMeasure.real S ≤ ∫ p, particleWeight r p * u p ∂phaseFiberMeasure := by
    rw [← setIntegral_one_eq_measureReal,
      ← integral_indicator (measurableSet_particleWeight_lt_two r)]
    refine integral_mono_ae ((integrable_indicator_iff (measurableSet_particleWeight_lt_two r)).2
      (integrableOn_const (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne))
      (integrable_particleWeight_mul_of_mem_xiSet hσ hr hu_mem) ?_
    filter_upwards [hcoe] with p hp; dsimp only [u, xiUnitIndicator]; rw [hp]
    by_cases hpS : p ∈ S
    · rw [Set.indicator_of_mem hpS, mul_one]; exact one_le_particleWeight (r := r) hpS.1
    · rw [Set.indicator_of_notMem hpS, mul_zero]
  have hIu_pos : 0 < ∫ p, particleWeight r p * u p ∂phaseFiberMeasure :=
    (ENNReal.toReal_pos (phaseFiberMeasure_particleWeight_lt_two_pos hr).ne'
      (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne).trans_le hIu_ge
  set c : ℝ := ((r ^ 2 / Real.pi) * a) / ∫ p, particleWeight r p * u p ∂phaseFiberMeasure
  have hc_nonneg : 0 ≤ c := div_nonneg (mul_nonneg (by positivity) ha) hIu_pos.le
  refine ⟨c • u, ⟨?_, ?_⟩, ?_⟩
  · filter_upwards [Lp.coeFn_smul c u, hu_mem.1] with p hsmul hp
    dsimp only [Pi.zero_apply, Pi.smul_apply] at hp hsmul ⊢
    rw [hsmul, smul_eq_mul]; exact mul_nonneg hc_nonneg hp
  · filter_upwards [Lp.coeFn_smul c u, hu_mem.2] with p hsmul hp hge
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hp hge, mul_zero]
  · rw [functionalF_def]
    have hsmul_int : (∫ p, particleWeight r p * (c • u) p ∂phaseFiberMeasure) =
        c * ∫ p, particleWeight r p * u p ∂phaseFiberMeasure := by
      rw [← integral_const_mul]; refine integral_congr_ae ((Lp.coeFn_smul c u).mono fun p hs ↦ ?_)
      dsimp only; rw [hs, Pi.smul_apply, smul_eq_mul]; ring
    rw [hsmul_int, div_mul_cancel₀ _ hIu_pos.ne', sub_self]

private lemma continuousOn_mul_integral_xiSet {σ r : ℝ} [Fact (1 ≤ lpExp σ)] (hr : 0 < r)
    {w : ℝ × ℝ → ℝ}
    (hw_int : ∀ {χ}, χ ∈ xiSet σ r → Integrable (fun p ↦ w p * χ p) phaseFiberMeasure)
    {B : ℝ} (hB : 0 ≤ B) (hw_le : ∀ p, 0 ≤ p.2 → particleWeight r p < 2 → ‖w p‖ ≤ B) :
    ContinuousOn (fun χ : Lp ℝ (lpExp σ) phaseFiberMeasure ↦ ∫ p, w p * χ p ∂phaseFiberMeasure)
      (xiSet σ r) := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 ≤ q.2 ∧ particleWeight r q < 2}
  have hfin : IsFiniteMeasure (phaseFiberMeasure.restrict S) :=
    isFiniteMeasure_restrict.2 (phaseFiberMeasure_particleWeight_lt_two_lt_top hr).ne
  set C : ℝ := (phaseFiberMeasure.restrict S Set.univ ^ (1 - 1 / (lpExp σ).toReal)).toReal
  set K : ℝ := B * C
  refine (LipschitzOnWith.of_dist_le_mul (K := Real.toNNReal K) fun χ₁ hχ₁ χ₂ hχ₂ ↦ ?_).continuousOn
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal K (mul_nonneg hB ENNReal.toReal_nonneg),
    ← integral_sub (hw_int hχ₁) (hw_int hχ₂)]
  have hcompl : ∀ᵐ p ∂phaseFiberMeasure, p ∉ S → w p * χ₁ p - w p * χ₂ p = 0 := by
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hχ₁.2, hχ₂.2] with p hp2 h₁ h₂ hpS
    rw [h₁ (le_of_not_gt fun hlt ↦ hpS ⟨hp2, hlt⟩),
      h₂ (le_of_not_gt fun hlt ↦ hpS ⟨hp2, hlt⟩), mul_zero, sub_self]
  let d : Lp ℝ (lpExp σ) phaseFiberMeasure := χ₁ - χ₂
  have hsub_ae : (fun p ↦ B * ‖χ₁ p - χ₂ p‖) =ᵐ[phaseFiberMeasure.restrict S] fun p ↦ B * ‖d p‖ :=
    ae_restrict_of_ae ((Lp.coeFn_sub χ₁ χ₂).symm.mono fun p hp ↦ by
      dsimp only [Pi.sub_apply] at hp ⊢; rw [hp])
  have hdom_int : Integrable (fun p ↦ B * ‖d p‖) (phaseFiberMeasure.restrict S) :=
    (((Lp.memLp d).restrict S).integrable Fact.out).norm.const_mul B
  rw [← setIntegral_eq_integral_of_ae_compl_eq_zero hcompl, ← Real.norm_eq_abs]
  calc ‖∫ p in S, (w p * χ₁ p - w p * χ₂ p) ∂phaseFiberMeasure‖
      ≤ ∫ p in S, ‖w p * χ₁ p - w p * χ₂ p‖ ∂phaseFiberMeasure := norm_integral_le_integral_norm _
    _ ≤ ∫ p, B * ‖d p‖ ∂phaseFiberMeasure.restrict S := by
        refine integral_mono_ae ((hw_int hχ₁).sub (hw_int hχ₂)).norm.integrableOn hdom_int ?_
        filter_upwards [ae_restrict_mem (measurableSet_particleWeight_lt_two r), hsub_ae]
          with p hpS hsubp
        rw [← hsubp, ← mul_sub, norm_mul]
        exact mul_le_mul_of_nonneg_right (hw_le p hpS.1 hpS.2) (norm_nonneg _)
    _ = B * ∫ p, ‖d p‖ ∂phaseFiberMeasure.restrict S := integral_const_mul _ _
    _ ≤ B * (C * (eLpNorm d (lpExp σ) (phaseFiberMeasure.restrict S)).toReal) := by
        gcongr; exact ((Lp.memLp d).restrict S).integral_norm_le_mul_eLpNorm Fact.out
    _ ≤ K * ‖d‖ := by
        rw [← mul_assoc]; gcongr; rw [toReal_eLpNorm]
        exact lpNorm_le_norm_of_ae_eq_of_le Measure.restrict_le_self EventuallyEq.rfl
private lemma continuousOn_integral_xiSet {σ r : ℝ} (hσ : 0 < σ) [Fact (1 ≤ lpExp σ)]
    (hr : 0 < r) :
    ContinuousOn (fun χ : Lp ℝ (lpExp σ) phaseFiberMeasure ↦ ∫ p, χ p ∂phaseFiberMeasure)
      (xiSet σ r) := by
  simpa only [one_mul] using continuousOn_mul_integral_xiSet hr (w := fun _ ↦ (1 : ℝ))
    (fun hχ ↦ by simpa only [one_mul] using integrable_of_mem_xiSet hσ hr hχ)
    zero_le_one (fun _ _ _ ↦ by norm_num)

/-- For `\sigma > 0` and `r > 0`, `functionalF \sigma r a` is continuous on `\Xi_r`. -/
theorem continuousOn_functionalF {σ r : ℝ} (hσ : 0 < σ) [Fact (1 ≤ lpExp σ)] (hr : 0 < r)
    (a : ℝ) : ContinuousOn (functionalF σ r a) (xiSet σ r) :=
  (continuousOn_mul_integral_xiSet hr (integrable_particleWeight_mul_of_mem_xiSet hσ hr)
    zero_le_two fun p _ hlt ↦ by
      rw [Real.norm_of_nonneg (particleWeight_nonneg r p)]; exact hlt.le).sub continuousOn_const
/-- For `\sigma > 0` and `r > 0`, `xiConstraintSet \sigma r a` is norm-closed. -/
theorem isClosed_xiConstraintSet {σ r : ℝ} (hσ : 0 < σ) [Fact (1 ≤ lpExp σ)] (hr : 0 < r)
    (a : ℝ) : IsClosed (xiConstraintSet σ r a) :=
  (continuousOn_functionalF hσ hr a).preimage_isClosed_of_isClosed (isClosed_xiSet σ r)
    isClosed_singleton
/-- For `\sigma > 0` and `r > 0`, `xiConstraintSet \sigma r a` is convex. -/
theorem convex_xiConstraintSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (a : ℝ) :
    Convex ℝ (xiConstraintSet σ r a) := by
  intro χ₁ hχ₁ χ₂ hχ₂ t₁ t₂ ht₁ ht₂ ht; refine ⟨convex_xiSet σ r hχ₁.1 hχ₂.1 ht₁ ht₂ ht, ?_⟩
  have hcomb : (fun p ↦ particleWeight r p * (t₁ • χ₁ + t₂ • χ₂) p) =ᵐ[phaseFiberMeasure]
      fun p ↦ t₁ * (particleWeight r p * χ₁ p) + t₂ * (particleWeight r p * χ₂ p) :=
    (coeFn_linComb_lp t₁ t₂ χ₁ χ₂).mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp]; ring
  rw [functionalF_def, integral_congr_ae hcomb,
    integral_add ((integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ₁.1).const_mul t₁)
      ((integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ₂.1).const_mul t₂),
    integral_const_mul, integral_const_mul, sub_eq_zero.1 hχ₁.2, sub_eq_zero.1 hχ₂.2]
  linear_combination ((r ^ 2 / Real.pi) * a) * ht
/-- For `\sigma > 0` and `r > 0`, `functionalH \sigma \alpha` is continuous on `\Xi_r`. -/
theorem continuousOn_functionalH {σ r : ℝ} (hσ : 0 < σ) [Fact (1 ≤ lpExp σ)] (hr : 0 < r)
    (α : ℝ) : ContinuousOn (functionalH σ α) (xiSet σ r) := by
  have hcont_norm : Continuous (fun χ : Lp ℝ (lpExp σ) phaseFiberMeasure ↦
      (σ / (σ + 1)) * ‖χ‖ ^ (1 + 1 / σ)) :=
    continuous_const.mul (continuous_norm.rpow_const fun _ ↦ Or.inr (by positivity))
  exact (hcont_norm.continuousOn.sub
    (continuousOn_const.mul (continuousOn_integral_xiSet hσ hr))).congr
    fun χ hχ ↦ functionalH_eq_norm_rpow_sub_of_mem_xiSet hσ hr α hχ
/-- For `\sigma > 0` and `r > 0`, `functionalH \sigma \alpha` is strictly convex on `\Xi_r`. -/
theorem strictConvexOn_functionalH {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ) :
    StrictConvexOn ℝ (xiSet σ r) (functionalH σ α) := by
  have : Fact (1 ≤ lpExp σ) := fact_one_le_lpExp hσ
  have : StrictConvexSpace ℝ (Lp ℝ (lpExp σ) phaseFiberMeasure) :=
    MeasureTheory.Lp.strictConvexSpace (one_lt_lpExp hσ) (lpExp_ne_top σ)
  have hrpow := TauCeti.strictConvexOn_norm_rpow (E := Lp ℝ (lpExp σ) phaseFiberMeasure)
    (lt_add_of_pos_right 1 (one_div_pos.2 hσ))
  refine ⟨convex_xiSet σ r, fun χ₁ hχ₁ χ₂ hχ₂ hne t₁ t₂ ht₁ ht₂ ht ↦ ?_⟩
  have hlt := mul_lt_mul_of_pos_left
    (by simpa only [smul_eq_mul] using hrpow.2 (mem_univ χ₁) (mem_univ χ₂) hne ht₁ ht₂ ht)
    (div_pos hσ (by linarith) : 0 < σ / (σ + 1))
  have hint_eq : (∫ p, (t₁ • χ₁ + t₂ • χ₂) p ∂phaseFiberMeasure) =
      t₁ * (∫ p, χ₁ p ∂phaseFiberMeasure) + t₂ * (∫ p, χ₂ p ∂phaseFiberMeasure) := by
    rw [integral_congr_ae (coeFn_linComb_lp t₁ t₂ χ₁ χ₂),
      integral_add ((integrable_of_mem_xiSet hσ hr hχ₁).const_mul t₁)
        ((integrable_of_mem_xiSet hσ hr hχ₂).const_mul t₂), integral_const_mul, integral_const_mul]
  rw [functionalH_eq_norm_rpow_sub_of_mem_xiSet hσ hr α
      (convex_xiSet σ r hχ₁ hχ₂ ht₁.le ht₂.le ht),
    functionalH_eq_norm_rpow_sub_of_mem_xiSet hσ hr α hχ₁,
    functionalH_eq_norm_rpow_sub_of_mem_xiSet hσ hr α hχ₂, hint_eq]
  simp only [smul_eq_mul]; linarith
/-- For `\sigma, r > 0`, `functionalH \sigma \alpha` is norm-coercive on `xiConstraintSet`. -/
theorem isNormCoerciveOn_functionalH {σ r : ℝ} (hσ : 0 < σ) [Fact (1 ≤ lpExp σ)] (hr : 0 < r)
    (α a : ℝ) :
    TauCeti.IsNormCoerciveOn (fun χ ↦ (functionalH σ α χ : EReal)) (xiConstraintSet σ r a) := by
  refine TauCeti.isNormCoerciveOn_of_rpow_norm_le (α := σ / (σ + 1)) (p := 1 + 1 / σ)
    (div_pos hσ (by linarith)) (lt_add_of_pos_right 1 (one_div_pos.2 hσ)).le
    (β := |α| * ((r ^ 2 / Real.pi) * |a|)) fun χ hχ ↦ EReal.coe_le_coe_iff.2 ?_
  rw [functionalH_eq_norm_rpow_sub_of_mem_xiSet hσ hr α hχ.1]
  have hint_nonneg : 0 ≤ ∫ p, χ p ∂phaseFiberMeasure := integral_nonneg_of_ae hχ.1.1
  have hint_le_w : ∫ p, χ p ∂phaseFiberMeasure ≤
      ∫ p, particleWeight r p * χ p ∂phaseFiberMeasure := by
    refine integral_mono_ae (integrable_of_mem_xiSet hσ hr hχ.1)
      (integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ.1) ?_
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hχ.1.1] with p hp2 hpχ
    dsimp only [Pi.zero_apply] at hpχ
    exact le_mul_of_one_le_left hpχ (one_le_particleWeight (r := r) hp2)
  have hint_le_abs : ∫ p, χ p ∂phaseFiberMeasure ≤ (r ^ 2 / Real.pi) * |a| :=
    hint_le_w.trans ((sub_eq_zero.1 hχ.2).trans_le
      (mul_le_mul_of_nonneg_left (le_abs_self a) (by positivity)))
  have habs_prod : α * ∫ p, χ p ∂phaseFiberMeasure ≤ |α| * ((r ^ 2 / Real.pi) * |a|) :=
    (le_abs_self _).trans ((abs_mul _ _).trans_le (by
      rw [abs_of_nonneg hint_nonneg]; exact mul_le_mul_of_nonneg_left hint_le_abs (abs_nonneg α)))
  linarith
/-- Unique existence of the `functionalH` minimizer on `xiConstraintSet` (`\sigma, r > 0`,
`a \ge 0`). -/
theorem existsUnique_isMinOn_xiConstraintSet {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ)
    (ha : 0 ≤ a) :
    ∃! χ ∈ xiConstraintSet σ r a, IsMinOn (functionalH σ α) (xiConstraintSet σ r a) χ := by
  have : Fact (1 ≤ lpExp σ) := fact_one_le_lpExp hσ
  have hsub : xiConstraintSet σ r a ⊆ xiSet σ r := fun _ h ↦ (mem_xiConstraintSet_iff.1 h).1
  exact TauCeti.existsUnique_isMinOn_of_strictConvexOn
    (MeasureTheory.Lp.surjective_inclusionInDoubleDual (𝕜 := ℝ) (E := ℝ)
      (one_lt_lpExp hσ) (lpExp_ne_top σ))
    (xiConstraintSet_nonempty hσ hr ha) (isClosed_xiConstraintSet hσ hr a)
    ((strictConvexOn_functionalH hσ hr α).subset hsub (convex_xiConstraintSet hσ hr a))
    ((continuousOn_functionalH hσ hr α).mono hsub).lowerSemicontinuousOn
    (Or.inr (isNormCoerciveOn_functionalH hσ hr α a))

/-- Unique minimizer `\chi(\cdot, \cdot; r, a) \in \Xi_r` of `H` subject to `F(\chi, r, a) = 0`
for `\sigma > 0`, `r > 0`, and `a \ge 0`, extended by `0` outside that parameter domain. -/
noncomputable def variationalChi (σ α r a : ℝ) : Lp ℝ (lpExp σ) phaseFiberMeasure :=
  if h : 0 < σ ∧ 0 < r ∧ 0 ≤ a then
    (existsUnique_isMinOn_xiConstraintSet h.1 h.2.1 α h.2.2).choose
  else 0
theorem variationalChi_def (σ α r a : ℝ) :
    variationalChi σ α r a = if h : 0 < σ ∧ 0 < r ∧ 0 ≤ a then
      (existsUnique_isMinOn_xiConstraintSet h.1 h.2.1 α h.2.2).choose else 0 := (rfl)
/-- For `\sigma, r > 0` and `a \ge 0`, `variationalChi \sigma \alpha r a \in xiConstraintSet`. -/
theorem variationalChi_mem_xiConstraintSet {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ)
    (ha : 0 ≤ a) : variationalChi σ α r a ∈ xiConstraintSet σ r a := by
  rw [variationalChi_def, dite_eq_left_of_eq_true (eq_true ⟨hσ, hr, ha⟩)]
  exact (existsUnique_isMinOn_xiConstraintSet hσ hr α ha).choose_spec.1.1
/-- For all `\sigma, \alpha, r, a \in \mathbb{R}`, `variationalChi \sigma \alpha r a \in \Xi_r`. -/
theorem variationalChi_mem (σ α r a : ℝ) : variationalChi σ α r a ∈ xiSet σ r := by
  by_cases h : 0 < σ ∧ 0 < r ∧ 0 ≤ a
  · exact (variationalChi_mem_xiConstraintSet h.1 h.2.1 α h.2.2).1
  · rw [variationalChi_def, dite_eq_right_of_eq_false (eq_false h)]; exact zero_mem_xiSet σ r
/-- Constraint equation `F(\chi(\cdot, \cdot; r, a), r, a) = 0` for `\sigma, r > 0`, `a \ge 0`. -/
theorem functionalF_variationalChi {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ) (ha : 0 ≤ a) :
    functionalF σ r a (variationalChi σ α r a) = 0 :=
  (variationalChi_mem_xiConstraintSet hσ hr α ha).2
/-- `variationalChi` minimizes `functionalH` on `xiConstraintSet` for `\sigma, r > 0`, `a \ge 0`. -/
theorem isMinOn_variationalChi {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ) (ha : 0 ≤ a) :
    IsMinOn (functionalH σ α) (xiConstraintSet σ r a) (variationalChi σ α r a) := by
  rw [variationalChi_def, dite_eq_left_of_eq_true (eq_true ⟨hσ, hr, ha⟩)]
  exact (existsUnique_isMinOn_xiConstraintSet hσ hr α ha).choose_spec.1.2
/-- `functionalH \sigma \alpha '' xiConstraintSet \sigma r a` is bounded below. -/
theorem bddBelow_image_functionalH_xiConstraintSet {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ)
    (ha : 0 ≤ a) : BddBelow (functionalH σ α '' xiConstraintSet σ r a) := by
  refine ⟨functionalH σ α (variationalChi σ α r a), ?_⟩
  rintro _ ⟨χ, hχ, rfl⟩; exact isMinOn_iff.1 (isMinOn_variationalChi hσ hr α ha) χ hχ
/-- Infimum attainment `\inf_{\chi \in \Xi_r, F = 0} H(\chi) = H(\chi(\cdot, \cdot; r, a))`. -/
theorem sInf_functionalH_xiConstraintSet {σ r a : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α : ℝ)
    (ha : 0 ≤ a) :
    sInf (functionalH σ α '' xiConstraintSet σ r a) =
      functionalH σ α (variationalChi σ α r a) := by
  refine IsLeast.csInf_eq
    ⟨⟨variationalChi σ α r a, variationalChi_mem_xiConstraintSet hσ hr α ha, rfl⟩, ?_⟩
  rintro _ ⟨χ, hχ, rfl⟩; exact isMinOn_iff.1 (isMinOn_variationalChi hσ hr α ha) χ hχ
/-- Any minimizer of `functionalH` on `xiConstraintSet` (`\sigma, r > 0`, `a \ge 0`) equals
`variationalChi`. -/
theorem eq_variationalChi_of_isMinOn {σ α r a : ℝ} {χ : Lp ℝ (lpExp σ) phaseFiberMeasure}
    (hσ : 0 < σ) (hr : 0 < r) (ha : 0 ≤ a) (hχ : χ ∈ xiConstraintSet σ r a)
    (hmin : IsMinOn (functionalH σ α) (xiConstraintSet σ r a) χ) :
    χ = variationalChi σ α r a := by
  rw [variationalChi_def, dite_eq_left_of_eq_true (eq_true ⟨hσ, hr, ha⟩)]
  exact (existsUnique_isMinOn_xiConstraintSet hσ hr α ha).choose_spec.2 χ ⟨hχ, hmin⟩
/-- At `a = 0`, the variational minimizer vanishes: `variationalChi \sigma \alpha r 0 = 0`. -/
@[simp, grind =] theorem variationalChi_zero (σ α r : ℝ) : variationalChi σ α r 0 = 0 := by
  by_cases h : 0 < σ ∧ 0 < r ∧ 0 ≤ (0 : ℝ)
  · have hmem := variationalChi_mem_xiConstraintSet h.1 h.2.1 α le_rfl
    have hint := integrable_particleWeight_mul_of_mem_xiSet h.1 h.2.1 hmem.1
    have hnonneg : 0 ≤ᵐ[phaseFiberMeasure]
        fun p ↦ particleWeight r p * variationalChi σ α r 0 p := by
      filter_upwards [hmem.1.1] with p hp
      dsimp only [Pi.zero_apply] at hp ⊢; exact mul_nonneg (particleWeight_nonneg r p) hp
    have hint_zero : ∫ p, particleWeight r p * variationalChi σ α r 0 p ∂phaseFiberMeasure = 0 := by
      have hf0 := hmem.2; rw [functionalF_def, mul_zero, sub_zero] at hf0; exact hf0
    have hae_prod := (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).1 hint_zero
    rw [Lp.eq_zero_iff_ae_eq_zero]
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure, hae_prod] with p hp2 hp0
    dsimp only [Pi.zero_apply] at hp0 ⊢
    exact (mul_eq_zero.1 hp0).resolve_left
      (zero_lt_one.trans_le (one_le_particleWeight (r := r) hp2)).ne'
  · rw [variationalChi_def, dite_eq_right_of_eq_false (eq_false h)]

end ConstrainedMinimization

/-! ### Part 3: Phase-fiber potential `\Psi(\varepsilon, r)` and Lagrangian minimization -/

section PolytropicPsiAndLagrangian

private noncomputable def cutoffBox (α ε r : ℝ) : Set (ℝ × ℝ) :=
  Set.Icc (-(α / ε + 1)) (α / ε + 1) ×ˢ Set.Icc 0 ((α / ε + 1) ^ 2 * r ^ 2)
private lemma measurableSet_cutoffBox (α ε r : ℝ) : MeasurableSet (cutoffBox α ε r) :=
  measurableSet_Icc.prod measurableSet_Icc
private lemma phaseFiberMeasure_cutoffBox_lt_top (α ε r : ℝ) :
    phaseFiberMeasure (cutoffBox α ε r) < ⊤ := by
  rw [cutoffBox, phaseFiberMeasure_def, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Icc_lt_top
    ((Measure.restrict_apply_le _ _).trans_lt measure_Icc_lt_top)

private lemma sub_particleWeight_le_zero_of_notMem_cutoffBox {α ε r : ℝ} (hα : 0 < α)
    (hε : 0 < ε) (hr : 0 < r) {p : ℝ × ℝ} (hp2 : 0 ≤ p.2) (hp : p ∉ cutoffBox α ε r) :
    α - ε * particleWeight r p ≤ 0 := by
  set W : ℝ := α / ε + 1; have hW_pos : 0 < W := by positivity
  have hW_le : W ≤ particleWeight r p := by
    by_contra! hlt; rw [particleWeight_def, Real.sqrt_lt' hW_pos] at hlt
    have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
    have hw_sq : p.1 ^ 2 ≤ W ^ 2 := by linarith [div_nonneg hp2 hr2.le]
    have hw_abs : |p.1| ≤ W := (sq_le_sq.1 hw_sq).trans_eq (abs_of_nonneg hW_pos.le)
    exact hp ⟨abs_le.1 hw_abs, hp2, ((div_lt_iff₀ hr2).1 (by linarith [sq_nonneg p.1])).le⟩
  have hα_lt : α < ε * W := by
    have h := mul_lt_mul_of_pos_left (lt_add_one (α / ε)) hε
    rwa [mul_comm, div_mul_cancel₀ α hε.ne'] at h
  linarith [mul_le_mul_of_nonneg_left hW_le hε.le]

private lemma memLp_of_cutoffBox_bound {α ε r : ℝ} (q : ℝ≥0∞) {f : ℝ × ℝ → ℝ}
    (hf_meas : AEStronglyMeasurable f phaseFiberMeasure) {M : ℝ} (hM : 0 ≤ M)
    (hf_zero : ∀ p, 0 ≤ p.2 → p ∉ cutoffBox α ε r → f p = 0)
    (hf_le : ∀ p, p ∈ cutoffBox α ε r → 0 ≤ p.2 → ‖f p‖ ≤ M) :
    MemLp f q phaseFiberMeasure := by
  let g : ℝ × ℝ → ℝ := (cutoffBox α ε r).indicator f
  have hg_ae : g =ᵐ[phaseFiberMeasure] f := by
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2
    by_cases hpK : p ∈ cutoffBox α ε r
    · exact Set.indicator_of_mem hpK f
    · dsimp only [g]; rw [Set.indicator_of_notMem hpK, hf_zero p hp2 hpK]
  have hg_top : MemLp g ⊤ phaseFiberMeasure := by
    refine memLp_top_of_bound (hf_meas.indicator (measurableSet_cutoffBox α ε r)) M ?_
    filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2; dsimp only [g]
    by_cases hpK : p ∈ cutoffBox α ε r
    · rw [Set.indicator_of_mem hpK]; exact hf_le p hpK hp2
    · rw [Set.indicator_of_notMem hpK, norm_zero]; exact hM
  exact (hg_top.mono_exponent_of_measure_support_ne_top (fun p hp ↦ Set.indicator_of_notMem hp f)
    (phaseFiberMeasure_cutoffBox_lt_top α ε r).ne le_top).ae_eq hg_ae

/-- Phase-fiber Casimir potential
`\Psi(\varepsilon, r) = \int \Phi(\alpha - \varepsilon \sqrt{1 + w^2 + \beta / r^2})`. -/
noncomputable def polytropicPsi (σ α ε r : ℝ) : ℝ :=
  ∫ p, polytropicPrimitive σ (α - ε * particleWeight r p) ∂phaseFiberMeasure
theorem polytropicPsi_def (σ α ε r : ℝ) :
    polytropicPsi σ α ε r =
      ∫ p, polytropicPrimitive σ (α - ε * particleWeight r p) ∂phaseFiberMeasure := (rfl)
/-- For `\sigma > -1` and `\alpha, \varepsilon, r > 0`, the `polytropicPsi` integrand is
integrable. -/
theorem integrable_polytropicPsi_integrand {σ α ε r : ℝ} (hσ : -1 < σ) (hα : 0 < α) (hε : 0 < ε)
    (hr : 0 < r) :
    Integrable (fun p ↦ polytropicPrimitive σ (α - ε * particleWeight r p)) phaseFiberMeasure := by
  have hprim_cont : Continuous (polytropicPrimitive σ) := by
    have heq : polytropicPrimitive σ = fun s ↦ (1 / (σ + 1)) * polytropicPhi (σ + 1) s :=
      funext fun s ↦ by rw [polytropicPrimitive_def, polytropicPhi_def]
    rw [heq]; exact continuous_const.mul (continuous_polytropicPhi (by linarith))
  have hmeas : AEStronglyMeasurable
      (fun p ↦ polytropicPrimitive σ (α - ε * particleWeight r p)) phaseFiberMeasure :=
    (hprim_cont.comp
      (continuous_const.sub ((continuous_particleWeight r).const_mul ε))).aestronglyMeasurable
  refine memLp_one_iff_integrable.1 (memLp_of_cutoffBox_bound 1 hmeas
    (polytropicPrimitive_nonneg hσ α) (fun p hp2 hpK ↦ polytropicPrimitive_of_le_zero
      (sub_particleWeight_le_zero_of_notMem_cutoffBox hα hε hr hp2 hpK) hσ) fun p _ _ ↦ ?_)
  rw [Real.norm_of_nonneg (polytropicPrimitive_nonneg hσ _), polytropicPrimitive_def,
    polytropicPrimitive_def]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (le_max_right _ _)
    (max_le_max_right 0 (sub_le_self α (mul_nonneg hε.le (particleWeight_nonneg r p))))
    (by linarith)) (one_div_nonneg.2 (by linarith))
/-- For `\sigma > -1`, `\alpha > 0`, and `\alpha \le \varepsilon`, `polytropicPsi = 0`. -/
theorem polytropicPsi_of_ge {σ α ε : ℝ} (hσ : -1 < σ) (hα : 0 < α) (r : ℝ) (hε : α ≤ ε) :
    polytropicPsi σ α ε r = 0 := by
  rw [polytropicPsi_def]; refine integral_eq_zero_of_ae ?_
  filter_upwards [ae_snd_nonneg_phaseFiberMeasure] with p hp2
  have hε_pos : 0 < ε := lt_of_lt_of_le hα hε
  exact polytropicPrimitive_of_le_zero
    (by linarith [hε, le_mul_of_one_le_right hε_pos.le (one_le_particleWeight (r := r) hp2)]) hσ

/-- For `\sigma > 0` and `\alpha, \varepsilon, r > 0`, the weighted `\phi`-integrand
`(w^2 / particleWeight r p)\, \phi(\alpha - \varepsilon\, particleWeight r p)` is integrable. -/
theorem integrable_weighted_polytropicPhi {σ α ε r : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hε : 0 < ε)
    (hr : 0 < r) :
    Integrable (fun p ↦ (p.1 ^ 2 / particleWeight r p) *
      polytropicPhi σ (α - ε * particleWeight r p)) phaseFiberMeasure := by
  set W : ℝ := α / ε + 1
  have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ (p.1 ^ 2 / particleWeight r p) *
      polytropicPhi σ (α - ε * particleWeight r p)) phaseFiberMeasure :=
    (((measurable_fst.pow_const 2).div (continuous_particleWeight r).measurable).mul
      ((continuous_polytropicPhi hσ).measurable.comp
        (measurable_const.sub
          ((continuous_particleWeight r).measurable.const_mul ε)))).aestronglyMeasurable
  refine memLp_one_iff_integrable.1 (memLp_of_cutoffBox_bound 1 hmeas
    (mul_nonneg (sq_nonneg W) (polytropicPhi_nonneg σ α))
    (fun p hp2 hpK ↦ by
      rw [polytropicPhi_of_le_zero
        (sub_particleWeight_le_zero_of_notMem_cutoffBox hα hε hr hp2 hpK) hσ, mul_zero])
    fun p hpK hp2 ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg (sq_nonneg _) (particleWeight_nonneg r p))
    (polytropicPhi_nonneg _ _))]
  have hw_sq : p.1 ^ 2 ≤ W ^ 2 := sq_le_sq.2 ((abs_le.2 hpK.1).trans (le_abs_self W))
  exact mul_le_mul ((div_le_self (sq_nonneg _) (one_le_particleWeight (r := r) hp2)).trans hw_sq)
    (polytropicPhi_mono hσ.le (sub_le_self α (mul_nonneg hε.le (particleWeight_nonneg r p))))
    (polytropicPhi_nonneg _ _) (sq_nonneg W)

private lemma slice_integral_polytropicPsi {σ α ε r β : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hε : 0 < ε)
    (hβ : 0 ≤ β) :
    (∫ w : ℝ, polytropicPrimitive σ (α - ε * particleWeight r (w, β))) =
      ε * ∫ w : ℝ, (w ^ 2 / particleWeight r (w, β)) *
        polytropicPhi σ (α - ε * particleWeight r (w, β)) := by
  have hσ1 : -1 < σ := by linarith
  set W : ℝ := α / ε + 1; have hW_pos : 0 < W := by positivity
  let ω : ℝ → ℝ := fun w ↦ particleWeight r (w, β)
  let F : ℝ → ℝ := fun w ↦ w * polytropicPrimitive σ (α - ε * ω w)
  let f₁ : ℝ → ℝ := fun w ↦ polytropicPrimitive σ (α - ε * ω w)
  let f₂ : ℝ → ℝ := fun w ↦ (w ^ 2 / ω w) * polytropicPhi σ (α - ε * ω w)
  have hω_ge_one : ∀ w, 1 ≤ ω w := fun w ↦ one_le_particleWeight (r := r) hβ
  have hω_deriv : ∀ w, HasDerivAt ω (w / ω w) w := fun w ↦ by
    have hbase_pos : 0 < 1 + w ^ 2 + β / r ^ 2 :=
      lt_of_lt_of_le zero_lt_one (by linarith [sq_nonneg w, div_nonneg hβ (sq_nonneg r)])
    have hsq := (hasDerivAt_pow 2 w).congr_deriv (by ring : (2 : ℝ) * w ^ (2 - 1) = 2 * w)
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 + β / r ^ 2) (2 * w) w := by
      simpa only [zero_add, add_zero] using (hsq.const_add 1).add_const (β / r ^ 2)
    have hrt : HasDerivAt ω ((2 * w) / (2 * ω w)) w := by
      simpa only [ω, particleWeight_def] using hpoly.sqrt hbase_pos.ne'
    exact hrt.congr_deriv (by field_simp [(zero_lt_one.trans_le (hω_ge_one w)).ne'])
  have hF_deriv : ∀ w, HasDerivAt F (f₁ w - ε * f₂ w) w := fun w ↦ by
    have harg : HasDerivAt (fun x ↦ α - ε * ω x) (-(ε * (w / ω w))) w := by
      simpa only [zero_sub] using (HasDerivAt.const_mul ε (hω_deriv w)).const_sub α
    have hprim := (hasDerivAt_polytropicPrimitive hσ (α - ε * ω w)).comp w harg
    exact (HasDerivAt.mul (hasDerivAt_id' w) hprim).congr_deriv
      (by dsimp only [Function.comp_apply, f₁, f₂]; ring)
  have hvanish : ∀ w, W ≤ |w| → α - ε * ω w ≤ 0 := fun w hw ↦ by
    have hW_ω : W ≤ ω w := by
      dsimp only [ω]; rw [particleWeight_def]; refine Real.le_sqrt_of_sq_le ?_
      have hw2 : W ^ 2 ≤ w ^ 2 := sq_le_sq.2 ((abs_of_nonneg hW_pos.le).symm ▸ hw)
      linarith [div_nonneg hβ (sq_nonneg r)]
    have hα_lt : α < ε * W := by
      have h := mul_lt_mul_of_pos_left (lt_add_one (α / ε)) hε
      rwa [mul_comm, div_mul_cancel₀ α hε.ne'] at h
    linarith [mul_le_mul_of_nonneg_left hW_ω hε.le]
  have hω_cont : Continuous ω :=
    (continuous_particleWeight r).comp (continuous_id.prodMk continuous_const)
  have hf₁_cont : Continuous f₁ :=
    (contDiff_polytropicPrimitive hσ).continuous.comp (continuous_const.sub (hω_cont.const_mul ε))
  have hf₂_cont : Continuous f₂ :=
    ((continuous_pow 2).div hω_cont fun w ↦ (zero_lt_one.trans_le (hω_ge_one w)).ne').mul
      ((continuous_polytropicPhi hσ).comp (continuous_const.sub (hω_cont.const_mul ε)))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := F) (f' := fun w ↦ f₁ w - ε * f₂ w) (a := -W) (b := W) (fun w _ ↦ hF_deriv w)
    ((hf₁_cont.sub (continuous_const.mul hf₂_cont)).intervalIntegrable (-W) W)
  have hFW : F W = 0 := by
    dsimp only [F]
    rw [polytropicPrimitive_of_le_zero (hvanish W (by rw [abs_of_pos hW_pos])) hσ1, mul_zero]
  have hFnegW : F (-W) = 0 := by
    dsimp only [F]; rw [polytropicPrimitive_of_le_zero
      (hvanish (-W) (by rw [abs_neg, abs_of_pos hW_pos])) hσ1, mul_zero]
  rw [hFW, hFnegW, sub_self, intervalIntegral.integral_sub (hf₁_cont.intervalIntegrable _ _)
    ((hf₂_cont.const_mul ε).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
    sub_eq_zero] at hftc
  have h_out : ∀ w, w ∉ Set.Ioc (-W) W → W ≤ |w| := fun w hw ↦ by
    rcases not_and_or.1 hw with hw | hw
    · rw [not_lt] at hw; rw [abs_of_neg (by linarith)]; linarith
    · rw [not_le] at hw; rw [abs_of_pos (lt_trans hW_pos hw)]; exact hw.le
  have hint₁ : ∫ w : ℝ, f₁ w = ∫ w in -W..W, f₁ w := by
    rw [intervalIntegral.integral_of_le (by linarith : -W ≤ W),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    exact fun w hw ↦ polytropicPrimitive_of_le_zero (hvanish w (h_out w hw)) hσ1
  have hint₂ : ∫ w : ℝ, f₂ w = ∫ w in -W..W, f₂ w := by
    rw [intervalIntegral.integral_of_le (by linarith : -W ≤ W),
      setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro w hw; dsimp only [f₂]; rw [polytropicPhi_of_le_zero (hvanish w (h_out w hw)) hσ, mul_zero]
  change ∫ w : ℝ, f₁ w = ε * ∫ w : ℝ, f₂ w; rw [hint₁, hint₂, hftc]
/-- Integration-by-parts representation of `\Psi(\varepsilon, r)` as
`\varepsilon \int (w^2 / particleWeight r p)\, \phi(\alpha - \varepsilon\, particleWeight r p)`
for `\sigma, \alpha, \varepsilon, r > 0`. -/
theorem polytropicPsi_eq_weighted_phi {σ α ε r : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hε : 0 < ε)
    (hr : 0 < r) :
    polytropicPsi σ α ε r = ε * ∫ p, (p.1 ^ 2 / particleWeight r p) *
      polytropicPhi σ (α - ε * particleWeight r p) ∂phaseFiberMeasure := by
  have hσ1 : -1 < σ := by linarith
  have hint₁ := integrable_polytropicPsi_integrand hσ1 hα hε hr
  have hint₂ := integrable_weighted_polytropicPhi hσ hα hε hr
  rw [polytropicPsi_def]; rw [phaseFiberMeasure_def] at hint₁ hint₂ ⊢
  rw [integral_prod_symm _ hint₁, integral_prod_symm _ hint₂, ← integral_const_mul]
  refine integral_congr_ae ?_; filter_upwards [ae_restrict_mem measurableSet_Ici] with β hβ
  exact slice_integral_polytropicPsi hσ hα hε hβ

/-- Pointwise Young minimizer profile
`\chi_\ast(w, \beta) = \phi(\alpha - \varepsilon \sqrt{1 + w^2 + \beta / r^2})`. -/
noncomputable def chiStar (σ α r ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  polytropicPhi σ (α - ε * particleWeight r p)
theorem chiStar_def (σ α r ε : ℝ) (p : ℝ × ℝ) :
    chiStar σ α r ε p = polytropicPhi σ (α - ε * particleWeight r p) := (rfl)
/-- For `\sigma, \alpha, r, \varepsilon > 0`, `chiStar` belongs to `L^{1 + 1/\sigma}`. -/
theorem memLp_chiStar {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r) (hε : 0 < ε) :
    MemLp (chiStar σ α r ε) (lpExp σ) phaseFiberMeasure := by
  have hmeas : AEStronglyMeasurable (chiStar σ α r ε) phaseFiberMeasure := by
    rw [funext (chiStar_def σ α r ε)]
    exact ((continuous_polytropicPhi hσ).comp
      (continuous_const.sub ((continuous_particleWeight r).const_mul ε))).aestronglyMeasurable
  refine memLp_of_cutoffBox_bound (lpExp σ) hmeas (polytropicPhi_nonneg σ α) (fun p hp2 hpK ↦ by
    rw [chiStar_def, polytropicPhi_of_le_zero
      (sub_particleWeight_le_zero_of_notMem_cutoffBox hα hε hr hp2 hpK) hσ]) fun p _ _ ↦ ?_
  rw [chiStar_def, Real.norm_of_nonneg (polytropicPhi_nonneg _ _)]
  exact polytropicPhi_mono hσ.le (sub_le_self α (mul_nonneg hε.le (particleWeight_nonneg r p)))
/-- `L^{1 + 1/\sigma}` element represented by `chiStar \sigma \alpha r \varepsilon` for
`\sigma, \alpha, r, \varepsilon > 0`, extended by `0` outside that parameter domain. -/
noncomputable def chiStarLp (σ α r ε : ℝ) : Lp ℝ (lpExp σ) phaseFiberMeasure :=
  if h : 0 < σ ∧ 0 < α ∧ 0 < r ∧ 0 < ε then
    (memLp_chiStar h.1 h.2.1 h.2.2.1 h.2.2.2).toLp (chiStar σ α r ε) else 0
theorem chiStarLp_def (σ α r ε : ℝ) :
    chiStarLp σ α r ε = if h : 0 < σ ∧ 0 < α ∧ 0 < r ∧ 0 < ε then
      (memLp_chiStar h.1 h.2.1 h.2.2.1 h.2.2.2).toLp (chiStar σ α r ε) else 0 := (rfl)
/-- For `\sigma, \alpha, r, \varepsilon > 0`, `chiStarLp` agrees a.e. with `chiStar`. -/
theorem coeFn_chiStarLp {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r) (hε : 0 < ε) :
    chiStarLp σ α r ε =ᵐ[phaseFiberMeasure] chiStar σ α r ε := by
  rw [chiStarLp_def, dite_eq_left_of_eq_true (eq_true ⟨hσ, hα, hr, hε⟩)]; exact MemLp.coeFn_toLp _
/-- For `\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`,
`chiStarLp \sigma \alpha r \varepsilon` lies in `\Xi_r`. -/
theorem chiStarLp_mem_xiSet {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (hε : α / Real.sqrt 2 ≤ ε) : chiStarLp σ α r ε ∈ xiSet σ r := by
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 two_pos
  have hsqrt2_lt : Real.sqrt 2 < 2 := (Real.sqrt_lt' two_pos).2 (by norm_num)
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα hsqrt2_pos) hε
  rw [mem_xiSet_iff]; refine ⟨?_, ?_⟩
  · filter_upwards [coeFn_chiStarLp hσ hα hr hε_pos] with p hp
    dsimp only [Pi.zero_apply]; rw [hp, chiStar_def]; exact polytropicPhi_nonneg _ _
  · filter_upwards [coeFn_chiStarLp hσ hα hr hε_pos] with p hp hge
    rw [hp, chiStar_def]
    have hα_lt : α < (α / Real.sqrt 2) * 2 := by
      rw [div_mul_eq_mul_div, lt_div_iff₀ hsqrt2_pos]; nlinarith
    have hprod : (α / Real.sqrt 2) * 2 ≤ ε * particleWeight r p :=
      mul_le_mul hε hge zero_le_two hε_pos.le
    exact polytropicPhi_of_le_zero (by linarith) hσ

/-- Penalized Lagrangian `h(\chi, r, a, \varepsilon) = H(\chi) + \varepsilon F(\chi, r, a)`. -/
noncomputable def lagrangianH (σ α r a ε : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) : ℝ :=
  functionalH σ α χ + ε * functionalF σ r a χ
theorem lagrangianH_def (σ α r a ε : ℝ) (χ : Lp ℝ (lpExp σ) phaseFiberMeasure) :
    lagrangianH σ α r a ε χ = functionalH σ α χ + ε * functionalF σ r a χ := (rfl)
/-- Infimum Lagrangian `\tilde{h}(r, a, \varepsilon) = \inf_{\chi \in \Xi_r} h(\chi)`. -/
noncomputable def infLagrangianH (σ α r a ε : ℝ) : ℝ := sInf (lagrangianH σ α r a ε '' xiSet σ r)
theorem infLagrangianH_def (σ α r a ε : ℝ) :
    infLagrangianH σ α r a ε = sInf (lagrangianH σ α r a ε '' xiSet σ r) := (rfl)
/-- Integral formula for `lagrangianH` on `\Xi_r` (`\sigma > 0`, `r > 0`). -/
theorem lagrangianH_eq_integral_of_mem_xiSet {σ r : ℝ} (hσ : 0 < σ) (hr : 0 < r) (α a ε : ℝ)
    {χ : Lp ℝ (lpExp σ) phaseFiberMeasure} (hχ : χ ∈ xiSet σ r) :
    lagrangianH σ α r a ε χ =
      (∫ p, (polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
        ∂phaseFiberMeasure) - ε * (r ^ 2 / Real.pi) * a := by
  have hintH := integrable_functionalH_integrand_of_mem_xiSet hσ hr α hχ
  have hintF := (integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ).const_mul ε
  rw [lagrangianH_def, functionalH_def, functionalF_def]
  have hadd : (∫ p, (polytropicLegendreReal σ (max (χ p) 0) - α * χ p) ∂phaseFiberMeasure) +
      ε * (∫ p, particleWeight r p * χ p ∂phaseFiberMeasure) =
      ∫ p, (polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
        ∂phaseFiberMeasure := by
    rw [← integral_const_mul, ← integral_add hintH hintF]; refine integral_congr_ae ?_
    filter_upwards [hχ.1] with p hp; dsimp only [Pi.zero_apply] at hp; rw [max_eq_left hp]; ring
  linarith
/-- Young lower bound `-\Psi(\varepsilon, r) - \varepsilon \frac{r^2}{\pi} a \le h(\chi)` on
`\Xi_r` (`\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`). -/
theorem neg_polytropicPsi_sub_le_lagrangianH {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (a : ℝ) (hε : α / Real.sqrt 2 ≤ ε) {χ : Lp ℝ (lpExp σ) phaseFiberMeasure}
    (hχ : χ ∈ xiSet σ r) :
    -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a ≤ lagrangianH σ α r a ε χ := by
  have hσ1 : -1 < σ := by linarith
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hε
  rw [lagrangianH_eq_integral_of_mem_xiSet hσ hr α a ε hχ, polytropicPsi_def, ← integral_neg]
  have hint_rhs : Integrable
      (fun p ↦ polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
      phaseFiberMeasure :=
    ((integrable_functionalH_integrand_of_mem_xiSet hσ hr α hχ).add
      ((integrable_particleWeight_mul_of_mem_xiSet hσ hr hχ).const_mul ε)).congr (hχ.1.mono
      fun p hp ↦ by dsimp only [Pi.zero_apply, Pi.add_apply] at hp ⊢; rw [max_eq_left hp]; ring)
  have hle_int : (∫ p, -polytropicPrimitive σ (α - ε * particleWeight r p) ∂phaseFiberMeasure) ≤
      ∫ p, (polytropicLegendreReal σ (χ p) - (α - ε * particleWeight r p) * χ p)
        ∂phaseFiberMeasure :=
    integral_mono_ae (integrable_polytropicPsi_integrand hσ1 hα hε_pos hr).neg hint_rhs
      (hχ.1.mono fun p hp ↦ neg_polytropicPrimitive_le_polytropicLegendreReal_sub hσ hp _)
  linarith
/-- Identity `h(\chi_\ast, r, a, \varepsilon) = -\Psi(\varepsilon, r) - \varepsilon (r^2 / \pi) a`
for `\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`. -/
theorem lagrangianH_chiStarLp {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r) (a : ℝ)
    (hε : α / Real.sqrt 2 ≤ ε) :
    lagrangianH σ α r a ε (chiStarLp σ α r ε) =
      -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a := by
  have hε_pos : 0 < ε := lt_of_lt_of_le (div_pos hα (Real.sqrt_pos.2 two_pos)) hε
  rw [lagrangianH_eq_integral_of_mem_xiSet hσ hr α a ε (chiStarLp_mem_xiSet hσ hα hr hε),
    polytropicPsi_def, ← integral_neg]
  congr 1; refine integral_congr_ae ((coeFn_chiStarLp hσ hα hr hε_pos).mono fun p hp ↦ ?_)
  dsimp only; rw [hp, chiStar_def, polytropicLegendreReal_polytropicPhi_sub hσ]
/-- `chiStarLp \sigma \alpha r \varepsilon` minimizes `lagrangianH \sigma \alpha r a \varepsilon`
over `\Xi_r` for `\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`. -/
theorem isMinOn_chiStarLp {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r) (a : ℝ)
    (hε : α / Real.sqrt 2 ≤ ε) :
    IsMinOn (lagrangianH σ α r a ε) (xiSet σ r) (chiStarLp σ α r ε) := by
  rw [isMinOn_iff, lagrangianH_chiStarLp hσ hα hr a hε]
  exact fun _ hχ ↦ neg_polytropicPsi_sub_le_lagrangianH hσ hα hr a hε hχ
/-- `lagrangianH \sigma \alpha r a \varepsilon '' xiSet \sigma r` is bounded below. -/
theorem bddBelow_image_lagrangianH_xiSet {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r)
    (a : ℝ) (hε : α / Real.sqrt 2 ≤ ε) : BddBelow (lagrangianH σ α r a ε '' xiSet σ r) := by
  refine ⟨-polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a, ?_⟩
  rintro _ ⟨_, hχ, rfl⟩; exact neg_polytropicPsi_sub_le_lagrangianH hσ hα hr a hε hχ
/-- Infimum `\tilde{h}(r, a, \varepsilon) = -\Psi(\varepsilon, r) - \varepsilon \frac{r^2}{\pi} a`
for `\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`. -/
theorem infLagrangianH_eq {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hr : 0 < r) (a : ℝ)
    (hε : α / Real.sqrt 2 ≤ ε) :
    infLagrangianH σ α r a ε = -polytropicPsi σ α ε r - ε * (r ^ 2 / Real.pi) * a := by
  rw [infLagrangianH_def]
  refine IsLeast.csInf_eq
    ⟨⟨chiStarLp σ α r ε, chiStarLp_mem_xiSet hσ hα hr hε, lagrangianH_chiStarLp hσ hα hr a hε⟩, ?_⟩
  rintro _ ⟨_, hχ, rfl⟩; exact neg_polytropicPsi_sub_le_lagrangianH hσ hα hr a hε hχ
/-- Attainment identity `h(\chi_\ast, r, a, \varepsilon) = \tilde{h}(r, a, \varepsilon)` for
`\sigma, \alpha, r > 0` and `\alpha / \sqrt{2} \le \varepsilon`. -/
theorem lagrangianH_chiStarLp_eq_infLagrangianH {σ α r ε : ℝ} (hσ : 0 < σ) (hα : 0 < α)
    (hr : 0 < r) (a : ℝ) (hε : α / Real.sqrt 2 ≤ ε) :
    lagrangianH σ α r a ε (chiStarLp σ α r ε) = infLagrangianH σ α r a ε :=
  (lagrangianH_chiStarLp hσ hα hr a hε).trans (infLagrangianH_eq hσ hα hr a hε).symm
end PolytropicPsiAndLagrangian

end Papers.arxiv_2202_01835

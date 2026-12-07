module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea M. Tonello, Nunzio A. Letizia,
   "MIND: Maximum Mutual Information Based Neural Decoder", arXiv:2205.07061 (v2),
   https://arxiv.org/abs/2205.07061. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2205_07061.Discriminator

/-!
# Continuous-Output BPSK-AWGN Witness for the Unsupervised MIND Discriminator

Continuous-output non-vacuity witness instantiating the unsupervised MIND discriminator framework
from Section 3 of Andrea M. Tonello and Nunzio A. Letizia, *MIND: Maximum
Mutual Information Based Neural Decoder* (`arXiv:2205.07061v2`), for equiprobable BPSK
transmission over a real additive white Gaussian noise (AWGN) channel under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2205_07061.bpskSymbol`, `Papers.arxiv_2205_07061.bpskUniformDensity`,
  `Papers.arxiv_2205_07061.bpskAwgnJointDensity`,
  `Papers.arxiv_2205_07061.bpskAwgnOutputDensity`.
* `Papers.arxiv_2205_07061.bpskUniformMeasure`, `Papers.arxiv_2205_07061.bpskAwgnOutputMeasure`,
  `Papers.arxiv_2205_07061.bpskAwgnJointMeasure`,
  `Papers.arxiv_2205_07061.bpskAwgnJointMeasure_snd_eq`.
* `Papers.arxiv_2205_07061.bpskAwgn_mindValueFunction_le_optimal`,
  `Papers.arxiv_2205_07061.bpskAwgn_mindValueFunction_eq_optimal_iff`,
  `Papers.arxiv_2205_07061.bpskAwgn_optimalDiscriminator_true`,
  `Papers.arxiv_2205_07061.bpskAwgn_optimalDiscriminator_false`,
  `Papers.arxiv_2205_07061.bpskAwgn_densityRatio_true`,
  `Papers.arxiv_2205_07061.bpskAwgn_witness_exists`,
  `Papers.arxiv_2205_07061.bpskAwgn_strict_suboptimal_half`.

## Source correspondence

* `MIND.tex` (`arXiv:2205.07061v2`), Section 3:
  continuous-output instantiation of Lemma 1 and Eqs. (9) and
  `\eqref{eq:i-DMIE}` for equiprobable BPSK over real AWGN.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2205_07061

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal

section BpskAwgnWitness

/-- Binary phase-shift keying (BPSK) constellation map sending `false ↦ -1` and `true ↦ 1`. -/
def bpskSymbol (x : Bool) : ℝ :=
  if x then 1 else -1

/-- Definitional unfolding of `bpskSymbol`. -/
theorem bpskSymbol_def (x : Bool) :
    bpskSymbol x = if x then 1 else -1 := rfl

/-- Evaluation of `bpskSymbol` on `true`. -/
@[simp, grind =]
theorem bpskSymbol_true : bpskSymbol true = 1 := rfl

/-- Evaluation of `bpskSymbol` on `false`. -/
@[simp, grind =]
theorem bpskSymbol_false : bpskSymbol false = -1 := rfl

/-- Uniform prior density $p_U(x) = 1/2$ on `Bool` with respect to counting measure. -/
noncomputable def bpskUniformDensity : Bool → ℝ := fun _ ↦ (2 : ℝ)⁻¹

/-- Function-level definitional formula for `bpskUniformDensity`. -/
theorem bpskUniformDensity_def :
    bpskUniformDensity = fun _ : Bool ↦ (2 : ℝ)⁻¹ := rfl

/-- Pointwise evaluation formula for `bpskUniformDensity`. -/
@[simp, grind =]
theorem bpskUniformDensity_apply (x : Bool) :
    bpskUniformDensity x = (2 : ℝ)⁻¹ := rfl

/-- Joint input-output density
$p_{XY}(x, y) = \frac{1}{2} \mathcal{N}(y; \mathrm{bpskSymbol}(x), v)$ for equiprobable BPSK
transmission over an AWGN channel with noise variance `v`. -/
noncomputable def bpskAwgnJointDensity (v : ℝ≥0) (z : Bool × ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (bpskSymbol z.1) v z.2

/-- Function-level definitional formula for `bpskAwgnJointDensity`. -/
theorem bpskAwgnJointDensity_def (v : ℝ≥0) :
    bpskAwgnJointDensity v =
      fun z : Bool × ℝ ↦ (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (bpskSymbol z.1) v z.2 :=
  rfl

/-- Pointwise evaluation formula for `bpskAwgnJointDensity`. -/
@[simp, grind =]
theorem bpskAwgnJointDensity_apply (v : ℝ≥0) (z : Bool × ℝ) :
    bpskAwgnJointDensity v z =
      (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (bpskSymbol z.1) v z.2 :=
  rfl

/-- Marginal channel output density $p_Y(y) = \frac{1}{2} \mathcal{N}(y; 1, v) +
\frac{1}{2} \mathcal{N}(y; -1, v)$ for equiprobable BPSK over an AWGN channel with noise
variance `v`. -/
noncomputable def bpskAwgnOutputDensity (v : ℝ≥0) (y : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal 1 v y +
    (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (-1) v y

/-- Function-level definitional formula for `bpskAwgnOutputDensity`. -/
theorem bpskAwgnOutputDensity_def (v : ℝ≥0) :
    bpskAwgnOutputDensity v = fun y : ℝ ↦
      (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal 1 v y +
        (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (-1) v y :=
  rfl

/-- Pointwise evaluation formula for `bpskAwgnOutputDensity`. -/
@[simp, grind =]
theorem bpskAwgnOutputDensity_apply (v : ℝ≥0) (y : ℝ) :
    bpskAwgnOutputDensity v y =
      (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal 1 v y +
        (2 : ℝ)⁻¹ * ProbabilityTheory.gaussianPDFReal (-1) v y :=
  rfl

/-- Uniform prior probability measure on `Bool` with density `bpskUniformDensity` against
counting measure. -/
noncomputable def bpskUniformMeasure : Measure Bool :=
  Measure.count.withDensity (fun x ↦ ENNReal.ofReal (bpskUniformDensity x))

/-- Definitional unfolding of `bpskUniformMeasure`. -/
theorem bpskUniformMeasure_def :
    bpskUniformMeasure =
      Measure.count.withDensity (fun x ↦ ENNReal.ofReal (bpskUniformDensity x)) :=
  rfl

/-- Marginal channel output probability measure on `ℝ` for equiprobable BPSK over AWGN. -/
noncomputable def bpskAwgnOutputMeasure (v : ℝ≥0) : Measure ℝ :=
  volume.withDensity (fun y ↦ ENNReal.ofReal (bpskAwgnOutputDensity v y))

/-- Definitional unfolding of `bpskAwgnOutputMeasure`. -/
theorem bpskAwgnOutputMeasure_def (v : ℝ≥0) :
    bpskAwgnOutputMeasure v =
      volume.withDensity (fun y ↦ ENNReal.ofReal (bpskAwgnOutputDensity v y)) :=
  rfl

/-- Joint input-output probability measure on `Bool × ℝ` for equiprobable BPSK over AWGN. -/
noncomputable def bpskAwgnJointMeasure (v : ℝ≥0) : Measure (Bool × ℝ) :=
  (Measure.count.prod volume).withDensity
    (fun z ↦ ENNReal.ofReal (bpskAwgnJointDensity v z))

/-- Definitional unfolding of `bpskAwgnJointMeasure`. -/
theorem bpskAwgnJointMeasure_def (v : ℝ≥0) :
    bpskAwgnJointMeasure v =
      (Measure.count.prod volume).withDensity
        (fun z ↦ ENNReal.ofReal (bpskAwgnJointDensity v z)) :=
  rfl

private lemma measurable_bpskAwgnJointDensity (v : ℝ≥0) :
    Measurable (bpskAwgnJointDensity v) := by
  have hsym : Measurable bpskSymbol := measurable_of_countable bpskSymbol
  have harg : Measurable (fun z : Bool × ℝ ↦ (bpskSymbol z.1, (v, z.2))) :=
    (hsym.comp measurable_fst).prodMk (measurable_const.prodMk measurable_snd)
  exact (measurable_uncurry_gaussianPDFReal.comp harg).const_mul _

private lemma measurable_bpskAwgnOutputDensity (v : ℝ≥0) :
    Measurable (bpskAwgnOutputDensity v) :=
  ((measurable_gaussianPDFReal 1 v).const_mul _).add
    ((measurable_gaussianPDFReal (-1) v).const_mul _)

/-- `bpskUniformMeasure` is a probability measure on `Bool`. -/
instance instIsProbabilityMeasureBpskUniformMeasure :
    IsProbabilityMeasure bpskUniformMeasure where
  measure_univ := by
    rw [bpskUniformMeasure_def, withDensity_apply _ MeasurableSet.univ,
      Measure.restrict_univ, lintegral_count, tsum_fintype, Fintype.sum_bool]
    simp only [bpskUniformDensity_apply]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- For nonzero noise variance `v ≠ 0`, `bpskAwgnOutputMeasure v` is a probability measure
on `ℝ`. -/
theorem isProbabilityMeasure_bpskAwgnOutputMeasure {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (bpskAwgnOutputMeasure v) where
  measure_univ := by
    rw [bpskAwgnOutputMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hsplit : (fun y : ℝ ↦ ENNReal.ofReal (bpskAwgnOutputDensity v y)) =
        fun y : ℝ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹) * gaussianPDF 1 v y +
          ENNReal.ofReal ((2 : ℝ)⁻¹) * gaussianPDF (-1) v y := by
      ext y
      rw [bpskAwgnOutputDensity_apply, ENNReal.ofReal_add
        (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 1 v y))
        (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg (-1) v y)),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
        gaussianPDF_def, gaussianPDF_def]
    rw [hsplit, lintegral_add_left ((measurable_gaussianPDF 1 v).const_mul _),
      lintegral_const_mul _ (measurable_gaussianPDF 1 v),
      lintegral_const_mul _ (measurable_gaussianPDF (-1) v),
      lintegral_gaussianPDF_eq_one 1 hv, lintegral_gaussianPDF_eq_one (-1) hv]
    simp only [mul_one]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- For nonzero noise variance `v ≠ 0`, `bpskAwgnJointMeasure v` is a probability measure on
`Bool × ℝ`. -/
theorem isProbabilityMeasure_bpskAwgnJointMeasure {v : ℝ≥0} (hv : v ≠ 0) :
    IsProbabilityMeasure (bpskAwgnJointMeasure v) where
  measure_univ := by
    rw [bpskAwgnJointMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hmeas : Measurable (fun z : Bool × ℝ ↦ ENNReal.ofReal (bpskAwgnJointDensity v z)) :=
      (measurable_bpskAwgnJointDensity v).ennreal_ofReal
    rw [lintegral_prod _ hmeas.aemeasurable]
    have hinner : ∀ x : Bool,
        ∫⁻ y : ℝ, ENNReal.ofReal (bpskAwgnJointDensity v (x, y)) ∂volume =
          ENNReal.ofReal ((2 : ℝ)⁻¹) := by
      intro x
      have heq : (fun y : ℝ ↦ ENNReal.ofReal (bpskAwgnJointDensity v (x, y))) =
          fun y : ℝ ↦ ENNReal.ofReal ((2 : ℝ)⁻¹) * gaussianPDF (bpskSymbol x) v y := by
        ext y
        rw [bpskAwgnJointDensity_apply, ENNReal.ofReal_mul (by norm_num), gaussianPDF_def]
      rw [heq, lintegral_const_mul _ (measurable_gaussianPDF (bpskSymbol x) v),
        lintegral_gaussianPDF_eq_one (bpskSymbol x) hv, mul_one]
    simp_rw [hinner]
    rw [lintegral_count, tsum_fintype, Fintype.sum_bool,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

/-- The second marginal of `bpskAwgnJointMeasure v` equals `bpskAwgnOutputMeasure v`. -/
theorem bpskAwgnJointMeasure_snd_eq (v : ℝ≥0) :
    (bpskAwgnJointMeasure v).snd = bpskAwgnOutputMeasure v := by
  ext s hs
  rw [Measure.snd_apply hs, bpskAwgnJointMeasure_def, withDensity_apply _ (measurable_snd hs),
    bpskAwgnOutputMeasure_def, withDensity_apply _ hs]
  have hmeas : Measurable (fun z : Bool × ℝ ↦
      (Prod.snd ⁻¹' s).indicator (fun w ↦ ENNReal.ofReal (bpskAwgnJointDensity v w)) z) :=
    (measurable_bpskAwgnJointDensity v).ennreal_ofReal.indicator (measurable_snd hs)
  rw [← lintegral_indicator (measurable_snd hs), lintegral_prod _ hmeas.aemeasurable]
  have hinner : ∀ x : Bool,
      ∫⁻ y : ℝ, (Prod.snd ⁻¹' s).indicator
        (fun w ↦ ENNReal.ofReal (bpskAwgnJointDensity v w)) (x, y) ∂volume =
      ∫⁻ y in s, ENNReal.ofReal (bpskAwgnJointDensity v (x, y)) ∂volume := by
    intro x
    rw [← lintegral_indicator hs]
    refine lintegral_congr (fun y ↦ ?_)
    by_cases hy : y ∈ s <;> simp [hy]
  simp_rw [hinner]
  have hm1 : Measurable (fun y : ℝ ↦ ENNReal.ofReal (bpskAwgnJointDensity v (true, y))) :=
    ((measurable_bpskAwgnJointDensity v).comp (measurable_prodMk_left (x := true))).ennreal_ofReal
  rw [lintegral_count, tsum_fintype, Fintype.sum_bool, ← lintegral_add_left hm1]
  refine setLIntegral_congr_fun hs (fun y _ ↦ ?_)
  rw [bpskAwgnOutputDensity_apply, bpskAwgnJointDensity_apply, bpskAwgnJointDensity_apply,
    bpskSymbol_true, bpskSymbol_false, ENNReal.ofReal_add
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 1 v y))
      (mul_nonneg (by norm_num) (gaussianPDFReal_nonneg (-1) v y))]

/-- Global optimality of `optimalUnsupervisedDiscriminator` on the continuous-output BPSK over
AWGN channel for every nonzero noise variance `v ≠ 0`. -/
theorem bpskAwgn_mindValueFunction_le_optimal {v : ℝ≥0} (hv : v ≠ 0)
    {D : Bool × ℝ → ℝ}
    (hD_Ioo : ∀ z : Bool × ℝ, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : Bool × ℝ ↦ (2 : ℝ) * Real.log (D z))
      (bpskUniformMeasure.prod (bpskAwgnOutputMeasure v)))
    (hint2 : Integrable (fun z : Bool × ℝ ↦ Real.log (1 - D z))
      (bpskAwgnJointMeasure v)) :
    mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v) D ≤
      mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v)
        (optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v) (bpskAwgnJointDensity v)) := by
  have hprobY : IsProbabilityMeasure (bpskAwgnOutputMeasure v) :=
    isProbabilityMeasure_bpskAwgnOutputMeasure hv
  have hprobXY : IsProbabilityMeasure (bpskAwgnJointMeasure v) :=
    isProbabilityMeasure_bpskAwgnJointMeasure hv
  exact mindValueFunction_le_optimal (Tx := Set.univ) (Ty := Set.univ) (by norm_num)
    measurable_const (fun _ _ ↦ rfl) (fun _ hx ↦ False.elim (hx trivial)) bpskUniformMeasure_def
    (measurable_bpskAwgnOutputDensity v)
    (fun y _ ↦ add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos 1 v y hv))
      (mul_pos (by norm_num) (gaussianPDFReal_pos (-1) v y hv)))
    (fun _ hy ↦ False.elim (hy trivial)) (bpskAwgnOutputMeasure_def v)
    (measurable_bpskAwgnJointDensity v)
    (fun z ↦ mul_nonneg (by norm_num) (gaussianPDFReal_nonneg (bpskSymbol z.1) v z.2))
    (fun _ hz ↦ False.elim (hz ⟨trivial, trivial⟩)) (bpskAwgnJointMeasure_def v)
    (fun z _ ↦ hD_Ioo z) hint1 hint2

/-- Almost-everywhere uniqueness of the optimal discriminator on `Bool × ℝ` for the BPSK over
AWGN channel with nonzero noise variance `v ≠ 0`. -/
theorem bpskAwgn_mindValueFunction_eq_optimal_iff {v : ℝ≥0} (hv : v ≠ 0)
    {D : Bool × ℝ → ℝ}
    (hD_Ioo : ∀ z : Bool × ℝ, D z ∈ Set.Ioo (0 : ℝ) 1)
    (hint1 : Integrable (fun z : Bool × ℝ ↦ (2 : ℝ) * Real.log (D z))
      (bpskUniformMeasure.prod (bpskAwgnOutputMeasure v)))
    (hint2 : Integrable (fun z : Bool × ℝ ↦ Real.log (1 - D z))
      (bpskAwgnJointMeasure v)) :
    mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v) D =
        mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v)
          (optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v)
            (bpskAwgnJointDensity v)) ↔
      ∀ᵐ z ∂(Measure.count.prod (volume : Measure ℝ)),
        D z = optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v)
          (bpskAwgnJointDensity v) z := by
  have hprobY : IsProbabilityMeasure (bpskAwgnOutputMeasure v) :=
    isProbabilityMeasure_bpskAwgnOutputMeasure hv
  have hprobXY : IsProbabilityMeasure (bpskAwgnJointMeasure v) :=
    isProbabilityMeasure_bpskAwgnJointMeasure hv
  have heq := mindValueFunction_eq_optimal_iff (μ_X := Measure.count) (μ_Y := volume)
    (Tx := Set.univ) (Ty := Set.univ) (by norm_num)
    measurable_const (fun _ _ ↦ rfl) (fun _ hx ↦ False.elim (hx trivial)) bpskUniformMeasure_def
    (measurable_bpskAwgnOutputDensity v)
    (fun y _ ↦ add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos 1 v y hv))
      (mul_pos (by norm_num) (gaussianPDFReal_pos (-1) v y hv)))
    (fun _ hy ↦ False.elim (hy trivial)) (bpskAwgnOutputMeasure_def v)
    (measurable_bpskAwgnJointDensity v)
    (fun z ↦ mul_nonneg (by norm_num) (gaussianPDFReal_nonneg (bpskSymbol z.1) v z.2))
    (fun _ hz ↦ False.elim (hz ⟨trivial, trivial⟩)) (bpskAwgnJointMeasure_def v)
    (fun z _ ↦ hD_Ioo z) hint1 hint2
  simpa only [Measure.restrict_univ] using heq

/-- Closed-form evaluation of `optimalUnsupervisedDiscriminator` on BPSK over AWGN for
transmitted symbol `true` (`+1`). -/
theorem bpskAwgn_optimalDiscriminator_true (v : ℝ≥0) (y : ℝ) :
    optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v) (bpskAwgnJointDensity v)
        (true, y) =
      (ProbabilityTheory.gaussianPDFReal 1 v y +
        ProbabilityTheory.gaussianPDFReal (-1) v y) /
      (2 * ProbabilityTheory.gaussianPDFReal 1 v y +
        ProbabilityTheory.gaussianPDFReal (-1) v y) := by
  rw [optimalUnsupervisedDiscriminator_apply, bpskAwgnOutputDensity_apply,
    bpskAwgnJointDensity_apply, bpskSymbol_true]
  dsimp
  have hnum : (2 : ℝ)⁻¹ * gaussianPDFReal 1 v y + (2 : ℝ)⁻¹ * gaussianPDFReal (-1) v y =
      (2 : ℝ)⁻¹ * (gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y) := by ring
  have hden : (2 : ℝ)⁻¹ * (gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y) +
      (2 : ℝ)⁻¹ * gaussianPDFReal 1 v y =
      (2 : ℝ)⁻¹ * (2 * gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

/-- Closed-form evaluation of `optimalUnsupervisedDiscriminator` on BPSK over AWGN for
transmitted symbol `false` (`-1`). -/
theorem bpskAwgn_optimalDiscriminator_false (v : ℝ≥0) (y : ℝ) :
    optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v) (bpskAwgnJointDensity v)
        (false, y) =
      (ProbabilityTheory.gaussianPDFReal 1 v y +
        ProbabilityTheory.gaussianPDFReal (-1) v y) /
      (ProbabilityTheory.gaussianPDFReal 1 v y +
        2 * ProbabilityTheory.gaussianPDFReal (-1) v y) := by
  rw [optimalUnsupervisedDiscriminator_apply, bpskAwgnOutputDensity_apply,
    bpskAwgnJointDensity_apply, bpskSymbol_false]
  dsimp
  have hnum : (2 : ℝ)⁻¹ * gaussianPDFReal 1 v y + (2 : ℝ)⁻¹ * gaussianPDFReal (-1) v y =
      (2 : ℝ)⁻¹ * (gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y) := by ring
  have hden : (2 : ℝ)⁻¹ * (gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y) +
      (2 : ℝ)⁻¹ * gaussianPDFReal (-1) v y =
      (2 : ℝ)⁻¹ * (gaussianPDFReal 1 v y + 2 * gaussianPDFReal (-1) v y) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (by norm_num)]

/-- Exact logistic posterior density ratio for BPSK over AWGN at symbol `true` (`+1`):
$(1 - D^*(+1, y)) / D^*(+1, y) = (1 + \exp(-2 y / v))^{-1}$. -/
theorem bpskAwgn_densityRatio_true {v : ℝ≥0} (hv : v ≠ 0) (y : ℝ) :
    (1 - optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v)
      (bpskAwgnJointDensity v) (true, y)) /
    optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v)
      (bpskAwgnJointDensity v) (true, y) =
      (1 + Real.exp (-2 * y / v))⁻¹ := by
  have hy : 0 < bpskAwgnOutputDensity v y :=
    add_pos (mul_pos (by norm_num) (gaussianPDFReal_pos 1 v y hv))
      (mul_pos (by norm_num) (gaussianPDFReal_pos (-1) v y hv))
  have hxy : 0 ≤ bpskAwgnJointDensity v (true, y) :=
    mul_nonneg (by norm_num) (gaussianPDFReal_nonneg 1 v y)
  rw [← densityRatio_eq_of_optimalUnsupervisedDiscriminator hy hxy]
  simp only [bpskAwgnJointDensity_apply, bpskAwgnOutputDensity_apply, bpskSymbol_true,
    gaussianPDFReal_def]
  have hvpos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hexp_pos : 0 < Real.exp (-(y - 1) ^ 2 / (2 * v)) := Real.exp_pos _
  have hsqrt_pos : 0 < √(2 * π * v) := Real.sqrt_pos.mpr (by positivity)
  have hexp_rel : Real.exp (-(y - -1) ^ 2 / (2 * v)) =
      Real.exp (-(y - 1) ^ 2 / (2 * v)) * Real.exp (-2 * y / v) := by
    rw [← Real.exp_add]
    congr 1
    field_simp [hvpos.ne']
    ring
  rw [hexp_rel]
  have hden : 1 + Real.exp (-2 * y / v) ≠ 0 := (add_pos one_pos (Real.exp_pos _)).ne'
  field_simp [hsqrt_pos.ne', hexp_pos.ne', hden]

/-- Joint non-vacuity witness for BPSK over real AWGN: for any nonzero noise variance `v ≠ 0`,
the constant discriminator `D _ := 1 / 2` satisfies all domain and integrability hypotheses
of `bpskAwgn_mindValueFunction_le_optimal`. -/
theorem bpskAwgn_witness_exists (v : ℝ≥0) (hv : v ≠ 0) :
    ∃ D : Bool × ℝ → ℝ,
      (∀ z : Bool × ℝ, D z ∈ Set.Ioo (0 : ℝ) 1) ∧
      Integrable (fun z : Bool × ℝ ↦ (2 : ℝ) * Real.log (D z))
        (bpskUniformMeasure.prod (bpskAwgnOutputMeasure v)) ∧
      Integrable (fun z : Bool × ℝ ↦ Real.log (1 - D z))
        (bpskAwgnJointMeasure v) := by
  have hprobY : IsProbabilityMeasure (bpskAwgnOutputMeasure v) :=
    isProbabilityMeasure_bpskAwgnOutputMeasure hv
  have hprobXY : IsProbabilityMeasure (bpskAwgnJointMeasure v) :=
    isProbabilityMeasure_bpskAwgnJointMeasure hv
  refine ⟨fun _ ↦ (2 : ℝ)⁻¹, fun _ ↦ by norm_num, integrable_const _, integrable_const _⟩

/-- Strict suboptimality of the constant `1 / 2` discriminator on BPSK over real AWGN for any
nonzero noise variance `v ≠ 0`:
$\mathcal{J}_{\mathrm{MIND}}(1/2) < \mathcal{J}_{\mathrm{MIND}}(D^*)$. -/
theorem bpskAwgn_strict_suboptimal_half {v : ℝ≥0} (hv : v ≠ 0) :
    mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v)
        (fun _ ↦ (2 : ℝ)⁻¹) <
      mindValueFunction 2 bpskUniformMeasure (bpskAwgnOutputMeasure v) (bpskAwgnJointMeasure v)
        (optimalUnsupervisedDiscriminator (bpskAwgnOutputDensity v) (bpskAwgnJointDensity v)) := by
  have hprobY : IsProbabilityMeasure (bpskAwgnOutputMeasure v) :=
    isProbabilityMeasure_bpskAwgnOutputMeasure hv
  have hprobXY : IsProbabilityMeasure (bpskAwgnJointMeasure v) :=
    isProbabilityMeasure_bpskAwgnJointMeasure hv
  have hint1 : Integrable (fun z : Bool × ℝ ↦ (2 : ℝ) * Real.log ((2 : ℝ)⁻¹))
      (bpskUniformMeasure.prod (bpskAwgnOutputMeasure v)) := integrable_const _
  have hint2 : Integrable (fun z : Bool × ℝ ↦ Real.log (1 - (2 : ℝ)⁻¹))
      (bpskAwgnJointMeasure v) := integrable_const _
  have hle := bpskAwgn_mindValueFunction_le_optimal hv (fun _ ↦ by norm_num) hint1 hint2
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hae := (bpskAwgn_mindValueFunction_eq_optimal_iff hv
    (fun _ ↦ by norm_num) hint1 hint2).mp heq
  have hne : ∀ z : Bool × ℝ,
      (2 : ℝ)⁻¹ ≠ optimalUnsupervisedDiscriminator
        (bpskAwgnOutputDensity v) (bpskAwgnJointDensity v) z := by
    rintro ⟨x, y⟩ h
    have hg1 : 0 < gaussianPDFReal 1 v y := gaussianPDFReal_pos 1 v y hv
    have hg2 : 0 < gaussianPDFReal (-1) v y := gaussianPDFReal_pos (-1) v y hv
    cases x
    · rw [bpskAwgn_optimalDiscriminator_false] at h
      have hden : 0 < gaussianPDFReal 1 v y + 2 * gaussianPDFReal (-1) v y := by linarith
      field_simp [hden.ne'] at h
      linarith
    · rw [bpskAwgn_optimalDiscriminator_true] at h
      have hden : 0 < 2 * gaussianPDFReal 1 v y + gaussianPDFReal (-1) v y := by linarith
      field_simp [hden.ne'] at h
      linarith
  have hnull : (Measure.count.prod (volume : Measure ℝ))
      ({true} ×ˢ Set.Ioo (0 : ℝ) 1) = 0 :=
    measure_mono_null (fun z _ ↦ hne z) (ae_iff.mp hae)
  rw [Measure.prod_prod, Measure.count_singleton, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, mul_one] at hnull
  exact one_ne_zero hnull

end BpskAwgnWitness

end Papers.arxiv_2205_07061

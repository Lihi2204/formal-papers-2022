module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Huibin Chang, Li Yang, Stefano Marchesini, "Fast Iterative Algorithms for Blind Phase Retrieval: A
survey", arXiv:2211.06619 (v1), https://arxiv.org/abs/2211.06619. Original paper copyright (c)
2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Probability.Distributions.Poisson.Basic
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Data-Fidelity Metrics, Poisson Phase Retrieval Model, and Complex Proximal Operators for BPR

Formalization of Sections 2 and 2.2 of Chang, Yang, and Marchesini (`arXiv:2211.06619v1`): the
Poisson phase retrieval model (`eq:model-PoiPR`) and its exact negative log-likelihood connection to
the IPM metric, the AGM, IPM, and IGM data-fidelity metrics, the complex proximal mapping and its
equality with `TauCeti.moreauYosidaResolvent`, polar-radial reduction, and closed-form proximal
mappings for AGM, IPM, and IGM (including the Cardano/trigonometric cubic solver). Smooth Truncated
AGM (ST-AGM) is formalized in `Papers.arxiv_2211_06619.SmoothTruncatedAGM`.

## Main declarations

- **Data-fidelity metrics & Poisson PR model**: `agmMetric`, `ipmMetric`, `igmMetric`, `agmObj`,
  `ipmObj`, `ipmERealObj`, `igmObj`, `HasPoissonPRModel`, `poissonPRLikelihood`,
  `neg_log_poissonPRLikelihood_eq_ipmMetric`, `poissonPR_mle_iff_isMinOn_ipmMetric`,
  `agmMetric_nonneg`, `agmMetric_eq_zero_iff`, `igmMetric_nonneg`, `igmMetric_eq_zero_iff`,
  `ipmScalar_min`, `ipmScalar_eq_iff`, `ipmMetric_ge_self`.
- **Complex proximal mapping & polar-radial reduction**: `complexProxSet`,
  `complexProxSet_eq_moreauYosidaResolvent`, `unitPhase`, `norm_sub_ge_norm_sub_norm`,
  `norm_mul_unitPhase_sub_sq`, `norm_sub_gt_norm_sub_norm`, `mem_complexProxSet_of_radial_min`,
  `mem_complexProxSet_of_radial_min_guarded`.
- **Closed-form proximal mappings**: `proxAGM`, `proxAGM_mem_complexProxSet`,
  `eq_proxAGM_of_mem_complexProxSet`, `complexProxSet_agm_eq_singleton`, `proxAGM_indep_of_phase`,
  `ipmProxRadius`, `proxIPM`, `proxIPM_mem_complexProxSet`, `eq_proxIPM_of_mem_complexProxSet`,
  `complexProxSet_ipm_eq_singleton`, `proxIPM_indep_of_phase`, `realCbrt`, `realCbrt_cube`,
  `igmDisc`, `igmTheta`, `igmRadius`, `igmRadius_nonneg`, `igmRadius_cubic_eq_zero`,
  `igmRadius_isMinOn`, `proxIGM`, `proxIGM_mem_complexProxSet`, `proxIGM_indep_of_phase`,
  `igmRadiusPaper`, `proxIGMPaper`, `erratum2_igm_cubic_counterexample`,
  `metricsAndProximal_witness`.

## Source correspondence

Formalizes Section 2 and Section 2.2
(`main_arxiv.tex`, lines 96–99 and 240–302):
- `\label{eq:model-PoiPR}`: `HasPoissonPRModel`, `poissonPRLikelihood`,
  `poissonPRLikelihood_eq_prod_measure`, `neg_log_poissonPRLikelihood_eq_ipmMetric`,
  `poissonPR_mle_iff_isMinOn_ipmMetric`.
- `\label{eqDF}`: `agmMetric`, `ipmMetric`, `igmMetric`, `agmObj`, `ipmObj`, `igmObj`.
- `\label{def3}`, `\label{eq:prox-def}`: `complexProxSet`,
  `complexProxSet_eq_moreauYosidaResolvent`.
- `\label{eqProxCF}`, `\label{cubicsolver}`: `proxAGM`, `proxIPM`, `igmRadius`, `proxIGM`.

## Formalization Notes

* `\label{cubicsolver}` (`main_arxiv.tex`, line 291) writes `cos(arccos(theta(t) / 3))` instead of
  `cos(arccos(theta(t)) / 3)` (`erratum2_igm_cubic_counterexample`; repaired in `igmRadius`,
  `igmRadius_isMinOn`, `proxIGM_mem_complexProxSet`).
-/

public section

noncomputable section

namespace Papers.arxiv_2211_06619

open scoped RealInnerProductSpace

/-! ### Section 1: Data-Fidelity Metrics -/

section Metrics

variable {ι : Type*} [Fintype ι]

/-- Amplitude-based metric for Gaussian measurements (AGM). -/
def agmMetric (g f : ι → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ t, (Real.sqrt (g t) - Real.sqrt (f t)) ^ 2

/-- Defining formula for `agmMetric`. -/
theorem agmMetric_def (g f : ι → ℝ) :
    agmMetric g f = (1 / 2 : ℝ) * ∑ t, (Real.sqrt (g t) - Real.sqrt (f t)) ^ 2 := (rfl)

/-- The AGM metric is everywhere nonnegative. -/
theorem agmMetric_nonneg (g f : ι → ℝ) : 0 ≤ agmMetric g f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- On nonnegative intensity vectors, `agmMetric g f = 0` if and only if `g = f`. -/
theorem agmMetric_eq_zero_iff {g f : ι → ℝ} (hg : ∀ t, 0 ≤ g t) (hf : ∀ t, 0 ≤ f t) :
    agmMetric g f = 0 ↔ g = f := by
  rw [agmMetric_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ funext fun t ↦ (Real.sqrt_inj (hg t) (hf t)).mp
    (sub_eq_zero.mp (sq_eq_zero_iff.mp (h t (Finset.mem_univ t)))), ?_⟩
  rintro rfl t _; simp

/-- Intensity-based metric for Poisson measurements (IPM). -/
def ipmMetric (g f : ι → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ t, (g t - f t * Real.log (g t))

/-- Defining formula for `ipmMetric`. -/
theorem ipmMetric_def (g f : ι → ℝ) :
    ipmMetric g f = (1 / 2 : ℝ) * ∑ t, (g t - f t * Real.log (g t)) := (rfl)

/-- Scalar Gibbs/Kullback–Leibler inequality: for `f ≥ 0` and `g > 0`,
`f - f * log f ≤ g - f * log g`. -/
theorem ipmScalar_min {f g : ℝ} (hf : 0 ≤ f) (hg : 0 < g) :
    f - f * Real.log f ≤ g - f * Real.log g := by
  rcases hf.eq_or_lt with rfl | hfpos
  · simp [hg.le]
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hg hfpos)
    rw [Real.log_div hg.ne' hfpos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hfpos.le
    have hsimp : f * (g / f - 1) = g - f := by field_simp [hfpos.ne']
    linarith

/-- Equality in the scalar IPM lower bound holds iff `g = f` when `f > 0` and `g > 0`. -/
theorem ipmScalar_eq_iff {f g : ℝ} (hf : 0 < f) (hg : 0 < g) :
    g - f * Real.log g = f - f * Real.log f ↔ g = f := by
  refine ⟨fun heq ↦ by_contra fun hne ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hlt := Real.log_lt_sub_one_of_pos (div_pos hg hf)
    (fun h ↦ hne ((div_eq_one_iff_eq hf.ne').mp h))
  rw [Real.log_div hg.ne' hf.ne'] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt hf
  have hsimp : f * (g / f - 1) = g - f := by field_simp [hf.ne']
  linarith

/-- On positive `g` with nonnegative `f`, `ipmMetric g f` is minimized at `g = f`. -/
theorem ipmMetric_ge_self {g f : ι → ℝ} (hf : ∀ t, 0 ≤ f t) (hg : ∀ t, 0 < g t) :
    ipmMetric f f ≤ ipmMetric g f :=
  mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun t _ ↦ ipmScalar_min (hf t) (hg t)) (by positivity)

/-- Intensity-based metric for Gaussian measurements (IGM). -/
def igmMetric (g f : ι → ℝ) : ℝ := (1 / 2 : ℝ) * ∑ t, (g t - f t) ^ 2

/-- Defining formula for `igmMetric`. -/
theorem igmMetric_def (g f : ι → ℝ) : igmMetric g f = (1 / 2 : ℝ) * ∑ t, (g t - f t) ^ 2 := (rfl)

/-- The IGM metric is everywhere nonnegative. -/
theorem igmMetric_nonneg (g f : ι → ℝ) : 0 ≤ igmMetric g f :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `igmMetric g f = 0` if and only if `g = f`. -/
theorem igmMetric_eq_zero_iff {g f : ι → ℝ} : igmMetric g f = 0 ↔ g = f := by
  rw [igmMetric_def, mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h ↦ funext fun t ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h t (Finset.mem_univ t))), ?_⟩
  rintro rfl t _; simp

/-- Complex-amplitude AGM objective `x ↦ agmMetric (fun t ↦ ‖x t‖ ^ 2) f`. -/
def agmObj (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : ℝ := agmMetric (fun t ↦ ‖x t‖ ^ 2) f

/-- Defining formula for `agmObj`. -/
theorem agmObj_def (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    agmObj f x = agmMetric (fun t ↦ ‖x t‖ ^ 2) f := (rfl)

/-- Coordinatewise sum formula for `agmObj`, simplifying `√(‖x t‖ ^ 2) = ‖x t‖`. -/
theorem agmObj_eq_sum (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    agmObj f x = (1 / 2 : ℝ) * ∑ t, (‖x t‖ - Real.sqrt (f t)) ^ 2 := by
  rw [agmObj_def, agmMetric_def]; congr 1
  exact Finset.sum_congr rfl fun t _ ↦ by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Complex-amplitude IPM objective `x ↦ ipmMetric (fun t ↦ ‖x t‖ ^ 2) f`. -/
def ipmObj (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : ℝ := ipmMetric (fun t ↦ ‖x t‖ ^ 2) f

/-- Defining formula for `ipmObj`. -/
theorem ipmObj_def (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ipmObj f x = ipmMetric (fun t ↦ ‖x t‖ ^ 2) f := (rfl)

/-- Coordinatewise sum formula for `ipmObj`. -/
theorem ipmObj_eq_sum (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ipmObj f x = (1 / 2 : ℝ) * ∑ t, (‖x t‖ ^ 2 - f t * Real.log (‖x t‖ ^ 2)) := (rfl)

/-- Extended-real complex-amplitude IPM objective taking value `⊤` whenever some coordinate has
`f t > 0` and `x t = 0` (guarding `Real.log 0 = 0`), and `(ipmObj f x : EReal)` otherwise. -/
def ipmERealObj (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : EReal := by
  classical
  exact if ∃ t, 0 < f t ∧ x t = 0 then ⊤ else (ipmObj f x : EReal)

/-- `ipmERealObj f x = ⊤` if and only if some coordinate satisfies `0 < f t` and `x t = 0`. -/
@[simp, grind =]
theorem ipmERealObj_eq_top_iff (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    ipmERealObj f x = ⊤ ↔ ∃ t, 0 < f t ∧ x t = 0 := by
  classical
  unfold ipmERealObj
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (EReal.coe_ne_top _) h

/-- If every coordinate with `0 < f t` satisfies `x t ≠ 0`, then `ipmERealObj f x` is the real
coercion of `ipmObj f x`. -/
theorem ipmERealObj_eq_coe_of_forall {f : ι → ℝ} {x : EuclideanSpace ℂ ι}
    (h : ∀ t, 0 < f t → x t ≠ 0) : ipmERealObj f x = (ipmObj f x : EReal) := by
  classical
  unfold ipmERealObj
  split_ifs with hex
  · rcases hex with ⟨t, hft, hxt⟩; exact (h t hft hxt).elim
  · rfl

/-- Complex-amplitude IGM objective `x ↦ igmMetric (fun t ↦ ‖x t‖ ^ 2) f`. -/
def igmObj (f : ι → ℝ) (x : EuclideanSpace ℂ ι) : ℝ := igmMetric (fun t ↦ ‖x t‖ ^ 2) f

/-- Defining formula for `igmObj`. -/
theorem igmObj_def (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    igmObj f x = igmMetric (fun t ↦ ‖x t‖ ^ 2) f := (rfl)

/-- Coordinatewise sum formula for `igmObj`. -/
theorem igmObj_eq_sum (f : ι → ℝ) (x : EuclideanSpace ℂ ι) :
    igmObj f x = (1 / 2 : ℝ) * ∑ t, (‖x t‖ ^ 2 - f t) ^ 2 := (rfl)

end Metrics

section PoissonPRModel

/-- Independent Poisson phase retrieval measurement model `Y_t ~ Po(‖(A u) t‖ ^ 2)`: under
probability measure `P`, each pixel measurement `Y t : Ω → ℕ`
has Poisson law with rate `‖A u t‖₊ ^ 2`, and the coordinates `Y` are mutually independent. -/
def HasPoissonPRModel {Ω ι β : Type*} [MeasurableSpace Ω] (P : MeasureTheory.Measure Ω)
    (A : β → EuclideanSpace ℂ ι) (u : β) (Y : ι → Ω → ℕ) : Prop :=
  (∀ t, ProbabilityTheory.HasLaw (Y t) (ProbabilityTheory.poissonMeasure (‖A u t‖₊ ^ 2)) P) ∧
    ProbabilityTheory.iIndepFun Y P

/-- Definitional characterization of `HasPoissonPRModel`. -/
theorem hasPoissonPRModel_def {Ω ι β : Type*} [MeasurableSpace Ω]
    (P : MeasureTheory.Measure Ω) (A : β → EuclideanSpace ℂ ι) (u : β) (Y : ι → Ω → ℕ) :
    HasPoissonPRModel P A u Y ↔
      (∀ t, ProbabilityTheory.HasLaw (Y t) (ProbabilityTheory.poissonMeasure (‖A u t‖₊ ^ 2)) P) ∧
        ProbabilityTheory.iIndepFun Y P := Iff.rfl

/-- Concrete product-measure witness establishing non-vacuity of `HasPoissonPRModel` on
`Ω = ι → ℕ` with coordinate projections and product Poisson measure. -/
theorem hasPoissonPRModel_piMeasure {ι β : Type*} [Fintype ι]
    (A : β → EuclideanSpace ℂ ι) (u : β) :
    HasPoissonPRModel
      (MeasureTheory.Measure.pi fun t : ι ↦ ProbabilityTheory.poissonMeasure (‖A u t‖₊ ^ 2))
      A u (fun t ω ↦ ω t) :=
  ⟨fun t ↦ (MeasureTheory.measurePreserving_eval
    (fun s : ι ↦ ProbabilityTheory.poissonMeasure (‖A u s‖₊ ^ 2)) t).hasLaw,
    ProbabilityTheory.iIndepFun_pi (X := fun _ n ↦ n) fun _ ↦ aemeasurable_id⟩

/-- Joint Poisson likelihood `∏ t, exp (-g t) * (g t) ^ (y t) / (y t)!` for nonnegative rates
`g : ι → NNReal` and observed count vector `y : ι → ℕ`. -/
def poissonPRLikelihood {ι : Type*} [Fintype ι] (g : ι → NNReal) (y : ι → ℕ) : ℝ :=
  ∏ t : ι, Real.exp (-(g t : ℝ)) * (g t : ℝ) ^ (y t) / ((Nat.factorial (y t) : ℕ) : ℝ)

/-- Defining formula for `poissonPRLikelihood`. -/
theorem poissonPRLikelihood_def {ι : Type*} [Fintype ι] (g : ι → NNReal) (y : ι → ℕ) :
    poissonPRLikelihood g y =
      ∏ t : ι, Real.exp (-(g t : ℝ)) * (g t : ℝ) ^ (y t) / ((Nat.factorial (y t) : ℕ) : ℝ) :=
  (rfl)

/-- Under `HasPoissonPRModel P A u Y`, the probability `P.real {ω | ∀ t, Y t ω = y t}` equals
`poissonPRLikelihood (fun t ↦ ‖A u t‖₊ ^ 2) y`. -/
theorem poissonPRLikelihood_eq_prod_measure {Ω ι β : Type*} [Fintype ι] [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} {A : β → EuclideanSpace ℂ ι} {u : β} {Y : ι → Ω → ℕ}
    (hM : HasPoissonPRModel P A u Y) (y : ι → ℕ) :
    P.real {ω | ∀ t, Y t ω = y t} = poissonPRLikelihood (fun t ↦ ‖A u t‖₊ ^ 2) y := by
  have hset : {ω | ∀ t, Y t ω = y t} = ⋂ t ∈ (Finset.univ : Finset ι), (Y t) ⁻¹' {y t} := by
    ext ω; simp
  have hind : P {ω | ∀ t, Y t ω = y t} = ∏ t : ι, P ((Y t) ⁻¹' {y t}) := by
    rw [hset]
    exact hM.2.measure_inter_preimage_eq_mul Finset.univ
      (fun t _ ↦ measurableSet_singleton (y t))
  rw [MeasureTheory.measureReal_def, hind, ENNReal.toReal_prod, poissonPRLikelihood_def]
  refine Finset.prod_congr rfl fun t _ ↦ ?_
  have hlaw : P ((Y t) ⁻¹' {y t}) = ProbabilityTheory.poissonMeasure (‖A u t‖₊ ^ 2) {y t} := by
    rw [← MeasureTheory.Measure.map_apply_of_aemeasurable (hM.1 t).aemeasurable
      (measurableSet_singleton (y t)), (hM.1 t).map_eq]
  rw [hlaw, ← MeasureTheory.measureReal_def, ProbabilityTheory.poissonMeasure_real_singleton]

/-- Exact negative log-likelihood equivalence for the Poisson PR model:
for strictly positive rates `∀ t, 0 < g t`, `-Real.log (poissonPRLikelihood g y)` equals
`2 * ipmMetric (fun t ↦ (g t : ℝ)) (fun t ↦ (y t : ℝ)) + ∑ t, Real.log ((y t)! : ℝ)`. -/
theorem neg_log_poissonPRLikelihood_eq_ipmMetric {ι : Type*} [Fintype ι] {g : ι → NNReal}
    (hg : ∀ t, 0 < g t) (y : ι → ℕ) :
    -Real.log (poissonPRLikelihood g y) =
      2 * ipmMetric (fun t ↦ (g t : ℝ)) (fun t ↦ (y t : ℝ)) +
        ∑ t : ι, Real.log ((Nat.factorial (y t) : ℕ) : ℝ) := by
  have hterm_pos : ∀ t : ι,
      0 < Real.exp (-(g t : ℝ)) * (g t : ℝ) ^ (y t) / ((Nat.factorial (y t) : ℕ) : ℝ) :=
    fun t ↦ by
      have hgt : (0 : ℝ) < (g t : ℝ) := NNReal.coe_pos.mpr (hg t)
      have hfac : (0 : ℝ) < ((Nat.factorial (y t) : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.factorial_pos (y t))
      positivity
  rw [poissonPRLikelihood_def, Real.log_prod fun t _ ↦ (hterm_pos t).ne', ipmMetric_def]
  have hsum :
      ∑ t : ι, Real.log
          (Real.exp (-(g t : ℝ)) * (g t : ℝ) ^ (y t) / ((Nat.factorial (y t) : ℕ) : ℝ)) =
        ∑ t : ι, (-(g t : ℝ) + (y t : ℝ) * Real.log (g t : ℝ) -
          Real.log ((Nat.factorial (y t) : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hgt : (0 : ℝ) < (g t : ℝ) := NNReal.coe_pos.mpr (hg t)
    have hfac : (0 : ℝ) < ((Nat.factorial (y t) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (y t))
    rw [Real.log_div (mul_pos (Real.exp_pos _) (pow_pos hgt _)).ne' hfac.ne',
      Real.log_mul (Real.exp_pos _).ne' (pow_pos hgt _).ne', Real.log_exp, Real.log_pow]
  rw [hsum, ← Finset.sum_neg_distrib]
  have hneg :
      ∑ t : ι, -(-(g t : ℝ) + (y t : ℝ) * Real.log (g t : ℝ) -
          Real.log ((Nat.factorial (y t) : ℕ) : ℝ)) =
        ∑ t : ι, ((g t : ℝ) - (y t : ℝ) * Real.log (g t : ℝ)) +
          ∑ t : ι, Real.log ((Nat.factorial (y t) : ℕ) : ℝ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hneg]; ring

/-- Maximum-likelihood equivalence for the Poisson phase retrieval model
(`\label{eq:model-PoiPR}` and `\label{eqDF}`): on the non-vanishing domain
`{v | ∀ t, A v t ≠ 0}`, `u` maximizes the Poisson likelihood
`v ↦ poissonPRLikelihood (fun t ↦ ‖A v t‖₊ ^ 2) y` if and only if `u` minimizes the IPM
objective `v ↦ ipmObj (fun t ↦ (y t : ℝ)) (A v)`. -/
theorem poissonPR_mle_iff_isMinOn_ipmMetric {ι β : Type*} [Fintype ι]
    (A : β → EuclideanSpace ℂ ι) (y : ι → ℕ) {u : β} (hu : ∀ t, A u t ≠ 0) :
    IsMaxOn (fun v ↦ poissonPRLikelihood (fun t ↦ ‖A v t‖₊ ^ 2) y)
        {v | ∀ t, A v t ≠ 0} u ↔
      IsMinOn (fun v ↦ ipmObj (fun t ↦ (y t : ℝ)) (A v))
        {v | ∀ t, A v t ≠ 0} u := by
  have hpos : ∀ {w : β}, (∀ t, A w t ≠ 0) →
      0 < poissonPRLikelihood (fun t ↦ ‖A w t‖₊ ^ 2) y := by
    intro w hw
    rw [poissonPRLikelihood_def]
    refine Finset.prod_pos fun t _ ↦ ?_
    have hgt : (0 : ℝ) < ((‖A w t‖₊ ^ 2 : NNReal) : ℝ) :=
      NNReal.coe_pos.mpr (pow_pos (nnNorm_pos.mpr (hw t)) 2)
    have hfac : (0 : ℝ) < ((Nat.factorial (y t) : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos (y t))
    positivity
  have hnlog : ∀ {w : β}, (∀ t, A w t ≠ 0) →
      -Real.log (poissonPRLikelihood (fun t ↦ ‖A w t‖₊ ^ 2) y) =
        2 * ipmObj (fun t ↦ (y t : ℝ)) (A w) +
          ∑ t : ι, Real.log ((Nat.factorial (y t) : ℕ) : ℝ) := by
    intro w hw
    have hrate : ∀ t, 0 < ‖A w t‖₊ ^ 2 := fun t ↦ pow_pos (nnNorm_pos.mpr (hw t)) 2
    rw [neg_log_poissonPRLikelihood_eq_ipmMetric hrate y]
    rfl
  refine ⟨fun hmax v hv ↦ ?_, fun hmin v hv ↦ ?_⟩
  · have hle : poissonPRLikelihood (fun t ↦ ‖A v t‖₊ ^ 2) y ≤
        poissonPRLikelihood (fun t ↦ ‖A u t‖₊ ^ 2) y := hmax hv
    have hlog := Real.log_le_log (hpos hv) hle
    have h1 := hnlog hu
    have h2 := hnlog hv
    change ipmObj (fun t ↦ (y t : ℝ)) (A u) ≤ ipmObj (fun t ↦ (y t : ℝ)) (A v)
    linarith
  · have hle : ipmObj (fun t ↦ (y t : ℝ)) (A u) ≤ ipmObj (fun t ↦ (y t : ℝ)) (A v) := hmin hv
    have h1 := hnlog hu
    have h2 := hnlog hv
    have hlog : Real.log (poissonPRLikelihood (fun t ↦ ‖A v t‖₊ ^ 2) y) ≤
        Real.log (poissonPRLikelihood (fun t ↦ ‖A u t‖₊ ^ 2) y) := by linarith
    exact (Real.log_le_log_iff (hpos hv) (hpos hu)).mp hlog

end PoissonPRModel

/-! ### Section 2: Complex Proximal Mapping and Polar-Radial Reduction -/

section Proximal

variable {ι : Type*} [Fintype ι]

/-- The set-valued complex proximal mapping `Prox_{h; β}(v)` of an extended-real function
`h : EuclideanSpace ℂ ι → EReal`: the global minimizers of `x ↦ h x + (β / 2) * ‖x - v‖ ^ 2`. -/
def complexProxSet (h : EuclideanSpace ℂ ι → EReal) (β : ℝ) (v : EuclideanSpace ℂ ι) :
    Set (EuclideanSpace ℂ ι) :=
  {x | ∀ y, h x + ((β / 2 * ‖x - v‖ ^ 2 : ℝ) : EReal) ≤
      h y + ((β / 2 * ‖y - v‖ ^ 2 : ℝ) : EReal)}

/-- Defining formula for `complexProxSet`. -/
theorem complexProxSet_def (h : EuclideanSpace ℂ ι → EReal) (β : ℝ) (v : EuclideanSpace ℂ ι) :
    complexProxSet h β v =
      {x | ∀ y, h x + ((β / 2 * ‖x - v‖ ^ 2 : ℝ) : EReal) ≤
        h y + ((β / 2 * ‖y - v‖ ^ 2 : ℝ) : EReal)} := (rfl)

/-- Membership characterization of `complexProxSet`. -/
@[simp, grind =]
theorem mem_complexProxSet_iff {h : EuclideanSpace ℂ ι → EReal} {β : ℝ}
    {v x : EuclideanSpace ℂ ι} :
    x ∈ complexProxSet h β v ↔
      ∀ y, h x + ((β / 2 * ‖x - v‖ ^ 2 : ℝ) : EReal) ≤
        h y + ((β / 2 * ‖y - v‖ ^ 2 : ℝ) : EReal) := Iff.rfl

/-- For `β > 0`, `complexProxSet h β v` coincides with the Moreau–Yosida resolvent
`TauCeti.moreauYosidaResolvent h τ v` at time step `τ = β⁻¹`. -/
theorem complexProxSet_eq_moreauYosidaResolvent (h : EuclideanSpace ℂ ι → EReal)
    {β : ℝ} (hβ : 0 < β) (v : EuclideanSpace ℂ ι) :
    complexProxSet h β v =
      TauCeti.moreauYosidaResolvent h (⟨β⁻¹, inv_nonneg.mpr hβ.le⟩ : NNReal) v := by
  let τ : NNReal := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hτ : 0 < τ := inv_pos.mpr hβ
  change complexProxSet h β v = TauCeti.moreauYosidaResolvent h τ v
  ext x
  rw [mem_complexProxSet_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  have hpen : ∀ u : EuclideanSpace ℂ ι,
      ((edist v u ^ 2 / (2 * (τ : ENNReal)) : ENNReal) : EReal) =
        ((β / 2 * ‖u - v‖ ^ 2 : ℝ) : EReal) := fun u ↦ by
    rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ v u, dist_comm, dist_eq_norm]
    congr 1; change ‖u - v‖ ^ 2 / (2 * β⁻¹) = β / 2 * ‖u - v‖ ^ 2; field_simp [hβ.ne']
  rw [hpen x, hpen y]

/-- Unit complex phase of `z : ℂ`, taking fallback `c` at `z = 0` and `z / ‖z‖` otherwise. -/
def unitPhase (c z : ℂ) : ℂ := if z = 0 then c else z / (‖z‖ : ℂ)

/-- Defining formula for `unitPhase`. -/
theorem unitPhase_def (c z : ℂ) : unitPhase c z = if z = 0 then c else z / (‖z‖ : ℂ) := (rfl)

/-- At `z = 0`, `unitPhase c 0 = c`. -/
@[simp, grind =]
theorem unitPhase_zero (c : ℂ) : unitPhase c 0 = c := by rw [unitPhase_def, ite_eq_left rfl]

/-- For `z ≠ 0`, `unitPhase c z = z / ‖z‖`. -/
theorem unitPhase_of_ne_zero (c : ℂ) {z : ℂ} (hz : z ≠ 0) : unitPhase c z = z / (‖z‖ : ℂ) := by
  rw [unitPhase_def, ite_eq_right hz]

/-- If `‖c‖ = 1`, then `unitPhase c z` has unit norm for every `z : ℂ`. -/
theorem norm_unitPhase {c : ℂ} (hc : ‖c‖ = 1) (z : ℂ) : ‖unitPhase c z‖ = 1 := by
  by_cases hz : z = 0
  · rw [hz, unitPhase_zero, hc]
  · rw [unitPhase_of_ne_zero c hz, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z),
      div_self (norm_ne_zero_iff.mpr hz)]

/-- If `‖c‖ = 1` and `0 ≤ r`, then `(r : ℂ) * unitPhase c z` has norm `r`. -/
theorem norm_mul_unitPhase {c : ℂ} (hc : ‖c‖ = 1) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * unitPhase c z‖ = r := by
  rw [norm_mul, norm_unitPhase hc, mul_one, Complex.norm_real, Real.norm_of_nonneg hr]

/-- Polar reconstruction: `(‖z‖ : ℂ) * unitPhase c z = z` for all `c z : ℂ`. -/
theorem norm_mul_unitPhase_eq_self (c z : ℂ) : (‖z‖ : ℂ) * unitPhase c z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · rw [unitPhase_of_ne_zero c hz]
    have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    field_simp [hzn]

private theorem norm_sub_sq_sub_norm_sub_norm_sq (x z : ℂ) :
    ‖x - z‖ ^ 2 - (‖x‖ - ‖z‖) ^ 2 = 2 * (‖x‖ * ‖z‖ - (x * starRingEnd ℂ z).re) := by
  have hexp : Complex.normSq (x - z) =
      Complex.normSq x + Complex.normSq z - 2 * (x * starRingEnd ℂ z).re := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
      Complex.conj_re, Complex.conj_im]; ring
  linarith [Complex.sq_norm (x - z), Complex.sq_norm x, Complex.sq_norm z, hexp]

/-- Radial lower bound on complex squared distance: `(‖x‖ - ‖z‖) ^ 2 ≤ ‖x - z‖ ^ 2`. -/
theorem norm_sub_ge_norm_sub_norm (x z : ℂ) : (‖x‖ - ‖z‖) ^ 2 ≤ ‖x - z‖ ^ 2 := by
  have h := norm_sub_sq_sub_norm_sub_norm_sq x z
  have hre : (x * starRingEnd ℂ z).re ≤ ‖x‖ * ‖z‖ :=
    (Complex.re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_conj])
  linarith

/-- Phase alignment attains equality in the radial distance bound: for `‖c‖ = 1` and `0 ≤ r`,
`‖(r : ℂ) * unitPhase c z - z‖ ^ 2 = (r - ‖z‖) ^ 2`. -/
theorem norm_mul_unitPhase_sub_sq {c : ℂ} (hc : ‖c‖ = 1) {r : ℝ} (hr : 0 ≤ r) (z : ℂ) :
    ‖(r : ℂ) * unitPhase c z - z‖ ^ 2 = (r - ‖z‖) ^ 2 := by
  by_cases hz : z = 0
  · subst hz; rw [sub_zero, norm_zero, sub_zero, norm_mul_unitPhase hc hr]
  · have hnorm := norm_mul_unitPhase hc hr z
    have hmul : ((r : ℂ) * unitPhase c z * starRingEnd ℂ z).re = r * ‖z‖ := by
      rw [unitPhase_of_ne_zero c hz]
      have hzc : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.sq_norm]
      have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
      have heq : (r : ℂ) * (z / (‖z‖ : ℂ)) * starRingEnd ℂ z = ((r * ‖z‖ : ℝ) : ℂ) := by
        calc (r : ℂ) * (z / (‖z‖ : ℂ)) * starRingEnd ℂ z
            = (r : ℂ) * (z * starRingEnd ℂ z) / (‖z‖ : ℂ) := by ring
          _ = (r : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) / (‖z‖ : ℂ) := by rw [hzc]
          _ = ((r * ‖z‖ : ℝ) : ℂ) := by push_cast; field_simp [hzn]
      rw [heq, Complex.ofReal_re]
    have hdiff := norm_sub_sq_sub_norm_sub_norm_sq ((r : ℂ) * unitPhase c z) z
    rw [hnorm, hmul] at hdiff; linarith

/-- Strict phase-alignment inequality: if `z ≠ 0` and `x` is not aligned with `unitPhase c z`, then
`(‖x‖ - ‖z‖) ^ 2 < ‖x - z‖ ^ 2`. -/
theorem norm_sub_gt_norm_sub_norm {c x z : ℂ} (hz : z ≠ 0)
    (hne : x ≠ (‖x‖ : ℂ) * unitPhase c z) : (‖x‖ - ‖z‖) ^ 2 < ‖x - z‖ ^ 2 := by
  refine lt_of_le_of_ne (norm_sub_ge_norm_sub_norm x z) fun heq ↦ hne ?_
  have hdiff := norm_sub_sq_sub_norm_sub_norm_sq x z
  have hre : (x * starRingEnd ℂ z).re = ‖x‖ * ‖z‖ := by linarith
  set w : ℂ := x * starRingEnd ℂ z
  have hw_norm : ‖w‖ = ‖x‖ * ‖z‖ := by simp only [w, norm_mul, Complex.norm_conj]
  have hw_sq : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have him : w.im = 0 := by
    have him2 : w.im ^ 2 = 0 := by rw [hre, hw_norm] at hw_sq; linarith
    exact sq_eq_zero_iff.mp him2
  have hw_eq : w = ((‖x‖ * ‖z‖ : ℝ) : ℂ) := Complex.ext (by simpa using hre) (by simpa using him)
  have hzn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hcz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.sq_norm]
  rw [unitPhase_of_ne_zero c hz]
  have hzn2 : ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by push_cast; exact pow_ne_zero 2 hzn
  apply mul_right_cancel₀ hzn2
  calc x * ((‖z‖ ^ 2 : ℝ) : ℂ)
      = x * (starRingEnd ℂ z * z) := by rw [hcz]
    _ = w * z := by ring
    _ = ((‖x‖ * ‖z‖ : ℝ) : ℂ) * z := by rw [hw_eq]
    _ = (‖x‖ : ℂ) * (z / (‖z‖ : ℂ)) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by push_cast; field_simp [hzn]

/-- Separable radial proximal reduction for guarded extended-real energies: if `h` equals
`∑ t, φ t ‖x t‖` when `∀ t, P t ‖x t‖` and `⊤` otherwise, and each `r t ≥ 0` satisfies `P t (r t)`
and minimizes `s ↦ φ t s + (β / 2) * (s - ‖z t‖) ^ 2` over `{s ≥ 0 | P t s}`, then
`t ↦ (r t : ℂ) * unitPhase c (z t)` belongs to `complexProxSet h β z`. -/
theorem mem_complexProxSet_of_radial_min_guarded {φ : ι → ℝ → ℝ} {P : ι → ℝ → Prop}
    {h : EuclideanSpace ℂ ι → EReal} {r : ι → ℝ} {β : ℝ} {c : ℂ} {z : EuclideanSpace ℂ ι}
    (hβ : 0 ≤ β) (hc : ‖c‖ = 1) (hr : ∀ t, 0 ≤ r t) (hPr : ∀ t, P t (r t))
    (hh_ok : ∀ x, (∀ t, P t ‖x t‖) → h x = ((∑ t, φ t ‖x t‖ : ℝ) : EReal))
    (hh_top : ∀ x, ¬ (∀ t, P t ‖x t‖) → h x = ⊤)
    (hmin : ∀ t s, 0 ≤ s → P t s →
      φ t (r t) + β / 2 * (r t - ‖z t‖) ^ 2 ≤ φ t s + β / 2 * (s - ‖z t‖) ^ 2) :
    WithLp.toLp 2 (fun t ↦ (r t : ℂ) * unitPhase c (z t)) ∈ complexProxSet h β z := by
  set x : EuclideanSpace ℂ ι := WithLp.toLp 2 (fun t ↦ (r t : ℂ) * unitPhase c (z t))
  have hxnorm : ∀ t, ‖x t‖ = r t := fun t ↦ norm_mul_unitPhase hc (hr t) (z t)
  have hxP : ∀ t, P t ‖x t‖ := fun t ↦ by rw [hxnorm t]; exact hPr t
  rw [mem_complexProxSet_iff]
  intro y
  by_cases hyP : ∀ t, P t ‖y t‖
  · rw [hh_ok x hxP, hh_ok y hyP, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
      EuclideanSpace.norm_sq_eq (x - z), EuclideanSpace.norm_sq_eq (y - z)]
    simp only [PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    rw [hxnorm t, norm_mul_unitPhase_sub_sq hc (hr t) (z t)]
    exact (hmin t ‖y t‖ (norm_nonneg _) (hyP t)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (norm_sub_ge_norm_sub_norm (y t) (z t))
        (by linarith)) _)
  · rw [hh_top y hyP, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top

/-- Separable radial proximal reduction for real-valued radial sums. -/
theorem mem_complexProxSet_of_radial_min {φ : ι → ℝ → ℝ} {r : ι → ℝ} {β : ℝ} {c : ℂ}
    {z : EuclideanSpace ℂ ι} (hβ : 0 ≤ β) (hc : ‖c‖ = 1) (hr : ∀ t, 0 ≤ r t)
    (hmin : ∀ t s, 0 ≤ s →
      φ t (r t) + β / 2 * (r t - ‖z t‖) ^ 2 ≤ φ t s + β / 2 * (s - ‖z t‖) ^ 2) :
    WithLp.toLp 2 (fun t ↦ (r t : ℂ) * unitPhase c (z t)) ∈
      complexProxSet (fun x ↦ ((∑ t, φ t ‖x t‖ : ℝ) : EReal)) β z :=
  mem_complexProxSet_of_radial_min_guarded (P := fun _ _ ↦ True) hβ hc hr (fun _ ↦ trivial)
    (fun _ _ ↦ rfl) (fun _ h ↦ (h (fun _ ↦ trivial)).elim) (fun t s hs _ ↦ hmin t s hs)

end Proximal

/-! ### Section 3: Closed-Form Proximal Mappings for AGM, IPM, and IGM -/

section ClosedFormProximal

variable {ι : Type*}

/-! #### 3.1 AGM Proximal Mapping -/

/-- Closed-form proximal mapping for the AGM objective `agmObj f` with parameter `β` and zero-phase
fallback `c`. -/
def proxAGM (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦
    (((Real.sqrt (f t) + β * ‖z t‖) / (1 + β) : ℝ) : ℂ) * unitPhase c (z t)

/-- Defining formula for `proxAGM`. -/
theorem proxAGM_def (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) :
    proxAGM f β c z = WithLp.toLp 2 fun t ↦
      (((Real.sqrt (f t) + β * ‖z t‖) / (1 + β) : ℝ) : ℂ) * unitPhase c (z t) := (rfl)

/-- Coordinatewise evaluation of `proxAGM`. -/
@[simp, grind =]
theorem proxAGM_apply (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) (t : ι) :
    proxAGM f β c z t =
      (((Real.sqrt (f t) + β * ‖z t‖) / (1 + β) : ℝ) : ℂ) * unitPhase c (z t) := (rfl)

private theorem agm_radial_diff {β s a r : ℝ} (hβ : 0 < β) :
    let r₀ := (s + β * a) / (1 + β)
    ((1 / 2 : ℝ) * (r - s) ^ 2 + β / 2 * (r - a) ^ 2) -
      ((1 / 2 : ℝ) * (r₀ - s) ^ 2 + β / 2 * (r₀ - a) ^ 2) = (1 + β) / 2 * (r - r₀) ^ 2 := by
  have h1β : (1 + β : ℝ) ≠ 0 := by linarith
  dsimp only; field_simp [h1β]; ring

/-- For `β > 0`, nonnegative `f`, and `‖c‖ = 1`, `proxAGM f β c z` is an AGM proximal minimizer. -/
theorem proxAGM_mem_complexProxSet [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ} (hβ : 0 < β)
    (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1) (z : EuclideanSpace ℂ ι) :
    proxAGM f β c z ∈ complexProxSet (fun x ↦ (agmObj f x : EReal)) β z := by
  have hobj : (fun x : EuclideanSpace ℂ ι ↦ (agmObj f x : EReal)) =
      fun x ↦ ((∑ t, (1 / 2 : ℝ) * (‖x t‖ - Real.sqrt (f t)) ^ 2 : ℝ) : EReal) := by
    ext x; rw [agmObj_eq_sum, Finset.mul_sum]
  rw [hobj, proxAGM_def]
  refine mem_complexProxSet_of_radial_min
    (φ := fun t s ↦ (1 / 2 : ℝ) * (s - Real.sqrt (f t)) ^ 2)
    (r := fun t ↦ (Real.sqrt (f t) + β * ‖z t‖) / (1 + β)) hβ.le hc (fun t ↦ ?_) (fun t s _ ↦ ?_)
  · have := hf t; positivity
  · have hdiff := agm_radial_diff (s := Real.sqrt (f t)) (a := ‖z t‖) (r := s) hβ
    have hsq : 0 ≤ (1 + β) / 2 * (s - (Real.sqrt (f t) + β * ‖z t‖) / (1 + β)) ^ 2 := by positivity
    linarith

/-- Uniqueness of the AGM proximal minimizer when every coordinate satisfies `z t ≠ 0 ∨ f t = 0`. -/
theorem eq_proxAGM_of_mem_complexProxSet [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ}
    {z x : EuclideanSpace ℂ ι} (hβ : 0 < β) (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1)
    (hz : ∀ t, z t ≠ 0 ∨ f t = 0)
    (hx : x ∈ complexProxSet (fun y ↦ (agmObj f y : EReal)) β z) :
    x = proxAGM f β c z := by
  set x₀ : EuclideanSpace ℂ ι := proxAGM f β c z
  have hx₀ := proxAGM_mem_complexProxSet hβ hf hc z
  have hle1 := (mem_complexProxSet_iff.mp hx) x₀
  have hle2 := (mem_complexProxSet_iff.mp hx₀) x
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle1 hle2
  have heq : agmObj f x + β / 2 * ‖x - z‖ ^ 2 = agmObj f x₀ + β / 2 * ‖x₀ - z‖ ^ 2 :=
    le_antisymm hle1 hle2
  set r₀ : ι → ℝ := fun t ↦ (Real.sqrt (f t) + β * ‖z t‖) / (1 + β)
  have hr₀ : ∀ t, 0 ≤ r₀ t := fun t ↦ by have := hf t; positivity
  have hdiff_eq : (agmObj f x + β / 2 * ‖x - z‖ ^ 2) - (agmObj f x₀ + β / 2 * ‖x₀ - z‖ ^ 2) =
      ∑ t, (((1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2) +
        β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2)) := by
    rw [agmObj_eq_sum, agmObj_eq_sum, EuclideanSpace.norm_sq_eq (x - z),
      EuclideanSpace.norm_sq_eq (x₀ - z)]
    simp only [PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hx₀t : ‖x₀ t‖ = r₀ t := norm_mul_unitPhase hc (hr₀ t) (z t)
    have hx₀sub : ‖x₀ t - z t‖ ^ 2 = (r₀ t - ‖z t‖) ^ 2 :=
      norm_mul_unitPhase_sub_sq hc (hr₀ t) (z t)
    rw [hx₀t, hx₀sub]
    linarith [agm_radial_diff (s := Real.sqrt (f t)) (a := ‖z t‖) (r := ‖x t‖) hβ]
  have hnn : ∀ t ∈ Finset.univ, 0 ≤ (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 +
      β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) := fun t _ ↦
    add_nonneg (by positivity)
      (mul_nonneg (by linarith) (sub_nonneg.mpr (norm_sub_ge_norm_sub_norm (x t) (z t))))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by linarith)
  ext t
  have ht := hall t (Finset.mem_univ t)
  have h1 : 0 ≤ (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 := by positivity
  have h2 : 0 ≤ β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (norm_sub_ge_norm_sub_norm (x t) (z t)))
  have hrad0 : (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 = 0 := by linarith
  have hnorm_eq : ‖x t‖ = r₀ t := by
    have hsq0 : (‖x t‖ - r₀ t) ^ 2 = 0 := (mul_eq_zero.mp hrad0).resolve_left (by positivity)
    linarith [sq_eq_zero_iff.mp hsq0]
  rw [proxAGM_apply]
  have halign : z t ≠ 0 → x t = (r₀ t : ℂ) * unitPhase c (z t) := fun hzt ↦ by
    by_contra hne
    have hgt := norm_sub_gt_norm_sub_norm (c := c) hzt (by rwa [hnorm_eq])
    have hpos : 0 < β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) :=
      mul_pos (by linarith) (sub_pos.mpr hgt)
    linarith
  rcases hz t with hzt | hft
  · exact halign hzt
  · by_cases hzt : z t = 0
    · have hr0 : r₀ t = 0 := by simp [r₀, hft, hzt]
      change x t = (r₀ t : ℂ) * unitPhase c (z t)
      rw [norm_eq_zero.mp (hnorm_eq.trans hr0), hr0, Complex.ofReal_zero, zero_mul]
    · exact halign hzt

/-- When every coordinate satisfies `z t ≠ 0 ∨ f t = 0`, the AGM proximal set is a singleton. -/
theorem complexProxSet_agm_eq_singleton [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ} (hβ : 0 < β)
    (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1) {z : EuclideanSpace ℂ ι} (hz : ∀ t, z t ≠ 0 ∨ f t = 0) :
    complexProxSet (fun y ↦ (agmObj f y : EReal)) β z = {proxAGM f β c z} := by
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨eq_proxAGM_of_mem_complexProxSet hβ hf hc hz,
    fun h ↦ h ▸ proxAGM_mem_complexProxSet hβ hf hc z⟩

/-- When every coordinate of `z` is nonzero, `proxAGM` is independent of the fallback phase `c`.
-/
theorem proxAGM_indep_of_phase (f : ι → ℝ) (β : ℝ) (c₁ c₂ : ℂ) {z : EuclideanSpace ℂ ι}
    (hz : ∀ t, z t ≠ 0) : proxAGM f β c₁ z = proxAGM f β c₂ z := by
  ext t
  simp only [proxAGM_apply, unitPhase_of_ne_zero _ (hz t)]

/-! #### 3.2 IPM Proximal Mapping -/

/-- Closed-form radial solution for the 1D IPM proximal problem:
`(β * a + √((β * a) ^ 2 + 4 * (1 + β) * b)) / (2 * (1 + β))`. -/
def ipmProxRadius (β b a : ℝ) : ℝ :=
  (β * a + Real.sqrt ((β * a) ^ 2 + 4 * (1 + β) * b)) / (2 * (1 + β))

/-- Defining formula for `ipmProxRadius`. -/
theorem ipmProxRadius_def (β b a : ℝ) :
    ipmProxRadius β b a =
      (β * a + Real.sqrt ((β * a) ^ 2 + 4 * (1 + β) * b)) / (2 * (1 + β)) := (rfl)

/-- Closed-form proximal mapping for the extended-real IPM objective `ipmERealObj f`. -/
def proxIPM (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (ipmProxRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t)

/-- Defining formula for `proxIPM`. -/
theorem proxIPM_def (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) :
    proxIPM f β c z =
      WithLp.toLp 2 fun t ↦ (ipmProxRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

/-- Coordinatewise evaluation of `proxIPM`. -/
@[simp, grind =]
theorem proxIPM_apply (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) (t : ι) :
    proxIPM f β c z t = (ipmProxRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

private theorem ipmProxRadius_pos {β b a : ℝ} (hβ : 0 < β) (hb : 0 < b) (ha : 0 ≤ a) :
    0 < ipmProxRadius β b a := by
  rw [ipmProxRadius_def]
  have hsqrt : 0 < Real.sqrt ((β * a) ^ 2 + 4 * (1 + β) * b) := Real.sqrt_pos.mpr (by positivity)
  have hba : 0 ≤ β * a := mul_nonneg hβ.le ha
  exact div_pos (by linarith) (by linarith)

private theorem ipmProxRadius_quad {β b a : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) :
    (1 + β) * (ipmProxRadius β b a) ^ 2 - β * a * ipmProxRadius β b a - b = 0 := by
  rw [ipmProxRadius_def]
  set s := Real.sqrt ((β * a) ^ 2 + 4 * (1 + β) * b)
  have h1β : (1 + β : ℝ) ≠ 0 := by linarith
  have hsq : s ^ 2 = (β * a) ^ 2 + 4 * (1 + β) * b := Real.sq_sqrt (by positivity)
  have hid : (1 + β) * ((β * a + s) / (2 * (1 + β))) ^ 2 -
      β * a * ((β * a + s) / (2 * (1 + β))) - b =
      (s ^ 2 - ((β * a) ^ 2 + 4 * (1 + β) * b)) / (4 * (1 + β)) := by
    field_simp [h1β]; ring
  rw [hid, hsq, sub_self, zero_div]

private theorem ipm_radial_diff_ge {β b a r : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hP : 0 < b → r ≠ 0) :
    (1 + β) / 2 * (r - ipmProxRadius β b a) ^ 2 ≤
      ((1 / 2 : ℝ) * (r ^ 2 - b * Real.log (r ^ 2)) + β / 2 * (r - a) ^ 2) -
        ((1 / 2 : ℝ) * ((ipmProxRadius β b a) ^ 2 - b * Real.log ((ipmProxRadius β b a) ^ 2)) +
          β / 2 * (ipmProxRadius β b a - a) ^ 2) := by
  set r₀ := ipmProxRadius β b a
  rcases hb.eq_or_lt with rfl | hbpos
  · have hr₀ : r₀ = β * a / (1 + β) := by
      simp only [r₀, ipmProxRadius_def, mul_zero, add_zero, Real.sqrt_sq (mul_nonneg hβ.le ha)]
      have h1β : (1 + β : ℝ) ≠ 0 := by linarith
      field_simp [h1β]; ring
    simp only [zero_mul, sub_zero]
    have hdiff : ((1 / 2 : ℝ) * r ^ 2 + β / 2 * (r - a) ^ 2) -
        ((1 / 2 : ℝ) * r₀ ^ 2 + β / 2 * (r₀ - a) ^ 2) = (1 + β) / 2 * (r - r₀) ^ 2 := by
      rw [hr₀]
      have h1β : (1 + β : ℝ) ≠ 0 := by linarith
      field_simp [h1β]; ring
    linarith
  · have hr₀pos : 0 < r₀ := ipmProxRadius_pos hβ hbpos ha
    have hrpos : 0 < r := lt_of_le_of_ne hr (Ne.symm (hP hbpos))
    have hquad := ipmProxRadius_quad hβ hbpos.le (a := a)
    have hlog_sq : Real.log (r ^ 2) - Real.log (r₀ ^ 2) = 2 * Real.log (r / r₀) := by
      rw [Real.log_pow, Real.log_pow, Real.log_div hrpos.ne' hr₀pos.ne']; push_cast; ring
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hrpos hr₀pos)
    have hba : β * a = (1 + β) * r₀ - b / r₀ := by field_simp [hr₀pos.ne']; linarith
    have h1 : (1 / 2 : ℝ) * (r ^ 2 - b * Real.log (r ^ 2)) -
        (1 / 2 : ℝ) * (r₀ ^ 2 - b * Real.log (r₀ ^ 2)) =
        (1 / 2 : ℝ) * (r ^ 2 - r₀ ^ 2) - b * Real.log (r / r₀) := by
      calc (1 / 2 : ℝ) * (r ^ 2 - b * Real.log (r ^ 2)) -
            (1 / 2 : ℝ) * (r₀ ^ 2 - b * Real.log (r₀ ^ 2))
          = (1 / 2 : ℝ) * (r ^ 2 - r₀ ^ 2) - (b / 2) * (Real.log (r ^ 2) - Real.log (r₀ ^ 2)) := by
            ring
        _ = (1 / 2 : ℝ) * (r ^ 2 - r₀ ^ 2) - b * Real.log (r / r₀) := by rw [hlog_sq]; ring
    have h2 : (1 / 2 : ℝ) * (r ^ 2 - r₀ ^ 2) +
        (β / 2 * (r - a) ^ 2 - β / 2 * (r₀ - a) ^ 2) =
        (1 + β) / 2 * (r - r₀) ^ 2 + b * (r / r₀ - 1) := by
      have h3 : (1 / 2 : ℝ) * (r ^ 2 - r₀ ^ 2) +
          (β / 2 * (r - a) ^ 2 - β / 2 * (r₀ - a) ^ 2) =
          (1 + β) / 2 * (r ^ 2 - r₀ ^ 2) - β * a * (r - r₀) := by ring
      rw [h3, hba]; field_simp [hr₀pos.ne']; ring
    have hkl : 0 ≤ b * (r / r₀ - 1 - Real.log (r / r₀)) := mul_nonneg hbpos.le (by linarith)
    linarith

private theorem ipm_radial_min {β b a r : ℝ} (hβ : 0 < β) (hb : 0 ≤ b) (ha : 0 ≤ a)
    (hr : 0 ≤ r) (hP : 0 < b → r ≠ 0) :
    (1 / 2 : ℝ) * ((ipmProxRadius β b a) ^ 2 - b * Real.log ((ipmProxRadius β b a) ^ 2)) +
      β / 2 * (ipmProxRadius β b a - a) ^ 2 ≤
    (1 / 2 : ℝ) * (r ^ 2 - b * Real.log (r ^ 2)) + β / 2 * (r - a) ^ 2 := by
  have hnn : 0 ≤ (1 + β) / 2 * (r - ipmProxRadius β b a) ^ 2 := by positivity
  linarith [ipm_radial_diff_ge hβ hb ha hr hP]

/-- For `β > 0`, nonnegative `f`, and `‖c‖ = 1`, `proxIPM f β c z` minimizes the extended-real IPM
proximal problem. -/
theorem proxIPM_mem_complexProxSet [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ} (hβ : 0 < β)
    (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1) (z : EuclideanSpace ℂ ι) :
    proxIPM f β c z ∈ complexProxSet (ipmERealObj f) β z := by
  rw [proxIPM_def]
  refine mem_complexProxSet_of_radial_min_guarded
    (φ := fun t s ↦ (1 / 2 : ℝ) * (s ^ 2 - f t * Real.log (s ^ 2)))
    (P := fun t s ↦ 0 < f t → s ≠ 0) hβ.le hc
    (fun t ↦ by rw [ipmProxRadius_def]; positivity)
    (fun t hft ↦ (ipmProxRadius_pos hβ hft (norm_nonneg _)).ne')
    (fun x hx ↦ by
      rw [ipmERealObj_eq_coe_of_forall (fun t hft ↦ norm_ne_zero_iff.mp (hx t hft)),
        ipmObj_eq_sum, Finset.mul_sum])
    (fun x hx ↦ by
      rw [ipmERealObj_eq_top_iff]
      push Not at hx; rcases hx with ⟨t, hft, hnt⟩; exact ⟨t, hft, norm_eq_zero.mp hnt⟩)
    (fun t s hs hPs ↦ ipm_radial_min hβ (hf t) (norm_nonneg _) hs hPs)

/-- Uniqueness of the IPM proximal minimizer when every coordinate satisfies `z t ≠ 0 ∨ f t = 0`.
-/
theorem eq_proxIPM_of_mem_complexProxSet [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ}
    {z x : EuclideanSpace ℂ ι} (hβ : 0 < β) (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1)
    (hz : ∀ t, z t ≠ 0 ∨ f t = 0) (hx : x ∈ complexProxSet (ipmERealObj f) β z) :
    x = proxIPM f β c z := by
  set x₀ : EuclideanSpace ℂ ι := proxIPM f β c z
  have hx₀ := proxIPM_mem_complexProxSet hβ hf hc z
  have hle1 := (mem_complexProxSet_iff.mp hx) x₀
  have hle2 := (mem_complexProxSet_iff.mp hx₀) x
  have hx₀_ne : ∀ t, 0 < f t → x₀ t ≠ 0 := fun t hft ↦ by
    rw [← norm_ne_zero_iff, proxIPM_apply,
      norm_mul_unitPhase hc (by rw [ipmProxRadius_def]; positivity)]
    exact (ipmProxRadius_pos hβ hft (norm_nonneg _)).ne'
  have hx₀_obj : ipmERealObj f x₀ = (ipmObj f x₀ : EReal) := ipmERealObj_eq_coe_of_forall hx₀_ne
  have hx_ne : ∀ t, 0 < f t → x t ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have htop : ipmERealObj f x = ⊤ := (ipmERealObj_eq_top_iff f x).mpr hnot
    rw [htop, hx₀_obj, ← EReal.coe_add, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hle1
    exact EReal.coe_ne_top _ (top_le_iff.mp hle1)
  have hx_obj : ipmERealObj f x = (ipmObj f x : EReal) := ipmERealObj_eq_coe_of_forall hx_ne
  rw [hx_obj, hx₀_obj, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle1 hle2
  have heq : ipmObj f x + β / 2 * ‖x - z‖ ^ 2 = ipmObj f x₀ + β / 2 * ‖x₀ - z‖ ^ 2 :=
    le_antisymm hle1 hle2
  set r₀ : ι → ℝ := fun t ↦ ipmProxRadius β (f t) ‖z t‖
  have hr₀ : ∀ t, 0 ≤ r₀ t := fun t ↦ by dsimp only [r₀]; rw [ipmProxRadius_def]; positivity
  let radDiff : ι → ℝ := fun t ↦
    ((1 / 2 : ℝ) * (‖x t‖ ^ 2 - f t * Real.log (‖x t‖ ^ 2)) + β / 2 * (‖x t‖ - ‖z t‖) ^ 2) -
      ((1 / 2 : ℝ) * ((r₀ t) ^ 2 - f t * Real.log ((r₀ t) ^ 2)) + β / 2 * (r₀ t - ‖z t‖) ^ 2)
  have hdiff_eq : (ipmObj f x + β / 2 * ‖x - z‖ ^ 2) - (ipmObj f x₀ + β / 2 * ‖x₀ - z‖ ^ 2) =
      ∑ t, (radDiff t + β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2)) := by
    rw [ipmObj_eq_sum, ipmObj_eq_sum, EuclideanSpace.norm_sq_eq (x - z),
      EuclideanSpace.norm_sq_eq (x₀ - z)]
    simp only [PiLp.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hx₀t : ‖x₀ t‖ = r₀ t := norm_mul_unitPhase hc (hr₀ t) (z t)
    have hx₀sub : ‖x₀ t - z t‖ ^ 2 = (r₀ t - ‖z t‖) ^ 2 :=
      norm_mul_unitPhase_sub_sq hc (hr₀ t) (z t)
    dsimp only [radDiff]
    rw [hx₀t, hx₀sub]
    ring
  have hrad_nn : ∀ t, 0 ≤ radDiff t := fun t ↦
    le_trans (by positivity)
      (ipm_radial_diff_ge hβ (hf t) (norm_nonneg _) (norm_nonneg _)
        (fun hft ↦ norm_ne_zero_iff.mpr (hx_ne t hft)))
  have hnn : ∀ t ∈ Finset.univ,
      0 ≤ radDiff t + β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) := fun t _ ↦
    add_nonneg (hrad_nn t)
      (mul_nonneg (by linarith) (sub_nonneg.mpr (norm_sub_ge_norm_sub_norm (x t) (z t))))
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp (by linarith)
  ext t
  have ht := hall t (Finset.mem_univ t)
  have h1 : 0 ≤ radDiff t := hrad_nn t
  have h2 : 0 ≤ β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) :=
    mul_nonneg (by linarith) (sub_nonneg.mpr (norm_sub_ge_norm_sub_norm (x t) (z t)))
  have hrad0 : radDiff t = 0 := by linarith
  have hsq_le := ipm_radial_diff_ge (r := ‖x t‖) hβ (hf t) (norm_nonneg (z t)) (norm_nonneg (x t))
    (fun hft ↦ norm_ne_zero_iff.mpr (hx_ne t hft))
  have hsq_nn : 0 ≤ (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 := by positivity
  have hsq0 : (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 = 0 := by
    change (1 + β) / 2 * (‖x t‖ - r₀ t) ^ 2 ≤ radDiff t at hsq_le
    linarith
  have hnorm_eq : ‖x t‖ = r₀ t := by
    have h0 : (‖x t‖ - r₀ t) ^ 2 = 0 := (mul_eq_zero.mp hsq0).resolve_left (by positivity)
    linarith [sq_eq_zero_iff.mp h0]
  rw [proxIPM_apply]
  have halign : z t ≠ 0 → x t = (r₀ t : ℂ) * unitPhase c (z t) := fun hzt ↦ by
    by_contra hne
    have hgt := norm_sub_gt_norm_sub_norm (c := c) hzt (by rwa [hnorm_eq])
    have hpos : 0 < β / 2 * (‖x t - z t‖ ^ 2 - (‖x t‖ - ‖z t‖) ^ 2) :=
      mul_pos (by linarith) (sub_pos.mpr hgt)
    linarith
  rcases hz t with hzt | hft
  · exact halign hzt
  · by_cases hzt : z t = 0
    · have hr0 : r₀ t = 0 := by
        simp [r₀, ipmProxRadius_def, hft, hzt]
      change x t = (r₀ t : ℂ) * unitPhase c (z t)
      rw [norm_eq_zero.mp (hnorm_eq.trans hr0), hr0, Complex.ofReal_zero, zero_mul]
    · exact halign hzt

/-- When every coordinate satisfies `z t ≠ 0 ∨ f t = 0`, the IPM proximal set is a singleton. -/
theorem complexProxSet_ipm_eq_singleton [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ} (hβ : 0 < β)
    (hf : ∀ t, 0 ≤ f t) (hc : ‖c‖ = 1) {z : EuclideanSpace ℂ ι} (hz : ∀ t, z t ≠ 0 ∨ f t = 0) :
    complexProxSet (ipmERealObj f) β z = {proxIPM f β c z} := by
  ext x
  simp only [Set.mem_singleton_iff]
  exact ⟨eq_proxIPM_of_mem_complexProxSet hβ hf hc hz,
    fun h ↦ h ▸ proxIPM_mem_complexProxSet hβ hf hc z⟩

/-- When every coordinate of `z` is nonzero, `proxIPM` is independent of the fallback phase `c`.
-/
theorem proxIPM_indep_of_phase (f : ι → ℝ) (β : ℝ) (c₁ c₂ : ℂ) {z : EuclideanSpace ℂ ι}
    (hz : ∀ t, z t ≠ 0) : proxIPM f β c₁ z = proxIPM f β c₂ z := by
  ext t
  simp only [proxIPM_apply, unitPhase_of_ne_zero _ (hz t)]

/-! #### 3.3 IGM Cubic Solver, Proximal Mapping, and Erratum 2 -/

/-- Signed real cube root on `ℝ`, satisfying `(realCbrt x) ^ 3 = x`. -/
def realCbrt (x : ℝ) : ℝ := if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3))

/-- Defining formula for `realCbrt`. -/
theorem realCbrt_def (x : ℝ) :
    realCbrt x = if 0 ≤ x then x ^ ((1 : ℝ) / 3) else -((-x) ^ ((1 : ℝ) / 3)) := (rfl)

/-- `(realCbrt x) ^ 3 = x` for every `x : ℝ`. -/
@[simp, grind =]
theorem realCbrt_cube (x : ℝ) : (realCbrt x) ^ 3 = x := by
  rw [realCbrt_def]
  split_ifs with hx
  · rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  · have hnx : 0 ≤ -x := by linarith
    have hc : ((-x) ^ ((1 : ℝ) / 3)) ^ 3 = -x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hnx]; norm_num
    calc (-((-x) ^ ((1 : ℝ) / 3))) ^ 3 = -(((-x) ^ ((1 : ℝ) / 3)) ^ 3) := by ring
      _ = x := by rw [hc, neg_neg]

private theorem pow_three_strictMono : StrictMono (fun t : ℝ ↦ t ^ 3) :=
  Odd.strictMono_pow (by decide : Odd 3)

/-- `realCbrt x = y` if and only if `y ^ 3 = x`. -/
theorem realCbrt_eq_iff {x y : ℝ} : realCbrt x = y ↔ y ^ 3 = x :=
  ⟨fun h ↦ h ▸ realCbrt_cube x,
    fun h ↦ pow_three_strictMono.injective (by rw [realCbrt_cube, h])⟩

/-- `realCbrt` is an odd function. -/
@[simp, grind =]
theorem realCbrt_neg (x : ℝ) : realCbrt (-x) = -realCbrt x := by
  rw [realCbrt_eq_iff]; calc (-realCbrt x) ^ 3 = -((realCbrt x) ^ 3) := by ring
    _ = -x := by rw [realCbrt_cube]

/-- `realCbrt` is order-preserving on `ℝ`. -/
theorem realCbrt_le_realCbrt_iff {x y : ℝ} : realCbrt x ≤ realCbrt y ↔ x ≤ y := by
  rw [← pow_three_strictMono.le_iff_le, realCbrt_cube, realCbrt_cube]

/-- `realCbrt` is multiplicative on `ℝ`. -/
theorem realCbrt_mul (x y : ℝ) : realCbrt (x * y) = realCbrt x * realCbrt y := by
  rw [realCbrt_eq_iff, mul_pow, realCbrt_cube, realCbrt_cube]

/-- Cardano discriminant `D = (β / 2 - f) ^ 3 / 27 + β ^ 2 * a ^ 2 / 16` for the IGM cubic. -/
def igmDisc (β f a : ℝ) : ℝ := ((β / 2 - f) ^ 3) / 27 + β ^ 2 * a ^ 2 / 16

/-- Defining formula for `igmDisc`. -/
theorem igmDisc_def (β f a : ℝ) :
    igmDisc β f a = ((β / 2 - f) ^ 3) / 27 + β ^ 2 * a ^ 2 / 16 := (rfl)

/-- Trigonometric parameter `θ = β * a / (4 * √((f - β / 2) ^ 3 / 27))` for the `D < 0` branch. -/
def igmTheta (β f a : ℝ) : ℝ := β * a / (4 * Real.sqrt (((f - β / 2) ^ 3) / 27))

/-- Defining formula for `igmTheta`. -/
theorem igmTheta_def (β f a : ℝ) :
    igmTheta β f a = β * a / (4 * Real.sqrt (((f - β / 2) ^ 3) / 27)) := (rfl)

/-- Repaired closed-form root of `2 r ^ 3 + (β - 2 f) r - β a = 0`, using `cos (arccos θ / 3)` in
the `igmDisc β f a < 0` branch. -/
def igmRadius (β f a : ℝ) : ℝ :=
  if 0 ≤ igmDisc β f a then
    realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a)) +
      realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
  else
    2 * Real.sqrt ((f - β / 2) / 3) * Real.cos (Real.arccos (igmTheta β f a) / 3)

/-- Defining formula for `igmRadius`. -/
theorem igmRadius_def (β f a : ℝ) :
    igmRadius β f a =
      if 0 ≤ igmDisc β f a then
        realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a)) +
          realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
      else
        2 * Real.sqrt ((f - β / 2) / 3) * Real.cos (Real.arccos (igmTheta β f a) / 3) := (rfl)

private theorem igm_neg_disc_aux {β f a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a)
    (hD : igmDisc β f a < 0) :
    0 < f - β / 2 ∧ 0 ≤ igmTheta β f a ∧ igmTheta β f a ≤ 1 ∧
      Real.sqrt 3 / 2 ≤ Real.cos (Real.arccos (igmTheta β f a) / 3) := by
  rw [igmDisc_def] at hD
  have hsq_nn : 0 ≤ β ^ 2 * a ^ 2 / 16 := by positivity
  have hc_pos : 0 < f - β / 2 := by
    by_contra hle; push Not at hle
    have : 0 ≤ (β / 2 - f) ^ 3 := pow_nonneg (by linarith) 3; linarith
  have hc3_pos : 0 < ((f - β / 2) ^ 3) / 27 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (((f - β / 2) ^ 3) / 27) := Real.sqrt_pos.mpr hc3_pos
  have hθ_nn : 0 ≤ igmTheta β f a := by rw [igmTheta_def]; positivity
  have hba_lt : (β * a / 4) ^ 2 < ((f - β / 2) ^ 3) / 27 := by
    have hneg : -((β / 2 - f) ^ 3) = (f - β / 2) ^ 3 := by ring
    nlinarith
  have hba_le : β * a / 4 ≤ Real.sqrt (((f - β / 2) ^ 3) / 27) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ β * a / 4)]; exact Real.sqrt_le_sqrt hba_lt.le
  have hθ_le : igmTheta β f a ≤ 1 := by rw [igmTheta_def, div_le_one (by positivity)]; linarith
  have harccos_nn : 0 ≤ Real.arccos (igmTheta β f a) := Real.arccos_nonneg _
  have harccos_le : Real.arccos (igmTheta β f a) ≤ Real.pi / 2 :=
    Real.arccos_le_pi_div_two.mpr hθ_nn
  have hα_le : Real.arccos (igmTheta β f a) / 3 ≤ Real.pi / 6 := by linarith
  have hpi_le : Real.pi / 6 ≤ Real.pi := by linarith [Real.pi_pos]
  have hcos_ge := Real.strictAntiOn_cos.antitoneOn
    ⟨by linarith, hα_le.trans hpi_le⟩ ⟨by positivity, hpi_le⟩ hα_le
  rw [Real.cos_pi_div_six] at hcos_ge
  exact ⟨hc_pos, hθ_nn, hθ_le, hcos_ge⟩

/-- For `β ≥ 0` and `a ≥ 0`, `igmRadius β f a ≥ 0`. -/
theorem igmRadius_nonneg {β f a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) : 0 ≤ igmRadius β f a := by
  rw [igmRadius_def]
  split_ifs with hD
  · have hba : 0 ≤ β * a / 4 := by positivity
    have hcbrt := realCbrt_le_realCbrt_iff.mpr (show -(β * a / 4 - Real.sqrt (igmDisc β f a)) ≤
      β * a / 4 + Real.sqrt (igmDisc β f a) by linarith)
    rw [realCbrt_neg] at hcbrt; linarith
  · push Not at hD
    obtain ⟨hc_pos, _, _, hcos_ge⟩ := igm_neg_disc_aux hβ ha hD
    have hcos_nn : 0 ≤ Real.cos (Real.arccos (igmTheta β f a) / 3) :=
      le_trans (by positivity) hcos_ge
    positivity

private theorem igm_cardano_prod {β f a : ℝ} (hD : 0 ≤ igmDisc β f a) :
    realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a)) *
      realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a)) = (f - β / 2) / 3 := by
  refine pow_three_strictMono.injective ?_
  rw [mul_pow, realCbrt_cube, realCbrt_cube]
  have hDsq : Real.sqrt (igmDisc β f a) ^ 2 = igmDisc β f a := Real.sq_sqrt hD
  have hdisc := igmDisc_def β f a
  nlinarith [hDsq, hdisc]

/-- For `β ≥ 0` and `a ≥ 0`, `igmRadius β f a` solves `2 * r ^ 3 + (β - 2 * f) * r - β * a = 0`. -/
theorem igmRadius_cubic_eq_zero {β f a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    2 * (igmRadius β f a) ^ 3 + (β - 2 * f) * igmRadius β f a - β * a = 0 := by
  rw [igmRadius_def]
  split_ifs with hD
  · set u := realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a))
    set v := realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
    have hu3 : u ^ 3 = β * a / 4 + Real.sqrt (igmDisc β f a) := realCbrt_cube _
    have hv3 : v ^ 3 = β * a / 4 - Real.sqrt (igmDisc β f a) := realCbrt_cube _
    have huv : u * v = (f - β / 2) / 3 := igm_cardano_prod hD
    calc 2 * (u + v) ^ 3 + (β - 2 * f) * (u + v) - β * a
        = 2 * (u ^ 3 + v ^ 3 + 3 * (u * v) * (u + v)) + (β - 2 * f) * (u + v) - β * a := by ring
      _ = 2 * ((β * a / 4 + Real.sqrt (igmDisc β f a)) + (β * a / 4 - Real.sqrt (igmDisc β f a)) +
            3 * ((f - β / 2) / 3) * (u + v)) + (β - 2 * f) * (u + v) - β * a := by
          rw [hu3, hv3, huv]
      _ = 0 := by ring
  · push Not at hD
    obtain ⟨hc_pos, hθ_nn, hθ_le, _⟩ := igm_neg_disc_aux hβ ha hD
    set c := f - β / 2
    set α := Real.arccos (igmTheta β f a) / 3
    set s := Real.sqrt (c / 3)
    have hs_sq : s ^ 2 = c / 3 := Real.sq_sqrt (by positivity)
    have hs3 : Real.sqrt (c ^ 3 / 27) = (c / 3) * s := by
      rw [show c ^ 3 / 27 = (c / 3) ^ 2 * (c / 3) by ring, Real.sqrt_mul (sq_nonneg _),
        Real.sqrt_sq (by positivity)]
    have htriple : 4 * Real.cos α ^ 3 - 3 * Real.cos α = igmTheta β f a := by
      rw [← Real.cos_three_mul, show 3 * α = Real.arccos (igmTheta β f a) by dsimp only [α]; ring,
        Real.cos_arccos (by linarith) hθ_le]
    have hsqrt_ne : Real.sqrt (c ^ 3 / 27) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hba : 4 * ((c / 3) * s) * igmTheta β f a = β * a := by
      rw [← hs3, igmTheta_def]
      exact mul_div_cancel₀ (β * a) (mul_ne_zero four_ne_zero hsqrt_ne)
    calc 2 * (2 * s * Real.cos α) ^ 3 + (β - 2 * f) * (2 * s * Real.cos α) - β * a
        = 4 * (s ^ 2 * s) * (4 * Real.cos α ^ 3 - 3 * Real.cos α) +
            (12 * s ^ 2 + 2 * (β - 2 * f)) * s * Real.cos α - β * a := by ring
      _ = 4 * ((c / 3) * s) * igmTheta β f a +
            (12 * (c / 3) + 2 * (β - 2 * f)) * s * Real.cos α - β * a := by rw [hs_sq, htriple]
      _ = β * a + 0 - β * a := by
          rw [hba, show 12 * (c / 3) + 2 * (β - 2 * f) = 0 by dsimp only [c]; ring, zero_mul,
            zero_mul]
      _ = 0 := by ring

private theorem igmRadius_second_term_nonneg {β f a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    0 ≤ 2 * (igmRadius β f a) ^ 2 + β - 2 * f := by
  rw [igmRadius_def]
  split_ifs with hD
  · set u := realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a))
    set v := realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
    have hid : 2 * (u + v) ^ 2 + β - 2 * f = (u - v) ^ 2 + u ^ 2 + v ^ 2 := by
      linarith [igm_cardano_prod hD]
    rw [hid]; positivity
  · push Not at hD
    obtain ⟨hc_pos, _, _, hcos_ge⟩ := igm_neg_disc_aux hβ ha hD
    have hcos_sq : 3 / 4 ≤ Real.cos (Real.arccos (igmTheta β f a) / 3) ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity) hcos_ge 2
      have h2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hr_sq : (2 * Real.sqrt ((f - β / 2) / 3) *
        Real.cos (Real.arccos (igmTheta β f a) / 3)) ^ 2 =
        4 * ((f - β / 2) / 3) * Real.cos (Real.arccos (igmTheta β f a) / 3) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring
    nlinarith [hr_sq, hcos_sq, hc_pos]

/-- Global optimality of `igmRadius β f a` for the 1D radial IGM proximal objective over `r ≥ 0`. -/
theorem igmRadius_isMinOn {β f a : ℝ} (hβ : 0 ≤ β) (ha : 0 ≤ a) :
    IsMinOn (fun r ↦ (1 / 2 : ℝ) * (r ^ 2 - f) ^ 2 + β / 2 * (r - a) ^ 2)
      (Set.Ici 0) (igmRadius β f a) := by
  intro r _
  change (1 / 2 : ℝ) * ((igmRadius β f a) ^ 2 - f) ^ 2 + β / 2 * (igmRadius β f a - a) ^ 2 ≤
    (1 / 2 : ℝ) * (r ^ 2 - f) ^ 2 + β / 2 * (r - a) ^ 2
  set r₀ := igmRadius β f a
  have hcubic := igmRadius_cubic_eq_zero (f := f) hβ ha
  have hquad := igmRadius_second_term_nonneg (f := f) hβ ha
  have hdiff :
      ((1 / 2 : ℝ) * (r ^ 2 - f) ^ 2 + β / 2 * (r - a) ^ 2) -
      ((1 / 2 : ℝ) * (r₀ ^ 2 - f) ^ 2 + β / 2 * (r₀ - a) ^ 2) =
      (1 / 2 : ℝ) * (r - r₀) ^ 2 * ((r + r₀) ^ 2 + (2 * r₀ ^ 2 + β - 2 * f)) := by
    have hba : β * a = 2 * r₀ ^ 3 + (β - 2 * f) * r₀ := by linarith
    calc ((1 / 2 : ℝ) * (r ^ 2 - f) ^ 2 + β / 2 * (r - a) ^ 2) -
          ((1 / 2 : ℝ) * (r₀ ^ 2 - f) ^ 2 + β / 2 * (r₀ - a) ^ 2)
        = (1 / 2 : ℝ) * (r ^ 4 - r₀ ^ 4) + (β - 2 * f) / 2 * (r ^ 2 - r₀ ^ 2) -
            (β * a) * (r - r₀) := by ring
      _ = (1 / 2 : ℝ) * (r ^ 4 - r₀ ^ 4) + (β - 2 * f) / 2 * (r ^ 2 - r₀ ^ 2) -
            (2 * r₀ ^ 3 + (β - 2 * f) * r₀) * (r - r₀) := by rw [hba]
      _ = (1 / 2 : ℝ) * (r - r₀) ^ 2 * ((r + r₀) ^ 2 + (2 * r₀ ^ 2 + β - 2 * f)) := by ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * (r - r₀) ^ 2 * ((r + r₀) ^ 2 + (2 * r₀ ^ 2 + β - 2 * f)) := by
    have hsum : 0 ≤ (r + r₀) ^ 2 + (2 * r₀ ^ 2 + β - 2 * f) := by linarith [sq_nonneg (r + r₀)]
    positivity
  linarith

/-- Repaired closed-form proximal mapping for the IGM objective `igmObj f`. -/
def proxIGM (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (igmRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t)

/-- Defining formula for `proxIGM`. -/
theorem proxIGM_def (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) :
    proxIGM f β c z =
      WithLp.toLp 2 fun t ↦ (igmRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

/-- Coordinatewise evaluation of `proxIGM`. -/
@[simp, grind =]
theorem proxIGM_apply (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) (t : ι) :
    proxIGM f β c z t = (igmRadius β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

/-- For `β > 0` and `‖c‖ = 1`, `proxIGM f β c z` is a global minimizer of the IGM proximal
problem. -/
theorem proxIGM_mem_complexProxSet [Fintype ι] {f : ι → ℝ} {β : ℝ} {c : ℂ} (hβ : 0 < β)
    (hc : ‖c‖ = 1) (z : EuclideanSpace ℂ ι) :
    proxIGM f β c z ∈ complexProxSet (fun x ↦ (igmObj f x : EReal)) β z := by
  have hobj : (fun x : EuclideanSpace ℂ ι ↦ (igmObj f x : EReal)) =
      fun x ↦ ((∑ t, (1 / 2 : ℝ) * (‖x t‖ ^ 2 - f t) ^ 2 : ℝ) : EReal) := by
    ext x; rw [igmObj_eq_sum, Finset.mul_sum]
  rw [hobj, proxIGM_def]
  exact mem_complexProxSet_of_radial_min
    (φ := fun t s ↦ (1 / 2 : ℝ) * (s ^ 2 - f t) ^ 2)
    (r := fun t ↦ igmRadius β (f t) ‖z t‖) hβ.le hc
    (fun t ↦ igmRadius_nonneg hβ.le (norm_nonneg _))
    (fun t s hs ↦ igmRadius_isMinOn hβ.le (norm_nonneg _) hs)

/-- When every coordinate of `z` is nonzero, `proxIGM` is independent of the fallback phase `c`.
-/
theorem proxIGM_indep_of_phase (f : ι → ℝ) (β : ℝ) (c₁ c₂ : ℂ) {z : EuclideanSpace ℂ ι}
    (hz : ∀ t, z t ≠ 0) : proxIGM f β c₁ z = proxIGM f β c₂ z := by
  ext t
  simp only [proxIGM_apply, unitPhase_of_ne_zero _ (hz t)]

/-- Literal paper formula for the IGM proximal radius, with `cos (arccos (θ / 3))` in the
`igmDisc β f a < 0` branch. -/
def igmRadiusPaper (β f a : ℝ) : ℝ :=
  if 0 ≤ igmDisc β f a then
    realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a)) +
      realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
  else
    2 * Real.sqrt ((f - β / 2) / 3) * Real.cos (Real.arccos (igmTheta β f a / 3))

/-- Defining formula for `igmRadiusPaper`. -/
theorem igmRadiusPaper_def (β f a : ℝ) :
    igmRadiusPaper β f a =
      if 0 ≤ igmDisc β f a then
        realCbrt (β * a / 4 + Real.sqrt (igmDisc β f a)) +
          realCbrt (β * a / 4 - Real.sqrt (igmDisc β f a))
      else
        2 * Real.sqrt ((f - β / 2) / 3) * Real.cos (Real.arccos (igmTheta β f a / 3)) := (rfl)

/-- Literal paper IGM proximal candidate constructed from `igmRadiusPaper`. -/
def proxIGMPaper (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) : EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun t ↦ (igmRadiusPaper β (f t) ‖z t‖ : ℂ) * unitPhase c (z t)

/-- Defining formula for `proxIGMPaper`. -/
theorem proxIGMPaper_def (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) :
    proxIGMPaper f β c z =
      WithLp.toLp 2 fun t ↦ (igmRadiusPaper β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

/-- Coordinatewise evaluation of `proxIGMPaper`. -/
@[simp, grind =]
theorem proxIGMPaper_apply (f : ι → ℝ) (β : ℝ) (c : ℂ) (z : EuclideanSpace ℂ ι) (t : ι) :
    proxIGMPaper f β c z t = (igmRadiusPaper β (f t) ‖z t‖ : ℂ) * unitPhase c (z t) := (rfl)

/-- Counterexample showing that the literal paper formula `igmRadiusPaper` with
`cos (arccos (θ / 3))` does not minimize the IGM proximal objective: at `β = 1`, `f = 2`, `z = 1`
(`D = -1/16 < 0`), `igmRadiusPaper 1 2 1 = 1/3` gives objective `325/162 > 1/2` at `x = 1`. -/
theorem erratum2_igm_cubic_counterexample :
    let f : Fin 1 → ℝ := fun _ ↦ 2
    let z : EuclideanSpace ℂ (Fin 1) := WithLp.toLp 2 fun _ ↦ (1 : ℂ)
    igmDisc 1 2 1 = -(1 / 16 : ℝ) ∧
      igmRadiusPaper 1 2 1 = 1 / 3 ∧
      igmObj f z + 1 / 2 * ‖z - z‖ ^ 2 <
        igmObj f (proxIGMPaper f 1 1 z) + 1 / 2 * ‖proxIGMPaper f 1 1 z - z‖ ^ 2 ∧
      proxIGMPaper f 1 1 z ∉ complexProxSet (fun x ↦ (igmObj f x : EReal)) 1 z := by
  intro f z
  have hD : igmDisc 1 2 1 = -(1 / 16 : ℝ) := by rw [igmDisc_def]; norm_num
  have hsqrt8 : Real.sqrt (1 / 8 : ℝ) = Real.sqrt (1 / 2) / 2 := by
    rw [show (1 / 8 : ℝ) = (1 / 2 : ℝ) / 2 ^ 2 by norm_num, Real.sqrt_div (by norm_num),
      Real.sqrt_sq (by norm_num)]
  have hsqrt2_pos : 0 < Real.sqrt (1 / 2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hθ_simp : igmTheta 1 2 1 = 1 / (2 * Real.sqrt (1 / 2)) := by
    rw [igmTheta_def, show (((2 : ℝ) - 1 / 2) ^ 3) / 27 = 1 / 8 by norm_num, hsqrt8]
    field_simp [hsqrt2_pos.ne']; ring
  have hθ3_le : igmTheta 1 2 1 / 3 ≤ 1 := by
    rw [hθ_simp]
    have h12 : (1 / 2 : ℝ) ≤ Real.sqrt (1 / 2) := by
      have h := Real.sqrt_le_sqrt (show ((1 / 2 : ℝ) ^ 2) ≤ (1 / 2 : ℝ) by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] at h
    rw [div_div, div_le_one (by positivity)]; linarith
  have hθ3_ge : -1 ≤ igmTheta 1 2 1 / 3 := by
    have : 0 ≤ igmTheta 1 2 1 / 3 := by rw [hθ_simp]; positivity
    linarith
  have hrad : igmRadiusPaper 1 2 1 = 1 / 3 := by
    rw [igmRadiusPaper_def, ite_eq_right (by linarith [hD]), Real.cos_arccos hθ3_ge hθ3_le,
      hθ_simp, show (2 - (1 : ℝ) / 2) / 3 = 1 / 2 by norm_num]
    field_simp [hsqrt2_pos.ne']
  have hprox_coord : ∀ t : Fin 1, proxIGMPaper f 1 1 z t = ((1 / 3 : ℝ) : ℂ) := fun t ↦ by
    rw [proxIGMPaper_apply, show z t = 1 from rfl, norm_one]
    change (igmRadiusPaper 1 2 1 : ℂ) * unitPhase 1 1 = ((1 / 3 : ℝ) : ℂ)
    rw [hrad, unitPhase_of_ne_zero 1 one_ne_zero, norm_one, Complex.ofReal_one, div_one, mul_one]
  have hobj_z : igmObj f z + 1 / 2 * ‖z - z‖ ^ 2 = 1 / 2 := by
    rw [igmObj_eq_sum, sub_self, norm_zero, Fin.sum_univ_one, show z 0 = 1 from rfl,
      show f 0 = 2 from rfl, norm_one]; norm_num
  have hobj_p : igmObj f (proxIGMPaper f 1 1 z) + 1 / 2 * ‖proxIGMPaper f 1 1 z - z‖ ^ 2 =
      325 / 162 := by
    rw [igmObj_eq_sum, EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_one, PiLp.sub_apply, hprox_coord, show z 0 = 1 from rfl]
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num),
      show ((1 / 3 : ℝ) : ℂ) - 1 = (((1 / 3 - 1 : ℝ)) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
    change (1 / 2 : ℝ) * ((1 / 3 : ℝ) ^ 2 - 2) ^ 2 + 1 / 2 * |1 / 3 - 1| ^ 2 = 325 / 162
    norm_num
  refine ⟨hD, hrad, by rw [hobj_z, hobj_p]; norm_num, fun hmem ↦ ?_⟩
  have hle := (mem_complexProxSet_iff.mp hmem) z
  rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
  linarith

end ClosedFormProximal

section Witness

/-- Non-degenerate complex `Fin 2` witness jointly instantiating `HasPoissonPRModel`,
`neg_log_poissonPRLikelihood_eq_ipmMetric`, `proxAGM_mem_complexProxSet`,
`proxIPM_mem_complexProxSet`, and `proxIGM_mem_complexProxSet` in the negative-discriminant
(`igmDisc < 0`) trigonometric branch. -/
theorem metricsAndProximal_witness :
    let A : EuclideanSpace ℂ (Fin 2) → EuclideanSpace ℂ (Fin 2) := id
    let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1 + Complex.I, 2 - Complex.I]
    let y : Fin 2 → ℕ := ![2, 5]
    let f : Fin 2 → ℝ := ![2, 5]
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, Complex.I]
    let P : MeasureTheory.Measure (Fin 2 → ℕ) :=
      MeasureTheory.Measure.pi fun t : Fin 2 ↦ ProbabilityTheory.poissonMeasure (‖A u t‖₊ ^ 2)
    (∀ t, 0 < ‖A u t‖₊ ^ 2) ∧
      HasPoissonPRModel P A u (fun t ω ↦ ω t) ∧
      -Real.log (poissonPRLikelihood (fun t ↦ ‖A u t‖₊ ^ 2) y) =
        2 * ipmMetric (fun t ↦ (‖A u t‖₊ ^ 2 : ℝ)) (fun t ↦ (y t : ℝ)) +
          ∑ t : Fin 2, Real.log ((Nat.factorial (y t) : ℕ) : ℝ) ∧
      proxAGM f 1 1 z ∈ complexProxSet (fun x ↦ (agmObj f x : EReal)) 1 z ∧
      proxIPM f 1 1 z ∈ complexProxSet (ipmERealObj f) 1 z ∧
      proxIGM f 1 1 z ∈ complexProxSet (fun x ↦ (igmObj f x : EReal)) 1 z ∧
      (∀ t, igmDisc 1 (f t) ‖z t‖ < 0) := by
  intro A u y f z P
  have hrate : ∀ t, 0 < ‖A u t‖₊ ^ 2 := fun t ↦ by
    fin_cases t
    · change 0 < ‖(1 : ℂ) + Complex.I‖₊ ^ 2
      have hne : (1 : ℂ) + Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      exact pow_pos (nnNorm_pos.mpr hne) 2
    · change 0 < ‖(2 : ℂ) - Complex.I‖₊ ^ 2
      have hne : (2 : ℂ) - Complex.I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this
      exact pow_pos (nnNorm_pos.mpr hne) 2
  have hf : ∀ t, 0 ≤ f t := fun t ↦ by
    fin_cases t <;> norm_num [f]
  have hz : ∀ t, ‖z t‖ = 1 := fun t ↦ by
    fin_cases t <;> simp [z]
  have hdisc : ∀ t, igmDisc 1 (f t) ‖z t‖ < 0 := fun t ↦ by
    rw [hz t]
    fin_cases t <;> (rw [igmDisc_def]; norm_num [f])
  exact ⟨hrate, hasPoissonPRModel_piMeasure A u,
    neg_log_poissonPRLikelihood_eq_ipmMetric hrate y,
    proxAGM_mem_complexProxSet zero_lt_one hf norm_one z,
    proxIPM_mem_complexProxSet zero_lt_one hf norm_one z,
    proxIGM_mem_complexProxSet zero_lt_one norm_one z,
    hdisc⟩

end Witness

end Papers.arxiv_2211_06619

end

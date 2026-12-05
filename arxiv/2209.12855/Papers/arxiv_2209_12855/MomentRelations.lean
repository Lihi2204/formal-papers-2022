module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valeria Bignozzi, Luca Merlo, Lea Petrella,
   "Inter-order relations between moments of a Student $t$ distribution, with an application to
   $L_p$-quantiles", arXiv:2209.12855, https://arxiv.org/abs/2209.12855v1. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import TauCeti.Probability.Distributions.HalfStudentT.Moments
public import TauCeti.Probability.Distributions.StudentT.Basic
public import TauCeti.Probability.Distributions.StudentT.Moments

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Inter-Order Moment Relations for Student $t$ Distributions

This module formalizes Sections 2 and 3 of Bignozzi, Merlo, and Petrella
(arXiv:2209.12855) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2209_12855.shiftedMoment`,
  `Papers.arxiv_2209_12855.upperPartialMoment`,
  `Papers.arxiv_2209_12855.lowerPartialMoment`: shifted complete, upper partial, and lower
  partial moments of order `k` about a threshold `m`, together with ray-integral,
  `PosPart`/`NegPart`, law-invariance, reflection-symmetry, decomposition, and positivity APIs.
* `Papers.arxiv_2209_12855.rawMoment_studentT`,
  `Papers.arxiv_2209_12855.rawMoment_studentTMeasure`: closed-form raw moments of Student $t$.
* `Papers.arxiv_2209_12855.shiftedMoment_studentT`,
  `Papers.arxiv_2209_12855.shiftedMoment_studentT_zero`: closed-form shifted complete moments
  via terminating `₂F₁` hypergeometric polynomials and specialization at `m = 0`.
* `Papers.arxiv_2209_12855.momentScaleFactor`: deterministic ratio
  `(m ^ 2 + n) ^ ((n - 2 * j + 1) / 2)` and its evenness, strict convexity for `2 * j ≤ n`,
  local strict concavity, and global extrema at `0`.
* `Papers.arxiv_2209_12855.upperPartialMoment_studentT_sub`,
  `Papers.arxiv_2209_12855.lowerPartialMoment_studentT_sub`,
  `Papers.arxiv_2209_12855.shiftedMoment_studentT_sub_of_odd`,
  `Papers.arxiv_2209_12855.shiftedMoment_studentT_sub_of_even`,
  `Papers.arxiv_2209_12855.rawMoment_studentT_sub`: inter-order relations linking moments of
  order `n - j` to moments of order `j - 1` for `1 ≤ j ≤ n`.

## Source correspondence

* Section 2 (`\eqref{eq:uppermom}`, `\eqref{eq:lowermom}`): `shiftedMoment`,
  `upperPartialMoment`, `lowerPartialMoment`, `upperPartialMoment_eq_setIntegral_map`,
  `lowerPartialMoment_eq_setIntegral_map`, `lowerPartialMoment_eq_neg_one_pow_mul_setIntegral_map`,
  `shiftedMoment_eq_upper_add_lower`.
* Section 3 (`\eqref{eq:rawmoments}`): `rawMoment_studentTMeasure`, `rawMoment_studentT`.
* Proposition 3.1 (`\label{Moments}`, `\eqref{eq:cenmom}`) & Remark 3.2:
  `shiftedMoment_studentTMeasure`, `shiftedMoment_studentT`, `shiftedMoment_studentT_zero`,
  `shiftedMoment_studentT_even_eq_sum`, `shiftedMoment_studentT_odd_eq_sum`.
* Lemma 3.3, Theorem 3.6, & Corollary 3.7: `upperPartialMoment_studentTMeasure_sub`,
  `upperPartialMoment_studentT_sub`, `lowerPartialMoment_studentTMeasure_sub`,
  `lowerPartialMoment_studentT_sub`.
* Theorem 3.4 & Remark 3.5 (`\eqref{eq:cenmom2}`):
  `shiftedMoment_studentT_sub_of_odd`, `shiftedMoment_studentT_sub_of_even`,
  `rawMoment_studentT_sub_of_odd`, `rawMoment_studentT_sub_even_even`,
  `rawMoment_studentT_sub_other`, `rawMoment_studentT_sub`.
* Figure 1: `momentScaleFactor_neg`,
  `momentScaleFactor_eq_one_of_two_mul_sub_one`, `strictConvexOn_momentScaleFactor`,
  `momentScaleFactor_strictMin_at_zero`, `momentScaleFactor_strictMax_at_zero`,
  `strictConcaveOn_momentScaleFactor_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal Nat

namespace Papers.arxiv_2209_12855

/-! ### 1. Shifted Complete and Partial Moments -/
section PartialMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ} {m : ℝ} {k : ℕ}

/-- Shifted complete moment of order `k` of `Y` about `m` under `P`: `∫ ω, (Y ω - m) ^ k ∂P`. -/
def shiftedMoment (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) : ℝ :=
  ∫ ω, (Y ω - m) ^ k ∂P

/-- Upper partial moment of order `k` of `Y` about `m` under `P`:
`∫ ω in {ω | m < Y ω}, (Y ω - m) ^ k ∂P`. -/
def upperPartialMoment (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) : ℝ :=
  ∫ ω in {ω | m < Y ω}, (Y ω - m) ^ k ∂P

/-- Lower partial moment of order `k` of `Y` about `m` under `P`:
`∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ k ∂P`. -/
def lowerPartialMoment (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) : ℝ :=
  ∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ k ∂P

/-- Definitional unfolding of `shiftedMoment`. -/
theorem shiftedMoment_def (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) :
    shiftedMoment Y P m k = ∫ ω, (Y ω - m) ^ k ∂P := rfl

/-- Definitional unfolding of `upperPartialMoment`. -/
theorem upperPartialMoment_def (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) :
    upperPartialMoment Y P m k = ∫ ω in {ω | m < Y ω}, (Y ω - m) ^ k ∂P := rfl

/-- Definitional unfolding of `lowerPartialMoment`. -/
theorem lowerPartialMoment_def (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) (k : ℕ) :
    lowerPartialMoment Y P m k = ∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ k ∂P := rfl

/-- The zeroth-order shifted complete moment on a probability space equals `1`. -/
@[simp, grind =]
theorem shiftedMoment_zero_order [IsProbabilityMeasure P] (Y : Ω → ℝ) (m : ℝ) :
    shiftedMoment Y P m 0 = 1 := by
  simp [shiftedMoment_def]

/-- The zeroth-order upper partial moment equals the tail probability `P.real {ω | m < Y ω}`. -/
@[simp, grind =]
theorem upperPartialMoment_zero_order (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    upperPartialMoment Y P m 0 = P.real {ω | m < Y ω} := by
  simp [upperPartialMoment_def]

/-- The zeroth-order lower partial moment equals `P.real {ω | Y ω ≤ m}`. -/
@[simp, grind =]
theorem lowerPartialMoment_zero_order (Y : Ω → ℝ) (P : Measure Ω) (m : ℝ) :
    lowerPartialMoment Y P m 0 = P.real {ω | Y ω ≤ m} := by
  simp [lowerPartialMoment_def]

/-- Upper partial moments of an a.e.-measurable random variable are nonnegative. -/
theorem upperPartialMoment_nonneg (hY : AEMeasurable Y P) (m : ℝ) (k : ℕ) :
    0 ≤ upperPartialMoment Y P m k := by
  have hmeas : NullMeasurableSet {ω | m < Y ω} P :=
    nullMeasurableSet_lt aemeasurable_const hY
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_mem₀ hmeas] with ω hω
  exact pow_nonneg (sub_pos.mpr hω).le k

/-- Lower partial moments of an a.e.-measurable random variable are nonnegative. -/
theorem lowerPartialMoment_nonneg (hY : AEMeasurable Y P) (m : ℝ) (k : ℕ) :
    0 ≤ lowerPartialMoment Y P m k := by
  have hmeas : NullMeasurableSet {ω | Y ω ≤ m} P :=
    nullMeasurableSet_le hY aemeasurable_const
  refine setIntegral_nonneg_of_ae_restrict ?_
  filter_upwards [ae_restrict_mem₀ hmeas] with ω hω
  exact pow_nonneg (sub_nonneg.mpr hω) k

/-- For positive integer orders `1 ≤ k`, the upper partial moment equals
`∫ ω, (Y ω - m)⁺ ^ k ∂P`. -/
theorem upperPartialMoment_eq_integral_posPart_pow (hY : AEMeasurable Y P) (hk : 1 ≤ k) :
    upperPartialMoment Y P m k = ∫ ω, (Y ω - m)⁺ ^ k ∂P := by
  have hk0 : k ≠ 0 := by omega
  have hmeas : NullMeasurableSet {ω | m < Y ω} P :=
    nullMeasurableSet_lt aemeasurable_const hY
  rw [upperPartialMoment_def]
  have hcongr : ∫ ω in {ω | m < Y ω}, (Y ω - m) ^ k ∂P =
      ∫ ω in {ω | m < Y ω}, (Y ω - m)⁺ ^ k ∂P :=
    setIntegral_congr_fun₀ hmeas fun ω hω ↦ by
      rw [posPart_eq_self.mpr (sub_pos.mpr hω).le]
  rw [hcongr]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ ?_
  have hle : Y ω - m ≤ 0 := sub_nonpos.mpr (not_lt.mp hω)
  rw [posPart_eq_zero.mpr hle, zero_pow hk0]

/-- For positive integer orders `1 ≤ k`, the lower partial moment equals
`∫ ω, (Y ω - m)⁻ ^ k ∂P`. -/
theorem lowerPartialMoment_eq_integral_negPart_pow (hY : AEMeasurable Y P) (hk : 1 ≤ k) :
    lowerPartialMoment Y P m k = ∫ ω, (Y ω - m)⁻ ^ k ∂P := by
  have hk0 : k ≠ 0 := by omega
  have hmeas : NullMeasurableSet {ω | Y ω ≤ m} P :=
    nullMeasurableSet_le hY aemeasurable_const
  rw [lowerPartialMoment_def]
  have hcongr : ∫ ω in {ω | Y ω ≤ m}, (m - Y ω) ^ k ∂P =
      ∫ ω in {ω | Y ω ≤ m}, (Y ω - m)⁻ ^ k ∂P :=
    setIntegral_congr_fun₀ hmeas fun ω hω ↦ by
      rw [negPart_eq_neg.mpr (sub_nonpos.mpr hω), neg_sub]
  rw [hcongr]
  refine setIntegral_eq_integral_of_forall_compl_eq_zero fun ω hω ↦ ?_
  have hge : 0 ≤ Y ω - m := sub_nonneg.mpr (not_le.mp hω).le
  rw [negPart_eq_zero.mpr hge, zero_pow hk0]

/-- Shifted complete moments depend only on the law of the random variable. -/
theorem shiftedMoment_eq_of_hasLaw {μ : Measure ℝ}
    (hY : HasLaw Y μ P) (m : ℝ) (k : ℕ) :
    shiftedMoment Y P m k = shiftedMoment id μ m k := by
  rw [shiftedMoment_def, shiftedMoment_def, ← hY.map_eq,
    integral_map hY.aemeasurable (by fun_prop)]
  rfl

/-- Upper partial moments depend only on the law of the random variable. -/
theorem upperPartialMoment_eq_of_hasLaw {μ : Measure ℝ}
    (hY : HasLaw Y μ P) (m : ℝ) (k : ℕ) :
    upperPartialMoment Y P m k = upperPartialMoment id μ m k := by
  rw [upperPartialMoment_def, upperPartialMoment_def]
  change ∫ ω in Y ⁻¹' Ioi m, (Y ω - m) ^ k ∂P = ∫ y in Ioi m, (y - m) ^ k ∂μ
  rw [← hY.map_eq, setIntegral_map measurableSet_Ioi (by fun_prop) hY.aemeasurable]

/-- Lower partial moments depend only on the law of the random variable. -/
theorem lowerPartialMoment_eq_of_hasLaw {μ : Measure ℝ}
    (hY : HasLaw Y μ P) (m : ℝ) (k : ℕ) :
    lowerPartialMoment Y P m k = lowerPartialMoment id μ m k := by
  rw [lowerPartialMoment_def, lowerPartialMoment_def]
  change ∫ ω in Y ⁻¹' Iic m, (m - Y ω) ^ k ∂P = ∫ y in Iic m, (m - y) ^ k ∂μ
  rw [← hY.map_eq, setIntegral_map measurableSet_Iic (by fun_prop) hY.aemeasurable]

/-- Ray-integral presentation of `upperPartialMoment` over `(m, +∞)` under `P.map Y`. -/
theorem upperPartialMoment_eq_setIntegral_map (hY : AEMeasurable Y P) (m : ℝ) (k : ℕ) :
    upperPartialMoment Y P m k = ∫ y in Ioi m, (y - m) ^ k ∂(P.map Y) := by
  rw [upperPartialMoment_def]
  change ∫ ω in Y ⁻¹' Ioi m, (Y ω - m) ^ k ∂P = ∫ y in Ioi m, (y - m) ^ k ∂(P.map Y)
  rw [setIntegral_map measurableSet_Ioi (by fun_prop) hY]

/-- Ray-integral presentation of `lowerPartialMoment` over `(-∞, m]` under `P.map Y`. -/
theorem lowerPartialMoment_eq_setIntegral_map (hY : AEMeasurable Y P) (m : ℝ) (k : ℕ) :
    lowerPartialMoment Y P m k = ∫ y in Iic m, (m - y) ^ k ∂(P.map Y) := by
  rw [lowerPartialMoment_def]
  change ∫ ω in Y ⁻¹' Iic m, (m - Y ω) ^ k ∂P = ∫ y in Iic m, (m - y) ^ k ∂(P.map Y)
  rw [setIntegral_map measurableSet_Iic (by fun_prop) hY]

/-- Signed ray-integral presentation of `lowerPartialMoment`:
`lowerPartialMoment Y P m k = (-1) ^ k * ∫ y in (-∞, m], (y - m) ^ k ∂(P.map Y)`. -/
theorem lowerPartialMoment_eq_neg_one_pow_mul_setIntegral_map (hY : AEMeasurable Y P)
    (m : ℝ) (k : ℕ) :
    lowerPartialMoment Y P m k = (-1 : ℝ) ^ k * ∫ y in Iic m, (y - m) ^ k ∂(P.map Y) := by
  rw [lowerPartialMoment_eq_setIntegral_map hY, ← integral_const_mul]
  congr 1
  ext y
  rw [show m - y = (-1 : ℝ) * (y - m) by ring, mul_pow]

/-- Decomposition of a finite-order shifted complete moment into upper and lower partial moments:
`shiftedMoment Y P m k = upperPartialMoment Y P m k + (-1) ^ k * lowerPartialMoment Y P m k`. -/
theorem shiftedMoment_eq_upper_add_lower (hY : AEMeasurable Y P)
    (hInt : Integrable (fun ω ↦ (Y ω - m) ^ k) P) :
    shiftedMoment Y P m k =
      upperPartialMoment Y P m k + (-1 : ℝ) ^ k * lowerPartialMoment Y P m k := by
  have hmeas : NullMeasurableSet {ω | m < Y ω} P :=
    nullMeasurableSet_lt aemeasurable_const hY
  have hcompl : {ω | m < Y ω}ᶜ = {ω | Y ω ≤ m} := by
    ext ω
    simp [not_lt]
  have hlow : (-1 : ℝ) ^ k * lowerPartialMoment Y P m k =
      ∫ ω in {ω | Y ω ≤ m}, (Y ω - m) ^ k ∂P := by
    rw [lowerPartialMoment_def, ← integral_const_mul]
    congr 1
    ext ω
    rw [show (Y ω - m) ^ k = (-1 : ℝ) ^ k * (m - Y ω) ^ k by
      rw [← mul_pow]; ring_nf]
  rw [shiftedMoment_def, ← integral_add_compl₀ hmeas hInt, hcompl, upperPartialMoment_def, hlow]

/-- For `1 ≤ k`, reflecting `Y ↦ -Y` turns upper partial moments at `m` into lower partial moments
of `Y` at `-m`. -/
theorem upperPartialMoment_neg_eq_lowerPartialMoment_of_pos (hY : AEMeasurable Y P)
    (hk : 1 ≤ k) (m : ℝ) :
    upperPartialMoment (-Y) P m k = lowerPartialMoment Y P (-m) k := by
  rw [upperPartialMoment_eq_integral_posPart_pow hY.neg hk,
    lowerPartialMoment_eq_integral_negPart_pow hY hk]
  congr 1
  ext ω
  have h : ((-Y) ω - m)⁺ = (Y ω - -m)⁻ := by
    simp only [posPart_def, negPart_def, Pi.neg_apply]
    ring_nf
  rw [h]

/-- If `P {ω | Y ω = -m} = 0`, reflecting `Y ↦ -Y` turns upper partial moments at `m` into lower
partial moments of `Y` at `-m` for every order `k : ℕ`, including `k = 0`. -/
theorem upperPartialMoment_neg_eq_lowerPartialMoment (hY : AEMeasurable Y P)
    (hnull : P {ω | Y ω = -m} = 0) (k : ℕ) :
    upperPartialMoment (-Y) P m k = lowerPartialMoment Y P (-m) k := by
  have hlt : {ω | m < (-Y) ω} = {ω | Y ω < -m} := by
    ext ω
    simp [lt_neg]
  have hle : {ω | Y ω ≤ -m} = {ω | Y ω < -m} ∪ {ω | Y ω = -m} := by
    ext ω
    simp [le_iff_lt_or_eq]
  have hdisj : Disjoint {ω | Y ω < -m} {ω | Y ω = -m} := by
    rw [Set.disjoint_left]
    intro ω h1 h2
    exact (ne_of_lt h1) h2
  have hnull_meas : NullMeasurableSet {ω | Y ω = -m} P :=
    hY.nullMeasurable (measurableSet_singleton (-m))
  have hrestrict : P.restrict {ω | Y ω ≤ -m} = P.restrict {ω | Y ω < -m} := by
    rw [hle, Measure.restrict_union₀ hdisj.aedisjoint hnull_meas]
    simp [Measure.restrict_eq_zero.mpr hnull]
  rw [upperPartialMoment_def, lowerPartialMoment_def, hlt, hrestrict]
  congr 1
  ext ω
  simp only [Pi.neg_apply]
  ring_nf

end PartialMoments

/-! ### 2. Integrability, Symmetry, Positivity, and Raw Moments of Student $t$ -/
section RawMoments

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- Every shifted power `(y - m) ^ k` is integrable under `studentTMeasure n` when `0 < n` and
`(k : ℝ) < n`. -/
theorem integrable_sub_pow_studentTMeasure {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) < n)
    (m : ℝ) :
    Integrable (fun y : ℝ ↦ (y - m) ^ k) (studentTMeasure n) := by
  have hsum : (fun y : ℝ ↦ (y - m) ^ k) = fun y : ℝ ↦
      ∑ i ∈ range (k + 1), ((-m) ^ (k - i) * (k.choose i : ℝ)) * y ^ i := by
    ext y
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum]
  refine integrable_finsetSum (range (k + 1)) fun i hi ↦ ?_
  have hik : (i : ℝ) < n := lt_of_le_of_lt
    (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (mem_range.mp hi))) hk
  exact ((integrable_pow_studentTMeasure_iff hn i).mpr hik).const_mul _

/-- Every shifted power `(Y ω - m) ^ k` is integrable when `Y` has law `studentTMeasure n` and
`(k : ℝ) < n`. -/
theorem integrable_sub_pow_of_hasLaw_studentT {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) < n)
    (hY : HasLaw Y (studentTMeasure n) P) (m : ℝ) :
    Integrable (fun ω ↦ (Y ω - m) ^ k) P := by
  change Integrable ((fun y : ℝ ↦ (y - m) ^ k) ∘ Y) P
  rw [← integrable_map_measure (by fun_prop) hY.aemeasurable, hY.map_eq]
  exact integrable_sub_pow_studentTMeasure hn hk m

/-- Decomposition of shifted moments into partial moments for a Student $t$ variable. -/
theorem shiftedMoment_eq_upper_add_lower_studentT {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) < n)
    (hY : HasLaw Y (studentTMeasure n) P) (m : ℝ) :
    shiftedMoment Y P m k =
      upperPartialMoment Y P m k + (-1 : ℝ) ^ k * lowerPartialMoment Y P m k :=
  shiftedMoment_eq_upper_add_lower hY.aemeasurable
    (integrable_sub_pow_of_hasLaw_studentT hn hk hY m)

/-- Reflection symmetry for partial moments of `studentTMeasure n`:
`lowerPartialMoment id (studentTMeasure n) m k = upperPartialMoment id (studentTMeasure n) (-m) k`.
-/
theorem lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg (n m : ℝ) (k : ℕ) :
    lowerPartialMoment id (studentTMeasure n) m k =
      upperPartialMoment id (studentTMeasure n) (-m) k := by
  have hnull : (studentTMeasure n) {y : ℝ | y = -(-m)} = 0 :=
    (studentTMeasure_absolutelyContinuous n) (Real.volume_singleton)
  have hneg := upperPartialMoment_neg_eq_lowerPartialMoment (P := studentTMeasure n)
    (Y := id) aemeasurable_id hnull k
  rw [neg_neg] at hneg
  rw [← hneg]
  have hlaw : HasLaw (fun x : ℝ ↦ -x) (studentTMeasure n) (studentTMeasure n) :=
    ⟨measurable_neg.aemeasurable, studentTMeasure_map_neg n⟩
  exact upperPartialMoment_eq_of_hasLaw hlaw (-m) k

/-- Reflection symmetry for partial moments of a Student $t$ random variable:
`lowerPartialMoment Y P m k = upperPartialMoment Y P (-m) k`. -/
theorem lowerPartialMoment_studentT_eq_upperPartialMoment_neg {n : ℝ}
    (hY : HasLaw Y (studentTMeasure n) P) (m : ℝ) (k : ℕ) :
    lowerPartialMoment Y P m k = upperPartialMoment Y P (-m) k := by
  rw [lowerPartialMoment_eq_of_hasLaw hY, upperPartialMoment_eq_of_hasLaw hY,
    lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg]

private theorem upperPartialMoment_studentTMeasure_eq_setIntegral (n : ℝ) (m : ℝ) (k : ℕ) :
    upperPartialMoment id (studentTMeasure n) m k =
      ∫ y in Ioi m, studentTPDFReal n y * (y - m) ^ k := by
  rw [upperPartialMoment_def]
  change ∫ y in Ioi m, (y - m) ^ k ∂studentTMeasure n = _
  rw [← integral_indicator measurableSet_Ioi, integral_studentTMeasure_eq,
    ← integral_indicator measurableSet_Ioi]
  congr 1
  ext y
  simp [Set.indicator_apply, smul_eq_mul]

/-- Upper partial moments of `studentTMeasure n` are strictly positive for `0 < n` and
`(k : ℝ) < n`. -/
theorem upperPartialMoment_studentTMeasure_pos {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) < n)
    (m : ℝ) :
    0 < upperPartialMoment id (studentTMeasure n) m k := by
  rw [upperPartialMoment_studentTMeasure_eq_setIntegral n m k]
  have hInt : Integrable (fun y : ℝ ↦ (y - m) ^ k) (studentTMeasure n) :=
    integrable_sub_pow_studentTMeasure hn hk m
  have hden : IntegrableOn (fun y : ℝ ↦ studentTPDFReal n y * (y - m) ^ k) (Ioi m) := by
    have h := ((integrable_studentTMeasure_iff (ν := n) (f := fun y : ℝ ↦ (y - m) ^ k)).mp
      hInt).integrableOn (s := Ioi m)
    simpa only [smul_eq_mul] using h
  rw [setIntegral_pos_iff_support_of_nonneg_ae]
  · have hsub : Ioi m ⊆ Function.support (fun y : ℝ ↦ studentTPDFReal n y * (y - m) ^ k) ∩
        Ioi m := fun y hy ↦ ⟨mul_ne_zero (studentTPDFReal_pos hn y).ne'
      (pow_ne_zero k (sub_pos.mpr hy).ne'), hy⟩
    exact lt_of_lt_of_le (by simp : (0 : ℝ≥0∞) < volume (Ioi m)) (measure_mono hsub)
  · exact ae_restrict_of_forall_mem measurableSet_Ioi fun y hy ↦
      mul_nonneg (studentTPDFReal_nonneg n y) (pow_nonneg (sub_pos.mpr hy).le k)
  · exact hden

/-- Lower partial moments of `studentTMeasure n` are strictly positive for `0 < n` and
`(k : ℝ) < n`. -/
theorem lowerPartialMoment_studentTMeasure_pos {n : ℝ} (hn : 0 < n) {k : ℕ} (hk : (k : ℝ) < n)
    (m : ℝ) :
    0 < lowerPartialMoment id (studentTMeasure n) m k := by
  rw [lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg]
  exact upperPartialMoment_studentTMeasure_pos hn hk (-m)

/-- Upper partial moments of a Student $t$ random variable are strictly positive for `k < n`. -/
theorem upperPartialMoment_studentT_pos {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    0 < upperPartialMoment Y P m k := by
  rw [upperPartialMoment_eq_of_hasLaw hY]
  exact upperPartialMoment_studentTMeasure_pos (by exact_mod_cast hn) (by exact_mod_cast hk) m

/-- Lower partial moments of a Student $t$ random variable are strictly positive for `k < n`. -/
theorem lowerPartialMoment_studentT_pos {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    0 < lowerPartialMoment Y P m k := by
  rw [lowerPartialMoment_eq_of_hasLaw hY]
  exact lowerPartialMoment_studentTMeasure_pos (by exact_mod_cast hn) (by exact_mod_cast hk) m

/-- Odd raw moments of `studentTMeasure n` vanish by reflection symmetry. -/
theorem rawMoment_studentTMeasure_odd (n : ℝ) {j : ℕ} (hj : Odd j) :
    ∫ y : ℝ, y ^ j ∂studentTMeasure n = 0 := by
  have hpres : MeasurePreserving (fun y : ℝ ↦ -y) (studentTMeasure n) (studentTMeasure n) :=
    ⟨measurable_neg, studentTMeasure_map_neg n⟩
  have h : (∫ y : ℝ, (-y) ^ j ∂studentTMeasure n) = ∫ y : ℝ, y ^ j ∂studentTMeasure n :=
    hpres.integral_comp (Homeomorph.neg ℝ).measurableEmbedding (fun y : ℝ ↦ y ^ j)
  have hneg : (fun y : ℝ ↦ (-y) ^ j) = fun y : ℝ ↦ -(y ^ j) := by
    ext y
    exact hj.neg_pow y
  rw [hneg, integral_neg] at h
  linarith

/-- Absolute moments of `studentTMeasure n` for `0 < n` and `(j : ℝ) < n`. -/
theorem absMoment_studentTMeasure {n : ℝ} (hn : 0 < n) {j : ℕ} (hjn : (j : ℝ) < n) :
    ∫ y : ℝ, |y| ^ j ∂studentTMeasure n =
      Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((n - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (n / 2)) * n ^ ((j : ℝ) / 2) := by
  have hlaw : HasLaw (fun y : ℝ ↦ 1 * |y|) (halfStudentTMeasure n 1) (studentTMeasure n) := by
    rw [halfStudentTMeasure_of_pos one_pos]
    exact ⟨by fun_prop, rfl⟩
  have h := hlaw.integral_rpow_halfStudentTMeasure hn one_pos
    (q := (j : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) j]) hjn
  simp only [one_mul, Real.rpow_natCast, one_pow] at h
  rw [h]
  ring

/-- Even raw moments of `studentTMeasure n` for `0 < n` and `(j : ℝ) < n`. -/
theorem rawMoment_studentTMeasure_even {n : ℝ} (hn : 0 < n) {j : ℕ} (hj : Even j)
    (hjn : (j : ℝ) < n) :
    ∫ y : ℝ, y ^ j ∂studentTMeasure n =
      Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((n - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (n / 2)) * n ^ ((j : ℝ) / 2) := by
  have heq : (fun y : ℝ ↦ y ^ j) = fun y : ℝ ↦ |y| ^ j := by
    ext y
    rw [← abs_pow, abs_of_nonneg (hj.pow_nonneg y)]
  rw [heq]
  exact absMoment_studentTMeasure hn hjn

/-- Closed-form raw moments of `studentTMeasure n` for `0 < n` and `(j : ℝ) < n`. -/
theorem rawMoment_studentTMeasure {n : ℝ} (hn : 0 < n) {j : ℕ} (hjn : (j : ℝ) < n) :
    ∫ y : ℝ, y ^ j ∂studentTMeasure n =
      if Odd j then 0
      else Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((n - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma (n / 2)) * n ^ ((j : ℝ) / 2) := by
  split_ifs with hj
  · exact rawMoment_studentTMeasure_odd n hj
  · exact rawMoment_studentTMeasure_even hn (Nat.not_odd_iff_even.mp hj) hjn

/-- Odd raw moments of a Student $t$ random variable vanish. -/
theorem rawMoment_studentT_odd {n : ℕ} (hY : HasLaw Y (studentTMeasure (n : ℝ)) P)
    {j : ℕ} (hj : Odd j) :
    ∫ ω, Y ω ^ j ∂P = 0 := by
  have h : ∫ ω, Y ω ^ j ∂P = ∫ y : ℝ, y ^ j ∂studentTMeasure (n : ℝ) := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (by fun_prop)]
  rw [h, rawMoment_studentTMeasure_odd (n : ℝ) hj]

/-- Absolute moments of a Student $t$ random variable for `0 < n` and `j < n`. -/
theorem absMoment_studentT {n : ℕ} (hn : 0 < n) {j : ℕ} (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, |Y ω| ^ j ∂P =
      Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)) * (n : ℝ) ^ ((j : ℝ) / 2) := by
  have h : ∫ ω, |Y ω| ^ j ∂P = ∫ y : ℝ, |y| ^ j ∂studentTMeasure (n : ℝ) := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (by fun_prop)]
  rw [h, absMoment_studentTMeasure (by exact_mod_cast hn) (by exact_mod_cast hjn)]

/-- Even raw moments of a Student $t$ random variable for `0 < n` and `j < n`. -/
theorem rawMoment_studentT_even {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : Even j) (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ j ∂P =
      Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)) * (n : ℝ) ^ ((j : ℝ) / 2) := by
  have h : ∫ ω, Y ω ^ j ∂P = ∫ y : ℝ, y ^ j ∂studentTMeasure (n : ℝ) := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (by fun_prop)]
  rw [h, rawMoment_studentTMeasure_even (by exact_mod_cast hn) hj (by exact_mod_cast hjn)]

/-- Closed-form raw moments of a Student $t$ random variable for `0 < n` and `j < n`. -/
theorem rawMoment_studentT {n : ℕ} (hn : 0 < n) {j : ℕ} (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ j ∂P =
      if Odd j then 0
      else Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) - j) / 2) /
        (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2)) * (n : ℝ) ^ ((j : ℝ) / 2) := by
  have h : ∫ ω, Y ω ^ j ∂P = ∫ y : ℝ, y ^ j ∂studentTMeasure (n : ℝ) := by
    rw [← hY.map_eq, integral_map hY.aemeasurable (by fun_prop)]
  rw [h, rawMoment_studentTMeasure (by exact_mod_cast hn) (by exact_mod_cast hjn)]

end RawMoments

/-! ### 3. Closed-Form Shifted Complete Moments via `₂F₁` -/
section ShiftedHypergeometric

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

private lemma sum_range_two_mul_split (f : ℕ → ℝ) (d : ℕ) :
    ∑ k ∈ range (2 * d), f k = ∑ i ∈ range d, f (2 * i) + ∑ i ∈ range d, f (2 * i + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show 2 * (d + 1) = 2 * d + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ, sum_range_succ]
    ring

private lemma sum_range_two_mul_add_one_split (f : ℕ → ℝ) (d : ℕ) :
    ∑ k ∈ range (2 * d + 1), f k =
      ∑ i ∈ range (d + 1), f (2 * i) + ∑ i ∈ range d, f (2 * i + 1) := by
  rw [sum_range_succ, sum_range_two_mul_split f d, sum_range_succ]
  ring

private lemma rpow_sub_mul_sq_pow {n : ℝ} (hn : 0 < n) (m : ℝ) (d i : ℕ) :
    n ^ ((d : ℝ) - (i : ℝ)) * (m ^ 2) ^ i =
      n ^ (d : ℝ) * (-1 : ℝ) ^ i * (-(m ^ 2 / n)) ^ i := by
  rw [sub_eq_add_neg, Real.rpow_add hn, Real.rpow_neg hn.le, Real.rpow_natCast, Real.rpow_natCast]
  have hpow_neg : (-(m ^ 2 / n)) ^ i = (-1 : ℝ) ^ i * (m ^ 2) ^ i / n ^ i := by
    rw [show -(m ^ 2 / n) = (-1 : ℝ) * (m ^ 2 / n) by ring, mul_pow, div_pow, mul_div_assoc]
  have hneg1 : (-1 : ℝ) ^ i * (-1 : ℝ) ^ i = 1 := by
    rw [← mul_pow]; norm_num
  have hne : n ^ i ≠ 0 := pow_ne_zero i hn.ne'
  rw [hpow_neg]
  calc
    n ^ d * (n ^ i)⁻¹ * (m ^ 2) ^ i =
        n ^ d * ((m ^ 2) ^ i / n ^ i) * ((-1 : ℝ) ^ i * (-1 : ℝ) ^ i) := by
      rw [hneg1]; ring
    _ = n ^ d * (-1 : ℝ) ^ i * ((-1 : ℝ) ^ i * (m ^ 2) ^ i / n ^ i) := by ring

private lemma choose_two_mul_gamma_half (d i : ℕ) (hid : i ≤ d) :
    ((2 * d).choose (2 * i) : ℝ) * Real.Gamma ((d - i : ℝ) + 1 / 2) =
      (d.choose i : ℝ) * Real.Gamma ((d : ℝ) + 1 / 2) /
        (ascPochhammer ℝ i).eval (1 / 2) := by
  have hpoch : (ascPochhammer ℝ i).eval (1 / 2) =
      Real.Gamma ((i : ℝ) + 1 / 2) / Real.sqrt Real.pi := by
    rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div one_half_pos i,
      Real.Gamma_one_half_eq, add_comm (1 / 2 : ℝ) i]
  have h1 : Real.Gamma ((d - i : ℝ) + 1 / 2) =
      ((2 * (d - i))! : ℝ) * Real.sqrt Real.pi / (4 ^ (d - i) * ((d - i)! : ℝ)) := by
    rw [← Nat.cast_sub hid]
    exact Real.Gamma_nat_add_half_eq_factorial (d - i)
  have h2 := Real.Gamma_nat_add_half_eq_factorial d
  have h3 := Real.Gamma_nat_add_half_eq_factorial i
  have hfac_d : (d.choose i : ℝ) * (i ! : ℝ) * ((d - i)! : ℝ) = (d ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
  have hfac_2d : ((2 * d).choose (2 * i) : ℝ) * ((2 * i)! : ℝ) * ((2 * (d - i))! : ℝ) =
      ((2 * d)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * i ≤ 2 * d)
    rw [show 2 * d - 2 * i = 2 * (d - i) by omega] at h
    exact_mod_cast h
  have h4 : (4 : ℝ) ^ (d - i) * (4 : ℝ) ^ i = (4 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hid]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpoch_ne : (ascPochhammer ℝ i).eval (1 / 2) ≠ 0 := by
    rw [hpoch]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' hsqrt_pos.ne'
  rw [eq_div_iff hpoch_ne, hpoch, h1, h2, h3]
  have h2i_ne : ((2 * i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * i).factorial_ne_zero
  have h2di_ne : ((2 * (d - i))! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * (d - i)).factorial_ne_zero
  have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdi_ne : ((d - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d - i).factorial_ne_zero
  have hd_ne : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  field_simp [hsqrt_pos.ne', h2i_ne, h2di_ne, hi_ne, hdi_ne, hd_ne]
  have hid_eq :
      ((2 * d).choose (2 * i) : ℝ) * ((2 * (d - i))! : ℝ) * ((2 * i)! : ℝ) * (d ! : ℝ) *
          (4 : ℝ) ^ d =
        (d.choose i : ℝ) * ((2 * d)! : ℝ) * (i ! : ℝ) * (4 : ℝ) ^ (d - i) *
          ((d - i)! : ℝ) * (4 : ℝ) ^ i := by
    calc
      ((2 * d).choose (2 * i) : ℝ) * ((2 * (d - i))! : ℝ) * ((2 * i)! : ℝ) * (d ! : ℝ) *
          (4 : ℝ) ^ d
        = (((2 * d).choose (2 * i) : ℝ) * ((2 * i)! : ℝ) * ((2 * (d - i))! : ℝ)) *
            (d ! : ℝ) * (4 : ℝ) ^ d := by ring
      _ = ((2 * d)! : ℝ) * ((d.choose i : ℝ) * (i ! : ℝ) * ((d - i)! : ℝ)) *
            ((4 : ℝ) ^ (d - i) * (4 : ℝ) ^ i) := by rw [hfac_2d, hfac_d, h4]
      _ = _ := by ring
  linarith

private lemma choose_two_mul_add_one_gamma_half (d i : ℕ) (hid : i ≤ d) :
    ((2 * d + 1).choose (2 * i + 1) : ℝ) * Real.Gamma ((d - i : ℝ) + 1 / 2) =
      2 * Real.Gamma ((d : ℝ) + 1 + 1 / 2) * (d.choose i : ℝ) /
        (ascPochhammer ℝ i).eval (3 / 2) := by
  have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by ring
  have hG32 : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
    rw [h32, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpoch : (ascPochhammer ℝ i).eval (3 / 2) =
      Real.Gamma ((i : ℝ) + 3 / 2) / (Real.sqrt Real.pi / 2) := by
    rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div (by norm_num) i, hG32,
      add_comm (3 / 2 : ℝ) i]
  have hGi : Real.Gamma ((i : ℝ) + 3 / 2) =
      ((2 * i + 1 : ℕ) : ℝ) / 2 * Real.Gamma ((i : ℝ) + 1 / 2) := by
    rw [show (i : ℝ) + 3 / 2 = ((i : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    push_cast
    ring
  have hGd : Real.Gamma ((d : ℝ) + 1 + 1 / 2) =
      ((2 * d + 1 : ℕ) : ℝ) / 2 * Real.Gamma ((d : ℝ) + 1 / 2) := by
    rw [show (d : ℝ) + 1 + 1 / 2 = ((d : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    push_cast
    ring
  have h1 : Real.Gamma ((d - i : ℝ) + 1 / 2) =
      ((2 * (d - i))! : ℝ) * Real.sqrt Real.pi / (4 ^ (d - i) * ((d - i)! : ℝ)) := by
    rw [← Nat.cast_sub hid]
    exact Real.Gamma_nat_add_half_eq_factorial (d - i)
  have h2 := Real.Gamma_nat_add_half_eq_factorial d
  have h3 := Real.Gamma_nat_add_half_eq_factorial i
  have hfac_d : (d.choose i : ℝ) * (i ! : ℝ) * ((d - i)! : ℝ) = (d ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hid
  have hfac_2d1 : ((2 * d + 1).choose (2 * i + 1) : ℝ) * ((2 * i + 1)! : ℝ) *
      ((2 * (d - i))! : ℝ) = ((2 * d + 1)! : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 2 * i + 1 ≤ 2 * d + 1)
    rw [show 2 * d + 1 - (2 * i + 1) = 2 * (d - i) by omega] at h
    exact_mod_cast h
  have h4 : (4 : ℝ) ^ (d - i) * (4 : ℝ) ^ i = (4 : ℝ) ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hid]
  have hsqrt_pos : (0 : ℝ) < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hpoch_ne : (ascPochhammer ℝ i).eval (3 / 2) ≠ 0 := by
    rw [hpoch]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne' (by positivity)
  rw [eq_div_iff hpoch_ne, hpoch, hGi, hGd, h1, h2, h3]
  have h2i1 : ((2 * i + 1)! : ℝ) = ((2 * i + 1 : ℕ) : ℝ) * ((2 * i)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have h2d1 : ((2 * d + 1)! : ℝ) = ((2 * d + 1 : ℕ) : ℝ) * ((2 * d)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  rw [h2i1, h2d1] at hfac_2d1
  have h2i_ne : ((2 * i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (2 * i).factorial_ne_zero
  have h2di_ne : ((2 * (d - i))! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (2 * (d - i)).factorial_ne_zero
  have hi_ne : (i ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hdi_ne : ((d - i)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (d - i).factorial_ne_zero
  have hd_ne : (d ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  field_simp [hsqrt_pos.ne', h2i_ne, h2di_ne, hi_ne, hdi_ne, hd_ne]
  have hid_eq :
      ((2 * d + 1).choose (2 * i + 1) : ℝ) * ((2 * (d - i))! : ℝ) *
          ((2 * i + 1 : ℕ) : ℝ) * ((2 * i)! : ℝ) * (d ! : ℝ) * (4 : ℝ) ^ d =
        ((2 * d + 1 : ℕ) : ℝ) * ((2 * d)! : ℝ) * (d.choose i : ℝ) * (i ! : ℝ) *
          (4 : ℝ) ^ (d - i) * ((d - i)! : ℝ) * (4 : ℝ) ^ i := by
    calc
      ((2 * d + 1).choose (2 * i + 1) : ℝ) * ((2 * (d - i))! : ℝ) *
          ((2 * i + 1 : ℕ) : ℝ) * ((2 * i)! : ℝ) * (d ! : ℝ) * (4 : ℝ) ^ d
        = (((2 * d + 1).choose (2 * i + 1) : ℝ) * (((2 * i + 1 : ℕ) : ℝ) * ((2 * i)! : ℝ)) *
            ((2 * (d - i))! : ℝ)) * (d ! : ℝ) * (4 : ℝ) ^ d := by ring
      _ = ((2 * d + 1 : ℕ) : ℝ) * ((2 * d)! : ℝ) *
            ((d.choose i : ℝ) * (i ! : ℝ) * ((d - i)! : ℝ)) *
            ((4 : ℝ) ^ (d - i) * (4 : ℝ) ^ i) := by rw [hfac_2d1, hfac_d, h4]
      _ = _ := by ring
  linarith

private lemma shiftedMoment_binomial_split {n : ℝ} (hn : 0 < n) {k : ℕ} (hkn : (k : ℝ) < n)
    (m : ℝ) :
    shiftedMoment id (studentTMeasure n) m k =
      ∑ j ∈ range (k + 1),
        (k.choose j : ℝ) * (-m) ^ j * ∫ y : ℝ, y ^ (k - j) ∂studentTMeasure n := by
  rw [shiftedMoment_def]
  have hpoly : (fun y : ℝ ↦ (id y - m) ^ k) = fun y : ℝ ↦
      ∑ j ∈ range (k + 1), ((k.choose j : ℝ) * (-m) ^ j) * y ^ (k - j) := by
    ext y
    rw [id_eq, sub_eq_add_neg, add_comm y (-m), add_pow]
    exact sum_congr rfl fun j _ ↦ by ring
  rw [hpoly, integral_finsetSum]
  · exact sum_congr rfl fun j _ ↦ integral_const_mul _ _
  · intro j _
    have hjk : ((k - j : ℕ) : ℝ) < n :=
      lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le _ _)) hkn
    exact ((integrable_pow_studentTMeasure_iff hn (k - j)).mpr hjk).const_mul _

/-- Closed-form shifted complete moment of even order `j` about `m` for `studentTMeasure n`. -/
theorem shiftedMoment_studentTMeasure_even {n : ℝ} (hn : 0 < n) {j : ℕ} (hj : Even j)
    (hjn : (j : ℝ) < n) (m : ℝ) :
    shiftedMoment id (studentTMeasure n) m j =
      n ^ ((j : ℝ) / 2) *
        (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((n - j) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2))) *
        ₂F₁ (-((j : ℝ) / 2)) ((n - j) / 2) (1 / 2) (-(m ^ 2 / n)) := by
  obtain ⟨d, rfl⟩ := hj.exists_two_nsmul j
  rw [two_nsmul, show d + d = 2 * d by ring] at hjn ⊢
  have hexp := shiftedMoment_binomial_split hn hjn m
  have hsplit : ∑ k ∈ range (2 * d + 1),
        ((2 * d).choose k : ℝ) * (-m) ^ k * ∫ y : ℝ, y ^ (2 * d - k) ∂studentTMeasure n =
      ∑ i ∈ range (d + 1),
        ((2 * d).choose (2 * i) : ℝ) * (-m) ^ (2 * i) *
          ∫ y : ℝ, y ^ (2 * d - 2 * i) ∂studentTMeasure n := by
    rw [sum_range_two_mul_add_one_split]
    have hodd : ∑ i ∈ range d, ((2 * d).choose (2 * i + 1) : ℝ) * (-m) ^ (2 * i + 1) *
        ∫ y : ℝ, y ^ (2 * d - (2 * i + 1)) ∂studentTMeasure n = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < d := mem_range.mp hi
      have ho : Odd (2 * d - (2 * i + 1)) := by rw [Nat.odd_iff]; omega
      rw [rawMoment_studentTMeasure_odd n ho, mul_zero]
    rw [hodd, add_zero]
  rw [hexp, hsplit,
    show -(((2 * d : ℕ) : ℝ) / 2) = -(d : ℝ) by push_cast; ring,
    show (((2 * d : ℕ) : ℝ) / 2) = (d : ℝ) by push_cast; ring,
    show (((2 * d : ℕ) : ℝ) + 1) / 2 = (d : ℝ) + 1 / 2 by push_cast; ring,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub_lt : ((2 * d - 2 * i : ℕ) : ℝ) < n :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le _ _)) hjn
  have hev : Even (2 * d - 2 * i) := ⟨d - i, by omega⟩
  rw [rawMoment_studentTMeasure_even hn hev hsub_lt]
  have hpow_m : (-m) ^ (2 * i) = (m ^ 2) ^ i := by rw [pow_mul]; simp
  have hsub_eq : ((2 * d - 2 * i : ℕ) : ℝ) = 2 * (d - i : ℝ) := by
    rw [Nat.cast_sub (by omega : 2 * i ≤ 2 * d)]; push_cast; ring
  have hnsub : (n - ((2 * d - 2 * i : ℕ) : ℝ)) / 2 = (n - ((2 * d : ℕ) : ℝ)) / 2 + i := by
    rw [hsub_eq]; push_cast; ring
  have hpos_b : 0 < (n - ((2 * d : ℕ) : ℝ)) / 2 := by linarith
  have hpoch_b := Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hpos_b i
  have hchoose := choose_two_mul_gamma_half d i hid
  have hn_pow := rpow_sub_mul_sq_pow hn m d i
  rw [hpow_m, show (((2 * d - 2 * i : ℕ) : ℝ) + 1) / 2 = (d - i : ℝ) + 1 / 2 by
      rw [hsub_eq]; ring,
    show ((2 * d - 2 * i : ℕ) : ℝ) / 2 = (d - i : ℝ) by rw [hsub_eq]; ring,
    hnsub, hpoch_b]
  have hGpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGn : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGb : Real.Gamma ((n - ((2 * d : ℕ) : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hpos_b).ne'
  have hG12 : (ascPochhammer ℝ i).eval (1 / 2) ≠ 0 := by
    rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div one_half_pos i]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Real.Gamma_pos_of_pos one_half_pos).ne'
  calc
    ((2 * d).choose (2 * i) : ℝ) * (m ^ 2) ^ i *
        (Real.Gamma ((d - i : ℝ) + 1 / 2) * Real.Gamma ((n - ((2 * d : ℕ) : ℝ)) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) * n ^ (d - i : ℝ))
      = (((2 * d).choose (2 * i) : ℝ) * Real.Gamma ((d - i : ℝ) + 1 / 2)) *
          Real.Gamma ((n - ((2 * d : ℕ) : ℝ)) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) * (n ^ (d - i : ℝ) * (m ^ 2) ^ i) := by ring
    _ = ((d.choose i : ℝ) * Real.Gamma ((d : ℝ) + 1 / 2) /
          (ascPochhammer ℝ i).eval (1 / 2)) *
          Real.Gamma ((n - ((2 * d : ℕ) : ℝ)) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) *
          (n ^ (d : ℝ) * (-1 : ℝ) ^ i * (-(m ^ 2 / n)) ^ i) := by rw [hchoose, hn_pow]
    _ = _ := by field_simp [hGpi, hGn, hGb, hG12]

/-- Closed-form shifted complete moment of odd order `j` about `m` for `studentTMeasure n`. -/
theorem shiftedMoment_studentTMeasure_odd {n : ℝ} (hn : 0 < n) {j : ℕ} (hj : Odd j)
    (hjn : (j : ℝ) < n) (m : ℝ) :
    shiftedMoment id (studentTMeasure n) m j =
      -2 * m * n ^ (((j : ℝ) - 1) / 2) *
        (Real.Gamma ((j : ℝ) / 2 + 1) * Real.Gamma ((n - j + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2))) *
        ₂F₁ ((1 - (j : ℝ)) / 2) ((n - j + 1) / 2) (3 / 2) (-(m ^ 2 / n)) := by
  obtain ⟨d, rfl⟩ := hj
  have hexp := shiftedMoment_binomial_split hn hjn m
  have hsplit : ∑ k ∈ range (2 * d + 2),
        ((2 * d + 1).choose k : ℝ) * (-m) ^ k *
          ∫ y : ℝ, y ^ (2 * d + 1 - k) ∂studentTMeasure n =
      ∑ i ∈ range (d + 1),
        ((2 * d + 1).choose (2 * i + 1) : ℝ) * (-m) ^ (2 * i + 1) *
          ∫ y : ℝ, y ^ (2 * d + 1 - (2 * i + 1)) ∂studentTMeasure n := by
    rw [show 2 * d + 2 = 2 * (d + 1) by ring, sum_range_two_mul_split]
    have hev : ∑ i ∈ range (d + 1), ((2 * d + 1).choose (2 * i) : ℝ) * (-m) ^ (2 * i) *
        ∫ y : ℝ, y ^ (2 * d + 1 - 2 * i) ∂studentTMeasure n = 0 := by
      refine sum_eq_zero fun i hi ↦ ?_
      have hi_lt : i < d + 1 := mem_range.mp hi
      have ho : Odd (2 * d + 1 - 2 * i) := by rw [Nat.odd_iff]; omega
      rw [rawMoment_studentTMeasure_odd n ho, mul_zero]
    rw [hev, zero_add]
  rw [hexp, hsplit,
    show (1 - ((2 * d + 1 : ℕ) : ℝ)) / 2 = -(d : ℝ) by push_cast; ring,
    show (((2 * d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) by push_cast; ring,
    show ((2 * d + 1 : ℕ) : ℝ) / 2 + 1 = (d : ℝ) + 1 + 1 / 2 by push_cast; ring,
    Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hid : i ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub_lt : ((2 * d + 1 - (2 * i + 1) : ℕ) : ℝ) < n :=
    lt_of_le_of_lt (Nat.cast_le.mpr (Nat.sub_le _ _)) hjn
  have hev : Even (2 * d + 1 - (2 * i + 1)) := ⟨d - i, by omega⟩
  rw [rawMoment_studentTMeasure_even hn hev hsub_lt]
  have hpow_m : (-m) ^ (2 * i + 1) = -m * (m ^ 2) ^ i := by rw [pow_succ', pow_mul]; ring
  have hsub_eq : ((2 * d + 1 - (2 * i + 1) : ℕ) : ℝ) = 2 * (d - i : ℝ) := by
    rw [show 2 * d + 1 - (2 * i + 1) = 2 * (d - i) by omega, Nat.cast_mul, Nat.cast_sub hid]
    push_cast; ring
  have hnsub : (n - ((2 * d + 1 - (2 * i + 1) : ℕ) : ℝ)) / 2 =
      (n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2 + i := by rw [hsub_eq]; push_cast; ring
  have hpos_b : 0 < (n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2 := by linarith
  have hpoch_b := Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div hpos_b i
  have hchoose := choose_two_mul_add_one_gamma_half d i hid
  have hn_pow := rpow_sub_mul_sq_pow hn m d i
  rw [hpow_m, show (((2 * d + 1 - (2 * i + 1) : ℕ) : ℝ) + 1) / 2 = (d - i : ℝ) + 1 / 2 by
      rw [hsub_eq]; ring,
    show ((2 * d + 1 - (2 * i + 1) : ℕ) : ℝ) / 2 = (d - i : ℝ) by rw [hsub_eq]; ring,
    hnsub, hpoch_b]
  have hGpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hGn : Real.Gamma (n / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hGb : Real.Gamma ((n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hpos_b).ne'
  have hG32 : (ascPochhammer ℝ i).eval (3 / 2) ≠ 0 := by
    rw [Hypergeometric.ascPochhammer_eval_pos_eq_Gamma_div (by norm_num) i]
    exact div_ne_zero (Real.Gamma_pos_of_pos (by positivity)).ne'
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
  calc
    ((2 * d + 1).choose (2 * i + 1) : ℝ) * (-m * (m ^ 2) ^ i) *
        (Real.Gamma ((d - i : ℝ) + 1 / 2) *
          Real.Gamma ((n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) * n ^ (d - i : ℝ))
      = -m * (((2 * d + 1).choose (2 * i + 1) : ℝ) * Real.Gamma ((d - i : ℝ) + 1 / 2)) *
          Real.Gamma ((n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) * (n ^ (d - i : ℝ) * (m ^ 2) ^ i) := by ring
    _ = -m * (2 * Real.Gamma ((d : ℝ) + 1 + 1 / 2) * (d.choose i : ℝ) /
            (ascPochhammer ℝ i).eval (3 / 2)) *
          Real.Gamma ((n - ((2 * d + 1 : ℕ) : ℝ) + 1) / 2 + i) /
          (Real.sqrt Real.pi * Real.Gamma (n / 2)) *
          (n ^ (d : ℝ) * (-1 : ℝ) ^ i * (-(m ^ 2 / n)) ^ i) := by rw [hchoose, hn_pow]
    _ = _ := by field_simp [hGpi, hGn, hGb, hG32]

/-- Closed-form shifted complete moment about `m` for `studentTMeasure n`. -/
theorem shiftedMoment_studentTMeasure {n : ℝ} (hn : 0 < n) {j : ℕ} (hjn : (j : ℝ) < n)
    (m : ℝ) :
    shiftedMoment id (studentTMeasure n) m j =
      if Odd j then
        -2 * m * n ^ (((j : ℝ) - 1) / 2) *
          (Real.Gamma ((j : ℝ) / 2 + 1) * Real.Gamma ((n - j + 1) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (n / 2))) *
          ₂F₁ ((1 - (j : ℝ)) / 2) ((n - j + 1) / 2) (3 / 2) (-(m ^ 2 / n))
      else
        n ^ ((j : ℝ) / 2) *
          (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma ((n - j) / 2) /
            (Real.sqrt Real.pi * Real.Gamma (n / 2))) *
          ₂F₁ (-((j : ℝ) / 2)) ((n - j) / 2) (1 / 2) (-(m ^ 2 / n)) := by
  split_ifs with hj
  · exact shiftedMoment_studentTMeasure_odd hn hj hjn m
  · exact shiftedMoment_studentTMeasure_even hn (Nat.not_odd_iff_even.mp hj) hjn m

/-- Closed-form shifted complete moment of even order `j` about `m` for a Student $t$ variable. -/
theorem shiftedMoment_studentT_even {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : Even j) (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m j =
      (n : ℝ) ^ ((j : ℝ) / 2) *
        (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) - j) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
        ₂F₁ (-((j : ℝ) / 2)) (((n : ℝ) - j) / 2) (1 / 2) (-(m ^ 2 / (n : ℝ))) := by
  rw [shiftedMoment_eq_of_hasLaw hY]
  exact shiftedMoment_studentTMeasure_even (by exact_mod_cast hn) hj (by exact_mod_cast hjn) m

/-- Closed-form shifted complete moment of odd order `j` about `m` for a Student $t$ variable. -/
theorem shiftedMoment_studentT_odd {n : ℕ} (hn : 0 < n) {j : ℕ} (hj : Odd j) (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m j =
      -2 * m * (n : ℝ) ^ (((j : ℝ) - 1) / 2) *
        (Real.Gamma ((j : ℝ) / 2 + 1) * Real.Gamma (((n : ℝ) - j + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
        ₂F₁ ((1 - (j : ℝ)) / 2) (((n : ℝ) - j + 1) / 2) (3 / 2) (-(m ^ 2 / (n : ℝ))) := by
  rw [shiftedMoment_eq_of_hasLaw hY]
  exact shiftedMoment_studentTMeasure_odd (by exact_mod_cast hn) hj (by exact_mod_cast hjn) m

/-- Closed-form shifted complete moment about `m` for a Student $t$ variable. -/
theorem shiftedMoment_studentT {n : ℕ} (hn : 0 < n) {j : ℕ} (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m j =
      if Odd j then
        -2 * m * (n : ℝ) ^ (((j : ℝ) - 1) / 2) *
          (Real.Gamma ((j : ℝ) / 2 + 1) * Real.Gamma (((n : ℝ) - j + 1) / 2) /
            (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
          ₂F₁ ((1 - (j : ℝ)) / 2) (((n : ℝ) - j + 1) / 2) (3 / 2) (-(m ^ 2 / (n : ℝ)))
      else
        (n : ℝ) ^ ((j : ℝ) / 2) *
          (Real.Gamma (((j : ℝ) + 1) / 2) * Real.Gamma (((n : ℝ) - j) / 2) /
            (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
          ₂F₁ (-((j : ℝ) / 2)) (((n : ℝ) - j) / 2) (1 / 2) (-(m ^ 2 / (n : ℝ))) := by
  rw [shiftedMoment_eq_of_hasLaw hY]
  exact shiftedMoment_studentTMeasure (by exact_mod_cast hn) (by exact_mod_cast hjn) m

/-- At `m = 0`, the hypergeometric closed form for `shiftedMoment` specializes to the raw moment
formula since `₂F₁ a b c 0 = 1`. -/
theorem shiftedMoment_studentT_zero {n : ℕ} (hn : 0 < n) {j : ℕ} (hjn : j < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    shiftedMoment Y P 0 j = ∫ ω, Y ω ^ j ∂P := by
  rw [shiftedMoment_studentT hn hjn hY 0, rawMoment_studentT hn hjn hY]
  split_ifs
  · simp
  · simp [ordinaryHypergeometric_zero, mul_comm]

/-- Finite polynomial sum representation of the even-order shifted complete moment. -/
theorem shiftedMoment_studentT_even_eq_sum {n : ℕ} (hn : 0 < n) {d : ℕ} (hdn : 2 * d < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m (2 * d) =
      (n : ℝ) ^ (d : ℝ) *
        (Real.Gamma ((d : ℝ) + 1 / 2) * Real.Gamma (((n : ℝ) - (2 * d : ℕ)) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
        ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) *
          ((ascPochhammer ℝ k).eval (((n : ℝ) - (2 * d : ℕ)) / 2) /
            (ascPochhammer ℝ k).eval (1 / 2)) *
          (-(m ^ 2 / (n : ℝ))) ^ k := by
  rw [shiftedMoment_studentT_even hn (even_two_mul d) hdn hY m]
  have h1 : (((2 * d : ℕ) : ℝ) / 2) = (d : ℝ) := by push_cast; ring
  have h2 : (((2 * d : ℕ) : ℝ) + 1) / 2 = (d : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, h2, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]

/-- Finite polynomial sum representation of the odd-order shifted complete moment. -/
theorem shiftedMoment_studentT_odd_eq_sum {n : ℕ} (hn : 0 < n) {d : ℕ} (hdn : 2 * d + 1 < n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m (2 * d + 1) =
      -2 * m * (n : ℝ) ^ (d : ℝ) *
        (Real.Gamma (((2 * d + 1 : ℕ) : ℝ) / 2 + 1) *
          Real.Gamma (((n : ℝ) - (2 * d + 1 : ℕ) + 1) / 2) /
          (Real.sqrt Real.pi * Real.Gamma ((n : ℝ) / 2))) *
        ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (d.choose k : ℝ) *
          ((ascPochhammer ℝ k).eval (((n : ℝ) - (2 * d + 1 : ℕ) + 1) / 2) /
            (ascPochhammer ℝ k).eval (3 / 2)) *
          (-(m ^ 2 / (n : ℝ))) ^ k := by
  rw [shiftedMoment_studentT_odd hn (odd_two_mul_add_one d) hdn hY m]
  have h1 : (((2 * d + 1 : ℕ) : ℝ) - 1) / 2 = (d : ℝ) := by push_cast; ring
  have h2 : (1 - ((2 * d + 1 : ℕ) : ℝ)) / 2 = -(d : ℝ) := by push_cast; ring
  rw [h1, h2, Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum_choose]

end ShiftedHypergeometric

/-! ### 4. Inter-Order Moment Relations and Scale Factor Geometry -/
section InterOrderRelations

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Y : Ω → ℝ}

/-- Deterministic inter-order scaling factor `(m ^ 2 + n) ^ ((n - 2 * j + 1) / 2)`. -/
def momentScaleFactor (n j : ℕ) (m : ℝ) : ℝ :=
  (m ^ 2 + (n : ℝ)) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2)

/-- Definitional unfolding of `momentScaleFactor`. -/
theorem momentScaleFactor_def (n j : ℕ) (m : ℝ) :
    momentScaleFactor n j m = (m ^ 2 + (n : ℝ)) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) := rfl

/-- `momentScaleFactor` is even in `m`. -/
@[simp, grind =]
theorem momentScaleFactor_neg (n j : ℕ) (m : ℝ) :
    momentScaleFactor n j (-m) = momentScaleFactor n j m := by
  simp [momentScaleFactor_def]

/-- `momentScaleFactor` evaluated at `m = 0`. -/
@[simp, grind =]
theorem momentScaleFactor_zero (n j : ℕ) :
    momentScaleFactor n j 0 = (n : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) := by
  simp [momentScaleFactor_def]

/-- `momentScaleFactor` is strictly positive whenever `0 < n`. -/
theorem momentScaleFactor_pos {n : ℕ} (hn : 0 < n) (j : ℕ) (m : ℝ) :
    0 < momentScaleFactor n j m := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  exact Real.rpow_pos_of_pos (by positivity) _

/-- When `n + 1 = 2 * j` (`n` odd and `j = (n + 1) / 2`), the scale factor is identically `1`. -/
@[simp, grind =]
theorem momentScaleFactor_eq_one_of_two_mul_sub_one {n j : ℕ} (h : n + 1 = 2 * j) (m : ℝ) :
    momentScaleFactor n j m = 1 := by
  have hexp : ((n : ℝ) - 2 * (j : ℝ) + 1) / 2 = 0 := by
    have h' : (n : ℝ) + 1 = 2 * (j : ℝ) := by exact_mod_cast h
    linarith
  simp [momentScaleFactor_def, hexp]

private theorem upperPartialMoment_mobius_integrand {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (m y : ℝ) (hy : m < y) :
    |-(m ^ 2 + (n : ℝ)) / (y - m) ^ 2| •
        (studentTPDFReal n (m + (m ^ 2 + (n : ℝ)) * (y - m)⁻¹) *
          (m + (m ^ 2 + (n : ℝ)) * (y - m)⁻¹ - m) ^ (n - j)) =
      momentScaleFactor n j m * (studentTPDFReal n y * (y - m) ^ (j - 1)) := by
  set ψ : ℝ → ℝ := fun t ↦ m + (m ^ 2 + (n : ℝ)) * (t - m)⁻¹
  have hn : 0 < n := lt_of_lt_of_le hj hjn
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hmn : 0 < m ^ 2 + (n : ℝ) := by positivity
  have hym : 0 < y - m := sub_pos.mpr hy
  have hψm : ψ y - m = (m ^ 2 + (n : ℝ)) * (y - m)⁻¹ := by
    dsimp only [ψ]
    ring
  have h1add : 1 + (ψ y) ^ 2 / (n : ℝ) =
      ((m ^ 2 + (n : ℝ)) / (y - m) ^ 2) * (1 + y ^ 2 / (n : ℝ)) := by
    have hψy : ψ y = ((n : ℝ) + m * y) / (y - m) := by
      dsimp only [ψ]
      field_simp [hym.ne']
      ring
    rw [hψy]
    field_simp [hym.ne', hnR.ne']
    ring
  have hrpow1 : ((m ^ 2 + (n : ℝ)) / (y - m) ^ 2 * (1 + y ^ 2 / (n : ℝ))) ^
      (-(((n : ℝ) + 1) / 2)) =
      (m ^ 2 + (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) * (y - m) ^ (n + 1) *
        (1 + y ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) := by
    have hbase : 0 ≤ (m ^ 2 + (n : ℝ)) / (y - m) ^ 2 := by positivity
    have hbase2 : 0 ≤ 1 + y ^ 2 / (n : ℝ) := by positivity
    rw [Real.mul_rpow hbase hbase2, Real.div_rpow hmn.le (by positivity),
      div_eq_mul_inv, ← Real.rpow_neg (by positivity), neg_neg]
    have hy2 : ((y - m) ^ 2) ^ (((n : ℝ) + 1) / 2) = (y - m) ^ (n + 1) := by
      rw [← Real.rpow_natCast (y - m) 2, ← Real.rpow_mul hym.le,
        show ((2 : ℕ) : ℝ) * (((n : ℝ) + 1) / 2) = ((n + 1 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hy2]
  have hrpow_mn : (m ^ 2 + (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) *
      (m ^ 2 + (n : ℝ)) ^ (n - j) * (m ^ 2 + (n : ℝ)) =
      momentScaleFactor n j m := by
    rw [momentScaleFactor_def, ← Real.rpow_natCast (m ^ 2 + (n : ℝ)) (n - j)]
    nth_rw 3 [← Real.rpow_one (m ^ 2 + (n : ℝ))]
    rw [← Real.rpow_add hmn, ← Real.rpow_add hmn, Nat.cast_sub hjn]
    congr 1
    ring
  have hrpow_ym : (y - m) ^ (n + 1) * (y - m)⁻¹ ^ (n - j) * ((y - m) ^ 2)⁻¹ =
      (y - m) ^ (j - 1) := by
    have hsub : n + 1 = (j - 1) + (n - j) + 2 := by omega
    rw [hsub, pow_add, pow_add, inv_pow]
    field_simp [hym.ne']
  change |-(m ^ 2 + (n : ℝ)) / (y - m) ^ 2| •
      (studentTPDFReal n (ψ y) * (ψ y - m) ^ (n - j)) = _
  rw [smul_eq_mul, abs_of_neg (div_neg_of_neg_of_pos (neg_lt_zero.mpr hmn) (by positivity)),
    neg_div, neg_neg, studentTPDFReal_of_pos hnR, studentTPDFReal_of_pos hnR, h1add, hrpow1,
    hψm, mul_pow]
  set C := Real.Gamma (((n : ℝ) + 1) / 2) /
    (Real.sqrt ((n : ℝ) * Real.pi) * Real.Gamma ((n : ℝ) / 2))
  calc
    (m ^ 2 + (n : ℝ)) / (y - m) ^ 2 *
        (C * ((m ^ 2 + (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) * (y - m) ^ (n + 1) *
            (1 + y ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2))) *
          ((m ^ 2 + (n : ℝ)) ^ (n - j) * (y - m)⁻¹ ^ (n - j)))
      = ((m ^ 2 + (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) * (m ^ 2 + (n : ℝ)) ^ (n - j) *
            (m ^ 2 + (n : ℝ))) *
          (C * (1 + y ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) *
            ((y - m) ^ (n + 1) * (y - m)⁻¹ ^ (n - j) * ((y - m) ^ 2)⁻¹)) := by
        rw [div_eq_mul_inv]; ring
    _ = momentScaleFactor n j m *
          (C * (1 + y ^ 2 / (n : ℝ)) ^ (-(((n : ℝ) + 1) / 2)) * (y - m) ^ (j - 1)) := by
        rw [hrpow_mn, hrpow_ym]

/-- **Inter-order upper partial moment relation** for `studentTMeasure n`: for `1 ≤ j ≤ n` and
any `m : ℝ`, `upperPartialMoment id (studentTMeasure n) m (n - j)` equals
`momentScaleFactor n j m * upperPartialMoment id (studentTMeasure n) m (j - 1)`. -/
theorem upperPartialMoment_studentTMeasure_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (m : ℝ) :
    upperPartialMoment id (studentTMeasure (n : ℝ)) m (n - j) =
      momentScaleFactor n j m * upperPartialMoment id (studentTMeasure (n : ℝ)) m (j - 1) := by
  have hn : 0 < n := lt_of_lt_of_le hj hjn
  rw [upperPartialMoment_studentTMeasure_eq_setIntegral (n : ℝ) m (n - j),
    upperPartialMoment_studentTMeasure_eq_setIntegral (n : ℝ) m (j - 1)]
  let ψ : ℝ → ℝ := fun y ↦ m + (m ^ 2 + (n : ℝ)) * (y - m)⁻¹
  have hmn : 0 < m ^ 2 + (n : ℝ) := by positivity
  have hinv : ∀ y ∈ Ioi m, ψ (ψ y) = y := by
    intro y hy
    have hym : y - m ≠ 0 := (sub_pos.mpr hy).ne'
    dsimp only [ψ]
    rw [add_sub_cancel_left, mul_inv, inv_inv]
    field_simp [hmn.ne']
    ring
  have himg : ψ '' Ioi m = Ioi m := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨y, hy, rfl⟩
      rw [Set.mem_Ioi]
      dsimp only [ψ]
      have hym : 0 < y - m := sub_pos.mpr hy
      linarith [mul_pos hmn (inv_pos.mpr hym)]
    · intro y hy
      refine ⟨ψ y, ?_, hinv y hy⟩
      rw [Set.mem_Ioi]
      dsimp only [ψ]
      have hym : 0 < y - m := sub_pos.mpr hy
      linarith [mul_pos hmn (inv_pos.mpr hym)]
  have hinj : InjOn ψ (Ioi m) := fun x hx y hy hxy ↦ by
    rw [← hinv x hx, ← hinv y hy, hxy]
  have hderiv : ∀ y ∈ Ioi m, HasDerivWithinAt ψ (-(m ^ 2 + (n : ℝ)) / (y - m) ^ 2) (Ioi m) y := by
    intro y hy
    have hym : y - m ≠ 0 := (sub_pos.mpr hy).ne'
    have h1 : HasDerivAt (fun t : ℝ ↦ t - m) 1 y := (hasDerivAt_id y).sub_const m
    have h2 : HasDerivAt (fun t : ℝ ↦ (t - m)⁻¹) (-1 / (y - m) ^ 2) y := by
      convert h1.inv hym using 1
    have h3 : HasDerivAt ψ ((m ^ 2 + (n : ℝ)) * (-1 / (y - m) ^ 2)) y :=
      (h2.const_mul (m ^ 2 + (n : ℝ))).const_add m
    rw [show (m ^ 2 + (n : ℝ)) * (-1 / (y - m) ^ 2) = -(m ^ 2 + (n : ℝ)) / (y - m) ^ 2 by ring]
      at h3
    exact h3.hasDerivWithinAt
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj
    (fun u : ℝ ↦ studentTPDFReal (n : ℝ) u * (u - m) ^ (n - j))
  rw [himg] at hchg
  rw [hchg, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
  exact upperPartialMoment_mobius_integrand hj hjn m y hy

/-- **Inter-order upper partial moment relation** for a Student $t$ random variable. -/
theorem upperPartialMoment_studentT_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    upperPartialMoment Y P m (n - j) =
      momentScaleFactor n j m * upperPartialMoment Y P m (j - 1) := by
  rw [upperPartialMoment_eq_of_hasLaw hY, upperPartialMoment_eq_of_hasLaw hY]
  exact upperPartialMoment_studentTMeasure_sub hj hjn m

/-- **Inter-order lower partial moment relation** for `studentTMeasure n`. -/
theorem lowerPartialMoment_studentTMeasure_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n) (m : ℝ) :
    lowerPartialMoment id (studentTMeasure (n : ℝ)) m (n - j) =
      momentScaleFactor n j m * lowerPartialMoment id (studentTMeasure (n : ℝ)) m (j - 1) := by
  rw [lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg,
    lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg,
    upperPartialMoment_studentTMeasure_sub hj hjn (-m), momentScaleFactor_neg]

/-- **Inter-order lower partial moment relation** for a Student $t$ random variable. -/
theorem lowerPartialMoment_studentT_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    lowerPartialMoment Y P m (n - j) =
      momentScaleFactor n j m * lowerPartialMoment Y P m (j - 1) := by
  rw [lowerPartialMoment_eq_of_hasLaw hY, lowerPartialMoment_eq_of_hasLaw hY]
  exact lowerPartialMoment_studentTMeasure_sub hj hjn m

/-- **Inter-order shifted complete moment relation for odd degrees of freedom**:
when `Odd n` and `1 ≤ j ≤ n`,
`shiftedMoment Y P m (n - j) = momentScaleFactor n j m * shiftedMoment Y P m (j - 1)`. -/
theorem shiftedMoment_studentT_sub_of_odd {n j : ℕ} (hn : Odd n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m (n - j) =
      momentScaleFactor n j m * shiftedMoment Y P m (j - 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hj hjn)
  have hnj_lt : ((n - j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - j < n)
  have hj1_lt : ((j - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j - 1 < n)
  rw [shiftedMoment_eq_upper_add_lower_studentT hn_pos hnj_lt hY m,
    shiftedMoment_eq_upper_add_lower_studentT hn_pos hj1_lt hY m,
    upperPartialMoment_studentT_sub hj hjn hY m,
    lowerPartialMoment_studentT_sub hj hjn hY m]
  have hpar : (-1 : ℝ) ^ (n - j) = (-1 : ℝ) ^ (j - 1) := by
    obtain ⟨k, rfl⟩ := hn
    have hsum : (2 * k + 1 - j) + (j - 1) = 2 * k := by omega
    have hprod : (-1 : ℝ) ^ (2 * k + 1 - j) * (-1 : ℝ) ^ (j - 1) = 1 := by
      rw [← pow_add, hsum, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℝ (j - 1) with h | h <;> rw [h] at hprod ⊢ <;> linarith
  rw [hpar]
  ring

/-- **Inter-order shifted complete moment relation for even degrees of freedom**:
when `Even n` and `1 ≤ j ≤ n`, `shiftedMoment Y P m (n - j)` equals
`momentScaleFactor n j m * (-shiftedMoment Y P m (j - 1) + 2 * upperPartialMoment Y P m (j - 1))`.
-/
theorem shiftedMoment_studentT_sub_of_even {n j : ℕ} (hn : Even n) (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) (m : ℝ) :
    shiftedMoment Y P m (n - j) =
      momentScaleFactor n j m *
        (-shiftedMoment Y P m (j - 1) + 2 * upperPartialMoment Y P m (j - 1)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hj hjn)
  have hnj_lt : ((n - j : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - j < n)
  have hj1_lt : ((j - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : j - 1 < n)
  rw [shiftedMoment_eq_upper_add_lower_studentT hn_pos hnj_lt hY m,
    shiftedMoment_eq_upper_add_lower_studentT hn_pos hj1_lt hY m,
    upperPartialMoment_studentT_sub hj hjn hY m,
    lowerPartialMoment_studentT_sub hj hjn hY m]
  have hpar : (-1 : ℝ) ^ (n - j) = -((-1 : ℝ) ^ (j - 1)) := by
    obtain ⟨k, rfl⟩ := hn
    have hk : 1 ≤ k := by omega
    have hsum : (k + k - j) + (j - 1) = 2 * (k - 1) + 1 := by omega
    have hprod : (-1 : ℝ) ^ (k + k - j) * (-1 : ℝ) ^ (j - 1) = -1 := by
      rw [← pow_add, hsum, pow_succ, pow_mul]
      norm_num
    rcases neg_one_pow_eq_or ℝ (j - 1) with h | h <;> rw [h] at hprod ⊢ <;> linarith
  rw [hpar]
  ring

/-- Measure-level odd-degree inter-order shifted complete moment relation. -/
theorem shiftedMoment_studentTMeasure_sub_of_odd {n j : ℕ} (hn : Odd n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (m : ℝ) :
    shiftedMoment id (studentTMeasure (n : ℝ)) m (n - j) =
      momentScaleFactor n j m * shiftedMoment id (studentTMeasure (n : ℝ)) m (j - 1) :=
  shiftedMoment_studentT_sub_of_odd hn hj hjn ⟨aemeasurable_id, Measure.map_id⟩ m

/-- Measure-level even-degree inter-order shifted complete moment relation. -/
theorem shiftedMoment_studentTMeasure_sub_of_even {n j : ℕ} (hn : Even n) (hj : 1 ≤ j)
    (hjn : j ≤ n) (m : ℝ) :
    shiftedMoment id (studentTMeasure (n : ℝ)) m (n - j) =
      momentScaleFactor n j m *
        (-shiftedMoment id (studentTMeasure (n : ℝ)) m (j - 1) +
          2 * upperPartialMoment id (studentTMeasure (n : ℝ)) m (j - 1)) :=
  shiftedMoment_studentT_sub_of_even hn hj hjn ⟨aemeasurable_id, Measure.map_id⟩ m

/-- Raw moment specialization at `m = 0` when `n` is odd and `1 ≤ j ≤ n`. -/
theorem rawMoment_studentT_sub_of_odd {n j : ℕ} (hn : Odd n)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ (n - j) ∂P =
      (n : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) * ∫ ω, Y ω ^ (j - 1) ∂P := by
  have h := shiftedMoment_studentT_sub_of_odd hn hj hjn hY 0
  simpa [shiftedMoment_def, momentScaleFactor_zero] using h

/-- Raw moment specialization at `m = 0` when both `n` and `j` are even. -/
theorem rawMoment_studentT_sub_even_even {n j : ℕ} (hn : Even n) (hj_even : Even j)
    (hj : 1 ≤ j) (hjn : j ≤ n) (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ (n - j) ∂P =
      (n : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) * ∫ ω, |Y ω| ^ (j - 1) ∂P := by
  have hn_pos : 0 < n := lt_of_lt_of_le hj hjn
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hj1_lt : j - 1 < n := by omega
  have h := shiftedMoment_studentT_sub_of_even hn hj hjn hY 0
  have hj1_odd : Odd (j - 1) := by
    obtain ⟨k, hk⟩ := hj_even
    rw [Nat.odd_iff]
    omega
  have hraw0 : shiftedMoment Y P 0 (j - 1) = 0 := by
    simpa [shiftedMoment_def] using rawMoment_studentT_odd hY hj1_odd
  have h2upper : 2 * upperPartialMoment Y P 0 (j - 1) = ∫ ω, |Y ω| ^ (j - 1) ∂P := by
    rw [upperPartialMoment_eq_of_hasLaw hY]
    have hupper_eq : 2 * upperPartialMoment id (studentTMeasure (n : ℝ)) 0 (j - 1) =
        ∫ y : ℝ, |y| ^ (j - 1) ∂studentTMeasure (n : ℝ) := by
      have hpos : upperPartialMoment id (studentTMeasure (n : ℝ)) 0 (j - 1) =
          ∫ y in Ioi (0 : ℝ), |y| ^ (j - 1) ∂studentTMeasure (n : ℝ) := by
        rw [upperPartialMoment_def]
        refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
        rw [id_eq, sub_zero, abs_of_pos hy]
      have hneg : lowerPartialMoment id (studentTMeasure (n : ℝ)) 0 (j - 1) =
          ∫ y in Iic (0 : ℝ), |y| ^ (j - 1) ∂studentTMeasure (n : ℝ) := by
        rw [lowerPartialMoment_def]
        refine setIntegral_congr_fun measurableSet_Iic fun y hy ↦ ?_
        rw [id_eq, zero_sub, abs_of_nonpos hy]
      have hInt_abs : Integrable (fun y : ℝ ↦ |y| ^ (j - 1)) (studentTMeasure (n : ℝ)) := by
        have h := (integrable_pow_halfStudentTMeasure_iff hnR one_pos (j - 1)).mpr
          (by exact_mod_cast hj1_lt)
        rw [halfStudentTMeasure_of_pos one_pos,
          integrable_map_measure (by fun_prop) (by fun_prop)] at h
        simpa [Function.comp_def] using h
      have hsum := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hInt_abs
      rw [compl_Ioi] at hsum
      have hsymm_m : lowerPartialMoment id (studentTMeasure (n : ℝ)) 0 (j - 1) =
          upperPartialMoment id (studentTMeasure (n : ℝ)) 0 (j - 1) := by
        simpa using lowerPartialMoment_studentTMeasure_eq_upperPartialMoment_neg (n : ℝ) 0 (j - 1)
      linarith
    rw [hupper_eq, absMoment_studentT hn_pos hj1_lt hY,
      absMoment_studentTMeasure hnR (by exact_mod_cast hj1_lt)]
  rw [hraw0, neg_zero, zero_add, h2upper, momentScaleFactor_zero] at h
  simpa [shiftedMoment_def] using h

/-- Raw moment specialization at `m = 0`: when `j ≤ n` and `n` and `j` have opposite parity,
`n - j` is odd so `∫ ω, Y ω ^ (n - j) ∂P = 0`. -/
theorem rawMoment_studentT_sub_other {n j : ℕ} (hjn : j ≤ n)
    (hpar : ¬ ((Odd n ∧ Odd j) ∨ (Even n ∧ Even j)))
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ (n - j) ∂P = 0 := by
  have hodd : Odd (n - j) := by
    rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd j with hj | hj
    · exact absurd (Or.inr ⟨hn, hj⟩) hpar
    · rw [Nat.odd_iff]; obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hj; omega
    · rw [Nat.odd_iff]; obtain ⟨a, rfl⟩ := hn; obtain ⟨b, rfl⟩ := hj; omega
    · exact absurd (Or.inl ⟨hn, hj⟩) hpar
  exact rawMoment_studentT_odd hY hodd

/-- Combined raw moment inter-order relation at `m = 0` for `1 ≤ j ≤ n`. -/
theorem rawMoment_studentT_sub {n j : ℕ} (hj : 1 ≤ j) (hjn : j ≤ n)
    (hY : HasLaw Y (studentTMeasure (n : ℝ)) P) :
    ∫ ω, Y ω ^ (n - j) ∂P =
      if Odd n ∧ Odd j then
        (n : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) * ∫ ω, Y ω ^ (j - 1) ∂P
      else if Even n ∧ Even j then
        (n : ℝ) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) * ∫ ω, |Y ω| ^ (j - 1) ∂P
      else 0 := by
  split_ifs with h1 h2
  · exact rawMoment_studentT_sub_of_odd h1.1 hj hjn hY
  · exact rawMoment_studentT_sub_even_even h2.1 h2.2 hj hjn hY
  · exact rawMoment_studentT_sub_other hjn (by tauto) hY

private lemma deriv_momentScaleFactor {n : ℕ} (hn : 0 < n) (j : ℕ) :
    deriv (momentScaleFactor n j) = fun m : ℝ ↦
      2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) * m *
        (m ^ 2 + (n : ℝ)) ^ ((((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 1) := by
  ext m
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : 0 < m ^ 2 + (n : ℝ) := add_pos_of_nonneg_of_pos (sq_nonneg m) hn'
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 + (n : ℝ)) (2 * m) m := by
    simpa using ((hasDerivAt_pow 2 m).add_const (n : ℝ))
  have h2 := h1.rpow_const (p := ((n : ℝ) - 2 * (j : ℝ) + 1) / 2) (Or.inl hbase.ne')
  change deriv (fun t : ℝ ↦ (t ^ 2 + (n : ℝ)) ^ (((n : ℝ) - 2 * (j : ℝ) + 1) / 2)) m = _
  rw [h2.deriv]
  ring

private lemma deriv2_momentScaleFactor {n : ℕ} (hn : 0 < n) (j : ℕ) (m : ℝ) :
    (deriv^[2] (momentScaleFactor n j)) m =
      2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) *
        (m ^ 2 + (n : ℝ)) ^ ((((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 2) *
        ((n : ℝ) + (2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 1) * m ^ 2) := by
  set α : ℝ := ((n : ℝ) - 2 * (j : ℝ) + 1) / 2
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hbase : 0 < m ^ 2 + (n : ℝ) := add_pos_of_nonneg_of_pos (sq_nonneg m) hn'
  change deriv (deriv (momentScaleFactor n j)) m = _
  rw [deriv_momentScaleFactor hn j]
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * α * t) (2 * α) m := by
    simpa using (hasDerivAt_id m).const_mul (2 * α)
  have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + (n : ℝ)) ^ (α - 1))
      (2 * m * (α - 1) * (m ^ 2 + (n : ℝ)) ^ (α - 1 - 1)) m := by
    convert (((hasDerivAt_pow 2 m).add_const (n : ℝ)).rpow_const (p := α - 1)
      (Or.inl hbase.ne')) using 1
    simp [mul_comm]
  have hprod : HasDerivAt (fun t : ℝ ↦ 2 * α * t * (t ^ 2 + (n : ℝ)) ^ (α - 1))
      (2 * α * (m ^ 2 + (n : ℝ)) ^ (α - 1) +
        2 * α * m * (2 * m * (α - 1) * (m ^ 2 + (n : ℝ)) ^ (α - 1 - 1))) m :=
    h1.mul h2
  rw [hprod.deriv]
  have hrpow : (m ^ 2 + (n : ℝ)) ^ (α - 1) =
      (m ^ 2 + (n : ℝ)) * (m ^ 2 + (n : ℝ)) ^ (α - 2) := by
    rw [show α - 1 = 1 + (α - 2) by ring, Real.rpow_add hbase, Real.rpow_one]
  rw [show α - 1 - 1 = α - 2 by ring, hrpow]
  ring

/-- When `0 < n` and `2 * j ≤ n` (so the exponent `(n - 2 * j + 1) / 2` is at least `1 / 2 > 0`),
`m ↦ momentScaleFactor n j m` is strictly convex on all of `ℝ`. -/
theorem strictConvexOn_momentScaleFactor {n j : ℕ} (hn : 0 < n) (hjn : 2 * j ≤ n) :
    StrictConvexOn ℝ univ (momentScaleFactor n j) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine strictConvexOn_univ_of_deriv2_pos ?_ ?_
  · exact ((continuous_pow 2).add continuous_const).rpow_const
      fun m ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg m) hn').ne'
  · intro m
    rw [deriv2_momentScaleFactor hn j m]
    have hα : (1 / 2 : ℝ) ≤ ((n : ℝ) - 2 * (j : ℝ) + 1) / 2 := by
      have hjn' : 2 * (j : ℝ) ≤ n := by exact_mod_cast hjn
      linarith
    have hcoeff : 0 < 2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) := by linarith
    have hrpow : 0 < (m ^ 2 + (n : ℝ)) ^ ((((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 2) :=
      Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg m) hn') _
    have hquad : 0 < (n : ℝ) + (2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 1) * m ^ 2 := by
      have h2α : 0 ≤ 2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 1 := by linarith
      nlinarith [sq_nonneg m]
    exact mul_pos (mul_pos hcoeff hrpow) hquad

/-- When `0 < n` and `2 * j ≤ n`, `momentScaleFactor n j` attains its strict global minimum at
`m = 0`. -/
theorem momentScaleFactor_strictMin_at_zero {n j : ℕ} (hn : 0 < n) (hjn : 2 * j ≤ n)
    {m : ℝ} (hm : m ≠ 0) :
    momentScaleFactor n j 0 < momentScaleFactor n j m := by
  have hα : 0 < ((n : ℝ) - 2 * (j : ℝ) + 1) / 2 := by
    have hjn' : 2 * (j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < m ^ 2 + (n : ℝ) := lt_add_of_pos_left (n : ℝ) (sq_pos_of_ne_zero hm)
  simpa [momentScaleFactor_def] using Real.rpow_lt_rpow hn'.le hlt hα

/-- When `0 < n` and `n + 1 < 2 * j` (so the exponent `(n - 2 * j + 1) / 2` is negative),
`momentScaleFactor n j` attains its strict global maximum at `m = 0`. -/
theorem momentScaleFactor_strictMax_at_zero {n j : ℕ} (hn : 0 < n) (hjn : n + 1 < 2 * j)
    {m : ℝ} (hm : m ≠ 0) :
    momentScaleFactor n j m < momentScaleFactor n j 0 := by
  have hα : ((n : ℝ) - 2 * (j : ℝ) + 1) / 2 < 0 := by
    have hjn' : (n : ℝ) + 1 < 2 * (j : ℝ) := by exact_mod_cast hjn
    linarith
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hlt : (n : ℝ) < m ^ 2 + (n : ℝ) := lt_add_of_pos_left (n : ℝ) (sq_pos_of_ne_zero hm)
  simpa [momentScaleFactor_def] using Real.rpow_lt_rpow_of_neg hn' hlt hα

/-- When `0 < n` and `n + 1 < 2 * j`, `momentScaleFactor n j` is strictly concave on the central
interval `(-r, r)` where `r = √(n / (2 * j - n))`. -/
theorem strictConcaveOn_momentScaleFactor_Ioo {n j : ℕ} (hn : 0 < n) (hjn : n + 1 < 2 * j) :
    StrictConcaveOn ℝ
      (Ioo (-Real.sqrt ((n : ℝ) / ((2 * j - n : ℕ) : ℝ)))
        (Real.sqrt ((n : ℝ) / ((2 * j - n : ℕ) : ℝ))))
      (momentScaleFactor n j) := by
  set d : ℝ := ((2 * j - n : ℕ) : ℝ)
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hd_pos : 0 < d := by
    dsimp only [d]
    exact_mod_cast (by omega : 0 < 2 * j - n)
  have hα_eq : 2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 1 = -d := by
    have hnat : (n : ℝ) + d = 2 * (j : ℝ) := by
      dsimp only [d]
      exact_mod_cast (by omega : n + (2 * j - n) = 2 * j)
    ring_nf at hnat ⊢
    linarith
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo _ _) ?_ ?_
  · exact (((continuous_pow 2).add continuous_const).rpow_const
      fun m ↦ Or.inl (add_pos_of_nonneg_of_pos (sq_nonneg m) hn').ne').continuousOn
  · intro m hm
    rw [deriv2_momentScaleFactor hn j m, hα_eq]
    have hα : ((n : ℝ) - 2 * (j : ℝ) + 1) / 2 < 0 := by
      have hjn' : (n : ℝ) + 1 < 2 * (j : ℝ) := by exact_mod_cast hjn
      linarith
    have hcoeff : 2 * (((n : ℝ) - 2 * (j : ℝ) + 1) / 2) < 0 := by linarith
    have hrpow : 0 < (m ^ 2 + (n : ℝ)) ^ ((((n : ℝ) - 2 * (j : ℝ) + 1) / 2) - 2) :=
      Real.rpow_pos_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg m) hn') _
    have hsq : m ^ 2 < (n : ℝ) / d := by
      have habs : |m| < Real.sqrt ((n : ℝ) / d) := abs_lt.mpr hm
      have hsq1 : |m| ^ 2 < (Real.sqrt ((n : ℝ) / d)) ^ 2 := by
        nlinarith [abs_nonneg m]
      rw [sq_abs, Real.sq_sqrt (by positivity)] at hsq1
      exact hsq1
    have hquad : 0 < (n : ℝ) + (-d) * m ^ 2 := by
      have hlt : m ^ 2 * d < n := (lt_div_iff₀ hd_pos).mp hsq
      linarith
    exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hcoeff hrpow) hquad

/-- Canonical Student $t$ random variable witness (`id` on `ℝ` under `studentTMeasure n`),
demonstrating that all theorems for `HasLaw Y (studentTMeasure (n : ℝ)) P` are jointly inhabited
for every `1 ≤ j ≤ n`. -/
theorem exists_studentT_witness (n : ℕ) (hn : 0 < n) :
    ∃ (P : Measure ℝ) (Y : ℝ → ℝ),
      IsProbabilityMeasure P ∧ HasLaw Y (studentTMeasure (n : ℝ)) P :=
  ⟨studentTMeasure (n : ℝ), id, isProbabilityMeasure_studentTMeasure (by exact_mod_cast hn),
    ⟨aemeasurable_id, Measure.map_id⟩⟩

/-- Concrete benchmark witness (`n = 2`, `j = 1`, `m = 0`):
`upperPartialMoment id (studentTMeasure 2) 0 1` equals
`√2 * upperPartialMoment id (studentTMeasure 2) 0 0`. -/
theorem upperPartialMoment_studentTMeasure_witness_two_one :
    upperPartialMoment id (studentTMeasure (2 : ℝ)) 0 1 =
      Real.sqrt 2 * upperPartialMoment id (studentTMeasure (2 : ℝ)) 0 0 := by
  have h := upperPartialMoment_studentTMeasure_sub (n := 2) (j := 1) le_rfl (by omega) 0
  simpa [momentScaleFactor_zero, Real.sqrt_eq_rpow,
    show ((2 : ℝ) - 2 * 1 + 1) / 2 = 1 / 2 by norm_num] using h

/-- Sharpness witness: for `n = 2` and `j = 2` (so `n + 1 < 2 * j`), `momentScaleFactor 2 2` is
not convex on `ℝ`, confirming `2 * j ≤ n` cannot be dropped from `strictConvexOn_momentScaleFactor`.
-/
theorem not_convexOn_momentScaleFactor_two_two :
    ¬ ConvexOn ℝ univ (momentScaleFactor 2 2) := by
  intro hconv
  have hconc := strictConcaveOn_momentScaleFactor_Ioo (n := 2) (j := 2) (by omega) (by omega)
  have hsqrt1 : Real.sqrt ((2 : ℝ) / ((2 * 2 - 2 : ℕ) : ℝ)) = 1 := by norm_num
  have h0 : (0 : ℝ) ∈ Ioo (-Real.sqrt ((2 : ℝ) / ((2 * 2 - 2 : ℕ) : ℝ)))
      (Real.sqrt ((2 : ℝ) / ((2 * 2 - 2 : ℕ) : ℝ))) := by rw [hsqrt1]; constructor <;> norm_num
  have h12 : (1 / 2 : ℝ) ∈ Ioo (-Real.sqrt ((2 : ℝ) / ((2 * 2 - 2 : ℕ) : ℝ)))
      (Real.sqrt ((2 : ℝ) / ((2 * 2 - 2 : ℕ) : ℝ))) := by rw [hsqrt1]; constructor <;> norm_num
  have hlt := hconc.2 h0 h12 (by norm_num) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hle := hconv.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  linarith

/-- Sharpness witness: for `n = 2` and `j = 2` (`1 ≤ j ≤ n`, `n + 1 < 2 * j`),
`momentScaleFactor 2 2` (`m ↦ (m ^ 2 + 2) ^ (-1 / 2)`) is not concave on all of `ℝ` (only on
`(-1, 1)`), since `momentScaleFactor 2 2 2 < (1 / 2) * momentScaleFactor 2 2 0 +
(1 / 2) * momentScaleFactor 2 2 4`. -/
theorem not_concaveOn_momentScaleFactor_two_two :
    ¬ ConcaveOn ℝ univ (momentScaleFactor 2 2) := by
  intro hconc
  have hle := hconc.2 (mem_univ (0 : ℝ)) (mem_univ (4 : ℝ))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  have hval : ∀ x : ℝ, momentScaleFactor 2 2 x = (Real.sqrt (x ^ 2 + 2))⁻¹ := fun x ↦ by
    rw [momentScaleFactor_def]; push_cast
    rw [show ((2 : ℝ) - 2 * 2 + 1) / 2 = -(1 / 2 : ℝ) by norm_num,
      Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow]
  simp only [smul_eq_mul, mul_zero, zero_add] at hle
  rw [show (1 / 2 : ℝ) * 4 = 2 by norm_num, hval 0, hval 4, hval 2,
    show Real.sqrt ((0 : ℝ) ^ 2 + 2) = Real.sqrt 2 by norm_num,
    show Real.sqrt ((4 : ℝ) ^ 2 + 2) = 3 * Real.sqrt 2 by
      rw [show (4 : ℝ) ^ 2 + 2 = (3 : ℝ) ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
        Real.sqrt_sq (by positivity)],
    show Real.sqrt ((2 : ℝ) ^ 2 + 2) = Real.sqrt 3 * Real.sqrt 2 by
      rw [show (2 : ℝ) ^ 2 + 2 = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]] at hle
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hle hs2.le
  rw [show Real.sqrt 2 * (1 / 2 * (Real.sqrt 2)⁻¹ + 1 / 2 * (3 * Real.sqrt 2)⁻¹) = 2 / 3 by
      field_simp [hs2.ne']; ring,
    show Real.sqrt 2 * (Real.sqrt 3 * Real.sqrt 2)⁻¹ = (Real.sqrt 3)⁻¹ by
      field_simp [hs2.ne', hs3.ne'],
    le_inv_comm₀ (by norm_num) hs3] at hmul
  have hsq : Real.sqrt 3 ^ 2 ≤ ((2 / 3 : ℝ)⁻¹) ^ 2 := pow_le_pow_left₀ hs3.le hmul 2
  rw [Real.sq_sqrt (by norm_num)] at hsq
  norm_num at hsq

end InterOrderRelations

end Papers.arxiv_2209_12855

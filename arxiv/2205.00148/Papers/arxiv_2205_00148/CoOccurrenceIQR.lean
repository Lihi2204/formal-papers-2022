module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jake Ryland Williams, Hunter Scott
   Heidenreich, "To Know by the Company Words Keep and What Else Lies in the Vicinity",
   arXiv:2205.00148 (v1), https://arxiv.org/abs/2205.00148. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Conditional
public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2205_00148.CoOccurrenceIFM

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Co-Occurrence Information Quality Ratio (IQR) and Dependence Density Model

Formalizes the co-occurrence Information Quality Ratio (`IQR`), its normalized bounds and
independence/determinism characterizations, its vanishing on the Independent Frequencies Model
(`IFM`), and the power-law linguistic dependence density model from Section 5.1 and Appendix E.2
of Williams and Heidenreich (`arXiv:2205.00148v1`).

## Main declarations

- `Papers.arxiv_2205_00148.infoQualityRatio`: Information Quality Ratio
  `\mathcal{I}_{k,m} = I(X; Y) / H(X, Y)` for a joint measure on `V × V`.
- `Papers.arxiv_2205_00148.infoQualityRatio_eq_sum_div`: explicit sum-of-logarithms formula
  matching Section 5.1.
- `Papers.arxiv_2205_00148.infoQualityRatio_nonneg`, `infoQualityRatio_le_one`,
  `infoQualityRatio_eq_zero_iff`, `infoQualityRatio_eq_one_iff`: `[0, 1]` bounds and
  characterizations of zero (product independence) and unit (mutual determinism) IQR.
- `Papers.arxiv_2205_00148.coocPMF`, `infoQualityRatio_ifmMatrix_eq_zero`: empirical
  co-occurrence `PMF` construction and proof that the IFM yields `IQR = 0`.
- `Papers.arxiv_2205_00148.depCDF`, `depCDF_eq_integral_ratio`: power-law cumulative
  distribution function `G_m = (m / m_max)^{1 - ν}` and its integral ratio representation.
- `Papers.arxiv_2205_00148.paperSentenceCoocCount`, `exactSentenceCoocCount`,
  `card_coocPairs_eq_exactSentenceCoocCount`, `paperSentenceCoocCount_eq_exact_pred`: exact
  ordered sliding-window co-occurrence pair count and its relation to the paper's formula.
- `Papers.arxiv_2205_00148.exactSamplingRate`, `depDensityModel`, `depDensityModel_of_le`:
  sliding-window co-occurrence sampling rate `q_m \in [0, 1]` and parametric dependence model
  `\hat{\mathcal{I}}_{k,m}`.

## Source correspondence

- `acl_latex.tex:224-234` (Section 5.1, "Quantifying Independence"): definition and sum formula of
  `\mathcal{I}_{k,m}`, bounds `\mathcal{I}_{k,m} \in [0, 1]`, independence limit
  `\mathcal{I}_{k,m} = 0`, and binary examples illustrating `0 < \mathcal{I}_{k,m} < 0.5`.
- `acl_latex.tex:445-464` (Appendix E.2): power-law CDF
  `G_m`, per-sentence co-occurrence count `T_{L,m}`, total co-occurrences `T_m`, sampling rate
  `q_m`, and dependence density model `\hat{\mathcal{I}}_{k,m}`.

## Formalization Notes

- In `acl_latex.tex:450-455`, the paper writes `T_{L,m} = (\min(m, L) - 1)(2L - \min(m, L))` and
  `T_m = \sum_{L=1}^{m} S_L T_{L,m}`. For an `m`-radius sliding window (`1 ≤ |i - j| ≤ m`), the
  exact count of ordered distinct token pairs per sentence of length `L` is
  `min m (L - 1) * (2 * L - min m (L - 1) - 1)`, so `paperSentenceCoocCount L m` equals
  `exactSentenceCoocCount L (m - 1)` for `1 ≤ m` (for example, `paperSentenceCoocCount L 1 = 0`
  whereas `exactSentenceCoocCount L 1 = 2 * (L - 1)` for `1 ≤ L`), and the total co-occurrence
  sum ranges over `1 ≤ L ≤ L_max` (`exactTotalCooc`) rather than `1 ≤ L ≤ m`.
- In `acl_latex.tex:226`, the denominator index notation `P^m_{t,v} \log P^m_{i,j}` stands for
  `P^m_{t,s} \log P^m_{t,s}`.
-/

public section

namespace Papers.arxiv_2205_00148

open MeasureTheory ProbabilityTheory InformationTheory

section InfoQualityRatioDef

variable {V : Type*} [Fintype V] [MeasurableSpace V]

/-- Information Quality Ratio (IQR) `\mathcal{I}_{k,m} = I(X; Y) / H(X, Y)` normalizing mutual
information by joint Shannon entropy for a joint measure `ρ` on `V × V` (`acl_latex.tex:226`). -/
noncomputable def infoQualityRatio (ρ : Measure (V × V)) : ℝ :=
  (mutualInfo ρ).toReal / shannonEntropyReal ρ

/-- Definitional unfolding of `infoQualityRatio`. -/
lemma infoQualityRatio_def (ρ : Measure (V × V)) :
    infoQualityRatio ρ = (mutualInfo ρ).toReal / shannonEntropyReal ρ := by
  rw [infoQualityRatio]

end InfoQualityRatioDef

section InfoQualityRatioProps

variable {V : Type*} [Fintype V] [MeasurableSpace V] [MeasurableSingletonClass V]

private lemma snd_real_singleton_eq_sum_pair (ρ : Measure (V × V)) [IsFiniteMeasure ρ] (s : V) :
    ρ.snd.real {s} = ∑ t : V, ρ.real {(t, s)} := by
  have hsnd : ρ.snd {s} = ∑ t : V, ρ {(t, s)} := by
    rw [Measure.snd_apply (measurableSet_singleton s),
      show Prod.snd ⁻¹' ({s} : Set V) =
        ((Finset.univ ×ˢ ({s} : Finset V) : Finset (V × V)) : Set (V × V)) by
        ext ⟨t', s'⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
  rw [Measure.real, hsnd, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top ρ _]
  rfl

private lemma fst_real_singleton_eq_sum_pair (ρ : Measure (V × V)) [IsFiniteMeasure ρ] (t : V) :
    ρ.fst.real {t} = ∑ s : V, ρ.real {(t, s)} := by
  rw [← Measure.snd_map_swap, snd_real_singleton_eq_sum_pair]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Measure.real, Measure.map_apply measurable_swap (measurableSet_singleton _),
    show Prod.swap ⁻¹' ({(s, t)} : Set (V × V)) = {(t, s)} by ext ⟨a, b⟩; simp [and_comm],
    Measure.real]

/-- Explicit sum-of-logarithms expression for the Information Quality Ratio matching
`acl_latex.tex:226`:
`IQR(ρ) = - (∑ t, ∑ s, P(t,s) log(P(t,s) / (p_X(t) p_Y(s)))) / (∑ t, ∑ s, P(t,s) log P(t,s))`. -/
theorem infoQualityRatio_eq_sum_div (ρ : Measure (V × V)) [IsProbabilityMeasure ρ] :
    infoQualityRatio ρ =
      - (∑ t : V, ∑ s : V,
          ρ.real {(t, s)} * Real.log (ρ.real {(t, s)} / (ρ.fst.real {t} * ρ.snd.real {s}))) /
        (∑ t : V, ∑ s : V, ρ.real {(t, s)} * Real.log (ρ.real {(t, s)})) := by
  rw [infoQualityRatio_def, toReal_mutualInfo_eq ρ]
  have hden : (∑ t : V, ∑ s : V, ρ.real {(t, s)} * Real.log (ρ.real {(t, s)})) =
      -shannonEntropyReal ρ := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Real.negMulLog]; ring
  have hnum_term : ∀ (t s : V),
      ρ.real {(t, s)} * Real.log (ρ.real {(t, s)} / (ρ.fst.real {t} * ρ.snd.real {s})) =
        ρ.real {(t, s)} * Real.log (ρ.real {(t, s)}) -
          ρ.real {(t, s)} * Real.log (ρ.fst.real {t}) -
          ρ.real {(t, s)} * Real.log (ρ.snd.real {s}) := fun t s ↦ by
    by_cases hts : ρ.real {(t, s)} = 0
    · simp [hts]
    · have hts_pos : 0 < ρ.real {(t, s)} := lt_of_le_of_ne measureReal_nonneg (Ne.symm hts)
      have hfst_pos : 0 < ρ.fst.real {t} := lt_of_lt_of_le hts_pos <| by
        rw [fst_real_singleton_eq_sum_pair]
        exact Finset.single_le_sum (f := fun s' ↦ ρ.real {(t, s')})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ s)
      have hsnd_pos : 0 < ρ.snd.real {s} := lt_of_lt_of_le hts_pos <| by
        rw [snd_real_singleton_eq_sum_pair]
        exact Finset.single_le_sum (f := fun t' ↦ ρ.real {(t', s)})
          (fun _ _ ↦ measureReal_nonneg) (Finset.mem_univ t)
      rw [Real.log_div hts (mul_pos hfst_pos hsnd_pos).ne',
        Real.log_mul hfst_pos.ne' hsnd_pos.ne']
      ring
  have hfst_sum : (∑ t : V, ∑ s : V, ρ.real {(t, s)} * Real.log (ρ.fst.real {t})) =
      -shannonEntropyReal ρ.fst := by
    rw [shannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.sum_mul, ← fst_real_singleton_eq_sum_pair, Real.negMulLog]; ring
  have hsnd_sum : (∑ t : V, ∑ s : V, ρ.real {(t, s)} * Real.log (ρ.snd.real {s})) =
      -shannonEntropyReal ρ.snd := by
    rw [Finset.sum_comm, shannonEntropyReal_def, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.sum_mul, ← snd_real_singleton_eq_sum_pair, Real.negMulLog]; ring
  have hnum : (∑ t : V, ∑ s : V,
      ρ.real {(t, s)} * Real.log (ρ.real {(t, s)} / (ρ.fst.real {t} * ρ.snd.real {s}))) =
      shannonEntropyReal ρ.fst + shannonEntropyReal ρ.snd - shannonEntropyReal ρ := by
    simp_rw [hnum_term, Finset.sum_sub_distrib]
    rw [hden, hfst_sum, hsnd_sum]; ring
  rw [hnum, hden, neg_div_neg_eq]

private lemma shannonEntropyReal_sub_toReal_mutualInfo (ρ : Measure (V × V))
    [IsProbabilityMeasure ρ] :
    shannonEntropyReal ρ - (mutualInfo ρ).toReal =
      condEntropyReal ρ + condEntropyReal (ρ.map Prod.swap) := by
  linarith [toReal_mutualInfo_eq ρ, shannonEntropyReal_eq_snd_add_condEntropyReal ρ,
    shannonEntropyReal_eq_fst_add_condEntropyReal_swap ρ]

omit [MeasurableSingletonClass V] in
/-- The Information Quality Ratio of any joint probability measure is nonnegative. -/
theorem infoQualityRatio_nonneg (ρ : Measure (V × V)) [IsProbabilityMeasure ρ] :
    0 ≤ infoQualityRatio ρ := by
  rw [infoQualityRatio_def]
  exact div_nonneg ENNReal.toReal_nonneg (shannonEntropyReal_nonneg ρ)

/-- The Information Quality Ratio of any joint probability measure is at most `1`. -/
theorem infoQualityRatio_le_one (ρ : Measure (V × V)) [IsProbabilityMeasure ρ] :
    infoQualityRatio ρ ≤ 1 := by
  rw [infoQualityRatio_def]
  have hdiff := shannonEntropyReal_sub_toReal_mutualInfo ρ
  have h1 : 0 ≤ condEntropyReal ρ := condEntropyReal_nonneg ρ
  have h2 : 0 ≤ condEntropyReal (ρ.map Prod.swap) := condEntropyReal_nonneg _
  exact div_le_one_of_le₀ (by linarith) (shannonEntropyReal_nonneg ρ)

/-- For a joint probability measure with positive joint Shannon entropy, `IQR(ρ) = 0` if and
only if the coordinates are independent (`ρ = ρ.fst.prod ρ.snd`). -/
theorem infoQualityRatio_eq_zero_iff {ρ : Measure (V × V)} [IsProbabilityMeasure ρ]
    (hH : 0 < shannonEntropyReal ρ) :
    infoQualityRatio ρ = 0 ↔ ρ = ρ.fst.prod ρ.snd := by
  rw [infoQualityRatio_def, div_eq_zero_iff, or_iff_left hH.ne',
    ENNReal.toReal_eq_zero_iff, or_iff_left (mutualInfo_ne_top_of_fintype ρ),
    mutualInfo_eq_zero_iff]

/-- For a joint probability measure with positive joint Shannon entropy, `IQR(ρ) = 1` if and
only if each coordinate is a deterministic function of the other (`H(X | Y) = H(Y | X) = 0`). -/
theorem infoQualityRatio_eq_one_iff {ρ : Measure (V × V)} [IsProbabilityMeasure ρ]
    (hH : 0 < shannonEntropyReal ρ) :
    infoQualityRatio ρ = 1 ↔
      condEntropyReal ρ = 0 ∧ condEntropyReal (ρ.map Prod.swap) = 0 := by
  rw [infoQualityRatio_def, div_eq_one_iff_eq hH.ne', eq_comm, ← sub_eq_zero,
    shannonEntropyReal_sub_toReal_mutualInfo ρ]
  exact add_eq_zero_iff_of_nonneg (condEntropyReal_nonneg ρ) (condEntropyReal_nonneg _)

end InfoQualityRatioProps

section CoocPMF

variable {V : Type*} [Fintype V]

/-- Empirical joint probability mass function `P^m_{t,s} = F^m_{t,s} / M^m_F` associated with a
nonnegative co-occurrence matrix `F` having strictly positive total mass (`acl_latex.tex:227`). -/
noncomputable def coocPMF (F : V → V → ℝ) (hF : ∀ t s : V, 0 ≤ F t s)
    (hM : 0 < coocTotal F) : PMF (V × V) :=
  PMF.ofFintype (fun p : V × V ↦ ENNReal.ofReal (F p.1 p.2 / coocTotal F)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ div_nonneg (hF p.1 p.2) hM.le),
      Fintype.sum_prod_type]
    simp_rw [← Finset.sum_div]
    rw [← coocTotal_def, div_self hM.ne', ENNReal.ofReal_one])

/-- Definitional unfolding of `coocPMF`. -/
lemma coocPMF_def (F : V → V → ℝ) (hF : ∀ t s : V, 0 ≤ F t s) (hM : 0 < coocTotal F) :
    coocPMF F hF hM =
      PMF.ofFintype (fun p : V × V ↦ ENNReal.ofReal (F p.1 p.2 / coocTotal F)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun p _ ↦ div_nonneg (hF p.1 p.2) hM.le),
          Fintype.sum_prod_type]
        simp_rw [← Finset.sum_div]
        rw [← coocTotal_def, div_self hM.ne', ENNReal.ofReal_one]) := by
  rw [coocPMF]

/-- Pointwise evaluation of `coocPMF`. -/
@[simp] theorem coocPMF_apply (F : V → V → ℝ) (hF : ∀ t s : V, 0 ≤ F t s)
    (hM : 0 < coocTotal F) (p : V × V) :
    coocPMF F hF hM p = ENNReal.ofReal (F p.1 p.2 / coocTotal F) := by
  rw [coocPMF_def, PMF.ofFintype_apply]

/-- The empirical joint distribution of the Independent Frequencies Model (`ifmMatrix m f`) is a
product measure, so its Information Quality Ratio vanishes identically (`acl_latex.tex:222`). -/
theorem infoQualityRatio_ifmMatrix_eq_zero [MeasurableSpace V] [MeasurableSingletonClass V]
    [Nonempty V] {m : ℕ} (hm : 0 < m) {f : V → ℝ} (hf : ∀ t : V, 0 < f t)
    (hF : ∀ t s : V, 0 ≤ ifmMatrix m f t s) (hM : 0 < coocTotal (ifmMatrix m f)) :
    infoQualityRatio (coocPMF (ifmMatrix m f) hF hM).toMeasure = 0 := by
  set ρ := (coocPMF (ifmMatrix m f) hF hM).toMeasure
  have htot : 0 < totalTokens f := totalTokens_pos hf
  have hmass : coocTotal (ifmMatrix m f) = 2 * (m : ℝ) * totalTokens f :=
    coocTotal_ifmMatrix m htot.ne'
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hsing : ∀ t s : V,
      ρ {(t, s)} = ENNReal.ofReal (f t / totalTokens f) * ENNReal.ofReal (f s / totalTokens f) := by
    intro t s
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), coocPMF_apply,
      ifmMatrix_def, hmass]
    have hrat : ((2 * (m : ℝ) * f t * f s) / totalTokens f) / (2 * (m : ℝ) * totalTokens f) =
        (f t / totalTokens f) * (f s / totalTokens f) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have htot_ne : totalTokens f ≠ 0 := htot.ne'
      field_simp [hm_ne, htot_ne]
    rw [hrat, ENNReal.ofReal_mul (div_nonneg (hf t).le htot.le)]
  have hsum_unigram : ∑ w : V, ENNReal.ofReal (f w / totalTokens f) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun w _ ↦ div_nonneg (hf w).le htot.le),
      ← Finset.sum_div, ← totalTokens_def, div_self htot.ne', ENNReal.ofReal_one]
  have hfst : ∀ t : V, ρ.fst {t} = ENNReal.ofReal (f t / totalTokens f) := by
    intro t
    rw [Measure.fst_apply (measurableSet_singleton t),
      show Prod.fst ⁻¹' ({t} : Set V) =
        ((({t} : Finset V) ×ˢ Finset.univ : Finset (V × V)) : Set (V × V)) by
        ext ⟨a, b⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product, Finset.sum_singleton]
    simp_rw [hsing, ← Finset.mul_sum, hsum_unigram, mul_one]
  have hsnd : ∀ s : V, ρ.snd {s} = ENNReal.ofReal (f s / totalTokens f) := by
    intro s
    rw [Measure.snd_apply (measurableSet_singleton s),
      show Prod.snd ⁻¹' ({s} : Set V) =
        ((Finset.univ ×ˢ ({s} : Finset V) : Finset (V × V)) : Set (V × V)) by
        ext ⟨a, b⟩; simp [eq_comm],
      ← sum_measure_singleton, Finset.sum_product_right, Finset.sum_singleton]
    simp_rw [hsing, ← Finset.sum_mul, hsum_unigram, one_mul]
  have hprod : ρ = ρ.fst.prod ρ.snd := by
    refine Measure.ext_of_singleton fun ⟨t, s⟩ ↦ ?_
    rw [hsing, ← Set.singleton_prod_singleton, Measure.prod_prod, hfst, hsnd]
  rw [infoQualityRatio_def, mutualInfo_eq_zero_iff.mpr hprod, ENNReal.toReal_zero, zero_div]

end CoocPMF

section ConcreteExamples

/-- Concrete witness: the perfectly correlated diagonal Boolean measure has `IQR = 1`. -/
theorem infoQualityRatio_diagonalBoolMeasure :
    infoQualityRatio diagonalBoolMeasure = 1 := by
  rw [infoQualityRatio_def, mutualInfo_diagonalBoolMeasure,
    ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)]
  have hH : shannonEntropyReal diagonalBoolMeasure = Real.log 2 := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, Measure.real, diagonalBoolMeasure_singleton]
    norm_num [Real.negMulLog]
    rw [one_div, Real.log_inv]
    ring
  rw [hH, div_self (Real.log_pos one_lt_two).ne']

/-- Concrete witness: the independent uniform product Boolean measure has `IQR = 0`. -/
theorem infoQualityRatio_uniformBoolMeasure_prod :
    infoQualityRatio (uniformBoolMeasure.prod uniformBoolMeasure) = 0 := by
  rw [infoQualityRatio_def, mutualInfo_prod, ENNReal.toReal_zero, zero_div]

/-- Concrete witness: a partially correlated `Bool × Bool` joint probability measure with
weights `(3/8, 1/8, 1/8, 3/8)` satisfies `0 < IQR < 0.5`, illustrating the sub-half regime
reported in `acl_latex.tex:229,437`. -/
theorem exists_bool_infoQualityRatio_lt_half :
    ∃ ρ : Measure (Bool × Bool), IsProbabilityMeasure ρ ∧
      0 < infoQualityRatio ρ ∧ infoQualityRatio ρ < 1 / 2 := by
  let w : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 3 / 8 else 1 / 8
  let p : PMF (Bool × Bool) := PMF.ofFintype (fun z ↦ ENNReal.ofReal (w z)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun z _ ↦ by dsimp [w]; split_ifs <;> norm_num),
      Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, w]
    norm_num)
  refine ⟨p.toMeasure, inferInstance, ?_⟩
  have hp_real : ∀ z : Bool × Bool, p.toMeasure.real {z} = w z := fun z ↦ by
    rw [Measure.real, p.toMeasure_apply_singleton _ (measurableSet_singleton _)]
    change (ENNReal.ofReal (w z)).toReal = w z
    exact ENNReal.toReal_ofReal (by dsimp [w]; split_ifs <;> norm_num)
  have hH_joint : shannonEntropyReal p.toMeasure = 3 * Real.log 2 - (3 / 4) * Real.log 3 := by
    rw [shannonEntropyReal_def, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, hp_real, w, Real.negMulLog]
    norm_num
    have h1 : Real.log ((3 : ℝ) / 8) = Real.log 3 - 3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (8 : ℝ) = 2 ^ 3 by norm_num,
        Real.log_pow]
      push_cast
      ring
    have h2 : Real.log ((1 : ℝ) / 8) = -3 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one,
        show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
      push_cast
      ring
    rw [h1, h2]
    ring
  have hH_marg : ∀ μ : Measure Bool,
      (∀ b : Bool, μ.real {b} = 1 / 2) → shannonEntropyReal μ = Real.log 2 := fun μ hμ ↦ by
    rw [shannonEntropyReal_def]
    simp only [Fintype.sum_bool, hμ, Real.negMulLog]
    norm_num
    rw [one_div, Real.log_inv]
    ring
  have hfst : ∀ b : Bool, p.toMeasure.fst.real {b} = 1 / 2 := fun b ↦ by
    rw [fst_real_singleton_eq_sum_pair]
    cases b <;> simp only [Fintype.sum_bool, hp_real, w] <;> norm_num
  have hsnd : ∀ b : Bool, p.toMeasure.snd.real {b} = 1 / 2 := fun b ↦ by
    rw [snd_real_singleton_eq_sum_pair]
    cases b <;> simp only [Fintype.sum_bool, hp_real, w] <;> norm_num
  have hI : (mutualInfo p.toMeasure).toReal = (3 / 4) * Real.log 3 - Real.log 2 := by
    rw [toReal_mutualInfo_eq, hH_marg _ hfst, hH_marg _ hsnd, hH_joint]
    ring
  have hI_pos : 0 < (mutualInfo p.toMeasure).toReal := by
    rw [hI]
    have hlog : ((4 : ℕ) : ℝ) * Real.log 2 < ((3 : ℕ) : ℝ) * Real.log 3 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    norm_num at hlog
    linarith
  have h_half : 2 * (mutualInfo p.toMeasure).toReal < shannonEntropyReal p.toMeasure := by
    rw [hI, hH_joint]
    have hlog : ((9 : ℕ) : ℝ) * Real.log 3 < ((20 : ℕ) : ℝ) * Real.log 2 := by
      rw [← Real.log_pow, ← Real.log_pow]
      exact Real.log_lt_log (by norm_num) (by norm_num)
    norm_num at hlog
    linarith
  have hH_pos : 0 < shannonEntropyReal p.toMeasure := by linarith
  refine ⟨?_, ?_⟩
  · rw [infoQualityRatio_def]
    exact div_pos hI_pos hH_pos
  · rw [infoQualityRatio_def, div_lt_div_iff₀ hH_pos zero_lt_two]
    linarith

end ConcreteExamples

section DependenceDensityModel

/-- Power-law cumulative distribution function `G_m = (m / m_max)^{1 - ν}` for `m ≤ m_max` and
`G_m = 1` for `m > m_max` modeling covered linguistic dependencies (`acl_latex.tex:448-450`). -/
noncomputable def depCDF (ν m_max m : ℝ) : ℝ :=
  if m ≤ m_max then (m / m_max) ^ (1 - ν) else 1

/-- Definitional unfolding of `depCDF`. -/
lemma depCDF_def (ν m_max m : ℝ) :
    depCDF ν m_max m = if m ≤ m_max then (m / m_max) ^ (1 - ν) else 1 := by
  rw [depCDF]

/-- For `ν < 1` and `0 ≤ m ≤ m_max` with `0 < m_max`, `depCDF ν m_max m` equals the normalized
power-law integral `(∫_0^m x^{-ν} dx) / (∫_0^{m_max} x^{-ν} dx)` (`acl_latex.tex:448`). -/
theorem depCDF_eq_integral_ratio {ν m_max m : ℝ} (hν₁ : ν < 1) (hm : 0 ≤ m)
    (hm_le : m ≤ m_max) (hm_max : 0 < m_max) :
    (∫ x in (0 : ℝ)..m, x ^ (-ν)) / (∫ x in (0 : ℝ)..m_max, x ^ (-ν)) =
      depCDF ν m_max m := by
  have hexp : 0 < 1 - ν := sub_pos.mpr hν₁
  have hr : -1 < -ν := by linarith
  have h1 : -ν + 1 = 1 - ν := by ring
  have hint_m : ∫ x in (0 : ℝ)..m, x ^ (-ν) = m ^ (1 - ν) / (1 - ν) := by
    rw [integral_rpow (Or.inl hr), h1, Real.zero_rpow hexp.ne', sub_zero]
  have hint_max : ∫ x in (0 : ℝ)..m_max, x ^ (-ν) = m_max ^ (1 - ν) / (1 - ν) := by
    rw [integral_rpow (Or.inl hr), h1, Real.zero_rpow hexp.ne', sub_zero]
  rw [hint_m, hint_max, depCDF_def, div_div_div_cancel_right₀ hexp.ne', Real.div_rpow hm hm_max.le]
  simp only [hm_le, ↓reduceIte]

/-- `depCDF` is nonnegative when `0 ≤ m` and `0 < m_max`. -/
theorem depCDF_nonneg (ν : ℝ) {m_max m : ℝ} (hm_max : 0 < m_max) (hm : 0 ≤ m) :
    0 ≤ depCDF ν m_max m := by
  rw [depCDF_def]
  split_ifs
  · exact Real.rpow_nonneg (div_nonneg hm hm_max.le) _
  · exact zero_le_one

/-- `depCDF` is bounded above by `1` when `ν < 1`, `0 < m_max`, and `0 ≤ m`. -/
theorem depCDF_le_one {ν m_max m : ℝ} (hν₁ : ν < 1) (hm_max : 0 < m_max) (hm : 0 ≤ m) :
    depCDF ν m_max m ≤ 1 := by
  rw [depCDF_def]
  split_ifs with hle
  · exact Real.rpow_le_one (div_nonneg hm hm_max.le) ((div_le_one hm_max).mpr hle)
      (sub_nonneg.mpr hν₁.le)
  · exact le_rfl

/-- `depCDF` is monotone in the window size `m ≥ 0` for `ν < 1` and `0 < m_max`. -/
theorem depCDF_monotone {ν m_max m₁ m₂ : ℝ} (hν₁ : ν < 1) (hm_max : 0 < m_max)
    (hm₁ : 0 ≤ m₁) (h12 : m₁ ≤ m₂) :
    depCDF ν m_max m₁ ≤ depCDF ν m_max m₂ := by
  rw [depCDF_def, depCDF_def]
  split_ifs with h₁ h₂ h₂
  · exact Real.rpow_le_rpow (div_nonneg hm₁ hm_max.le)
      (div_le_div_of_nonneg_right h12 hm_max.le) (sub_nonneg.mpr hν₁.le)
  · exact Real.rpow_le_one (div_nonneg hm₁ hm_max.le) ((div_le_one hm_max).mpr h₁)
      (sub_nonneg.mpr hν₁.le)
  · exact absurd (h12.trans h₂) h₁
  · exact le_rfl

/-- Paper's stated per-sentence co-occurrence count formula
`T_{L,m} = (min m L - 1) * (2 * L - min m L)` (`acl_latex.tex:452`). -/
def paperSentenceCoocCount (L m : ℕ) : ℕ :=
  (min m L - 1) * (2 * L - min m L)

/-- Definitional unfolding of `paperSentenceCoocCount`. -/
lemma paperSentenceCoocCount_def (L m : ℕ) :
    paperSentenceCoocCount L m = (min m L - 1) * (2 * L - min m L) := by
  rw [paperSentenceCoocCount]

/-- Exact ordered co-occurrence pair count `min m (L - 1) * (2 * L - min m (L - 1) - 1)` for
distinct token positions within sliding-window radius `m` in a sentence of length `L`. -/
def exactSentenceCoocCount (L m : ℕ) : ℕ :=
  min m (L - 1) * (2 * L - min m (L - 1) - 1)

/-- Definitional unfolding of `exactSentenceCoocCount`. -/
lemma exactSentenceCoocCount_def (L m : ℕ) :
    exactSentenceCoocCount L m = min m (L - 1) * (2 * L - min m (L - 1) - 1) := by
  rw [exactSentenceCoocCount]

private lemma card_fin_natAbs_sub_le (L m : ℕ) :
    (Finset.univ.filter (fun i : Fin L ↦ Int.natAbs ((i : ℤ) - (L : ℤ)) ≤ m)).card = min m L := by
  have hsub_val : ∀ x : ℕ, x < L → Int.natAbs ((x : ℤ) - (L : ℤ)) = L - x := fun x hx ↦ by
    have hneg : (x : ℤ) - (L : ℤ) = -((L - x : ℕ) : ℤ) := by omega
    rw [hneg, Int.natAbs_neg, Int.natAbs_natCast]
  have heq : (Finset.univ.filter (fun i : Fin L ↦ Int.natAbs ((i : ℤ) - (L : ℤ)) ≤ m)).image
      Fin.val = Finset.Ico (L - m) L := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rw [hsub_val i.1 i.2] at hi
      exact ⟨by omega, i.2⟩
    · rintro ⟨h1, h2⟩
      refine ⟨⟨x, h2⟩, ?_, rfl⟩
      rw [hsub_val x h2]
      omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]
  omega

private lemma exactSentenceCoocCount_succ (L m : ℕ) :
    exactSentenceCoocCount (L + 1) m = exactSentenceCoocCount L m + 2 * min m L := by
  simp only [exactSentenceCoocCount_def]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · rcases le_or_gt m (L - 1) with hm | hm
    · rw [Nat.min_eq_left (show m ≤ L + 1 - 1 by omega), Nat.min_eq_left hm,
        Nat.min_eq_left (show m ≤ L by omega),
        show 2 * (L + 1) - m - 1 = (2 * L - m - 1) + 2 by omega]
      ring
    · have h2 : 2 * L - (L - 1) - 1 = L := by omega
      have h3 : 2 * (L + 1) - (L + 1 - 1) - 1 = L + 1 := by omega
      rw [Nat.min_eq_right (show L + 1 - 1 ≤ m by omega),
        Nat.min_eq_right (show L - 1 ≤ m by omega),
        Nat.min_eq_right (show L ≤ m by omega), h2, h3, Nat.add_sub_cancel]
      zify [show 1 ≤ L by omega]
      ring

private lemma natAbs_sub_symm_fin {L : ℕ} (j : Fin L) :
    Int.natAbs (((Fin.last L : Fin (L + 1)) : ℤ) - (j.castSucc : ℤ)) =
      Int.natAbs ((j : ℤ) - (L : ℤ)) := by
  rw [Fin.val_last, Fin.val_castSucc, ← Int.natAbs_neg, neg_sub]

/-- Combinatorial count of ordered distinct token position pairs `(i, j)` in a sentence of length
`L` within sliding-window radius `m` (`|i - j| ≤ m`) equals `exactSentenceCoocCount L m`. -/
theorem card_coocPairs_eq_exactSentenceCoocCount (L m : ℕ) :
    (Finset.univ.filter (fun p : Fin L × Fin L ↦
      p.1 ≠ p.2 ∧ Int.natAbs ((p.1 : ℤ) - p.2) ≤ m)).card =
      exactSentenceCoocCount L m := by
  induction L with
  | zero => simp [exactSentenceCoocCount_def]
  | succ L ih =>
    rw [exactSentenceCoocCount_succ, ← ih]
    let P : Fin (L + 1) × Fin (L + 1) → Prop :=
      fun p ↦ p.1 ≠ p.2 ∧ Int.natAbs ((p.1 : ℤ) - p.2) ≤ m
    let Q : Fin L × Fin L → Prop :=
      fun p ↦ p.1 ≠ p.2 ∧ Int.natAbs ((p.1 : ℤ) - p.2) ≤ m
    let R : Fin L → Prop := fun i ↦ Int.natAbs ((i : ℤ) - (L : ℤ)) ≤ m
    let e0 : Fin L × Fin L ↪ Fin (L + 1) × Fin (L + 1) :=
      ⟨fun p ↦ (p.1.castSucc, p.2.castSucc), fun a b h ↦
        Prod.ext (Fin.castSucc_inj.mp (Prod.mk.inj h).1)
          (Fin.castSucc_inj.mp (Prod.mk.inj h).2)⟩
    let e1 : Fin L ↪ Fin (L + 1) × Fin (L + 1) :=
      ⟨fun i ↦ (i.castSucc, Fin.last L), fun _ _ h ↦
        Fin.castSucc_inj.mp (Prod.mk.inj h).1⟩
    let e2 : Fin L ↪ Fin (L + 1) × Fin (L + 1) :=
      ⟨fun j ↦ (Fin.last L, j.castSucc), fun _ _ h ↦
        Fin.castSucc_inj.mp (Prod.mk.inj h).2⟩
    let S0 := (Finset.univ.filter Q).map e0
    let S1 := (Finset.univ.filter R).map e1
    let S2 := (Finset.univ.filter R).map e2
    have hunion : Finset.univ.filter P = S0 ∪ (S1 ∪ S2) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_map, S0, S1, S2]
      refine Fin.lastCases ?_ (fun i ↦ ?_) a <;> refine Fin.lastCases ?_ (fun j ↦ ?_) b
      · constructor
        · intro h; exact absurd rfl h.1
        · rintro (⟨p, _, hp⟩ | ⟨i, _, hi⟩ | ⟨j, _, hj⟩)
          · exact False.elim (Fin.castSucc_ne_last p.1 (Prod.mk.inj hp).1)
          · exact False.elim (Fin.castSucc_ne_last i (Prod.mk.inj hi).1)
          · exact False.elim (Fin.castSucc_ne_last j (Prod.mk.inj hj).2)
      · constructor
        · intro h; exact Or.inr (Or.inr ⟨j, (natAbs_sub_symm_fin j).symm.trans_le h.2, rfl⟩)
        · rintro (⟨p, _, hp⟩ | ⟨i, _, hi⟩ | ⟨j', hj', hj⟩)
          · exact absurd (Prod.mk.inj hp).1 (Fin.castSucc_ne_last p.1)
          · exact absurd (Prod.mk.inj hi).1 (Fin.castSucc_ne_last i)
          · have hjj : j' = j := Fin.castSucc_inj.mp (Prod.mk.inj hj).2
            subst hjj
            exact ⟨(Fin.castSucc_ne_last j').symm, (natAbs_sub_symm_fin j').trans_le hj'⟩
      · constructor
        · intro h; exact Or.inr (Or.inl ⟨i, h.2, rfl⟩)
        · rintro (⟨p, _, hp⟩ | ⟨i', hi', hi⟩ | ⟨j, _, hj⟩)
          · exact absurd (Prod.mk.inj hp).2 (Fin.castSucc_ne_last p.2)
          · have hii : i' = i := Fin.castSucc_inj.mp (Prod.mk.inj hi).1
            subst hii; exact ⟨Fin.castSucc_ne_last i', hi'⟩
          · exact absurd (Prod.mk.inj hj).1 (Fin.castSucc_ne_last i).symm
      · constructor
        · intro h; exact Or.inl ⟨(i, j), ⟨fun hij ↦ h.1 (congrArg Fin.castSucc hij), h.2⟩, rfl⟩
        · rintro (⟨⟨i', j'⟩, hq, hp⟩ | ⟨k, _, hk⟩ | ⟨k, _, hk⟩)
          · have hii : i' = i := Fin.castSucc_inj.mp (Prod.mk.inj hp).1
            have hjj : j' = j := Fin.castSucc_inj.mp (Prod.mk.inj hp).2
            subst hii hjj; exact ⟨fun h ↦ hq.1 (Fin.castSucc_inj.mp h), hq.2⟩
          · exact absurd (Prod.mk.inj hk).2 (Fin.castSucc_ne_last j).symm
          · exact absurd (Prod.mk.inj hk).1 (Fin.castSucc_ne_last i).symm
    have hd12 : Disjoint S1 S2 := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      simp only [Finset.mem_map, S1, S2] at h1 h2
      obtain ⟨i, _, rfl⟩ := h1; obtain ⟨j, _, h⟩ := h2
      exact Fin.castSucc_ne_last i (Prod.mk.inj h).1.symm
    have hd0 : Disjoint S0 (S1 ∪ S2) := Finset.disjoint_left.mpr fun _ h0 h12 ↦ by
      simp only [Finset.mem_map, Finset.mem_union, S0, S1, S2] at h0 h12
      obtain ⟨⟨i, j⟩, _, rfl⟩ := h0
      rcases h12 with ⟨i', _, h⟩ | ⟨j', _, h⟩
      · exact Fin.castSucc_ne_last j (Prod.mk.inj h).2.symm
      · exact Fin.castSucc_ne_last i (Prod.mk.inj h).1.symm
    rw [hunion, Finset.card_union_of_disjoint hd0, Finset.card_union_of_disjoint hd12]
    simp only [Finset.card_map, S0, S1, S2, R, card_fin_natAbs_sub_le]
    ring

/-- For `1 ≤ m`, the paper's formula `paperSentenceCoocCount L m` equals the exact count at
window radius `m - 1`, shifting the window radius by `1`. -/
theorem paperSentenceCoocCount_eq_exact_pred (L : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    paperSentenceCoocCount L m = exactSentenceCoocCount L (m - 1) := by
  simp only [paperSentenceCoocCount_def, exactSentenceCoocCount_def]
  have h1 : min m L - 1 = min (m - 1) (L - 1) := by omega
  have h2 : 2 * L - min m L = 2 * L - min (m - 1) (L - 1) - 1 := by omega
  rw [h1, h2]

/-- At window radius `m = 1`, `paperSentenceCoocCount L 1` vanishes for every sentence length. -/
@[simp] theorem paperSentenceCoocCount_one (L : ℕ) :
    paperSentenceCoocCount L 1 = 0 := by
  rw [paperSentenceCoocCount_def, show min 1 L - 1 = 0 by omega, zero_mul]

/-- At window radius `m = 1`, `exactSentenceCoocCount L 1` equals `2 * (L - 1)` for `1 ≤ L`. -/
theorem exactSentenceCoocCount_one {L : ℕ} (hL : 1 ≤ L) :
    exactSentenceCoocCount L 1 = 2 * (L - 1) := by
  rcases eq_or_ne L 1 with rfl | hL1
  · simp [exactSentenceCoocCount_def]
  · rw [exactSentenceCoocCount_def, show min 1 (L - 1) = 1 by omega, one_mul]
    omega

/-- When `L - 1 ≤ m` (`1 ≤ L`), every ordered pair of distinct tokens in a sentence of length `L`
co-occurs, giving `exactSentenceCoocCount L m = L * (L - 1)` (`acl_latex.tex:450`). -/
theorem exactSentenceCoocCount_of_le {L m : ℕ} (hL : 1 ≤ L) (hm : L - 1 ≤ m) :
    exactSentenceCoocCount L m = L * (L - 1) := by
  rw [exactSentenceCoocCount_def, Nat.min_eq_right hm]
  have h2 : 2 * L - (L - 1) - 1 = L := by omega
  rw [h2, mul_comm]

/-- Total unigram token count `M_k = ∑_{L=1}^{L_max} L · S_L` in a sample with sentence-length
counts `S` up to maximum length `L_max` (`acl_latex.tex:455`). -/
def sampleTokens (S : ℕ → ℕ) (L_max : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 L_max, L * S L

/-- Definitional unfolding of `sampleTokens`. -/
lemma sampleTokens_def (S : ℕ → ℕ) (L_max : ℕ) :
    sampleTokens S L_max = ∑ L ∈ Finset.Icc 1 L_max, L * S L := by
  rw [sampleTokens]

/-- Exact total `m`-window co-occurrence count `∑_{L=1}^{L_max} S_L · exactSentenceCoocCount L m`
across all sentences of lengths `1 ≤ L ≤ L_max`. -/
def exactTotalCooc (S : ℕ → ℕ) (L_max m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 L_max, S L * exactSentenceCoocCount L m

/-- Definitional unfolding of `exactTotalCooc`. -/
lemma exactTotalCooc_def (S : ℕ → ℕ) (L_max m : ℕ) :
    exactTotalCooc S L_max m = ∑ L ∈ Finset.Icc 1 L_max, S L * exactSentenceCoocCount L m := by
  rw [exactTotalCooc]

/-- Paper's stated total co-occurrence formula `T_m = ∑_{L=1}^{m} S_L · T_{L,m}`
(`acl_latex.tex:454`). -/
def paperTotalCooc (S : ℕ → ℕ) (m : ℕ) : ℕ :=
  ∑ L ∈ Finset.Icc 1 m, S L * paperSentenceCoocCount L m

/-- Definitional unfolding of `paperTotalCooc`. -/
lemma paperTotalCooc_def (S : ℕ → ℕ) (m : ℕ) :
    paperTotalCooc S m = ∑ L ∈ Finset.Icc 1 m, S L * paperSentenceCoocCount L m := by
  rw [paperTotalCooc]

/-- Co-occurrence sampling rate `q_m = (T_m - T_{m-1}) / (2 * M_k)` (`acl_latex.tex:457`)
computed from the exact total co-occurrence counts `exactTotalCooc`. -/
noncomputable def exactSamplingRate (S : ℕ → ℕ) (L_max m : ℕ) : ℝ :=
  ((exactTotalCooc S L_max m : ℝ) - (exactTotalCooc S L_max (m - 1) : ℝ)) /
    (2 * (sampleTokens S L_max : ℝ))

/-- Definitional unfolding of `exactSamplingRate`. -/
lemma exactSamplingRate_def (S : ℕ → ℕ) (L_max m : ℕ) :
    exactSamplingRate S L_max m =
      ((exactTotalCooc S L_max m : ℝ) - (exactTotalCooc S L_max (m - 1) : ℝ)) /
        (2 * (sampleTokens S L_max : ℝ)) := by
  rw [exactSamplingRate]

private lemma exactSentenceCoocCount_step_bounds {L m : ℕ} (hL : 1 ≤ L) (hm : 1 ≤ m) :
    exactSentenceCoocCount L (m - 1) ≤ exactSentenceCoocCount L m ∧
      exactSentenceCoocCount L m ≤ exactSentenceCoocCount L (m - 1) + 2 * L := by
  simp only [exactSentenceCoocCount_def]
  rcases le_or_gt m (L - 1) with hml | hml
  · rw [Nat.min_eq_left hml, Nat.min_eq_left (show m - 1 ≤ L - 1 by omega),
      show 2 * L - (m - 1) - 1 = (2 * L - m - 1) + 1 by omega]
    set A := 2 * L - m - 1
    have hm1 : m = (m - 1) + 1 := by omega
    have hstep : m * A + (m - 1) = (m - 1) * (A + 1) + A := by
      calc m * A + (m - 1) = ((m - 1) + 1) * A + (m - 1) := by rw [← hm1]
        _ = (m - 1) * (A + 1) + A := by ring
    have hA : m - 1 ≤ A ∧ A ≤ m - 1 + 2 * L := by omega
    omega
  · rw [Nat.min_eq_right (show L - 1 ≤ m by omega),
      Nat.min_eq_right (show L - 1 ≤ m - 1 by omega)]
    omega

/-- For any `1 ≤ m`, the exact co-occurrence sampling rate `exactSamplingRate S L_max m` is
nonnegative. -/
theorem exactSamplingRate_nonneg (S : ℕ → ℕ) (L_max : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ exactSamplingRate S L_max m := by
  rw [exactSamplingRate_def]
  have hle : exactTotalCooc S L_max (m - 1) ≤ exactTotalCooc S L_max m := by
    rw [exactTotalCooc_def, exactTotalCooc_def]
    refine Finset.sum_le_sum fun L hL ↦ ?_
    have hL1 : 1 ≤ L := (Finset.mem_Icc.mp hL).1
    exact Nat.mul_le_mul_left _ (exactSentenceCoocCount_step_bounds hL1 hm).1
  have hnum : 0 ≤ (exactTotalCooc S L_max m : ℝ) - (exactTotalCooc S L_max (m - 1) : ℝ) :=
    sub_nonneg.mpr (Nat.cast_le.mpr hle)
  exact div_nonneg hnum (by positivity)

/-- For any `1 ≤ m`, the exact co-occurrence sampling rate `exactSamplingRate S L_max m` is at
most `1`. -/
theorem exactSamplingRate_le_one (S : ℕ → ℕ) (L_max : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    exactSamplingRate S L_max m ≤ 1 := by
  rw [exactSamplingRate_def]
  have hsum : exactTotalCooc S L_max m ≤
      exactTotalCooc S L_max (m - 1) + 2 * sampleTokens S L_max := by
    rw [exactTotalCooc_def, exactTotalCooc_def, sampleTokens_def, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun L hL ↦ ?_
    calc S L * exactSentenceCoocCount L m
        ≤ S L * (exactSentenceCoocCount L (m - 1) + 2 * L) :=
          Nat.mul_le_mul_left _ (exactSentenceCoocCount_step_bounds (Finset.mem_Icc.mp hL).1 hm).2
      _ = S L * exactSentenceCoocCount L (m - 1) + 2 * (L * S L) := by ring
  have hnum : (exactTotalCooc S L_max m : ℝ) - (exactTotalCooc S L_max (m - 1) : ℝ) ≤
      2 * (sampleTokens S L_max : ℝ) := by
    have hcast : (exactTotalCooc S L_max m : ℝ) ≤
        (exactTotalCooc S L_max (m - 1) : ℝ) + 2 * (sampleTokens S L_max : ℝ) := by
      exact_mod_cast hsum
    linarith
  exact div_le_one_of_le₀ hnum (by positivity)

/-- Once the window radius `m` reaches or exceeds the maximum sentence length `L_max`,
`exactTotalCooc S L_max m` saturates at `exactTotalCooc S L_max L_max`. -/
theorem exactTotalCooc_of_le (S : ℕ → ℕ) {L_max m : ℕ} (hm : L_max ≤ m) :
    exactTotalCooc S L_max m = exactTotalCooc S L_max L_max := by
  rw [exactTotalCooc_def, exactTotalCooc_def]
  refine Finset.sum_congr rfl fun L hL ↦ ?_
  obtain ⟨hL1, hLmax⟩ := Finset.mem_Icc.mp hL
  rw [exactSentenceCoocCount_of_le hL1 (by omega), exactSentenceCoocCount_of_le hL1 (by omega)]

/-- Once `L_max ≤ m`, no new co-occurrences enter the window and `exactSamplingRate` vanishes. -/
theorem exactSamplingRate_of_le (S : ℕ → ℕ) {L_max m : ℕ} (hm : L_max ≤ m) :
    exactSamplingRate S L_max m = 0 := by
  rw [exactSamplingRate_def]
  have heq : exactTotalCooc S L_max m = exactTotalCooc S L_max (m - 1) := by
    rw [exactTotalCooc_def, exactTotalCooc_def]
    refine Finset.sum_congr rfl fun L hL ↦ ?_
    obtain ⟨hL1, hLmax⟩ := Finset.mem_Icc.mp hL
    rw [exactSentenceCoocCount_of_le hL1 (by omega), exactSentenceCoocCount_of_le hL1 (by omega)]
  rw [heq, sub_self, zero_div]

/-- Dependence density parametric model `\hat{\mathcal{I}}_{k,m}` for the co-occurrence IQR
(`acl_latex.tex:461`): `\rho * (q_m * G_m / (2 * m) + (1 - q_m) * (M_k / T_m))`. -/
noncomputable def depDensityModel (ν m_max ρ : ℝ) (S : ℕ → ℕ) (L_max m : ℕ) : ℝ :=
  ρ * (exactSamplingRate S L_max m * (depCDF ν m_max m / (2 * (m : ℝ))) +
    (1 - exactSamplingRate S L_max m) *
      ((sampleTokens S L_max : ℝ) / (exactTotalCooc S L_max m : ℝ)))

/-- Definitional unfolding of `depDensityModel`. -/
lemma depDensityModel_def (ν m_max ρ : ℝ) (S : ℕ → ℕ) (L_max m : ℕ) :
    depDensityModel ν m_max ρ S L_max m =
      ρ * (exactSamplingRate S L_max m * (depCDF ν m_max m / (2 * (m : ℝ))) +
        (1 - exactSamplingRate S L_max m) *
          ((sampleTokens S L_max : ℝ) / (exactTotalCooc S L_max m : ℝ))) := by
  rw [depDensityModel]

/-- For `L_max ≤ m`, the sampling rate vanishes and the dependence density model reduces to
`\rho * (M_k / T_{L_max})` (`acl_latex.tex:463`). -/
theorem depDensityModel_of_le (ν m_max ρ : ℝ) (S : ℕ → ℕ) {L_max m : ℕ} (hm : L_max ≤ m) :
    depDensityModel ν m_max ρ S L_max m =
      ρ * ((sampleTokens S L_max : ℝ) / (exactTotalCooc S L_max L_max : ℝ)) := by
  rw [depDensityModel_def, exactSamplingRate_of_le S hm, exactTotalCooc_of_le S hm]
  ring

/-- In the saturated regime `L_max ≤ m`, whenever `0 ≤ ρ ≤ T_{L_max} / M_k` with `0 < M_k`, the
dependence density model lies in `[0, 1]` (`acl_latex.tex:463`). -/
theorem depDensityModel_mem_Icc_of_le (ν m_max ρ : ℝ) (S : ℕ → ℕ) {L_max m : ℕ}
    (hm : L_max ≤ m) (hM : 0 < sampleTokens S L_max) (hρ₀ : 0 ≤ ρ)
    (hρ₁ : ρ ≤ (exactTotalCooc S L_max L_max : ℝ) / (sampleTokens S L_max : ℝ)) :
    depDensityModel ν m_max ρ S L_max m ∈ Set.Icc (0 : ℝ) 1 := by
  rw [depDensityModel_of_le ν m_max ρ S hm, Set.mem_Icc]
  have hM_pos : (0 : ℝ) < sampleTokens S L_max := Nat.cast_pos.mpr hM
  refine ⟨mul_nonneg hρ₀ (by positivity), ?_⟩
  calc ρ * ((sampleTokens S L_max : ℝ) / (exactTotalCooc S L_max L_max : ℝ))
      ≤ ((exactTotalCooc S L_max L_max : ℝ) / (sampleTokens S L_max : ℝ)) *
          ((sampleTokens S L_max : ℝ) / (exactTotalCooc S L_max L_max : ℝ)) :=
        mul_le_mul_of_nonneg_right hρ₁ (by positivity)
    _ ≤ 1 := by
        rcases eq_or_ne (exactTotalCooc S L_max L_max : ℝ) 0 with hT | hT
        · simp [hT]
        · rw [div_mul_div_cancel₀ hM_pos.ne', div_self hT]

end DependenceDensityModel

end Papers.arxiv_2205_00148

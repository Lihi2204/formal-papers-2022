module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grigori A. Karagulyan, "Sharp inequalities
   involving multiplicative chaos sums", arXiv:2212.05431, https://arxiv.org/abs/2212.05431,
   DOI: https://doi.org/10.1007/s10474-024-01451-w. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicAnalysis.WalshRademacher
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Probability.Independence.Integration

/-!
# Multiplicative Systems, `d`-Multiplicative Error, and `d`-Independence

Foundational definitions and structural lemmas for multiplicative systems of bounded random
variables, two-sided range bounds, `d`-multiplicative error, `d`-independence, and martingale
difference sequences.

## Main declarations

- `Papers.arxiv_2212_05431.unitIcoMeasure`,
  `Papers.arxiv_2212_05431.unitIcoMeasure_eq_unitIntervalVolume`,
  `Papers.arxiv_2212_05431.instIsProbabilityMeasureUnitIcoMeasure`:
  Lebesgue measure restricted to `[0, 1)` as a probability measure, agreeing with
  `MeasureTheory.unitIntervalVolume`.
- `Papers.arxiv_2212_05431.prodSubset`: finite subset products `∏ j ∈ A, φ j ω`.
- `Papers.arxiv_2212_05431.IsMultiplicativeSystem`, `Papers.arxiv_2212_05431.HasTwoSidedBounds`,
  `Papers.arxiv_2212_05431.truncScale`, `Papers.arxiv_2212_05431.multErrorSet`,
  `Papers.arxiv_2212_05431.dMultError`, `Papers.arxiv_2212_05431.dMultErrorInf`,
  `Papers.arxiv_2212_05431.infMultError`, `Papers.arxiv_2212_05431.IsDMultiplicative`:
  multiplicative systems, two-sided bounds, truncation scales `min (-A_k) B_k`, finite and infinite
  `d`-multiplicative error, and `d`-multiplicative systems, with monotonicity and zero-error
  characterizations.
- `Papers.arxiv_2212_05431.isMultiplicativeSystem_of_martingaleDiff`,
  `Papers.arxiv_2212_05431.infMultError_eq_zero_of_isMultiplicativeSystem`:
  bounded martingale difference sequences form multiplicative systems with zero `∞`-multiplicative
  error.
- `Papers.arxiv_2212_05431.IsDIndependent`,
  `Papers.arxiv_2212_05431.IsDIndependent.isDMultiplicative`,
  `Papers.arxiv_2212_05431.isDIndependent_of_twoValued_of_isDMultiplicative`:
  `d`-independence, implication from mean-zero `d`-independence to `d`-multiplicativity, and the
  equivalence of `d`-multiplicativity and `d`-independence for nonzero two-valued random variables.
- `Papers.arxiv_2212_05431.measure_iInter_preimage_eq_of_isDIndependent_twoValued`,
  `Papers.arxiv_2212_05431.exists_nonunique_oneIndependent_rademacher_finTwo`,
  `Papers.arxiv_2212_05431.exists_nonunique_dIndependent_rademacher`:
  uniqueness of joint cylinder distributions for two-valued mean-zero `n`-independent families
  of length `n` and explicit non-uniqueness for all `1 ≤ d < n`.

## Source correspondence

Corresponds to `main.tex` (Section 1 and Section 2):
- Eq. (1.1): `IsMultiplicativeSystem`.
- Eq. (1.2), `\mu_d(\phi)`, `\mu_\infty(\phi)`: `HasTwoSidedBounds`, `truncScale`,
  `dMultError`, `dMultErrorInf`, `infMultError`, `IsDMultiplicative`.
- Remark 1.1: `measure_iInter_preimage_eq_of_isDIndependent_twoValued`,
  `exists_nonunique_oneIndependent_rademacher_finTwo`,
  `exists_nonunique_dIndependent_rademacher`.
- Remark 1.3: `isMultiplicativeSystem_of_martingaleDiff`.
- Lemma 2.3: `isDIndependent_of_twoValued_of_isDMultiplicative`.

## Formalization Notes

None.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

public section

namespace Papers.arxiv_2212_05431

/-! ### Measures and finite subset products -/

/-- The Lebesgue measure restricted to the half-open unit interval `[0, 1)`. -/
@[expose] noncomputable def unitIcoMeasure : Measure ℝ :=
  volume.restrict (Set.Ico (0 : ℝ) 1)

theorem unitIcoMeasure_def :
    unitIcoMeasure = volume.restrict (Set.Ico (0 : ℝ) 1) :=
  rfl

/-- `unitIcoMeasure` agrees with `MeasureTheory.unitIntervalVolume` because `{0}` is null. -/
theorem unitIcoMeasure_eq_unitIntervalVolume :
    unitIcoMeasure = MeasureTheory.unitIntervalVolume := by
  rw [unitIcoMeasure_def, MeasureTheory.unitIntervalVolume_def]
  exact Measure.restrict_congr_set Ioo_ae_eq_Ico.symm

/-- `unitIcoMeasure` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureUnitIcoMeasure : IsProbabilityMeasure unitIcoMeasure where
  measure_univ := by
    rw [unitIcoMeasure_def, Measure.restrict_apply_univ, Real.volume_Ico]
    norm_num

/-- The finite product `∏ j ∈ A, φ j ω` of a family of real-valued functions over `A`. -/
@[expose] def prodSubset {ι Ω : Type*} (φ : ι → Ω → ℝ) (A : Finset ι) (ω : Ω) : ℝ :=
  ∏ j ∈ A, φ j ω

theorem prodSubset_def {ι Ω : Type*} (φ : ι → Ω → ℝ) (A : Finset ι) (ω : Ω) :
    prodSubset φ A ω = ∏ j ∈ A, φ j ω :=
  rfl

@[simp]
theorem prodSubset_empty {ι Ω : Type*} (φ : ι → Ω → ℝ) (ω : Ω) :
    prodSubset φ ∅ ω = 1 := by
  simp [prodSubset_def]

@[simp]
theorem prodSubset_singleton {ι Ω : Type*} (φ : ι → Ω → ℝ) (i : ι) (ω : Ω) :
    prodSubset φ {i} ω = φ i ω := by
  simp [prodSubset_def]

@[simp]
theorem prodSubset_insert {ι Ω : Type*} [DecidableEq ι] (φ : ι → Ω → ℝ)
    {i : ι} {A : Finset ι} (hi : i ∉ A) (ω : Ω) :
    prodSubset φ (insert i A) ω = φ i ω * prodSubset φ A ω := by
  simp [prodSubset_def, Finset.prod_insert hi]

/-- Congruence of `prodSubset` under pointwise equality on the index set `A`. -/
theorem prodSubset_congr {ι Ω : Type*} {φ ψ : ι → Ω → ℝ} {A : Finset ι} (ω : Ω)
    (h : ∀ j ∈ A, φ j ω = ψ j ω) :
    prodSubset φ A ω = prodSubset ψ A ω :=
  Finset.prod_congr rfl h

/-- Measurability of `prodSubset φ A` when each factor `φ j` is measurable. -/
theorem measurable_prodSubset {ι Ω : Type*} [MeasurableSpace Ω] {φ : ι → Ω → ℝ}
    (hφ : ∀ j, Measurable (φ j)) (A : Finset ι) :
    Measurable (prodSubset φ A) :=
  Finset.measurable_prod A fun j _ ↦ hφ j

/-- Pointwise bound on `|prodSubset φ A ω|` from uniform bounds `|φ j ω| ≤ M j`. -/
theorem abs_prodSubset_le {ι Ω : Type*} {φ : ι → Ω → ℝ} {M : ι → ℝ}
    (hM : ∀ j ω, |φ j ω| ≤ M j) (A : Finset ι) (ω : Ω) :
    |prodSubset φ A ω| ≤ ∏ j ∈ A, M j := by
  rw [prodSubset_def, Finset.abs_prod]
  classical
  induction A using Finset.induction_on with
  | empty => simp
  | insert j s hjs ih =>
    rw [Finset.prod_insert hjs, Finset.prod_insert hjs]
    exact mul_le_mul (hM j ω) ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (le_trans (abs_nonneg _) (hM j ω))

/-- Integrability of `prodSubset φ A` on a finite measure space when each `φ j` is measurable
and uniformly bounded. -/
theorem integrable_prodSubset {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {φ : ι → Ω → ℝ} (hmeas : ∀ j, Measurable (φ j))
    (hbdd : ∀ j, ∃ M, ∀ ω, |φ j ω| ≤ M) (A : Finset ι) :
    Integrable (prodSubset φ A) μ := by
  choose M hM using hbdd
  refine Integrable.of_bound (measurable_prodSubset hmeas A).aestronglyMeasurable
    (∏ j ∈ A, M j) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_prodSubset_le hM A ω

/-! ### Multiplicative systems, two-sided bounds, and `d`-multiplicative error -/

/-- A family `φ : ι → Ω → ℝ` is a multiplicative system with respect to `μ` if the integral of
`prodSubset φ A` vanishes for every nonempty finite subset `A : Finset ι`. -/
@[expose] def IsMultiplicativeSystem {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : ι → Ω → ℝ) : Prop :=
  ∀ A : Finset ι, A.Nonempty → ∫ ω, prodSubset φ A ω ∂μ = 0

@[simp]
theorem isMultiplicativeSystem_iff {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (φ : ι → Ω → ℝ) :
    IsMultiplicativeSystem μ φ ↔ ∀ A : Finset ι, A.Nonempty → ∫ ω, prodSubset φ A ω ∂μ = 0 :=
  Iff.rfl

/-- Two-sided range bounds `A k ≤ φ k ω ≤ B k` with `A k < 0 < B k` for every index `k`. -/
@[expose] def HasTwoSidedBounds {ι Ω : Type*} (A B : ι → ℝ) (φ : ι → Ω → ℝ) : Prop :=
  (∀ k, A k < 0 ∧ 0 < B k) ∧ ∀ k ω, φ k ω ∈ Set.Icc (A k) (B k)

@[simp]
theorem hasTwoSidedBounds_iff {ι Ω : Type*} (A B : ι → ℝ) (φ : ι → Ω → ℝ) :
    HasTwoSidedBounds A B φ ↔
      (∀ k, A k < 0 ∧ 0 < B k) ∧ ∀ k ω, φ k ω ∈ Set.Icc (A k) (B k) :=
  Iff.rfl

/-- Lower bound negativity extracted from `HasTwoSidedBounds`. -/
theorem HasTwoSidedBounds.left_neg {ι Ω : Type*} {A B : ι → ℝ} {φ : ι → Ω → ℝ}
    (h : HasTwoSidedBounds A B φ) (k : ι) : A k < 0 :=
  (h.1 k).1

/-- Upper bound positivity extracted from `HasTwoSidedBounds`. -/
theorem HasTwoSidedBounds.right_pos {ι Ω : Type*} {A B : ι → ℝ} {φ : ι → Ω → ℝ}
    (h : HasTwoSidedBounds A B φ) (k : ι) : 0 < B k :=
  (h.1 k).2

/-- Pointwise interval membership extracted from `HasTwoSidedBounds`. -/
theorem HasTwoSidedBounds.mem_Icc {ι Ω : Type*} {A B : ι → ℝ} {φ : ι → Ω → ℝ}
    (h : HasTwoSidedBounds A B φ) (k : ι) (ω : Ω) : φ k ω ∈ Set.Icc (A k) (B k) :=
  h.2 k ω

/-- Uniform absolute value bound `|φ k ω| ≤ max (-A k) (B k)` under `HasTwoSidedBounds`. -/
theorem HasTwoSidedBounds.abs_le {ι Ω : Type*} {A B : ι → ℝ} {φ : ι → Ω → ℝ}
    (h : HasTwoSidedBounds A B φ) (k : ι) (ω : Ω) : |φ k ω| ≤ max (-A k) (B k) := by
  rcases h.mem_Icc k ω with ⟨hA, hB⟩
  rw [_root_.abs_le]
  exact ⟨by linarith [le_max_left (-A k) (B k)], le_trans hB (le_max_right (-A k) (B k))⟩

/-- The truncation scale `C_k = min (-A_k) (B_k)` associated to two-sided bounds `A, B`. -/
@[expose] def truncScale {ι : Type*} (A B : ι → ℝ) (k : ι) : ℝ :=
  min (-A k) (B k)

theorem truncScale_def {ι : Type*} (A B : ι → ℝ) (k : ι) :
    truncScale A B k = min (-A k) (B k) :=
  rfl

/-- Positivity of `truncScale A B k` when `A k < 0` and `0 < B k`. -/
theorem truncScale_pos {ι : Type*} {A B : ι → ℝ} {k : ι} (hA : A k < 0) (hB : 0 < B k) :
    0 < truncScale A B k :=
  lt_min (neg_pos.mpr hA) hB

/-- The multiplicative error of `φ` relative to a family `M` of subsets of `Fin n`. -/
@[expose] noncomputable def multErrorSet {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Fin n → ℝ) (φ : Fin n → Ω → ℝ) (M : Finset (Finset (Fin n))) : ℝ :=
  ∑ S ∈ M.filter Finset.Nonempty,
    (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ|

theorem multErrorSet_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Fin n → ℝ) (φ : Fin n → Ω → ℝ) (M : Finset (Finset (Fin n))) :
    multErrorSet μ A B φ M =
      ∑ S ∈ M.filter Finset.Nonempty,
        (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| :=
  rfl

private theorem multError_term_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : Fin n → Ω → ℝ) (S : Finset (Fin n)) :
    0 ≤ (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| := by
  refine mul_nonneg (Finset.prod_nonneg fun j _ ↦ ?_) (abs_nonneg _)
  exact inv_nonneg.mpr (le_of_lt (truncScale_pos (hAB j).1 (hAB j).2))

/-- Nonnegativity of `multErrorSet` when `A k < 0 < B k` for all `k`. -/
theorem multErrorSet_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : Fin n → Ω → ℝ)
    (M : Finset (Finset (Fin n))) :
    0 ≤ multErrorSet μ A B φ M :=
  Finset.sum_nonneg fun S _ ↦ multError_term_nonneg μ hAB φ S

/-- The `d`-multiplicative error `μ_d(φ)` summing over all nonempty `S ⊆ Fin n` with
`S.card ≤ d`. -/
@[expose] noncomputable def dMultError {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Fin n → ℝ) (φ : Fin n → Ω → ℝ) (d : ℕ) : ℝ :=
  multErrorSet μ A B φ (Finset.univ.powerset.filter fun S ↦ S.Nonempty ∧ S.card ≤ d)

theorem dMultError_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : Fin n → ℝ) (φ : Fin n → Ω → ℝ) (d : ℕ) :
    dMultError μ A B φ d =
      multErrorSet μ A B φ (Finset.univ.powerset.filter fun S ↦ S.Nonempty ∧ S.card ≤ d) :=
  rfl

/-- The `d`-multiplicative error `μ_d(φ)` for an infinite sequence indexed by `ℕ`, valued in
`ℝ≥0∞`. -/
@[expose] noncomputable def dMultErrorInf {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → ℝ) (φ : ℕ → Ω → ℝ) (d : ℕ) : ℝ≥0∞ :=
  ∑' S : {S : Finset ℕ // S.Nonempty ∧ S.card ≤ d},
    ENNReal.ofReal ((∏ j ∈ S.1, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S.1 ω ∂μ|)

theorem dMultErrorInf_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → ℝ) (φ : ℕ → Ω → ℝ) (d : ℕ) :
    dMultErrorInf μ A B φ d =
      ∑' S : {S : Finset ℕ // S.Nonempty ∧ S.card ≤ d},
        ENNReal.ofReal ((∏ j ∈ S.1, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S.1 ω ∂μ|) :=
  rfl

/-- The `∞`-multiplicative error `μ_∞(φ)` for an infinite sequence indexed by `ℕ`, valued in
`ℝ≥0∞`. -/
@[expose] noncomputable def infMultError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → ℝ) (φ : ℕ → Ω → ℝ) : ℝ≥0∞ :=
  ∑' S : {S : Finset ℕ // S.Nonempty},
    ENNReal.ofReal ((∏ j ∈ S.1, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S.1 ω ∂μ|)

theorem infMultError_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → ℝ) (φ : ℕ → Ω → ℝ) :
    infMultError μ A B φ =
      ∑' S : {S : Finset ℕ // S.Nonempty},
        ENNReal.ofReal ((∏ j ∈ S.1, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S.1 ω ∂μ|) :=
  rfl

/-- A family `φ : ι → Ω → ℝ` is `d`-multiplicative with respect to `μ` if
`∫ ω, prodSubset φ S ω ∂μ = 0` for every nonempty finite subset `S : Finset ι` with
`S.card ≤ d`. -/
@[expose] def IsDMultiplicative {ι Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (φ : ι → Ω → ℝ) : Prop :=
  ∀ S : Finset ι, S.Nonempty → S.card ≤ d → ∫ ω, prodSubset φ S ω ∂μ = 0

@[simp]
theorem isDMultiplicative_iff {ι Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (φ : ι → Ω → ℝ) :
    IsDMultiplicative d μ φ ↔
      ∀ S : Finset ι, S.Nonempty → S.card ≤ d → ∫ ω, prodSubset φ S ω ∂μ = 0 :=
  Iff.rfl

/-- Nonnegativity of `dMultError` when `A k < 0 < B k` for all `k`. -/
theorem dMultError_nonneg {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : Fin n → Ω → ℝ) (d : ℕ) :
    0 ≤ dMultError μ A B φ d :=
  multErrorSet_nonneg μ hAB φ _

/-- Monotonicity of `dMultError` in the degree parameter `d` when `A k < 0 < B k` for all `k`. -/
theorem dMultError_mono {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : Fin n → Ω → ℝ) {d₁ d₂ : ℕ}
    (hd : d₁ ≤ d₂) :
    dMultError μ A B φ d₁ ≤ dMultError μ A B φ d₂ := by
  rw [dMultError_def, dMultError_def, multErrorSet_def, multErrorSet_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun S hS ↦ ?_)
    (fun S _ _ ↦ multError_term_nonneg μ hAB φ S)
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS ⊢
  exact ⟨⟨hS.1.1, le_trans hS.1.2 hd⟩, hS.2⟩

/-- When `A k < 0 < B k` for all `k`, `dMultError μ A B φ d = 0` holds if and only if `φ` is
`d`-multiplicative. -/
theorem dMultError_eq_zero_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : Fin n → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : Fin n → Ω → ℝ) (d : ℕ) :
    dMultError μ A B φ d = 0 ↔ IsDMultiplicative d μ φ := by
  rw [dMultError_def, multErrorSet_def,
    Finset.sum_eq_zero_iff_of_nonneg (fun S _ ↦ multError_term_nonneg μ hAB φ S),
    isDMultiplicative_iff]
  constructor
  · intro h S hSne hScard
    have hmem : S ∈ (Finset.univ.powerset.filter fun T ↦ T.Nonempty ∧ T.card ≤ d).filter
        Finset.Nonempty := by
      simp [hSne, hScard]
    have hterm := h S hmem
    have hprod_ne : (∏ j ∈ S, (truncScale A B j)⁻¹) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦
        inv_ne_zero (ne_of_gt (truncScale_pos (hAB j).1 (hAB j).2))
    rcases mul_eq_zero.mp hterm with hzero | habs
    · exact absurd hzero hprod_ne
    · exact abs_eq_zero.mp habs
  · intro hmult S hS
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hS
    rw [hmult S hS.2 hS.1.2, abs_zero, mul_zero]

/-- When `A k < 0 < B k` for all `k`, `dMultErrorInf μ A B φ d = 0` holds if and only if `φ` is
`d`-multiplicative. -/
theorem dMultErrorInf_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : ℕ → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : ℕ → Ω → ℝ) (d : ℕ) :
    dMultErrorInf μ A B φ d = 0 ↔ IsDMultiplicative d μ φ := by
  rw [dMultErrorInf_def, tsum_eq_zero_iff, isDMultiplicative_iff]
  constructor
  · intro h S hSne hScard
    have hle : (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (h ⟨S, hSne, hScard⟩)
    have hprod_pos : 0 < ∏ j ∈ S, (truncScale A B j)⁻¹ :=
      Finset.prod_pos fun j _ ↦ inv_pos.mpr (truncScale_pos (hAB j).1 (hAB j).2)
    have hge : 0 ≤ (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| :=
      mul_nonneg (le_of_lt hprod_pos) (abs_nonneg _)
    rcases mul_eq_zero.mp (le_antisymm hle hge) with hzero | habs
    · exact absurd hzero (ne_of_gt hprod_pos)
    · exact abs_eq_zero.mp habs
  · intro hmult S
    rw [hmult S.1 S.2.1 S.2.2, abs_zero, mul_zero, ENNReal.ofReal_zero]

/-- The infinite-sequence `d`-multiplicative error is bounded above by the `∞`-multiplicative
error. -/
theorem dMultErrorInf_le_infMultError {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℕ → ℝ) (φ : ℕ → Ω → ℝ) (d : ℕ) :
    dMultErrorInf μ A B φ d ≤ infMultError μ A B φ := by
  rw [dMultErrorInf_def, infMultError_def]
  let incl : {S : Finset ℕ // S.Nonempty ∧ S.card ≤ d} → {S : Finset ℕ // S.Nonempty} :=
    fun S ↦ ⟨S.1, S.2.1⟩
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun x : {S : Finset ℕ // S.Nonempty} ↦ x.1) h)
  exact tsum_comp_le_tsum_of_injective hinj
    (fun S : {S : Finset ℕ // S.Nonempty} ↦
      ENNReal.ofReal ((∏ j ∈ S.1, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S.1 ω ∂μ|))

/-- When `A k < 0 < B k` for all `k`, `infMultError μ A B φ = 0` holds if and only if `φ` is a
multiplicative system. -/
theorem infMultError_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {A B : ℕ → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) (φ : ℕ → Ω → ℝ) :
    infMultError μ A B φ = 0 ↔ IsMultiplicativeSystem μ φ := by
  rw [infMultError_def, tsum_eq_zero_iff, isMultiplicativeSystem_iff]
  constructor
  · intro h S hSne
    have hle : (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| ≤ 0 :=
      ENNReal.ofReal_eq_zero.mp (h ⟨S, hSne⟩)
    have hprod_pos : 0 < ∏ j ∈ S, (truncScale A B j)⁻¹ :=
      Finset.prod_pos fun j _ ↦ inv_pos.mpr (truncScale_pos (hAB j).1 (hAB j).2)
    have hge : 0 ≤ (∏ j ∈ S, (truncScale A B j)⁻¹) * |∫ ω, prodSubset φ S ω ∂μ| :=
      mul_nonneg (le_of_lt hprod_pos) (abs_nonneg _)
    rcases mul_eq_zero.mp (le_antisymm hle hge) with hzero | habs
    · exact absurd hzero (ne_of_gt hprod_pos)
    · exact abs_eq_zero.mp habs
  · intro hmult S
    rw [hmult S.1 S.2, abs_zero, mul_zero, ENNReal.ofReal_zero]

/-- When `A k < 0 < B k` for all `k`, every multiplicative system has zero `∞`-multiplicative
error. -/
theorem infMultError_eq_zero_of_isMultiplicativeSystem {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {A B : ℕ → ℝ} (hAB : ∀ k, A k < 0 ∧ 0 < B k) {φ : ℕ → Ω → ℝ}
    (hmult : IsMultiplicativeSystem μ φ) :
    infMultError μ A B φ = 0 :=
  (infMultError_eq_zero_iff μ hAB φ).mpr hmult

/-- A system is multiplicative if and only if it is `d`-multiplicative for every `d : ℕ`. -/
theorem isMultiplicativeSystem_iff_forall_isDMultiplicative {ι Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (φ : ι → Ω → ℝ) :
    IsMultiplicativeSystem μ φ ↔ ∀ d : ℕ, IsDMultiplicative d μ φ := by
  constructor
  · intro h d S hSne _
    exact h S hSne
  · intro h A hAne
    exact h A.card A hAne le_rfl

/-- Bounded adapted martingale difference sequences form a multiplicative system. -/
theorem isMultiplicativeSystem_of_martingaleDiff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : ℕ → MeasurableSpace Ω}
    (hℱ_mono : Monotone ℱ) (hℱ_le : ∀ n, ℱ n ≤ mΩ)
    {φ : ℕ → Ω → ℝ} {M : ℝ} (hφ_bd : ∀ n ω, |φ n ω| ≤ M)
    (hφ_adapt : ∀ n, StronglyMeasurable[ℱ (n + 1)] (φ n))
    (hφ_mean0 : ∫ ω, φ 0 ω ∂μ = 0)
    (hφ_mart : ∀ n, μ[φ (n + 1) | ℱ (n + 1)] =ᵐ[μ] 0) :
    IsMultiplicativeSystem μ φ := by
  classical
  intro A hA
  cases hm : A.max' hA with
  | zero =>
    have hA0 : A = {0} := by
      ext j
      simp only [Finset.mem_singleton]
      constructor
      · intro hj
        have hle : j ≤ A.max' hA := Finset.le_max' A j hj
        omega
      · rintro rfl
        rw [← hm]
        exact Finset.max'_mem A hA
    rw [hA0]
    simpa [prodSubset_singleton] using hφ_mean0
  | succ k =>
    let B : Finset ℕ := A.erase (k + 1)
    have hmem : k + 1 ∈ A := by
      rw [← hm]
      exact Finset.max'_mem A hA
    have hA_eq : A = insert (k + 1) B := (Finset.insert_erase hmem).symm
    have hnot : k + 1 ∉ B := Finset.notMem_erase (k + 1) A
    have hB_sm : StronglyMeasurable[ℱ (k + 1)] (prodSubset φ B) := by
      have hfactor : ∀ j ∈ B, StronglyMeasurable[ℱ (k + 1)] (φ j) := fun j hj ↦ by
        have hjA : j ∈ A := Finset.mem_of_mem_erase hj
        have hjne : j ≠ k + 1 := (Finset.mem_erase.mp hj).1
        have hjle : j ≤ A.max' hA := Finset.le_max' A j hjA
        exact (hφ_adapt j).mono (hℱ_mono (by omega))
      have hprod_sm : ∀ s : Finset ℕ, (∀ j ∈ s, StronglyMeasurable[ℱ (k + 1)] (φ j)) →
          StronglyMeasurable[ℱ (k + 1)] (prodSubset φ s) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          have h0 : prodSubset φ ∅ = fun _ ↦ (1 : ℝ) := funext (prodSubset_empty φ)
          rw [h0]
          exact stronglyMeasurable_const
        | insert a s has ih =>
          intro hs
          have h1 : prodSubset φ (insert a s) = fun ω ↦ φ a ω * prodSubset φ s ω :=
            funext fun ω ↦ prodSubset_insert φ has ω
          rw [h1]
          exact (hs a (Finset.mem_insert_self a s)).mul
            (ih fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
      exact hprod_sm B hfactor
    have hφk_int : Integrable (φ (k + 1)) μ :=
      Integrable.of_bound ((hφ_adapt (k + 1)).mono (hℱ_le (k + 2))).aestronglyMeasurable M
        (Filter.Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact hφ_bd (k + 1) ω)
    have hprod_eq : prodSubset φ A = prodSubset φ B * φ (k + 1) := by
      ext ω
      rw [hA_eq, prodSubset_insert φ hnot, Pi.mul_apply, mul_comm]
    have hprod_int : Integrable (prodSubset φ B * φ (k + 1)) μ := by
      refine Integrable.of_bound
        (((hB_sm.mono (hℱ_le (k + 1))).mul
          ((hφ_adapt (k + 1)).mono (hℱ_le (k + 2)))).aestronglyMeasurable)
        ((∏ _j ∈ B, M) * M) (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Pi.mul_apply, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_prodSubset_le (M := fun _ ↦ M) hφ_bd B ω) (hφ_bd (k + 1) ω)
        (abs_nonneg _) (Finset.prod_nonneg fun _ _ ↦ le_trans (abs_nonneg _) (hφ_bd 0 ω))
    have hpull : μ[prodSubset φ B * φ (k + 1) | ℱ (k + 1)] =ᵐ[μ]
        prodSubset φ B * μ[φ (k + 1) | ℱ (k + 1)] :=
      condExp_mul_of_stronglyMeasurable_left hB_sm hprod_int hφk_int
    have hzero : ∫ ω, (prodSubset φ B * μ[φ (k + 1) | ℱ (k + 1)]) ω ∂μ = 0 := by
      calc ∫ ω, (prodSubset φ B * μ[φ (k + 1) | ℱ (k + 1)]) ω ∂μ
          = ∫ _ω, (0 : ℝ) ∂μ := by
            refine integral_congr_ae ?_
            filter_upwards [hφ_mart k] with ω hω
            simp [Pi.mul_apply, hω]
        _ = 0 := integral_zero _ _
    calc ∫ ω, prodSubset φ A ω ∂μ
        = ∫ ω, (prodSubset φ B * φ (k + 1)) ω ∂μ := by rw [hprod_eq]
      _ = ∫ ω, μ[prodSubset φ B * φ (k + 1) | ℱ (k + 1)] ω ∂μ :=
          (integral_condExp (hℱ_le (k + 1))).symm
      _ = ∫ ω, (prodSubset φ B * μ[φ (k + 1) | ℱ (k + 1)]) ω ∂μ := integral_congr_ae hpull
      _ = 0 := hzero

/-! ### `d`-Independence and the two-valued characterization -/

/-- A family `ξ : ι → Ω → ℝ` is `d`-independent with respect to `μ` if every injective sub-tuple
indexed by `Fin m` with `m ≤ d` is jointly independent. -/
@[expose] def IsDIndependent {ι Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (ξ : ι → Ω → ℝ) : Prop :=
  ∀ {m : ℕ} (f : Fin m → ι), m ≤ d → Function.Injective f →
    ProbabilityTheory.iIndepFun (fun i ↦ ξ (f i)) μ

@[simp]
theorem isDIndependent_iff {ι Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (μ : Measure Ω)
    (ξ : ι → Ω → ℝ) :
    IsDIndependent d μ ξ ↔
      ∀ {m : ℕ} (f : Fin m → ι), m ≤ d → Function.Injective f →
        ProbabilityTheory.iIndepFun (fun i ↦ ξ (f i)) μ :=
  Iff.rfl

/-- Every family of real-valued functions on a probability space is `1`-independent. -/
theorem isDIndependent_one {ι Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ξ : ι → Ω → ℝ) :
    IsDIndependent 1 μ ξ := by
  intro m f hm _
  have hsub : Subsingleton (Fin m) := ⟨fun a b ↦ Fin.ext (by omega)⟩
  exact ProbabilityTheory.iIndepFun.of_subsingleton

/-- Any `d`-independent family of measurable, mean-zero random variables is `d`-multiplicative. -/
theorem IsDIndependent.isDMultiplicative {ι Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} {ξ : ι → Ω → ℝ}
    (hindep : IsDIndependent d μ ξ) (hmeas : ∀ k, Measurable (ξ k))
    (hmean : ∀ k, ∫ ω, ξ k ω ∂μ = 0) :
    IsDMultiplicative d μ ξ := by
  intro S hSne hScard
  let e : S ≃ Fin S.card := (Fintype.equivFin S).trans (finCongr (Fintype.card_coe S))
  let f : Fin S.card → ι := fun i ↦ (e.symm i).1
  have hf_inj : Function.Injective f := fun i j hij ↦ e.symm.injective (Subtype.ext hij)
  have hf_indep : ProbabilityTheory.iIndepFun (fun i ↦ ξ (f i)) μ :=
    hindep f hScard hf_inj
  have hprod_eq : ∀ ω, prodSubset ξ S ω = ∏ i : Fin S.card, ξ (f i) ω := by
    intro ω
    rw [prodSubset_def]
    refine Finset.prod_bij (fun j hj ↦ e ⟨j, hj⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun j₁ hj₁ j₂ hj₂ h ↦ Subtype.ext_iff.mp (e.injective h))
      (fun i _ ↦ ⟨(e.symm i).1, (e.symm i).2, by simp⟩)
      (fun j hj ↦ ?_)
    simp [f]
  have hint_prod : ∫ ω, prodSubset ξ S ω ∂μ = ∏ i : Fin S.card, ∫ ω, ξ (f i) ω ∂μ := by
    simp_rw [hprod_eq]
    exact hf_indep.integral_fun_prod_eq_prod_integral
      fun i ↦ (hmeas (f i)).aestronglyMeasurable
  rw [hint_prod]
  obtain ⟨k₀, hk₀⟩ := hSne
  let i₀ : Fin S.card := e ⟨k₀, hk₀⟩
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (hmean (f i₀))

private lemma indicator_preimage_eq_affine_of_twoValued {Ω : Type*} {g : Ω → ℝ} {a b : ℝ}
    (hab : a ≠ b) (hval : ∀ ω, g ω ∈ ({a, b} : Set ℝ)) (E : Set ℝ) :
    ∃ p c : ℝ, ∀ ω, Set.indicator (g ⁻¹' E) (1 : Ω → ℝ) ω = p + c * g ω := by
  classical
  by_cases ha : a ∈ E <;> by_cases hb : b ∈ E
  · refine ⟨1, 0, fun ω ↦ ?_⟩
    rcases Set.mem_insert_iff.mp (hval ω) with hga | hgb
    · simp [Set.indicator_of_mem, hga, ha]
    · rw [Set.mem_singleton_iff] at hgb
      simp [Set.indicator_of_mem, hgb, hb]
  · refine ⟨-b / (a - b), 1 / (a - b), fun ω ↦ ?_⟩
    have hab' : a - b ≠ 0 := sub_ne_zero.mpr hab
    rcases Set.mem_insert_iff.mp (hval ω) with hga | hgb
    · simp only [Set.mem_preimage, hga, ha, Set.indicator_of_mem, Pi.one_apply]
      field_simp [hab']
      ring
    · rw [Set.mem_singleton_iff] at hgb
      simp only [Set.mem_preimage, hgb, hb, not_false_eq_true, Set.indicator_of_notMem]
      field_simp [hab']
      ring
  · refine ⟨-a / (b - a), 1 / (b - a), fun ω ↦ ?_⟩
    have hba' : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
    rcases Set.mem_insert_iff.mp (hval ω) with hga | hgb
    · simp only [Set.mem_preimage, hga, ha, not_false_eq_true, Set.indicator_of_notMem]
      field_simp [hba']
      ring
    · rw [Set.mem_singleton_iff] at hgb
      simp only [Set.mem_preimage, hgb, hb, Set.indicator_of_mem, Pi.one_apply]
      field_simp [hba']
      ring
  · refine ⟨0, 0, fun ω ↦ ?_⟩
    rcases Set.mem_insert_iff.mp (hval ω) with hga | hgb
    · simp [Set.indicator_of_notMem, hga, ha]
    · rw [Set.mem_singleton_iff] at hgb
      simp [Set.indicator_of_notMem, hgb, hb]

private lemma distinct_of_twoValued_of_meanZero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ} {a b : ℝ}
    (ha0 : a ≠ 0) (hval : ∀ ω, g ω ∈ ({a, b} : Set ℝ))
    (hmean : ∫ ω, g ω ∂μ = 0) :
    a ≠ b := by
  intro hab
  subst hab
  have hconst : g = fun _ ↦ a := funext fun ω ↦ by
    simpa using hval ω
  rw [hconst, integral_const, probReal_univ, one_smul] at hmean
  exact ha0 hmean

/-- If a system of nonzero two-valued measurable random variables on a probability space is
`d`-multiplicative, then it is `d`-independent. -/
theorem isDIndependent_of_twoValued_of_isDMultiplicative {ι Ω : Type*} [MeasurableSpace Ω]
    {d : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : ι → Ω → ℝ} {a b : ι → ℝ}
    (hmeas : ∀ k, Measurable (g k))
    (hab : ∀ k, a k ≠ 0 ∧ b k ≠ 0)
    (hval : ∀ k ω, g k ω ∈ ({a k, b k} : Set ℝ))
    (hmult : IsDMultiplicative d μ g) :
    IsDIndependent d μ g := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · intro m f hm _
    have hsub : Subsingleton (Fin m) := ⟨fun i j ↦ Fin.ext (by omega)⟩
    exact ProbabilityTheory.iIndepFun.of_subsingleton
  · have hmean : ∀ k, ∫ ω, g k ω ∂μ = 0 := fun k ↦ by
      simpa using hmult {k} (Finset.singleton_nonempty k) (by simpa using Nat.succ_le_of_lt hd)
    have hdistinct : ∀ k, a k ≠ b k := fun k ↦
      distinct_of_twoValued_of_meanZero (hab k).1 (hval k) (hmean k)
    have hbdd : ∀ k, ∃ M, ∀ ω, |g k ω| ≤ M := fun k ↦ ⟨max |a k| |b k|, fun ω ↦ by
      rcases Set.mem_insert_iff.mp (hval k ω) with hga | hgb
      · rw [hga]
        exact le_max_left _ _
      · rw [Set.mem_singleton_iff] at hgb
        rw [hgb]
        exact le_max_right _ _⟩
    intro m f hm hf
    rw [ProbabilityTheory.iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have hmeas_pre : ∀ i ∈ S, MeasurableSet (g (f i) ⁻¹' sets i) := fun i hi ↦
      (hmeas (f i)) (hsets i hi)
    have haff : ∀ i : Fin m, ∃ p c : ℝ,
        ∀ ω, Set.indicator (g (f i) ⁻¹' sets i) (1 : Ω → ℝ) ω = p + c * g (f i) ω := fun i ↦
      indicator_preimage_eq_affine_of_twoValued (hdistinct (f i)) (hval (f i)) (sets i)
    choose p c hpc using haff
    have hp_eq : ∀ i ∈ S, p i = μ.real (g (f i) ⁻¹' sets i) := by
      intro i hi
      have hint_g : Integrable (fun ω ↦ g (f i) ω) μ :=
        (integrable_prodSubset (μ := μ) hmeas hbdd {f i}).congr
          (Filter.Eventually.of_forall fun ω ↦ prodSubset_singleton g (f i) ω)
      have h1 : ∫ ω, Set.indicator (g (f i) ⁻¹' sets i) (1 : Ω → ℝ) ω ∂μ =
          ∫ ω, (p i + c i * g (f i) ω) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall (hpc i))
      rw [integral_indicator (hmeas_pre i hi)] at h1
      simp only [Pi.one_apply] at h1
      rw [setIntegral_const, smul_eq_mul, mul_one,
        integral_add (integrable_const (p i)) (hint_g.const_mul (c i)),
        integral_const, probReal_univ, one_smul, integral_const_mul, hmean (f i),
        mul_zero, add_zero] at h1
      exact h1.symm
    have hind_inter : Set.indicator (⋂ i ∈ S, g (f i) ⁻¹' sets i) (1 : Ω → ℝ) =
        fun ω ↦ ∏ i ∈ S, (p i + c i * g (f i) ω) := by
      ext ω
      simp_rw [← hpc]
      by_cases hω : ω ∈ ⋂ i ∈ S, g (f i) ⁻¹' sets i
      · rw [Set.indicator_of_mem hω, Pi.one_apply]
        symm
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hi' : ω ∈ g (f i) ⁻¹' sets i := (Set.mem_iInter₂.mp hω) i hi
        rw [Set.indicator_of_mem hi', Pi.one_apply]
      · rw [Set.indicator_of_notMem hω]
        rw [Set.mem_iInter₂, not_forall] at hω
        obtain ⟨i₀, hi₀⟩ := hω
        rw [not_forall] at hi₀
        obtain ⟨hi₀S, hi₀not⟩ := hi₀
        symm
        refine Finset.prod_eq_zero hi₀S ?_
        rw [Set.indicator_of_notMem hi₀not]
    have hexpand : ∀ ω, (∏ i ∈ S, (p i + c i * g (f i) ω)) =
        ∑ T ∈ S.powerset,
          ((∏ i ∈ T, p i) * (∏ i ∈ S \ T, c i)) * prodSubset g ((S \ T).image f) ω := by
      intro ω
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [Finset.prod_mul_distrib, ← mul_assoc, prodSubset_def, Finset.prod_image (hf.injOn)]
    have hint_term : ∀ T ∈ S.powerset,
        Integrable (fun ω ↦ ((∏ i ∈ T, p i) * (∏ i ∈ S \ T, c i)) *
          prodSubset g ((S \ T).image f) ω) μ := fun T _ ↦
      (integrable_prodSubset (μ := μ) hmeas hbdd ((S \ T).image f)).const_mul _
    have hmeas_inter : MeasurableSet (⋂ i ∈ S, g (f i) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S hmeas_pre
    have hreal_eq : μ.real (⋂ i ∈ S, g (f i) ⁻¹' sets i) =
        ∏ i ∈ S, μ.real (g (f i) ⁻¹' sets i) := by
      have h1 : μ.real (⋂ i ∈ S, g (f i) ⁻¹' sets i) =
          ∫ ω, Set.indicator (⋂ i ∈ S, g (f i) ⁻¹' sets i) (1 : Ω → ℝ) ω ∂μ := by
        rw [integral_indicator hmeas_inter]
        simp only [Pi.one_apply]
        rw [setIntegral_const, smul_eq_mul, mul_one]
      rw [h1, hind_inter]
      simp_rw [hexpand]
      rw [integral_finsetSum S.powerset hint_term,
        Finset.sum_eq_single S (fun T hT hTne ↦ ?_)
          (fun hnot ↦ absurd (Finset.mem_powerset_self S) hnot)]
      · simp only [Finset.sdiff_self, Finset.prod_empty, mul_one, Finset.image_empty,
          prodSubset_empty, integral_const, probReal_univ, one_smul]
        exact Finset.prod_congr rfl hp_eq
      · have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
        have hSTne : (S \ T).Nonempty :=
          Finset.sdiff_nonempty.mpr (fun hST ↦ hTne (Finset.Subset.antisymm hTsub hST))
        have hSTim_ne : ((S \ T).image f).Nonempty := hSTne.image f
        have hSTim_card : ((S \ T).image f).card ≤ d := by
          calc ((S \ T).image f).card ≤ (S \ T).card := Finset.card_image_le
            _ ≤ S.card := Finset.card_le_card Finset.sdiff_subset
            _ ≤ Fintype.card (Fin m) := Finset.card_le_univ S
            _ = m := Fintype.card_fin m
            _ ≤ d := hm
        rw [integral_const_mul, hmult ((S \ T).image f) hSTim_ne hSTim_card, mul_zero]
    have h_lhs_ne_top : μ (⋂ i ∈ S, g (f i) ⁻¹' sets i) ≠ ⊤ := measure_ne_top _ _
    have h_rhs_ne_top : (∏ i ∈ S, μ (g (f i) ⁻¹' sets i)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun i _ ↦ measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal h_lhs_ne_top, ← ENNReal.ofReal_toReal h_rhs_ne_top]
    congr 1
    change μ.real (⋂ i ∈ S, g (f i) ⁻¹' sets i) = (∏ i ∈ S, μ (g (f i) ⁻¹' sets i)).toReal
    rw [hreal_eq, ENNReal.toReal_prod]
    rfl

/-! ### Uniqueness for `d = n` and non-uniqueness for `1 ≤ d < n` -/

private lemma measure_preimage_singleton_eq_of_twoValued_meanZero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → ℝ} {a b : ℝ}
    (ha : a < 0) (hb : 0 < b) (hX_meas : Measurable X)
    (hX_val : ∀ ω, X ω ∈ ({a, b} : Set ℝ)) (hX_mean : ∫ ω, X ω ∂μ = 0) (v : ℝ) :
    μ (X ⁻¹' {v}) =
      if v = a then ENNReal.ofReal (b / (b - a))
      else if v = b then ENNReal.ofReal (-a / (b - a))
      else 0 := by
  have hab : a ≠ b := ne_of_lt (lt_trans ha hb)
  have hba_pos : 0 < b - a := sub_pos.mpr (lt_trans ha hb)
  have hmeas_a : MeasurableSet (X ⁻¹' {a}) := hX_meas (measurableSet_singleton a)
  have hmeas_b : MeasurableSet (X ⁻¹' {b}) := hX_meas (measurableSet_singleton b)
  have hunion : X ⁻¹' {a} ∪ X ⁻¹' {b} = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    simpa using hX_val ω
  have hdisj : Disjoint (X ⁻¹' {a}) (X ⁻¹' {b}) := by
    rw [Set.disjoint_left]
    intro ω hωa hωb
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at hωa hωb
    exact hab (hωa.symm.trans hωb)
  have hsum_prob : μ.real (X ⁻¹' {a}) + μ.real (X ⁻¹' {b}) = 1 := by
    rw [← measureReal_union hdisj hmeas_b, hunion, probReal_univ]
  have hdecomp : X = fun ω ↦
      a * Set.indicator (X ⁻¹' {a}) (1 : Ω → ℝ) ω +
      b * Set.indicator (X ⁻¹' {b}) (1 : Ω → ℝ) ω := by
    ext ω
    rcases Set.mem_insert_iff.mp (hX_val ω) with hXa | hXb
    · have hnotb : ω ∉ X ⁻¹' {b} := by
        simp [hXa, hab]
      simp [hXa, Set.indicator_of_mem, Set.indicator_of_notMem hnotb]
    · rw [Set.mem_singleton_iff] at hXb
      have hnota : ω ∉ X ⁻¹' {a} := by
        simp [hXb, hab.symm]
      simp [hXb, Set.indicator_of_mem, Set.indicator_of_notMem hnota]
  have hint_a : Integrable (fun ω ↦ a * Set.indicator (X ⁻¹' {a}) (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hmeas_a).const_mul a
  have hint_b : Integrable (fun ω ↦ b * Set.indicator (X ⁻¹' {b}) (1 : Ω → ℝ) ω) μ :=
    ((integrable_const (1 : ℝ)).indicator hmeas_b).const_mul b
  have hlin : a * μ.real (X ⁻¹' {a}) + b * μ.real (X ⁻¹' {b}) = 0 := by
    have h0 := hX_mean
    rw [hdecomp, integral_add hint_a hint_b, integral_const_mul, integral_const_mul,
      integral_indicator hmeas_a, integral_indicator hmeas_b] at h0
    simp only [Pi.one_apply] at h0
    rw [setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at h0
    exact h0
  have hpa : μ.real (X ⁻¹' {a}) = b / (b - a) := by
    have h1 : μ.real (X ⁻¹' {a}) * (b - a) = b := by linear_combination -hlin + b * hsum_prob
    exact (eq_div_iff (ne_of_gt hba_pos)).mpr h1
  have hpb : μ.real (X ⁻¹' {b}) = -a / (b - a) := by
    have h1 : μ.real (X ⁻¹' {b}) * (b - a) = -a := by linear_combination hlin - a * hsum_prob
    exact (eq_div_iff (ne_of_gt hba_pos)).mpr h1
  by_cases hva : v = a
  · subst hva
    simp only [↓reduceIte]
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ (X ⁻¹' {v}))]
    exact congrArg ENNReal.ofReal hpa
  · simp only [hva, ↓reduceIte]
    by_cases hvb : v = b
    · subst hvb
      simp only [↓reduceIte]
      rw [← ENNReal.ofReal_toReal (measure_ne_top μ (X ⁻¹' {v}))]
      exact congrArg ENNReal.ofReal hpb
    · simp only [hvb, ↓reduceIte]
      have hemp : X ⁻¹' {v} = ∅ := by
        ext ω
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
        intro hXv
        rcases Set.mem_insert_iff.mp (hX_val ω) with hXa | hXb
        · exact hva (hXv.symm.trans hXa)
        · rw [Set.mem_singleton_iff] at hXb
          exact hvb (hXv.symm.trans hXb)
      simp [hemp]

/-- Uniqueness of joint cylinder probabilities when `d = n`: any two `{A_k, B_k}`-valued
(`A_k < 0 < B_k`) mean-zero `n`-independent measurable families `ξ, η : Fin n → Ω → ℝ` have
identical joint cylinder measures `μ (⋂ k, ξ k ⁻¹' {v k}) = μ (⋂ k, η k ⁻¹' {v k})`. -/
theorem measure_iInter_preimage_eq_of_isDIndependent_twoValued {n : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {A B : Fin n → ℝ} {ξ η : Fin n → Ω → ℝ}
    (hAB : ∀ k, A k < 0 ∧ 0 < B k)
    (hξ_meas : ∀ k, Measurable (ξ k))
    (hξ_val : ∀ k ω, ξ k ω ∈ ({A k, B k} : Set ℝ))
    (hξ_mean : ∀ k, ∫ ω, ξ k ω ∂μ = 0)
    (hξ_indep : IsDIndependent n μ ξ)
    (hη_meas : ∀ k, Measurable (η k))
    (hη_val : ∀ k ω, η k ω ∈ ({A k, B k} : Set ℝ))
    (hη_mean : ∀ k, ∫ ω, η k ω ∂μ = 0)
    (hη_indep : IsDIndependent n μ η)
    (v : Fin n → ℝ) :
    μ (⋂ k, ξ k ⁻¹' {v k}) = μ (⋂ k, η k ⁻¹' {v k}) := by
  have hξ_all : ProbabilityTheory.iIndepFun ξ μ := hξ_indep id le_rfl Function.injective_id
  have hη_all : ProbabilityTheory.iIndepFun η μ := hη_indep id le_rfl Function.injective_id
  have hξ_prod : μ (⋂ k : Fin n, ξ k ⁻¹' {v k}) = ∏ k : Fin n, μ (ξ k ⁻¹' {v k}) := by
    have h := hξ_all.measure_inter_preimage_eq_mul Finset.univ
      (fun k _ ↦ measurableSet_singleton (v k))
    simpa using h
  have hη_prod : μ (⋂ k : Fin n, η k ⁻¹' {v k}) = ∏ k : Fin n, μ (η k ⁻¹' {v k}) := by
    have h := hη_all.measure_inter_preimage_eq_mul Finset.univ
      (fun k _ ↦ measurableSet_singleton (v k))
    simpa using h
  rw [hξ_prod, hη_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [measure_preimage_singleton_eq_of_twoValued_meanZero (hAB k).1 (hAB k).2
      (hξ_meas k) (hξ_val k) (hξ_mean k) (v k),
    measure_preimage_singleton_eq_of_twoValued_meanZero (hAB k).1 (hAB k).2
      (hη_meas k) (hη_val k) (hη_mean k) (v k)]

private lemma sum_range_two_pow_lt (i : ℕ) : ∑ j ∈ Finset.range i, 2 ^ j < 2 ^ i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma sum_two_pow_div_mod_two (S : Finset ℕ) (i : ℕ) :
    ((∑ j ∈ S, 2 ^ j) / 2 ^ i) % 2 = if i ∈ S then 1 else 0 := by
  classical
  let Slt := S.filter (· < i)
  let Sge := S.filter (i ≤ ·)
  let Sgt := S.filter (i < ·)
  have hsplit : ∑ j ∈ S, 2 ^ j = (∑ j ∈ Slt, 2 ^ j) + ∑ j ∈ Sge, 2 ^ j := by
    have h := (Finset.sum_filter_add_sum_filter_not S (· < i) (fun j ↦ 2 ^ j)).symm
    exact h.trans (congrArg _ (Finset.sum_congr (by ext j; simp [Sge, not_lt]) fun _ _ ↦ rfl))
  have hlt : ∑ j ∈ Slt, 2 ^ j < 2 ^ i :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2) (sum_range_two_pow_lt i)
  have hdvd : 2 ^ (i + 1) ∣ ∑ j ∈ Sgt, 2 ^ j :=
    Finset.dvd_sum fun j hj ↦ Nat.pow_dvd_pow 2 (Nat.succ_le_of_lt (Finset.mem_filter.mp hj).2)
  rcases hdvd with ⟨q, hq⟩
  have hgt_eq : ∑ j ∈ Sgt, 2 ^ j = 2 ^ i * (2 * q) := by
    rw [hq, pow_succ]
    ring
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  rw [hsplit]
  by_cases hi : i ∈ S
  · have hSge : Sge = insert i Sgt := by
      ext j
      simp only [Sge, Sgt, Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨hjS, hjge⟩
        rcases eq_or_lt_of_le hjge with rfl | hjgt
        · exact Or.inl rfl
        · exact Or.inr ⟨hjS, hjgt⟩
      · rintro (rfl | ⟨hjS, hjgt⟩)
        · exact ⟨hi, le_rfl⟩
        · exact ⟨hjS, le_of_lt hjgt⟩
    have hnot : i ∉ Sgt := by simp [Sgt]
    have hsum_ge : ∑ j ∈ Sge, 2 ^ j = 2 ^ i * (2 * q + 1) := by
      rw [hSge, Finset.sum_insert hnot, hgt_eq]
      ring
    rw [hsum_ge, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    simp [hi]
  · have hSge : Sge = Sgt := by
      ext j
      simp only [Sge, Sgt, Finset.mem_filter]
      constructor
      · rintro ⟨hjS, hjge⟩
        exact ⟨hjS, lt_of_le_of_ne hjge fun heq ↦ hi (heq ▸ hjS)⟩
      · rintro ⟨hjS, hjgt⟩
        exact ⟨hjS, le_of_lt hjgt⟩
    rw [hSge, hgt_eq, Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hlt, zero_add]
    simp [hi]

private lemma prod_rademacherFun_eq_walshFun_local (S : Finset ℕ) (x : ℝ) :
    ∏ j ∈ S, MeasureTheory.rademacherFun (j + 1) x =
      MeasureTheory.walshFun (∑ j ∈ S, 2 ^ j) x := by
  classical
  let m : ℕ := S.sup id + 1
  have hS_sub : S ⊆ Finset.range m := fun j hj ↦
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
  have hsum_lt : ∑ j ∈ S, 2 ^ j < 2 ^ m :=
    lt_of_le_of_lt (Finset.sum_le_sum_of_subset hS_sub) (sum_range_two_pow_lt m)
  rw [MeasureTheory.walshFun_eq_prod_range hsum_lt]
  have hterm : ∀ j ∈ Finset.range m,
      MeasureTheory.rademacherFun (j + 1) x ^ (((∑ k ∈ S, 2 ^ k) / 2 ^ j) % 2) =
        if j ∈ S then MeasureTheory.rademacherFun (j + 1) x else 1 := fun j _ ↦ by
    rw [sum_two_pow_div_mod_two]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl hterm, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hS_sub]

private lemma integral_prod_rademacherFun_eq_zero {S : Finset ℕ} (hS : S.Nonempty) :
    ∫ x, (∏ j ∈ S, MeasureTheory.rademacherFun (j + 1) x) ∂unitIcoMeasure = 0 := by
  rw [unitIcoMeasure_eq_unitIntervalVolume]
  simp_rw [prod_rademacherFun_eq_walshFun_local]
  have hinner : ∫ x, MeasureTheory.walshFun (∑ j ∈ S, 2 ^ j) x ∂MeasureTheory.unitIntervalVolume =
      inner ℝ (MeasureTheory.walshL2 0) (MeasureTheory.walshL2 (∑ j ∈ S, 2 ^ j)) := by
    rw [MeasureTheory.L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MeasureTheory.coeFn_walshL2 0,
      MeasureTheory.coeFn_walshL2 (∑ j ∈ S, 2 ^ j)] with x h0 h1
    simp [h0, h1, MeasureTheory.walshFun_zero]
  rw [hinner, MeasureTheory.inner_walshL2]
  obtain ⟨j₀, hj₀⟩ := hS
  have hpos : 0 < ∑ j ∈ S, 2 ^ j :=
    lt_of_lt_of_le (Nat.two_pow_pos j₀) (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hj₀)
  simp [ne_of_lt hpos]

/-- Non-uniqueness witness for all `1 ≤ d < n` (Remark 1.1): there exist two `d`-independent
`{-1, 1}`-valued mean-zero measurable families of length `n` on `unitIcoMeasure` whose full
products have distinct expectations (`0` vs. `1`). -/
theorem exists_nonunique_dIndependent_rademacher {n d : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    ∃ (ξ η : Fin n → ℝ → ℝ),
      (∀ k, Measurable (ξ k)) ∧ (∀ k x, ξ k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure ξ ∧
      (∀ k, Measurable (η k)) ∧ (∀ k x, η k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, η k x ∂unitIcoMeasure = 0) ∧ IsDIndependent d unitIcoMeasure η ∧
      ∫ x, prodSubset ξ Finset.univ x ∂unitIcoMeasure ≠
        ∫ x, prodSubset η Finset.univ x ∂unitIcoMeasure := by
  classical
  let ξ : Fin n → ℝ → ℝ := fun k x ↦ MeasureTheory.rademacherFun (k.1 + 1) x
  let η : Fin n → ℝ → ℝ := fun k x ↦
    if k.1 < n - 1 then MeasureTheory.rademacherFun (k.1 + 1) x
    else ∏ j ∈ Finset.range (n - 1), MeasureTheory.rademacherFun (j + 1) x
  have hξ_meas : ∀ k, Measurable (ξ k) := fun k ↦ MeasureTheory.measurable_rademacherFun (k.1 + 1)
  have hξ_val : ∀ k x, ξ k x ∈ ({-1, 1} : Set ℝ) := fun k x ↦ by
    simpa [or_comm] using eq_or_eq_neg_of_abs_eq (MeasureTheory.abs_rademacherFun (k.1 + 1) x)
  have hη_meas : ∀ k, Measurable (η k) := fun k ↦ by
    dsimp [η]
    split_ifs
    · exact MeasureTheory.measurable_rademacherFun (k.1 + 1)
    · exact Finset.measurable_prod _ fun j _ ↦ MeasureTheory.measurable_rademacherFun (j + 1)
  have hη_val : ∀ k x, η k x ∈ ({-1, 1} : Set ℝ) := fun k x ↦ by
    have habs : |η k x| = 1 := by
      dsimp [η]
      split_ifs
      · exact MeasureTheory.abs_rademacherFun (k.1 + 1) x
      · rw [Finset.abs_prod]
        exact Finset.prod_eq_one fun j _ ↦ MeasureTheory.abs_rademacherFun (j + 1) x
    simpa [or_comm] using eq_or_eq_neg_of_abs_eq habs
  have hξ_prod : ∀ (S : Finset (Fin n)) (x : ℝ),
      prodSubset ξ S x = ∏ j ∈ S.image Fin.val, MeasureTheory.rademacherFun (j + 1) x := by
    intro S x
    rw [prodSubset_def, Finset.prod_image fun _ _ _ _ h ↦ Fin.ext h]
  have hξ_dmult : IsDMultiplicative d unitIcoMeasure ξ := fun S hSne _ ↦ by
    simp_rw [hξ_prod]
    exact integral_prod_rademacherFun_eq_zero (hSne.image Fin.val)
  let last : Fin n := ⟨n - 1, by omega⟩
  have hη_prod : ∀ (S : Finset (Fin n)) (x : ℝ),
      prodSubset η S x =
        if last ∈ S then
          ∏ j ∈ Finset.range (n - 1) \ (S.erase last).image Fin.val,
            MeasureTheory.rademacherFun (j + 1) x
        else ∏ j ∈ S.image Fin.val, MeasureTheory.rademacherFun (j + 1) x := by
    intro S x
    have hsub : (S.erase last).image Fin.val ⊆ Finset.range (n - 1) := by
      intro j hj
      rcases Finset.mem_image.mp hj with ⟨k, hk, rfl⟩
      have hne : k ≠ last := (Finset.mem_erase.mp hk).1
      have hval_ne : k.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
      exact Finset.mem_range.mpr (by omega)
    have herase : ∏ k ∈ S.erase last, η k x =
        ∏ j ∈ (S.erase last).image Fin.val, MeasureTheory.rademacherFun (j + 1) x := by
      rw [Finset.prod_image fun _ _ _ _ h ↦ Fin.ext h]
      refine Finset.prod_congr rfl fun k hk ↦ ?_
      have hne : k ≠ last := (Finset.mem_erase.mp hk).1
      have hlt : k.1 < n - 1 := by
        have : k.1 ≠ n - 1 := fun h ↦ hne (Fin.ext h)
        omega
      simp [η, hlt]
    split_ifs with hlast
    · rw [prodSubset_def, ← Finset.mul_prod_erase S _ hlast, herase]
      have hlast_eq : η last x =
          ∏ j ∈ Finset.range (n - 1), MeasureTheory.rademacherFun (j + 1) x := by
        simp [η, last]
      rw [hlast_eq, ← Finset.prod_sdiff hsub]
      set P := ∏ j ∈ (S.erase last).image Fin.val, MeasureTheory.rademacherFun (j + 1) x
      have hPsq : P * P = 1 := by
        rw [← sq, ← Finset.prod_pow]
        exact Finset.prod_eq_one fun j _ ↦ MeasureTheory.rademacherFun_sq (j + 1) x
      calc (∏ j ∈ Finset.range (n - 1) \ (S.erase last).image Fin.val,
              MeasureTheory.rademacherFun (j + 1) x) * P * P
          = (∏ j ∈ Finset.range (n - 1) \ (S.erase last).image Fin.val,
              MeasureTheory.rademacherFun (j + 1) x) * (P * P) := mul_assoc _ _ _
        _ = ∏ j ∈ Finset.range (n - 1) \ (S.erase last).image Fin.val,
              MeasureTheory.rademacherFun (j + 1) x := by rw [hPsq, mul_one]
    · rw [prodSubset_def, ← Finset.erase_eq_of_notMem hlast, herase]
  have hη_dmult : IsDMultiplicative d unitIcoMeasure η := fun S hSne hScard ↦ by
    simp_rw [hη_prod]
    split_ifs with hlast
    · refine integral_prod_rademacherFun_eq_zero ?_
      have hcard_lt : ((S.erase last).image Fin.val).card < (Finset.range (n - 1)).card := by
        rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_erase_of_mem hlast,
          Finset.card_range]
        omega
      exact Finset.sdiff_nonempty.mpr fun hge ↦ not_lt_of_ge (Finset.card_le_card hge) hcard_lt
    · exact integral_prod_rademacherFun_eq_zero (hSne.image Fin.val)
  have hξ_mean : ∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0 := fun k ↦ by
    simpa [prodSubset_singleton] using hξ_dmult {k} (Finset.singleton_nonempty k)
      (by simpa using hd)
  have hη_mean : ∀ k, ∫ x, η k x ∂unitIcoMeasure = 0 := fun k ↦ by
    simpa [prodSubset_singleton] using hη_dmult {k} (Finset.singleton_nonempty k)
      (by simpa using hd)
  have hξ_indep : IsDIndependent d unitIcoMeasure ξ :=
    isDIndependent_of_twoValued_of_isDMultiplicative (a := fun _ ↦ -1) (b := fun _ ↦ 1)
      hξ_meas (fun _ ↦ ⟨by norm_num, by norm_num⟩) hξ_val hξ_dmult
  have hη_indep : IsDIndependent d unitIcoMeasure η :=
    isDIndependent_of_twoValued_of_isDMultiplicative (a := fun _ ↦ -1) (b := fun _ ↦ 1)
      hη_meas (fun _ ↦ ⟨by norm_num, by norm_num⟩) hη_val hη_dmult
  refine ⟨ξ, η, hξ_meas, hξ_val, hξ_mean, hξ_indep, hη_meas, hη_val, hη_mean, hη_indep, ?_⟩
  have hξ_int : ∫ x, prodSubset ξ Finset.univ x ∂unitIcoMeasure = 0 := by
    simp_rw [hξ_prod]
    exact integral_prod_rademacherFun_eq_zero ((Finset.univ_nonempty_iff.mpr ⟨last⟩).image Fin.val)
  have hη_univ : ∀ x, prodSubset η Finset.univ x = 1 := fun x ↦ by
    rw [hη_prod]
    simp only [Finset.mem_univ, ↓reduceIte]
    have hcov : Finset.range (n - 1) ⊆ (Finset.univ.erase last).image Fin.val := by
      intro j hj
      have hjlt : j < n - 1 := Finset.mem_range.mp hj
      refine Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, rfl⟩
      intro heq
      have := congrArg Fin.val heq
      dsimp [last] at this
      omega
    rw [Finset.sdiff_eq_empty_iff_subset.mpr hcov, Finset.prod_empty]
  have hη_int : ∫ x, prodSubset η Finset.univ x ∂unitIcoMeasure = 1 := by
    simp_rw [hη_univ]
    rw [integral_const, probReal_univ, one_smul]
  rw [hξ_int, hη_int]
  norm_num

/-- Non-uniqueness witness for `d = 1` and `n = 2`: there exist two `1`-independent
`{-1, 1}`-valued mean-zero measurable families on `unitIcoMeasure` with distinct joint
expectations `∫ x, ξ 0 x * ξ 1 x ∂unitIcoMeasure`. -/
theorem exists_nonunique_oneIndependent_rademacher_finTwo :
    ∃ (ξ η : Fin 2 → ℝ → ℝ),
      (∀ k, Measurable (ξ k)) ∧
      (∀ k x, ξ k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, ξ k x ∂unitIcoMeasure = 0) ∧
      IsDIndependent 1 unitIcoMeasure ξ ∧
      (∀ k, Measurable (η k)) ∧
      (∀ k x, η k x ∈ ({-1, 1} : Set ℝ)) ∧
      (∀ k, ∫ x, η k x ∂unitIcoMeasure = 0) ∧
      IsDIndependent 1 unitIcoMeasure η ∧
      ∫ x, ξ 0 x * ξ 1 x ∂unitIcoMeasure ≠ ∫ x, η 0 x * η 1 x ∂unitIcoMeasure := by
  obtain ⟨ξ, η, h1, h2, h3, h4, h5, h6, h7, h8, hne⟩ :=
    exists_nonunique_dIndependent_rademacher (n := 2) (d := 1) le_rfl (by omega)
  refine ⟨ξ, η, h1, h2, h3, h4, h5, h6, h7, h8, ?_⟩
  simpa [prodSubset_def, Fin.prod_univ_two] using hne

end Papers.arxiv_2212_05431

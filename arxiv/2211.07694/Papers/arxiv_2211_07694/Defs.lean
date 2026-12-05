module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamza Ennaji, Quentin Mérigot, Luca Nenna,
   Brendan Pass, "Robust risk management via multi-marginal optimal transport",
   arXiv:2211.07694 (v1), https://arxiv.org/abs/2211.07694. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import PaperLib.Probability.Decision.SpectralRiskMeasure
public import TauCeti.MeasureTheory.OptimalTransport.MultiMarginal.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Multi-Marginal Optimal Transport and Robust Risk Management: Core Definitions

This module develops the foundational definitions and basic algebraic and measure-theoretic APIs
for multi-marginal optimal transport and worst-case spectral and maximal-correlation risk
management under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2211.07694».tailMarginal`, `Papers.«arxiv-2211.07694».measurable_tailProj`:
  projection of a measure on `∀ i : Fin (d + 1), X i` onto its last `d` coordinates
  `∀ j : Fin d, X j.succ`, together with measurability of the tail projection.
* `Papers.«arxiv-2211.07694».IsOptimalMultiPlan`, `Papers.«arxiv-2211.07694».multiOTSupValue`,
  `Papers.«arxiv-2211.07694».IsMultiDualFeasible`, `Papers.«arxiv-2211.07694».multiDualObj`:
  the primal maximization and Kantorovich dual minimization problems for multi-marginal optimal
  transport, together with weak duality (`integral_le_multiDualObj`) and almost-everywhere
  complementary slackness (`integral_eq_multiDualObj_iff_ae_eq`).
* `Papers.«arxiv-2211.07694».box`, `Papers.«arxiv-2211.07694».IsC2OnBox`,
  `Papers.«arxiv-2211.07694».partialDeriv`, `Papers.«arxiv-2211.07694».mixedPartial`,
  `Papers.«arxiv-2211.07694».IsSupermodularOn`,
  `Papers.«arxiv-2211.07694».IsStrictlySupermodularOn`,
  `Papers.«arxiv-2211.07694».IsCompatibleWrt`,
  `Papers.«arxiv-2211.07694».IsStrictlyCompatibleWrt`,
  `Papers.«arxiv-2211.07694».IsWeaklyCompatibleOn`,
  `Papers.«arxiv-2211.07694».IsStrictlyCompatibleOn`,
  `Papers.«arxiv-2211.07694».IsTriangleStrictlyCompatibleOn`,
  `Papers.«arxiv-2211.07694».IsTriangleWeaklyCompatibleOn`,
  `Papers.«arxiv-2211.07694».IsCoordMonotoneWrt`,
  `Papers.«arxiv-2211.07694».IsCoordStrictMonoWrt`: coordinate boxes, partial and mixed second
  derivatives, supermodularity, partition-based and 3-cycle compatibility, and signed coordinate
  monotonicity.
* `Papers.«arxiv-2211.07694».comonotoneCoord`, `Papers.«arxiv-2211.07694».sComonotoneCoupling`:
  the signed quantile coordinates and resulting $s$-comonotone coupling, proved to be a valid
  multi-marginal coupling (`isMultiCoupling_sComonotoneCoupling`).
* `Papers.«arxiv-2211.07694».IsBoundedSpectralFunction`,
  `Papers.«arxiv-2211.07694».IsNormalizedBoundedSpectrum`,
  `Papers.«arxiv-2211.07694».spectralMeasure`, `Papers.«arxiv-2211.07694».augMarginals`,
  `Papers.«arxiv-2211.07694».effectiveSurplus`, `Papers.«arxiv-2211.07694».IsMonotoneSupport2D`,
  `Papers.«arxiv-2211.07694».pairPushforward`, `Papers.«arxiv-2211.07694».IsOptimalRiskCoupling`,
  `Papers.«arxiv-2211.07694».maxSpectralRisk`, `Papers.«arxiv-2211.07694».IsPartialMultiCoupling`,
  `Papers.«arxiv-2211.07694».maximalCorrelationRisk`,
  `Papers.«arxiv-2211.07694».multidimSurplus`: bounded risk spectra, spectral pushforward measures,
  augmented multi-marginal data, effective surplus $s(x_0, x_1, \dots, x_d) = x_0 b(x_1, \dots)$,
  2D monotone support, worst-case spectral risk, multi-marginal partial couplings, and
  multi-dimensional maximal correlation risk.

## Source correspondence

* Section 2 (Preliminaries and problem formulation): `tailMarginal`, `IsOptimalMultiPlan`,
  `multiOTSupValue`, `IsMultiDualFeasible`, `multiDualObj`, `integral_le_multiDualObj`,
  `integral_eq_multiDualObj_iff_ae_eq`, `box`, `IsC2OnBox`, `partialDeriv`, `mixedPartial`,
  `IsSupermodularOn`, `IsStrictlySupermodularOn`, `IsCompatibleWrt`, `IsStrictlyCompatibleWrt`,
  `IsWeaklyCompatibleOn`, `IsStrictlyCompatibleOn`, `IsTriangleStrictlyCompatibleOn`,
  `IsTriangleWeaklyCompatibleOn`, `IsCoordMonotoneWrt`, `IsCoordStrictMonoWrt`, `comonotoneCoord`,
  `sComonotoneCoupling`.
* Section 2.1 (Maximal spectral risk measures over couplings of given marginals):
  `IsBoundedSpectralFunction`, `IsNormalizedBoundedSpectrum`, `spectralMeasure`,
  `IsOptimalRiskCoupling`, `maxSpectralRisk`, `IsPartialMultiCoupling`.
* Section 3 (Equivalence between maximizing spectral risk measures and multi-marginal optimal
  transport): `augMarginals`, `effectiveSurplus`, `IsMonotoneSupport2D`, `pairPushforward`.
* Section 7 (Multidimensional measures of risk): `maximalCorrelationRisk`, `multidimSurplus`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal

namespace Papers.arxiv_2211_07694

/-! ### 1. Tail marginals onto the last `d` coordinates -/

/-- The `(1, ..., d)`-marginal of a measure `π` on `∀ i : Fin (d + 1), X i`, defined as the
pushforward of `π` onto the last `d` coordinates `∀ j : Fin d, X j.succ`. -/
def tailMarginal {d : ℕ} {X : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure (∀ i, X i)) : Measure (∀ j : Fin d, X j.succ) :=
  π.map (fun x (j : Fin d) ↦ x j.succ)

/-- Definitional equality for `tailMarginal`. -/
theorem tailMarginal_def {d : ℕ} {X : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure (∀ i, X i)) :
    tailMarginal π = π.map (fun x (j : Fin d) ↦ x j.succ) := by
  rfl

/-- Measurability of the projection `(x_0, x_1, ..., x_d) ↦ (x_1, ..., x_d)` onto the last `d`
coordinates. -/
theorem measurable_tailProj {d : ℕ} {X : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (X i)] :
    Measurable (Fin.tail : (∀ i, X i) → ∀ j : Fin d, X j.succ) :=
  Measurable.of_eval fun j ↦ measurable_pi_apply j.succ

/-- Evaluating `tailMarginal π` on a measurable set pulls back along the tail projection. -/
@[simp, grind =]
theorem tailMarginal_apply {d : ℕ} {X : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    (π : Measure (∀ i, X i)) {s : Set (∀ j : Fin d, X j.succ)} (hs : MeasurableSet s) :
    tailMarginal π s = π ((fun x (j : Fin d) ↦ x j.succ) ⁻¹' s) :=
  Measure.map_apply measurable_tailProj hs

/-- If `π` is a multi-marginal coupling of `(μ_0, μ_1, ..., μ_d)`, then its `(1, ..., d)`-marginal
`tailMarginal π` is a multi-marginal coupling of `(μ_1, ..., μ_d)`. -/
theorem isMultiCoupling_tailMarginal {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] {π : Measure (∀ i, X i)} {μ : ∀ i, Measure (X i)}
    (hπ : TauCeti.Measure.IsMultiCoupling π μ) :
    TauCeti.Measure.IsMultiCoupling (tailMarginal π) (fun j ↦ μ j.succ) :=
  hπ.project Fin.succ

/-- The `(1, ..., d)`-marginal of a probability measure is a probability measure. -/
instance isProbabilityMeasure_tailMarginal {d : ℕ} {X : Fin (d + 1) → Type*}
    [∀ i, MeasurableSpace (X i)] (π : Measure (∀ i, X i)) [IsProbabilityMeasure π] :
    IsProbabilityMeasure (tailMarginal π) := by
  rw [tailMarginal_def]
  infer_instance

/-- Integrating a function against `tailMarginal π` equals integrating its composition with the
tail projection against `π`. -/
theorem integral_comp_tailProj {d : ℕ} {X : Fin (d + 1) → Type*} [∀ i, MeasurableSpace (X i)]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (π : Measure (∀ i, X i)) {f : (∀ j : Fin d, X j.succ) → E}
    (hf : AEStronglyMeasurable f (tailMarginal π)) :
    ∫ y, f y ∂(tailMarginal π) = ∫ x, f (fun j ↦ x j.succ) ∂π :=
  integral_map measurable_tailProj.aemeasurable hf

/-! ### 2. Multi-marginal optimal transport and Kantorovich duality -/

/-- A measure `π` on `∀ i, X i` is an optimal multi-marginal transport plan for marginals `μ` and
surplus `s` if it is a multi-marginal coupling of `μ` under which `s` is integrable and maximizes
`∫ x, s x ∂π'` among all couplings `π'` of `μ` for which `s` is integrable. -/
def IsOptimalMultiPlan {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (s : (∀ i, X i) → ℝ) (π : Measure (∀ i, X i)) : Prop :=
  TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π ∧
    ∀ π', TauCeti.Measure.IsMultiCoupling π' μ → Integrable s π' → ∫ x, s x ∂π' ≤ ∫ x, s x ∂π

/-- Definitional equality for `IsOptimalMultiPlan`. -/
theorem isOptimalMultiPlan_def {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (s : (∀ i, X i) → ℝ) (π : Measure (∀ i, X i)) :
    IsOptimalMultiPlan μ s π =
      (TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π ∧
        ∀ π', TauCeti.Measure.IsMultiCoupling π' μ → Integrable s π' →
          ∫ x, s x ∂π' ≤ ∫ x, s x ∂π) := by
  rfl

/-- Equivalence characterization of `IsOptimalMultiPlan`. -/
@[simp, grind =]
theorem isOptimalMultiPlan_iff {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    {μ : ∀ i, Measure (X i)} {s : (∀ i, X i) → ℝ} {π : Measure (∀ i, X i)} :
    IsOptimalMultiPlan μ s π ↔
      TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π ∧
        ∀ π', TauCeti.Measure.IsMultiCoupling π' μ → Integrable s π' →
          ∫ x, s x ∂π' ≤ ∫ x, s x ∂π := by
  rfl

/-- The supremal value of the multi-marginal optimal transport problem for marginals `μ` and
surplus `s`, taken over all couplings `π` of `μ` under which `s` is integrable. -/
def multiOTSupValue {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (s : (∀ i, X i) → ℝ) : ℝ :=
  sSup ((fun π ↦ ∫ x, s x ∂π) '' {π | TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π})

/-- Definitional equality for `multiOTSupValue`. -/
theorem multiOTSupValue_def {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (s : (∀ i, X i) → ℝ) :
    multiOTSupValue μ s =
      sSup ((fun π ↦ ∫ x, s x ∂π) ''
        {π | TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π}) := by
  rfl

/-- Pointwise evaluation of `multiOTSupValue`. -/
@[simp, grind =]
theorem multiOTSupValue_apply {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (s : (∀ i, X i) → ℝ) :
    multiOTSupValue μ s =
      sSup ((fun π ↦ ∫ x, s x ∂π) ''
        {π | TauCeti.Measure.IsMultiCoupling π μ ∧ Integrable s π}) := by
  rfl

/-- A family of Kantorovich potentials `u : ∀ i, X i → ℝ` is dual-feasible for surplus `s` when
`s x ≤ ∑ i, u i (x i)` holds pointwise for every `x : ∀ i, X i`. -/
def IsMultiDualFeasible {ι : Type*} [Fintype ι] {X : ι → Type*}
    (s : (∀ i, X i) → ℝ) (u : ∀ i, X i → ℝ) : Prop :=
  ∀ x, s x ≤ ∑ i, u i (x i)

/-- Definitional equality for `IsMultiDualFeasible`. -/
theorem isMultiDualFeasible_def {ι : Type*} [Fintype ι] {X : ι → Type*}
    (s : (∀ i, X i) → ℝ) (u : ∀ i, X i → ℝ) :
    IsMultiDualFeasible s u = ∀ x, s x ≤ ∑ i, u i (x i) := by
  rfl

/-- Equivalence characterization of `IsMultiDualFeasible`. -/
@[simp, grind =]
theorem isMultiDualFeasible_iff {ι : Type*} [Fintype ι] {X : ι → Type*}
    {s : (∀ i, X i) → ℝ} {u : ∀ i, X i → ℝ} :
    IsMultiDualFeasible s u ↔ ∀ x, s x ≤ ∑ i, u i (x i) := by
  rfl

/-- The Kantorovich dual objective `∑ i, ∫ x_i, u i x_i ∂(μ i)` for potentials `u` and marginals
`μ`. -/
def multiDualObj {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (u : ∀ i, X i → ℝ) : ℝ :=
  ∑ i, ∫ x_i, u i x_i ∂(μ i)

/-- Definitional equality for `multiDualObj`. -/
theorem multiDualObj_def {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (u : ∀ i, X i → ℝ) :
    multiDualObj μ u = ∑ i, ∫ x_i, u i x_i ∂(μ i) := by
  rfl

/-- Pointwise evaluation of `multiDualObj`. -/
@[simp, grind =]
theorem multiDualObj_apply {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) (u : ∀ i, X i → ℝ) :
    multiDualObj μ u = ∑ i, ∫ x_i, u i x_i ∂(μ i) := by
  rfl

private theorem integrable_sum_potentials {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {π : Measure (∀ i, X i)}
    {u : ∀ i, X i → ℝ} (hπ : TauCeti.Measure.IsMultiCoupling π μ)
    (hu : ∀ i, Integrable (u i) (μ i)) :
    Integrable (fun x : ∀ i, X i ↦ ∑ i, u i (x i)) π :=
  integrable_finsetSum Finset.univ fun i _ ↦
    memLp_one_iff_integrable.mp (hπ.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hu i)))

private theorem integral_sum_potentials_eq_multiDualObj {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {π : Measure (∀ i, X i)}
    {u : ∀ i, X i → ℝ} (hπ : TauCeti.Measure.IsMultiCoupling π μ)
    (hu : ∀ i, Integrable (u i) (μ i)) :
    ∫ x, (∑ i, u i (x i)) ∂π = multiDualObj μ u := by
  have hint : ∀ i ∈ (Finset.univ : Finset ι), Integrable (fun x : ∀ j, X j ↦ u i (x i)) π :=
    fun i _ ↦ memLp_one_iff_integrable.mp
      (hπ.memLp_comp_eval i (memLp_one_iff_integrable.mpr (hu i)))
  rw [integral_finsetSum Finset.univ hint, multiDualObj_apply]
  exact Finset.sum_congr rfl fun i _ ↦ hπ.integral_comp_eval i (hu i).aestronglyMeasurable

/-- Weak duality for multi-marginal optimal transport: for every coupling `π` of `μ` and every
dual-feasible integrable family of potentials `u`, the primal integral `∫ x, s x ∂π` is bounded
above by the dual objective `multiDualObj μ u`. -/
theorem integral_le_multiDualObj {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {π : Measure (∀ i, X i)}
    {s : (∀ i, X i) → ℝ} {u : ∀ i, X i → ℝ}
    (hπ : TauCeti.Measure.IsMultiCoupling π μ) (hs : Integrable s π)
    (hu : ∀ i, Integrable (u i) (μ i)) (hfeas : IsMultiDualFeasible s u) :
    ∫ x, s x ∂π ≤ multiDualObj μ u := by
  rw [← integral_sum_potentials_eq_multiDualObj hπ hu]
  exact integral_mono hs (integrable_sum_potentials hπ hu) hfeas

/-- Complementary slackness for multi-marginal optimal transport: for a coupling `π` of `μ` and a
dual-feasible integrable family of potentials `u`, primal and dual objectives coincide if and only
if `∑ i, u i (x i) = s x` holds `π`-almost everywhere. -/
theorem integral_eq_multiDualObj_iff_ae_eq {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)] {μ : ∀ i, Measure (X i)} {π : Measure (∀ i, X i)}
    {s : (∀ i, X i) → ℝ} {u : ∀ i, X i → ℝ}
    (hπ : TauCeti.Measure.IsMultiCoupling π μ) (hs : Integrable s π)
    (hu : ∀ i, Integrable (u i) (μ i)) (hfeas : IsMultiDualFeasible s u) :
    ∫ x, s x ∂π = multiDualObj μ u ↔ (fun x ↦ ∑ i, u i (x i)) =ᵐ[π] s := by
  rw [← integral_sum_potentials_eq_multiDualObj hπ hu,
    integral_eq_iff_of_ae_le hs (integrable_sum_potentials hπ hu)
      (Filter.Eventually.of_forall hfeas)]
  exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-! ### 3. Coordinate boxes, partial derivatives, supermodularity, compatibility & `s`-comonotone
couplings -/

/-- The closed axis-aligned coordinate box `∏ i, [a i, b i]` in `Fin m → ℝ`. -/
def box {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))

/-- Definitional equality for `box`. -/
theorem box_def {m : ℕ} (a b : Fin m → ℝ) :
    box a b = Set.univ.pi (fun i ↦ Set.Icc (a i) (b i)) := by
  rfl

/-- Coordinatewise membership characterization for `box a b`. -/
@[simp, grind =]
theorem mem_box_iff {m : ℕ} {a b x : Fin m → ℝ} :
    x ∈ box a b ↔ ∀ i, a i ≤ x i ∧ x i ≤ b i := by
  rw [box_def, Set.mem_univ_pi]
  exact forall_congr' fun _ ↦ Set.mem_Icc

/-- A real-valued function `s` on `Fin m → ℝ` is $C^2$ at every point of the box `box a b`. -/
def IsC2OnBox {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ x ∈ box a b, ContDiffAt ℝ 2 s x

/-- Definitional equality for `IsC2OnBox`. -/
theorem isC2OnBox_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsC2OnBox a b s = ∀ x ∈ box a b, ContDiffAt ℝ 2 s x := by
  rfl

/-- Equivalence characterization of `IsC2OnBox`. -/
@[simp, grind =]
theorem isC2OnBox_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsC2OnBox a b s ↔ ∀ x ∈ box a b, ContDiffAt ℝ 2 s x := by
  rfl

/-- The `i`-th first-order partial derivative `∂s / ∂x_i` at `x : Fin m → ℝ`. -/
def partialDeriv {m : ℕ} (i : Fin m) (s : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ s x (Pi.single i 1)

/-- Definitional equality for `partialDeriv`. -/
theorem partialDeriv_def {m : ℕ} (i : Fin m) (s : (Fin m → ℝ) → ℝ) :
    partialDeriv i s = fun x ↦ fderiv ℝ s x (Pi.single i 1) := by
  rfl

/-- Pointwise evaluation of `partialDeriv`. -/
@[simp, grind =]
theorem partialDeriv_apply {m : ℕ} (i : Fin m) (s : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    partialDeriv i s x = fderiv ℝ s x (Pi.single i 1) := by
  rfl

/-- The `(i, j)` mixed second-order partial derivative `∂²s / (∂x_i ∂x_j)` at `x : Fin m → ℝ`,
defined as the directional derivative in coordinate `i` of `partialDeriv j s`. -/
def mixedPartial {m : ℕ} (i j : Fin m) (s : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  fderiv ℝ (partialDeriv j s) x (Pi.single i 1)

/-- Definitional equality for `mixedPartial`. -/
theorem mixedPartial_def {m : ℕ} (i j : Fin m) (s : (Fin m → ℝ) → ℝ) :
    mixedPartial i j s = fun x ↦ fderiv ℝ (partialDeriv j s) x (Pi.single i 1) := by
  rfl

/-- Pointwise evaluation of `mixedPartial`. -/
@[simp, grind =]
theorem mixedPartial_apply {m : ℕ} (i j : Fin m) (s : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) :
    mixedPartial i j s x = fderiv ℝ (partialDeriv j s) x (Pi.single i 1) := by
  rfl

private theorem mixedPartial_eq_fderiv_fderiv {m : ℕ} (i j : Fin m) {s : (Fin m → ℝ) → ℝ}
    {x : Fin m → ℝ} (hs : ContDiffAt ℝ 2 s x) :
    mixedPartial i j s x = fderiv ℝ (fderiv ℝ s) x (Pi.single i 1) (Pi.single j 1) := by
  let ev : ((Fin m → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single j 1)
  have hdf : DifferentiableAt ℝ (fderiv ℝ s) x :=
    (hs.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (ev ∘ fderiv ℝ s) (ev.comp (fderiv ℝ (fderiv ℝ s) x)) x :=
    ev.hasFDerivAt.comp x hdf.hasFDerivAt
  rw [mixedPartial_apply, partialDeriv_def]
  change fderiv ℝ (ev ∘ fderiv ℝ s) x (Pi.single i 1) = _
  rw [hcomp.fderiv]
  rfl

/-- Symmetry of mixed second partial derivatives (Schwarz's theorem): if `s` is $C^2$ at `x`, then
`mixedPartial i j s x = mixedPartial j i s x`. -/
theorem mixedPartial_comm {m : ℕ} (i j : Fin m) {s : (Fin m → ℝ) → ℝ} {x : Fin m → ℝ}
    (hs : ContDiffAt ℝ 2 s x) :
    mixedPartial i j s x = mixedPartial j i s x := by
  rw [mixedPartial_eq_fderiv_fderiv i j hs, mixedPartial_eq_fderiv_fderiv j i hs]
  exact (hs.isSymmSndFDerivAt (by simp)).eq (Pi.single i 1) (Pi.single j 1)

/-- A function `s` is supermodular on `box a b` if it is $C^2$ at every point of `box a b` and all
off-diagonal mixed second partial derivatives are nonnegative throughout `box a b`. -/
def IsSupermodularOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 ≤ mixedPartial i j s x

/-- Definitional equality for `IsSupermodularOn`. -/
theorem isSupermodularOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsSupermodularOn a b s =
      (IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 ≤ mixedPartial i j s x) := by
  rfl

/-- Equivalence characterization of `IsSupermodularOn`. -/
@[simp, grind =]
theorem isSupermodularOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsSupermodularOn a b s ↔
      IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 ≤ mixedPartial i j s x := by
  rfl

/-- A function `s` is strictly supermodular on `box a b` if it is $C^2$ at every point of `box a b`
and all off-diagonal mixed second partial derivatives are strictly positive throughout `box a b`. -/
def IsStrictlySupermodularOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 < mixedPartial i j s x

/-- Definitional equality for `IsStrictlySupermodularOn`. -/
theorem isStrictlySupermodularOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsStrictlySupermodularOn a b s =
      (IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 < mixedPartial i j s x) := by
  rfl

/-- Equivalence characterization of `IsStrictlySupermodularOn`. -/
@[simp, grind =]
theorem isStrictlySupermodularOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsStrictlySupermodularOn a b s ↔
      IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b, 0 < mixedPartial i j s x := by
  rfl

/-- Weak compatibility of `s` on `box a b` with respect to a positive index subset `S_pos`: `s` is
$C^2$ on `box a b`, `mixedPartial i j s x ≥ 0` when `i ≠ j` lie on the same side of `S_pos`, and
`mixedPartial i j s x ≤ 0` when `i ≠ j` lie on opposite sides of `S_pos`. -/
def IsCompatibleWrt {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) : Prop :=
  IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
    ((i ∈ S_pos ↔ j ∈ S_pos) → 0 ≤ mixedPartial i j s x) ∧
      ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x ≤ 0)

/-- Definitional equality for `IsCompatibleWrt`. -/
theorem isCompatibleWrt_def {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) :
    IsCompatibleWrt a b S_pos s =
      (IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
        ((i ∈ S_pos ↔ j ∈ S_pos) → 0 ≤ mixedPartial i j s x) ∧
          ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x ≤ 0)) := by
  rfl

/-- Equivalence characterization of `IsCompatibleWrt`. -/
@[simp, grind =]
theorem isCompatibleWrt_iff {m : ℕ} {a b : Fin m → ℝ} {S_pos : Set (Fin m)}
    {s : (Fin m → ℝ) → ℝ} :
    IsCompatibleWrt a b S_pos s ↔
      IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
        ((i ∈ S_pos ↔ j ∈ S_pos) → 0 ≤ mixedPartial i j s x) ∧
          ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x ≤ 0) := by
  rfl

/-- Strict compatibility of `s` on `box a b` with respect to a positive index subset `S_pos`: `s`
is $C^2$ on `box a b`, `mixedPartial i j s x > 0` when `i ≠ j` lie on the same side of `S_pos`,
and `mixedPartial i j s x < 0` when `i ≠ j` lie on opposite sides of `S_pos`. -/
def IsStrictlyCompatibleWrt {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) : Prop :=
  IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
    ((i ∈ S_pos ↔ j ∈ S_pos) → 0 < mixedPartial i j s x) ∧
      ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x < 0)

/-- Definitional equality for `IsStrictlyCompatibleWrt`. -/
theorem isStrictlyCompatibleWrt_def {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) :
    IsStrictlyCompatibleWrt a b S_pos s =
      (IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
        ((i ∈ S_pos ↔ j ∈ S_pos) → 0 < mixedPartial i j s x) ∧
          ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x < 0)) := by
  rfl

/-- Equivalence characterization of `IsStrictlyCompatibleWrt`. -/
@[simp, grind =]
theorem isStrictlyCompatibleWrt_iff {m : ℕ} {a b : Fin m → ℝ} {S_pos : Set (Fin m)}
    {s : (Fin m → ℝ) → ℝ} :
    IsStrictlyCompatibleWrt a b S_pos s ↔
      IsC2OnBox a b s ∧ ∀ i j : Fin m, i ≠ j → ∀ x ∈ box a b,
        ((i ∈ S_pos ↔ j ∈ S_pos) → 0 < mixedPartial i j s x) ∧
          ((i ∈ S_pos ↔ j ∉ S_pos) → mixedPartial i j s x < 0) := by
  rfl

/-- A function `s` is weakly compatible on `box a b` if there exists an index subset `S_pos` such
that `IsCompatibleWrt a b S_pos s` holds. -/
def IsWeaklyCompatibleOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ S_pos : Set (Fin m), IsCompatibleWrt a b S_pos s

/-- Definitional equality for `IsWeaklyCompatibleOn`. -/
theorem isWeaklyCompatibleOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsWeaklyCompatibleOn a b s = ∃ S_pos : Set (Fin m), IsCompatibleWrt a b S_pos s := by
  rfl

/-- Equivalence characterization of `IsWeaklyCompatibleOn`. -/
@[simp, grind =]
theorem isWeaklyCompatibleOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsWeaklyCompatibleOn a b s ↔ ∃ S_pos : Set (Fin m), IsCompatibleWrt a b S_pos s := by
  rfl

/-- A function `s` is strictly compatible on `box a b` if there exists an index subset `S_pos` such
that `IsStrictlyCompatibleWrt a b S_pos s` holds. -/
def IsStrictlyCompatibleOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∃ S_pos : Set (Fin m), IsStrictlyCompatibleWrt a b S_pos s

/-- Definitional equality for `IsStrictlyCompatibleOn`. -/
theorem isStrictlyCompatibleOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsStrictlyCompatibleOn a b s = ∃ S_pos : Set (Fin m), IsStrictlyCompatibleWrt a b S_pos s := by
  rfl

/-- Equivalence characterization of `IsStrictlyCompatibleOn`. -/
@[simp, grind =]
theorem isStrictlyCompatibleOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsStrictlyCompatibleOn a b s ↔ ∃ S_pos : Set (Fin m), IsStrictlyCompatibleWrt a b S_pos s := by
  rfl

/-- The literal 3-cycle strict compatibility condition on `box a b`: for every triple of pairwise
distinct indices `i, j, k` and every `x ∈ box a b`, the product of the three mixed partials around
`(i, j, k)` is strictly positive. -/
def IsTriangleStrictlyCompatibleOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
    0 < mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x

/-- Definitional equality for `IsTriangleStrictlyCompatibleOn`. -/
theorem isTriangleStrictlyCompatibleOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsTriangleStrictlyCompatibleOn a b s =
      (∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
        0 < mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x) := by
  rfl

/-- Equivalence characterization of `IsTriangleStrictlyCompatibleOn`. -/
@[simp, grind =]
theorem isTriangleStrictlyCompatibleOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsTriangleStrictlyCompatibleOn a b s ↔
      ∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
        0 < mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x := by
  rfl

/-- The literal 3-cycle weak compatibility condition on `box a b`: each off-diagonal mixed partial
has constant sign across `box a b`, and for every triple of pairwise distinct indices `i, j, k` and
`x ∈ box a b`, the product of the three mixed partials around `(i, j, k)` is nonnegative. -/
def IsTriangleWeaklyCompatibleOn {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) : Prop :=
  (∀ i j : Fin m, i ≠ j →
      (∀ x ∈ box a b, 0 ≤ mixedPartial i j s x) ∨ (∀ x ∈ box a b, mixedPartial i j s x ≤ 0)) ∧
    ∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
      0 ≤ mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x

/-- Definitional equality for `IsTriangleWeaklyCompatibleOn`. -/
theorem isTriangleWeaklyCompatibleOn_def {m : ℕ} (a b : Fin m → ℝ) (s : (Fin m → ℝ) → ℝ) :
    IsTriangleWeaklyCompatibleOn a b s =
      ((∀ i j : Fin m, i ≠ j →
          (∀ x ∈ box a b, 0 ≤ mixedPartial i j s x) ∨ (∀ x ∈ box a b, mixedPartial i j s x ≤ 0)) ∧
        ∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
          0 ≤ mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x) := by
  rfl

/-- Equivalence characterization of `IsTriangleWeaklyCompatibleOn`. -/
@[simp, grind =]
theorem isTriangleWeaklyCompatibleOn_iff {m : ℕ} {a b : Fin m → ℝ} {s : (Fin m → ℝ) → ℝ} :
    IsTriangleWeaklyCompatibleOn a b s ↔
      (∀ i j : Fin m, i ≠ j →
          (∀ x ∈ box a b, 0 ≤ mixedPartial i j s x) ∨ (∀ x ∈ box a b, mixedPartial i j s x ≤ 0)) ∧
        ∀ i j k : Fin m, i ≠ j → k ≠ j → k ≠ i → ∀ x ∈ box a b,
          0 ≤ mixedPartial i j s x * mixedPartial k j s x * mixedPartial k i s x := by
  rfl

/-- Signed coordinatewise monotonicity of `s` on `box a b` with respect to `S_pos`: `s` is
nondecreasing in coordinate `i` when `i ∈ S_pos` and nonincreasing in coordinate `i` when
`i ∉ S_pos`. -/
def IsCoordMonotoneWrt {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ i : Fin m,
    (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i → s x ≤ s y) ∧
      (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i → s y ≤ s x)

/-- Definitional equality for `IsCoordMonotoneWrt`. -/
theorem isCoordMonotoneWrt_def {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) :
    IsCoordMonotoneWrt a b S_pos s =
      ∀ i : Fin m,
        (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i → s x ≤ s y) ∧
          (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i →
            s y ≤ s x) := by
  rfl

/-- Equivalence characterization of `IsCoordMonotoneWrt`. -/
@[simp, grind =]
theorem isCoordMonotoneWrt_iff {m : ℕ} {a b : Fin m → ℝ} {S_pos : Set (Fin m)}
    {s : (Fin m → ℝ) → ℝ} :
    IsCoordMonotoneWrt a b S_pos s ↔
      ∀ i : Fin m,
        (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i → s x ≤ s y) ∧
          (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i ≤ y i →
            s y ≤ s x) := by
  rfl

/-- Strict signed coordinatewise monotonicity of `s` on `box a b` with respect to `S_pos`: `s` is
strictly increasing in coordinate `i` when `i ∈ S_pos` and strictly decreasing in coordinate `i`
when `i ∉ S_pos`. -/
def IsCoordStrictMonoWrt {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) : Prop :=
  ∀ i : Fin m,
    (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i → s x < s y) ∧
      (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i → s y < s x)

/-- Definitional equality for `IsCoordStrictMonoWrt`. -/
theorem isCoordStrictMonoWrt_def {m : ℕ} (a b : Fin m → ℝ) (S_pos : Set (Fin m))
    (s : (Fin m → ℝ) → ℝ) :
    IsCoordStrictMonoWrt a b S_pos s =
      ∀ i : Fin m,
        (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i → s x < s y) ∧
          (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i →
            s y < s x) := by
  rfl

/-- Equivalence characterization of `IsCoordStrictMonoWrt`. -/
@[simp, grind =]
theorem isCoordStrictMonoWrt_iff {m : ℕ} {a b : Fin m → ℝ} {S_pos : Set (Fin m)}
    {s : (Fin m → ℝ) → ℝ} :
    IsCoordStrictMonoWrt a b S_pos s ↔
      ∀ i : Fin m,
        (i ∈ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i → s x < s y) ∧
          (i ∉ S_pos → ∀ x ∈ box a b, ∀ y ∈ box a b, (∀ k ≠ i, x k = y k) → x i < y i →
            s y < s x) := by
  rfl

/-- The `i`-th signed quantile coordinate `G_i(t)` associated with index partition `S_pos` and
marginals `μ`: equals `(μ i).quantile t` when `i ∈ S_pos` and `(μ i).quantile (1 - t)` when
`i ∉ S_pos`. -/
def comonotoneCoord {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) (i : Fin m)
    (t : ℝ) : ℝ := by
  classical exact if i ∈ S_pos then (μ i).quantile t else (μ i).quantile (1 - t)

/-- Definitional equality for `comonotoneCoord`. -/
theorem comonotoneCoord_def {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) (i : Fin m)
    (t : ℝ) :
    comonotoneCoord S_pos μ i t =
      by classical exact if i ∈ S_pos then (μ i).quantile t else (μ i).quantile (1 - t) := by
  classical simp [comonotoneCoord]

/-- When `i ∈ S_pos`, `comonotoneCoord S_pos μ i t` evaluates to `(μ i).quantile t`. -/
@[simp, grind =]
theorem comonotoneCoord_of_mem {m : ℕ} {S_pos : Set (Fin m)} {μ : Fin m → Measure ℝ} {i : Fin m}
    (hi : i ∈ S_pos) (t : ℝ) :
    comonotoneCoord S_pos μ i t = (μ i).quantile t := by
  classical simp [comonotoneCoord, hi]

/-- When `i ∉ S_pos`, `comonotoneCoord S_pos μ i t` evaluates to `(μ i).quantile (1 - t)`. -/
@[simp, grind =]
theorem comonotoneCoord_of_notMem {m : ℕ} {S_pos : Set (Fin m)} {μ : Fin m → Measure ℝ} {i : Fin m}
    (hi : i ∉ S_pos) (t : ℝ) :
    comonotoneCoord S_pos μ i t = (μ i).quantile (1 - t) := by
  classical simp [comonotoneCoord, hi]

/-- Measurability of `comonotoneCoord S_pos μ i` as a function of the quantile level `t : ℝ`. -/
@[fun_prop]
theorem measurable_comonotoneCoord {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ)
    (i : Fin m) :
    Measurable (comonotoneCoord S_pos μ i) := by
  by_cases hi : i ∈ S_pos
  · have h_eq : comonotoneCoord S_pos μ i = (μ i).quantile :=
      funext (comonotoneCoord_of_mem hi)
    rw [h_eq]
    exact Measure.measurable_quantile (μ i)
  · have h_eq : comonotoneCoord S_pos μ i = fun t ↦ (μ i).quantile (1 - t) :=
      funext (comonotoneCoord_of_notMem hi)
    rw [h_eq]
    exact (Measure.measurable_quantile (μ i)).comp (measurable_const.sub measurable_id)

/-- The `s`-comonotone coupling `(G_0, ..., G_{m-1})_# Leb_{(0, 1)}` associated with index subset
`S_pos` and one-dimensional marginals `μ`. -/
def sComonotoneCoupling {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) :
    Measure (Fin m → ℝ) :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t i ↦ comonotoneCoord S_pos μ i t)

/-- Definitional equality for `sComonotoneCoupling`. -/
theorem sComonotoneCoupling_def {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ) :
    sComonotoneCoupling S_pos μ =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t i ↦ comonotoneCoord S_pos μ i t) := by
  rfl

/-- Evaluating `sComonotoneCoupling S_pos μ` on a measurable set pulls back along the signed
quantile map. -/
@[simp, grind =]
theorem sComonotoneCoupling_apply {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ)
    {s : Set (Fin m → ℝ)} (hs : MeasurableSet s) :
    sComonotoneCoupling S_pos μ s =
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) ((fun t i ↦ comonotoneCoord S_pos μ i t) ⁻¹' s) :=
  Measure.map_apply (Measurable.of_eval fun i ↦ measurable_comonotoneCoord S_pos μ i) hs

private theorem map_one_sub_volume_Ioo :
    (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (fun t : ℝ ↦ 1 - t) =
      volume.restrict (Set.Ioo (0 : ℝ) 1) := by
  have hmp := ((volume : Measure ℝ).measurePreserving_sub_left 1).restrict_preimage
    (measurableSet_Ioo (a := (0 : ℝ)) (b := 1))
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
    ext t
    simp only [Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h0, h1⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [hpre] at hmp
  exact hmp.map_eq

/-- For any family of one-dimensional probability measures `μ`, `sComonotoneCoupling S_pos μ` is a
multi-marginal coupling of `μ`. -/
theorem isMultiCoupling_sComonotoneCoupling {m : ℕ} (S_pos : Set (Fin m)) (μ : Fin m → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] :
    TauCeti.Measure.IsMultiCoupling (sComonotoneCoupling S_pos μ) μ where
  marginal_eq i := by
    have hmap : Measurable (fun (t : ℝ) (j : Fin m) ↦ comonotoneCoord S_pos μ j t) :=
      Measurable.of_eval fun j ↦ measurable_comonotoneCoord S_pos μ j
    rw [sComonotoneCoupling_def, Measure.map_map (measurable_pi_apply i) hmap]
    change (volume.restrict (Set.Ioo (0 : ℝ) 1)).map (comonotoneCoord S_pos μ i) = μ i
    by_cases hi : i ∈ S_pos
    · have h_eq : comonotoneCoord S_pos μ i = (μ i).quantile :=
        funext (comonotoneCoord_of_mem hi)
      rw [h_eq]
      exact (μ i).map_quantile_volume_Ioo
    · have h_eq : comonotoneCoord S_pos μ i = ((μ i).quantile ∘ fun t : ℝ ↦ 1 - t) :=
        funext (comonotoneCoord_of_notMem hi)
      have hsub : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
      rw [h_eq, ← Measure.map_map (Measure.measurable_quantile (μ i)) hsub, map_one_sub_volume_Ioo]
      exact (μ i).map_quantile_volume_Ioo

/-- `sComonotoneCoupling S_pos μ` is always a probability measure, being a measurable pushforward
of Lebesgue measure restricted to `(0, 1)`. -/
instance isProbabilityMeasure_sComonotoneCoupling {m : ℕ} (S_pos : Set (Fin m))
    (μ : Fin m → Measure ℝ) :
    IsProbabilityMeasure (sComonotoneCoupling S_pos μ) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [sComonotoneCoupling_def]
  infer_instance

/-! ### 4. Spectral risk measures, effective surplus, partial transport & maximal correlation -/

/-- A function `α : ℝ → ℝ` is a bounded spectral function on `[0, 1]` when it is nonnegative and
nondecreasing on `[0, 1]`. Monotonicity on `[0, 1]` automatically bounds `α` between `α 0` and
`α 1` throughout `[0, 1]`. -/
def IsBoundedSpectralFunction (α : ℝ → ℝ) : Prop :=
  (∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ α m) ∧ MonotoneOn α (Set.Icc (0 : ℝ) 1)

/-- Definitional equality for `IsBoundedSpectralFunction`. -/
theorem isBoundedSpectralFunction_def (α : ℝ → ℝ) :
    IsBoundedSpectralFunction α =
      ((∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ α m) ∧ MonotoneOn α (Set.Icc (0 : ℝ) 1)) := by
  rfl

/-- Equivalence characterization of `IsBoundedSpectralFunction`. -/
@[simp, grind =]
theorem isBoundedSpectralFunction_iff {α : ℝ → ℝ} :
    IsBoundedSpectralFunction α ↔
      (∀ m ∈ Set.Icc (0 : ℝ) 1, 0 ≤ α m) ∧ MonotoneOn α (Set.Icc (0 : ℝ) 1) := by
  rfl

/-- A bounded spectral function `α` is almost everywhere measurable on `(0, 1)`. -/
theorem IsBoundedSpectralFunction.aemeasurable_restrict_Ioo {α : ℝ → ℝ}
    (hα : IsBoundedSpectralFunction α) :
    AEMeasurable α (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
  aemeasurable_restrict_of_monotoneOn measurableSet_Ioo (hα.2.mono Set.Ioo_subset_Icc_self)

/-- A bounded spectral function `α` satisfies `α 0 ≤ α m ≤ α 1` for every `m ∈ [0, 1]`. -/
theorem IsBoundedSpectralFunction.mem_Icc_of_mem_Icc {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α)
    {m : ℝ} (hm : m ∈ Set.Icc (0 : ℝ) 1) :
    α m ∈ Set.Icc (α 0) (α 1) :=
  ⟨hα.2 ⟨le_rfl, zero_le_one⟩ hm hm.1, hα.2 hm ⟨zero_le_one, le_rfl⟩ hm.2⟩

/-- A normalized bounded risk spectrum is a bounded spectral function on `[0, 1]` whose Lebesgue
integral over `(0, 1)` equals `1`. -/
def IsNormalizedBoundedSpectrum (α : ℝ → ℝ) : Prop :=
  IsBoundedSpectralFunction α ∧ ∫ m in Set.Ioo (0 : ℝ) 1, α m = 1

/-- Definitional equality for `IsNormalizedBoundedSpectrum`. -/
theorem isNormalizedBoundedSpectrum_def (α : ℝ → ℝ) :
    IsNormalizedBoundedSpectrum α =
      (IsBoundedSpectralFunction α ∧ ∫ m in Set.Ioo (0 : ℝ) 1, α m = 1) := by
  rfl

/-- Equivalence characterization of `IsNormalizedBoundedSpectrum`. -/
@[simp, grind =]
theorem isNormalizedBoundedSpectrum_iff {α : ℝ → ℝ} :
    IsNormalizedBoundedSpectrum α ↔
      IsBoundedSpectralFunction α ∧ ∫ m in Set.Ioo (0 : ℝ) 1, α m = 1 := by
  rfl

/-- Every normalized bounded risk spectrum satisfies `ProbabilityTheory.IsRiskSpectrum`. -/
theorem IsNormalizedBoundedSpectrum.isRiskSpectrum {α : ℝ → ℝ}
    (hα : IsNormalizedBoundedSpectrum α) :
    ProbabilityTheory.IsRiskSpectrum α := by
  rw [ProbabilityTheory.isRiskSpectrum_iff]
  exact ⟨fun t ht ↦ hα.1.1 t (Set.Ico_subset_Icc_self ht),
    hα.1.2.mono Set.Ico_subset_Icc_self, hα.2⟩

/-- The spectral measure `α_# Leb_{(0, 1)}` on `ℝ` associated with a spectral function `α`. -/
def spectralMeasure (α : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Set.Ioo (0 : ℝ) 1)).map α

/-- Definitional equality for `spectralMeasure`. -/
theorem spectralMeasure_def (α : ℝ → ℝ) :
    spectralMeasure α = (volume.restrict (Set.Ioo (0 : ℝ) 1)).map α := by
  rfl

/-- Evaluating `spectralMeasure α` on a measurable set when `α` is measurable. -/
@[simp, grind =]
theorem spectralMeasure_apply_of_measurable {α : ℝ → ℝ} (hα : Measurable α) {s : Set ℝ}
    (hs : MeasurableSet s) :
    spectralMeasure α s = (volume.restrict (Set.Ioo (0 : ℝ) 1)) (α ⁻¹' s) :=
  Measure.map_apply hα hs

/-- Evaluating `spectralMeasure α` on a measurable set when `α` is a.e.-measurable on `(0, 1)`. -/
theorem spectralMeasure_apply_of_aemeasurable {α : ℝ → ℝ}
    (hα : AEMeasurable α (volume.restrict (Set.Ioo (0 : ℝ) 1))) {s : Set ℝ}
    (hs : MeasurableSet s) :
    spectralMeasure α s = (volume.restrict (Set.Ioo (0 : ℝ) 1)) (α ⁻¹' s) :=
  Measure.map_apply_of_aemeasurable hα hs

/-- For any function `α : ℝ → ℝ`, `spectralMeasure α` is a probability measure on `ℝ`. -/
instance instIsProbabilityMeasureSpectralMeasure (α : ℝ → ℝ) :
    IsProbabilityMeasure (spectralMeasure α) := by
  have : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [spectralMeasure_def]
  infer_instance

/-- If `α` is a bounded spectral function, `spectralMeasure α` is a probability measure. -/
theorem isProbabilityMeasure_spectralMeasure {α : ℝ → ℝ} (hα : IsBoundedSpectralFunction α) :
    IsProbabilityMeasure (spectralMeasure α) := by
  have hunif : IsProbabilityMeasure (volume.restrict (Set.Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [spectralMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff hα.aemeasurable_restrict_Ioo).mpr hunif

section
universe u

namespace FinCases

/-- Measurable space structure on `Fin.cases X₀ X i` induced by measurable spaces on `X₀` and
each `X j`. -/
scoped instance (priority := low) instMeasurableSpaceFinCases {d : ℕ} {X₀ : Type u}
    {X : Fin d → Type u} [h₀ : MeasurableSpace X₀] [hX : ∀ j, MeasurableSpace (X j)]
    (i : Fin (d + 1)) :
    MeasurableSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i) :=
  Fin.cases (motive := fun i ↦ MeasurableSpace (Fin.cases (motive := fun _ ↦ Type u) X₀ X i))
    h₀ hX i

end FinCases

end

open scoped FinCases

/-- The augmented `(d + 1)`-tuple of marginals `(spectralMeasure α, μ_1, ..., μ_d)` on
`Fin.cases ℝ X`. -/
def augMarginals {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, Measure (X j)) :
    ∀ i : Fin (d + 1), Measure (Fin.cases (motive := fun _ ↦ Type) ℝ X i) :=
  Fin.cases (motive := fun i ↦ Measure (Fin.cases (motive := fun _ ↦ Type) ℝ X i))
    (spectralMeasure α) μ

/-- Definitional equality for `augMarginals`. -/
theorem augMarginals_def {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, Measure (X j)) :
    augMarginals α μ =
      Fin.cases (motive := fun i ↦ Measure (Fin.cases (motive := fun _ ↦ Type) ℝ X i))
        (spectralMeasure α) μ := by
  rfl

/-- The `0`-th coordinate of `augMarginals α μ` is `spectralMeasure α`. -/
@[simp, grind =]
theorem augMarginals_zero {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, Measure (X j)) :
    augMarginals α μ 0 = spectralMeasure α := by
  rfl

/-- The `(j + 1)`-st coordinate of `augMarginals α μ` is `μ j`. -/
@[simp, grind =]
theorem augMarginals_succ {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (μ : ∀ j, Measure (X j)) (j : Fin d) :
    augMarginals α μ j.succ = μ j := by
  rfl

/-- The effective multi-marginal surplus function `s(x_0, x_1, ..., x_d) = x_0 * b(x_1, ..., x_d)`
associated with an output function `b : (∀ j : Fin d, X j) → ℝ`. -/
def effectiveSurplus {d : ℕ} {X : Fin d → Type} (b : (∀ j, X j) → ℝ)
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) : ℝ :=
  @HMul.hMul ℝ ℝ ℝ _ (x 0) (b (fun j ↦ x j.succ))

/-- Definitional equality for `effectiveSurplus`. -/
theorem effectiveSurplus_def {d : ℕ} {X : Fin d → Type} (b : (∀ j, X j) → ℝ) :
    effectiveSurplus b = fun x ↦ @HMul.hMul ℝ ℝ ℝ _ (x 0) (b (fun j ↦ x j.succ)) := by
  rfl

/-- Pointwise evaluation of `effectiveSurplus`. -/
@[simp, grind =]
theorem effectiveSurplus_apply {d : ℕ} {X : Fin d → Type} (b : (∀ j, X j) → ℝ)
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i) :
    effectiveSurplus b x = @HMul.hMul ℝ ℝ ℝ _ (x 0) (b (fun j ↦ x j.succ)) := by
  rfl

/-- A subset `S ⊆ ℝ × ℝ` is monotone nondecreasing when `p.1 < q.1` implies `p.2 ≤ q.2` for all
`p, q ∈ S`. -/
def IsMonotoneSupport2D (S : Set (ℝ × ℝ)) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2

/-- Definitional equality for `IsMonotoneSupport2D`. -/
theorem isMonotoneSupport2D_def (S : Set (ℝ × ℝ)) :
    IsMonotoneSupport2D S = ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2 := by
  rfl

/-- Equivalence characterization of `IsMonotoneSupport2D`. -/
@[simp, grind =]
theorem isMonotoneSupport2D_iff {S : Set (ℝ × ℝ)} :
    IsMonotoneSupport2D S ↔ ∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → p.2 ≤ q.2 := by
  rfl

/-- The two-dimensional pushforward `τ_π = ((x_0, x_1, ..., x_d) ↦ (x_0, b(x_1, ..., x_d)))_# π`
on `ℝ × ℝ` associated with output `b` and augmented plan `π`. -/
def pairPushforward {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (b : (∀ j, X j) → ℝ)
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)) :
    Measure (ℝ × ℝ) :=
  π.map (fun x ↦ (x 0, b (fun j ↦ x j.succ)))

/-- Definitional equality for `pairPushforward`. -/
theorem pairPushforward_def {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    (b : (∀ j, X j) → ℝ)
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i)) :
    pairPushforward b π = π.map (fun x ↦ (x 0, b (fun j ↦ x j.succ))) := by
  rfl

/-- Evaluating `pairPushforward b π` on a measurable subset of `ℝ × ℝ` when `b` is measurable. -/
@[simp, grind =]
theorem pairPushforward_apply {d : ℕ} {X : Fin d → Type} [∀ j, MeasurableSpace (X j)]
    {b : (∀ j, X j) → ℝ} (hb : Measurable b)
    (π : Measure (∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) ℝ X i))
    {s : Set (ℝ × ℝ)} (hs : MeasurableSet s) :
    pairPushforward b π s = π ((fun x ↦ (x 0, b (fun j ↦ x j.succ))) ⁻¹' s) :=
  Measure.map_apply ((measurable_pi_apply 0).prodMk (hb.comp measurable_tailProj)) hs

/-- A measure `γ` on `∀ j : Fin d, X j` is an optimal coupling for maximizing the `α`-spectral risk
of `b_# γ` over couplings of `μ` when `γ` is a multi-marginal coupling of `μ` with `b` integrable
under `γ` that maximizes `spectralRiskMeasure α (γ'.map b)` among all couplings `γ'` of `μ` with
`b` integrable under `γ'`. -/
def IsOptimalRiskCoupling {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (b : (∀ j, X j) → ℝ) (μ : ∀ j, Measure (X j)) (γ : Measure (∀ j, X j)) : Prop :=
  TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ ∧
    ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' →
      ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤
        ProbabilityTheory.spectralRiskMeasure α (γ.map b)

/-- Definitional equality for `IsOptimalRiskCoupling`. -/
theorem isOptimalRiskCoupling_def {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (b : (∀ j, X j) → ℝ) (μ : ∀ j, Measure (X j)) (γ : Measure (∀ j, X j)) :
    IsOptimalRiskCoupling α b μ γ =
      (TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ ∧
        ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' →
          ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤
            ProbabilityTheory.spectralRiskMeasure α (γ.map b)) := by
  rfl

/-- Equivalence characterization of `IsOptimalRiskCoupling`. -/
@[simp, grind =]
theorem isOptimalRiskCoupling_iff {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    {α : ℝ → ℝ} {b : (∀ j, X j) → ℝ} {μ : ∀ j, Measure (X j)} {γ : Measure (∀ j, X j)} :
    IsOptimalRiskCoupling α b μ γ ↔
      TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ ∧
        ∀ γ', TauCeti.Measure.IsMultiCoupling γ' μ → Integrable b γ' →
          ProbabilityTheory.spectralRiskMeasure α (γ'.map b) ≤
            ProbabilityTheory.spectralRiskMeasure α (γ.map b) := by
  rfl

/-- Worst-case (maximal) `α`-spectral risk `sup_γ R_α(b_# γ)` over all multi-marginal couplings `γ`
of `μ` under which `b` is integrable. -/
def maxSpectralRisk {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (b : (∀ j, X j) → ℝ) (μ : ∀ j, Measure (X j)) : ℝ :=
  sSup ((fun γ ↦ ProbabilityTheory.spectralRiskMeasure α (γ.map b)) ''
    {γ | TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ})

/-- Definitional equality for `maxSpectralRisk`. -/
theorem maxSpectralRisk_def {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (b : (∀ j, X j) → ℝ) (μ : ∀ j, Measure (X j)) :
    maxSpectralRisk α b μ =
      sSup ((fun γ ↦ ProbabilityTheory.spectralRiskMeasure α (γ.map b)) ''
        {γ | TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ}) := by
  rfl

/-- Pointwise evaluation of `maxSpectralRisk`. -/
@[simp, grind =]
theorem maxSpectralRisk_apply {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (α : ℝ → ℝ) (b : (∀ j, X j) → ℝ) (μ : ∀ j, Measure (X j)) :
    maxSpectralRisk α b μ =
      sSup ((fun γ ↦ ProbabilityTheory.spectralRiskMeasure α (γ.map b)) ''
        {γ | TauCeti.Measure.IsMultiCoupling γ μ ∧ Integrable b γ}) := by
  rfl

/-- A measure `γ` on `∀ j : Fin d, X j` is a partial multi-marginal coupling of `μ` with total mass
`m₀` (`γ ∈ Γ_{m₀}(μ_1, ..., μ_d)`) when `γ Set.univ = ENNReal.ofReal m₀` and each coordinate
marginal `γ.map (Function.eval j)` is dominated by `μ j`. -/
def IsPartialMultiCoupling {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (m₀ : ℝ) (μ : ∀ j, Measure (X j)) (γ : Measure (∀ j, X j)) : Prop :=
  γ Set.univ = ENNReal.ofReal m₀ ∧ ∀ j, γ.map (Function.eval j) ≤ μ j

/-- Definitional equality for `IsPartialMultiCoupling`. -/
theorem isPartialMultiCoupling_def {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    (m₀ : ℝ) (μ : ∀ j, Measure (X j)) (γ : Measure (∀ j, X j)) :
    IsPartialMultiCoupling m₀ μ γ =
      (γ Set.univ = ENNReal.ofReal m₀ ∧ ∀ j, γ.map (Function.eval j) ≤ μ j) := by
  rfl

/-- Equivalence characterization of `IsPartialMultiCoupling`. -/
@[simp, grind =]
theorem isPartialMultiCoupling_iff {d : ℕ} {X : Fin d → Type*} [∀ j, MeasurableSpace (X j)]
    {m₀ : ℝ} {μ : ∀ j, Measure (X j)} {γ : Measure (∀ j, X j)} :
    IsPartialMultiCoupling m₀ μ γ ↔
      γ Set.univ = ENNReal.ofReal m₀ ∧ ∀ j, γ.map (Function.eval j) ≤ μ j := by
  rfl

/-- The multi-dimensional maximal correlation risk measure `R_ν(η) = sup_π ∫ ⟨z.1, z.2⟩ dπ` on
`EuclideanSpace ℝ (Fin n)` with reference law `ν`, taken over couplings `π` of `η` and `ν` under
which the Euclidean inner product is integrable. -/
def maximalCorrelationRisk {n : ℕ} (ν η : Measure (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup ((fun π ↦ ∫ z, inner ℝ z.1 z.2 ∂π) ''
    {π | TauCeti.IsCoupling π η ν ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ inner ℝ z.1 z.2) π})

/-- Definitional equality for `maximalCorrelationRisk`. -/
theorem maximalCorrelationRisk_def {n : ℕ} (ν η : Measure (EuclideanSpace ℝ (Fin n))) :
    maximalCorrelationRisk ν η =
      sSup ((fun π ↦ ∫ z, inner ℝ z.1 z.2 ∂π) ''
        {π | TauCeti.IsCoupling π η ν ∧
          Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            inner ℝ z.1 z.2) π}) := by
  rfl

/-- Pointwise evaluation of `maximalCorrelationRisk`. -/
@[simp, grind =]
theorem maximalCorrelationRisk_apply {n : ℕ} (ν η : Measure (EuclideanSpace ℝ (Fin n))) :
    maximalCorrelationRisk ν η =
      sSup ((fun π ↦ ∫ z, inner ℝ z.1 z.2 ∂π) ''
        {π | TauCeti.IsCoupling π η ν ∧
          Integrable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            inner ℝ z.1 z.2) π}) := by
  rfl

/-- The multi-dimensional effective surplus `⟨b(x_1, ..., x_d), x_0⟩` for a vector-valued output
function `b : (∀ j : Fin d, X j) → EuclideanSpace ℝ (Fin n)` and reference variable `x_0` in
`EuclideanSpace ℝ (Fin n)`. -/
def multidimSurplus {d n : ℕ} {X : Fin d → Type}
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n))
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i) :
    ℝ :=
  inner ℝ (b (fun j ↦ x j.succ)) (x 0)

/-- Definitional equality for `multidimSurplus`. -/
theorem multidimSurplus_def {d n : ℕ} {X : Fin d → Type}
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n)) :
    multidimSurplus b = fun x ↦ inner ℝ (b (fun j ↦ x j.succ)) (x 0) := by
  rfl

/-- Pointwise evaluation of `multidimSurplus`. -/
@[simp, grind =]
theorem multidimSurplus_apply {d n : ℕ} {X : Fin d → Type}
    (b : (∀ j, X j) → EuclideanSpace ℝ (Fin n))
    (x : ∀ i : Fin (d + 1), Fin.cases (motive := fun _ ↦ Type) (EuclideanSpace ℝ (Fin n)) X i) :
    multidimSurplus b x = inner ℝ (b (fun j ↦ x j.succ)) (x 0) := by
  rfl

end Papers.arxiv_2211_07694

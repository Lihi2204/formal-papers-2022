module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoqian Gong, Benedetto Piccoli, "A
   measure model for the spread of viral infections with mutations", arXiv:2203.14515,
   https://arxiv.org/abs/2203.14515. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.MeasureTheory.OptimalTransport.GeneralizedWasserstein
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Support
public import TauCeti.MeasureTheory.OptimalTransport.Cost.Basic
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.MeasureTheory.Measure.Support

/-!
# Core Definitions for Coupled ODE-MDE Systems and Viral Mutation Models

This module introduces the foundational carriers and definitions for the formalization of
Xiaoqian Gong and Benedetto Piccoli, *A measure model for the spread of viral infections with
mutations* (`arXiv:2203.14515`).

## Main declarations

- `Papers.arxiv_2203_14515.Euc`, `Papers.arxiv_2203_14515.TangentEuc`:
  Euclidean space `ℝ^n` and its tangent bundle `Tℝ^n ≅ ℝ^n × ℝ^n`.
- `Papers.arxiv_2203_14515.IsCompactFiniteMeasure`:
  Positive Borel measures with finite mass and compact support (`𝓜(X)`).
- `Papers.arxiv_2203_14515.gWassDist`, `Papers.arxiv_2203_14515.IsGWassMinimizer`:
  Generalized Wasserstein distance `W^g` (`MeasureTheory.genWassersteinDist 1 1 1`).
- `Papers.arxiv_2203_14515.velocityGWassOp`:
  Velocity transport operator `𝒲^g` on `𝓜(Tℝ^n)`.
- `Papers.arxiv_2203_14515.IsPVF`, `Papers.arxiv_2203_14515.IsSupportSublinear`,
  `Papers.arxiv_2203_14515.IsMDESolution`:
  Probability vector fields, sublinear support growth `(H:bound)`, and weak MDE solutions.
- `Papers.arxiv_2203_14515.spaceApprox`, `Papers.arxiv_2203_14515.velApprox`,
  `Papers.arxiv_2203_14515.lasStep`, `Papers.arxiv_2203_14515.lasInterp`:
  Lattice discretization operators `𝒜_N^x`, `𝒜_N^v` and Lattice Approximate Solutions (LAS).
- `Papers.arxiv_2203_14515.IsODEMDESolution`,
  `Papers.arxiv_2203_14515.IsLipschitzSemigroupLiteral`,
  `Papers.arxiv_2203_14515.IsLipschitzSemigroupWith`,
  `Papers.arxiv_2203_14515.ODEMDEAssumptionsLiteral`,
  `Papers.arxiv_2203_14515.ODEMDEAssumptions`,
  `Papers.arxiv_2203_14515.eulerLASStep`, `Papers.arxiv_2203_14515.DiracGerm`,
  `Papers.arxiv_2203_14515.IsCompatibleWithDiracGerm`:
  Coupled ODE-MDE solutions, Lipschitz semigroups, Euler-LAS schemes, and Dirac germs.

## Source correspondence

Corresponds to Definitions 2.1–2.4, 2.6, 3.1–3.3, 3.5, 3.8–3.9 (`def: g-wass`,
`def: operator_W_g`, `def:sol-MDE`, `def:LAS`, `eq:ODE-MDE`, `def:sol-ODE-MDE`,
`def:Lip-semigroup-OM`, `def:Euler-LAS`, `def: Dirac_germ`, `def: Compatinility_semigroup`) in
`7_MDECOV_final_version.tex` (`arXiv:2203.14515v1`).

## Formalization notes

Both literal and repaired predicates for Lipschitz semigroups and Theorem 3.4 hypotheses are
provided here so that counterexamples to the literal statements and proofs of the sharp repairs
are both formalized; see `Papers/arxiv_2203_14515/README.md` (`## Formalization Notes`).
-/

namespace Papers.arxiv_2203_14515

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

@[expose] public section

/-- Euclidean space `ℝ^n` equipped with the standard `L²` norm. -/
abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Tangent bundle `Tℝ^n ≅ ℝ^n × ℝ^n` of `ℝ^n`. -/
abbrev TangentEuc (n : ℕ) := Euc n × Euc n

end

public section

noncomputable section

/-! ### 1. Compactly supported finite Borel measures `𝓜(X)` -/

/-- A positive Borel measure with finite total mass and compact topological support,
corresponding to `𝓜(X)` in Section 2. -/
def IsCompactFiniteMeasure {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) : Prop :=
  IsFiniteMeasure μ ∧ IsCompact μ.support

theorem isCompactFiniteMeasure_def {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) :
    IsCompactFiniteMeasure μ ↔ IsFiniteMeasure μ ∧ IsCompact μ.support := by
  rfl

@[simp]
theorem isCompactFiniteMeasure_iff {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} :
    IsCompactFiniteMeasure μ ↔ IsFiniteMeasure μ ∧ IsCompact μ.support := by
  rfl

theorem IsCompactFiniteMeasure.isFiniteMeasure {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (h : IsCompactFiniteMeasure μ) :
    IsFiniteMeasure μ :=
  h.1

theorem IsCompactFiniteMeasure.isCompact_support {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {μ : Measure X} (h : IsCompactFiniteMeasure μ) :
    IsCompact μ.support :=
  h.2

theorem isCompactFiniteMeasure_zero {X : Type*} [TopologicalSpace X] [MeasurableSpace X] :
    IsCompactFiniteMeasure (0 : Measure X) :=
  ⟨inferInstance, by simp⟩

theorem isCompactFiniteMeasure_dirac {X : Type*} [TopologicalSpace X] [T1Space X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (x : X) :
    IsCompactFiniteMeasure (Measure.dirac x) := by
  refine ⟨inferInstance,
    (isCompact_singleton (x := x)).of_isClosed_subset Measure.isClosed_support ?_⟩
  intro y hy
  by_contra hne
  have hopen : IsOpen ({x}ᶜ : Set X) := isClosed_singleton.isOpen_compl
  have hzero : Measure.dirac x ({x}ᶜ : Set X) = 0 := by
    rw [Measure.dirac_apply' _ hopen.measurableSet]
    simp
  exact ((Measure.mem_support_iff_forall y).mp hy ({x}ᶜ) (hopen.mem_nhds hne)).ne' hzero

theorem isCompactFiniteMeasure_add {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ ν : Measure X} (hμ : IsCompactFiniteMeasure μ) (hν : IsCompactFiniteMeasure ν) :
    IsCompactFiniteMeasure (μ + ν) := by
  have := hμ.1
  have := hν.1
  exact ⟨inferInstance, by rw [Measure.support_add]; exact hμ.2.union hν.2⟩

theorem isCompactFiniteMeasure_smul {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} (hμ : IsCompactFiniteMeasure μ) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    IsCompactFiniteMeasure (c • μ) := by
  have := hμ.1
  have : IsFiniteMeasure (c • μ) := ⟨by
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ univ)⟩
  refine ⟨this, ?_⟩
  by_cases hc0 : c = 0
  · simp [hc0]
  · rw [Measure.support_smul_measure c μ hc0]
    exact hμ.2

theorem isCompactFiniteMeasure_of_le {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ ν : Measure X} (hν : IsCompactFiniteMeasure ν) (hle : μ ≤ ν) :
    IsCompactFiniteMeasure μ := by
  have := hν.1
  exact ⟨isFiniteMeasure_of_le ν hle,
    hν.2.of_isClosed_subset Measure.isClosed_support (Measure.support_mono hle)⟩

theorem isCompactFiniteMeasure_finset_sum {ι X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (s : Finset ι) {f : ι → Measure X}
    (hf : ∀ i ∈ s, IsCompactFiniteMeasure (f i)) :
    IsCompactFiniteMeasure (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isCompactFiniteMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isCompactFiniteMeasure_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem IsCompactFiniteMeasure.exists_support_subset_ball {E : Type*} [SeminormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (hμ : IsCompactFiniteMeasure μ) :
    ∃ R > (0 : ℝ), μ.support ⊆ Metric.ball 0 R := by
  obtain ⟨R, hR⟩ := hμ.2.isBounded.subset_ball (0 : E)
  refine ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left R 1))⟩

/-! ### 2. Generalized Wasserstein distance `W^g` and operator `𝒲^g` -/

/-- The generalized Wasserstein distance `W^g(μ, ν)` of Definition 2.1 (`def: g-wass`),
specialized from `MeasureTheory.genWassersteinDist 1 1 1`. -/
def gWassDist {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) : ℝ :=
  MeasureTheory.genWassersteinDist 1 1 1 μ ν

theorem gWassDist_def {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    gWassDist μ ν = MeasureTheory.genWassersteinDist 1 1 1 μ ν := by
  rfl

@[simp]
theorem gWassDist_nonneg {X : Type*} [MeasurableSpace X] [EDist X] (μ ν : Measure X) :
    0 ≤ gWassDist μ ν :=
  genWassersteinDist_nonneg 1 1 1 μ ν

@[simp]
theorem gWassDist_self {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] (μ : Measure X) [IsFiniteMeasure μ] :
    gWassDist μ μ = 0 :=
  genWassersteinDist_self 1 1 1 μ

theorem gWassDist_comm {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [MeasurableSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2) (μ ν : Measure X) :
    gWassDist μ ν = gWassDist ν μ :=
  genWassersteinDist_comm hd 1 1 1 μ ν

theorem gWassDist_triangle {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [StandardBorelSpace X] (hd : Measurable fun z : X × X ↦ edist z.1 z.2)
    (μ ν ρ : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [IsFiniteMeasure ρ] :
    gWassDist μ ρ ≤ gWassDist μ ν + gWassDist ν ρ :=
  genWassersteinDist_triangle hd 1 1 le_rfl μ ν ρ

@[simp]
theorem gWassDist_zero_left {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] (ν : Measure X) :
    gWassDist 0 ν = ν.real univ := by
  simp [gWassDist]

@[simp]
theorem gWassDist_zero_right {X : Type*} [TopologicalSpace X] [WeakPseudoEMetricSpace X]
    [MeasurableSpace X] [MeasurableEq X] (μ : Measure X) :
    gWassDist μ 0 = μ.real univ := by
  simp [gWassDist]

theorem gWassDist_add_le {X : Type*} [MeasurableSpace X] [EDist X]
    (μ₁ μ₂ ν₁ ν₂ : Measure X) [IsFiniteMeasure μ₁] [IsFiniteMeasure μ₂]
    [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂] :
    gWassDist (μ₁ + μ₂) (ν₁ + ν₂) ≤ gWassDist μ₁ ν₁ + gWassDist μ₂ ν₂ :=
  genWassersteinDist_add_le 1 1 le_rfl μ₁ μ₂ ν₁ ν₂

theorem gWassDist_smul {X : Type*} [MeasurableSpace X] [EDist X]
    (c : ℝ≥0) (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gWassDist ((c : ℝ≥0∞) • μ) ((c : ℝ≥0∞) • ν) = (c : ℝ) * gWassDist μ ν :=
  genWassersteinDist_one_smul 1 1 c μ ν

theorem gWassDist_eq_zero_iff {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    gWassDist μ ν = 0 ↔ μ = ν :=
  genWassersteinDist_eq_zero_iff zero_lt_one zero_lt_one one_ne_zero ENNReal.one_ne_top μ ν

theorem ofReal_gWassDist {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ENNReal.ofReal (gWassDist μ ν) = genWassersteinEDist 1 1 1 μ ν :=
  ofReal_genWassersteinDist 1 1 1 μ ν

theorem abs_measureReal_sub_le_gWassDist {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    |μ.real univ - ν.real univ| ≤ gWassDist μ ν := by
  have h := mul_enorm_measureReal_sub_le_genWassersteinEDist (1 : ℝ≥0∞) 1 1 μ ν
  rw [one_mul, ← ofReal_gWassDist μ ν] at h
  rw [← ENNReal.ofReal_le_ofReal_iff (gWassDist_nonneg μ ν)]
  simpa [Real.eNorm_eq_ofReal_abs] using h

theorem gWassDist_dirac_dirac {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (x y : X) :
    gWassDist (Measure.dirac x) (Measure.dirac y) = min 2 (dist x y) := by
  have h := genWassersteinDist_dirac_dirac (a := 1) (b := 1) (p := 1) le_rfl ENNReal.one_ne_top x y
  simpa [gWassDist] using h

/-- Predicate asserting that `(μ', ν')` is a dominated equal-mass minimizing pair in Definition 2.1
for `W^g(μ, ν)`. -/
def IsGWassMinimizer {X : Type*} [MeasurableSpace X] [EDist X]
    (μ ν μ' ν' : Measure X) : Prop :=
  μ' ≤ μ ∧ ν' ≤ ν ∧ μ' univ = ν' univ ∧
    (μ univ - μ' univ) + (ν univ - ν' univ) + TauCeti.wassersteinEDist 1 μ' ν' =
      genWassersteinEDist 1 1 1 μ ν

theorem isGWassMinimizer_iff {X : Type*} [MeasurableSpace X] [EDist X]
    {μ ν μ' ν' : Measure X} :
    IsGWassMinimizer μ ν μ' ν' ↔
      μ' ≤ μ ∧ ν' ≤ ν ∧ μ' univ = ν' univ ∧
        (μ univ - μ' univ) + (ν univ - ν' univ) + TauCeti.wassersteinEDist 1 μ' ν' =
          genWassersteinEDist 1 1 1 μ ν := by
  rfl

theorem exists_isGWassMinimizer {X : Type*} [PseudoMetricSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    ∃ μ' ν' : Measure X, IsGWassMinimizer μ ν μ' ν' := by
  obtain ⟨μ', ν', h1, h2, h3, h4⟩ :=
    exists_le_eq_genWassersteinEDist (1 : ℝ≥0∞) ENNReal.one_ne_top one_ne_zero ENNReal.one_ne_top
      μ ν
  exact ⟨μ', ν', h1, h2, h3, by simpa using h4⟩

/-- The projection `π₁₃ : Tℝ^n × Tℝ^n → ℝ^n × ℝ^n`, `(x, v, y, w) ↦ (x, y)`. -/
def projBasePair {n : ℕ} (p : TangentEuc n × TangentEuc n) : Euc n × Euc n :=
  (p.1.1, p.2.1)

@[simp]
theorem projBasePair_apply {n : ℕ} (p : TangentEuc n × TangentEuc n) :
    projBasePair p = (p.1.1, p.2.1) := by
  rfl

theorem measurable_projBasePair {n : ℕ} : Measurable (projBasePair (n := n)) :=
  (measurable_fst.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)

/-- The non-negative velocity comparison operator `𝒲^g(V₁, V₂)` of Definition 2.2
(`def: operator_W_g`, `eq:WW-g`), taking values in `ℝ≥0∞`. -/
def velocityGWassOp {n : ℕ} (V₁ V₂ : Measure (TangentEuc n)) : ℝ≥0∞ :=
  ⨅ (V₁' : Measure (TangentEuc n)) (V₂' : Measure (TangentEuc n))
    (T : Measure (TangentEuc n × TangentEuc n))
    (_ : V₁' ≤ V₁) (_ : V₂' ≤ V₂)
    (_ : TauCeti.IsCoupling T V₁' V₂')
    (_ : IsGWassMinimizer V₁.fst V₂.fst V₁'.fst V₂'.fst)
    (_ : TauCeti.IsOptimalCoupling (fun z : Euc n × Euc n ↦ edist z.1 z.2)
      (T.map projBasePair) V₁'.fst V₂'.fst),
    ∫⁻ p, edist p.1.2 p.2.2 ∂T

theorem velocityGWassOp_def {n : ℕ} (V₁ V₂ : Measure (TangentEuc n)) :
    velocityGWassOp V₁ V₂ =
      ⨅ (V₁' : Measure (TangentEuc n)) (V₂' : Measure (TangentEuc n))
        (T : Measure (TangentEuc n × TangentEuc n))
        (_ : V₁' ≤ V₁) (_ : V₂' ≤ V₂)
        (_ : TauCeti.IsCoupling T V₁' V₂')
        (_ : IsGWassMinimizer V₁.fst V₂.fst V₁'.fst V₂'.fst)
        (_ : TauCeti.IsOptimalCoupling (fun z : Euc n × Euc n ↦ edist z.1 z.2)
          (T.map projBasePair) V₁'.fst V₂'.fst),
        ∫⁻ p, edist p.1.2 p.2.2 ∂T := by
  rfl

theorem velocityGWassOp_le {n : ℕ} {V₁ V₂ V₁' V₂' : Measure (TangentEuc n)}
    {T : Measure (TangentEuc n × TangentEuc n)}
    (h1 : V₁' ≤ V₁) (h2 : V₂' ≤ V₂) (hT : TauCeti.IsCoupling T V₁' V₂')
    (hmin : IsGWassMinimizer V₁.fst V₂.fst V₁'.fst V₂'.fst)
    (hopt : TauCeti.IsOptimalCoupling (fun z : Euc n × Euc n ↦ edist z.1 z.2)
      (T.map projBasePair) V₁'.fst V₂'.fst) :
    velocityGWassOp V₁ V₂ ≤ ∫⁻ p, edist p.1.2 p.2.2 ∂T :=
  iInf_le_of_le V₁' <| iInf_le_of_le V₂' <| iInf_le_of_le T <|
    iInf_le_of_le h1 <| iInf_le_of_le h2 <| iInf_le_of_le hT <|
      iInf_le_of_le hmin <| iInf_le_of_le hopt le_rfl

theorem le_velocityGWassOp {n : ℕ} {V₁ V₂ : Measure (TangentEuc n)} {c : ℝ≥0∞}
    (h : ∀ V₁' V₂' T, V₁' ≤ V₁ → V₂' ≤ V₂ → TauCeti.IsCoupling T V₁' V₂' →
      IsGWassMinimizer V₁.fst V₂.fst V₁'.fst V₂'.fst →
      TauCeti.IsOptimalCoupling (fun z : Euc n × Euc n ↦ edist z.1 z.2)
        (T.map projBasePair) V₁'.fst V₂'.fst →
      c ≤ ∫⁻ p, edist p.1.2 p.2.2 ∂T) :
    c ≤ velocityGWassOp V₁ V₂ :=
  le_iInf fun V₁' ↦ le_iInf fun V₂' ↦ le_iInf fun T ↦
    le_iInf fun h1 ↦ le_iInf fun h2 ↦ le_iInf fun hT ↦
      le_iInf fun hmin ↦ le_iInf fun hopt ↦ h V₁' V₂' T h1 h2 hT hmin hopt

/-- Real-valued version of `velocityGWassOp`. -/
def velocityGWassOpReal {n : ℕ} (V₁ V₂ : Measure (TangentEuc n)) : ℝ :=
  (velocityGWassOp V₁ V₂).toReal

theorem velocityGWassOpReal_def {n : ℕ} (V₁ V₂ : Measure (TangentEuc n)) :
    velocityGWassOpReal V₁ V₂ = (velocityGWassOp V₁ V₂).toReal := by
  rfl

@[simp]
theorem velocityGWassOpReal_nonneg {n : ℕ} (V₁ V₂ : Measure (TangentEuc n)) :
    0 ≤ velocityGWassOpReal V₁ V₂ :=
  ENNReal.toReal_nonneg

/-! ### 3. Probability Vector Fields (PVFs) and Measure Differential Equations (MDEs) -/

/-- A Probability Vector Field (PVF) on `𝓜(ℝ^n)` (Definition 2.3): maps compactly supported
finite measures `μ` to compactly supported finite measures `V[μ]` on `Tℝ^n` whose base
projection `π₁# V[μ]` equals `μ`. -/
def IsPVF {n : ℕ} (V : Measure (Euc n) → Measure (TangentEuc n)) : Prop :=
  ∀ μ, IsCompactFiniteMeasure μ → IsCompactFiniteMeasure (V μ) ∧ (V μ).fst = μ

theorem isPVF_iff {n : ℕ} {V : Measure (Euc n) → Measure (TangentEuc n)} :
    IsPVF V ↔ ∀ μ, IsCompactFiniteMeasure μ → IsCompactFiniteMeasure (V μ) ∧ (V μ).fst = μ := by
  rfl

/-- Hypothesis `(H:bound)`: `V` is support sublinear, i.e., there exists `C > 0` such that
whenever `supp(μ) ⊆ closedBall 0 R` (`R ≥ 0`), every `(x, v) ∈ supp(V[μ])` satisfies
`‖v‖ ≤ C * (1 + R)`. -/
def IsSupportSublinear {n : ℕ} (V : Measure (Euc n) → Measure (TangentEuc n)) : Prop :=
  ∃ C > (0 : ℝ), ∀ μ, IsCompactFiniteMeasure μ → ∀ R ≥ (0 : ℝ),
    μ.support ⊆ Metric.closedBall 0 R → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ C * (1 + R)

theorem isSupportSublinear_iff {n : ℕ} {V : Measure (Euc n) → Measure (TangentEuc n)} :
    IsSupportSublinear V ↔
      ∃ C > (0 : ℝ), ∀ μ, IsCompactFiniteMeasure μ → ∀ R ≥ (0 : ℝ),
        μ.support ⊆ Metric.closedBall 0 R → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ C * (1 + R) := by
  rfl

/-- Equivalence between the closed-ball form of `(H:bound)` and the explicit `sSup` norm bound
for every nonempty compactly supported measure `μ`. -/
theorem norm_vel_le_of_isSupportSublinear {n : ℕ}
    {V : Measure (Euc n) → Measure (TangentEuc n)} {C : ℝ}
    (hC : ∀ μ, IsCompactFiniteMeasure μ → ∀ R ≥ (0 : ℝ),
      μ.support ⊆ Metric.closedBall 0 R → ∀ p ∈ (V μ).support, ‖p.2‖ ≤ C * (1 + R))
    {μ : Measure (Euc n)} (hμ : IsCompactFiniteMeasure μ) (hne : μ.support.Nonempty)
    {p : TangentEuc n} (hp : p ∈ (V μ).support) :
    ‖p.2‖ ≤ C * (1 + sSup (norm '' μ.support)) := by
  have hbdd : BddAbove (norm '' μ.support) := (hμ.2.image continuous_norm).bddAbove
  have hnonneg : 0 ≤ sSup (norm '' μ.support) := by
    obtain ⟨x, hx⟩ := hne
    exact le_trans (norm_nonneg x) (le_csSup hbdd ⟨x, hx, rfl⟩)
  refine hC μ hμ (sSup (norm '' μ.support)) hnonneg ?_ p hp
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_csSup hbdd ⟨x, hx, rfl⟩

/-- Weak solution to the MDE Cauchy problem `μ̇ = V[μ]`, `μ(0) = μ₀` on `[0, T]`
(Definition 2.4, `def:sol-MDE`, `eq:sol-MDE`). -/
def IsMDESolution {n : ℕ} (V : Measure (Euc n) → Measure (TangentEuc n))
    (T : ℝ) (μ₀ : Measure (Euc n)) (μ : ℝ → Measure (Euc n)) : Prop :=
  μ 0 = μ₀ ∧
  (∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (μ t) ∧ (μ t) univ = μ₀ univ) ∧
  ∀ f : Euc n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    (∀ᵐ s ∂(volume.restrict (Icc 0 T)),
      Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) (V (μ s))) ∧
    IntegrableOn (fun s ↦ ∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ s))) (Icc 0 T) volume ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ x, f x ∂(μ t)) 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt (fun s ↦ ∫ x, f x ∂(μ s)) (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t))) t)

theorem isMDESolution_iff {n : ℕ} {V : Measure (Euc n) → Measure (TangentEuc n)}
    {T : ℝ} {μ₀ : Measure (Euc n)} {μ : ℝ → Measure (Euc n)} :
    IsMDESolution V T μ₀ μ ↔
      μ 0 = μ₀ ∧
      (∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (μ t) ∧ (μ t) univ = μ₀ univ) ∧
      ∀ f : Euc n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ᵐ s ∂(volume.restrict (Icc 0 T)),
          Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) (V (μ s))) ∧
        IntegrableOn (fun s ↦ ∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ s))) (Icc 0 T) volume ∧
        AbsolutelyContinuousOnInterval (fun t ↦ ∫ x, f x ∂(μ t)) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          HasDerivAt (fun s ↦ ∫ x, f x ∂(μ s)) (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t))) t) := by
  rfl

/-! ### 4. Lattice discretization operators `𝒜_N^x`, `𝒜_N^v` and LAS -/

/-- Time step size `Δ_N = 1 / N`. -/
def timeStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Velocity step size `Δ_N^v = 1 / N`. -/
def velStep (N : ℕ) : ℝ := 1 / (N : ℝ)

/-- Space step size `Δ_N^x = 1 / N²`. -/
def spaceStep (N : ℕ) : ℝ := 1 / ((N : ℝ) ^ 2)

theorem timeStep_def (N : ℕ) : timeStep N = 1 / (N : ℝ) := by rfl
theorem velStep_def (N : ℕ) : velStep N = 1 / (N : ℝ) := by rfl
theorem spaceStep_def (N : ℕ) : spaceStep N = 1 / ((N : ℝ) ^ 2) := by rfl

/-- Finite index set of integer lattice coordinates for `ℤ^n / N² ∩ [-N, N]^n`. -/
def spaceGridIndices (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ) ^ 3) ((N : ℤ) ^ 3)

/-- Finite index set of integer lattice coordinates for `ℤ^n / N ∩ [-N, N]^n`. -/
def velGridIndices (n N : ℕ) : Finset (Fin n → ℤ) :=
  Fintype.piFinset fun _ ↦ Finset.Icc (-(N : ℤ) ^ 2) ((N : ℤ) ^ 2)

/-- Spatial lattice point `x_i = i / N² ∈ ℝ^n`. -/
def spaceGridPoint {n : ℕ} (N : ℕ) (i : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 fun r ↦ (i r : ℝ) / ((N : ℝ) ^ 2)

/-- Velocity lattice point `v_j = j / N ∈ ℝ^n`. -/
def velGridPoint {n : ℕ} (N : ℕ) (j : Fin n → ℤ) : Euc n :=
  WithLp.toLp 2 fun r ↦ (j r : ℝ) / (N : ℝ)

/-- Half-open spatial lattice cell `x_i + [0, 1/N²)^n`. -/
def spaceCell {n : ℕ} (N : ℕ) (i : Fin n → ℤ) : Set (Euc n) :=
  {x : Euc n | ∀ r, (i r : ℝ) / ((N : ℝ) ^ 2) ≤ x r ∧ x r < ((i r : ℝ) + 1) / ((N : ℝ) ^ 2)}

/-- Half-open velocity lattice cell `v_j + [0, 1/N)^n`. -/
def velCell {n : ℕ} (N : ℕ) (j : Fin n → ℤ) : Set (Euc n) :=
  {v : Euc n | ∀ r, (j r : ℝ) / (N : ℝ) ≤ v r ∧ v r < ((j r : ℝ) + 1) / (N : ℝ)}

theorem mem_spaceGridIndices_iff {n N : ℕ} {i : Fin n → ℤ} :
    i ∈ spaceGridIndices n N ↔ ∀ r, -(N : ℤ) ^ 3 ≤ i r ∧ i r ≤ (N : ℤ) ^ 3 := by
  simp [spaceGridIndices, Finset.mem_Icc]

theorem mem_velGridIndices_iff {n N : ℕ} {j : Fin n → ℤ} :
    j ∈ velGridIndices n N ↔ ∀ r, -(N : ℤ) ^ 2 ≤ j r ∧ j r ≤ (N : ℤ) ^ 2 := by
  simp [velGridIndices, Finset.mem_Icc]

theorem spaceGridPoint_apply {n N : ℕ} (i : Fin n → ℤ) (r : Fin n) :
    spaceGridPoint N i r = (i r : ℝ) / ((N : ℝ) ^ 2) := by
  rfl

theorem velGridPoint_apply {n N : ℕ} (j : Fin n → ℤ) (r : Fin n) :
    velGridPoint N j r = (j r : ℝ) / (N : ℝ) := by
  rfl

theorem mem_spaceCell_iff {n N : ℕ} {i : Fin n → ℤ} {x : Euc n} :
    x ∈ spaceCell N i ↔
      ∀ r, (i r : ℝ) / ((N : ℝ) ^ 2) ≤ x r ∧ x r < ((i r : ℝ) + 1) / ((N : ℝ) ^ 2) := by
  rfl

theorem mem_velCell_iff {n N : ℕ} {j : Fin n → ℤ} {v : Euc n} :
    v ∈ velCell N j ↔
      ∀ r, (j r : ℝ) / (N : ℝ) ≤ v r ∧ v r < ((j r : ℝ) + 1) / (N : ℝ) := by
  rfl

/-- Spatial Dirac approximation operator `𝒜_N^x(μ)` (`eq:disc-x`). -/
def spaceApprox {n : ℕ} (N : ℕ) (μ : Measure (Euc n)) : Measure (Euc n) :=
  ∑ i ∈ spaceGridIndices n N, μ (spaceCell N i) • Measure.dirac (spaceGridPoint N i)

/-- Velocity Dirac approximation operator `𝒜_N^v(V[μ])` (`eq:disc-v`). -/
def velApprox {n : ℕ} (N : ℕ) (Vμ : Measure (TangentEuc n)) : Measure (TangentEuc n) :=
  ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
    Vμ ({spaceGridPoint N i} ×ˢ velCell N j) •
      Measure.dirac (spaceGridPoint N i, velGridPoint N j)

theorem spaceApprox_def {n : ℕ} (N : ℕ) (μ : Measure (Euc n)) :
    spaceApprox N μ =
      ∑ i ∈ spaceGridIndices n N, μ (spaceCell N i) • Measure.dirac (spaceGridPoint N i) := by
  rfl

theorem velApprox_def {n : ℕ} (N : ℕ) (Vμ : Measure (TangentEuc n)) :
    velApprox N Vμ =
      ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
        Vμ ({spaceGridPoint N i} ×ˢ velCell N j) •
          Measure.dirac (spaceGridPoint N i, velGridPoint N j) := by
  rfl

/-- Discrete-time Lattice Approximate Solution (LAS) `μ_ℓ^N` (Definition 2.6, `eq:def-rec`). -/
def lasStep {n : ℕ} (N : ℕ) (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) : ℕ → Measure (Euc n)
  | 0 => spaceApprox N μ₀
  | ℓ + 1 =>
    let μ := lasStep N V μ₀ ℓ
    ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
      (V μ) ({spaceGridPoint N i} ×ˢ velCell N j) •
        Measure.dirac (spaceGridPoint N i + timeStep N • velGridPoint N j)

@[simp]
theorem lasStep_zero {n : ℕ} (N : ℕ) (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) :
    lasStep N V μ₀ 0 = spaceApprox N μ₀ := by
  rfl

theorem lasStep_succ {n : ℕ} (N : ℕ) (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) (ℓ : ℕ) :
    lasStep N V μ₀ (ℓ + 1) =
      ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
        (V (lasStep N V μ₀ ℓ)) ({spaceGridPoint N i} ×ˢ velCell N j) •
          Measure.dirac (spaceGridPoint N i + timeStep N • velGridPoint N j) := by
  rfl

/-- Interpolated LAS measure `μ^N(ℓ Δ_N + τ)` (Definition 2.6, `eq:def-mu-int`). -/
def lasInterp {n : ℕ} (N : ℕ) (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) : Measure (Euc n) :=
  ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
    (V (lasStep N V μ₀ ℓ)) ({spaceGridPoint N i} ×ˢ velCell N j) •
      Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j)

theorem lasInterp_def {n : ℕ} (N : ℕ) (V : Measure (Euc n) → Measure (TangentEuc n))
    (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) :
    lasInterp N V μ₀ ℓ τ =
      ∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
        (V (lasStep N V μ₀ ℓ)) ({spaceGridPoint N i} ×ˢ velCell N j) •
          Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j) := by
  rfl

/-! ### 5. Coupled ODE-MDE systems, Lipschitz semigroups, Euler-LAS, and Dirac germs -/

/-- Weak solution `(x, μ)` to the coupled ODE-MDE system `ẋ = g(x, μ)`, `μ̇ = V[μ] + s[μ, x]`
with initial datum `(x₀, μ₀)` on `[0, T]` (Definition 3.2, `def:sol-ODE-MDE`). -/
def IsODEMDESolution {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (T : ℝ) (x₀ : Euc m) (μ₀ : Measure (Euc n))
    (x : ℝ → Euc m) (μ : ℝ → Measure (Euc n)) : Prop :=
  AbsolutelyContinuousOnInterval x 0 T ∧
  (∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g (x τ) (μ τ)) ∧
  μ 0 = μ₀ ∧
  (∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (μ t) ∧ (μ t).real univ ≤ C) ∧
  ∀ f : Euc n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) (V (μ t))) ∧
    IntegrableOn (fun t ↦ ∫ y, f y ∂(s (μ t) (x t))) (Icc 0 T) volume ∧
    AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(μ t)) 0 T ∧
    (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
      HasDerivAt (fun τ ↦ ∫ y, f y ∂(μ τ))
        (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t)) + ∫ y, f y ∂(s (μ t) (x t))) t)

theorem isODEMDESolution_iff {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    {T : ℝ} {x₀ : Euc m} {μ₀ : Measure (Euc n)}
    {x : ℝ → Euc m} {μ : ℝ → Measure (Euc n)} :
    IsODEMDESolution g V s T x₀ μ₀ x μ ↔
      AbsolutelyContinuousOnInterval x 0 T ∧
      (∀ t ∈ Icc 0 T, x t = x₀ + ∫ τ in (0 : ℝ)..t, g (x τ) (μ τ)) ∧
      μ 0 = μ₀ ∧
      (∃ C > (0 : ℝ), ∀ t ∈ Icc 0 T, IsCompactFiniteMeasure (μ t) ∧ (μ t).real univ ≤ C) ∧
      ∀ f : Euc n → ℝ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          Integrable (fun p : TangentEuc n ↦ fderiv ℝ f p.1 p.2) (V (μ t))) ∧
        IntegrableOn (fun t ↦ ∫ y, f y ∂(s (μ t) (x t))) (Icc 0 T) volume ∧
        AbsolutelyContinuousOnInterval (fun t ↦ ∫ y, f y ∂(μ t)) 0 T ∧
        (∀ᵐ t ∂(volume.restrict (Icc 0 T)),
          HasDerivAt (fun τ ↦ ∫ y, f y ∂(μ τ))
            (∫ p, fderiv ℝ f p.1 p.2 ∂(V (μ t)) + ∫ y, f y ∂(s (μ t) (x t))) t) := by
  rfl

/-- Reparametrized Lipschitz semigroup for the coupled ODE-MDE system (Definition 3.3,
`def:Lip-semigroup-OM`), with explicit source-support radius offset `Rbar ≥ 0`.
Setting `Rbar = 0` recovers the literal printed support bound `B(0, e^{Ct}(R + M + 1))`. -/
def IsLipschitzSemigroupWith {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (T Rbar : ℝ) (S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)) : Prop :=
  (∀ x μ, IsCompactFiniteMeasure μ → S 0 x μ = (x, μ)) ∧
  (∀ x μ, IsCompactFiniteMeasure μ → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ + t₂ ≤ T →
    S t₁ (S t₂ x μ).1 (S t₂ x μ).2 = S (t₁ + t₂) x μ) ∧
  (∀ x μ, IsCompactFiniteMeasure μ →
    IsODEMDESolution g V s T x μ (fun t ↦ (S t x μ).1) (fun t ↦ (S t x μ).2)) ∧
  ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
      IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
      ‖x‖ ≤ M → ‖y‖ ≤ M →
      μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
      μ.real univ + ν.real univ ≤ M →
      ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
        ‖(S t₁ x μ).1‖ ≤ C ∧
        (S t₁ x μ).2.support ⊆ Metric.ball 0 (Real.exp (C * t₁) * (R + M + Rbar + 1)) ∧
        ‖(S t₁ x μ).1 - (S t₁ y ν).1‖ + gWassDist (S t₁ x μ).2 (S t₁ y ν).2 ≤
          Real.exp (C * t₁) * (‖x - y‖ + gWassDist μ ν) ∧
        ‖(S t₁ x μ).1 - (S t₂ x μ).1‖ + gWassDist (S t₁ x μ).2 (S t₂ x μ).2 ≤
          C * |t₁ - t₂|

/-- Literal Definition 3.3 (`def:Lip-semigroup-OM`) with `Rbar = 0`. -/
def IsLipschitzSemigroupLiteral {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (T : ℝ) (S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)) : Prop :=
  IsLipschitzSemigroupWith g V s T 0 S

theorem isLipschitzSemigroupWith_iff {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    {T Rbar : ℝ} {S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)} :
    IsLipschitzSemigroupWith g V s T Rbar S ↔
      (∀ x μ, IsCompactFiniteMeasure μ → S 0 x μ = (x, μ)) ∧
      (∀ x μ, IsCompactFiniteMeasure μ → ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T, t₁ + t₂ ≤ T →
        S t₁ (S t₂ x μ).1 (S t₂ x μ).2 = S (t₁ + t₂) x μ) ∧
      (∀ x μ, IsCompactFiniteMeasure μ →
        IsODEMDESolution g V s T x μ (fun t ↦ (S t x μ).1) (fun t ↦ (S t x μ).2)) ∧
      ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
          IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
          ‖x‖ ≤ M → ‖y‖ ≤ M →
          μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
          μ.real univ + ν.real univ ≤ M →
          ∀ t₁ ∈ Icc 0 T, ∀ t₂ ∈ Icc 0 T,
            ‖(S t₁ x μ).1‖ ≤ C ∧
            (S t₁ x μ).2.support ⊆ Metric.ball 0 (Real.exp (C * t₁) * (R + M + Rbar + 1)) ∧
            ‖(S t₁ x μ).1 - (S t₁ y ν).1‖ + gWassDist (S t₁ x μ).2 (S t₁ y ν).2 ≤
              Real.exp (C * t₁) * (‖x - y‖ + gWassDist μ ν) ∧
            ‖(S t₁ x μ).1 - (S t₂ x μ).1‖ + gWassDist (S t₁ x μ).2 (S t₂ x μ).2 ≤
              C * |t₁ - t₂| := by
  rfl

theorem isLipschitzSemigroupLiteral_iff {m n : ℕ}
    {g : Euc m → Measure (Euc n) → Euc m}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {s : Measure (Euc n) → Euc m → Measure (Euc n)}
    {T : ℝ} {S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)} :
    IsLipschitzSemigroupLiteral g V s T S ↔ IsLipschitzSemigroupWith g V s T 0 S := by
  rfl

/-- Exact literal hypotheses of Theorem 3.4 (`th:ODE-MDE`): `V` is a support-sublinear PVF,
`g` satisfies local `(OM:Lip-g)`, `V` satisfies local `(OM:Lip-V)`, and `s` satisfies
`(OM:bound-s)` and `(OM:Lip-s)`. -/
structure ODEMDEAssumptionsLiteral {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n)) : Prop where
  /-- `V` is a probability vector field on `𝓜(ℝ^n)`. -/
  isPVF : IsPVF V
  /-- `(H:bound)`: `V` has sublinear support growth. -/
  sublinear_V : IsSupportSublinear V
  /-- `(OM:Lip-g)`: local Lipschitz continuity of `g` on `‖x‖, ‖y‖ ≤ R` and
  `supp(μ) ∪ supp(ν) ⊆ B(0, R)`. -/
  lip_g : ∀ R > (0 : ℝ), ∃ L > (0 : ℝ), ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
    IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
    ‖x‖ ≤ R → ‖y‖ ≤ R →
    μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
    ‖g x μ - g y ν‖ ≤ L * (‖x - y‖ + gWassDist μ ν)
  /-- `(OM:Lip-V)`: local Lipschitz continuity of `V` with respect to `𝒲^g` and `W^g`. -/
  lip_V : ∀ R > (0 : ℝ), ∃ K > (0 : ℝ), ∀ μ ν : Measure (Euc n),
    IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
    μ.support ⊆ Metric.ball 0 R → ν.support ⊆ Metric.ball 0 R →
    velocityGWassOp (V μ) (V ν) ≤ ENNReal.ofReal (K * gWassDist μ ν)
  /-- `(OM:bound-s)`: uniform support and mass bound for the source `s[μ, x]`. -/
  bound_s : ∃ Rbar > (0 : ℝ), ∀ μ : Measure (Euc n), ∀ x : Euc m,
    IsCompactFiniteMeasure μ →
    IsCompactFiniteMeasure (s μ x) ∧
    (s μ x).support ⊆ Metric.ball 0 Rbar ∧ (s μ x).real univ ≤ Rbar
  /-- `(OM:Lip-s)`: global Lipschitz continuity of `s` with respect to `W^g`. -/
  lip_s : ∃ M > (0 : ℝ), ∀ x y : Euc m, ∀ μ ν : Measure (Euc n),
    IsCompactFiniteMeasure μ → IsCompactFiniteMeasure ν →
    gWassDist (s μ x) (s ν y) ≤ M * (‖x - y‖ + gWassDist μ ν)

/-- Repaired hypotheses for Theorem 3.4: adds sublinear growth of the ODE vector field `g` to
prevent finite-time blow-up. -/
structure ODEMDEAssumptions {m n : ℕ}
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n)) : Prop
    extends ODEMDEAssumptionsLiteral g V s where
  /-- Sublinear growth of `g` preventing finite-time ODE blow-up. -/
  growth_g : ∃ Cg > (0 : ℝ), ∀ x : Euc m, ∀ μ : Measure (Euc n),
    IsCompactFiniteMeasure μ → ‖g x μ‖ ≤ Cg * (1 + ‖x‖ + μ.real univ)

/-- Discrete-time Euler-LAS approximate solution `(x_ℓ^N, μ_ℓ^N)` (Definition 3.5,
`def:Euler-LAS`). -/
def eulerLASStep {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) : ℕ → Euc m × Measure (Euc n)
  | 0 => (x₀, spaceApprox N μ₀)
  | ℓ + 1 =>
    let p := eulerLASStep N g V s x₀ μ₀ ℓ
    let xNext := p.1 + timeStep N • g p.1 p.2
    let μNext :=
      (∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
        (V p.2) ({spaceGridPoint N i} ×ˢ velCell N j) •
          Measure.dirac (spaceGridPoint N i + timeStep N • velGridPoint N j)) +
      ENNReal.ofReal (timeStep N) • spaceApprox N (s p.2 p.1)
    (xNext, μNext)

@[simp]
theorem eulerLASStep_zero {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) :
    eulerLASStep N g V s x₀ μ₀ 0 = (x₀, spaceApprox N μ₀) := by
  rfl

theorem eulerLASStep_succ {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) :
    eulerLASStep N g V s x₀ μ₀ (ℓ + 1) =
      ((eulerLASStep N g V s x₀ μ₀ ℓ).1 +
          timeStep N • g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2,
        (∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
          (V (eulerLASStep N g V s x₀ μ₀ ℓ).2) ({spaceGridPoint N i} ×ˢ velCell N j) •
            Measure.dirac (spaceGridPoint N i + timeStep N • velGridPoint N j)) +
        ENNReal.ofReal (timeStep N) •
          spaceApprox N (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1)) := by
  rfl

/-- Interpolated Euler-LAS approximate solution `(x_ℓ^N(τ), μ_ℓ^N(τ))` for `τ ∈ [0, Δ_N]`
(Definition 3.5, `approximated_solution_measure`, `approximated_solution_space`). -/
def eulerLASInterp {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) : Euc m × Measure (Euc n) :=
  let p := eulerLASStep N g V s x₀ μ₀ ℓ
  (p.1 + τ • g p.1 p.2,
    (∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
      (V p.2) ({spaceGridPoint N i} ×ˢ velCell N j) •
        Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j)) +
    ENNReal.ofReal τ • spaceApprox N (s p.2 p.1))

theorem eulerLASInterp_def {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (ℓ : ℕ) (τ : ℝ) :
    eulerLASInterp N g V s x₀ μ₀ ℓ τ =
      ((eulerLASStep N g V s x₀ μ₀ ℓ).1 +
          τ • g (eulerLASStep N g V s x₀ μ₀ ℓ).1 (eulerLASStep N g V s x₀ μ₀ ℓ).2,
        (∑ i ∈ spaceGridIndices n N, ∑ j ∈ velGridIndices n N,
          (V (eulerLASStep N g V s x₀ μ₀ ℓ).2) ({spaceGridPoint N i} ×ˢ velCell N j) •
            Measure.dirac (spaceGridPoint N i + τ • velGridPoint N j)) +
        ENNReal.ofReal τ •
          spaceApprox N (s (eulerLASStep N g V s x₀ μ₀ ℓ).2 (eulerLASStep N g V s x₀ μ₀ ℓ).1)) := by
  rfl

/-- Continuous-time Euler-LAS curve `(x^N(t), μ^N(t))` on `[0, ∞)` for `N ≥ 1`. -/
def eulerLASCurve {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (t : ℝ) : Euc m × Measure (Euc n) :=
  let ℓ := Nat.floor (t * (N : ℝ))
  let τ := t - (ℓ : ℝ) * timeStep N
  eulerLASInterp N g V s x₀ μ₀ ℓ τ

theorem eulerLASCurve_def {m n : ℕ} (N : ℕ)
    (g : Euc m → Measure (Euc n) → Euc m)
    (V : Measure (Euc n) → Measure (TangentEuc n))
    (s : Measure (Euc n) → Euc m → Measure (Euc n))
    (x₀ : Euc m) (μ₀ : Measure (Euc n)) (t : ℝ) :
    eulerLASCurve N g V s x₀ μ₀ t =
      eulerLASInterp N g V s x₀ μ₀ (Nat.floor (t * (N : ℝ)))
        (t - (Nat.floor (t * (N : ℝ)) : ℝ) * timeStep N) := by
  rfl

/-- Discrete measure space `𝓜^D` of finite sums of rational-weighted Dirac masses at rational
points (Definition 3.8). -/
def IsRationalDiscreteMeasure {n : ℕ} (μ : Measure (Euc n)) : Prop :=
  ∃ (k : ℕ) (w : Fin k → ℚ) (x : Fin k → Fin n → ℚ),
    (∀ i, 0 ≤ w i) ∧
    μ = ∑ i : Fin k, ENNReal.ofReal (w i : ℝ) • Measure.dirac (WithLp.toLp 2 fun r ↦ (x i r : ℝ))

theorem isRationalDiscreteMeasure_iff {n : ℕ} {μ : Measure (Euc n)} :
    IsRationalDiscreteMeasure μ ↔
      ∃ (k : ℕ) (w : Fin k → ℚ) (x : Fin k → Fin n → ℚ),
        (∀ i, 0 ≤ w i) ∧
        μ = ∑ i : Fin k, ENNReal.ofReal (w i : ℝ) •
          Measure.dirac (WithLp.toLp 2 fun r ↦ (x i r : ℝ)) := by
  rfl

/-- A Dirac germ `γ` compatible with a PVF `V` (Definition 3.8, `def: Dirac_germ`). -/
structure DiracGerm {n : ℕ} (V : Measure (Euc n) → Measure (TangentEuc n)) where
  /-- Time horizon `ε(μ) > 0` for each discrete measure `μ`. -/
  horizon : Measure (Euc n) → ℝ
  /-- Curve `γ_μ(t)` defined for `t ∈ [0, ε(μ)]`. -/
  curve : Measure (Euc n) → ℝ → Measure (Euc n)
  /-- Uniform positivity of `ε(μ)` on measures with uniformly bounded support. -/
  horizon_uniform_pos : ∀ R > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ μ,
    IsRationalDiscreteMeasure μ → μ.support ⊆ Metric.ball 0 R → δ ≤ horizon μ
  /-- Each `γ_μ` is Lipschitz on `[0, ε(μ)]` with respect to `W^g`. -/
  lipschitz : ∀ μ, IsRationalDiscreteMeasure μ → ∃ L ≥ (0 : ℝ),
    ∀ t₁ ∈ Icc 0 (horizon μ), ∀ t₂ ∈ Icc 0 (horizon μ),
      gWassDist (curve μ t₁) (curve μ t₂) ≤ L * |t₁ - t₂|
  /-- Each `γ_μ` is a weak MDE solution to `μ̇ = V[μ]` on `[0, ε(μ)]`. -/
  isSolution : ∀ μ, IsRationalDiscreteMeasure μ → IsMDESolution V (horizon μ) μ (curve μ)

/-- Compatibility of a semigroup `S` with a Dirac germ `γ` (Definition 3.9,
`def: Compatinility_semigroup`, `eqn: compatibility_semigroup`). -/
def IsCompatibleWithDiracGerm {m n : ℕ}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    (γ : DiracGerm V) (T : ℝ)
    (S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)) : Prop :=
  ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
    ∀ x₀ : Euc m, ‖x₀‖ ≤ M →
    ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ →
      μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M →
      ∀ t ∈ Icc 0 T, t ≤ γ.horizon μ →
        gWassDist (S t x₀ μ).2 (γ.curve μ t) ≤ C * t ^ 2

theorem isCompatibleWithDiracGerm_iff {m n : ℕ}
    {V : Measure (Euc n) → Measure (TangentEuc n)}
    {γ : DiracGerm V} {T : ℝ}
    {S : ℝ → Euc m → Measure (Euc n) → Euc m × Measure (Euc n)} :
    IsCompatibleWithDiracGerm γ T S ↔
      ∀ R > (0 : ℝ), ∀ M > (0 : ℝ), ∃ C > (0 : ℝ),
        ∀ x₀ : Euc m, ‖x₀‖ ≤ M →
        ∀ μ : Measure (Euc n), IsRationalDiscreteMeasure μ →
          μ.support ⊆ Metric.ball 0 R → μ.real univ ≤ M →
          ∀ t ∈ Icc 0 T, t ≤ γ.horizon μ →
            gWassDist (S t x₀ μ).2 (γ.curve μ t) ≤ C * t ^ 2 :=
  Iff.rfl

end

end

end Papers.arxiv_2203_14515

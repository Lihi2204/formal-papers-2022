module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanisław Cichomski, Fedor Petrov, "A
   combinatorial proof of the Burdzy-Pitman conjecture", arXiv:2204.07219,
   https://arxiv.org/abs/2204.07219. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Independence.Basic
public import TauCeti.Probability.Distributions.Categorical.Basic

/-!
# Core Definitions for `arXiv:2204.07219`

Shared definitions and basic unfolding/membership API for Stanisław Cichomski and Fedor Petrov,
*"A combinatorial proof of the Burdzy–Pitman conjecture"*
(`BiPv2.tex`), placed strictly inside
`namespace Papers.«arxiv-2204.07219»` on canonical `Mathlib` and `TauCeti` carriers.
-/

@[expose] public section

open Convexity Finset MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory NNReal

namespace Papers.arxiv_2204_07219

/-! ### Finite Probability Simplex Constructor -/

/-- Construct a `Convexity.StdSimplex NNReal I` probability vector from a nonnegative real weight
function `w : I → ℝ` summing to `1`. -/
noncomputable def simplexOfReal {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : I, w i = 1) :
    StdSimplex ℝ≥0 I where
  weights := Finsupp.onFinset Finset.univ (fun i ↦ Real.toNNReal (w i))
    (fun _ _ ↦ Finset.mem_univ _)
  nonneg := fun _ ↦ bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact NNReal.coe_injective (by simp [hw, hsum])

@[simp]
theorem simplexOfReal_apply {I : Type*} [Fintype I]
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) (hsum : ∑ i : I, w i = 1) (i : I) :
    ((simplexOfReal w hw hsum).weights i : ℝ) = w i := by
  dsimp only [simplexOfReal]
  rw [Finsupp.coe_onFinset]
  exact Real.coe_toNNReal (w i) (hw i)

/-! ### Coherent Pairs, Coherent Independent Pairs, and Spread Sets (Sections 1 & 3) -/

/-- A pair `(X, Y)` of real random variables on `(Ω, mΩ, P)` is *coherent* (`(X, Y) ∈ 𝒞`,
`BiPv2.tex`, Section 1) if `P` is a probability measure and there exist sub-σ-algebras
`𝒢, ℋ ≤ mΩ` and an event `A` such that `X =ᵐ[P] P[A.indicator 1 | 𝒢]` and
`Y =ᵐ[P] P[A.indicator 1 | ℋ]`. -/
def IsCoherentPair {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : Prop :=
  IsProbabilityMeasure P ∧
    ∃ (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
      MeasurableSet[mΩ] A ∧
      X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] ∧
      Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ]

theorem isCoherentPair_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    IsCoherentPair P X Y ↔
      IsProbabilityMeasure P ∧
        ∃ (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
          MeasurableSet[mΩ] A ∧
          X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] ∧
          Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentPair_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (X Y : Ω → ℝ) :
    IsCoherentPair P X Y ↔
      ∃ (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
        MeasurableSet[mΩ] A ∧
        X =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | 𝒢] ∧
        Y =ᵐ[P] P[A.indicator (1 : Ω → ℝ) | ℋ] :=
  and_iff_right inferInstance

/-- A pair `(X, Y)` on `(Ω, mΩ, P)` is *coherent and independent* (`(X, Y) ∈ 𝒞_ℐ`,
`BiPv2.tex`, Section 1) if `(X, Y)` is coherent under `P` and `X` is independent of `Y`. -/
def IsCoherentIndepPair {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) : Prop :=
  IsCoherentPair P X Y ∧ IndepFun X Y P

theorem isCoherentIndepPair_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    IsCoherentIndepPair P X Y ↔ IsCoherentPair P X Y ∧ IndepFun X Y P :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentIndepPair_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (X Y : Ω → ℝ) :
    IsCoherentIndepPair P X Y ↔ IsCoherentPair P X Y ∧ IndepFun X Y P :=
  Iff.rfl

/-- A pair `(X, Y)` belongs to `𝒞_ℐ(n)` (`BiPv2.tex`, Section 3) if `(X, Y)` is coherent and
independent under `P` and both `X` and `Y` take at most `n` distinct values. -/
def IsFiniteCoherentIndepPair {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (X Y : Ω → ℝ) : Prop :=
  IsCoherentIndepPair P X Y ∧
    (Set.range X).Finite ∧ (Set.range X).ncard ≤ n ∧
    (Set.range Y).Finite ∧ (Set.range Y).ncard ≤ n

theorem isFiniteCoherentIndepPair_def {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (X Y : Ω → ℝ) :
    IsFiniteCoherentIndepPair P n X Y ↔
      IsCoherentIndepPair P X Y ∧
        (Set.range X).Finite ∧ (Set.range X).ncard ≤ n ∧
        (Set.range Y).Finite ∧ (Set.range Y).ncard ≤ n :=
  Iff.rfl

@[simp, grind =]
theorem isFiniteCoherentIndepPair_iff {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    (n : ℕ) (X Y : Ω → ℝ) :
    IsFiniteCoherentIndepPair P n X Y ↔
      IsCoherentIndepPair P X Y ∧
        (Set.range X).Finite ∧ (Set.range X).ncard ≤ n ∧
        (Set.range Y).Finite ∧ (Set.range Y).ncard ≤ n :=
  Iff.rfl

/-- A Borel measure `μ` on `ℝ × ℝ` is a *coherent joint distribution* (`μ ∈ 𝒞`, `BiPv2.tex`,
Section 1) if `μ` is the joint law of a coherent pair on a probability space in `Type u`. -/
def IsCoherentDist.{u} (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
    IsCoherentPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P

theorem isCoherentDist_def.{u} (μ : Measure (ℝ × ℝ)) :
    IsCoherentDist.{u} μ ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentDist_iff.{u} (μ : Measure (ℝ × ℝ)) :
    IsCoherentDist.{u} μ ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P :=
  Iff.rfl

/-- A Borel measure `μ` on `ℝ × ℝ` is a *coherent independent joint distribution* (`μ ∈ 𝒞_ℐ`,
`BiPv2.tex`, Section 1) if `μ` is the joint law of a coherent independent pair in `Type u`. -/
def IsCoherentIndepDist.{u} (μ : Measure (ℝ × ℝ)) : Prop :=
  ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
    IsCoherentIndepPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P

theorem isCoherentIndepDist_def.{u} (μ : Measure (ℝ × ℝ)) :
    IsCoherentIndepDist.{u} μ ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentIndepPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P :=
  Iff.rfl

@[simp, grind =]
theorem isCoherentIndepDist_iff.{u} (μ : Measure (ℝ × ℝ)) :
    IsCoherentIndepDist.{u} μ ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentIndepPair P X Y ∧ μ = Measure.map (fun ω ↦ (X ω, Y ω)) P :=
  Iff.rfl

/-- Set of tail probabilities `P.real {ω | δ ≤ |X ω - Y ω|}` over `(X, Y) ∈ 𝒞_ℐ` in `Type u`. -/
def coherentIndepSpreadSet.{u} (δ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
    IsCoherentIndepPair P X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r}

theorem coherentIndepSpreadSet_def.{u} (δ : ℝ) :
    coherentIndepSpreadSet.{u} δ =
      {r : ℝ | ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentIndepPair P X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r} :=
  rfl

@[simp, grind =]
theorem mem_coherentIndepSpreadSet_iff.{u} {δ r : ℝ} :
    r ∈ coherentIndepSpreadSet.{u} δ ↔
      ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
        IsCoherentIndepPair P X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r :=
  Iff.rfl

/-- Set of tail probabilities over `(X, Y) ∈ ⋃_{n ≥ 1} 𝒞_ℐ(n)` in `Type u`. -/
def finiteCoherentIndepSpreadSet.{u} (δ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ n : ℕ, 0 < n ∧
    ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
      IsFiniteCoherentIndepPair P n X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r}

theorem finiteCoherentIndepSpreadSet_def.{u} (δ : ℝ) :
    finiteCoherentIndepSpreadSet.{u} δ =
      {r : ℝ | ∃ n : ℕ, 0 < n ∧
        ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
          IsFiniteCoherentIndepPair P n X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r} :=
  rfl

@[simp, grind =]
theorem mem_finiteCoherentIndepSpreadSet_iff.{u} {δ r : ℝ} :
    r ∈ finiteCoherentIndepSpreadSet.{u} δ ↔
      ∃ n : ℕ, 0 < n ∧
        ∃ (Ω : Type u) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Y : Ω → ℝ),
          IsFiniteCoherentIndepPair P n X Y ∧ P.real {ω | δ ≤ |X ω - Y ω|} = r :=
  Iff.rfl

/-- Set of tail probabilities `P.real {ω | δ ≤ |P[A.indicator 1 | 𝒢] ω - P[A.indicator 1 | ℋ] ω|}`
over all probability spaces in `Type u`, events `A`, and independent sub-σ-algebras `𝒢, ℋ`. -/
def condExpIndepSpreadSet.{u} (δ : ℝ) : Set ℝ :=
  {r : ℝ | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
    (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
    MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
    P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
      (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = r}

theorem condExpIndepSpreadSet_def.{u} (δ : ℝ) :
    condExpIndepSpreadSet.{u} δ =
      {r : ℝ | ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
        MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
        P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
          (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = r} :=
  rfl

@[simp, grind =]
theorem mem_condExpIndepSpreadSet_iff.{u} {δ r : ℝ} :
    r ∈ condExpIndepSpreadSet.{u} δ ↔
      ∃ (Ω : Type u) (mΩ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (𝒢 ℋ : MeasurableSpace Ω) (_ : 𝒢 ≤ mΩ) (_ : ℋ ≤ mΩ) (A : Set Ω),
        MeasurableSet[mΩ] A ∧ Indep 𝒢 ℋ P ∧
        P.real {ω | δ ≤ |(P[A.indicator (1 : Ω → ℝ) | 𝒢]) ω -
          (P[A.indicator (1 : Ω → ℝ) | ℋ]) ω|} = r :=
  Iff.rfl

end Papers.arxiv_2204_07219

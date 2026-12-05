module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Fominyh, "The Subdifferential
   Descent Method in a Nonsmooth Variational Problem", arXiv:2205.01093,
   https://arxiv.org/abs/2205.01093. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Function Spaces and $L_2$ Dual Pairing on $[0, T]$

Canonical function spaces and Hilbert-space pairings for the nonsmooth variational problem in
A. V. Fominyh, *The Subdifferential Descent Method in a Nonsmooth Variational Problem*
(`arXiv:2205.01093`, Section 2 and Section 3):

1. **Euclidean and state-derivative carriers**: `Eucl n` ($\mathbb{R}^n$) and `StateDeriv n`
   ($\mathbb{R}^{2n} \cong \mathbb{R}^n \times \mathbb{R}^n$), with `pairStateDeriv`, `statePart`,
   and `derivPart`.
2. **Piecewise continuous and bounded functions $P_n[0, T]$**: `IsPiecewiseContinuousOn` and
   `piecewiseContinuousSubmodule`, with `AEStronglyMeasurable`, `MemLp`, and
   `IntervalIntegrable` properties.
3. **Piecewise continuously differentiable trajectories $C_n[0, T]$**: represented via the canonical
   predicate `TauCeti.IsPiecewiseC1On x 0 T`, together with `piecewiseC1Submodule`, the inclusions
   `isPiecewiseContinuousOn_of_isPiecewiseC1On` and
   `isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On`,
   absolute continuity on $[0, T]$, the integral representation
   $x(t) = x(0) + \int_0^t \dot{x}(\tau)\,d\tau$, and the primitive operator `primitiveOf`.
4. **$L_2$ inner product, norm, and Riesz dual representation**: `l2InnerProd`, `l2NormSq`,
   `toLpProd`, and the isometric identification of continuous linear functionals on
   $(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L_2})$ with $L_2^{2n}[0, T]$.

## Main declarations

* `Papers.arxiv_2205_01093.Eucl`, `Papers.arxiv_2205_01093.StateDeriv`,
  `Papers.arxiv_2205_01093.pairStateDeriv`, `Papers.arxiv_2205_01093.statePart`,
  `Papers.arxiv_2205_01093.derivPart`, `Papers.arxiv_2205_01093.intervalMeasure`,
  `Papers.arxiv_2205_01093.L2Space`, `Papers.arxiv_2205_01093.L2Single`.
* `Papers.arxiv_2205_01093.IsPiecewiseContinuousOn`,
  `Papers.arxiv_2205_01093.piecewiseContinuousSubmodule`,
  `Papers.arxiv_2205_01093.isPiecewiseContinuousOn_of_isPiecewiseC1On`,
  `Papers.arxiv_2205_01093.isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On`,
  `Papers.arxiv_2205_01093.piecewiseC1Submodule`, `Papers.arxiv_2205_01093.primitiveOf`,
  `Papers.arxiv_2205_01093.eq_add_intervalIntegral_of_isPiecewiseC1On`,
  `Papers.arxiv_2205_01093.absolutelyContinuousOnInterval_primitiveOf`,
  `Papers.arxiv_2205_01093.isPiecewiseC1On_primitiveOf_of_continuousOn_pieces`.
* `Papers.arxiv_2205_01093.l2InnerProd`, `Papers.arxiv_2205_01093.l2NormSq`,
  `Papers.arxiv_2205_01093.toLpProd`,
  `Papers.arxiv_2205_01093.isPiecewiseContinuousOn_of_parts`,
  `Papers.arxiv_2205_01093.memLp_of_parts`,
  `Papers.arxiv_2205_01093.inner_toLpProd_eq_l2InnerProd`,
  `Papers.arxiv_2205_01093.norm_sq_toLpProd_eq_l2NormSq`,
  `Papers.arxiv_2205_01093.rieszFunctional`,
  `Papers.arxiv_2205_01093.remark_one_riesz_isometry`.

## Source correspondence

* `nonsmooth_variational_problem.tex` (`arXiv:2205.01093`):
  - Section 2 (lines 110–113): `Eucl`, `StateDeriv`, `IsPiecewiseContinuousOn`,
    `TauCeti.IsPiecewiseC1On`.
  - Section 3, eq. `\label{6}` (line 243): `eq_add_intervalIntegral_of_isPiecewiseC1On`,
    `primitiveOf`.
  - Section 3, eq. `\label{07}` & `Remark 1` (lines 267–271): `l2InnerProd`, `l2NormSq`,
    `rieszFunctional`, `remark_one_riesz_isometry`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2205_01093

/-! ### Euclidean carriers and interval $L_2$ spaces -/

/-- The $n$-dimensional Euclidean space $\mathbb{R}^n$. -/
abbrev Eucl (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin n)

/-- The $2n$-dimensional Euclidean state-derivative space $\mathbb{R}^{2n} \cong
\mathbb{R}^n \times \mathbb{R}^n$. -/
abbrev StateDeriv (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n + n))

/-- Pack a state vector $x \in \mathbb{R}^n$ and derivative vector $z \in \mathbb{R}^n$ into
$\mathbb{R}^{2n}$. -/
noncomputable def pairStateDeriv {n : ℕ} (x z : Eucl n) : StateDeriv n :=
  WithLp.toLp 2 (Fin.append (WithLp.ofLp x) (WithLp.ofLp z))

/-- Extract the first $n$ coordinates $x \in \mathbb{R}^n$ from $v \in \mathbb{R}^{2n}$. -/
noncomputable def statePart {n : ℕ} (v : StateDeriv n) : Eucl n :=
  WithLp.toLp 2 (fun i : Fin n ↦ WithLp.ofLp v (Fin.castAdd n i))

/-- Extract the last $n$ coordinates $z \in \mathbb{R}^n$ from $v \in \mathbb{R}^{2n}$. -/
noncomputable def derivPart {n : ℕ} (v : StateDeriv n) : Eucl n :=
  WithLp.toLp 2 (fun i : Fin n ↦ WithLp.ofLp v (Fin.natAdd n i))

/-- First projection of `pairStateDeriv x z` is `x`. -/
@[simp]
lemma statePart_pairStateDeriv {n : ℕ} (x z : Eucl n) :
    statePart (pairStateDeriv x z) = x := by
  ext i
  simp [statePart, pairStateDeriv]

/-- Second projection of `pairStateDeriv x z` is `z`. -/
@[simp]
lemma derivPart_pairStateDeriv {n : ℕ} (x z : Eucl n) :
    derivPart (pairStateDeriv x z) = z := by
  ext i
  dsimp [derivPart, pairStateDeriv]
  rw [Fin.append_right]

/-- Every $v \in \mathbb{R}^{2n}$ decomposes as `pairStateDeriv (statePart v) (derivPart v)`. -/
@[simp]
lemma pairStateDeriv_statePart_derivPart {n : ℕ} (v : StateDeriv n) :
    pairStateDeriv (statePart v) (derivPart v) = v := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pairStateDeriv, statePart]
  · dsimp [pairStateDeriv, derivPart]
    rw [Fin.append_right]

/-- `pairStateDeriv` respects addition. -/
lemma pairStateDeriv_add {n : ℕ} (x₁ z₁ x₂ z₂ : Eucl n) :
    pairStateDeriv (x₁ + x₂) (z₁ + z₂) = pairStateDeriv x₁ z₁ + pairStateDeriv x₂ z₂ := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pairStateDeriv]
  · dsimp [pairStateDeriv]
    rw [Fin.append_right, Fin.append_right, Fin.append_right]
    rfl

/-- `pairStateDeriv` respects scalar multiplication. -/
lemma pairStateDeriv_smul {n : ℕ} (c : ℝ) (x z : Eucl n) :
    pairStateDeriv (c • x) (c • z) = c • pairStateDeriv x z := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pairStateDeriv]
  · dsimp [pairStateDeriv]
    rw [Fin.append_right, Fin.append_right]
    rfl

/-- Euclidean inner product on $\mathbb{R}^{2n}$ splits into the sum of inner products on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
lemma inner_pairStateDeriv {n : ℕ} (x₁ z₁ x₂ z₂ : Eucl n) :
    ⟪pairStateDeriv x₁ z₁, pairStateDeriv x₂ z₂⟫_ℝ = ⟪x₁, x₂⟫_ℝ + ⟪z₁, z₂⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_add,
    pairStateDeriv, Fin.append_left, Fin.append_right]

/-- Squared Euclidean norm on $\mathbb{R}^{2n}$ splits as $\|x\|^2 + \|z\|^2$. -/
lemma norm_sq_pairStateDeriv {n : ℕ} (x z : Eucl n) :
    ‖pairStateDeriv x z‖ ^ 2 = ‖x‖ ^ 2 + ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_pairStateDeriv,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]

/-- `pairStateDeriv` is continuous in both arguments. -/
lemma continuous_pairStateDeriv {n : ℕ} :
    Continuous (fun p : Eucl n × Eucl n ↦ pairStateDeriv p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin (n + n) ↦ ℝ)).comp (continuous_pi fun k ↦ ?_)
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · have h1 : Continuous (fun p : Eucl n × Eucl n ↦ WithLp.ofLp p.1 i) :=
      (continuous_apply i).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_fst)
    simpa [Fin.append_left] using h1
  · have h2 : Continuous (fun p : Eucl n × Eucl n ↦ WithLp.ofLp p.2 j) :=
      (continuous_apply j).comp ((PiLp.continuous_ofLp 2 (fun _ : Fin n ↦ ℝ)).comp continuous_snd)
    convert h2 using 1
    ext p
    exact Fin.append_right p.1.ofLp p.2.ofLp j

/-- Lebesgue measure restricted to the compact time interval $[0, T]$. -/
noncomputable def intervalMeasure (T : ℝ) : Measure ℝ :=
  volume.restrict (Set.Icc 0 T)

/-- Definitional characterization of `intervalMeasure`. -/
lemma intervalMeasure_def (T : ℝ) :
    intervalMeasure T = volume.restrict (Set.Icc 0 T) :=
  rfl

/-- `intervalMeasure T` is a finite measure for every $T \in \mathbb{R}$. -/
lemma isFiniteMeasure_intervalMeasure (T : ℝ) : IsFiniteMeasure (intervalMeasure T) :=
  ⟨by simp [intervalMeasure]⟩

/-- The Hilbert space $L_2^{2n}[0, T] = L_2([0, T], \mathbb{R}^{2n})$. -/
abbrev L2Space (n : ℕ) (T : ℝ) : Type :=
  Lp (StateDeriv n) 2 (intervalMeasure T)

/-- The Hilbert space $L_2^n[0, T] = L_2([0, T], \mathbb{R}^n)$. -/
abbrev L2Single (n : ℕ) (T : ℝ) : Type :=
  Lp (Eucl n) 2 (intervalMeasure T)

/-! ### Piecewise continuous and bounded functions $P_n[0, T]$ -/

/-- A function $z : \mathbb{R} \to E$ is piecewise continuous and bounded on $[0, T]$ if it is
continuous on $[0, T] \setminus S$ for some finite set $S$ and uniformly bounded on $[0, T]$. -/
def IsPiecewiseContinuousOn {E : Type*} [NormedAddCommGroup E] (T : ℝ) (z : ℝ → E) : Prop :=
  (∃ S : Finset ℝ, ContinuousOn z (Set.Icc 0 T \ (S : Set ℝ))) ∧
    ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ‖z t‖ ≤ M

/-- Definitional characterization of `IsPiecewiseContinuousOn`. -/
lemma isPiecewiseContinuousOn_def {E : Type*} [NormedAddCommGroup E] (T : ℝ) (z : ℝ → E) :
    IsPiecewiseContinuousOn T z ↔
      (∃ S : Finset ℝ, ContinuousOn z (Set.Icc 0 T \ (S : Set ℝ))) ∧
        ∃ M : ℝ, ∀ t ∈ Set.Icc 0 T, ‖z t‖ ≤ M :=
  Iff.rfl

/-- Any function continuous on $[0, T]$ is piecewise continuous and bounded on $[0, T]$. -/
lemma IsPiecewiseContinuousOn.of_continuousOn {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {z : ℝ → E} (hz : ContinuousOn z (Set.Icc 0 T)) :
    IsPiecewiseContinuousOn T z := by
  refine ⟨⟨∅, by simpa using hz⟩, ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hz
  exact ⟨M, hM⟩

/-- The zero function is piecewise continuous and bounded on $[0, T]$. -/
lemma isPiecewiseContinuousOn_zero {E : Type*} [NormedAddCommGroup E] (T : ℝ) :
    IsPiecewiseContinuousOn T (0 : ℝ → E) :=
  .of_continuousOn continuousOn_const

/-- Pointwise sum of two piecewise continuous and bounded functions on $[0, T]$ is piecewise
continuous and bounded. -/
lemma IsPiecewiseContinuousOn.add {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {z₁ z₂ : ℝ → E} (hz₁ : IsPiecewiseContinuousOn T z₁)
    (hz₂ : IsPiecewiseContinuousOn T z₂) :
    IsPiecewiseContinuousOn T (z₁ + z₂) := by
  obtain ⟨⟨S₁, hc₁⟩, ⟨M₁, hb₁⟩⟩ := hz₁
  obtain ⟨⟨S₂, hc₂⟩, ⟨M₂, hb₂⟩⟩ := hz₂
  refine ⟨⟨S₁ ∪ S₂, ?_⟩, ⟨M₁ + M₂, fun t ht ↦ ?_⟩⟩
  · have hsub₁ : Set.Icc 0 T \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (S₁ : Set ℝ) := by
      intro t ht
      simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union, not_or] at ht ⊢
      exact ⟨ht.1, ht.2.1⟩
    have hsub₂ : Set.Icc 0 T \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (S₂ : Set ℝ) := by
      intro t ht
      simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union, not_or] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    exact (hc₁.mono hsub₁).add (hc₂.mono hsub₂)
  · exact (norm_add_le (z₁ t) (z₂ t)).trans (add_le_add (hb₁ t ht) (hb₂ t ht))

/-- Scalar multiple of a piecewise continuous and bounded function on $[0, T]$ is piecewise
continuous and bounded. -/
lemma IsPiecewiseContinuousOn.smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (c : ℝ) {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z) :
    IsPiecewiseContinuousOn T (c • z) := by
  obtain ⟨⟨S, hc⟩, ⟨M, hb⟩⟩ := hz
  refine ⟨⟨S, hc.const_smul c⟩, ⟨|c| * M, fun t ht ↦ ?_⟩⟩
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb t ht) (abs_nonneg c)

/-- Negation of a piecewise continuous and bounded function on $[0, T]$. -/
lemma IsPiecewiseContinuousOn.neg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z) :
    IsPiecewiseContinuousOn T (-z) := by
  simpa using hz.smul (-1 : ℝ)

/-- Difference of two piecewise continuous and bounded functions on $[0, T]$. -/
lemma IsPiecewiseContinuousOn.sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} {z₁ z₂ : ℝ → E} (hz₁ : IsPiecewiseContinuousOn T z₁)
    (hz₂ : IsPiecewiseContinuousOn T z₂) :
    IsPiecewiseContinuousOn T (z₁ - z₂) := by
  rw [sub_eq_add_neg]
  exact hz₁.add hz₂.neg

/-- Pairing two piecewise continuous and bounded $\mathbb{R}^n$-valued functions into a
piecewise continuous and bounded $\mathbb{R}^{2n}$-valued function. -/
lemma IsPiecewiseContinuousOn.pair {n : ℕ} {T : ℝ} {x z : ℝ → Eucl n}
    (hx : IsPiecewiseContinuousOn T x) (hz : IsPiecewiseContinuousOn T z) :
    IsPiecewiseContinuousOn T (fun t ↦ pairStateDeriv (x t) (z t)) := by
  obtain ⟨⟨S₁, hc₁⟩, ⟨M₁, hb₁⟩⟩ := hx
  obtain ⟨⟨S₂, hc₂⟩, ⟨M₂, hb₂⟩⟩ := hz
  refine ⟨⟨S₁ ∪ S₂, ?_⟩, ⟨Real.sqrt (M₁ ^ 2 + M₂ ^ 2), fun t ht ↦ ?_⟩⟩
  · have hsub₁ : Set.Icc 0 T \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (S₁ : Set ℝ) := by
      intro t ht
      simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union, not_or] at ht ⊢
      exact ⟨ht.1, ht.2.1⟩
    have hsub₂ : Set.Icc 0 T \ ((S₁ ∪ S₂ : Finset ℝ) : Set ℝ) ⊆ Set.Icc 0 T \ (S₂ : Set ℝ) := by
      intro t ht
      simp only [Finset.coe_union, Set.mem_sdiff, Set.mem_union, not_or] at ht ⊢
      exact ⟨ht.1, ht.2.2⟩
    exact continuous_pairStateDeriv.comp_continuousOn ((hc₁.mono hsub₁).prodMk (hc₂.mono hsub₂))
  · have hM₁ : 0 ≤ M₁ := (norm_nonneg (x t)).trans (hb₁ t ht)
    have hM₂ : 0 ≤ M₂ := (norm_nonneg (z t)).trans (hb₂ t ht)
    rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_pairStateDeriv]
    exact Real.sqrt_le_sqrt (add_le_add
      (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM₁]; exact hb₁ t ht))
      (sq_le_sq.mpr (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM₂]; exact hb₂ t ht)))

/-- Every piecewise continuous function on $[0, T]$ is `AEStronglyMeasurable` with respect to
`intervalMeasure T`. -/
lemma IsPiecewiseContinuousOn.aestronglyMeasurable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {T : ℝ} {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z) :
    AEStronglyMeasurable z (intervalMeasure T) := by
  obtain ⟨⟨S, hc⟩, _⟩ := hz
  have hmeas : MeasurableSet (Set.Icc 0 T \ (S : Set ℝ)) :=
    measurableSet_Icc.diff S.measurableSet
  have hae : (Set.Icc 0 T \ (S : Set ℝ)) =ᵐ[volume] Set.Icc 0 T := by
    rw [ae_eq_set]
    constructor
    · rw [Set.sdiff_eq_empty.mpr Set.sdiff_subset, measure_empty]
    · have hsub : Set.Icc 0 T \ (Set.Icc 0 T \ (S : Set ℝ)) ⊆ (S : Set ℝ) := by
        intro t ht
        by_contra hnot
        exact ht.2 ⟨ht.1, hnot⟩
      exact measure_mono_null hsub (S.countable_toSet.measure_zero volume)
  have h1 : AEStronglyMeasurable z (volume.restrict (Set.Icc 0 T \ (S : Set ℝ))) :=
    hc.aestronglyMeasurable hmeas
  simpa [intervalMeasure, Measure.restrict_congr_set hae] using h1

/-- Every piecewise continuous and bounded function on $[0, T]$ belongs to $L_p([0, T])$ for every
$p \in [1, \infty]$ (and in particular $p = 2$). -/
lemma IsPiecewiseContinuousOn.memLp {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {T : ℝ} {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z)
    (p : ℝ≥0∞) :
    MemLp z p (intervalMeasure T) := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  have hm := hz.aestronglyMeasurable
  obtain ⟨_, ⟨M, hb⟩⟩ := hz
  refine MemLp.of_bound hm M ?_
  rw [intervalMeasure, ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall hb

/-- Every piecewise continuous and bounded function on $[0, T]$ is `IntervalIntegrable` on
$0..T$ whenever $0 \le T$. -/
lemma IsPiecewiseContinuousOn.intervalIntegrable {E : Type*} [NormedAddCommGroup E]
    [SecondCountableTopology E] {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (hz : IsPiecewiseContinuousOn T z) :
    IntervalIntegrable z volume 0 T := by
  have : IsFiniteMeasure (intervalMeasure T) := isFiniteMeasure_intervalMeasure T
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
  exact (hz.memLp 1).integrable le_rfl

/-- The vector space $P_n[0, T]$ of piecewise continuous and bounded $\mathbb{R}^n$-valued
functions on $[0, T]$. -/
def piecewiseContinuousSubmodule (n : ℕ) (T : ℝ) : Submodule ℝ (ℝ → Eucl n) where
  carrier := {z | IsPiecewiseContinuousOn T z}
  zero_mem' := isPiecewiseContinuousOn_zero T
  add_mem' hz₁ hz₂ := hz₁.add hz₂
  smul_mem' c _ hz := hz.smul c

/-! ### Piecewise continuously differentiable trajectories $C_n[0, T]$ -/

/-- Every trajectory in $C_n[0, T]$ (`TauCeti.IsPiecewiseC1On x 0 T`) is piecewise continuous and
bounded ($C_n[0, T] \subseteq P_n[0, T]$). -/
lemma isPiecewiseContinuousOn_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {x : ℝ → E} (hx : TauCeti.IsPiecewiseC1On x 0 T) :
    IsPiecewiseContinuousOn T x :=
  .of_continuousOn (hx.continuousOn.mono Set.Icc_subset_uIcc)

/-- Every trajectory in $C_n[0, T]$ has piecewise continuous and bounded derivative
$\dot{x} \in P_n[0, T]$. -/
lemma isPiecewiseContinuousOn_deriv_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {x : ℝ → E} (hx : TauCeti.IsPiecewiseC1On x 0 T) :
    IsPiecewiseContinuousOn T (deriv x) := by
  refine ⟨?_, ?_⟩
  · rcases le_or_gt T 0 with hT | hT
    · refine ⟨{0}, ?_⟩
      have hemp : Set.Icc 0 T \ ({0} : Finset ℝ) = ∅ := by
        ext t
        simp only [Set.mem_sdiff, Set.mem_Icc, Finset.coe_singleton, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false, not_and, not_not]
        intro ht
        exact le_antisymm (ht.2.trans hT) ht.1
      rw [hemp]
      exact continuousOn_empty _
    · obtain ⟨p, _, hC1⟩ := hx.exists_breakpoints
      refine ⟨p ∪ {0, T}, fun t ht ↦ ?_⟩
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
        Set.mem_Icc, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
      have ht_open : t ∈ Set.Ioo 0 T \ (p : Set ℝ) :=
        ⟨⟨lt_of_le_of_ne ht.1.1 (Ne.symm ht.2.2.1), lt_of_le_of_ne ht.1.2 ht.2.2.2⟩, ht.2.1⟩
      have hopen : IsOpen (Set.Ioo 0 T \ (p : Set ℝ)) := isOpen_Ioo.sdiff p.finite_toSet.isClosed
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hopen t ht_open
      let c : ℝ := t - δ / 2
      let d : ℝ := t + δ / 2
      have hcd_ball : Set.Icc c d ⊆ Metric.ball t δ := fun s hs ↦ by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        dsimp only [c, d] at hs
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsub : Set.Icc c d ⊆ Set.uIcc 0 T := fun s hs ↦
        Set.Icc_subset_uIcc (Set.Ioo_subset_Icc_self (hball (hcd_ball hs)).1)
      have hdisj : Disjoint (p : Set ℝ) (Set.Ioo c d) :=
        Set.disjoint_left.mpr fun s hs₁ hs₂ ↦
          (hball (hcd_ball (Set.Ioo_subset_Icc_self hs₂))).2 hs₁
      have hc1 : ContDiffAt ℝ 1 x t :=
        (hC1 c d hsub hdisj).contDiffAt (Icc_mem_nhds (by dsimp [c]; linarith)
          (by dsimp [d]; linarith))
      have hfderiv_cont : ContinuousAt (fderiv ℝ x) t := hc1.continuousAt_fderiv one_ne_zero
      have hderiv_eq : deriv x = fun s ↦ fderiv ℝ x s 1 := by
        ext s
        rfl
      rw [hderiv_eq]
      exact (((ContinuousLinearMap.apply ℝ E 1).continuous.continuousAt).comp
        hfderiv_cont).continuousWithinAt
  · obtain ⟨M, hM⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_image_deriv
    exact ⟨M, fun t ht ↦ hM (deriv x t) ⟨t, Set.Icc_subset_uIcc ht, rfl⟩⟩

/-- The zero trajectory belongs to $C_n[0, T]$. -/
lemma isPiecewiseC1On_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) :
    TauCeti.IsPiecewiseC1On (0 : ℝ → E) 0 T :=
  TauCeti.IsPiecewiseC1On.of_contDiffOn contDiffOn_const

/-- The vector space $C_n[0, T]$ of continuous piecewise-$C^1$ trajectories on $[0, T]$. -/
def piecewiseC1Submodule (n : ℕ) (T : ℝ) : Submodule ℝ (ℝ → Eucl n) where
  carrier := {x | TauCeti.IsPiecewiseC1On x 0 T}
  zero_mem' := isPiecewiseC1On_zero T
  add_mem' hx₁ hx₂ := hx₁.add hx₂
  smul_mem' c _ hx := hx.const_smul c

/-- Every trajectory in $C_n[0, T]$ is absolutely continuous on $[0, T]$. -/
lemma absolutelyContinuousOnInterval_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {T : ℝ} {x : ℝ → E}
    (hx : TauCeti.IsPiecewiseC1On x 0 T) :
    AbsolutelyContinuousOnInterval x 0 T := by
  obtain ⟨P, hP_cnt, hP_diff⟩ := hx.exists_countable_differentiableAt
  exact hx.continuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable hP_cnt
    (fun t ht ↦ (hP_diff t ht).hasDerivAt) hx.intervalIntegrable_deriv

/-- Fundamental theorem of calculus (eq. `\label{6}`): every trajectory $x \in C_n[0, T]$
satisfies $x(t) = x(0) + \int_0^t \dot{x}(\tau)\,d\tau$ for every $t \in [0, T]$. -/
lemma eq_add_intervalIntegral_of_isPiecewiseC1On {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {T : ℝ} (hT : 0 ≤ T) {x : ℝ → E}
    (hx : TauCeti.IsPiecewiseC1On x 0 T) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    x t = x 0 + ∫ τ in (0 : ℝ)..t, deriv x τ := by
  have hac : AbsolutelyContinuousOnInterval x 0 t :=
    (absolutelyContinuousOnInterval_of_isPiecewiseC1On hx).mono
      (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht))
  have hftc := hac.integral_deriv_eq_sub_of_finiteDimensional
  rw [add_comm]
  exact eq_add_of_sub_eq hftc.symm

/-- The indefinite integral operator $t \mapsto x_0 + \int_0^t z(\tau)\,d\tau$ reconstructing
a trajectory from its initial condition $x_0$ and derivative $z$. -/
noncomputable def primitiveOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) (x₀ : E) (t : ℝ) : E :=
  x₀ + ∫ τ in (0 : ℝ)..t, z τ

/-- Definitional unfolding of `primitiveOf`. -/
lemma primitiveOf_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) (x₀ : E) (t : ℝ) :
    primitiveOf z x₀ t = x₀ + ∫ τ in (0 : ℝ)..t, z τ :=
  rfl

/-- `primitiveOf z x₀ 0 = x₀`. -/
@[simp]
lemma primitiveOf_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z : ℝ → E) (x₀ : E) :
    primitiveOf z x₀ 0 = x₀ := by
  simp [primitiveOf]

/-- For every $z \in P_n[0, T]$ and $x_0$, the primitive `primitiveOf z x₀` is continuous on
$[0, T]$ (`0 ≤ T`). -/
lemma continuousOn_primitiveOf {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (hz : IsPiecewiseContinuousOn T z) (x₀ : E) :
    ContinuousOn (primitiveOf z x₀) (Set.Icc 0 T) := by
  have hcont_int : ContinuousOn (fun t ↦ ∫ τ in (0 : ℝ)..t, z τ) (Set.Icc 0 T) :=
    (intervalIntegral.continuousOn_primitive_interval' (hz.intervalIntegrable hT)
      left_mem_uIcc).mono (by rw [Set.uIcc_of_le hT])
  exact continuousOn_const.add hcont_int

/-- For every $z \in P_n[0, T]$ with discontinuity set $S$ and $0 \le T$, the primitive
`primitiveOf z x₀` has derivative $z(t)$ at every $t \in [0, T] \setminus (S \cup \{0, T\})$. -/
lemma hasDerivAt_primitiveOf_off_finset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [SecondCountableTopology E] {T : ℝ} (hT : 0 ≤ T) {z : ℝ → E}
    (hz : IsPiecewiseContinuousOn T z) (x₀ : E) {S : Finset ℝ}
    (hc : ContinuousOn z (Set.Icc 0 T \ (S : Set ℝ))) :
    ∀ t ∈ Set.Icc 0 T \ ((S ∪ {0, T} : Finset ℝ) : Set ℝ),
      HasDerivAt (primitiveOf z x₀) (z t) t := by
  intro t ht
  have hint : IntervalIntegrable z volume 0 T := hz.intervalIntegrable hT
  simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff,
    Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
  have ht_open : t ∈ Set.Ioo 0 T :=
    ⟨lt_of_le_of_ne ht.1.1 (Ne.symm ht.2.2.1), lt_of_le_of_ne ht.1.2 ht.2.2.2⟩
  have hnhds : Set.Ioo 0 T \ (S : Set ℝ) ∈ 𝓝 t :=
    (isOpen_Ioo.sdiff S.finite_toSet.isClosed).mem_nhds ⟨ht_open, ht.2.1⟩
  have hc_open : ContinuousOn z (Set.Ioo 0 T \ (S : Set ℝ)) :=
    hc.mono (Set.sdiff_subset_sdiff_left Ioo_subset_Icc_self)
  have hcontAt : ContinuousAt z t := hc_open.continuousAt hnhds
  have hint_t : IntervalIntegrable z volume 0 t :=
    hint.mono_set (Set.uIcc_subset_uIcc_left (by rw [Set.uIcc_of_le hT]; exact ht.1))
  have hderiv := intervalIntegral.integral_hasDerivAt_right hint_t
    (hc_open.stronglyMeasurableAtFilter (isOpen_Ioo.sdiff S.finite_toSet.isClosed) t
      ⟨ht_open, ht.2.1⟩) hcontAt.tendsto
  exact hderiv.const_add x₀

/-- For every $z \in P_n[0, T]$ and $0 \le T$, `primitiveOf z x₀` is absolutely continuous on
$[0, T]$. -/
lemma absolutelyContinuousOnInterval_primitiveOf {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z) (x₀ : E) :
    AbsolutelyContinuousOnInterval (primitiveOf z x₀) 0 T := by
  have hcont_p : ContinuousOn (primitiveOf z x₀) (Set.uIcc 0 T) := by
    rw [Set.uIcc_of_le hT]
    exact continuousOn_primitiveOf hT hz x₀
  have hint_z : IntervalIntegrable z volume 0 T := hz.intervalIntegrable hT
  have hz' := hz
  obtain ⟨⟨S, hc⟩, _⟩ := hz'
  refine hcont_p.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
    (S ∪ {0, T}).countable_toSet ?_ hint_z
  intro t ht
  rw [min_eq_left hT, max_eq_right hT] at ht
  exact hasDerivAt_primitiveOf_off_finset hT hz x₀ hc t ⟨Ioo_subset_Icc_self ht.1, ht.2⟩

/-- Whenever $z \in P_n[0, T]$ admits continuous extensions to the closed pieces between a
finite breakpoint set $p \subset (0, T)$, the primitive `primitiveOf z x₀` belongs to
$C_n[0, T]$ (`TauCeti.IsPiecewiseC1On`). -/
lemma isPiecewiseC1On_primitiveOf_of_continuousOn_pieces {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [SecondCountableTopology E] {T : ℝ} (hT : 0 ≤ T)
    {z : ℝ → E} (hz : IsPiecewiseContinuousOn T z) (x₀ : E) (p : Finset ℝ)
    (hp : ↑p ⊆ Set.Ioo (min 0 T) (max 0 T))
    (hpieces : ∀ c d : ℝ, Set.Icc c d ⊆ Set.Icc 0 T → Disjoint (p : Set ℝ) (Set.Ioo c d) →
      ∃ g : ℝ → E, ContinuousOn g (Set.Icc c d) ∧ Set.EqOn z g (Set.Ioo c d)) :
    TauCeti.IsPiecewiseC1On (primitiveOf z x₀) 0 T := by
  refine TauCeti.IsPiecewiseC1On.of_breakpoints ?_ p hp fun c d hcd hdisj ↦ ?_
  · rw [Set.uIcc_of_le hT]
    exact continuousOn_primitiveOf hT hz x₀
  · rcases lt_trichotomy c d with hlt | rfl | hlt
    · rw [Set.uIcc_of_le hT] at hcd
      obtain ⟨g, hg_cont, hg_eq⟩ := hpieces c d hcd hdisj
      have hhint : IntervalIntegrable z volume 0 T := hz.intervalIntegrable hT
      have hcont_prim : ContinuousOn (primitiveOf z x₀) (Set.Icc c d) :=
        (continuousOn_primitiveOf hT hz x₀).mono hcd
      refine TauCeti.contDiffOn_Icc_of_continuous_jet (n := 1)
        (J := fun k ↦ if k = 0 then primitiveOf z x₀ else g) ?_ ?_ ?_
      · intro t _
        rfl
      · intro j hj
        have hj01 : j = 0 ∨ j = 1 := by omega
        rcases hj01 with rfl | rfl
        · simpa using hcont_prim
        · simpa using hg_cont
      · intro j hj t ht
        have hj0 : j = 0 := by omega
        subst hj0
        have hnhds : Set.Ioo c d ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
        have hg_contAt : ContinuousAt g t :=
          hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2)
        have hcontAt : ContinuousAt z t :=
          hg_contAt.congr (Filter.eventuallyEq_of_mem hnhds fun s hs ↦ (hg_eq hs).symm)
        have hint_t : IntervalIntegrable z volume 0 t :=
          hhint.mono_set (Set.uIcc_subset_uIcc_left
            (by rw [Set.uIcc_of_le hT]; exact hcd (Set.Ioo_subset_Icc_self ht)))
        have hsm : StronglyMeasurableAtFilter z (𝓝 t) volume :=
          (hg_cont.mono Set.Ioo_subset_Icc_self |>.congr fun s hs ↦ hg_eq hs)
            |>.stronglyMeasurableAtFilter isOpen_Ioo t ht
        have hderiv := intervalIntegral.integral_hasDerivAt_right hint_t hsm hcontAt.tendsto
        change HasDerivAt (fun s ↦ if (0 : ℕ) = 0 then primitiveOf z x₀ s else g s)
          (if (1 : ℕ) = 0 then primitiveOf z x₀ t else g t) t
        simp only [↓reduceIte]
        rw [← hg_eq ht]
        exact hderiv.const_add x₀
    · rw [Set.Icc_self]
      intro t ht
      rw [Set.mem_singleton_iff] at ht
      subst ht
      exact contDiffWithinAt_singleton
    · rw [Set.Icc_eq_empty (not_le.mpr hlt)]
      exact fun _ hx ↦ False.elim hx

/-! ### $L_2$ inner product, norm, and Riesz representation on $X = C_n[0, T] \times P_n[0, T]$ -/

/-- The $L_2^{2n}[0, T]$ inner product $\langle u, v \rangle_{L_2} = \int_0^T \langle u(t), v(t)
\rangle\,dt$. -/
noncomputable def l2InnerProd {n : ℕ} (T : ℝ) (u v : ℝ → StateDeriv n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ

/-- Definitional characterization of `l2InnerProd`. -/
lemma l2InnerProd_def {n : ℕ} (T : ℝ) (u v : ℝ → StateDeriv n) :
    l2InnerProd T u v = ∫ t in (0 : ℝ)..T, ⟪u t, v t⟫_ℝ :=
  rfl

/-- The squared $L_2^{2n}[0, T]$ norm $\|u\|_{L_2}^2 = \int_0^T \|u(t)\|^2\,dt$. -/
noncomputable def l2NormSq {n : ℕ} (T : ℝ) (u : ℝ → StateDeriv n) : ℝ :=
  ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2

/-- Definitional characterization of `l2NormSq`. -/
lemma l2NormSq_def {n : ℕ} (T : ℝ) (u : ℝ → StateDeriv n) :
    l2NormSq T u = ∫ t in (0 : ℝ)..T, ‖u t‖ ^ 2 :=
  rfl

/-- Embed a function $u \in L_2([0, T], \mathbb{R}^{2n})$ into `L2Space n T`. -/
noncomputable def toLpProd {n : ℕ} {T : ℝ} {u : ℝ → StateDeriv n}
    (hu : MemLp u 2 (intervalMeasure T)) : L2Space n T :=
  hu.toLp u

/-- Definitional characterization of `toLpProd`. -/
lemma toLpProd_def {n : ℕ} {T : ℝ} {u : ℝ → StateDeriv n}
    (hu : MemLp u 2 (intervalMeasure T)) :
    toLpProd hu = hu.toLp u :=
  rfl

/-- The Hilbert-space inner product in `L2Space n T` agrees with `l2InnerProd T` for $0 \le T$. -/
lemma inner_toLpProd_eq_l2InnerProd {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {u v : ℝ → StateDeriv n}
    (hu : MemLp u 2 (intervalMeasure T)) (hv : MemLp v 2 (intervalMeasure T)) :
    ⟪toLpProd hu, toLpProd hv⟫_ℝ = l2InnerProd T u v := by
  dsimp only [toLpProd]
  rw [L2.inner_def]
  change ∫ a in Set.Icc 0 T, ⟪(MemLp.toLp u hu) a, (MemLp.toLp v hv) a⟫_ℝ = l2InnerProd T u v
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT]
  refine intervalIntegral.integral_congr_ae ?_
  have hae_u : (MemLp.toLp u hu : ℝ → StateDeriv n) =ᵐ[volume.restrict (Set.Icc 0 T)] u :=
    hu.coeFn_toLp
  have hae_v : (MemLp.toLp v hv : ℝ → StateDeriv n) =ᵐ[volume.restrict (Set.Icc 0 T)] v :=
    hv.coeFn_toLp
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc] at hae_u hae_v
  filter_upwards [hae_u, hae_v] with t htu htv ht
  rw [Set.uIoc_of_le hT] at ht
  have ht' : t ∈ Set.Icc 0 T := Ioc_subset_Icc_self ht
  rw [htu ht', htv ht']

/-- The squared Hilbert-space norm in `L2Space n T` agrees with `l2NormSq T` for $0 \le T$. -/
lemma norm_sq_toLpProd_eq_l2NormSq {n : ℕ} {T : ℝ} (hT : 0 ≤ T) {u : ℝ → StateDeriv n}
    (hu : MemLp u 2 (intervalMeasure T)) :
    ‖toLpProd hu‖ ^ 2 = l2NormSq T u := by
  rw [← real_inner_self_eq_norm_sq, inner_toLpProd_eq_l2InnerProd hT hu hu, l2InnerProd, l2NormSq]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  exact real_inner_self_eq_norm_sq (u t)

/-- The continuous linear functional on `L2Space n T` induced by $v \in L_2^{2n}[0, T]$ via the
Riesz representation theorem (`Remark 1`, eq. `\label{07}`). -/
noncomputable def rieszFunctional {n : ℕ} {T : ℝ} (v : L2Space n T) :
    StrongDual ℝ (L2Space n T) :=
  InnerProductSpace.toDual ℝ (L2Space n T) v

/-- Definitional characterization of `rieszFunctional`. -/
lemma rieszFunctional_def {n : ℕ} {T : ℝ} (v : L2Space n T) :
    rieszFunctional v = InnerProductSpace.toDual ℝ (L2Space n T) v :=
  rfl

/-- Evaluating `rieszFunctional v` at `toLpProd hg` yields `∫ t in 0..T, ⟪v t, g t⟫`
(`Remark 1`). -/
lemma rieszFunctional_toLpProd_eq {n : ℕ} {T : ℝ} (hT : 0 ≤ T) (v : L2Space n T)
    {g : ℝ → StateDeriv n} (hg : MemLp g 2 (intervalMeasure T)) :
    rieszFunctional v (toLpProd hg) = l2InnerProd T v g := by
  rw [rieszFunctional, InnerProductSpace.toDual_apply_apply]
  have hv : MemLp (v : ℝ → StateDeriv n) 2 (intervalMeasure T) := Lp.memLp v
  have hto : toLpProd hv = v := Lp.toLp_coeFn v hv
  calc
    ⟪v, toLpProd hg⟫_ℝ = ⟪toLpProd hv, toLpProd hg⟫_ℝ := by rw [hto]
    _ = l2InnerProd T v g := inner_toLpProd_eq_l2InnerProd hT hv hg

/-- `Remark 1`: the Riesz map $v \mapsto (g \mapsto \langle v, \mathrm{toLpProd}(g) \rangle_{L_2})$
is a linear isometric equivalence between $L_2^{2n}[0, T]$ and its continuous dual, identifying
$(C_n[0, T] \times P_n[0, T], \|\cdot\|_{L_2})^*$ with $L_2^{2n}[0, T]$. -/
theorem remark_one_riesz_isometry (n : ℕ) (T : ℝ) :
    ∀ v : L2Space n T, ‖rieszFunctional v‖ = ‖v‖ :=
  fun v ↦ (InnerProductSpace.toDual ℝ (L2Space n T)).norm_map v

/-- Any function $g : \mathbb{R} \to \mathbb{R}^{2n}$ whose state part lies in $C_n[0, T]$ and
whose derivative part lies in $P_n[0, T]$ belongs to $P_{2n}[0, T]$. -/
lemma isPiecewiseContinuousOn_of_parts {n : ℕ} {T : ℝ} {g : ℝ → StateDeriv n}
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    IsPiecewiseContinuousOn T g := by
  have hg_eq : g = fun t ↦ pairStateDeriv (statePart (g t)) (derivPart (g t)) :=
    funext fun t ↦ (pairStateDeriv_statePart_derivPart (g t)).symm
  rw [hg_eq]
  exact (isPiecewiseContinuousOn_of_isPiecewiseC1On hgx).pair hgz

/-- Any function $g : \mathbb{R} \to \mathbb{R}^{2n}$ with state part in $C_n[0, T]$ and
derivative part in $P_n[0, T]$ belongs to $L_2^{2n}[0, T]$. -/
lemma memLp_of_parts {n : ℕ} {T : ℝ} {g : ℝ → StateDeriv n}
    (hgx : TauCeti.IsPiecewiseC1On (fun t ↦ statePart (g t)) 0 T)
    (hgz : IsPiecewiseContinuousOn T (fun t ↦ derivPart (g t))) :
    MemLp g 2 (intervalMeasure T) :=
  (isPiecewiseContinuousOn_of_parts hgx hgz).memLp 2

end Papers.arxiv_2205_01093

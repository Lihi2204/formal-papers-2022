module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. A. Konidas, "Double algebraic genericity
   of universal harmonic functions on trees", arXiv:2201.00268,
   https://arxiv.org/abs/2201.00268. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2201_00268.BoundedMetric
public import Papers.arxiv_2201_00268.BoundaryMeasure
public import PaperLib.Combinatorics.Additive.ProgressionDensity
public import Mathlib.Basic.Denumerable

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundary Convergence Space $L^0(\partial T, E)$ and Harmonic Space $H(T, E)$

This module develops the topological vector space structure of $L^0(\partial T, E)$, the metric
and linear structure of the space $H(T, E)$ of generalized harmonic functions on a locally finite
rooted tree $(T, x_0)$, the level-evaluation operators $\omega_n(f)$, the father-extension
truncation operator, and the universality classes $U(T, E)$, $U_{FM}(T, E)$, and $X(T, E)$:

1. **Structure of $L^0(\partial T, E)$**: `L0Boundary` (abbreviation for
   `L0Prob (CompletedBoundary ...) E (boundaryProb ...)`), absence of isolated points for
   metrizable complex topological vector spaces with `Nontrivial E`, vector space instances and
   `isVectorSpace_L0Boundary`, continuity of addition under translation invariance, continuity of
   scalar multiplication in the normed case, and countable dense level-constant sequences
   `exists_dense_seq_L0Boundary`.
2. **Vertex enumeration, product metric, and generalized harmonic functions**: infinitude
   `infinite_of_two_le_children` and enumeration `vertexEnum : ℕ ≃ V` under uniform branching
   $\lvert S(x) \rvert \ge 2$, the product metric `vertexProdMetricSpaceScoped` on `V → E`,
   separability `separableSpace_fun_vertex`, generalized harmonic functions `IsHarmonic` and
   `harmonicSubmodule` ($H(T, E)$) with coordinate characterization `isHarmonic_piNat_iff`, and
   absence of isolated points `not_isolatedPt_harmonicSubmodule`.
3. **Level evaluation and father-extension truncation**: `levelEvalFun`, `levelEval`
   ($\omega_n(f)$), $\mathbb{C}$-linearity (`levelEvalLinear`), continuity (`continuous_levelEval`),
   countable-product compatibility (`piNatHomeomorph_levelEval`), and father-extension truncation
   `truncateHarmonic` with preservation of harmonicity (`isHarmonic_truncateHarmonic`) and
   eventual constancy of level evaluations (`levelEval_truncateHarmonic_of_le`).
4. **Universality classes and disjointness**: `IsUniversal` ($U(T, E)$),
   `IsFrequentlyUniversal` ($U_{FM}(T, E)$), `IsUpperDensityOne` ($X(T, E)$), density-shift
   identities, inclusions into $U(T, E)$, the non-dense open lower-density-zero characterization
   `isUpperDensityOne_iff_forall_not_dense_isOpen`, and disjointness
   `disjoint_isFrequentlyUniversal_isUpperDensityOne` of $U_{FM}(T, E)$ and $X(T, E)$.

## Main declarations

- `L0Boundary`, `exists_ne_dist_lt_L0Boundary`, `not_isolatedPt_L0Boundary`,
  `instAddCommGroupL0Boundary`, `instModuleL0Boundary`, `isVectorSpace_L0Boundary`,
  `continuousAdd_L0Boundary_of_translationInvariant`, `continuousSMul_L0Boundary_of_normed`,
  `exists_dense_seq_L0Boundary`.
- `infinite_of_two_le_children`, `vertexEnum`, `vertexProdMetricSpaceScoped`,
  `vertexProdMetricSpaceScoped_dist_eq`, `separableSpace_fun_vertex`, `IsHarmonic`,
  `isHarmonic_def`, `isHarmonic_zero`, `isHarmonic_add`, `isHarmonic_sub`, `isHarmonic_smul`,
  `isHarmonic_const`, `isHarmonic_piNat_iff`, `harmonicSubmodule`, `mem_harmonicSubmodule_iff`,
  `harmonicSubmoduleMetricSpace`, `separableSpace_harmonicSubmodule`,
  `not_isolatedPt_harmonicSubmodule`, `exists_ne_dist_lt_harmonicSubmodule`.
- `levelEvalFun`, `levelEvalFun_def`, `isLevelConstant_levelEvalFun`, `levelEval`, `levelEval_def`,
  `levelEval_zero`, `levelEval_add`, `levelEval_sub`, `levelEval_smul`, `levelEvalLinear`,
  `levelEvalLinear_apply`, `continuous_levelEval`, `piNatHomeomorph_levelEval`,
  `truncateHarmonic`, `truncateHarmonic_def`, `truncateHarmonic_eq_of_dist_le`,
  `truncateHarmonic_child_of_le_dist`, `isHarmonic_truncateHarmonic`,
  `levelEval_truncateHarmonic_of_le`.
- `IsUniversal`, `isUniversal_def`, `IsFrequentlyUniversal`, `isFrequentlyUniversal_def`,
  `IsUpperDensityOne`, `isUpperDensityOne_def`, `lowerAsymptoticDensity_pos_levelEval_eq`,
  `upperNaturalDensity_pos_levelEval_eq`, `IsFrequentlyUniversal.isUniversal`,
  `IsUpperDensityOne.isUniversal`, `isUpperDensityOne_iff_forall_not_dense_isOpen`,
  `disjoint_isFrequentlyUniversal_isUpperDensityOne`.

## Source correspondence

Corresponds to `article.tex`:
- Section 1 & Section 2: `L0Boundary` structure, `vertexEnum`,
  `vertexProdMetricSpaceScoped`, `IsHarmonic`, `harmonicSubmodule`, `levelEval`, `IsUniversal`,
  `IsFrequentlyUniversal`, `IsUpperDensityOne`, and
  (`isUpperDensityOne_iff_forall_not_dense_isOpen`,
  `disjoint_isFrequentlyUniversal_isUpperDensityOne`).
- Section 3: father-extension truncation `truncateHarmonic`,
  `isHarmonic_truncateHarmonic`, and `levelEval_truncateHarmonic_of_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset Function MeasureTheory ProbabilityTheory Set Topology TopologicalSpace
open scoped ENNReal NNReal symmDiff

namespace Papers.arxiv_2201_00268

/-! ### 1. Structure of $L^0(\partial T, E)$ -/

section L0BoundaryStructure

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)

/-- The space $L^0(\partial T, E)$ of almost-everywhere equivalence classes of measurable
functions from the completed boundary of $(T, x_0)$ to $E$, endowed with the convergence-in-measure
metric `probDist`. -/
abbrev L0Boundary (E : Type*) [TopologicalSpace E] :=
  L0Prob (CompletedBoundary T hT x₀ q hq_pos hq_sum) E (boundaryProb T hT x₀ q hq_pos hq_sum)

/-- In $L^0(\partial T, E)$ for a nontrivial metrizable complex topological vector space $E$,
every element has arbitrarily close distinct elements. -/
theorem exists_ne_dist_lt_L0Boundary {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] [Nontrivial E]
    (ψ : L0Boundary T hT x₀ q hq_pos hq_sum E) (ε : ℝ) (hε : 0 < ε) :
    ∃ φ ≠ ψ, dist φ ψ < ε := by
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let c : ℕ → L0Boundary T hT x₀ q hq_pos hq_sum E :=
    fun k ↦ (((k + 1 : ℕ) : ℂ)⁻¹ • L0Prob.const v)
  have hne : ∀ k : ℕ, ψ + c k ≠ ψ := by
    intro k hadd
    have hc0 : c k = 0 := by
      have := congrArg (fun x ↦ x - ψ) hadd
      simpa [add_sub_cancel_left] using this
    have hmk : (L0Prob.mk (fun _ : CompletedBoundary T hT x₀ q hq_pos hq_sum ↦
        ((k + 1 : ℕ) : ℂ)⁻¹ • v) aestronglyMeasurable_const :
        L0Boundary T hT x₀ q hq_pos hq_sum E) =
        L0Prob.mk (0 : CompletedBoundary T hT x₀ q hq_pos hq_sum → E)
          aestronglyMeasurable_const :=
      ((L0Prob.smul_mk (((k + 1 : ℕ) : ℂ)⁻¹)
        (fun _ : CompletedBoundary T hT x₀ q hq_pos hq_sum ↦ v)
        aestronglyMeasurable_const).symm.trans hc0).trans L0Prob.mk_zero
    obtain ⟨e, he⟩ := (L0Prob.mk_eq_mk.mp hmk).exists
    have hk_ne : (((k + 1 : ℕ) : ℂ)⁻¹) ≠ 0 :=
      inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
    exact smul_ne_zero hk_ne hv he
  have hlim : Tendsto (fun k : ℕ ↦ dist (ψ + c k) ψ) atTop (𝓝 0) := by
    have h_eq : (fun k : ℕ ↦ dist (ψ + c k) ψ) =
        fun k : ℕ ↦ ∫ e, boundedDist (ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v) (ψ e) ∂μ := by
      ext k
      rw [L0Prob.dist_eq]
      have hae : (⇑(ψ + c k) : CompletedBoundary T hT x₀ q hq_pos hq_sum → E) =ᵐ[μ]
          fun e ↦ ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v := by
        filter_upwards [L0Prob.coeFn_add ψ (c k), L0Prob.coeFn_smul (((k + 1 : ℕ) : ℂ)⁻¹)
          (L0Prob.const (α := CompletedBoundary T hT x₀ q hq_pos hq_sum) (μ := μ) v),
          L0Prob.coeFn_const (α := CompletedBoundary T hT x₀ q hq_pos hq_sum) (μ := μ) v]
          with e h1 h2 h3
        rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3]
        rfl
      exact probDist_congr_ae hae EventuallyEq.rfl
    rw [h_eq]
    have hdom : Tendsto
        (fun k : ℕ ↦ ∫ e, boundedDist (ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v) (ψ e) ∂μ)
        atTop (𝓝 (∫ _, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun k ↦ ?_) (integrable_const 1)
        (fun k ↦ Eventually.of_forall fun e ↦ ?_)
        (Eventually.of_forall fun e ↦ ?_)
      · simp only [boundedDist_def]
        have hf1 : AEStronglyMeasurable (fun e ↦ ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v) μ :=
          ψ.aestronglyMeasurable.add aestronglyMeasurable_const
        have hf2 : AEStronglyMeasurable (fun e ↦ ψ e) μ := ψ.aestronglyMeasurable
        exact ((hf1.dist hf2).aemeasurable.div
          (aemeasurable_const.add (hf1.dist hf2).aemeasurable)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (boundedDist_nonneg _ _)]
        exact boundedDist_le_one _ _
      · have hinv : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
          rw [tendsto_iff_norm_sub_tendsto_zero]
          simp only [sub_zero, norm_inv, Complex.norm_natCast]
          exact tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
        have hsmul : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ)⁻¹ • v) atTop
            (𝓝 ((0 : ℂ) • v)) :=
          hinv.smul_const v
        rw [zero_smul] at hsmul
        have hadd : Tendsto (fun k : ℕ ↦ ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v) atTop
            (𝓝 (ψ e + 0)) :=
          tendsto_const_nhds.add hsmul
        rw [add_zero] at hadd
        have hdist : Tendsto (fun k : ℕ ↦ dist (ψ e + ((k + 1 : ℕ) : ℂ)⁻¹ • v) (ψ e))
            atTop (𝓝 0) :=
          tendsto_iff_dist_tendsto_zero.mp hadd
        exact squeeze_zero (fun k ↦ boundedDist_nonneg _ _)
          (fun k ↦ boundedDist_le_dist _ _) hdist
    simpa using hdom
  obtain ⟨k, hk⟩ := (Metric.tendsto_nhds.mp hlim ε hε).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hk
  exact ⟨ψ + c k, hne k, hk⟩

/-- No point of $L^0(\partial T, E)$ is isolated (`ClusterPt ψ (𝓟 {ψ}ᶜ)`, equivalently
`(𝓝[≠] ψ).NeBot`) when $E$ is a nontrivial metrizable complex topological vector space. -/
theorem not_isolatedPt_L0Boundary {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] [Nontrivial E]
    (ψ : L0Boundary T hT x₀ q hq_pos hq_sum E) :
    ClusterPt ψ (𝓟 {ψ}ᶜ) := by
  rw [clusterPt_principal_iff]
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨φ, hne, hdist⟩ := exists_ne_dist_lt_L0Boundary T hT x₀ q hq_pos hq_sum ψ ε hε
  exact ⟨φ, hball (Metric.mem_ball.mpr hdist), hne⟩

/-- Additive commutative group structure on `L0Boundary` inherited from `L0Prob`. -/
noncomputable instance (priority := 60) instAddCommGroupL0Boundary {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] :
    AddCommGroup (L0Boundary T hT x₀ q hq_pos hq_sum E) :=
  instAddCommGroupOfComplexModule

/-- Complex vector space structure on `L0Boundary` inherited from `L0Prob`. -/
noncomputable instance (priority := 60) instModuleL0Boundary {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] :
    Module ℂ (L0Boundary T hT x₀ q hq_pos hq_sum E) :=
  L0Prob.instModule

/-- Confirmation that $L^0(\partial T, E)$ forms a complex vector space under pointwise addition
and scalar multiplication. -/
theorem isVectorSpace_L0Boundary {E : Type*} [TopologicalSpace E] [AddCommGroup E] [Module ℂ E]
    [ContinuousAdd E] [ContinuousSMul ℂ E] :
    Nonempty (AddCommGroup (L0Boundary T hT x₀ q hq_pos hq_sum E)) ∧
      Nonempty (Module ℂ (L0Boundary T hT x₀ q hq_pos hq_sum E)) :=
  ⟨⟨inferInstance⟩, ⟨inferInstance⟩⟩

/-- Addition on $L^0(\partial T, E)$ is continuous when the metric on $E$ is right-translation
invariant. -/
theorem continuousAdd_L0Boundary_of_translationInvariant {E : Type*} [MetricSpace E]
    [AddCommGroup E] [ContinuousAdd E] [IsTranslationInvariantDist E] :
    ContinuousAdd (L0Boundary T hT x₀ q hq_pos hq_sum E) :=
  continuousAdd_L0Prob_of_translationInvariant

/-- Scalar multiplication on $L^0(\partial T, E)$ is continuous when $E$ is a complex normed
space. -/
theorem continuousSMul_L0Boundary_of_normed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ContinuousSMul ℂ (L0Boundary T hT x₀ q hq_pos hq_sum E) :=
  continuousSMul_L0Prob_of_normed

/-- Existence of a countable dense sequence in $L^0(\partial T, E)$ consisting of level-constant
functions when $E$ is a separable metric space with `Zero E`. -/
theorem exists_dense_seq_L0Boundary {E : Type*} [MetricSpace E] [Zero E] [SeparableSpace E] :
    ∃ (K : ℕ → ℕ) (h : ℕ → CompletedBoundary T hT x₀ q hq_pos hq_sum → E)
      (hK : ∀ m, IsLevelConstant T hT x₀ q hq_pos hq_sum (K m) (h m)),
      DenseRange (fun m ↦ (L0Prob.mk (h m) (hK m).aestronglyMeasurable :
        L0Boundary T hT x₀ q hq_pos hq_sum E)) := by
  obtain ⟨K, h, hK, happrox⟩ :=
    exists_countable_dense_levelConstant T hT x₀ q hq_pos hq_sum E
  refine ⟨K, h, hK, Metric.denseRange_iff.mpr fun ψ ε hε ↦ ?_⟩
  obtain ⟨m, hm⟩ := happrox (ψ : CompletedBoundary T hT x₀ q hq_pos hq_sum → E)
    ψ.aestronglyMeasurable hε
  refine ⟨m, ?_⟩
  rw [dist_comm, L0Prob.dist_eq, probDist_congr_ae
    (L0Prob.coeFn_mk (h m) (hK m).aestronglyMeasurable) EventuallyEq.rfl]
  simpa only [probDist_def, boundedDist_def, dist_comm] using hm

end L0BoundaryStructure

/-! ### 2. Vertex Enumeration, Product Metric $\rho$, and Generalized Harmonic Functions -/

section HarmonicFunctions

/-- A locally finite rooted tree in which every vertex has at least two children has infinitely
many vertices. -/
theorem infinite_of_two_le_children {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card) :
    Infinite V := by
  have hcard₀ : 1 < (hT.childrenFinset x₀ x₀).card := by have := hBranch x₀; omega
  obtain ⟨a, _, b, _, hab⟩ := Finset.one_lt_card.mp hcard₀
  have hnt : Nontrivial V := ⟨⟨a, b, hab⟩⟩
  refine hT.infinite_of_hasNoTerminalVertices fun x ⟨u, _, huniq⟩ ↦ ?_
  have hcard : 1 < (hT.childrenFinset x₀ x).card := by have := hBranch x; omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hyne⟩ := Finset.one_lt_card.mp hcard
  have hadj₁ : T.Adj x y₁ := (hT.mem_childrenFinset_iff.mp hy₁).adj
  have hadj₂ : T.Adj x y₂ := (hT.mem_childrenFinset_iff.mp hy₂).adj
  exact hyne ((huniq y₁ hadj₁).trans (huniq y₂ hadj₂).symm)

/-- Enumeration $\mathbb{N} \simeq V$ of the vertex set of a locally finite tree with uniform
branching $\lvert S(x) \rvert \ge 2$. -/
noncomputable def vertexEnum {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card) : ℕ ≃ V := by
  classical
  have hcount : Countable V := hT.countable_of_locallyFinite
  have hinf : Infinite V := infinite_of_two_le_children T hT x₀ hBranch
  have henc : Encodable V := Encodable.ofCountable V
  exact (Denumerable.ofEncodableOfInfinite V).eqv.symm

/-- Product metric $\rho$ on $V \to E$ induced by `vertexEnum T hT x₀ hBranch` (locally activatable
via `let _ := vertexProdMetricSpaceScoped T hT x₀ hBranch E`). -/
@[instance_reducible]
noncomputable def vertexProdMetricSpaceScoped {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (E : Type*) [MetricSpace E] : MetricSpace (V → E) :=
  vertexProdMetricSpace (vertexEnum T hT x₀ hBranch)

/-- The distance induced by `vertexProdMetricSpaceScoped` agrees with `vertexProdDist`. -/
theorem vertexProdMetricSpaceScoped_dist_eq {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    {E : Type*} [MetricSpace E] (f g : V → E) :
    @dist (V → E) (vertexProdMetricSpaceScoped T hT x₀ hBranch E).toDist f g =
      vertexProdDist (vertexEnum T hT x₀ hBranch) f g :=
  rfl

/-- When $E$ is separable metrizable and $T$ is locally finite, the product space $V \to E$ is
separable. -/
theorem separableSpace_fun_vertex {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] {E : Type*} [MetricSpace E] [SeparableSpace E] :
    SeparableSpace (V → E) := by
  have hcount : Countable V := hT.countable_of_locallyFinite
  have hscE : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hscPi : SecondCountableTopology (V → E) := inferInstance
  exact inferInstance

/-- A function $f : V \to E$ is generalized harmonic with respect to complex edge weights $w$
if $f(x) = \sum_{y \in S(x)} w(x, y) f(y)$ for every vertex $x \in V$. -/
def IsHarmonic {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] (f : V → E) : Prop :=
  ∀ x : V, f x = ∑ y ∈ hT.childrenFinset x₀ x, w x y • f y

/-- Definitional unfolding of `IsHarmonic`. -/
theorem isHarmonic_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] (f : V → E) :
    IsHarmonic T hT x₀ w f ↔ ∀ x : V, f x = ∑ y ∈ hT.childrenFinset x₀ x, w x y • f y :=
  Iff.rfl

/-- The zero function on $V$ is generalized harmonic. -/
theorem isHarmonic_zero {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] :
    IsHarmonic T hT x₀ w (0 : V → E) := by
  intro x
  simp

/-- The sum of two generalized harmonic functions is generalized harmonic. -/
theorem isHarmonic_add {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] {f g : V → E}
    (hf : IsHarmonic T hT x₀ w f) (hg : IsHarmonic T hT x₀ w g) :
    IsHarmonic T hT x₀ w (f + g) := by
  intro x
  simp only [Pi.add_apply, smul_add, Finset.sum_add_distrib]
  rw [← hf x, ← hg x]

/-- The difference of two generalized harmonic functions is generalized harmonic. -/
theorem isHarmonic_sub {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] {f g : V → E}
    (hf : IsHarmonic T hT x₀ w f) (hg : IsHarmonic T hT x₀ w g) :
    IsHarmonic T hT x₀ w (f - g) := by
  intro x
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
  rw [← hf x, ← hg x]

/-- Any $\mathbb{C}$-scalar multiple of a generalized harmonic function is generalized harmonic. -/
theorem isHarmonic_smul {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] (c : ℂ) {f : V → E}
    (hf : IsHarmonic T hT x₀ w f) :
    IsHarmonic T hT x₀ w (c • f) := by
  intro x
  simp only [Pi.smul_apply]
  have hcomm : (∑ y ∈ hT.childrenFinset x₀ x, w x y • c • f y) =
      ∑ y ∈ hT.childrenFinset x₀ x, c • w x y • f y :=
    Finset.sum_congr rfl fun y _ ↦ smul_comm (w x y) c (f y)
  rw [hcomm, ← Finset.smul_sum, ← hf x]

/-- When the child weights sum to $1$ at every vertex, every constant function $V \to E$ is
generalized harmonic. -/
theorem isHarmonic_const {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (w : V → V → ℂ) (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E] (v : E) :
    IsHarmonic T hT x₀ w (fun _ ↦ v) := by
  intro x
  rw [← Finset.sum_smul, hw_sum x, one_smul]

/-- A function $f : V \to (\mathbb{N} \to E)$ into the sequence space $E^{\mathbb{N}}$ is
generalized harmonic if and only if each coordinate function $x \mapsto f(x)_n$ is generalized
harmonic. -/
theorem isHarmonic_piNat_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite]
    (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E] (f : V → (ℕ → E)) :
    IsHarmonic T hT x₀ w f ↔ ∀ n, IsHarmonic T hT x₀ w (fun x ↦ f x n) := by
  simp_rw [isHarmonic_def, funext_iff, Finset.sum_apply, Pi.smul_apply]
  exact ⟨fun h n x ↦ h x n, fun h x n ↦ h n x⟩

/-- The complex vector space $H(T, E)$ of generalized harmonic functions $V \to E$, realized as
a $\mathbb{C}$-submodule of $V \to E$. -/
def harmonicSubmodule {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (w : V → V → ℂ) (E : Type*) [AddCommGroup E] [Module ℂ E] : Submodule ℂ (V → E) where
  carrier := {f : V → E | IsHarmonic T hT x₀ w f}
  zero_mem' := isHarmonic_zero T hT x₀ w
  add_mem' := isHarmonic_add T hT x₀ w
  smul_mem' := isHarmonic_smul T hT x₀ w

/-- Membership in `harmonicSubmodule T hT x₀ w E` is equivalent to `IsHarmonic T hT x₀ w`. -/
@[simp]
theorem mem_harmonicSubmodule_iff {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ) {E : Type*} [AddCommGroup E] [Module ℂ E]
    (f : V → E) :
    f ∈ harmonicSubmodule T hT x₀ w E ↔ IsHarmonic T hT x₀ w f :=
  Iff.rfl

/-- Subtype metric space structure on $H(T, E)$ induced by `vertexProdMetricSpaceScoped`. -/
@[instance_reducible]
noncomputable def harmonicSubmoduleMetricSpace {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
    (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (w : V → V → ℂ) (E : Type*) [MetricSpace E] [AddCommGroup E] [Module ℂ E] :
    MetricSpace (harmonicSubmodule T hT x₀ w E) :=
  @Subtype.metricSpace (V → E) _ (vertexProdMetricSpaceScoped T hT x₀ hBranch E)

/-- As a subspace of the separable product space $V \to E$, $H(T, E)$ is separable. -/
theorem separableSpace_harmonicSubmodule {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ) {E : Type*} [MetricSpace E] [AddCommGroup E]
    [Module ℂ E] [SeparableSpace E] :
    SeparableSpace (harmonicSubmodule T hT x₀ w E) := by
  have hcount : Countable V := hT.countable_of_locallyFinite
  have hscE : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hscPi : SecondCountableTopology (V → E) := inferInstance
  have hscSub : SecondCountableTopology (harmonicSubmodule T hT x₀ w E) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  exact inferInstance

private lemma tendsto_add_inv_succ_smul_pi {V E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] (f : V → E) (v : E) :
    Tendsto (fun n : ℕ ↦ f + fun _ : V ↦ ((n + 1 : ℕ) : ℂ)⁻¹ • v) atTop (𝓝 f) := by
  rw [tendsto_pi_nhds]
  intro x
  have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp only [sub_zero, norm_inv, Complex.norm_natCast]
    exact tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  have hsmul : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ • v) atTop (𝓝 ((0 : ℂ) • v)) :=
    hinv.smul_const v
  rw [zero_smul] at hsmul
  simpa using (tendsto_const_nhds (x := f x)).add hsmul

/-- When $\sum_{y \in S(x)} w(x, y) = 1$ at every vertex and $E$ is nontrivial, $H(T, E)$ has
no isolated points (`ClusterPt f (𝓟 {f}ᶜ)`). -/
theorem not_isolatedPt_harmonicSubmodule {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [Nontrivial E] (f : harmonicSubmodule T hT x₀ w E) :
    ClusterPt f (𝓟 {f}ᶜ) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let c : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦
    ⟨fun _ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ • v,
      isHarmonic_const T hT x₀ w hw_sum (((n + 1 : ℕ) : ℂ)⁻¹ • v)⟩
  let g : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦ f + c n
  have hne : ∀ n : ℕ, g n ∈ ({f}ᶜ : Set (harmonicSubmodule T hT x₀ w E)) := by
    intro n hgn
    have hc0 : c n = 0 := by
      have := congrArg (fun x ↦ x - f) hgn
      simpa [g, add_sub_cancel_left] using this
    have hval : ((n + 1 : ℕ) : ℂ)⁻¹ • v = 0 :=
      congrArg (fun (h : harmonicSubmodule T hT x₀ w E) ↦ (h : V → E) x₀) hc0
    exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) hv hval
  have htend : Tendsto g atTop (𝓝 f) := by
    rw [tendsto_subtype_rng]
    exact tendsto_add_inv_succ_smul_pi (f : V → E) v
  have hle : Filter.map g Filter.atTop ≤ 𝓟 ({f}ᶜ : Set (harmonicSubmodule T hT x₀ w E)) :=
    tendsto_principal.mpr (Eventually.of_forall hne)
  exact ClusterPt.mono htend.mapClusterPt hle

/-- In $H(T, E)$ equipped with `harmonicSubmoduleMetricSpace`, every harmonic function has
arbitrarily close distinct harmonic functions. -/
theorem exists_ne_dist_lt_harmonicSubmodule {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (hBranch : ∀ x : V, 2 ≤ (hT.childrenFinset x₀ x).card)
    (w : V → V → ℂ) (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [MetricSpace E] [AddCommGroup E] [Module ℂ E] [ContinuousAdd E]
    [ContinuousSMul ℂ E] [Nontrivial E] (f : harmonicSubmodule T hT x₀ w E)
    (ε : ℝ) (hε : 0 < ε) :
    let _ := harmonicSubmoduleMetricSpace T hT x₀ hBranch w E
    ∃ g ≠ f, dist g f < ε := by
  intro inst
  let instV : MetricSpace (V → E) := vertexProdMetricSpaceScoped T hT x₀ hBranch E
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  let c : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦
    ⟨fun _ ↦ ((n + 1 : ℕ) : ℂ)⁻¹ • v,
      isHarmonic_const T hT x₀ w hw_sum (((n + 1 : ℕ) : ℂ)⁻¹ • v)⟩
  let g : ℕ → harmonicSubmodule T hT x₀ w E := fun n ↦ f + c n
  have hne : ∀ n : ℕ, g n ≠ f := by
    intro n hgn
    have hc0 : c n = 0 := by
      have := congrArg (fun x ↦ x - f) hgn
      simpa [g, add_sub_cancel_left] using this
    have hval : ((n + 1 : ℕ) : ℂ)⁻¹ • v = 0 :=
      congrArg (fun (h : harmonicSubmodule T hT x₀ w E) ↦ (h : V → E) x₀) hc0
    exact smul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))) hv hval
  have htend : Tendsto (fun n : ℕ ↦ (g n : V → E)) atTop (𝓝 (f : V → E)) :=
    tendsto_add_inv_succ_smul_pi (f : V → E) v
  have hdist : Tendsto (fun n : ℕ ↦ @dist _ inst.toDist (g n) f) atTop (𝓝 0) := by
    let _ := instV.toPseudoMetricSpace
    have hdist' := tendsto_iff_dist_tendsto_zero.mp htend
    exact hdist'
  obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.mp hdist ε hε).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] at hn
  exact ⟨g n, hne n, hn⟩

end HarmonicFunctions

/-! ### 3. Level Evaluation $\omega_n(f)$ and Father-Extension Truncation -/

section LevelEvalAndTruncation

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)

/-- Raw level-`n` boundary evaluation function $e \mapsto f(e_n)$ for $f : V \to E$. -/
def levelEvalFun (n : ℕ) {E : Type*} (f : V → E)
    (e : CompletedBoundary T hT x₀ q hq_pos hq_sum) : E :=
  f ((e : hT.Boundary x₀).1 n)

/-- Definitional unfolding of `levelEvalFun`. -/
theorem levelEvalFun_def (n : ℕ) {E : Type*} (f : V → E)
    (e : CompletedBoundary T hT x₀ q hq_pos hq_sum) :
    levelEvalFun T hT x₀ q hq_pos hq_sum n f e = f ((e : hT.Boundary x₀).1 n) :=
  rfl

/-- For every $f : V \to E$ and $n \in \mathbb{N}$, `levelEvalFun` is constant on each level-`n`
boundary sector. -/
theorem isLevelConstant_levelEvalFun (n : ℕ) {E : Type*} (f : V → E) :
    IsLevelConstant T hT x₀ q hq_pos hq_sum n (levelEvalFun T hT x₀ q hq_pos hq_sum n f) := by
  intro x hx
  refine ⟨f x, fun e he ↦ ?_⟩
  have hdist : T.dist x₀ x = n := hT.mem_levelFinset_iff.mp hx
  have he_eq : (e : hT.Boundary x₀).1 n = x := hdist ▸ (mem_completedSector_iff e).mp he
  rw [levelEvalFun_def, he_eq]

/-- The level-`n` boundary evaluation $\omega_n(f) \in L^0(\partial T, E)$ of $f : V \to E$. -/
noncomputable def levelEval (n : ℕ) {E : Type*} [TopologicalSpace E] (f : V → E) :
    L0Boundary T hT x₀ q hq_pos hq_sum E :=
  L0Prob.mk (levelEvalFun T hT x₀ q hq_pos hq_sum n f)
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable

/-- Definitional unfolding of `levelEval`. -/
theorem levelEval_def (n : ℕ) {E : Type*} [TopologicalSpace E] (f : V → E) :
    levelEval T hT x₀ q hq_pos hq_sum n f =
      L0Prob.mk (levelEvalFun T hT x₀ q hq_pos hq_sum n f)
        (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable :=
  rfl

/-- Level evaluation sends the zero function to `0`. -/
@[simp]
theorem levelEval_zero (n : ℕ) {E : Type*} [TopologicalSpace E] [Zero E] :
    levelEval T hT x₀ q hq_pos hq_sum n (0 : V → E) = 0 :=
  L0Prob.mk_zero

/-- Level evaluation commutes with pointwise addition. -/
@[simp]
theorem levelEval_add (n : ℕ) {E : Type*} [TopologicalSpace E] [Add E] [ContinuousAdd E]
    (f g : V → E) :
    levelEval T hT x₀ q hq_pos hq_sum n (f + g) =
      levelEval T hT x₀ q hq_pos hq_sum n f + levelEval T hT x₀ q hq_pos hq_sum n g :=
  L0Prob.mk_add_mk _ _
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n g).aestronglyMeasurable

/-- Level evaluation commutes with pointwise subtraction. -/
@[simp]
theorem levelEval_sub (n : ℕ) {E : Type*} [TopologicalSpace E] [AddGroup E] [ContinuousAdd E]
    [ContinuousNeg E] (f g : V → E) :
    levelEval T hT x₀ q hq_pos hq_sum n (f - g) =
      levelEval T hT x₀ q hq_pos hq_sum n f - levelEval T hT x₀ q hq_pos hq_sum n g :=
  L0Prob.mk_sub_mk _ _
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n g).aestronglyMeasurable

/-- Level evaluation commutes with scalar multiplication. -/
@[simp]
theorem levelEval_smul (n : ℕ) {E : Type*} [TopologicalSpace E] {𝕜 : Type*} [SMul 𝕜 E]
    [ContinuousConstSMul 𝕜 E] (c : 𝕜) (f : V → E) :
    levelEval T hT x₀ q hq_pos hq_sum n (c • f) =
      c • levelEval T hT x₀ q hq_pos hq_sum n f :=
  L0Prob.smul_mk c _
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable

/-- Level-`n` evaluation as a $\mathbb{C}$-linear map from $V \to E$ to $L^0(\partial T, E)$. -/
noncomputable def levelEvalLinear (n : ℕ) {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] :
    (V → E) →ₗ[ℂ] L0Boundary T hT x₀ q hq_pos hq_sum E where
  toFun := levelEval T hT x₀ q hq_pos hq_sum n
  map_add' := levelEval_add T hT x₀ q hq_pos hq_sum n
  map_smul' := levelEval_smul T hT x₀ q hq_pos hq_sum n

/-- Applying `levelEvalLinear` agrees with `levelEval`. -/
@[simp]
theorem levelEvalLinear_apply (n : ℕ) {E : Type*} [TopologicalSpace E] [AddCommGroup E]
    [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] (f : V → E) :
    levelEvalLinear T hT x₀ q hq_pos hq_sum n f = levelEval T hT x₀ q hq_pos hq_sum n f :=
  rfl

/-- Level-`n` evaluation $f \mapsto \omega_n(f)$ is continuous from $V \to E$ to
$L^0(\partial T, E)$. -/
theorem continuous_levelEval (n : ℕ) {E : Type*} [MetricSpace E] :
    Continuous (levelEval T hT x₀ q hq_pos hq_sum n :
      (V → E) → L0Boundary T hT x₀ q hq_pos hq_sum E) := by
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  rw [continuous_iff_continuousAt]
  intro f₀
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let U : Set (V → E) := (hT.levelFinset x₀ n : Set V).pi fun x ↦ Metric.ball (f₀ x) (ε / 2)
  have hU_open : IsOpen U :=
    isOpen_set_pi (Finset.finite_toSet _) fun x _ ↦ Metric.isOpen_ball
  have hU_mem : f₀ ∈ U := fun x _ ↦ Metric.mem_ball_self (half_pos hε)
  refine Filter.mem_of_superset (hU_open.mem_nhds hU_mem) fun f hf ↦ ?_
  dsimp only [Set.mem_ofPred_eq]
  rw [L0Prob.dist_eq, probDist_def]
  have hle : (∫ e, boundedDist
      ((levelEval T hT x₀ q hq_pos hq_sum n f :
        CompletedBoundary T hT x₀ q hq_pos hq_sum → E) e)
      ((levelEval T hT x₀ q hq_pos hq_sum n f₀ :
        CompletedBoundary T hT x₀ q hq_pos hq_sum → E) e) ∂μ) ≤
      ∫ _, (ε / 2 : ℝ) ∂μ := by
    refine integral_mono_ae
      (integrable_boundedDist
        (levelEval T hT x₀ q hq_pos hq_sum n f)
        (levelEval T hT x₀ q hq_pos hq_sum n f₀))
      (integrable_const (ε / 2)) ?_
    filter_upwards [L0Prob.coeFn_mk (levelEvalFun T hT x₀ q hq_pos hq_sum n f)
      (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable,
      L0Prob.coeFn_mk (levelEvalFun T hT x₀ q hq_pos hq_sum n f₀)
      (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f₀).aestronglyMeasurable]
      with e h1 h2
    rw [← levelEval_def] at h1 h2
    rw [h1, h2]
    let x := (e : hT.Boundary x₀).1 n
    have hx : x ∈ hT.levelFinset x₀ n :=
      hT.mem_levelFinset_iff.mpr (by simpa using (e : hT.Boundary x₀).2.dist_root n)
    have hdist : dist (f x) (f₀ x) < ε / 2 := Metric.mem_ball.mp (hf x hx)
    exact (boundedDist_le_dist _ _).trans hdist.le
  have hconst : (∫ _, (ε / 2 : ℝ) ∂μ) = ε / 2 := by
    simp [μ]
  linarith

/-- Under `piNatHomeomorph`, level evaluation of $f : V \to (\mathbb{N} \to E)$ at coordinate
$k$ equals level evaluation of $x \mapsto f(x)_k$. -/
@[simp]
theorem piNatHomeomorph_levelEval (n : ℕ) {E : Type*} [MetricSpace E] [AddCommGroup E]
    [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] [SeparableSpace E]
    (f : V → (ℕ → E)) (k : ℕ) :
    piNatHomeomorph (boundaryProb T hT x₀ q hq_pos hq_sum)
        (levelEval T hT x₀ q hq_pos hq_sum n f) k =
      levelEval T hT x₀ q hq_pos hq_sum n (fun x ↦ f x k) := by
  let μ := boundaryProb T hT x₀ q hq_pos hq_sum
  change L0Prob.mk (fun e ↦ (levelEval T hT x₀ q hq_pos hq_sum n f :
      CompletedBoundary T hT x₀ q hq_pos hq_sum → ℕ → E) e k) _ =
    L0Prob.mk (levelEvalFun T hT x₀ q hq_pos hq_sum n (fun x ↦ f x k)) _
  rw [L0Prob.mk_eq_mk]
  filter_upwards [L0Prob.coeFn_mk (levelEvalFun T hT x₀ q hq_pos hq_sum n f)
    (isLevelConstant_levelEvalFun T hT x₀ q hq_pos hq_sum n f).aestronglyMeasurable] with e he
  exact congr_fun he k

end LevelEvalAndTruncation

section FatherTruncation

private def walkPrefixTrunc {V : Type*} {G : SimpleGraph V} {u v : V} :
    ∀ (p : G.Walk u v) (k : ℕ), G.Walk u (p.getVert k)
  | .nil, _ => .nil
  | .cons _ _, 0 => .nil
  | .cons h q, k + 1 => .cons h (walkPrefixTrunc q k)

private lemma dist_start_getVert_le_trunc {V : Type*} {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (k : ℕ) : G.dist u (p.getVert k) ≤ k := by
  refine (G.dist_le (walkPrefixTrunc p k)).trans ?_
  induction p generalizing k with
  | nil => simp [walkPrefixTrunc]
  | cons _ _ ih =>
    cases k with
    | zero => exact Nat.zero_le 0
    | succ k => exact Nat.add_le_add_right (ih k) 1

private theorem dist_uniquePath_getVert_eq_trunc {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ x : V) {k : ℕ} (hk : k ≤ T.dist x₀ x) :
    T.dist x₀ ((hT.uniquePath x₀ x).getVert k) = k := by
  let p := hT.uniquePath x₀ x
  have hlen : p.length = T.dist x₀ x := hT.uniquePath_length_eq_dist x₀ x
  have hle₁ := dist_start_getVert_le_trunc p k
  have hle₂ : T.dist (p.getVert k) x ≤ p.length - k := by
    have hrev := dist_start_getVert_le_trunc p.reverse (p.length - k)
    rwa [SimpleGraph.Walk.getVert_reverse, Nat.sub_sub_self (hlen ▸ hk),
      SimpleGraph.dist_comm] at hrev
  have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support k)
  change T.dist x₀ (p.getVert k) = k
  omega

private theorem getVert_uniquePath_concat_of_le_trunc {V : Type*} (T : SimpleGraph V)
    (hT : T.IsTree) {x₀ y x : V} (hyx : hT.IsChild x₀ y x) {k : ℕ} (hk : k ≤ T.dist x₀ y) :
    (hT.uniquePath x₀ x).getVert k = (hT.uniquePath x₀ y).getVert k := by
  have hconcat : hT.uniquePath x₀ x = (hT.uniquePath x₀ y).concat hyx.adj :=
    hT.isAcyclic.path_concat (hT.uniquePath_isPath x₀ y) (hT.uniquePath_isPath x₀ x)
      hyx.adj hyx.isAncestor
  have hlen : (hT.uniquePath x₀ y).length = T.dist x₀ y := hT.uniquePath_length_eq_dist x₀ y
  rw [hconcat, SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append]
  split_ifs with hlt
  · rfl
  · have heq : k = (hT.uniquePath x₀ y).length := by omega
    subst heq
    simp

/-- Father-extension truncation of $u : V \to E$ at level $N$: agrees with $u$ on the closed
root ball of radius $N$ and extends constantly along geodesics beyond level $N$. -/
noncomputable def truncateHarmonic {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (u : V → E) (N : ℕ) (x : V) : E :=
  if T.dist x₀ x ≤ N then u x else u ((hT.uniquePath x₀ x).getVert N)

/-- Definitional unfolding of `truncateHarmonic`. -/
theorem truncateHarmonic_def {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (u : V → E) (N : ℕ) (x : V) :
    truncateHarmonic T hT x₀ u N x =
      if T.dist x₀ x ≤ N then u x else u ((hT.uniquePath x₀ x).getVert N) :=
  rfl

/-- On vertices at distance $\le N$ from $x_0$, `truncateHarmonic` coincides with $u$. -/
theorem truncateHarmonic_eq_of_dist_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) (x₀ : V)
    {E : Type*} (u : V → E) {N : ℕ} {x : V} (hx : T.dist x₀ x ≤ N) :
    truncateHarmonic T hT x₀ u N x = u x := by
  simp [truncateHarmonic, hx]

/-- For every vertex $x$ at distance $\ge N$ from $x_0$ and every child $y$ of $x$, the
father-extension truncation takes the same value at $y$ as at $x$. -/
theorem truncateHarmonic_child_of_le_dist {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    (x₀ : V) {E : Type*} (u : V → E) {N : ℕ} {x y : V}
    (hx : N ≤ T.dist x₀ x) (hxy : hT.IsChild x₀ x y) :
    truncateHarmonic T hT x₀ u N y = truncateHarmonic T hT x₀ u N x := by
  have hdist_y : T.dist x₀ y = T.dist x₀ x + 1 :=
    (hT.isChild_iff_adj_and_dist_eq.mp hxy).2
  have hnot_y : ¬ T.dist x₀ y ≤ N := by omega
  have hconcat : (hT.uniquePath x₀ y).getVert N = (hT.uniquePath x₀ x).getVert N :=
    getVert_uniquePath_concat_of_le_trunc T hT hxy hx
  rw [truncateHarmonic_def]
  split_ifs
  rw [hconcat]
  rcases eq_or_lt_of_le hx with h_eq | h_lt
  · have hlen : (hT.uniquePath x₀ x).length = N :=
      (hT.uniquePath_length_eq_dist x₀ x).trans h_eq.symm
    have hget : (hT.uniquePath x₀ x).getVert N = x := by
      rw [← hlen, SimpleGraph.Walk.getVert_length]
    rw [hget, truncateHarmonic_eq_of_dist_le T hT x₀ u h_eq.symm.le]
  · have hnot_x : ¬ T.dist x₀ x ≤ N := by omega
    rw [truncateHarmonic_def]
    split_ifs
    rfl

/-- Father-extension truncation preserves generalized harmonicity whenever the child weights sum to
$1$ at every vertex. -/
theorem isHarmonic_truncateHarmonic {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (w : V → V → ℂ)
    (hw_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, w x y = 1)
    {E : Type*} [AddCommGroup E] [Module ℂ E] {u : V → E}
    (hu : IsHarmonic T hT x₀ w u) (N : ℕ) :
    IsHarmonic T hT x₀ w (truncateHarmonic T hT x₀ u N) := by
  intro x
  rcases lt_or_ge (T.dist x₀ x) N with hlt | hge
  · rw [truncateHarmonic_eq_of_dist_le T hT x₀ u hlt.le, hu x]
    refine Finset.sum_congr rfl fun y hy ↦ ?_
    have hchild : hT.IsChild x₀ x y := hT.mem_childrenFinset_iff.mp hy
    have hdy : T.dist x₀ y = T.dist x₀ x + 1 :=
      (hT.isChild_iff_adj_and_dist_eq.mp hchild).2
    rw [truncateHarmonic_eq_of_dist_le T hT x₀ u (by omega)]
  · have hsum : (∑ y ∈ hT.childrenFinset x₀ x, w x y • truncateHarmonic T hT x₀ u N y) =
        ∑ y ∈ hT.childrenFinset x₀ x, w x y • truncateHarmonic T hT x₀ u N x := by
      refine Finset.sum_congr rfl fun y hy ↦ ?_
      rw [truncateHarmonic_child_of_le_dist T hT x₀ u hge (hT.mem_childrenFinset_iff.mp hy)]
    rw [hsum, ← Finset.sum_smul, hw_sum x, one_smul]

/-- For every $k \ge N$, the level-$k$ boundary evaluation of `truncateHarmonic u N` coincides
with its level-$N$ boundary evaluation. -/
theorem levelEval_truncateHarmonic_of_le {V : Type*} (T : SimpleGraph V) (hT : T.IsTree)
    [T.LocallyFinite] (x₀ : V) (q : V → V → ℝ)
    (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
    (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)
    {E : Type*} [TopologicalSpace E] (u : V → E) {N k : ℕ} (hNk : N ≤ k) :
    levelEval T hT x₀ q hq_pos hq_sum k (truncateHarmonic T hT x₀ u N) =
      levelEval T hT x₀ q hq_pos hq_sum N (truncateHarmonic T hT x₀ u N) := by
  rw [levelEval_def, levelEval_def, L0Prob.mk_eq_mk]
  refine Eventually.of_forall fun e ↦ ?_
  have hdistN : T.dist x₀ ((e : hT.Boundary x₀).1 N) = N := by
    simpa using (e : hT.Boundary x₀).2.dist_root N
  have hdistk : T.dist x₀ ((e : hT.Boundary x₀).1 k) = k := by
    simpa using (e : hT.Boundary x₀).2.dist_root k
  rw [levelEvalFun_def, levelEvalFun_def,
    truncateHarmonic_eq_of_dist_le T hT x₀ u hdistN.le]
  rcases eq_or_lt_of_le hNk with rfl | hlt
  · exact truncateHarmonic_eq_of_dist_le T hT x₀ u hdistN.le
  · have hnotk : ¬ T.dist x₀ ((e : hT.Boundary x₀).1 k) ≤ N := by omega
    rw [truncateHarmonic_def]
    split_ifs
    have hanc : hT.IsAncestor x₀
        ((hT.uniquePath x₀ ((e : hT.Boundary x₀).1 k)).getVert N)
        ((e : hT.Boundary x₀).1 k) :=
      (hT.uniquePath x₀ ((e : hT.Boundary x₀).1 k)).getVert_mem_support N
    have hdist_get :
        T.dist x₀ ((hT.uniquePath x₀ ((e : hT.Boundary x₀).1 k)).getVert N) = N :=
      dist_uniquePath_getVert_eq_trunc T hT x₀ ((e : hT.Boundary x₀).1 k) (by omega)
    have hget : (hT.uniquePath x₀ ((e : hT.Boundary x₀).1 k)).getVert N =
        (e : hT.Boundary x₀).1 N :=
      (e : hT.Boundary x₀).2.unique_at_dist hNk hanc (by simpa using hdist_get)
    rw [hget]

end FatherTruncation

/-! ### 4. Universal Classes $U(T, E)$, $U_{FM}(T, E)$, $X(T, E)$, and Disjointness -/

section UniversalityClasses

variable {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) [T.LocallyFinite] (x₀ : V)
  (q : V → V → ℝ) (hq_pos : ∀ x y, y ∈ hT.childrenFinset x₀ x → 0 < q x y)
  (hq_sum : ∀ x, ∑ y ∈ hT.childrenFinset x₀ x, q x y = 1)

/-- A function $f : V \to E$ is universal (`IsUniversal`, class $U(T, E)$) if its level
evaluations $\{\omega_n(f)\}_{n \ge 1}$ form a dense sequence in $L^0(\partial T, E)$. -/
def IsUniversal {E : Type*} [MetricSpace E] (f : V → E) : Prop :=
  DenseRange (fun n : ℕ ↦ levelEval T hT x₀ q hq_pos hq_sum (n + 1) f)

/-- Definitional unfolding of `IsUniversal`. -/
theorem isUniversal_def {E : Type*} [MetricSpace E] (f : V → E) :
    IsUniversal T hT x₀ q hq_pos hq_sum f ↔
      DenseRange (fun n : ℕ ↦ levelEval T hT x₀ q hq_pos hq_sum (n + 1) f) :=
  Iff.rfl

/-- A function $f : V \to E$ is frequently universal (`IsFrequentlyUniversal`, class $U_{FM}(T, E)$)
if for every nonempty open $U \subseteq L^0(\partial T, E)$, the hitting set
$\{n \ge 1 \mid \omega_n(f) \in U\}$ has strictly positive lower asymptotic density. -/
def IsFrequentlyUniversal {E : Type*} [MetricSpace E] (f : V → E) : Prop :=
  ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E), U.Nonempty → IsOpen U →
    0 < ProbabilityTheory.lowerAsymptoticDensity
      {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U}

/-- Definitional unfolding of `IsFrequentlyUniversal`. -/
theorem isFrequentlyUniversal_def {E : Type*} [MetricSpace E] (f : V → E) :
    IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum f ↔
      ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E), U.Nonempty → IsOpen U →
        0 < ProbabilityTheory.lowerAsymptoticDensity
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} :=
  Iff.rfl

/-- A function $f : V \to E$ belongs to class $X(T, E)$ (`IsUpperDensityOne`) if for every
nonempty open $U \subseteq L^0(\partial T, E)$, the hitting set $\{n \ge 1 \mid \omega_n(f) \in U\}$
has upper natural density equal to $1$. -/
def IsUpperDensityOne {E : Type*} [MetricSpace E] (f : V → E) : Prop :=
  ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E), U.Nonempty → IsOpen U →
    Dynamics.upperNaturalDensity
      {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} = 1

/-- Definitional unfolding of `IsUpperDensityOne`. -/
theorem isUpperDensityOne_def {E : Type*} [MetricSpace E] (f : V → E) :
    IsUpperDensityOne T hT x₀ q hq_pos hq_sum f ↔
      ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E), U.Nonempty → IsOpen U →
        Dynamics.upperNaturalDensity
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} = 1 :=
  Iff.rfl

private lemma prefixCard_eq_natInitialCount_aux (S : Set ℕ) (n : ℕ) :
    Dynamics.prefixCard S n = ProbabilityTheory.natInitialCount S n := by
  let _ : DecidablePred (· ∈ S) := Classical.decPred (· ∈ S)
  rw [Dynamics.prefixCard_eq_card_filter, ProbabilityTheory.natInitialCount_eq_card_filter]

private lemma prefixCardIcc_setOf_pos_and_eq (P : ℕ → Prop) (N : ℕ) :
    Dynamics.prefixCardIcc {n : ℕ | 0 < n ∧ P n} N =
      Dynamics.prefixCard {n : ℕ | P (n + 1)} N := by
  rw [Dynamics.prefixCardIcc_def, Dynamics.prefixCard_def]
  have himg : {n : ℕ | 0 < n ∧ P n} ∩ Set.Icc 1 N =
      Nat.succ '' ({n : ℕ | P (n + 1)} ∩ Set.Iio N) := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_image, Set.mem_Iio]
    constructor
    · rintro ⟨⟨_, hPk⟩, hk1, hkN⟩
      refine ⟨k - 1, ⟨?_, by omega⟩, by omega⟩
      rwa [show k - 1 + 1 = k by omega]
    · rintro ⟨m, ⟨hPm, hmN⟩, rfl⟩
      exact ⟨⟨Nat.succ_pos m, hPm⟩, Nat.succ_le_succ (Nat.zero_le m), hmN⟩
  rw [himg, Set.ncard_image_of_injective _ Nat.succ_injective]

private lemma lowerAsymptoticDensity_setOf_pos_and_eq (P : ℕ → Prop) :
    ProbabilityTheory.lowerAsymptoticDensity {n : ℕ | 0 < n ∧ P n} =
      ProbabilityTheory.lowerAsymptoticDensity {n : ℕ | P (n + 1)} := by
  rw [ProbabilityTheory.lowerAsymptoticDensity_eq_liminf_Iic_div,
    ProbabilityTheory.lowerAsymptoticDensity_def]
  congr 1
  funext l
  have hinter : Set.Iic l ∩ {n : ℕ | 0 < n ∧ P n} =
      {n : ℕ | 0 < n ∧ P n} ∩ Set.Icc 1 l := by
    ext k
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_ofPred_eq, Set.mem_Icc]
    exact ⟨fun ⟨hkl, hk0, hPk⟩ ↦ ⟨⟨hk0, hPk⟩, hk0, hkl⟩,
      fun ⟨⟨hk0, hPk⟩, _, hkl⟩ ↦ ⟨hkl, hk0, hPk⟩⟩
  rw [hinter, ← Dynamics.prefixCardIcc_def, prefixCardIcc_setOf_pos_and_eq,
    prefixCard_eq_natInitialCount_aux, ← ProbabilityTheory.natInitialDensity_def]

private lemma upperNaturalDensity_setOf_pos_and_eq (P : ℕ → Prop) :
    Dynamics.upperNaturalDensity {n : ℕ | 0 < n ∧ P n} =
      Dynamics.upperNaturalDensity {n : ℕ | P (n + 1)} := by
  rw [Dynamics.upperNaturalDensity_eq_limsup_prefixCard {n : ℕ | P (n + 1)},
    Dynamics.upperNaturalDensity_def]
  simp_rw [prefixCardIcc_setOf_pos_and_eq]

/-- Shifting the index from $n \ge 1$ to $n + 1$ preserves the lower asymptotic density of
level-evaluation hitting sets. -/
theorem lowerAsymptoticDensity_pos_levelEval_eq {E : Type*} [MetricSpace E] (f : V → E)
    (U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E)) :
    ProbabilityTheory.lowerAsymptoticDensity
        {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} =
      ProbabilityTheory.lowerAsymptoticDensity
        {n : ℕ | levelEval T hT x₀ q hq_pos hq_sum (n + 1) f ∈ U} :=
  lowerAsymptoticDensity_setOf_pos_and_eq _

/-- Shifting the index from $n \ge 1$ to $n + 1$ preserves the upper natural density of
level-evaluation hitting sets. -/
theorem upperNaturalDensity_pos_levelEval_eq {E : Type*} [MetricSpace E] (f : V → E)
    (U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E)) :
    Dynamics.upperNaturalDensity
        {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} =
      Dynamics.upperNaturalDensity
        {n : ℕ | levelEval T hT x₀ q hq_pos hq_sum (n + 1) f ∈ U} :=
  upperNaturalDensity_setOf_pos_and_eq _

private theorem denseRange_levelEval_succ_of_upperNaturalDensity_pos {E : Type*} [MetricSpace E]
    (f : V → E)
    (hpos : ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E), U.Nonempty → IsOpen U →
      0 < Dynamics.upperNaturalDensity
        {n : ℕ | levelEval T hT x₀ q hq_pos hq_sum (n + 1) f ∈ U}) :
    DenseRange (fun n : ℕ ↦ levelEval T hT x₀ q hq_pos hq_sum (n + 1) f) := by
  rw [Metric.denseRange_iff]
  intro ψ ε hε
  obtain ⟨n, hn⟩ := (Dynamics.infinite_of_upperNaturalDensity_pos
    (hpos (Metric.ball ψ ε) ⟨ψ, Metric.mem_ball_self hε⟩ Metric.isOpen_ball)).nonempty
  exact ⟨n, by rw [dist_comm]; exact Metric.mem_ball.mp hn⟩

/-- Every frequently universal function is universal ($U_{FM}(T, E) \subseteq U(T, E)$). -/
theorem IsFrequentlyUniversal.isUniversal {E : Type*} [MetricSpace E] {f : V → E}
    (hf : IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum f) :
    IsUniversal T hT x₀ q hq_pos hq_sum f := by
  refine denseRange_levelEval_succ_of_upperNaturalDensity_pos T hT x₀ q hq_pos hq_sum f
    fun U hUne hUopen ↦ ?_
  calc 0 < ProbabilityTheory.lowerAsymptoticDensity
        {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} := hf U hUne hUopen
    _ = ProbabilityTheory.lowerAsymptoticDensity
        {n : ℕ | levelEval T hT x₀ q hq_pos hq_sum (n + 1) f ∈ U} :=
      lowerAsymptoticDensity_pos_levelEval_eq T hT x₀ q hq_pos hq_sum f U
    _ ≤ Dynamics.upperNaturalDensity
        {n : ℕ | levelEval T hT x₀ q hq_pos hq_sum (n + 1) f ∈ U} :=
      ProbabilityTheory.lowerAsymptoticDensity_le_upperNaturalDensity _

/-- Every function in class $X(T, E)$ is universal ($X(T, E) \subseteq U(T, E)$). -/
theorem IsUpperDensityOne.isUniversal {E : Type*} [MetricSpace E] {f : V → E}
    (hf : IsUpperDensityOne T hT x₀ q hq_pos hq_sum f) :
    IsUniversal T hT x₀ q hq_pos hq_sum f := by
  refine denseRange_levelEval_succ_of_upperNaturalDensity_pos T hT x₀ q hq_pos hq_sum f
    fun U hUne hUopen ↦ ?_
  rw [← upperNaturalDensity_pos_levelEval_eq, hf U hUne hUopen]
  exact zero_lt_one

/-- Characterization of $X(T, E)$: a function $f$ satisfies `IsUpperDensityOne` if and only if
for every nonempty non-dense open set $U \subseteq L^0(\partial T, E)$, the hitting set
$\{n \ge 1 \mid \omega_n(f) \in U\}$ has lower asymptotic density equal to $0$. -/
theorem isUpperDensityOne_iff_forall_not_dense_isOpen {E : Type*} [MetricSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] [Nontrivial E]
    (f : V → E) :
    IsUpperDensityOne T hT x₀ q hq_pos hq_sum f ↔
      ∀ U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E),
        U.Nonempty → ¬ Dense U → IsOpen U →
        ProbabilityTheory.lowerAsymptoticDensity
          {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U} = 0 := by
  let S : Set (L0Boundary T hT x₀ q hq_pos hq_sum E) → Set ℕ :=
    fun U ↦ {n : ℕ | 0 < n ∧ levelEval T hT x₀ q hq_pos hq_sum n f ∈ U}
  constructor
  · intro hf U _ hnd hU
    have hWne : (closure U)ᶜ.Nonempty :=
      Set.nonempty_compl.mpr (fun hcl ↦ hnd (dense_iff_closure_eq.mpr hcl))
    have hWopen : IsOpen (closure U)ᶜ := isClosed_closure.isOpen_compl
    have hupper : Dynamics.upperNaturalDensity (S (closure U)ᶜ) = 1 :=
      hf (closure U)ᶜ hWne hWopen
    have hcompl : ProbabilityTheory.lowerAsymptoticDensity (S (closure U)ᶜ)ᶜ = 0 := by
      rw [ProbabilityTheory.lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity, hupper,
        sub_self]
    have hsub : S U ⊆ (S (closure U)ᶜ)ᶜ := fun n ⟨hn0, hnU⟩ hnc ↦
      hnc.2 (subset_closure hnU)
    exact le_antisymm
      ((ProbabilityTheory.lowerAsymptoticDensity_mono hsub).trans_eq hcompl)
      (ProbabilityTheory.lowerAsymptoticDensity_nonneg (S U))
  · intro H U ⟨ψ₀, hψ₀⟩ hU
    obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hU ψ₀ hψ₀
    obtain ⟨ψ₁, hne, _⟩ := exists_ne_dist_lt_L0Boundary T hT x₀ q hq_pos hq_sum ψ₀ 1 zero_lt_one
    have hdist_pos : 0 < dist ψ₁ ψ₀ := dist_pos.mpr hne
    let r : ℝ := min (R / 3) (dist ψ₁ ψ₀ / 2)
    have hr_pos : 0 < r := lt_min (by positivity) (half_pos hdist_pos)
    let W : Set (L0Boundary T hT x₀ q hq_pos hq_sum E) := {φ | r < dist φ ψ₀}
    have hWne : W.Nonempty :=
      ⟨ψ₁, (min_le_right (R / 3) (dist ψ₁ ψ₀ / 2)).trans_lt (half_lt_self hdist_pos)⟩
    have hWopen : IsOpen W :=
      (continuous_id.dist continuous_const).isOpen_preimage (Set.Ioi r) isOpen_Ioi
    have hWnd : ¬ Dense W := by
      intro hdense
      obtain ⟨φ, hφ_ball, hφW⟩ :=
        mem_closure_iff.mp (hdense ψ₀) (Metric.ball ψ₀ r) Metric.isOpen_ball
          (Metric.mem_ball_self hr_pos)
      exact (not_lt_of_ge (Metric.mem_ball.mp hφ_ball).le) hφW
    have hUW : Uᶜ ⊆ W := by
      intro φ hφU
      have hnot_ball : φ ∉ Metric.ball ψ₀ (2 * r) := fun hmem ↦
        hφU (hball (Metric.mem_ball.mpr ((Metric.mem_ball.mp hmem).trans_le
          (by linarith [min_le_left (R / 3) (dist ψ₁ ψ₀ / 2)]))))
      rw [Metric.mem_ball, not_lt] at hnot_ball
      change r < dist φ ψ₀
      linarith
    have hsub : (S U)ᶜ ⊆ S W ∪ {0} := by
      intro n hn
      rcases eq_or_ne n 0 with rfl | hn0
      · exact Or.inr rfl
      · exact Or.inl ⟨Nat.pos_of_ne_zero hn0, hUW fun hmem ↦ hn ⟨Nat.pos_of_ne_zero hn0, hmem⟩⟩
    have hfin : ((S W ∪ {0}) ∆ S W).Finite := by
      refine (Set.finite_singleton 0).subset fun n hn ↦ ?_
      rcases hn with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1.resolve_left h2
      · exact absurd (Or.inl h1) h2
    have hSW0 : ProbabilityTheory.lowerAsymptoticDensity (S W ∪ {0}) = 0 := by
      rw [ProbabilityTheory.lowerAsymptoticDensity_congr_symmDiff hfin]
      exact H W hWne hWnd hWopen
    have hcompl0 : ProbabilityTheory.lowerAsymptoticDensity (S U)ᶜ = 0 :=
      le_antisymm ((ProbabilityTheory.lowerAsymptoticDensity_mono hsub).trans_eq hSW0)
        (ProbabilityTheory.lowerAsymptoticDensity_nonneg (S U)ᶜ)
    rw [ProbabilityTheory.lowerAsymptoticDensity_compl_eq_one_sub_upperNaturalDensity] at hcompl0
    linarith

/-- The classes $U_{FM}(T, E)$ and $X(T, E)$ are disjoint whenever $E$ is a nontrivial
metrizable complex topological vector space. -/
theorem disjoint_isFrequentlyUniversal_isUpperDensityOne {E : Type*} [MetricSpace E]
    [AddCommGroup E] [Module ℂ E] [ContinuousAdd E] [ContinuousSMul ℂ E] [Nontrivial E] :
    Disjoint
      {f : V → E | IsFrequentlyUniversal T hT x₀ q hq_pos hq_sum f}
      {f : V → E | IsUpperDensityOne T hT x₀ q hq_pos hq_sum f} := by
  rw [Set.disjoint_left]
  intro f hfm hx
  let ψ₀ : L0Boundary T hT x₀ q hq_pos hq_sum E := 0
  obtain ⟨ψ₁, hne, _⟩ := exists_ne_dist_lt_L0Boundary T hT x₀ q hq_pos hq_sum ψ₀ 1 zero_lt_one
  let r : ℝ := dist ψ₁ ψ₀ / 2
  have hr_pos : 0 < r := half_pos (dist_pos.mpr hne)
  let U : Set (L0Boundary T hT x₀ q hq_pos hq_sum E) := Metric.ball ψ₁ r
  have hUne : U.Nonempty := ⟨ψ₁, Metric.mem_ball_self hr_pos⟩
  have hUopen : IsOpen U := Metric.isOpen_ball
  have hUnd : ¬ Dense U := by
    intro hdense
    obtain ⟨φ, hφ₀, hφ₁⟩ :=
      mem_closure_iff.mp (hdense ψ₀) (Metric.ball ψ₀ r) Metric.isOpen_ball
        (Metric.mem_ball_self hr_pos)
    have htri : dist ψ₁ ψ₀ ≤ dist ψ₁ φ + dist φ ψ₀ := dist_triangle ψ₁ φ ψ₀
    have h0 : dist φ ψ₀ < r := Metric.mem_ball.mp hφ₀
    have h1 : dist ψ₁ φ < r := by rw [dist_comm]; exact Metric.mem_ball.mp hφ₁
    dsimp only [r] at h0 h1
    linarith
  have hpos := hfm U hUne hUopen
  have hzero := (isUpperDensityOne_iff_forall_not_dense_isOpen T hT x₀ q hq_pos hq_sum f).mp
    hx U hUne hUnd hUopen
  linarith

end UniversalityClasses

end Papers.arxiv_2201_00268

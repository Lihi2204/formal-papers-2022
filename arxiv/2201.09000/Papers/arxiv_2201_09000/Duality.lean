/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Nguyen Huy Hung, Hoang Ngoc Tuan, and Nguyen Van Tuyen, "On approximate quasi Pareto solutions in
nonsmooth semi-infinite interval-valued vector optimization problems", arXiv:2201.09000 (v1;
Applicable Analysis, 2022, DOI: 10.1080/00036811.2022.2027385), https://arxiv.org/abs/2201.09000.
Original paper copyright (c) 2022 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 /
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
examples, and proofs translated and formalized in Lean 4 with counterexamples and amended
statements; no endorsement by the original authors is implied. See
README.md. -/

public import Papers.arxiv_2201_09000.Optimality

import PaperLib.Optimization.VariationalAnalysis.SecondOrderSubdifferential

/-!
# Approximate Mond–Weir Duality Theorems, Examples, and Benchmarks

Approximate Mond–Weir duality relations for nonsmooth semi-infinite interval-valued vector
optimization problems, together with worked examples, counterexamples, amended theorems, and a
nonsmooth 2D semi-infinite joint benchmark from Section 4 of Hung–Tuan–Tuyen (`arXiv:2201.09000v1`):

1. **Mond–Weir dual problem `(SIVD_{MW})`**: dual vector objective `mondWeirDualObj`,
   dual feasible set `mondWeirFeasibleSet` on the canonical product
   `H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)`, elementwise subgradient expansion, KKT bridges, and the
   four dual approximate quasi Pareto solution concepts (`IsDualType1QuasiPareto`,
   `IsDualType2QuasiPareto`, `IsDualType1QuasiWeakPareto`, `IsDualType2QuasiWeakPareto`) with
   their exact ($\mathcal{E} = 0$) specializations and inclusion hierarchy.
2. **Approximate weak duality (Theorem 4.1)**:
   `not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet` and
   `not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet` under `IsEpsPseudoQuasiGenConvexAt` and
   `IsStrictlyEpsPseudoQuasiGenConvexAt` at the dual point `y`.
3. **Weak-duality example (Example 4.2)**: direct computation of the shifted strict LU
   inequality (`ex3_zero_strictLt_at_one`), proof that the candidate at `yBar = 1` is not
   Mond–Weir dual feasible (`ex3_not_mem_mondWeirFeasibleSet`), and the translated cubic
   counterexample (`ex3RepairedObj`, `ex3_repaired_weak_duality_counterexample`) showing that weak
   duality fails without `IsEpsPseudoQuasiGenConvexAt`.
4. **Approximate strong duality (Theorem 4.3)**: unconditional KKT dual-feasibility lift
   (`exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto`), counterexample when generalized
   convexity is assumed only at `xBar` (`strong_duality_counterexample_at_xBar_only`), and the
   strong-duality theorems over `mondWeirFeasibleSet` and `Ω`
   (`exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto`,
   `exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto`, and their `Ω`-wide corollaries).
5. **Converse-like duality (Theorem 4.4)**: `isType2QuasiWeakPareto_of_mem_mondWeirFeasibleSet` and
   `isType1QuasiPareto_of_mem_mondWeirFeasibleSet`.
6. **Intended-domain joint non-vacuity benchmark**: `benchmarkObj`, `benchmarkConstr`,
   `benchmarkOmega`, `benchmarkEps`, and `benchmark_joint_optimality_and_duality` on
   `EuclideanSpace ℝ (Fin 2)` with two nonsmooth strictly convex non-degenerate interval objectives
   and an uncountable semi-infinite constraint family over `Set.Icc (0 : ℝ) 1`.

## Main declarations

- `Papers.arxiv_2201_09000.mondWeirDualObj`, `Papers.arxiv_2201_09000.mondWeirFeasibleSet`,
  `Papers.arxiv_2201_09000.mem_mondWeirFeasibleSet_iff_exists`,
  `Papers.arxiv_2201_09000.mem_mondWeirFeasibleSet_of_isKKTMultiplierAt`,
  `Papers.arxiv_2201_09000.isKKTMultiplierAt_of_mem_mondWeirFeasibleSet`.
- `Papers.arxiv_2201_09000.IsDualType1QuasiPareto`,
  `Papers.arxiv_2201_09000.IsDualType2QuasiPareto`,
  `Papers.arxiv_2201_09000.IsDualType1QuasiWeakPareto`,
  `Papers.arxiv_2201_09000.IsDualType2QuasiWeakPareto`.
- `Papers.arxiv_2201_09000.not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet`,
  `Papers.arxiv_2201_09000.not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet`.
- `Papers.arxiv_2201_09000.ex3Obj`, `Papers.arxiv_2201_09000.ex3Eps`,
  `Papers.arxiv_2201_09000.ex3_zero_strictLt_at_one`,
  `Papers.arxiv_2201_09000.ex3_not_mem_mondWeirFeasibleSet`,
  `Papers.arxiv_2201_09000.ex3RepairedObj`,
  `Papers.arxiv_2201_09000.ex3_repaired_weak_duality_counterexample`.
- `Papers.arxiv_2201_09000.exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto`,
  `Papers.arxiv_2201_09000.strongDualityCounterFL`,
  `Papers.arxiv_2201_09000.strongDualityCounterObj`,
  `Papers.arxiv_2201_09000.strongDualityCounterEps`,
  `Papers.arxiv_2201_09000.strong_duality_counterexample_at_xBar_only`,
  `Papers.arxiv_2201_09000.exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto`,
  `Papers.arxiv_2201_09000.exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto`,
  `Papers.arxiv_2201_09000.exists_isDualType2QuasiWeakPareto_of_genConvex_on`,
  `Papers.arxiv_2201_09000.exists_isDualType1QuasiPareto_of_strictGenConvex_on`.
- `Papers.arxiv_2201_09000.isType2QuasiWeakPareto_of_mem_mondWeirFeasibleSet`,
  `Papers.arxiv_2201_09000.isType1QuasiPareto_of_mem_mondWeirFeasibleSet`.
- `Papers.arxiv_2201_09000.benchmarkOmega`, `Papers.arxiv_2201_09000.benchmarkConstr`,
  `Papers.arxiv_2201_09000.benchmarkObj`, `Papers.arxiv_2201_09000.benchmarkEps`,
  `Papers.arxiv_2201_09000.benchmark_joint_optimality_and_duality`.

## Source correspondence

Anchored to `arXiv:2201.09000v1` (Section 4):

- Dual problem `(SIVD_{MW})`: `mondWeirDualObj`, `mondWeirFeasibleSet`,
  `mem_mondWeirFeasibleSet_iff_exists`, `mem_mondWeirFeasibleSet_of_isKKTMultiplierAt`,
  `isKKTMultiplierAt_of_mem_mondWeirFeasibleSet`, `IsDualType1QuasiPareto`,
  `IsDualType2QuasiPareto`, `IsDualType1QuasiWeakPareto`, `IsDualType2QuasiWeakPareto`, and
  their inclusion hierarchy and exact specializations.
- Theorem 4.1 (`ε`-weak duality): `not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet`,
  `not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet`.
- Example 4.2: `ex3Obj`, `ex3Eps`, `ex3_zero_strictLt_at_one`,
  `ex3_not_mem_mondWeirFeasibleSet`, `ex3RepairedObj`,
  `ex3_repaired_weak_duality_counterexample`.
- Theorem 4.3 (`ε`-strong duality):
  `exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto`, `strongDualityCounterFL`,
  `strongDualityCounterObj`, `strongDualityCounterEps`,
  `strong_duality_counterexample_at_xBar_only`,
  `exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto`,
  `exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto`,
  `exists_isDualType2QuasiWeakPareto_of_genConvex_on`,
  `exists_isDualType1QuasiPareto_of_strictGenConvex_on`.
- Theorem 4.4 (converse-like duality): `isType2QuasiWeakPareto_of_mem_mondWeirFeasibleSet`,
  `isType1QuasiPareto_of_mem_mondWeirFeasibleSet`.
-/

public section

open Filter Set VariationalAnalysis
open scoped Topology NNReal Pointwise InnerProductSpace

namespace Papers.arxiv_2201_09000

/-! ### Private Helpers -/

private lemma continuous_of_forall_isLocallyLipschitzAt {H : Type*} [SeminormedAddCommGroup H]
    {φ : H → ℝ} (hφ : ∀ x, IsLocallyLipschitzAt φ x) : Continuous φ :=
  continuous_iff_continuousAt.2 fun x ↦ (hφ x).continuousAt

private lemma isLocallyLipschitzAt_const_local {E : Type*} [SeminormedAddCommGroup E] (c : ℝ)
    (x : E) : IsLocallyLipschitzAt (fun _ : E ↦ c) x :=
  ⟨0, le_rfl, Set.univ, univ_mem, fun _ _ _ _ ↦ by simp⟩

private lemma isLocallyLipschitzAt_const_mul_local {E : Type*} [SeminormedAddCommGroup E]
    {φ : E → ℝ} {x : E} (c : ℝ) (hφ : IsLocallyLipschitzAt φ x) :
    IsLocallyLipschitzAt (fun z ↦ c * φ z) x := by
  obtain ⟨K, hK, U, hU, hlip⟩ := hφ
  refine ⟨|c| * K, by positivity, U, hU, fun y hy z hz ↦ ?_⟩
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

private lemma isLocallyLipschitzAt_of_contDiffAt_local {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {φ : H → ℝ} {x : H} (hφ : ContDiffAt ℝ 1 φ x) :
    IsLocallyLipschitzAt φ x :=
  locallyLipschitzAt_iff_isLocallyLipschitzAt.1 hφ.locallyLipschitzAt

private lemma innerLimitingSubdiff_sub_const_local {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (φ : H → ℝ) (c : ℝ) (xBar : H) :
    innerLimitingSubdiff (fun z ↦ ((φ z - c : ℝ) : EReal)) xBar =
      innerLimitingSubdiff (fun z ↦ (φ z : EReal)) xBar := by
  ext v
  have hfun : (fun z ↦ ((φ z - c : ℝ) : EReal)) =
      fun z ↦ (φ z : EReal) + ((-c : ℝ) : EReal) := funext fun z ↦ by
    simp [sub_eq_add_neg, EReal.coe_add]
  rw [mem_innerLimitingSubdiff_iff, mem_innerLimitingSubdiff_iff, hfun]
  have hd : ContDiffAt ℝ 1 (fun _ : H ↦ -c) xBar := contDiffAt_const
  have h1 := mem_limitingSubdiff_add_coe_iff_of_contDiffAt (φ := fun z ↦ (φ z : EReal)) hd
    (ξ := innerSL ℝ v)
  rwa [(hasFDerivAt_const (-c) xBar).fderiv, sub_zero] at h1

private lemma innerLimitingSubdiff_real_eq_singleton_of_contDiffAt
    {φ : ℝ → ℝ} {x d : ℝ} (hc : ContDiffAt ℝ 1 φ x) (hd : HasDerivAt φ d x) :
    innerLimitingSubdiff (fun z : ℝ ↦ (φ z : EReal)) x = {d} := by
  rw [innerLimitingSubdiff_coe_eq_singleton_gradient_of_contDiffAt hc]
  have hg : HasGradientAt φ d x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    exact hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by
      simp [mul_comm])
  rw [hg.gradient]

private lemma mem_support_coe_pos {T : Type*} {μ : T →₀ ℝ≥0} {t : T} (ht : t ∈ μ.support) :
    (0 : ℝ) < (μ t : ℝ) :=
  NNReal.coe_pos.2 (pos_iff_ne_zero.2 (Finsupp.mem_support_iff.1 ht))

private lemma ex2Constr_apply (t : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    ex2Constr t x = -(t : ℝ) * x := rfl

private lemma isLocallyLipschitzAt_ex2Constr (t : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    IsLocallyLipschitzAt (ex2Constr t) x :=
  ⟨|(t : ℝ)|, abs_nonneg _, Set.univ, univ_mem, fun y _ z _ ↦ by
    simp only [ex2Constr_apply, Real.norm_eq_abs]
    rw [show -(t : ℝ) * y - -(t : ℝ) * z = -(t : ℝ) * (y - z) by ring, abs_mul, abs_neg]⟩

private lemma innerLimitingSubdiff_ex2Constr (t : Set.Icc (0 : ℝ) 1) (x : ℝ) :
    innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) x = {-(t : ℝ)} := by
  have hc : ContDiffAt ℝ 1 (ex2Constr t) x :=
    (contDiff_const.mul contDiff_id).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z ↦ ex2Constr_apply t z)
  have hd : HasDerivAt (ex2Constr t) (-(t : ℝ)) x := by
    simpa [ex2Constr_apply] using
      ((hasDerivAt_id x).const_mul (-(t : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ ex2Constr_apply t z)
  exact innerLimitingSubdiff_real_eq_singleton_of_contDiffAt hc hd

private lemma ex2_feasibleSet_eq_Ici :
    feasibleSet (Set.univ : Set ℝ) ex2Constr = Set.Ici 0 := by
  ext x
  simp only [mem_feasibleSet_iff, Set.mem_univ, true_and, Set.mem_Ici, ex2Constr_apply]
  exact ⟨fun h ↦ by have h1 := h ⟨1, by norm_num⟩; norm_num at h1; linarith,
    fun hx t ↦ by nlinarith [t.2.1]⟩

private lemma ex2Constr_isLimitingCQAt_zero : IsLimitingCQAt ex2Constr Set.univ 0 := by
  rw [isLimitingCQAt_def, ex2_feasibleSet_eq_Ici, innerLimitingNormalCone_univ]
  intro v hv
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl),
    mem_frechetNormalCone_iff_of_convex (convex_Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)] at hv
  have hv_le : v ≤ 0 := by
    have h1 := hv 1 (Set.mem_Ici.2 zero_le_one)
    simpa [innerSL_apply_apply] using h1
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let μ : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0 := Finsupp.single t₁ (-v).toNNReal
  refine Set.mem_add.2 ⟨v, Set.mem_iUnion₂.2 ⟨μ, mem_activeMultipliers_iff.2 fun t ↦ ?_, ?_⟩,
    0, Set.mem_singleton 0, add_zero v⟩
  · simp [ex2Constr_apply]
  · refine mem_subdiffConicSum_iff.2 ⟨fun t ↦ -(t : ℝ), fun t _ ↦ ?_, ?_⟩
    · rw [innerLimitingSubdiff_ex2Constr]; exact Set.mem_singleton _
    · by_cases hv0 : v = 0
      · subst hv0; simp [μ]
      · have hv_neg : 0 < -v := neg_pos.2 (lt_of_le_of_ne hv_le hv0)
        have hsup : μ.support = {t₁} := by
          ext s; simp [μ, (Real.toNNReal_pos.2 hv_neg).ne']
        rw [hsup, Finset.sum_singleton]
        simp only [μ, Finsupp.single_eq_same, Real.coe_toNNReal (-v) hv_neg.le,
          smul_eq_mul, t₁]
        ring

/-! ### Mond–Weir Dual Objective, Feasible Set, and Approximate Dual Pareto Solutions -/

section DualProblem

/-- Mond–Weir dual vector objective `L(y, λ^L, λ^U, μ) = f(y)`. -/
@[expose, nolint defsWithUnderscore]
def mondWeirDualObj {H ι T : Type*} (f : ι → H → NonemptyInterval ℝ)
    (p : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) : ι → NonemptyInterval ℝ :=
  fun i ↦ f i p.1

/-- Definitional unfolding of `Papers.arxiv_2201_09000.mondWeirDualObj`. -/
theorem mondWeirDualObj_def {H ι T : Type*} (f : ι → H → NonemptyInterval ℝ)
    (p : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :
    mondWeirDualObj f p = fun i ↦ f i p.1 := rfl

@[simp, grind =]
theorem mondWeirDualObj_apply {H ι T : Type*} (f : ι → H → NonemptyInterval ℝ)
    (p : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) (i : ι) :
    mondWeirDualObj f p i = f i p.1 := rfl

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Feasible set `F_{MW}` of the approximate Mond–Weir dual problem. -/
@[expose, nolint defsWithUnderscore]
def mondWeirFeasibleSet [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) :
    Set (H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :=
  {p | p.1 ∈ Ω ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 ≤ p.2.2.1 i) ∧
    (∑ i, (p.2.1 i + p.2.2.1 i) = 1) ∧ (∀ t, 0 ≤ (p.2.2.2 t : ℝ) * g t p.1) ∧
    (0 : H) ∈
      (∑ i,
        (p.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) p.1 +
         p.2.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) p.1)) +
      subdiffConicSum g p.1 p.2.2.2 +
      (∑ i, (p.2.1 i * (ε i).snd + p.2.2.1 i * (ε i).fst)) • Metric.closedBall (0 : H) 1 +
      innerLimitingNormalCone Ω p.1}

/-- Definitional unfolding of `Papers.arxiv_2201_09000.mondWeirFeasibleSet`. -/
theorem mondWeirFeasibleSet_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ) :
    mondWeirFeasibleSet f g Ω ε =
      {p | p.1 ∈ Ω ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 ≤ p.2.2.1 i) ∧
        (∑ i, (p.2.1 i + p.2.2.1 i) = 1) ∧ (∀ t, 0 ≤ (p.2.2.2 t : ℝ) * g t p.1) ∧
        (0 : H) ∈
          (∑ i,
            (p.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) p.1 +
             p.2.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) p.1)) +
          subdiffConicSum g p.1 p.2.2.2 +
          (∑ i, (p.2.1 i * (ε i).snd + p.2.2.1 i * (ε i).fst)) • Metric.closedBall (0 : H) 1 +
          innerLimitingNormalCone Ω p.1} := rfl

@[simp, grind =]
theorem mem_mondWeirFeasibleSet_iff [Fintype ι] {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {p : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)} :
    p ∈ mondWeirFeasibleSet f g Ω ε ↔
      p.1 ∈ Ω ∧ (∀ i, 0 ≤ p.2.1 i) ∧ (∀ i, 0 ≤ p.2.2.1 i) ∧
      (∑ i, (p.2.1 i + p.2.2.1 i) = 1) ∧ (∀ t, 0 ≤ (p.2.2.2 t : ℝ) * g t p.1) ∧
      (0 : H) ∈
        (∑ i,
          (p.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) p.1 +
           p.2.2.1 i • innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) p.1)) +
        subdiffConicSum g p.1 p.2.2.2 +
        (∑ i, (p.2.1 i * (ε i).snd + p.2.2.1 i * (ε i).fst)) • Metric.closedBall (0 : H) 1 +
        innerLimitingNormalCone Ω p.1 := Iff.rfl

/-- Elementwise subgradient expansion of `mondWeirFeasibleSet` when each constraint `g t` is
locally Lipschitz at `y`. -/
theorem mem_mondWeirFeasibleSet_iff_exists [FiniteDimensional ℝ H] [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hg : ∀ t, IsLocallyLipschitzAt (g t) y) :
    (y, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε ↔
      y ∈ Ω ∧ (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ (∑ i, (lamL i + lamU i) = 1) ∧
      (∀ t, 0 ≤ (μ t : ℝ) * g t y) ∧
      ∃ (zL zU : ι → H) (xStar : T → H) (bStar ωStar : H),
        (∀ i, zL i ∈ innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) y) ∧
        (∀ i, zU i ∈ innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) y) ∧
        (∀ t, xStar t ∈ innerLimitingSubdiff (fun z ↦ (g t z : EReal)) y) ∧
        bStar ∈ Metric.closedBall (0 : H) 1 ∧
        ωStar ∈ innerLimitingNormalCone Ω y ∧
        (∑ i, (lamL i • zL i + lamU i • zU i)) + (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
          (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar = 0 := by
  let g₀ : T → H → ℝ := fun t z ↦ g t z - g t y
  have hg₀_lip : ∀ t, IsLocallyLipschitzAt (g₀ t) y := fun t ↦
    (hg t).add (isLocallyLipschitzAt_const_local (-g t y) y)
  have hsub_g₀ : ∀ t,
      innerLimitingSubdiff (fun z ↦ (g₀ t z : EReal)) y =
        innerLimitingSubdiff (fun z ↦ (g t z : EReal)) y := fun t ↦
    innerLimitingSubdiff_sub_const_local (g t) (g t y) y
  have hconic : subdiffConicSum g₀ y μ = subdiffConicSum g y μ := by
    simp_rw [subdiffConicSum_def, hsub_g₀]
  have hact₀ : μ ∈ activeMultipliers g₀ y := mem_activeMultipliers_iff.2 fun t ↦ by
    simp [g₀]
  have hkkt_iff := isKKTMultiplierAt_iff_exists (f := f) (g := g₀) (Ω := Ω) (ε := ε)
    (xBar := y) (lamL := lamL) (lamU := lamU) (μ := μ) hg₀_lip
  rw [isKKTMultiplierAt_def, hconic] at hkkt_iff
  simp_rw [hsub_g₀] at hkkt_iff
  rw [mem_mondWeirFeasibleSet_iff]
  constructor
  · rintro ⟨hy, hlamL, hlamU, hsum, hμg, hmem⟩
    have hkkt :
        (∀ i, 0 ≤ lamL i) ∧ (∀ i, 0 ≤ lamU i) ∧ (∑ i, (lamL i + lamU i) = 1) ∧
          μ ∈ activeMultipliers g₀ y ∧
          ∃ (zL zU : ι → H) (xStar : T → H) (bStar ωStar : H),
            (∀ i, zL i ∈ innerLimitingSubdiff (fun z ↦ ((f i z).fst : EReal)) y) ∧
            (∀ i, zU i ∈ innerLimitingSubdiff (fun z ↦ ((f i z).snd : EReal)) y) ∧
            (∀ t, xStar t ∈ innerLimitingSubdiff (fun z ↦ (g t z : EReal)) y) ∧
            bStar ∈ Metric.closedBall (0 : H) 1 ∧
            ωStar ∈ innerLimitingNormalCone Ω y ∧
            (∑ i, (lamL i • zL i + lamU i • zU i)) +
              (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
              (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar = 0 :=
      hkkt_iff.1 ⟨hlamL, hlamU, hsum, hact₀, hmem⟩
    exact ⟨hy, hlamL, hlamU, hsum, hμg, hkkt.2.2.2.2⟩
  · rintro ⟨hy, hlamL, hlamU, hsum, hμg, hex⟩
    have hmem := (hkkt_iff.2 ⟨hlamL, hlamU, hsum, hact₀, hex⟩).2.2.2.2
    exact ⟨hy, hlamL, hlamU, hsum, hμg, hmem⟩

/-- Any KKT point `y ∈ Ω` lifts directly to the Mond–Weir dual feasible set `mondWeirFeasibleSet`.
-/
theorem mem_mondWeirFeasibleSet_of_isKKTMultiplierAt [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hy : y ∈ Ω) (hkkt : IsKKTMultiplierAt f g Ω ε y lamL lamU μ) :
    (y, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε := by
  rcases (isKKTMultiplierAt_def f g Ω ε y lamL lamU μ).1 hkkt with
    ⟨hlamL, hlamU, hsum, hact, hmem⟩
  exact mem_mondWeirFeasibleSet_iff.2 ⟨hy, hlamL, hlamU, hsum, fun t ↦ by
    rw [(mem_activeMultipliers_iff.1 hact) t], hmem⟩

/-- Any Mond–Weir dual-feasible point whose spatial coordinate is primal feasible satisfies
complementary slackness and the KKT multiplier condition. -/
theorem isKKTMultiplierAt_of_mem_mondWeirFeasibleSet [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hy : y ∈ feasibleSet Ω g) (hp : (y, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε) :
    IsKKTMultiplierAt f g Ω ε y lamL lamU μ ∧ μ ∈ activeMultipliers g y := by
  rcases mem_mondWeirFeasibleSet_iff.1 hp with ⟨_, hlamL, hlamU, hsum, hμg, hmem⟩
  have hact : μ ∈ activeMultipliers g y := mem_activeMultipliers_iff.2 fun t ↦
    le_antisymm (mul_nonpos_of_nonneg_of_nonpos (μ t).coe_nonneg
      ((mem_feasibleSet_iff.1 hy).2 t)) (hμg t)
  exact ⟨(isKKTMultiplierAt_def f g Ω ε y lamL lamU μ).2
    ⟨hlamL, hlamU, hsum, hact, hmem⟩, hact⟩

/-- Type-1 `ε`-quasi Pareto solution of the Mond–Weir dual problem. -/
@[nolint defsWithUnderscore]
def IsDualType1QuasiPareto [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) : Prop :=
  pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
    VectorIntervalPreceq (mondWeirDualObj f pBar)
      (fun i ↦ mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsDualType1QuasiPareto`. -/
theorem isDualType1QuasiPareto_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :
    IsDualType1QuasiPareto f g Ω ε pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
        VectorIntervalPreceq (mondWeirDualObj f pBar)
          (fun i ↦ mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i)) := Iff.rfl

/-- Type-2 `ε`-quasi Pareto solution of the Mond–Weir dual problem. -/
@[nolint defsWithUnderscore]
def IsDualType2QuasiPareto [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) : Prop :=
  pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
    (∀ i, IntervalLE (mondWeirDualObj f pBar i)
        (mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i))) ∧
      ∃ k, IntervalStrictLt (mondWeirDualObj f pBar k)
        (mondWeirDualObj f p k - intervalSMul ‖p.1 - pBar.1‖ (ε k))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsDualType2QuasiPareto`. -/
theorem isDualType2QuasiPareto_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :
    IsDualType2QuasiPareto f g Ω ε pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
        (∀ i, IntervalLE (mondWeirDualObj f pBar i)
            (mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i))) ∧
          ∃ k, IntervalStrictLt (mondWeirDualObj f pBar k)
            (mondWeirDualObj f p k - intervalSMul ‖p.1 - pBar.1‖ (ε k)) := Iff.rfl

/-- Type-1 `ε`-quasi-weakly Pareto solution of the Mond–Weir dual problem. -/
@[nolint defsWithUnderscore]
def IsDualType1QuasiWeakPareto [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) : Prop :=
  pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
    ∀ i, IntervalLt (mondWeirDualObj f pBar i)
      (mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsDualType1QuasiWeakPareto`. -/
theorem isDualType1QuasiWeakPareto_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ)
    (g : T → H → ℝ) (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :
    IsDualType1QuasiWeakPareto f g Ω ε pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
        ∀ i, IntervalLt (mondWeirDualObj f pBar i)
          (mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i)) := Iff.rfl

/-- Type-2 `ε`-quasi-weakly Pareto solution of the Mond–Weir dual problem. -/
@[nolint defsWithUnderscore]
def IsDualType2QuasiWeakPareto [Fintype ι] (f : ι → H → NonemptyInterval ℝ) (g : T → H → ℝ)
    (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) : Prop :=
  pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
    VectorIntervalStrict (mondWeirDualObj f pBar)
      (fun i ↦ mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i))

/-- Definitional unfolding of `Papers.arxiv_2201_09000.IsDualType2QuasiWeakPareto`. -/
theorem isDualType2QuasiWeakPareto_def [Fintype ι] (f : ι → H → NonemptyInterval ℝ)
    (g : T → H → ℝ) (Ω : Set H) (ε : ι → NonemptyInterval ℝ)
    (pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)) :
    IsDualType2QuasiWeakPareto f g Ω ε pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω ε ∧ ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω ε,
        VectorIntervalStrict (mondWeirDualObj f pBar)
          (fun i ↦ mondWeirDualObj f p i - intervalSMul ‖p.1 - pBar.1‖ (ε i)) := Iff.rfl

/-- Exact (`ε = 0`) specialization for dual type-1 quasi Pareto optimality. -/
theorem isDualType1QuasiPareto_zero_iff [Fintype ι] {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)} :
    IsDualType1QuasiPareto f g Ω (fun _ ↦ 0) pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω (fun _ ↦ 0) ∧
        ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω (fun _ ↦ 0),
          VectorIntervalPreceq (mondWeirDualObj f pBar) (mondWeirDualObj f p) := by
  simp [isDualType1QuasiPareto_def]

/-- Exact (`ε = 0`) specialization for dual type-2 quasi-weakly Pareto optimality. -/
theorem isDualType2QuasiWeakPareto_zero_iff [Fintype ι] {f : ι → H → NonemptyInterval ℝ}
    {g : T → H → ℝ} {Ω : Set H} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)} :
    IsDualType2QuasiWeakPareto f g Ω (fun _ ↦ 0) pBar ↔
      pBar ∈ mondWeirFeasibleSet f g Ω (fun _ ↦ 0) ∧
        ¬ ∃ p ∈ mondWeirFeasibleSet f g Ω (fun _ ↦ 0),
          VectorIntervalStrict (mondWeirDualObj f pBar) (mondWeirDualObj f p) := by
  simp [isDualType2QuasiWeakPareto_def]

/-- Dual inclusion: type-1 implies type-2 quasi Pareto optimality. -/
theorem IsDualType1QuasiPareto.isDualType2QuasiPareto [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)}
    (h : IsDualType1QuasiPareto f g Ω ε pBar) :
    IsDualType2QuasiPareto f g Ω ε pBar :=
  ⟨h.1, fun ⟨p, hp, hle, k, hk⟩ ↦ h.2 ⟨p, hp, hle, k, hk.intervalLt⟩⟩

/-- Dual inclusion: type-2 quasi Pareto implies type-2 quasi-weakly Pareto optimality when `ι` is
nonempty. -/
theorem IsDualType2QuasiPareto.isDualType2QuasiWeakPareto [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)}
    (h : IsDualType2QuasiPareto f g Ω ε pBar) :
    IsDualType2QuasiWeakPareto f g Ω ε pBar :=
  ⟨h.1, fun ⟨p, hp, hlt⟩ ↦
    h.2 ⟨p, hp, fun i ↦ (hlt i).intervalLt.intervalLE, Classical.arbitrary ι,
      hlt (Classical.arbitrary ι)⟩⟩

/-- Dual inclusion: type-1 quasi Pareto implies type-1 quasi-weakly Pareto optimality when `ι` is
nonempty. -/
theorem IsDualType1QuasiPareto.isDualType1QuasiWeakPareto [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)}
    (h : IsDualType1QuasiPareto f g Ω ε pBar) :
    IsDualType1QuasiWeakPareto f g Ω ε pBar :=
  ⟨h.1, fun ⟨p, hp, hlt⟩ ↦
    h.2 ⟨p, hp, fun i ↦ (hlt i).intervalLE, Classical.arbitrary ι, hlt (Classical.arbitrary ι)⟩⟩

/-- Dual inclusion: type-1 quasi-weakly Pareto implies type-2 quasi-weakly Pareto optimality. -/
theorem IsDualType1QuasiWeakPareto.isDualType2QuasiWeakPareto [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {pBar : H × (ι → ℝ) × (ι → ℝ) × (T →₀ ℝ≥0)}
    (h : IsDualType1QuasiWeakPareto f g Ω ε pBar) :
    IsDualType2QuasiWeakPareto f g Ω ε pBar :=
  ⟨h.1, fun ⟨p, hp, hlt⟩ ↦ h.2 ⟨p, hp, fun i ↦ (hlt i).intervalLt⟩⟩

end DualProblem

/-! ### Approximate Weak Duality (Theorem 4.1) -/

section WeakDuality

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
private lemma weak_duality_contradiction [Fintype ι]
    {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {x y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    {zL zU : ι → H} {xStar : T → H} {bStar ωStar ν : H}
    (hlamL : ∀ i, 0 ≤ lamL i) (hlamU : ∀ i, 0 ≤ lamU i)
    (hlam_sum : ∑ i, (lamL i + lamU i) = 1)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hbStar : bStar ∈ Metric.closedBall (0 : H) 1)
    (hωStar : ωStar ∈ innerLimitingNormalCone Ω y)
    (hsum0 : (∑ i, (lamL i • zL i + lamU i • zU i)) +
      (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
      (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar = 0)
    (hν_pol : ν ∈ Metric.polarCone (innerLimitingNormalCone Ω y))
    (hL_neg : ∀ i, ⟪zL i, ν⟫_ℝ < -(ε i).snd * ‖x - y‖)
    (hU_neg : ∀ i, ⟪zU i, ν⟫_ℝ < -(ε i).fst * ‖x - y‖)
    (hg_le : ∀ t ∈ μ.support, ⟪xStar t, ν⟫_ℝ ≤ 0)
    (hball : ∀ b ∈ Metric.closedBall (0 : H) 1, ⟪b, ν⟫_ℝ ≤ ‖x - y‖) : False := by
  have hex_pos : ∃ k : ι, 0 < lamL k ∨ 0 < lamU k := by
    by_contra! hall0
    have h0 : ∑ i : ι, (lamL i + lamU i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
      linarith [hlamL i, (hall0 i).1, hlamU i, (hall0 i).2]
    linarith
  obtain ⟨k, hk_pos⟩ := hex_pos
  have hobj_lt : ∑ i : ι, (lamL i * ⟪zL i, ν⟫_ℝ + lamU i * ⟪zU i, ν⟫_ℝ) <
      -∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - y‖ := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_lt_sum (fun i _ ↦ by nlinarith [hlamL i, hlamU i, hL_neg i, hU_neg i])
      ⟨k, Finset.mem_univ k, ?_⟩
    rcases hk_pos with hkL | hkU
    · nlinarith [hkL, hlamU k, hL_neg k, hU_neg k]
    · nlinarith [hlamL k, hkU, hL_neg k, hU_neg k]
  have hcon_le : ∑ t ∈ μ.support, (μ t : ℝ) * ⟪xStar t, ν⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun t ht ↦ mul_nonpos_of_nonneg_of_nonpos (μ t).coe_nonneg (hg_le t ht)
  have hcoef_nn : 0 ≤ ∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg
      (mul_nonneg (hlamL i) ((hε i).trans (ε i).fst_le_snd)) (mul_nonneg (hlamU i) (hε i))
  have hb_le : (∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst)) * ⟪bStar, ν⟫_ℝ ≤
      ∑ i : ι, (lamL i * (ε i).snd + lamU i * (ε i).fst) * ‖x - y‖ := by
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_left (hball bStar hbStar) hcoef_nn
  have hω_nonpos : ⟪ωStar, ν⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]
    exact (Metric.mem_polarCone_iff.1 hν_pol) ωStar hωStar
  have htot_zero : ⟪(∑ i, (lamL i • zL i + lamU i • zU i)) +
      (∑ t ∈ μ.support, (μ t : ℝ) • xStar t) +
      (∑ i, (lamL i * (ε i).snd + lamU i * (ε i).fst)) • bStar + ωStar, ν⟫_ℝ = 0 := by
    rw [hsum0, inner_zero_left]
  simp only [inner_add_left, sum_inner, real_inner_smul_left] at htot_zero
  linarith

/-- **Approximate weak duality (Part i)**: under `IsEpsPseudoQuasiGenConvexAt` at a dual-feasible
point `(y, lamL, lamU, μ)` with locally Lipschitz constraints `g t` at `y`, no primal feasible `x`
can strictly dominate the shifted dual objective `f(y) - ε ‖x - y‖` in the `VectorIntervalStrict`
order. -/
theorem not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {x y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hx : x ∈ feasibleSet Ω g)
    (hp : (y, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) y)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hconv : IsEpsPseudoQuasiGenConvexAt f g Ω ε y) :
    ¬ VectorIntervalStrict (fun i ↦ f i x)
      (fun i ↦ mondWeirDualObj f (y, lamL, lamU, μ) i - intervalSMul ‖x - y‖ (ε i)) := by
  classical
  intro hstrict
  rcases (mem_mondWeirFeasibleSet_iff_exists hg).1 hp with
    ⟨_, hlamL, hlamU, hlam_sum, hμg, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  have hxF := (mem_feasibleSet_iff.1 hx)
  obtain ⟨ν, hν_pol, hL_imp, hU_imp, hg_imp, hball⟩ :=
    (isEpsPseudoQuasiGenConvexAt_def f g Ω ε y).1 hconv x hxF.1 zL zU xStar hzL hzU hxStar
  have hL_neg : ∀ i, ⟪zL i, ν⟫_ℝ < -(ε i).snd * ‖x - y‖ := fun i ↦ by
    have hst := (intervalStrictLt_iff.1 (vectorIntervalStrict_iff.1 hstrict i)).1
    rw [mondWeirDualObj_apply, NonemptyInterval.fst_sub,
      snd_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hst
    by_contra! hge
    linarith [hL_imp i (by linarith)]
  have hU_neg : ∀ i, ⟪zU i, ν⟫_ℝ < -(ε i).fst * ‖x - y‖ := fun i ↦ by
    have hst := (intervalStrictLt_iff.1 (vectorIntervalStrict_iff.1 hstrict i)).2
    rw [mondWeirDualObj_apply, NonemptyInterval.snd_sub,
      fst_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hst
    by_contra! hge
    linarith [hU_imp i (by linarith)]
  have hg_le : ∀ t ∈ μ.support, ⟪xStar t, ν⟫_ℝ ≤ 0 := fun t ht ↦ by
    have hgy_nn : 0 ≤ g t y := nonneg_of_mul_nonneg_right (hμg t) (mem_support_coe_pos ht)
    exact hg_imp t ((hxF.2 t).trans hgy_nn)
  exact weak_duality_contradiction hlamL hlamU hlam_sum hε hbStar hωStar hsum0 hν_pol
    hL_neg hU_neg hg_le hball

/-- **Approximate weak duality (Part ii)**: under `IsStrictlyEpsPseudoQuasiGenConvexAt` at a
dual-feasible point `(y, lamL, lamU, μ)` with locally Lipschitz constraints `g t` at `y`, no primal
feasible `x` can dominate the shifted dual objective `f(y) - ε ‖x - y‖` in the
`VectorIntervalPreceq` order. -/
theorem not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {x y : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hx : x ∈ feasibleSet Ω g)
    (hp : (y, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) y)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hconv : IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε y) :
    ¬ VectorIntervalPreceq (fun i ↦ f i x)
      (fun i ↦ mondWeirDualObj f (y, lamL, lamU, μ) i - intervalSMul ‖x - y‖ (ε i)) := by
  classical
  rintro ⟨hle_all, k₀, hk₀⟩
  have hne : x ≠ y := fun hxeq ↦ by
    subst hxeq
    simp [sub_self] at hk₀
  rcases (mem_mondWeirFeasibleSet_iff_exists hg).1 hp with
    ⟨_, hlamL, hlamU, hlam_sum, hμg, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  have hxF := (mem_feasibleSet_iff.1 hx)
  obtain ⟨ν, hν_pol, hL_imp, hU_imp, hg_imp, hball⟩ :=
    (isStrictlyEpsPseudoQuasiGenConvexAt_def f g Ω ε y).1 hconv x ⟨hxF.1, hne⟩
      zL zU xStar hzL hzU hxStar
  have hL_neg : ∀ i, ⟪zL i, ν⟫_ℝ < -(ε i).snd * ‖x - y‖ := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).1
    simp only [mondWeirDualObj_apply, NonemptyInterval.fst_sub,
      snd_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hge
    linarith [hL_imp i (by linarith)]
  have hU_neg : ∀ i, ⟪zU i, ν⟫_ℝ < -(ε i).fst * ‖x - y‖ := fun i ↦ by
    have hle := (intervalLE_iff.1 (hle_all i)).2
    simp only [mondWeirDualObj_apply, NonemptyInterval.snd_sub,
      fst_intervalSMul_of_nonneg (norm_nonneg _), mul_comm] at hle
    by_contra! hge
    linarith [hU_imp i (by linarith)]
  have hg_le : ∀ t ∈ μ.support, ⟪xStar t, ν⟫_ℝ ≤ 0 := fun t ht ↦ by
    have hgy_nn : 0 ≤ g t y := nonneg_of_mul_nonneg_right (hμg t) (mem_support_coe_pos ht)
    exact hg_imp t ((hxF.2 t).trans hgy_nn)
  exact weak_duality_contradiction hlamL hlamU hlam_sum hε hbStar hωStar hsum0 hν_pol
    hL_neg hU_neg hg_le hball

end WeakDuality

/-! ### Weak Duality Example (Example 4.2): Non-Feasibility and Repaired Witness -/

section Example3

/-- Cubic interval objective `f(x) = [x^3 / 3, x^3 / 3 + 1]` on `ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def ex3Obj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ ↦ mkIntervalFun (fun x ↦ x ^ 3 / 3) (fun x ↦ x ^ 3 / 3 + 1) fun _ ↦ by linarith

/-- Tolerance interval `ε = [1 / 5, 1 / 4]` for the cubic weak-duality example. -/
@[nolint defsWithUnderscore]
noncomputable def ex3Eps : Unit → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(1 / 5, 1 / 4), by norm_num⟩

/-- Direct arithmetic verification of `[0, 1] <^s_{LU} [1/3, 4/3] - [1/5, 1/4] = [1/12, 17/15]`
between `xBar = 0` and `yBar = 1` for `ex3Obj` and `ex3Eps`. -/
theorem ex3_zero_strictLt_at_one :
    IntervalStrictLt (ex3Obj () 0)
      (ex3Obj () 1 - intervalSMul ‖(0 : ℝ) - 1‖ (ex3Eps ())) := by
  rw [intervalStrictLt_iff, NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
    fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _)]
  simp only [ex3Obj, fst_mkIntervalFun, snd_mkIntervalFun, ex3Eps]
  norm_num

/-- At `yBar = 1`, the multiplier `μBar = single 1 1` violates `0 ≤ μ_t * g_t(1)` since
`(μBar 1 : ℝ) * ex2Constr 1 1 = -1`, and in fact no tuple `(1, lamL, lamU, μ)` belongs to
`mondWeirFeasibleSet ex3Obj ex2Constr Set.univ ex3Eps`. -/
theorem ex3_not_mem_mondWeirFeasibleSet :
    let μBar : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0 := Finsupp.single ⟨1, by norm_num⟩ 1
    (μBar ⟨1, by norm_num⟩ : ℝ) * ex2Constr ⟨1, by norm_num⟩ 1 = -1 ∧
      ∀ (lamL lamU : Unit → ℝ) (μ : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0),
        (1, lamL, lamU, μ) ∉ mondWeirFeasibleSet ex3Obj ex2Constr Set.univ ex3Eps := by
  dsimp only
  refine ⟨by simp [ex2Constr_apply], fun lamL lamU μ hp ↦ ?_⟩
  rcases (mem_mondWeirFeasibleSet_iff_exists (fun t ↦ isLocallyLipschitzAt_ex2Constr t 1)).1 hp
    with ⟨_, hlamL, hlamU, hsum, hμg, zL, zU, xStar, bStar, ωStar,
      hzL, hzU, hxStar, hbStar, hωStar, hsum0⟩
  have hcL : ContDiffAt ℝ 1 (fun z : ℝ ↦ (ex3Obj () z).fst) 1 := by
    change ContDiffAt ℝ 1 (fun z : ℝ ↦ z ^ 3 / 3) 1
    exact ((contDiff_id.pow 3).div_const 3).contDiffAt
  have hcU : ContDiffAt ℝ 1 (fun z : ℝ ↦ (ex3Obj () z).snd) 1 := by
    change ContDiffAt ℝ 1 (fun z : ℝ ↦ z ^ 3 / 3 + 1) 1
    exact (((contDiff_id.pow 3).div_const 3).add contDiff_const).contDiffAt
  have hdL : HasDerivAt (fun z : ℝ ↦ (ex3Obj () z).fst) 1 1 := by
    change HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3) 1 1
    simpa using ((hasDerivAt_pow 3 (1 : ℝ)).div_const 3)
  have hdU : HasDerivAt (fun z : ℝ ↦ (ex3Obj () z).snd) 1 1 := by
    change HasDerivAt (fun z : ℝ ↦ z ^ 3 / 3 + 1) 1 1
    simpa using (((hasDerivAt_pow 3 (1 : ℝ)).div_const 3).add_const 1)
  have hzL1 : zL () = 1 := by
    have h1 := hzL ()
    rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt hcL hdL] at h1
    exact Set.mem_singleton_iff.1 h1
  have hzU1 : zU () = 1 := by
    have h1 := hzU ()
    rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt hcU hdU] at h1
    exact Set.mem_singleton_iff.1 h1
  have hxStar_eq : ∀ t, xStar t = -(t : ℝ) := fun t ↦ by
    have h1 := hxStar t
    rw [innerLimitingSubdiff_ex2Constr] at h1
    exact Set.mem_singleton_iff.1 h1
  have hcon_zero : ∑ t ∈ μ.support, (μ t : ℝ) • xStar t = 0 :=
    Finset.sum_eq_zero fun t ht ↦ by
      have hgt : 0 ≤ ex2Constr t 1 := nonneg_of_mul_nonneg_right (hμg t) (mem_support_coe_pos ht)
      rw [ex2Constr_apply, mul_one] at hgt
      have ht0 : (t : ℝ) = 0 := le_antisymm (by linarith) t.2.1
      simp [hxStar_eq t, ht0]
  have hω0 : ωStar = 0 := by
    rw [innerLimitingNormalCone_univ] at hωStar
    exact Set.mem_singleton_iff.1 hωStar
  have hb_abs : |bStar| ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hbStar
  have hb_bd := abs_le.1 hb_abs
  rw [hcon_zero, hω0, add_zero, add_zero] at hsum0
  simp only [Finset.univ_unique, PUnit.default_eq_unit, smul_eq_mul, Finset.sum_singleton,
    hzL1, hzU1, mul_one] at hsum0
  have hepsL : (ex3Eps ()).fst = 1 / 5 := rfl
  have hepsU : (ex3Eps ()).snd = 1 / 4 := rfl
  rw [hepsL, hepsU] at hsum0
  have hsum_eq : lamL () + lamU () = 1 := by simpa using hsum
  nlinarith [hlamL (), hlamU (), hb_bd.1, hb_bd.2]

/-- Translated cubic interval objective `f(x) = [(x - 1)^3 / 3, (x - 1)^3 / 3 + 1]` restoring
Mond–Weir dual feasibility at `yBar = 1` with `μ = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def ex3RepairedObj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ ↦ mkIntervalFun (fun x ↦ (x - 1) ^ 3 / 3) (fun x ↦ (x - 1) ^ 3 / 3 + 1)
    fun _ ↦ by linarith

/-- **Repaired weak-duality sharpness witness**: `ex3RepairedObj` has locally Lipschitz endpoints,
`0 ∈ feasibleSet Set.univ ex2Constr`, `(1, fun _ ↦ 1/2, fun _ ↦ 1/2, 0)` is Mond–Weir dual
feasible, `IsEpsPseudoQuasiGenConvexAt` fails at `1`, and weak duality strictly fails at `(0, 1)`.
-/
theorem ex3_repaired_weak_duality_counterexample :
    (∀ x : ℝ,
      IsLocallyLipschitzAt (fun z ↦ (ex3RepairedObj () z).fst) x ∧
      IsLocallyLipschitzAt (fun z ↦ (ex3RepairedObj () z).snd) x) ∧
    (0 : ℝ) ∈ feasibleSet Set.univ ex2Constr ∧
    ((1 : ℝ), (fun _ : Unit ↦ (1 / 2 : ℝ)), (fun _ : Unit ↦ (1 / 2 : ℝ)),
      (0 : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0)) ∈
        mondWeirFeasibleSet ex3RepairedObj ex2Constr Set.univ ex3Eps ∧
    ¬ IsEpsPseudoQuasiGenConvexAt ex3RepairedObj ex2Constr Set.univ ex3Eps 1 ∧
    VectorIntervalStrict (fun i ↦ ex3RepairedObj i 0)
      (fun i ↦ mondWeirDualObj ex3RepairedObj
        ((1 : ℝ), (fun _ : Unit ↦ (1 / 2 : ℝ)), (fun _ : Unit ↦ (1 / 2 : ℝ)),
          (0 : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0)) i - intervalSMul ‖(0 : ℝ) - 1‖ (ex3Eps i)) := by
  have hcL : ∀ x : ℝ, ContDiffAt ℝ 1 (fun z ↦ (ex3RepairedObj () z).fst) x := fun x ↦ by
    change ContDiffAt ℝ 1 (fun z : ℝ ↦ (z - 1) ^ 3 / 3) x
    exact (((contDiff_id.sub contDiff_const).pow 3).div_const 3).contDiffAt
  have hcU : ∀ x : ℝ, ContDiffAt ℝ 1 (fun z ↦ (ex3RepairedObj () z).snd) x := fun x ↦ by
    change ContDiffAt ℝ 1 (fun z : ℝ ↦ (z - 1) ^ 3 / 3 + 1) x
    exact ((((contDiff_id.sub contDiff_const).pow 3).div_const 3).add contDiff_const).contDiffAt
  have hdL1 : HasDerivAt (fun z : ℝ ↦ (ex3RepairedObj () z).fst) 0 1 := by
    change HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 3 / 3) 0 1
    simpa using ((((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 3).div_const 3)
  have hdU1 : HasDerivAt (fun z : ℝ ↦ (ex3RepairedObj () z).snd) 0 1 := by
    change HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 3 / 3 + 1) 0 1
    simpa using (((((hasDerivAt_id (1 : ℝ)).sub_const (1 : ℝ)).pow 3).div_const 3).add_const 1)
  have hz0L :
      (0 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex3RepairedObj () z).fst : EReal)) 1 := by
    rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt (hcL 1) hdL1]
    exact Set.mem_singleton 0
  have hz0U :
      (0 : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ ((ex3RepairedObj () z).snd : EReal)) 1 := by
    rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt (hcU 1) hdU1]
    exact Set.mem_singleton 0
  have hxStar : ∀ t : Set.Icc (0 : ℝ) 1,
      -(t : ℝ) ∈ innerLimitingSubdiff (fun z : ℝ ↦ (ex2Constr t z : EReal)) 1 := fun t ↦ by
    rw [innerLimitingSubdiff_ex2Constr]; exact Set.mem_singleton _
  refine ⟨fun x ↦ ⟨isLocallyLipschitzAt_of_contDiffAt_local (hcL x),
      isLocallyLipschitzAt_of_contDiffAt_local (hcU x)⟩,
    ⟨Set.mem_univ 0, fun t ↦ by simp [ex2Constr_apply]⟩, ?_, ?_, ?_⟩
  · rw [mem_mondWeirFeasibleSet_iff_exists (fun t ↦ isLocallyLipschitzAt_ex2Constr t 1)]
    refine ⟨Set.mem_univ 1, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      fun _ ↦ by simp, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ -(t : ℝ), 0, 0,
      fun _ ↦ hz0L, fun _ ↦ hz0U, hxStar, Metric.mem_closedBall_self zero_le_one,
      by simp, by simp⟩
  · rw [isEpsPseudoQuasiGenConvexAt_def]
    intro h
    obtain ⟨ν, _, hL, _, _, _⟩ := h 0 (Set.mem_univ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun t ↦ -(t : ℝ))
      (fun _ ↦ hz0L) (fun _ ↦ hz0U) hxStar
    have hepsU : (ex3Eps ()).snd = 1 / 4 := rfl
    have hf1 : (ex3RepairedObj () 1).fst = 0 := by norm_num [ex3RepairedObj]
    have hf0 : (ex3RepairedObj () 0).fst = -1 / 3 := by norm_num [ex3RepairedObj]
    have hle := hL () (by rw [inner_zero_left, zero_add, hepsU]; norm_num)
    rw [hf1, hf0, hepsU] at hle
    norm_num [Real.norm_eq_abs] at hle
  · rw [vectorIntervalStrict_iff]
    intro i; cases i
    rw [intervalStrictLt_iff, mondWeirDualObj_apply, NonemptyInterval.fst_sub,
      NonemptyInterval.snd_sub, fst_intervalSMul_of_nonneg (norm_nonneg _),
      snd_intervalSMul_of_nonneg (norm_nonneg _)]
    simp only [ex3RepairedObj, fst_mkIntervalFun, snd_mkIntervalFun, ex3Eps]
    norm_num

end Example3

/-! ### Approximate Strong Duality: Unconditional Lift, Counterexample, and Repaired Theorems -/

section StrongDuality

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Unconditional strong-duality KKT lift**: under the hypotheses of the necessary KKT theorem,
any type-2 $\mathcal{E}$-quasi-weakly Pareto solution `xBar` admits multipliers
`(barLamL, barLamU, barMu)` with `barMu ∈ activeMultipliers g xBar`,
`(xBar, barLamL, barLamU, barMu) ∈ mondWeirFeasibleSet f g Ω ε`, and identical primal and dual
objective values. -/
theorem exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} (hΩ : IsClosed Ω) (hg_cont : ∀ t, Continuous (g t))
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar) :
    ∃ (barLamL barLamU : ι → ℝ) (barMu : T →₀ ℝ≥0),
      barMu ∈ activeMultipliers g xBar ∧
      (xBar, barLamL, barLamU, barMu) ∈ mondWeirFeasibleSet f g Ω ε ∧
      mondWeirDualObj f (xBar, barLamL, barLamU, barMu) = fun i ↦ f i xBar := by
  obtain ⟨barLamL, barLamU, barMu, hkkt⟩ :=
    exists_isKKTMultiplierAt_of_isType2QuasiWeakPareto hΩ hg_cont hfL hfU hε hlcq hopt
  have hxBarΩ : xBar ∈ Ω :=
    (mem_feasibleSet_iff.1 ((isType2QuasiWeakPareto_def f g Ω ε xBar).1 hopt).1).1
  have hact : barMu ∈ activeMultipliers g xBar :=
    ((isKKTMultiplierAt_def f g Ω ε xBar barLamL barLamU barMu).1 hkkt).2.2.2.1
  exact ⟨barLamL, barLamU, barMu, hact,
    mem_mondWeirFeasibleSet_of_isKKTMultiplierAt hxBarΩ hkkt, rfl⟩

/-- Lower endpoint `f^L(x) = x^4 / 4 - 4 x^3 / 3 + 2 x^2` for the strong-duality localization
counterexample: `f^L(0) = 0`, `f^L(x) > 0` for `x ≠ 0`, and `(f^L)'(2) = 0` with
`f^L(2) = 4 / 3`. -/
@[nolint defsWithUnderscore]
noncomputable def strongDualityCounterFL (x : ℝ) : ℝ :=
  x ^ 4 / 4 - 4 * x ^ 3 / 3 + 2 * x ^ 2

/-- Interval objective `f(x) = [strongDualityCounterFL x, strongDualityCounterFL x + 1]` for the
strong-duality localization counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def strongDualityCounterObj : Unit → ℝ → NonemptyInterval ℝ :=
  fun _ ↦ mkIntervalFun strongDualityCounterFL (fun x ↦ strongDualityCounterFL x + 1)
    fun _ ↦ by linarith

/-- Tolerance interval `ε = [1 / 12, 1 / 6]` for the strong-duality localization counterexample. -/
@[nolint defsWithUnderscore]
noncomputable def strongDualityCounterEps : Unit → NonemptyInterval ℝ :=
  fun _ ↦ ⟨(1 / 12, 1 / 6), by norm_num⟩

private lemma strongDualityCounterFL_pos {x : ℝ} (hx : x ≠ 0) :
    0 < strongDualityCounterFL x := by
  have hfac : strongDualityCounterFL x = x ^ 2 * ((x - 8 / 3) ^ 2 / 4 + 2 / 9) := by
    dsimp [strongDualityCounterFL]; ring
  rw [hfac]
  exact mul_pos (sq_pos_of_ne_zero hx) (by positivity)

/-- **Discrepancy counterexample for strong duality with generalized convexity only at `xBar`**:
for `strongDualityCounterObj`, `ex2Constr`, `Ω = Set.univ`, `strongDualityCounterEps = [1/12, 1/6]`,
ALL standing and local hypotheses at `xBar = 0` hold (locally Lipschitz objectives and
1-Lipschitz constraints, `0 ∈ ε-S_1^q ⊆ ε-S_2^{qw}`, `(LCQ)` at `0`, and both strict and non-strict
`ε`-pseudo-quasi generalized convexity at `0`), yet `(2, 1/2, 1/2, 0)` is Mond–Weir dual feasible
and strictly dominates every `(0, lamL, lamU, μ)`, so neither dual optimality conclusion holds at
`0`. -/
theorem strong_duality_counterexample_at_xBar_only :
    (∀ x : ℝ,
      IsLocallyLipschitzAt (fun z ↦ (strongDualityCounterObj () z).fst) x ∧
      IsLocallyLipschitzAt (fun z ↦ (strongDualityCounterObj () z).snd) x) ∧
    (∀ t : Set.Icc (0 : ℝ) 1, LipschitzWith 1 (ex2Constr t)) ∧
    IsClosed (Set.univ : Set ℝ) ∧
    (Set.univ : Set ℝ).Nonempty ∧
    IsType1QuasiPareto strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 ∧
    IsType2QuasiWeakPareto strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 ∧
    IsLimitingCQAt ex2Constr Set.univ 0 ∧
    IsStrictlyEpsPseudoQuasiGenConvexAt
      strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 ∧
    IsEpsPseudoQuasiGenConvexAt
      strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 ∧
    ((2 : ℝ), (fun _ : Unit ↦ (1 / 2 : ℝ)), (fun _ : Unit ↦ (1 / 2 : ℝ)),
      (0 : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0)) ∈
        mondWeirFeasibleSet strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps ∧
    ∀ (lamL lamU : Unit → ℝ) (μ : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0),
      ¬ IsDualType2QuasiWeakPareto
          strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps (0, lamL, lamU, μ) ∧
      ¬ IsDualType1QuasiPareto strongDualityCounterObj ex2Constr Set.univ
          strongDualityCounterEps (0, lamL, lamU, μ) := by
  have hcL : ∀ x : ℝ, ContDiffAt ℝ 1 (fun z ↦ (strongDualityCounterObj () z).fst) x := fun x ↦ by
    change ContDiffAt ℝ 1 strongDualityCounterFL x
    exact ((((contDiff_id.pow 4).div_const 4).sub
      ((contDiff_const.mul (contDiff_id.pow 3)).div_const 3)).add
        (contDiff_const.mul (contDiff_id.pow 2))).contDiffAt
  have hcU : ∀ x : ℝ, ContDiffAt ℝ 1 (fun z ↦ (strongDualityCounterObj () z).snd) x := fun x ↦ by
    change ContDiffAt ℝ 1 (fun z ↦ strongDualityCounterFL z + 1) x
    exact (((((contDiff_id.pow 4).div_const 4).sub
      ((contDiff_const.mul (contDiff_id.pow 3)).div_const 3)).add
        (contDiff_const.mul (contDiff_id.pow 2))).add contDiff_const).contDiffAt
  have htype1 : IsType1QuasiPareto
      strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 := by
    rw [isType1QuasiPareto_def, ex2_feasibleSet_eq_Ici]
    refine ⟨Set.mem_Ici.2 le_rfl, ?_⟩
    rintro ⟨x, _, hle, k, hk⟩
    have hne : x ≠ 0 := fun hxeq ↦ by
      subst hxeq; simp [sub_self] at hk
    have h0L : (strongDualityCounterObj () 0).fst = 0 := by norm_num [strongDualityCounterObj,
      strongDualityCounterFL]
    have hxL := (intervalLE_iff.1 (hle k)).1
    rw [NonemptyInterval.fst_sub, snd_intervalSMul_of_nonneg (norm_nonneg _)] at hxL
    have hepsU : (strongDualityCounterEps ()).snd = 1 / 6 := rfl
    cases k
    rw [h0L, hepsU] at hxL
    have hpos : 0 < strongDualityCounterFL x := strongDualityCounterFL_pos hne
    have hfx : (strongDualityCounterObj () x).fst = strongDualityCounterFL x := rfl
    linarith [norm_nonneg (x - 0)]
  have hstrict_conv : IsStrictlyEpsPseudoQuasiGenConvexAt
      strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 := by
    rw [isStrictlyEpsPseudoQuasiGenConvexAt_def]
    intro x hx _ _ _ _ _ _
    have hne : x ≠ 0 := hx.2
    have hpos : 0 < strongDualityCounterFL x := strongDualityCounterFL_pos hne
    have hnorm_pos : 0 < ‖x - 0‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
    refine ⟨0, Metric.zero_mem_polarCone _, fun i _ ↦ ?_, fun i _ ↦ ?_,
      fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · cases i
      have h0L : (strongDualityCounterObj () 0).fst = 0 := by
        norm_num [strongDualityCounterObj, strongDualityCounterFL]
      have hepsU : (strongDualityCounterEps ()).snd = 1 / 6 := rfl
      have hfx : (strongDualityCounterObj () x).fst = strongDualityCounterFL x := rfl
      rw [h0L, hepsU, hfx]
      nlinarith
    · cases i
      have h0U : (strongDualityCounterObj () 0).snd = 1 := by
        norm_num [strongDualityCounterObj, strongDualityCounterFL]
      have hepsL : (strongDualityCounterEps ()).fst = 1 / 12 := rfl
      have hfx : (strongDualityCounterObj () x).snd = strongDualityCounterFL x + 1 := rfl
      rw [h0U, hepsL, hfx]
      nlinarith
  have heps_conv : IsEpsPseudoQuasiGenConvexAt
      strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps 0 := by
    rw [isEpsPseudoQuasiGenConvexAt_def]
    intro x hx zL zU xStar hzL hzU hxStar
    by_cases hx0 : x = 0
    · subst hx0
      exact ⟨0, Metric.zero_mem_polarCone _, fun _ _ ↦ by simp, fun _ _ ↦ by simp,
        fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · obtain ⟨ν, hν, hL, hU, hg, hb⟩ :=
        (isStrictlyEpsPseudoQuasiGenConvexAt_def _ _ _ _ _).1 hstrict_conv x ⟨hx, hx0⟩
          zL zU xStar hzL hzU hxStar
      exact ⟨ν, hν, fun i hi ↦ (hL i hi).le, fun i hi ↦ (hU i hi).le, hg, hb⟩
  have h2_mem : ((2 : ℝ), (fun _ : Unit ↦ (1 / 2 : ℝ)), (fun _ : Unit ↦ (1 / 2 : ℝ)),
      (0 : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0)) ∈
        mondWeirFeasibleSet strongDualityCounterObj ex2Constr Set.univ strongDualityCounterEps := by
    have hdFL2 : HasDerivAt strongDualityCounterFL 0 2 := by
      have hd := ((((hasDerivAt_pow 4 (2 : ℝ)).div_const 4).sub
        (((hasDerivAt_pow 3 (2 : ℝ)).const_mul 4).div_const 3)).add
          ((hasDerivAt_pow 2 (2 : ℝ)).const_mul 2))
      have hfun : strongDualityCounterFL =
          ((fun x : ℝ ↦ x ^ 4 / 4) - (fun x : ℝ ↦ 4 * x ^ 3 / 3)) + (fun y : ℝ ↦ 2 * y ^ 2) :=
        funext fun _ ↦ rfl
      rw [hfun]
      convert hd using 1
      norm_num
    have hzL2 : (0 : ℝ) ∈ innerLimitingSubdiff
        (fun z : ℝ ↦ ((strongDualityCounterObj () z).fst : EReal)) 2 := by
      rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt (hcL 2) hdFL2]
      exact Set.mem_singleton 0
    have hzU2 : (0 : ℝ) ∈ innerLimitingSubdiff
        (fun z : ℝ ↦ ((strongDualityCounterObj () z).snd : EReal)) 2 := by
      rw [innerLimitingSubdiff_real_eq_singleton_of_contDiffAt (hcU 2) (hdFL2.add_const 1)]
      exact Set.mem_singleton 0
    rw [mem_mondWeirFeasibleSet_iff_exists (fun t ↦ isLocallyLipschitzAt_ex2Constr t 2)]
    refine ⟨Set.mem_univ 2, fun _ ↦ by norm_num, fun _ ↦ by norm_num, by norm_num,
      fun _ ↦ by simp, fun _ ↦ 0, fun _ ↦ 0, fun t ↦ -(t : ℝ), 0, 0,
      fun _ ↦ hzL2, fun _ ↦ hzU2, fun t ↦ by
        rw [innerLimitingSubdiff_ex2Constr]; exact Set.mem_singleton _,
      Metric.mem_closedBall_self zero_le_one, by simp, by simp⟩
  refine ⟨fun x ↦ ⟨isLocallyLipschitzAt_of_contDiffAt_local (hcL x),
      isLocallyLipschitzAt_of_contDiffAt_local (hcU x)⟩,
    fun t ↦ LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ex2Constr_apply, ex2Constr_apply,
        show -(t : ℝ) * x - -(t : ℝ) * y = -(t : ℝ) * (x - y) by ring, abs_mul, abs_neg]
      exact mul_le_of_le_one_left (abs_nonneg _)
        (abs_le.2 ⟨by linarith [t.2.1], t.2.2⟩),
    isClosed_univ, Set.univ_nonempty, htype1,
    htype1.isType2QuasiPareto.isType2QuasiWeakPareto, ex2Constr_isLimitingCQAt_zero,
    hstrict_conv, heps_conv, h2_mem, fun lamL lamU μ ↦ ?_⟩
  have hstrict_02 : VectorIntervalStrict
      (mondWeirDualObj strongDualityCounterObj (0, lamL, lamU, μ))
      (fun i ↦ mondWeirDualObj strongDualityCounterObj
        ((2 : ℝ), (fun _ : Unit ↦ (1 / 2 : ℝ)), (fun _ : Unit ↦ (1 / 2 : ℝ)),
          (0 : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0)) i -
        intervalSMul ‖(2 : ℝ) - 0‖ (strongDualityCounterEps i)) := by
    rw [vectorIntervalStrict_iff]
    intro i; cases i
    rw [intervalStrictLt_iff, mondWeirDualObj_apply, mondWeirDualObj_apply,
      NonemptyInterval.fst_sub, NonemptyInterval.snd_sub,
      fst_intervalSMul_of_nonneg (norm_nonneg _), snd_intervalSMul_of_nonneg (norm_nonneg _)]
    norm_num [strongDualityCounterObj, strongDualityCounterFL, strongDualityCounterEps]
  refine ⟨fun h ↦ h.2 ⟨_, h2_mem, hstrict_02⟩, fun h ↦ h.2 ⟨_, h2_mem, ?_⟩⟩
  exact hstrict_02.vectorIntervalPreceq

/-- **Repaired approximate strong duality (Part i)**: under `IsEpsPseudoQuasiGenConvexAt` at
every Mond–Weir dual-feasible point `p ∈ mondWeirFeasibleSet f g Ω ε` and globally locally
Lipschitz constraints `g t`, any `(LCQ)`-regular type-2 $\mathcal{E}$-quasi-weakly Pareto point
`xBar` lifts to a type-2 $\mathcal{E}$-quasi-weakly Pareto solution of the Mond–Weir dual. -/
theorem exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto
    [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (hΩ : IsClosed Ω)
    (hg : ∀ t x, IsLocallyLipschitzAt (g t) x)
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar)
    (hconv : ∀ p ∈ mondWeirFeasibleSet f g Ω ε, IsEpsPseudoQuasiGenConvexAt f g Ω ε p.1) :
    ∃ (barLamL barLamU : ι → ℝ) (barMu : T →₀ ℝ≥0),
      barMu ∈ activeMultipliers g xBar ∧
      mondWeirDualObj f (xBar, barLamL, barLamU, barMu) = (fun i ↦ f i xBar) ∧
      IsDualType2QuasiWeakPareto f g Ω ε (xBar, barLamL, barLamU, barMu) := by
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    continuous_of_forall_isLocallyLipschitzAt (hg t)
  obtain ⟨barLamL, barLamU, barMu, hact, hmem, hobj⟩ :=
    exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto hΩ hg_cont hfL hfU hε hlcq hopt
  refine ⟨barLamL, barLamU, barMu, hact, hobj, (isDualType2QuasiWeakPareto_def _ _ _ _ _).2
    ⟨hmem, ?_⟩⟩
  rintro ⟨⟨y, lamL, lamU, μ⟩, hp, hstrict⟩
  have hxF : xBar ∈ feasibleSet Ω g := ((isType2QuasiWeakPareto_def f g Ω ε xBar).1 hopt).1
  have hst' : VectorIntervalStrict (fun i ↦ f i xBar)
      (fun i ↦ mondWeirDualObj f (y, lamL, lamU, μ) i - intervalSMul ‖xBar - y‖ (ε i)) := by
    rw [vectorIntervalStrict_iff] at hstrict ⊢
    intro i
    simpa [hobj, norm_sub_rev] using hstrict i
  exact not_vectorIntervalStrict_of_mem_mondWeirFeasibleSet hxF hp (fun t ↦ hg t y) hε
    (hconv _ hp) hst'

/-- **Repaired approximate strong duality (Part ii)**: under `IsStrictlyEpsPseudoQuasiGenConvexAt`
at every Mond–Weir dual-feasible point `p ∈ mondWeirFeasibleSet f g Ω ε` and globally locally
Lipschitz constraints `g t`, any `(LCQ)`-regular type-2 $\mathcal{E}$-quasi-weakly Pareto point
`xBar` lifts to a type-1 $\mathcal{E}$-quasi Pareto solution of the Mond–Weir dual. -/
theorem exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto
    [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (hΩ : IsClosed Ω)
    (hg : ∀ t x, IsLocallyLipschitzAt (g t) x)
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar)
    (hconv : ∀ p ∈ mondWeirFeasibleSet f g Ω ε,
      IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε p.1) :
    ∃ (barLamL barLamU : ι → ℝ) (barMu : T →₀ ℝ≥0),
      barMu ∈ activeMultipliers g xBar ∧
      mondWeirDualObj f (xBar, barLamL, barLamU, barMu) = (fun i ↦ f i xBar) ∧
      IsDualType1QuasiPareto f g Ω ε (xBar, barLamL, barLamU, barMu) := by
  have hg_cont : ∀ t, Continuous (g t) := fun t ↦
    continuous_of_forall_isLocallyLipschitzAt (hg t)
  obtain ⟨barLamL, barLamU, barMu, hact, hmem, hobj⟩ :=
    exists_mem_mondWeirFeasibleSet_of_isType2QuasiWeakPareto hΩ hg_cont hfL hfU hε hlcq hopt
  refine ⟨barLamL, barLamU, barMu, hact, hobj, (isDualType1QuasiPareto_def _ _ _ _ _).2
    ⟨hmem, ?_⟩⟩
  rintro ⟨⟨y, lamL, lamU, μ⟩, hp, hpre⟩
  have hxF : xBar ∈ feasibleSet Ω g := ((isType2QuasiWeakPareto_def f g Ω ε xBar).1 hopt).1
  have hpre' : VectorIntervalPreceq (fun i ↦ f i xBar)
      (fun i ↦ mondWeirDualObj f (y, lamL, lamU, μ) i - intervalSMul ‖xBar - y‖ (ε i)) := by
    rcases vectorIntervalPreceq_iff.1 hpre with ⟨hle, k, hk⟩
    exact vectorIntervalPreceq_iff.2 ⟨fun i ↦ by simpa [hobj, norm_sub_rev] using hle i,
      k, by simpa [hobj, norm_sub_rev] using hk⟩
  exact not_vectorIntervalPreceq_of_mem_mondWeirFeasibleSet hxF hp (fun t ↦ hg t y) hε
    (hconv _ hp) hpre'

/-- `Ω`-wide corollary of `exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto` assuming
`IsEpsPseudoQuasiGenConvexAt` at every `y ∈ Ω`. -/
theorem exists_isDualType2QuasiWeakPareto_of_genConvex_on
    [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (hΩ : IsClosed Ω)
    (hg : ∀ t x, IsLocallyLipschitzAt (g t) x)
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar)
    (hconv : ∀ y ∈ Ω, IsEpsPseudoQuasiGenConvexAt f g Ω ε y) :
    ∃ (barLamL barLamU : ι → ℝ) (barMu : T →₀ ℝ≥0),
      barMu ∈ activeMultipliers g xBar ∧
      mondWeirDualObj f (xBar, barLamL, barLamU, barMu) = (fun i ↦ f i xBar) ∧
      IsDualType2QuasiWeakPareto f g Ω ε (xBar, barLamL, barLamU, barMu) :=
  exists_isDualType2QuasiWeakPareto_of_isType2QuasiWeakPareto hΩ hg hfL hfU hε hlcq hopt
    fun p hp ↦ hconv p.1 (mem_mondWeirFeasibleSet_iff.1 hp).1

/-- `Ω`-wide corollary of `exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto` assuming
`IsStrictlyEpsPseudoQuasiGenConvexAt` at every `y ∈ Ω`. -/
theorem exists_isDualType1QuasiPareto_of_strictGenConvex_on
    [Fintype ι] [Nonempty ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H}
    {ε : ι → NonemptyInterval ℝ} {xBar : H}
    (hΩ : IsClosed Ω)
    (hg : ∀ t x, IsLocallyLipschitzAt (g t) x)
    (hfL : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).fst) xBar)
    (hfU : ∀ i, IsLocallyLipschitzAt (fun x ↦ (f i x).snd) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hlcq : IsLimitingCQAt g Ω xBar)
    (hopt : IsType2QuasiWeakPareto f g Ω ε xBar)
    (hconv : ∀ y ∈ Ω, IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε y) :
    ∃ (barLamL barLamU : ι → ℝ) (barMu : T →₀ ℝ≥0),
      barMu ∈ activeMultipliers g xBar ∧
      mondWeirDualObj f (xBar, barLamL, barLamU, barMu) = (fun i ↦ f i xBar) ∧
      IsDualType1QuasiPareto f g Ω ε (xBar, barLamL, barLamU, barMu) :=
  exists_isDualType1QuasiPareto_of_isType2QuasiWeakPareto hΩ hg hfL hfU hε hlcq hopt
    fun p hp ↦ hconv p.1 (mem_mondWeirFeasibleSet_iff.1 hp).1

end StrongDuality

/-! ### Converse-Like Duality (Theorem 4.4) -/

section ConverseDuality

variable {H ι T : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Converse-like duality (Part i)**: if `(xBar, lamL, lamU, μ)` is Mond–Weir dual feasible,
`xBar` is primal feasible, constraints are locally Lipschitz at `xBar`, and `(f, g)` is
`IsEpsPseudoQuasiGenConvexAt` at `xBar`, then `xBar` is a type-2 $\mathcal{E}$-quasi-weakly
Pareto solution of the primal problem. -/
theorem isType2QuasiWeakPareto_of_mem_mondWeirFeasibleSet [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hp : (xBar, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε)
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hconv : IsEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType2QuasiWeakPareto f g Ω ε xBar :=
  isType2QuasiWeakPareto_of_isKKTMultiplierAt hxBar hg hε
    (isKKTMultiplierAt_of_mem_mondWeirFeasibleSet hxBar hp).1 hconv

/-- **Converse-like duality (Part ii)**: if `(xBar, lamL, lamU, μ)` is Mond–Weir dual feasible,
`xBar` is primal feasible, constraints are locally Lipschitz at `xBar`, and `(f, g)` is
`IsStrictlyEpsPseudoQuasiGenConvexAt` at `xBar`, then `xBar` is a type-1 $\mathcal{E}$-quasi
Pareto solution of the primal problem. -/
theorem isType1QuasiPareto_of_mem_mondWeirFeasibleSet [Fintype ι]
    {f : ι → H → NonemptyInterval ℝ} {g : T → H → ℝ} {Ω : Set H} {ε : ι → NonemptyInterval ℝ}
    {xBar : H} {lamL lamU : ι → ℝ} {μ : T →₀ ℝ≥0}
    (hp : (xBar, lamL, lamU, μ) ∈ mondWeirFeasibleSet f g Ω ε)
    (hxBar : xBar ∈ feasibleSet Ω g)
    (hg : ∀ t, IsLocallyLipschitzAt (g t) xBar)
    (hε : ∀ i, 0 ≤ (ε i).fst)
    (hconv : IsStrictlyEpsPseudoQuasiGenConvexAt f g Ω ε xBar) :
    IsType1QuasiPareto f g Ω ε xBar :=
  isType1QuasiPareto_of_isKKTMultiplierAt hxBar hg hε
    (isKKTMultiplierAt_of_mem_mondWeirFeasibleSet hxBar hp).1 hconv

end ConverseDuality

/-! ### Intended-Domain Joint Non-Vacuity Benchmark -/

section Benchmark

/-- Halfspace constraint set `{x ∈ EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0}` of the 2D benchmark. -/
@[nolint defsWithUnderscore]
def benchmarkOmega : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0}

/-- Uncountable semi-infinite linear constraint family `g_t(x) = -t x_0 - (1 - t) x_1` for
`t ∈ Set.Icc (0 : ℝ) 1`. -/
@[nolint defsWithUnderscore]
def benchmarkConstr (t : Set.Icc (0 : ℝ) 1) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -(t : ℝ) * x 0 - (1 - (t : ℝ)) * x 1

/-- Nonsmooth strictly convex non-degenerate interval objectives on `EuclideanSpace ℝ (Fin 2)`:
`f_0(x) = [‖x‖ + ‖x‖^2, ‖x‖ + 2‖x‖^2 + 1]` and
`f_1(x) = [2‖x‖ + ‖x‖^2, 2‖x‖ + 2‖x‖^2 + 2]`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkObj : Fin 2 → EuclideanSpace ℝ (Fin 2) → NonemptyInterval ℝ
  | 0 => fun x ↦ ⟨(‖x‖ + ‖x‖ ^ 2, ‖x‖ + 2 * ‖x‖ ^ 2 + 1), by nlinarith [sq_nonneg ‖x‖]⟩
  | 1 => fun x ↦ ⟨(2 * ‖x‖ + ‖x‖ ^ 2, 2 * ‖x‖ + 2 * ‖x‖ ^ 2 + 2), by nlinarith [sq_nonneg ‖x‖]⟩

/-- Non-degenerate positive tolerance intervals `ε_0 = [1/4, 1/2]`, `ε_1 = [1/3, 2/3]`. -/
@[nolint defsWithUnderscore]
noncomputable def benchmarkEps : Fin 2 → NonemptyInterval ℝ :=
  ![⟨(1 / 4, 1 / 2), by norm_num⟩, ⟨(1 / 3, 2 / 3), by norm_num⟩]

private lemma isLocallyLipschitzAt_norm_comb {H : Type*} [NormedAddCommGroup H]
    (c₁ c₂ c₃ : ℝ) (x : H) :
    IsLocallyLipschitzAt (fun z : H ↦ c₁ * ‖z‖ + c₂ * ‖z‖ ^ 2 + c₃) x := by
  have hnorm : IsLocallyLipschitzAt (fun z : H ↦ ‖z‖) x :=
    ⟨1, zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
      rw [one_mul]; exact abs_norm_sub_norm_le y z⟩
  have hsq : IsLocallyLipschitzAt (fun z : H ↦ ‖z‖ ^ 2) x :=
    ⟨2 * ‖x‖ + 2, by positivity, Metric.ball x 1, Metric.ball_mem_nhds x zero_lt_one,
      fun y hy z hz ↦ by
        have hy_le : ‖y‖ ≤ ‖x‖ + 1 := by
          have hd : ‖y - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
          linarith [norm_sub_norm_le y x]
        have hz_le : ‖z‖ ≤ ‖x‖ + 1 := by
          have hd : ‖z - x‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hz
          linarith [norm_sub_norm_le z x]
        rw [show ‖y‖ ^ 2 - ‖z‖ ^ 2 = (‖y‖ + ‖z‖) * (‖y‖ - ‖z‖) by ring, abs_mul,
          abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
        exact mul_le_mul (by linarith) (abs_norm_sub_norm_le y z) (abs_nonneg _)
          (by positivity)⟩
  exact ((isLocallyLipschitzAt_const_mul_local c₁ hnorm).add
    (isLocallyLipschitzAt_const_mul_local c₂ hsq)).add (isLocallyLipschitzAt_const_local c₃ x)

private lemma strictConvexOn_norm_comb {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 < c₂) (c₃ : ℝ) :
    StrictConvexOn ℝ Set.univ (fun z : H ↦ c₁ * ‖z‖ + c₂ * ‖z‖ ^ 2 + c₃) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  have hnorm_le : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
    (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le])
  have hsq_eq : ‖a • x + b • y‖ ^ 2 + a * b * ‖x - y‖ ^ 2 = a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le,
      real_inner_smul_left, real_inner_smul_right]
    ring
  have hdiff_pos : 0 < a * b * ‖x - y‖ ^ 2 :=
    mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 hxy)))
  have hsq_lt : ‖a • x + b • y‖ ^ 2 < a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by linarith
  have h1 : c₁ * ‖a • x + b • y‖ ≤ a * (c₁ * ‖x‖) + b * (c₁ * ‖y‖) := by
    calc c₁ * ‖a • x + b • y‖ ≤ c₁ * (a * ‖x‖ + b * ‖y‖) :=
          mul_le_mul_of_nonneg_left hnorm_le hc₁
      _ = a * (c₁ * ‖x‖) + b * (c₁ * ‖y‖) := by ring
  have h2 : c₂ * ‖a • x + b • y‖ ^ 2 < a * (c₂ * ‖x‖ ^ 2) + b * (c₂ * ‖y‖ ^ 2) := by
    calc c₂ * ‖a • x + b • y‖ ^ 2 < c₂ * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) :=
          mul_lt_mul_of_pos_left hsq_lt hc₂
      _ = a * (c₂ * ‖x‖ ^ 2) + b * (c₂ * ‖y‖ ^ 2) := by ring
  change c₁ * ‖a • x + b • y‖ + c₂ * ‖a • x + b • y‖ ^ 2 + c₃ <
    a • (c₁ * ‖x‖ + c₂ * ‖x‖ ^ 2 + c₃) + b • (c₁ * ‖y‖ + c₂ * ‖y‖ ^ 2 + c₃)
  rw [smul_eq_mul, smul_eq_mul]
  have h3 : c₃ = a * c₃ + b * c₃ := by rw [← add_mul, hab, one_mul]
  linarith

private lemma benchmark_feasibleSet_eq :
    feasibleSet benchmarkOmega benchmarkConstr = {x | 0 ≤ x 0 ∧ 0 ≤ x 1} := by
  ext x
  simp only [mem_feasibleSet_iff, benchmarkOmega, benchmarkConstr, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hx0, ht⟩
    have h0 := ht ⟨0, by norm_num⟩
    simp only [neg_zero, zero_mul, sub_zero, one_mul, zero_sub, Left.neg_nonpos_iff] at h0
    exact ⟨hx0, h0⟩
  · rintro ⟨hx0, hx1⟩
    exact ⟨hx0, fun t ↦ by nlinarith [t.2.1, t.2.2]⟩

private lemma benchmark_isLimitingCQAt : IsLimitingCQAt benchmarkConstr benchmarkOmega 0 := by
  rw [isLimitingCQAt_def]
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet benchmarkOmega benchmarkConstr := by
    rw [benchmark_feasibleSet_eq]; simp
  have hfeas_conv : Convex ℝ (feasibleSet benchmarkOmega benchmarkConstr) := by
    rw [benchmark_feasibleSet_eq]
    refine fun x hx y hy a b ha hb _ ↦ ⟨?_, ?_⟩ <;>
      · rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
        first | exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
              | exact add_nonneg (mul_nonneg ha hx.2) (mul_nonneg hb hy.2)
  intro v hv
  rw [mem_innerLimitingNormalCone_iff,
    limitingNormalCone_eq_frechetNormalCone_of_convex hfeas_conv h0_feas,
    mem_frechetNormalCone_iff_of_convex hfeas_conv h0_feas] at hv
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀ : e₀ ∈ feasibleSet benchmarkOmega benchmarkConstr := by
    rw [benchmark_feasibleSet_eq]; simp [e₀]
  have he₁ : e₁ ∈ feasibleSet benchmarkOmega benchmarkConstr := by
    rw [benchmark_feasibleSet_eq]; simp [e₁]
  have hv0 : v 0 ≤ 0 := by
    have h1 := hv e₀ he₀
    rw [sub_zero, innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left] at h1
    simpa [e₀] using h1
  have hv1 : v 1 ≤ 0 := by
    have h1 := hv e₁ he₁
    rw [sub_zero, innerSL_apply_apply, real_inner_comm, EuclideanSpace.inner_single_left] at h1
    simpa [e₁] using h1
  let t₀ : Set.Icc (0 : ℝ) 1 := ⟨0, by norm_num⟩
  let t₁ : Set.Icc (0 : ℝ) 1 := ⟨1, by norm_num⟩
  let w : Set.Icc (0 : ℝ) 1 → EuclideanSpace ℝ (Fin 2) := fun t ↦
    (-(t : ℝ)) • e₀ + (-(1 - (t : ℝ))) • e₁
  have hw_sub : ∀ t, innerLimitingSubdiff (fun z ↦ (benchmarkConstr t z : EReal)) 0 = {w t} :=
    fun t ↦ by
      have hlin : benchmarkConstr t = innerSL ℝ (w t) := funext fun z ↦ by
        simp only [benchmarkConstr, innerSL_apply_apply, w, inner_add_left, real_inner_smul_left,
          EuclideanSpace.inner_single_left, map_one, e₀, e₁]
        ring
      rw [hlin]
      exact innerLimitingSubdiff_coe_eq_singleton_of_hasStrictFDerivAt
        (innerSL ℝ (w t)).hasStrictFDerivAt
  let μ : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0 :=
    Finsupp.single t₁ (-v 0).toNNReal + Finsupp.single t₀ (-v 1).toNNReal
  have hμ_act : μ ∈ activeMultipliers benchmarkConstr 0 := mem_activeMultipliers_iff.2 fun t ↦ by
    simp [benchmarkConstr]
  have hμ_sub : v ∈ subdiffConicSum benchmarkConstr 0 μ := by
    refine mem_subdiffConicSum_iff.2 ⟨w, fun t _ ↦ ?_, ?_⟩
    · rw [hw_sub t]; exact Set.mem_singleton _
    · have hsup_sub : μ.support ⊆ ({t₀, t₁} : Finset (Set.Icc (0 : ℝ) 1)) := by
        intro t ht
        rcases Finset.mem_union.1 (Finsupp.support_add ht) with ht1 | ht0
        · exact Finset.mem_insert_of_mem (Finsupp.support_single_subset ht1)
        · exact Finset.mem_insert.2 (Or.inl (Finset.mem_singleton.1
            (Finsupp.support_single_subset ht0)))
      have hsum_eq : ∑ t ∈ μ.support, (μ t : ℝ) • w t =
          ∑ t ∈ ({t₀, t₁} : Finset (Set.Icc (0 : ℝ) 1)), (μ t : ℝ) • w t :=
        Finset.sum_subset hsup_sub fun t _ ht ↦ by
          have h0 : μ t = 0 := Finsupp.notMem_support_iff.1 ht
          simp [h0]
      have hne : t₀ ≠ t₁ := fun h ↦ by
        have h' := congrArg Subtype.val h
        norm_num [t₀, t₁] at h'
      rw [hsum_eq, Finset.sum_pair hne]
      have hμ0 : (μ t₀ : ℝ) = -v 1 := by
        have h10 : Finsupp.single t₁ (-v 0).toNNReal t₀ = 0 :=
          Finsupp.single_eq_of_ne hne
        simp [μ, h10, Real.coe_toNNReal (-v 1) (by linarith)]
      have hμ1 : (μ t₁ : ℝ) = -v 0 := by
        have h01 : Finsupp.single t₀ (-v 1).toNNReal t₁ = 0 :=
          Finsupp.single_eq_of_ne hne.symm
        simp [μ, h01, Real.coe_toNNReal (-v 0) (by linarith)]
      rw [hμ0, hμ1]
      ext j
      fin_cases j <;> simp [w, e₀, e₁, t₀, t₁]
  have h0Ω : (0 : EuclideanSpace ℝ (Fin 2)) ∈ innerLimitingNormalCone benchmarkOmega 0 :=
    innerFrechetNormalCone_subset_innerLimitingNormalCone _ _
      (zero_mem_innerFrechetNormalCone_iff.2 (by simp [benchmarkOmega]))
  exact ⟨v, Set.mem_iUnion₂.2 ⟨μ, hμ_act, hμ_sub⟩, 0, h0Ω, add_zero v⟩

/-- **Intended-domain joint non-vacuity benchmark**: on `EuclideanSpace ℝ (Fin 2)` with
`ι = Fin 2` and `T = Set.Icc (0 : ℝ) 1`, `benchmarkOmega` is closed, all constraints and
nonsmooth objectives are locally Lipschitz everywhere, `(f, g)` is strictly generalized convex
(and generalized convex) at every `y ∈ benchmarkOmega`, `(LCQ)` holds at `0`, `0` is a type-1
`ε`-quasi Pareto solution, and the strong-duality pipeline yields multipliers
`(barLamL, barLamU, barMu)` satisfying `barMu ∈ activeMultipliers benchmarkConstr 0`,
`IsKKTMultiplierAt`, and `IsDualType1QuasiPareto`. -/
theorem benchmark_joint_optimality_and_duality :
    IsClosed benchmarkOmega ∧
    (∀ t x, IsLocallyLipschitzAt (benchmarkConstr t) x) ∧
    (∀ i x,
      IsLocallyLipschitzAt (fun z ↦ (benchmarkObj i z).fst) x ∧
      IsLocallyLipschitzAt (fun z ↦ (benchmarkObj i z).snd) x) ∧
    (∀ y ∈ benchmarkOmega,
      IsStrictlyGeneralizedConvexAt benchmarkObj benchmarkConstr benchmarkOmega y ∧
      IsGeneralizedConvexAt benchmarkObj benchmarkConstr benchmarkOmega y) ∧
    IsLimitingCQAt benchmarkConstr benchmarkOmega 0 ∧
    IsType1QuasiPareto benchmarkObj benchmarkConstr benchmarkOmega benchmarkEps 0 ∧
    ∃ (barLamL barLamU : Fin 2 → ℝ) (barMu : Set.Icc (0 : ℝ) 1 →₀ ℝ≥0),
      barMu ∈ activeMultipliers benchmarkConstr 0 ∧
      IsKKTMultiplierAt benchmarkObj benchmarkConstr benchmarkOmega benchmarkEps 0
        barLamL barLamU barMu ∧
      IsDualType1QuasiPareto benchmarkObj benchmarkConstr benchmarkOmega benchmarkEps
        (0, barLamL, barLamU, barMu) := by
  have hΩ_closed : IsClosed benchmarkOmega :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0)
  have hΩ_conv : Convex ℝ benchmarkOmega := fun x hx y hy a b ha hb _ ↦ by
    change 0 ≤ (a • x + b • y) 0
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, smul_eq_mul, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha hx) (mul_nonneg hb hy)
  have hg_lip : ∀ t x, IsLocallyLipschitzAt (benchmarkConstr t) x := fun t x ↦ by
    have hc_coord : ∀ j : Fin 2,
        ContDiff ℝ 1 (fun z : EuclideanSpace ℝ (Fin 2) ↦ z j) :=
      fun j ↦ (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.of_le le_top
    have hc : ContDiff ℝ 1 (benchmarkConstr t) :=
      (contDiff_const.mul (hc_coord 0)).sub (contDiff_const.mul (hc_coord 1))
    exact isLocallyLipschitzAt_of_contDiffAt_local hc.contDiffAt
  have hf_lip : ∀ i x,
      IsLocallyLipschitzAt (fun z ↦ (benchmarkObj i z).fst) x ∧
      IsLocallyLipschitzAt (fun z ↦ (benchmarkObj i z).snd) x := fun i x ↦ by
    fin_cases i
    · refine ⟨?_, ?_⟩
      · simpa [benchmarkObj] using isLocallyLipschitzAt_norm_comb (1 : ℝ) 1 0 x
      · simpa [benchmarkObj] using isLocallyLipschitzAt_norm_comb (1 : ℝ) 2 1 x
    · refine ⟨?_, ?_⟩
      · simpa [benchmarkObj] using isLocallyLipschitzAt_norm_comb (2 : ℝ) 1 0 x
      · simpa [benchmarkObj] using isLocallyLipschitzAt_norm_comb (2 : ℝ) 2 2 x
  have hfL_sc : ∀ i, StrictConvexOn ℝ Set.univ (fun z ↦ (benchmarkObj i z).fst) := fun i ↦ by
    fin_cases i
    · simpa [benchmarkObj] using strictConvexOn_norm_comb (c₁ := 1) (c₂ := 1) (c₃ := 0)
        (by norm_num) (by norm_num)
    · simpa [benchmarkObj] using strictConvexOn_norm_comb (c₁ := 2) (c₂ := 1) (c₃ := 0)
        (by norm_num) (by norm_num)
  have hfU_sc : ∀ i, StrictConvexOn ℝ Set.univ (fun z ↦ (benchmarkObj i z).snd) := fun i ↦ by
    fin_cases i
    · simpa [benchmarkObj] using strictConvexOn_norm_comb (c₁ := 1) (c₂ := 2) (c₃ := 1)
        (by norm_num) (by norm_num)
    · simpa [benchmarkObj] using strictConvexOn_norm_comb (c₁ := 2) (c₂ := 2) (c₃ := 2)
        (by norm_num) (by norm_num)
  have hg_conv : ∀ t, ConvexOn ℝ Set.univ (benchmarkConstr t) := fun t ↦
    ⟨convex_univ, fun x _ y _ a b _ _ _ ↦ by
      simp only [benchmarkConstr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linarith⟩
  have hgen_conv : ∀ y ∈ benchmarkOmega,
      IsStrictlyGeneralizedConvexAt benchmarkObj benchmarkConstr benchmarkOmega y ∧
      IsGeneralizedConvexAt benchmarkObj benchmarkConstr benchmarkOmega y := fun y hy ↦
    ⟨isStrictlyGeneralizedConvexAt_of_strictConvex hΩ_conv hy hfL_sc hfU_sc hg_conv,
     isGeneralizedConvexAt_of_convex hΩ_conv hy (fun i ↦ (hfL_sc i).convexOn)
       (fun i ↦ (hfU_sc i).convexOn) hg_conv⟩
  have h0_feas : (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet benchmarkOmega benchmarkConstr := by
    rw [benchmark_feasibleSet_eq]; simp
  have hlcq : IsLimitingCQAt benchmarkConstr benchmarkOmega 0 := benchmark_isLimitingCQAt
  have htype1 : IsType1QuasiPareto benchmarkObj benchmarkConstr benchmarkOmega benchmarkEps 0 := by
    rw [isType1QuasiPareto_def]
    refine ⟨h0_feas, ?_⟩
    rintro ⟨x, _, hle, k, hk⟩
    by_cases hx0 : x = 0
    · subst hx0; simp [sub_self] at hk
    · have h0 := (intervalLE_iff.1 (hle 0)).1
      rw [NonemptyInterval.fst_sub, snd_intervalSMul_of_nonneg (norm_nonneg _), sub_zero] at h0
      have hfst0 : (benchmarkObj 0 x).fst = ‖x‖ + ‖x‖ ^ 2 := rfl
      have hfst00 : (benchmarkObj 0 0).fst = 0 := by simp [benchmarkObj]
      have heps0U : (benchmarkEps 0).snd = 1 / 2 := rfl
      rw [hfst0, hfst00, heps0U] at h0
      have hpos : 0 < ‖x‖ := norm_pos_iff.2 hx0
      linarith [sq_nonneg ‖x‖]
  obtain ⟨barLamL, barLamU, barMu, hact, _, hdual⟩ :=
    exists_isDualType1QuasiPareto_of_strictGenConvex_on hΩ_closed hg_lip
      (fun i ↦ (hf_lip i 0).1) (fun i ↦ (hf_lip i 0).2)
      (fun i ↦ by fin_cases i <;> norm_num [benchmarkEps]) hlcq
      htype1.isType2QuasiPareto.isType2QuasiWeakPareto
      (fun y hy ↦ (hgen_conv y hy).1.isStrictlyEpsPseudoQuasiGenConvexAt benchmarkEps)
  have hkkt : IsKKTMultiplierAt benchmarkObj benchmarkConstr benchmarkOmega benchmarkEps 0
      barLamL barLamU barMu :=
    (isKKTMultiplierAt_of_mem_mondWeirFeasibleSet h0_feas hdual.1).1
  exact ⟨hΩ_closed, hg_lip, hf_lip, hgen_conv, hlcq, htype1,
    ⟨barLamL, barLamU, barMu, hact, hkkt, hdual⟩⟩

end Benchmark

end Papers.arxiv_2201_09000

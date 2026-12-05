module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iasson Karafyllis, Tarek Ahmed Ali,
   "Sampled-Data Observer Design for Linear Kuramoto-Sivashinsky Systems with Non-Local Output",
   arXiv:2212.01752, https://arxiv.org/abs/2212.01752. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.Duhamel
public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import TauCeti.Analysis.Semigroups.Dissipative.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
import TauCeti.Analysis.Semigroups.Dissipative.Hilbert
import TauCeti.Analysis.Semigroups.Generation.LumerPhillips
import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Semigroups.Generator.ExponentialShift
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Maximal Monotone Semigroup Generation, Inhomogeneous Evolution, and Sampled-Data Helpers

Foundational operator-theoretic and sampled-data evolution machinery in Lean with standard axioms
for the coupled plant-observer-predictor dynamics of `arXiv:2212.01752v1`:

1. **Maximal monotone unbounded linear operators on Hilbert spaces**: canonical set-valued lift
   `linearPMapSetOp` of an unbounded linear operator `M : H →ₗ.[ℝ] H`, equivalence between set
   monotonicity / maximal monotonicity and inner-product nonnegativity plus range condition,
   equivalence with `m`-dissipativity of `-M`, automatic domain density on Hilbert spaces, and
   strongly continuous semigroup generation for `-A` when `A + σ I` is maximally monotone.
2. **Inhomogeneous classical solvability under $C^1$ forcing and interval-shifted evolution**:
   classical solvability of Duhamel's variation-of-constants formula `S.duhamel F x` for initial
   data `x ∈ S.domain` and forcing `F` continuously differentiable on `[0, ∞)` (proved via Fubini's
   theorem and closed-graph Bochner integration), together with existence and uniqueness for
   $\dot{v}(t) + A v(t) = F(t)$ on `[0, ∞)` (`IsGlobalEvolutionSol`) and on compact inter-sample
   intervals `[a, b]` (`IsIntervalEvolutionSol`).
3. **Sampling schedules, bounded measurement noise, and piecewise variation of constants**:
   strictly increasing divergent sampling schedules (`IsSamplingSchedule`), bounded inter-sample
   step (`HasMaxSamplingPeriod`), unique active sampling index (`sampleIndex`), bounded measurement
   noise supremum (`MemLInftyNonneg`, `noiseSup`), global variation-of-constants integration across
   countably many sampling instants (`piecewise_linearVariationOfConstants`), and scalar
   inter-sample variation of constants (`scalar_variationOfConstants_Ico`).

## Main declarations

* `Papers.«arxiv-2212.01752».linearPMapSetOp`,
  `Papers.«arxiv-2212.01752».isSetMonotone_linearPMapSetOp_iff`,
  `Papers.«arxiv-2212.01752».isMaximalMonotone_linearPMapSetOp_iff`,
  `Papers.«arxiv-2212.01752».isMDissipative_neg_iff_isMaximalMonotone`,
  `Papers.«arxiv-2212.01752».dense_domain_of_isMaximalMonotone`,
  `Papers.«arxiv-2212.01752».exists_semigroup_hasGrowthBound_of_isMaximalMonotone_shift`,
  `Papers.«arxiv-2212.01752».exists_semigroup_of_isMaximalMonotone_shift`.
* `Papers.«arxiv-2212.01752».isInhomogeneousClassicalSolution_duhamel_of_hasDerivWithinAt`,
  `Papers.«arxiv-2212.01752».isInhomogeneousClassicalSolution_duhamel_of_c1`,
  `Papers.«arxiv-2212.01752».IsGlobalEvolutionSol`,
  `Papers.«arxiv-2212.01752».IsIntervalEvolutionSol`,
  `Papers.«arxiv-2212.01752».isIntervalEvolutionSol_duhamel_shift`,
  `Papers.«arxiv-2212.01752».IsIntervalEvolutionSol.unique`,
  `Papers.«arxiv-2212.01752».exists_isIntervalEvolutionSol_and_unique`.
* `Papers.«arxiv-2212.01752».IsSamplingSchedule`,
  `Papers.«arxiv-2212.01752».HasMaxSamplingPeriod`,
  `Papers.«arxiv-2212.01752».sampleIndex`,
  `Papers.«arxiv-2212.01752».MemLInftyNonneg`,
  `Papers.«arxiv-2212.01752».noiseSup`,
  `Papers.«arxiv-2212.01752».piecewise_linearVariationOfConstants`,
  `Papers.«arxiv-2212.01752».scalar_variationOfConstants_Ico`,
  `Papers.«arxiv-2212.01752».scalar_variationOfConstants_sampling`.

## Source correspondence

* Section 3 (`arxiv_version.tex`, lines 218–345):
  - Sampling times $\{t_j \ge 0 : j = 0, 1, \dots\}$ with $t_0 = 0$, $t_j < t_{j+1}$, and
    $\lim_{j \to +\infty} t_j = +\infty$ — `IsSamplingSchedule`, `HasMaxSamplingPeriod`,
    `sampleIndex`.
  - Inter-sample evolution problem (11) $\dot{v} + A v = F$ on $[t_j, t_{j+1}]$ and maximal
    monotonicity of $A + \sigma I$ (Proposition 1 + Brezis, Theorem 7.10, p. 198) —
    `linearPMapSetOp`, `isMaximalMonotone_linearPMapSetOp_iff`,
    `isMDissipative_neg_iff_isMaximalMonotone`, `dense_domain_of_isMaximalMonotone`,
    `exists_semigroup_of_isMaximalMonotone_shift`, `isInhomogeneousClassicalSolution_duhamel_of_c1`,
    `IsIntervalEvolutionSol`, `exists_isIntervalEvolutionSol_and_unique`.
  - Measurement noise $\xi \in L^\infty(\mathbb{R}_+)$ and running supremum $\sup_{0 \le s \le t}
    |\xi(s)|$ — `MemLInftyNonneg`, `noiseSup`.
* Section 5, Proof of Theorem 1 (`arxiv_version.tex`, lines 573–601, 699–790):
  - Integration of (36) across sampling instants to obtain (44) —
    `piecewise_linearVariationOfConstants`.
  - Integration of (42)–(43) on $[t_j, t_{j+1})$ to obtain (45) —
    `scalar_variationOfConstants_Ico`, `scalar_variationOfConstants_sampling`.
-/

public section

noncomputable section

namespace Papers.arxiv_2212_01752

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator Topology

/-! ### 1. Maximal monotone unbounded linear operators and semigroup generation -/

section MaximalMonotoneSemigroup

/-- Canonical set-valued operator lift of a partial linear map `M : H →ₗ.[ℝ] H`, mapping `x : H`
to `{y : H | ∃ hx : x ∈ M.domain, M ⟨x, hx⟩ = y}`. -/
def linearPMapSetOp {H : Type*} [AddCommGroup H] [Module ℝ H]
    (M : H →ₗ.[ℝ] H) (x : H) : Set H :=
  {y : H | ∃ hx : x ∈ M.domain, M ⟨x, hx⟩ = y}

/-- Function-level unfolding of `linearPMapSetOp`. -/
theorem linearPMapSetOp_def {H : Type*} [AddCommGroup H] [Module ℝ H] (M : H →ₗ.[ℝ] H) :
    linearPMapSetOp M = fun x ↦ {y : H | ∃ hx : x ∈ M.domain, M ⟨x, hx⟩ = y} := by
  ext x y; rw [linearPMapSetOp]

/-- Pointwise set unfolding of `linearPMapSetOp`. -/
theorem linearPMapSetOp_apply {H : Type*} [AddCommGroup H] [Module ℝ H]
    (M : H →ₗ.[ℝ] H) (x : H) :
    linearPMapSetOp M x = {y : H | ∃ hx : x ∈ M.domain, M ⟨x, hx⟩ = y} := by
  rw [linearPMapSetOp]

/-- Membership characterization for `linearPMapSetOp`. -/
@[simp, grind =]
theorem mem_linearPMapSetOp_iff {H : Type*} [AddCommGroup H] [Module ℝ H]
    {M : H →ₗ.[ℝ] H} {x y : H} :
    y ∈ linearPMapSetOp M x ↔ ∃ hx : x ∈ M.domain, M ⟨x, hx⟩ = y := by
  rw [linearPMapSetOp]; rfl

section InnerProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An unbounded linear operator `M : H →ₗ.[ℝ] H` on a real inner product space is monotone as a
set-valued operator if and only if `0 ≤ ⟪M x, x⟫_ℝ` for every `x ∈ M.domain`. -/
theorem isSetMonotone_linearPMapSetOp_iff (M : H →ₗ.[ℝ] H) :
    MonotoneOperator.IsSetMonotone (linearPMapSetOp M) ↔
      ∀ x : M.domain, 0 ≤ ⟪M x, (x : H)⟫_ℝ := by
  rw [MonotoneOperator.isSetMonotone_iff]
  constructor
  · intro h x
    have hx : M x ∈ linearPMapSetOp M (x : H) := mem_linearPMapSetOp_iff.mpr ⟨x.property, rfl⟩
    have h0 : (0 : H) ∈ linearPMapSetOp M 0 :=
      mem_linearPMapSetOp_iff.mpr ⟨M.domain.zero_mem, M.map_zero⟩
    have hineq := h hx h0
    rwa [sub_zero, sub_zero, real_inner_comm] at hineq
  · intro h x y u v hu hv
    obtain ⟨hx, rfl⟩ := mem_linearPMapSetOp_iff.mp hu
    obtain ⟨hy, rfl⟩ := mem_linearPMapSetOp_iff.mp hv
    let z : M.domain := ⟨x, hx⟩ - ⟨y, hy⟩
    have hz_val : (z : H) = x - y := rfl
    have hz_map : M z = M ⟨x, hx⟩ - M ⟨y, hy⟩ := M.map_sub ⟨x, hx⟩ ⟨y, hy⟩
    rw [← hz_val, ← hz_map, real_inner_comm]
    exact h z

/-- Negating an unbounded linear operator `M` on a real inner product space yields a dissipative
operator if and only if `linearPMapSetOp M` is monotone. -/
theorem isDissipative_neg_iff_isSetMonotone (M : H →ₗ.[ℝ] H) :
    TauCeti.Semigroups.IsDissipative (-M) ↔
      MonotoneOperator.IsSetMonotone (linearPMapSetOp M) := by
  rw [TauCeti.Semigroups.isDissipative_iff_real_inner_nonpos, isSetMonotone_linearPMapSetOp_iff]
  constructor
  · intro h x
    have hx_mem : (x : H) ∈ (-M).domain := by rw [LinearPMap.neg_domain]; exact x.property
    have hneg := h ⟨(x : H), hx_mem⟩
    have heq : (-M) ⟨(x : H), hx_mem⟩ = -M x := by
      rw [LinearPMap.neg_apply]; exact neg_inj.mpr (congrArg M (Subtype.ext rfl))
    rw [heq, inner_neg_left, neg_nonpos] at hneg
    exact hneg
  · intro h x
    have hx_mem : (x : H) ∈ M.domain := by rw [← LinearPMap.neg_domain]; exact x.property
    let x' : M.domain := ⟨(x : H), hx_mem⟩
    have heq : (-M) x = -M x' := by
      rw [LinearPMap.neg_apply]; exact neg_inj.mpr (congrArg M (Subtype.ext rfl))
    rw [heq, inner_neg_left, neg_nonpos]
    exact h x'

end InnerProduct

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Minty characterization for unbounded linear operators on a real Hilbert space:
`linearPMapSetOp M` is maximally monotone if and only if `0 ≤ ⟪M x, x⟫_ℝ` on `M.domain` and
`x ↦ x + M x` maps `M.domain` onto `H`. -/
theorem isMaximalMonotone_linearPMapSetOp_iff (M : H →ₗ.[ℝ] H) :
    MonotoneOperator.IsMaximalMonotone (linearPMapSetOp M) ↔
      (∀ x : M.domain, 0 ≤ ⟪M x, (x : H)⟫_ℝ) ∧
        Function.Surjective (fun x : M.domain ↦ (x : H) + M x) := by
  rw [MonotoneOperator.isMaximalMonotone_iff_surjective_id_add,
    isSetMonotone_linearPMapSetOp_iff]
  refine and_congr_right fun _ ↦ ⟨fun hsurj y ↦ ?_, fun hsurj y ↦ ?_⟩
  · obtain ⟨x, hmem⟩ := hsurj y
    obtain ⟨hx, hMx⟩ := mem_linearPMapSetOp_iff.mp hmem
    exact ⟨⟨x, hx⟩, by dsimp only; rw [hMx, add_sub_cancel]⟩
  · obtain ⟨x, hx⟩ := hsurj y
    exact ⟨(x : H), mem_linearPMapSetOp_iff.mpr ⟨x.property, eq_sub_of_add_eq' hx⟩⟩

/-- On a real Hilbert space, `-M` is `m`-dissipative if and only if `linearPMapSetOp M` is
maximally monotone. -/
theorem isMDissipative_neg_iff_isMaximalMonotone (M : H →ₗ.[ℝ] H) :
    TauCeti.Semigroups.IsMDissipative (-M) ↔
      MonotoneOperator.IsMaximalMonotone (linearPMapSetOp M) := by
  rw [isMaximalMonotone_linearPMapSetOp_iff, ← isSetMonotone_linearPMapSetOp_iff,
    ← isDissipative_neg_iff_isSetMonotone]
  constructor
  · intro hMD
    refine ⟨hMD.isDissipative, fun y ↦ ?_⟩
    obtain ⟨x, hx⟩ := hMD.smul_sub_surjective one_pos y
    have hx_mem : (x : H) ∈ M.domain := by rw [← LinearPMap.neg_domain]; exact x.property
    let x' : M.domain := ⟨(x : H), hx_mem⟩
    have heq : (-M) x = -M x' := by
      rw [LinearPMap.neg_apply]; exact neg_inj.mpr (congrArg M (Subtype.ext rfl))
    exact ⟨x', by simpa only [one_smul, heq, sub_neg_eq_add] using hx⟩
  · rintro ⟨hdiss, hsurj⟩
    refine hdiss.isMDissipative one_pos fun y ↦ ?_
    obtain ⟨x, hx⟩ := hsurj y
    have hx_mem : (x : H) ∈ (-M).domain := by rw [LinearPMap.neg_domain]; exact x.property
    let x' : (-M).domain := ⟨(x : H), hx_mem⟩
    have heq : (-M) x' = -M x := by
      rw [LinearPMap.neg_apply]; exact neg_inj.mpr (congrArg M (Subtype.ext rfl))
    refine ⟨x', ?_⟩
    change (1 : ℝ) • (x' : H) - (-M) x' = y
    simpa only [one_smul, heq, sub_neg_eq_add] using hx

/-- Every maximally monotone unbounded linear operator on a real Hilbert space is densely
defined. -/
theorem dense_domain_of_isMaximalMonotone {M : H →ₗ.[ℝ] H}
    (hM : MonotoneOperator.IsMaximalMonotone (linearPMapSetOp M)) :
    Dense (M.domain : Set H) := by
  obtain ⟨hmono, hsurj⟩ := (isMaximalMonotone_linearPMapSetOp_iff M).mp hM
  rw [Submodule.dense_iff_topologicalClosure_eq_top, Submodule.topologicalClosure_eq_top_iff,
    Submodule.eq_bot_iff]
  intro z hz
  obtain ⟨x, hx⟩ := hsurj z
  have hMx : M x = z - (x : H) := eq_sub_of_add_eq' hx
  have horth : ⟪z, (x : H)⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact Submodule.inner_right_of_mem_orthogonal x.property hz
  have hnonneg : 0 ≤ ⟪M x, (x : H)⟫_ℝ := hmono x
  rw [hMx, inner_sub_left, horth, real_inner_self_eq_norm_sq, zero_sub, neg_nonneg] at hnonneg
  have hx0 : (x : H) = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (x : H)])
  have hx_sub : x = 0 := Subtype.ext hx0
  rw [← hx, hx_sub]
  simp

/-- If `linearPMapSetOp M` is maximally monotone on a real Hilbert space `H`, then `-M` generates
a strongly continuous contraction semigroup on `H`. -/
theorem exists_contractionSemigroup_of_isMaximalMonotone {M : H →ₗ.[ℝ] H}
    (hM : MonotoneOperator.IsMaximalMonotone (linearPMapSetOp M)) :
    ∃ S : TauCeti.Semigroups.ContractionSemigroup H,
      S.toStronglyContinuousSemigroup.generator = -M :=
  ((isMDissipative_neg_iff_isMaximalMonotone M).mpr hM).exists_contractionSemigroup_generator_eq
    (by rw [LinearPMap.neg_domain]; exact dense_domain_of_isMaximalMonotone hM)

/-- Shifted maximal monotone semigroup generation with explicit growth bound: if `A : H →ₗ.[ℝ] H`
on a real Hilbert space `H` and `σ : ℝ` satisfy that `A + σ I` is maximally monotone, then `-A`
generates a strongly continuous semigroup `S` on `H` with `S.HasGrowthBound σ 1`. -/
theorem exists_semigroup_hasGrowthBound_of_isMaximalMonotone_shift {A : H →ₗ.[ℝ] H} {σ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone
      (linearPMapSetOp ((σ • LinearMap.id : H →ₗ[ℝ] H) +ᵥ A))) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup H,
      S.generator = -A ∧ S.HasGrowthBound σ 1 := by
  let M : H →ₗ.[ℝ] H := (σ • LinearMap.id : H →ₗ[ℝ] H) +ᵥ A
  obtain ⟨S₀, hgen₀⟩ := exists_contractionSemigroup_of_isMaximalMonotone hA
  let S : TauCeti.Semigroups.StronglyContinuousSemigroup H :=
    S₀.toStronglyContinuousSemigroup.expShift (-σ)
  refine ⟨S, ?_, ?_⟩
  · rw [TauCeti.Semigroups.StronglyContinuousSemigroup.generator_expShift, hgen₀]
    refine LinearPMap.ext (by simp) fun x hx hy ↦ ?_
    rw [LinearPMap.subScalar_apply, LinearPMap.neg_apply, LinearPMap.neg_apply]
    have hdom_x : x ∈ A.domain := LinearPMap.neg_domain A ▸ hy
    have hM_apply : M ⟨x, LinearPMap.vadd_domain (σ • LinearMap.id : H →ₗ[ℝ] H) A ▸ hdom_x⟩ =
        σ • x + A ⟨x, hdom_x⟩ := by
      rw [LinearPMap.vadd_apply, LinearMap.smul_apply, LinearMap.id_apply]
    have hsub_eq : (⟨x, LinearPMap.neg_domain M ▸
        LinearPMap.subScalar_domain (-M) (-σ) ▸ hx⟩ : M.domain) =
        ⟨x, LinearPMap.vadd_domain (σ • LinearMap.id : H →ₗ[ℝ] H) A ▸ hdom_x⟩ :=
      Subtype.ext rfl
    have hA_eq : (⟨x, LinearPMap.neg_domain A ▸ hy⟩ : A.domain) = ⟨x, hdom_x⟩ :=
      Subtype.ext rfl
    change -M ⟨x, LinearPMap.neg_domain M ▸ LinearPMap.subScalar_domain (-M) (-σ) ▸ hx⟩ -
      (-σ) • x = -A ⟨x, LinearPMap.neg_domain A ▸ hy⟩
    rw [hsub_eq, hM_apply, hA_eq]
    module
  · simpa only [zero_sub, neg_neg] using S₀.hasGrowthBound.expShift (lambda := -σ)

/-- Shifted maximal monotone semigroup generation: if `A : H →ₗ.[ℝ] H` on a real Hilbert space `H`
and `σ : ℝ` satisfy that `A + σ I` is maximally monotone, then there exists a strongly continuous
semigroup `S` on `H` with `S.generator = -A`. -/
theorem exists_semigroup_of_isMaximalMonotone_shift {A : H →ₗ.[ℝ] H} {σ : ℝ}
    (hA : MonotoneOperator.IsMaximalMonotone
      (linearPMapSetOp ((σ • LinearMap.id : H →ₗ[ℝ] H) +ᵥ A))) :
    ∃ S : TauCeti.Semigroups.StronglyContinuousSemigroup H, S.generator = -A := by
  obtain ⟨S, hgen, _⟩ := exists_semigroup_hasGrowthBound_of_isMaximalMonotone_shift hA
  exact ⟨S, hgen⟩

end Hilbert

end MaximalMonotoneSemigroup

/-! ### 2. Inhomogeneous classical solutions for $C^1$ forcing and shifted evolution problems -/

section InhomogeneousEvolution

private lemma integrableOn_Ioc_of_continuousOn_Ici {X : Type*} [NormedAddCommGroup X] {φ : ℝ → X}
    (hφ : ContinuousOn φ (Ici 0)) (t : ℝ) : IntegrableOn φ (Ioc 0 t) volume :=
  ((hφ.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

private lemma integrableOn_Ioc_of_continuousOn_Icc {X : Type*} [NormedAddCommGroup X] {φ : ℝ → X}
    {t : ℝ} (hφ : ContinuousOn φ (Icc 0 t)) : IntegrableOn φ (Ioc 0 t) volume :=
  (hφ.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self

section ClosedGraphHelpers

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

private lemma closed_integral_mem_domain {ι : Type*} [MeasurableSpace ι] {μ : Measure ι}
    {A : X →ₗ.[ℝ] X} (hA : A.IsClosed) {φ ψ : ι → X}
    (hφ : Integrable φ μ) (hψ : Integrable ψ μ) (hmem : ∀ s, (φ s, ψ s) ∈ A.graph) :
    ∃ hdom : (∫ s, φ s ∂μ) ∈ A.domain, A ⟨∫ s, φ s ∂μ, hdom⟩ = ∫ s, ψ s ∂μ := by
  have : CompleteSpace A.graph := hA.isComplete.completeSpace_coe
  let g : ι → A.graph := fun s ↦ ⟨(φ s, ψ s), hmem s⟩
  have hiso : Isometry (Subtype.val : A.graph → X × X) := isometry_subtype_coe
  have hg : Integrable g μ := by
    rw [← hiso.lipschitzWith.integrable_comp_iff_of_antilipschitz hiso.antilipschitzWith rfl]
    exact hφ.prodMk hψ
  have hp : (∫ s, (φ s, ψ s) ∂μ) ∈ A.graph := by
    have heq : ∫ s, (φ s, ψ s) ∂μ = A.graph.subtypeL (∫ s, g s ∂μ) :=
      A.graph.subtypeL.integral_comp_comm hg
    exact heq ▸ (∫ s, g s ∂μ).property
  rw [integral_pair hφ hψ] at hp
  obtain ⟨z, hz1, hz2⟩ := (LinearPMap.mem_graph_iff A).mp hp
  dsimp only at hz1 hz2
  exact ⟨hz1 ▸ z.property, hz2 ▸ congrArg A (Subtype.ext hz1.symm)⟩

private lemma closed_setIntegral_Ioc_mem_domain {A : X →ₗ.[ℝ] X} (hA : A.IsClosed)
    {φ ψ : ℝ → X} {t : ℝ} (hφ : IntegrableOn φ (Ioc 0 t) volume)
    (hψ : IntegrableOn ψ (Ioc 0 t) volume)
    (hmem : ∀ s ∈ Ioc 0 t, ∃ hs : φ s ∈ A.domain, A ⟨φ s, hs⟩ = ψ s) :
    ∃ hdom : (∫ s in Ioc 0 t, φ s) ∈ A.domain,
      A ⟨∫ s in Ioc 0 t, φ s, hdom⟩ = ∫ s in Ioc 0 t, ψ s := by
  classical
  let φ₀ : ℝ → X := (Ioc 0 t).indicator φ
  let ψ₀ : ℝ → X := (Ioc 0 t).indicator ψ
  have hφ_eq : EqOn φ φ₀ (Ioc 0 t) := fun s hs ↦ (indicator_of_mem hs φ).symm
  have hψ_eq : EqOn ψ ψ₀ (Ioc 0 t) := fun s hs ↦ (indicator_of_mem hs ψ).symm
  have hgraph : ∀ s, (φ₀ s, ψ₀ s) ∈ A.graph := fun s ↦ by
    by_cases hs : s ∈ Ioc 0 t
    · obtain ⟨hdom_s, heq_s⟩ := hmem s hs
      simp only [φ₀, ψ₀, indicator_of_mem hs, ← heq_s]
      exact A.mem_graph ⟨φ s, hdom_s⟩
    · simp only [φ₀, ψ₀, indicator_of_notMem hs]
      exact A.graph.zero_mem
  obtain ⟨hdom₀, hmap₀⟩ := closed_integral_mem_domain hA
    (hφ.congr_fun hφ_eq measurableSet_Ioc)
    (hψ.congr_fun hψ_eq measurableSet_Ioc) hgraph
  have hint_φ : ∫ s in Ioc 0 t, φ₀ s = ∫ s in Ioc 0 t, φ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hφ_eq hs).symm
  have hint_ψ : ∫ s in Ioc 0 t, ψ₀ s = ∫ s in Ioc 0 t, ψ s :=
    setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ (hψ_eq hs).symm
  exact ⟨hint_φ ▸ hdom₀, (congrArg A (Subtype.ext hint_φ.symm)).trans (hmap₀.trans hint_ψ)⟩

end ClosedGraphHelpers

section DuhamelC1

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Every `ContDiffOn ℝ 1` map on a closed half-line `[a, ∞)` admits a continuous derivative
within `[a, ∞)`. -/
theorem exists_continuousOn_hasDerivWithinAt_of_contDiffOn_Ici {F : ℝ → X} {a : ℝ}
    (hF : ContDiffOn ℝ 1 F (Set.Ici a)) :
    ∃ F' : ℝ → X, ContinuousOn F' (Set.Ici a) ∧
      ∀ t ∈ Set.Ici a, HasDerivWithinAt F (F' t) (Set.Ici a) t :=
  ⟨derivWithin F (Set.Ici a), hF.continuousOn_derivWithin (uniqueDiffOn_Ici a) le_rfl,
    fun t ht ↦ (hF.differentiableOn one_ne_zero t ht).hasDerivWithinAt⟩

variable [CompleteSpace X]

private lemma duhamel_zero_mem_domain_of_hasDerivWithinAt
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {F F' : ℝ → X}
    (hF'_cont : ContinuousOn F' (Ici 0))
    (hF_deriv : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (F' t) (Ici 0) t)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ hzt : S.duhamel F 0 t ∈ S.generator.domain,
      S.generator ⟨S.duhamel F 0 t, hzt⟩ = S.duhamel F' (F 0) t - F t := by
  have hF_cont : ContinuousOn F (Ici 0) := fun s hs ↦ (hF_deriv s hs).continuousWithinAt
  have hF_ftc : ∀ s : ℝ, 0 ≤ s → ∫ θ in Ioc 0 s, F' θ = F s - F 0 := fun s hs ↦ by
    rw [← intervalIntegral.integral_of_le hs]
    exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs
      (hF_cont.mono Icc_subset_Ici_self)
      (fun θ hθ ↦ (hF_deriv θ hθ.1.le).mono (Ioi_subset_Ici_iff.mpr hθ.1.le))
      (hF'_cont.mono (uIcc_of_le hs ▸ Icc_subset_Ici_self)).intervalIntegrable
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp only [S.duhamel_zero_right, sub_self]
    exact ⟨S.generator.domain.zero_mem, S.generator.map_zero⟩
  · -- Term 1: constant part `F 0`
    have hconst_chg : (∫ s in Ioc 0 t, S.realOperator (t - s) (F 0)) =
        ∫ r in Ioc 0 t, S.realOperator r (F 0) := by
      rw [← intervalIntegral.integral_of_le ht_pos.le,
        intervalIntegral.integral_comp_sub_left (fun r ↦ S.realOperator r (F 0)) t,
        sub_self, sub_zero, intervalIntegral.integral_of_le ht_pos.le]
    have hm0 := S.isMildSolution_realOperator (F 0)
    have hdom₁ : (∫ s in Ioc 0 t, S.realOperator (t - s) (F 0)) ∈ S.generator.domain :=
      hconst_chg.symm ▸ hm0.integral_mem_domain ht_pos.le
    have hmap₁ : S.generator ⟨∫ s in Ioc 0 t, S.realOperator (t - s) (F 0), hdom₁⟩ =
        S.realOperator t (F 0) - F 0 :=
      (congrArg S.generator (Subtype.ext hconst_chg)).trans (hm0.map_integral_eq_sub ht_pos.le)
    -- Term 2: double-integral Fubini swap for `F'`
    let K : ℝ → ℝ → X := fun s θ ↦ if θ < s then S.realOperator (t - s) (F' θ) else 0
    have hjoint : ContinuousOn (fun p : ℝ × ℝ ↦ S.realOperator (t - p.1) (F' p.2))
        (Icc 0 t ×ˢ Icc 0 t) :=
      S.continuousOn_realOperator_apply ((continuous_const.sub continuous_fst).continuousOn)
        (hF'_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2.1)
    have hbase_int : IntegrableOn (fun p : ℝ × ℝ ↦ S.realOperator (t - p.1) (F' p.2))
        (Ioc 0 t ×ˢ Ioc 0 t) (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (hjoint.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    have hK_eq : Function.uncurry K =
        {p : ℝ × ℝ | p.2 < p.1}.indicator (fun p ↦ S.realOperator (t - p.1) (F' p.2)) := by
      ext ⟨s, θ⟩; simp [K, Set.indicator_apply]
    have hK_int : Integrable (Function.uncurry K)
        ((volume.restrict (Ioc 0 t)).prod (volume.restrict (Ioc 0 t))) := by
      rw [Measure.prod_restrict, ← IntegrableOn, hK_eq, IntegrableOn,
        integrable_indicator_iff (isOpen_lt continuous_snd continuous_fst).measurableSet]
      exact hbase_int.integrable.mono_measure Measure.restrict_le_self
    have houter_eq : (∫ s in Ioc 0 t, ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ)) =
        ∫ s in Ioc 0 t, ∫ θ in Ioc 0 t, K s θ :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
        rw [integral_Ioc_eq_integral_Ioo]
        have hsub : Ioo 0 s = Iio s ∩ Ioc 0 t := Set.ext fun θ ↦
          ⟨fun h ↦ ⟨h.2, h.1, h.2.le.trans hs.2⟩, fun h ↦ ⟨h.2.1, h.1⟩⟩
        have hind : (fun θ ↦ K s θ) = (Iio s).indicator (fun θ ↦ S.realOperator (t - s) (F' θ)) :=
          funext fun θ ↦ by simp [K, Set.indicator_apply]
        rw [hind, integral_indicator measurableSet_Iio,
          Measure.restrict_restrict measurableSet_Iio, hsub]
    have hinner_eq : ∀ θ ∈ Ioc 0 t,
        (∫ s in Ioc 0 t, K s θ) = ∫ r in Ioc 0 (t - θ), S.realOperator r (F' θ) := fun θ hθ ↦ by
      have hinter : Ioi θ ∩ Ioc 0 t = Ioc θ t := Set.ext fun s ↦
        ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hθ.1.trans h.1, h.2⟩⟩
      have hind : (fun s ↦ K s θ) = (Ioi θ).indicator (fun s ↦ S.realOperator (t - s) (F' θ)) :=
        funext fun s ↦ by simp [K, Set.indicator_apply]
      rw [hind, integral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        hinter, ← intervalIntegral.integral_of_le hθ.2,
        intervalIntegral.integral_comp_sub_left (fun r ↦ S.realOperator r (F' θ)) t, sub_self,
        intervalIntegral.integral_of_le (sub_nonneg.mpr hθ.2)]
    let φ : ℝ → X := fun θ ↦ ∫ r in Ioc 0 (t - θ), S.realOperator r (F' θ)
    let ψ : ℝ → X := fun θ ↦ S.realOperator (t - θ) (F' θ) - F' θ
    have hint_swap : (∫ s in Ioc 0 t, ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ)) =
        ∫ θ in Ioc 0 t, φ θ :=
      houter_eq.trans ((integral_integral_swap hK_int).trans
        (setIntegral_congr_fun measurableSet_Ioc hinner_eq))
    have hφ_int : IntegrableOn φ (Ioc 0 t) volume := hK_int.integral_prod_right.congr
      (ae_restrict_of_forall_mem measurableSet_Ioc fun θ hθ ↦ hinner_eq θ hθ)
    have hF'_int := integrableOn_Ioc_of_continuousOn_Ici hF'_cont t
    have hStF'_int : IntegrableOn (fun θ ↦ S.realOperator (t - θ) (F' θ)) (Ioc 0 t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc <|
        S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
          (hF'_cont.mono Icc_subset_Ici_self)
    obtain ⟨hdom_φ, hmap_φ⟩ := closed_setIntegral_Ioc_mem_domain S.isClosed_generator
      hφ_int (hStF'_int.sub hF'_int) fun θ hθ ↦
        ⟨(S.isMildSolution_realOperator (F' θ)).integral_mem_domain (sub_nonneg.mpr hθ.2),
          (S.isMildSolution_realOperator (F' θ)).map_integral_eq_sub (sub_nonneg.mpr hθ.2)⟩
    have hdom₂ : (∫ s in Ioc 0 t, ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ)) ∈
        S.generator.domain := hint_swap.symm ▸ hdom_φ
    have hmap₂ : S.generator
        ⟨∫ s in Ioc 0 t, ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ), hdom₂⟩ =
        (∫ θ in Ioc 0 t, S.realOperator (t - θ) (F' θ)) - (F t - F 0) := by
      calc S.generator ⟨_, hdom₂⟩
          = S.generator ⟨∫ θ in Ioc 0 t, φ θ, hdom_φ⟩ :=
            congrArg S.generator (Subtype.ext hint_swap)
        _ = ∫ θ in Ioc 0 t, ψ θ := hmap_φ
        _ = (∫ θ in Ioc 0 t, S.realOperator (t - θ) (F' θ)) - ∫ θ in Ioc 0 t, F' θ :=
            integral_sub hStF'_int hF'_int
        _ = (∫ θ in Ioc 0 t, S.realOperator (t - θ) (F' θ)) - (F t - F 0) := by
            rw [hF_ftc t ht_pos.le]
    -- Combine Term 1 and Term 2 with `S.duhamel F 0 t`
    have hStF0_int : IntegrableOn (fun s ↦ S.realOperator (t - s) (F 0)) (Ioc 0 t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc <|
        S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
          continuousOn_const
    have hStF_int : IntegrableOn (fun s ↦ S.realOperator (t - s) (F s)) (Ioc 0 t) volume :=
      integrableOn_Ioc_of_continuousOn_Icc <|
        S.continuousOn_realOperator_apply ((continuous_const.sub continuous_id).continuousOn)
          (hF_cont.mono Icc_subset_Ici_self)
    have hpoint : EqOn (fun s ↦ ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ))
        (fun s ↦ S.realOperator (t - s) (F s) - S.realOperator (t - s) (F 0)) (Ioc 0 t) :=
      fun s hs ↦ by
        dsimp only
        rw [(S.realOperator (t - s)).integral_comp_comm
            (integrableOn_Ioc_of_continuousOn_Ici hF'_cont s),
          hF_ftc s hs.1.le, map_sub]
    have hdouble_int :
        IntegrableOn (fun s ↦ ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ)) (Ioc 0 t) volume :=
      (hStF_int.sub hStF0_int).congr_fun hpoint.symm measurableSet_Ioc
    have hduhamel_split : S.duhamel F 0 t =
        (∫ s in Ioc 0 t, S.realOperator (t - s) (F 0)) +
          ∫ s in Ioc 0 t, ∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ) := by
      rw [S.duhamel_apply, map_zero, zero_add, ← integral_add hStF0_int hdouble_int]
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hps : (∫ θ in Ioc 0 s, S.realOperator (t - s) (F' θ)) =
          S.realOperator (t - s) (F s) - S.realOperator (t - s) (F 0) := hpoint hs
      rw [hps, add_sub_cancel]
    have hdom_sum : S.duhamel F 0 t ∈ S.generator.domain :=
      hduhamel_split ▸ S.generator.domain.add_mem hdom₁ hdom₂
    refine ⟨hdom_sum, ?_⟩
    have hsub_add : (⟨S.duhamel F 0 t, hdom_sum⟩ : S.generator.domain) =
        ⟨_, hdom₁⟩ + ⟨_, hdom₂⟩ := Subtype.ext hduhamel_split
    rw [hsub_add, S.generator.map_add, hmap₁, hmap₂, S.duhamel_apply]; abel

/-- If `x ∈ S.domain` and `F : ℝ → X` admits a continuous derivative `F'` within `[0, ∞)` on a
Banach space `X`, then Duhamel's formula `S.duhamel F x` is a classical solution of
`u'(t) = S.generator (u(t)) + F(t)`, `u(0) = x` on `[0, ∞)`. -/
theorem isInhomogeneousClassicalSolution_duhamel_of_hasDerivWithinAt
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {F : ℝ → X} {x : X} (hx : x ∈ S.domain)
    (hF : ∃ F' : ℝ → X, ContinuousOn F' (Set.Ici 0) ∧
      ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt F (F' t) (Set.Ici 0) t) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator F x (S.duhamel F x) := by
  obtain ⟨F', hF'_cont, hF_deriv⟩ := hF
  have hF_cont : ContinuousOn F (Ici 0) := fun s hs ↦ (hF_deriv s hs).continuousWithinAt
  let w' : ℝ → X := S.duhamel F' (F 0)
  have hw'_cont : ContinuousOn w' (Ici 0) := S.continuousOn_duhamel hF'_cont (F 0)
  have hz_dom := fun t (ht : 0 ≤ t) ↦
    duhamel_zero_mem_domain_of_hasDerivWithinAt S hF'_cont hF_deriv ht
  have hmild_F := S.isInhomogeneousMildSolution_duhamel hF_cont 0
  have hint_eq : ∀ t : ℝ, 0 ≤ t → S.duhamel F 0 t = ∫ s in (0 : ℝ)..t, w' s := fun t ht ↦ by
    obtain ⟨_, hmap_int⟩ := closed_setIntegral_Ioc_mem_domain S.isClosed_generator
      (integrableOn_Ioc_of_continuousOn_Ici (S.continuousOn_duhamel hF_cont 0) t)
      (integrableOn_Ioc_of_continuousOn_Ici (hw'_cont.sub hF_cont) t) fun s hs ↦ hz_dom s hs.1.le
    have h1 : S.generator ⟨∫ s in Ioc 0 t, S.duhamel F 0 s, hmild_F.integral_mem_domain ht⟩ =
        S.duhamel F 0 t - ∫ s in Ioc 0 t, F s := by
      simpa only [sub_zero] using hmild_F.map_integral_eq ht
    have h2 : S.generator ⟨∫ s in Ioc 0 t, S.duhamel F 0 s, hmild_F.integral_mem_domain ht⟩ =
        (∫ s in Ioc 0 t, w' s) - ∫ s in Ioc 0 t, F s :=
      (congrArg S.generator (Subtype.ext rfl)).trans
        (hmap_int.trans (integral_sub (integrableOn_Ioc_of_continuousOn_Ici hw'_cont t)
          (integrableOn_Ioc_of_continuousOn_Ici hF_cont t)))
    rw [intervalIntegral.integral_of_le ht]
    exact sub_left_inj.mp (h1.symm.trans h2)
  have hz_class :
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator F 0 (S.duhamel F 0) := by
    rw [TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
    refine ⟨S.duhamel_zero_right F 0, w', hw'_cont, fun t ht ↦ ?_⟩
    obtain ⟨hzt, hzeq⟩ := hz_dom t ht
    have hprim_deriv : HasDerivWithinAt (fun r ↦ ∫ s in (0 : ℝ)..r, w' s) (w' t) (Ici 0) t := by
      have hiiv : IntervalIntegrable w' volume 0 t :=
        (hw'_cont.mono (uIcc_of_le ht ▸ Icc_subset_Ici_self)).intervalIntegrable
      rcases ht.eq_or_lt with rfl | ht_pos
      · exact intervalIntegral.integral_hasDerivWithinAt_right hiiv
          ((hw'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi 0) ((hw'_cont 0 self_mem_Ici).mono Ioi_subset_Ici_self)
      · exact (intervalIntegral.integral_hasDerivAt_right hiiv
          ((hw'_cont.mono Ioi_subset_Ici_self).stronglyMeasurableAtFilter isOpen_Ioi t ht_pos)
          ((hw'_cont t ht_pos.le).continuousAt (Ici_mem_nhds ht_pos))).hasDerivWithinAt
    refine ⟨hzt, hprim_deriv.congr (fun r hr ↦ hint_eq r hr) (hint_eq t ht), ?_⟩
    rw [hzeq]; abel
  have hsum :=
    ((S.isClassicalSolution_realOperator ⟨x, hx⟩).isInhomogeneousClassicalSolution_zero).add
      hz_class
  rw [zero_add, add_zero] at hsum
  exact hsum.congr (Set.eqOn_refl F _)
    fun t _ ↦ (S.duhamel_eq_realOperator_add_duhamel_zero F x t).symm

/-- Classical solvability of the inhomogeneous abstract Cauchy problem under $C^1$ forcing: if `X`
is a Banach space, `S` is a strongly continuous semigroup on `X`, `x ∈ S.domain`, and `F : ℝ → X`
satisfies `ContDiffOn ℝ 1 F (Set.Ici 0)`, then `S.duhamel F x` is an inhomogeneous classical
solution for `S.generator`. -/
theorem isInhomogeneousClassicalSolution_duhamel_of_c1
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup X) {F : ℝ → X} {x : X}
    (hx : x ∈ S.domain) (hF : ContDiffOn ℝ 1 F (Set.Ici 0)) :
    TauCeti.Semigroups.IsInhomogeneousClassicalSolution S.generator F x (S.duhamel F x) :=
  isInhomogeneousClassicalSolution_duhamel_of_hasDerivWithinAt S hx
    (exists_continuousOn_hasDerivWithinAt_of_contDiffOn_Ici hF)

end DuhamelC1

section ShiftedEvolution

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- A classical solution on `[0, ∞)` of $\dot{v}(t) + A v(t) = F(t)$ with $v(0) = v_0$. -/
def IsGlobalEvolutionSol (A : H →ₗ.[ℝ] H) (F : ℝ → H) (v₀ : H) (v : ℝ → H) : Prop :=
  v 0 = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t → ∃ ht : v t ∈ A.domain,
      HasDerivWithinAt v (v' t) (Set.Ici 0) t ∧ v' t + A ⟨v t, ht⟩ = F t

/-- Equational unfolding of `IsGlobalEvolutionSol`. -/
theorem isGlobalEvolutionSol_def (A : H →ₗ.[ℝ] H) (F : ℝ → H) (v₀ : H) (v : ℝ → H) :
    IsGlobalEvolutionSol A F v₀ v =
      (v 0 = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ ht : v t ∈ A.domain,
          HasDerivWithinAt v (v' t) (Set.Ici 0) t ∧ v' t + A ⟨v t, ht⟩ = F t) := by
  rw [IsGlobalEvolutionSol]

/-- Logical unfolding of `IsGlobalEvolutionSol`. -/
@[simp, grind =]
theorem isGlobalEvolutionSol_iff {A : H →ₗ.[ℝ] H} {F : ℝ → H} {v₀ : H} {v : ℝ → H} :
    IsGlobalEvolutionSol A F v₀ v ↔
      v 0 = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t → ∃ ht : v t ∈ A.domain,
          HasDerivWithinAt v (v' t) (Set.Ici 0) t ∧ v' t + A ⟨v t, ht⟩ = F t := by
  rw [IsGlobalEvolutionSol]

/-- `IsGlobalEvolutionSol A F v₀ v` is equivalent to `IsInhomogeneousClassicalSolution (-A) F v₀ v`.
-/
theorem isGlobalEvolutionSol_iff_isInhomogeneousClassicalSolution_neg
    {A : H →ₗ.[ℝ] H} {F : ℝ → H} {v₀ : H} {v : ℝ → H} :
    IsGlobalEvolutionSol A F v₀ v ↔
      TauCeti.Semigroups.IsInhomogeneousClassicalSolution (-A) F v₀ v := by
  rw [isGlobalEvolutionSol_iff, TauCeti.Semigroups.isInhomogeneousClassicalSolution_iff]
  refine and_congr_right fun _ ↦ exists_congr fun v' ↦ and_congr_right fun _ ↦
    forall₂_congr fun t _ ↦ ⟨fun ⟨ht, hd, heq⟩ ↦ ?_, fun ⟨ht, hd, heq⟩ ↦ ?_⟩
  · have hmem : v t ∈ (-A).domain := by rw [LinearPMap.neg_domain]; exact ht
    refine ⟨hmem, hd, ?_⟩
    have hneg : (-A) ⟨v t, hmem⟩ = -A ⟨v t, ht⟩ := by rw [LinearPMap.neg_apply]
    rw [hneg, ← heq]; abel
  · have hmem : v t ∈ A.domain := by rw [← LinearPMap.neg_domain]; exact ht
    refine ⟨hmem, hd, ?_⟩
    have hneg : (-A) ⟨v t, ht⟩ = -A ⟨v t, hmem⟩ := by rw [LinearPMap.neg_apply]
    rw [heq, hneg]; abel

/-- A classical solution on `[a, b]` of $\dot{v}(t) + A v(t) = F(t)$ with $v(a) = v_0$. -/
def IsIntervalEvolutionSol (A : H →ₗ.[ℝ] H) (F : ℝ → H) (a b : ℝ) (v₀ : H) (v : ℝ → H) : Prop :=
  v a = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Icc a b) ∧
    ∀ t ∈ Set.Icc a b, ∃ ht : v t ∈ A.domain,
      HasDerivWithinAt v (v' t) (Set.Icc a b) t ∧ v' t + A ⟨v t, ht⟩ = F t

/-- Equational unfolding of `IsIntervalEvolutionSol`. -/
theorem isIntervalEvolutionSol_def (A : H →ₗ.[ℝ] H) (F : ℝ → H) (a b : ℝ) (v₀ : H) (v : ℝ → H) :
    IsIntervalEvolutionSol A F a b v₀ v =
      (v a = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, ∃ ht : v t ∈ A.domain,
          HasDerivWithinAt v (v' t) (Set.Icc a b) t ∧ v' t + A ⟨v t, ht⟩ = F t) := by
  rw [IsIntervalEvolutionSol]

/-- Logical unfolding of `IsIntervalEvolutionSol`. -/
@[simp, grind =]
theorem isIntervalEvolutionSol_iff {A : H →ₗ.[ℝ] H} {F : ℝ → H} {a b : ℝ} {v₀ : H} {v : ℝ → H} :
    IsIntervalEvolutionSol A F a b v₀ v ↔
      v a = v₀ ∧ ∃ v' : ℝ → H, ContinuousOn v' (Set.Icc a b) ∧
        ∀ t ∈ Set.Icc a b, ∃ ht : v t ∈ A.domain,
          HasDerivWithinAt v (v' t) (Set.Icc a b) t ∧ v' t + A ⟨v t, ht⟩ = F t := by
  rw [IsIntervalEvolutionSol]

/-- An interval evolution solution takes value `v₀` at the left endpoint `a`. -/
theorem IsIntervalEvolutionSol.apply_left {A : H →ₗ.[ℝ] H} {F : ℝ → H} {a b : ℝ} {v₀ : H}
    {v : ℝ → H} (hv : IsIntervalEvolutionSol A F a b v₀ v) : v a = v₀ := hv.1

/-- Every value `v t` of an interval evolution solution on `Set.Icc a b` lies in `A.domain`. -/
theorem IsIntervalEvolutionSol.mem_domain {A : H →ₗ.[ℝ] H} {F : ℝ → H} {a b : ℝ} {v₀ : H}
    {v : ℝ → H} (hv : IsIntervalEvolutionSol A F a b v₀ v) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    v t ∈ A.domain := (hv.2.choose_spec.2 t ht).choose

/-- Derivative within `[a, b]` of an interval evolution solution at `t ∈ Set.Icc a b`. -/
theorem IsIntervalEvolutionSol.hasDerivWithinAt {A : H →ₗ.[ℝ] H} {F : ℝ → H} {a b : ℝ} {v₀ : H}
    {v : ℝ → H} (hv : IsIntervalEvolutionSol A F a b v₀ v) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    HasDerivWithinAt v (F t - A ⟨v t, hv.mem_domain ht⟩) (Set.Icc a b) t := by
  obtain ⟨_, hd, heq⟩ := hv.2.choose_spec.2 t ht; rwa [eq_sub_of_add_eq heq] at hd

/-- Every interval evolution solution on `[a, b]` is continuous on `[a, b]`. -/
theorem IsIntervalEvolutionSol.continuousOn {A : H →ₗ.[ℝ] H} {F : ℝ → H} {a b : ℝ} {v₀ : H}
    {v : ℝ → H} (hv : IsIntervalEvolutionSol A F a b v₀ v) : ContinuousOn v (Set.Icc a b) :=
  fun _ ht ↦ (hv.hasDerivWithinAt ht).continuousWithinAt

/-- Congruence of `IsIntervalEvolutionSol` under agreement of `F` and `v` on `[a, b]`. -/
theorem IsIntervalEvolutionSol.congr {A : H →ₗ.[ℝ] H} {F₁ F₂ : ℝ → H} {a b : ℝ} {v₀ : H}
    {v₁ v₂ : ℝ → H} (hv : IsIntervalEvolutionSol A F₁ a b v₀ v₁) (hab : a ≤ b)
    (hF : Set.EqOn F₁ F₂ (Set.Icc a b)) (hv_eq : Set.EqOn v₁ v₂ (Set.Icc a b)) :
    IsIntervalEvolutionSol A F₂ a b v₀ v₂ := by
  obtain ⟨h0, v', hv'_cont, hderiv⟩ := hv
  refine ⟨(hv_eq ⟨le_rfl, hab⟩).symm.trans h0, v', hv'_cont, fun t ht ↦ ?_⟩
  obtain ⟨hvt, hd, heq⟩ := hderiv t ht
  refine ⟨hv_eq ht ▸ hvt, hd.congr (fun s hs ↦ (hv_eq hs).symm) (hv_eq ht).symm, ?_⟩
  rw [← hF ht, ← heq]
  exact congrArg (v' t + ·) (congrArg A (Subtype.ext (hv_eq ht).symm))

/-- Restricting a global evolution solution on `[0, ∞)` to `[a, b]` (`0 ≤ a`) yields an interval
evolution solution with initial state `v a`. -/
theorem IsGlobalEvolutionSol.isIntervalEvolutionSol {A : H →ₗ.[ℝ] H} {F : ℝ → H} {v₀ : H}
    {v : ℝ → H} (hv : IsGlobalEvolutionSol A F v₀ v) {a b : ℝ} (ha : 0 ≤ a) :
    IsIntervalEvolutionSol A F a b (v a) v := by
  obtain ⟨_, v', hv'_cont, hderiv⟩ := hv
  have hsub : Set.Icc a b ⊆ Set.Ici 0 := fun s hs ↦ ha.trans hs.1
  refine ⟨rfl, v', hv'_cont.mono hsub, fun t ht ↦ ?_⟩
  obtain ⟨hvt, hd, heq⟩ := hderiv t (hsub ht)
  exact ⟨hvt, hd.mono hsub, heq⟩

section CompleteSpace

variable [CompleteSpace H]

/-- Global existence on `[0, ∞)` for $\dot{v} + A v = F$, $v(0) = v_0$: if `-A = S.generator`,
`v₀ ∈ A.domain`, and `ContDiffOn ℝ 1 F (Set.Ici 0)`, then `S.duhamel F v₀` solves
`IsGlobalEvolutionSol A F v₀`. -/
theorem isGlobalEvolutionSol_duhamel_of_c1 {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {v₀ : H} (hv₀ : v₀ ∈ A.domain) (hF : ContDiffOn ℝ 1 F (Set.Ici 0)) :
    IsGlobalEvolutionSol A F v₀ (S.duhamel F v₀) := by
  rw [isGlobalEvolutionSol_iff_isInhomogeneousClassicalSolution_neg, hgen]
  have hv₀_dom : v₀ ∈ S.domain := by
    rw [← S.generator_domain, ← hgen, LinearPMap.neg_domain]; exact hv₀
  exact isInhomogeneousClassicalSolution_duhamel_of_c1 S hv₀_dom hF

/-- Uniqueness for `IsGlobalEvolutionSol` on `[0, ∞)` when `-A = S.generator`. -/
theorem IsGlobalEvolutionSol.unique {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {v₀ : H} {u v : ℝ → H}
    (hu : IsGlobalEvolutionSol A F v₀ u) (hv : IsGlobalEvolutionSol A F v₀ v) :
    Set.EqOn u v (Set.Ici 0) := by
  have hu' := isGlobalEvolutionSol_iff_isInhomogeneousClassicalSolution_neg.mp hu
  have hv' := isGlobalEvolutionSol_iff_isInhomogeneousClassicalSolution_neg.mp hv
  rw [hgen] at hu' hv'; exact hu'.unique hv'

/-- Every global evolution solution for `-A = S.generator` with continuous forcing agrees on
`[0, ∞)` with Duhamel's formula `S.duhamel F v₀`. -/
theorem IsGlobalEvolutionSol.eq_duhamel {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} (hF : ContinuousOn F (Set.Ici 0)) {v₀ : H} {v : ℝ → H}
    (hv : IsGlobalEvolutionSol A F v₀ v) {t : ℝ} (ht : 0 ≤ t) :
    v t = S.duhamel F v₀ t := by
  have hv' := isGlobalEvolutionSol_iff_isInhomogeneousClassicalSolution_neg.mp hv
  rw [hgen] at hv'; exact hv'.eq_duhamel hF ht

/-- Global existence and uniqueness on `[0, ∞)` for $\dot{v} + A v = F$, $v(0) = v_0$ under
`-A = S.generator`, `v₀ ∈ A.domain`, and `ContDiffOn ℝ 1 F (Set.Ici 0)`. -/
theorem exists_isGlobalEvolutionSol_and_unique {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {v₀ : H} (hv₀ : v₀ ∈ A.domain) (hF : ContDiffOn ℝ 1 F (Set.Ici 0)) :
    IsGlobalEvolutionSol A F v₀ (S.duhamel F v₀) ∧
      ∀ v : ℝ → H, IsGlobalEvolutionSol A F v₀ v → Set.EqOn v (S.duhamel F v₀) (Set.Ici 0) :=
  ⟨isGlobalEvolutionSol_duhamel_of_c1 hgen hv₀ hF,
    fun _ hv ↦ hv.unique hgen (isGlobalEvolutionSol_duhamel_of_c1 hgen hv₀ hF)⟩

private lemma hasDerivWithinAt_interpolate_interval
    (S : TauCeti.Semigroups.StronglyContinuousSemigroup H) {T : ℝ} {u u' : ℝ → H}
    (hu_dom : ∀ r ∈ Icc 0 T, u r ∈ S.generator.domain)
    (hu_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (u' r) (Icc 0 T) r)
    {s r : ℝ} (hs : s ∈ Icc 0 T) (hr : r ∈ Ico 0 s) :
    HasDerivWithinAt (fun τ ↦ S.realOperator (s - τ) (u τ))
      (S.realOperator (s - r) (u' r - S.generator ⟨u r, hu_dom r ⟨hr.1, hr.2.le.trans hs.2⟩⟩))
      (Ici r) r := by
  have hrT : r ∈ Icc 0 T := ⟨hr.1, hr.2.le.trans hs.2⟩
  let a : H := S.generator ⟨u r, hu_dom r hrT⟩
  have hdom : u r ∈ S.domain := by rw [← S.generator_domain]; exact hu_dom r hrT
  have hfull := S.realOperator_hasDerivWithinAt_Ici ⟨u r, hdom⟩ (sub_pos.mpr hr.2).le
  rw [S.realOperator_generator_map ⟨u r, hdom⟩] at hfull
  have hback : HasDerivWithinAt (fun τ ↦ S.realOperator (s - τ) (u r))
      (-S.realOperator (s - r) a) (Ici r) r :=
    ((hfull.hasDerivAt (Ici_mem_nhds (sub_pos.mpr hr.2))).comp_const_sub s r).hasDerivWithinAt
  have hquot_Ioo : HasDerivWithinAt u (u' r) (Ioo r T) r :=
    (hu_deriv r hrT).mono fun τ hτ ↦ ⟨hr.1.trans hτ.1.le, hτ.2.le⟩
  have hquot : HasDerivWithinAt u (u' r) (Ici r) r :=
    hasDerivWithinAt_Ioi_iff_Ici.mp <| hquot_Ioo.mono_of_mem_nhdsWithin <|
      inter_mem_nhdsWithin _ (Iio_mem_nhds (hr.2.trans_le hs.2))
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hquot hback ⊢
  have htime : Tendsto (fun τ : ℝ ↦ s - τ) (𝓝[>] r) (𝓝 (s - r)) :=
    ((continuous_sub_left s).tendsto r).mono_left nhdsWithin_le_nhds
  have hsum := (S.tendsto_realOperator_apply htime hquot).add hback
  rw [map_sub, sub_eq_add_neg]
  refine hsum.congr fun τ ↦ ?_
  simp only [slope_def_module, map_smul, map_sub, smul_sub]; abel

/-- Existence on `[a, b]` for $\dot{v} + A v = F$, $v(a) = v_0$: if `-A = S.generator`, `0 ≤ a`,
`v₀ ∈ A.domain`, and `ContDiffOn ℝ 1 F (Set.Ici 0)`, then
`t ↦ S.duhamel (fun s ↦ F (a + s)) v₀ (t - a)` solves `IsIntervalEvolutionSol A F a b v₀`. -/
theorem isIntervalEvolutionSol_duhamel_shift {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {a b : ℝ} (ha : 0 ≤ a) {v₀ : H} (hv₀ : v₀ ∈ A.domain)
    (hF : ContDiffOn ℝ 1 F (Set.Ici 0)) :
    IsIntervalEvolutionSol A F a b v₀ (fun t ↦ S.duhamel (fun s ↦ F (a + s)) v₀ (t - a)) := by
  let Fa : ℝ → H := fun s ↦ F (a + s)
  have hFa : ContDiffOn ℝ 1 Fa (Set.Ici 0) :=
    hF.comp (contDiff_const.add contDiff_id).contDiffOn fun s hs ↦ add_nonneg ha hs
  obtain ⟨_, u', hu'_cont, hu_d⟩ := isGlobalEvolutionSol_duhamel_of_c1 hgen hv₀ hFa
  refine ⟨by simp, fun t ↦ u' (t - a),
    hu'_cont.comp (continuous_id.sub continuous_const).continuousOn
      (fun t ht ↦ sub_nonneg.mpr ht.1), fun t ht ↦ ?_⟩
  obtain ⟨hut, hd, heq⟩ := hu_d (t - a) (sub_nonneg.mpr ht.1)
  have hd_shift : HasDerivWithinAt (fun r ↦ S.duhamel Fa v₀ (r - a)) (u' (t - a))
      (Set.Icc a b) t := by
    have hcomp := hd.scomp t ((hasDerivWithinAt_id t (Set.Icc a b)).sub_const a)
      (fun r hr ↦ sub_nonneg.mpr hr.1)
    simp only [Function.comp_def, one_smul] at hcomp
    exact hcomp.congr (fun _ _ ↦ rfl) rfl
  refine ⟨hut, hd_shift, ?_⟩
  rw [heq]; simp [Fa]

/-- Uniqueness of interval evolution solutions on `[a, b]` when `-A = S.generator` (requiring no
regularity assumption on `F`). -/
theorem IsIntervalEvolutionSol.unique {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {a b : ℝ} {v₀ : H} {v₁ v₂ : ℝ → H}
    (hv₁ : IsIntervalEvolutionSol A F a b v₀ v₁)
    (hv₂ : IsIntervalEvolutionSol A F a b v₀ v₂) :
    Set.EqOn v₁ v₂ (Set.Icc a b) := by
  intro t ht
  set T : ℝ := b - a
  let u : ℝ → H := fun r ↦ v₁ (a + r) - v₂ (a + r)
  have hv₁_cont : ContinuousOn v₁ (Icc a b) := hv₁.continuousOn
  have hv₂_cont : ContinuousOn v₂ (Icc a b) := hv₂.continuousOn
  obtain ⟨h10, v₁', _, hd₁⟩ := hv₁
  obtain ⟨h20, v₂', _, hd₂⟩ := hv₂
  let u' : ℝ → H := fun r ↦ v₁' (a + r) - v₂' (a + r)
  have hmaps : MapsTo (fun r ↦ a + r) (Icc 0 T) (Icc a b) :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    (hv₁_cont.sub hv₂_cont).comp (continuous_const.add continuous_id).continuousOn hmaps
  have hu_dom : ∀ r ∈ Icc 0 T, u r ∈ S.generator.domain := fun r hr ↦ by
    rw [← hgen, LinearPMap.neg_domain]
    exact A.domain.sub_mem (hd₁ (a + r) (hmaps hr)).choose (hd₂ (a + r) (hmaps hr)).choose
  have hu_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (u' r) (Icc 0 T) r := fun r hr ↦ by
    have h1 := ((hd₁ (a + r) (hmaps hr)).choose_spec.1).scomp r
      ((hasDerivWithinAt_id r (Icc 0 T)).const_add a) hmaps
    have h2 := ((hd₂ (a + r) (hmaps hr)).choose_spec.1).scomp r
      ((hasDerivWithinAt_id r (Icc 0 T)).const_add a) hmaps
    have hsub := h1.sub h2
    simp only [Function.comp_def, one_smul] at hsub
    exact hsub.congr (fun _ _ ↦ rfl) rfl
  have hu_eq : ∀ r (hr : r ∈ Icc 0 T), u' r = S.generator ⟨u r, hu_dom r hr⟩ := fun r hr ↦ by
    obtain ⟨hm₁, _, heq₁⟩ := hd₁ (a + r) (hmaps hr)
    obtain ⟨hm₂, _, heq₂⟩ := hd₂ (a + r) (hmaps hr)
    have hA_sub : A ⟨u r, A.domain.sub_mem hm₁ hm₂⟩ = A ⟨v₁ (a + r), hm₁⟩ - A ⟨v₂ (a + r), hm₂⟩ :=
      (congrArg A (show (⟨u r, A.domain.sub_mem hm₁ hm₂⟩ : A.domain) =
        ⟨v₁ (a + r), hm₁⟩ - ⟨v₂ (a + r), hm₂⟩ from Subtype.ext rfl)).trans (A.map_sub _ _)
    have hS_neg : S.generator ⟨u r, hu_dom r hr⟩ = -A ⟨u r, A.domain.sub_mem hm₁ hm₂⟩ := by
      have hmem_neg : u r ∈ (-A).domain := by
        rw [LinearPMap.neg_domain]; exact A.domain.sub_mem hm₁ hm₂
      have hc := LinearPMap.congr_fun hgen.symm (hu_dom r hr) hmem_neg
      exact hc.trans (by rw [LinearPMap.neg_apply])
    rw [hS_neg, hA_sub]; dsimp only [u']
    rw [eq_sub_of_add_eq heq₁, eq_sub_of_add_eq heq₂]; abel
  set s : ℝ := t - a
  have hs : s ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have hconst := S.realOperator_apply_eq_of_hasDerivWithinAt_zero (f := fun r ↦ s - r) (g := u)
    (continuous_sub_left s).continuousOn (hu_cont.mono (Icc_subset_Icc_right hs.2))
    (fun r hr ↦ by
      have hd := hasDerivWithinAt_interpolate_interval S hu_dom hu_deriv hs hr
      rwa [hu_eq r ⟨hr.1, hr.2.le.trans hs.2⟩, sub_self, map_zero] at hd)
    s (right_mem_Icc.mpr hs.1)
  have hu0 : u 0 = 0 := by simp [u, h10, h20]
  simp only [sub_self, sub_zero, S.realOperator_zero_apply, hu0, map_zero] at hconst
  exact sub_eq_zero.mp (by simpa [u, s, add_sub_cancel] using hconst)

/-- Duhamel representation for interval evolution solutions on `[a, b]`: if `-A = S.generator` and
`F` is continuous on `[a, b]`, every solution `v` of `IsIntervalEvolutionSol A F a b v₀ v` equals
`S.duhamel (fun s ↦ F (a + s)) v₀ (t - a)` for all `t ∈ Set.Icc a b`. -/
theorem IsIntervalEvolutionSol.eq_duhamel_shift {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {a b : ℝ} (hF : ContinuousOn F (Set.Icc a b)) {v₀ : H} {v : ℝ → H}
    (hv : IsIntervalEvolutionSol A F a b v₀ v) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    v t = S.duhamel (fun s ↦ F (a + s)) v₀ (t - a) := by
  set T : ℝ := b - a
  let u : ℝ → H := fun r ↦ v (a + r)
  have hv_cont : ContinuousOn v (Icc a b) := hv.continuousOn
  obtain ⟨hv0, v', _, hd⟩ := hv
  let u' : ℝ → H := fun r ↦ v' (a + r)
  have hmaps : MapsTo (fun r ↦ a + r) (Icc 0 T) (Icc a b) :=
    fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hu_cont : ContinuousOn u (Icc 0 T) :=
    hv_cont.comp (continuous_const.add continuous_id).continuousOn hmaps
  have hu_dom : ∀ r ∈ Icc 0 T, u r ∈ S.generator.domain := fun r hr ↦ by
    rw [← hgen, LinearPMap.neg_domain]; exact (hd (a + r) (hmaps hr)).choose
  have hu_deriv : ∀ r ∈ Icc 0 T, HasDerivWithinAt u (u' r) (Icc 0 T) r := fun r hr ↦ by
    have h1 := ((hd (a + r) (hmaps hr)).choose_spec.1).scomp r
      ((hasDerivWithinAt_id r (Icc 0 T)).const_add a) hmaps
    simp only [Function.comp_def, one_smul] at h1
    exact h1.congr (fun _ _ ↦ rfl) rfl
  have hu_eq : ∀ r (hr : r ∈ Icc 0 T), u' r - S.generator ⟨u r, hu_dom r hr⟩ = F (a + r) :=
    fun r hr ↦ by
      obtain ⟨hm, _, heq⟩ := hd (a + r) (hmaps hr)
      have hS_neg : S.generator ⟨u r, hu_dom r hr⟩ = -A ⟨u r, hm⟩ := by
        have hmem_neg : u r ∈ (-A).domain := by rw [LinearPMap.neg_domain]; exact hm
        have hc := LinearPMap.congr_fun hgen.symm (hu_dom r hr) hmem_neg
        exact hc.trans (by rw [LinearPMap.neg_apply])
      rw [hS_neg, sub_neg_eq_add]; exact heq
  set s : ℝ := t - a
  have hs : s ∈ Icc 0 T := ⟨sub_nonneg.mpr ht.1, sub_le_sub_right ht.2 a⟩
  have hphi_cont : ContinuousOn (fun r ↦ S.realOperator (s - r) (u r)) (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_sub_left s).continuousOn
      (hu_cont.mono (Icc_subset_Icc_right hs.2))
  have hint_cont : ContinuousOn (fun r ↦ S.realOperator (s - r) (F (a + r))) (Icc 0 s) :=
    S.continuousOn_realOperator_apply (continuous_sub_left s).continuousOn
      (hF.comp (continuous_const.add continuous_id).continuousOn
        fun r hr ↦ hmaps ⟨hr.1, hr.2.trans hs.2⟩)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1 hphi_cont
    (fun r hr ↦ by
      have hd_int := hasDerivWithinAt_interpolate_interval S hu_dom hu_deriv hs ⟨hr.1.le, hr.2⟩
      rw [hu_eq r ⟨hr.1.le, hr.2.le.trans hs.2⟩] at hd_int
      exact hd_int.mono Ioi_subset_Ici_self)
    (uIcc_of_le hs.1 ▸ hint_cont).intervalIntegrable
  have hu_at_s : u s = v t := by simp [u, s, add_sub_cancel]
  have hu_at_0 : u 0 = v₀ := by simp [u, hv0]
  rw [sub_self, S.realOperator_zero_apply, sub_zero, hu_at_s, hu_at_0] at hftc
  rw [S.duhamel_eq_add_intervalIntegral _ v₀ hs.1]
  exact eq_add_of_sub_eq' hftc.symm

/-- Existence and uniqueness on `[a, b]` (`0 ≤ a`) for $\dot{v} + A v = F$, $v(a) = v_0$ when
`-A = S.generator`, `v₀ ∈ A.domain`, and `ContDiffOn ℝ 1 F (Set.Ici 0)`. -/
theorem exists_isIntervalEvolutionSol_and_unique {A : H →ₗ.[ℝ] H}
    {S : TauCeti.Semigroups.StronglyContinuousSemigroup H} (hgen : -A = S.generator)
    {F : ℝ → H} {a b : ℝ} (ha : 0 ≤ a) {v₀ : H} (hv₀ : v₀ ∈ A.domain)
    (hF : ContDiffOn ℝ 1 F (Set.Ici 0)) :
    IsIntervalEvolutionSol A F a b v₀ (fun t ↦ S.duhamel (fun s ↦ F (a + s)) v₀ (t - a)) ∧
      ∀ v : ℝ → H, IsIntervalEvolutionSol A F a b v₀ v →
        Set.EqOn v (fun t ↦ S.duhamel (fun s ↦ F (a + s)) v₀ (t - a)) (Set.Icc a b) :=
  ⟨isIntervalEvolutionSol_duhamel_shift hgen ha hv₀ hF,
    fun _ hv ↦ hv.unique hgen (isIntervalEvolutionSol_duhamel_shift hgen ha hv₀ hF)⟩

end CompleteSpace

end ShiftedEvolution

end InhomogeneousEvolution

/-! ### 3. Sampling schedules, bounded measurement noise, and piecewise variation of constants -/

section SampledDataHelpers

/-- A *sampling schedule* is a strictly increasing sequence `t : ℕ → ℝ` starting at `t 0 = 0` and
diverging to `+∞` as `j → ∞`. -/
def IsSamplingSchedule (t : ℕ → ℝ) : Prop :=
  t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop

/-- Equational unfolding of `IsSamplingSchedule`. -/
theorem isSamplingSchedule_def (t : ℕ → ℝ) :
    IsSamplingSchedule t =
      (t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop) := by
  rw [IsSamplingSchedule]

/-- Logical unfolding of `IsSamplingSchedule`. -/
@[simp, grind =]
theorem isSamplingSchedule_iff {t : ℕ → ℝ} :
    IsSamplingSchedule t ↔
      t 0 = 0 ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop := by
  rw [IsSamplingSchedule]

/-- Initial instant `t 0 = 0` of a sampling schedule. -/
theorem IsSamplingSchedule.zero_eq {t : ℕ → ℝ} (ht : IsSamplingSchedule t) : t 0 = 0 := ht.1

/-- Strict monotonicity of a sampling schedule. -/
theorem IsSamplingSchedule.strictMono {t : ℕ → ℝ} (ht : IsSamplingSchedule t) : StrictMono t :=
  ht.2.1

/-- Divergence to `+∞` of a sampling schedule. -/
theorem IsSamplingSchedule.tendsto_atTop {t : ℕ → ℝ} (ht : IsSamplingSchedule t) :
    Filter.Tendsto t Filter.atTop Filter.atTop := ht.2.2

/-- Consecutive sampling times satisfy `t j < t (j + 1)`. -/
theorem IsSamplingSchedule.lt_succ {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (j : ℕ) :
    t j < t (j + 1) := ht.strictMono (Nat.lt_succ_self j)

/-- Every sampling instant of a sampling schedule is nonnegative. -/
theorem IsSamplingSchedule.nonneg {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (j : ℕ) : 0 ≤ t j :=
  ht.zero_eq ▸ ht.strictMono.monotone (Nat.zero_le j)

/-- Every sampling schedule is a monotone event schedule (`Dynamics.IsEventSchedule`). -/
theorem IsSamplingSchedule.isEventSchedule {t : ℕ → ℝ} (ht : IsSamplingSchedule t) :
    Dynamics.IsEventSchedule t := ⟨ht.zero_eq, ht.strictMono.monotone⟩

/-- No sampling schedule is Zeno (`Dynamics.IsZenoSchedule`). -/
theorem IsSamplingSchedule.not_isZenoSchedule {t : ℕ → ℝ} (ht : IsSamplingSchedule t) :
    ¬ Dynamics.IsZenoSchedule t :=
  ht.isEventSchedule.tendsto_atTop_iff_not_isZenoSchedule.mp ht.tendsto_atTop

/-- Characterization of `IsSamplingSchedule` via `Dynamics.IsEventSchedule`. -/
theorem isSamplingSchedule_iff_isEventSchedule {t : ℕ → ℝ} :
    IsSamplingSchedule t ↔
      Dynamics.IsEventSchedule t ∧ StrictMono t ∧ Filter.Tendsto t Filter.atTop Filter.atTop :=
  ⟨fun ht ↦ ⟨ht.isEventSchedule, ht.strictMono, ht.tendsto_atTop⟩,
    fun ⟨he, hsm, hdiv⟩ ↦ ⟨he.zero_eq, hsm, hdiv⟩⟩

/-- Characterization of `IsSamplingSchedule` via `Dynamics.IsEventSchedule` and non-Zeno
divergence. -/
theorem isSamplingSchedule_iff_isEventSchedule_not_isZenoSchedule {t : ℕ → ℝ} :
    IsSamplingSchedule t ↔
      Dynamics.IsEventSchedule t ∧ StrictMono t ∧ ¬ Dynamics.IsZenoSchedule t := by
  rw [isSamplingSchedule_iff_isEventSchedule]
  exact and_congr_right fun he ↦ and_congr_right fun _ ↦ he.tendsto_atTop_iff_not_isZenoSchedule

/-- Upper bound `T` on all inter-sample intervals: `t (j + 1) ≤ t j + T` for all `j : ℕ`. -/
def HasMaxSamplingPeriod (t : ℕ → ℝ) (T : ℝ) : Prop := ∀ j : ℕ, t (j + 1) ≤ t j + T

/-- Equational unfolding of `HasMaxSamplingPeriod`. -/
theorem hasMaxSamplingPeriod_def (t : ℕ → ℝ) (T : ℝ) :
    HasMaxSamplingPeriod t T = ∀ j : ℕ, t (j + 1) ≤ t j + T := by rw [HasMaxSamplingPeriod]

/-- Logical unfolding of `HasMaxSamplingPeriod`. -/
@[simp, grind =]
theorem hasMaxSamplingPeriod_iff {t : ℕ → ℝ} {T : ℝ} :
    HasMaxSamplingPeriod t T ↔ ∀ j : ℕ, t (j + 1) ≤ t j + T := by rw [HasMaxSamplingPeriod]

/-- Any maximum sampling period of a strictly increasing sampling schedule is strictly positive. -/
theorem HasMaxSamplingPeriod.pos {t : ℕ → ℝ} {T : ℝ} (ht : IsSamplingSchedule t)
    (hT : HasMaxSamplingPeriod t T) : 0 < T := by linarith [ht.lt_succ 0, hT 0]

/-- Active sampling epoch `sampleIndex t τ` at continuous time `τ`, defined via
`Dynamics.activeEpoch t τ` as the unique `j : ℕ` with `τ ∈ Set.Ico (t j) (t (j + 1))` when
`IsSamplingSchedule t` and `0 ≤ τ`. -/
def sampleIndex (t : ℕ → ℝ) (τ : ℝ) : ℕ := Dynamics.activeEpoch t τ

/-- Unfolding of `sampleIndex` in terms of `Dynamics.activeEpoch`. -/
theorem sampleIndex_def (t : ℕ → ℝ) (τ : ℝ) : sampleIndex t τ = Dynamics.activeEpoch t τ := by
  rw [sampleIndex]

/-- Lower bound `t (sampleIndex t τ) ≤ τ` for `0 ≤ τ`. -/
theorem IsSamplingSchedule.t_sampleIndex_le {t : ℕ → ℝ} (ht : IsSamplingSchedule t) {τ : ℝ}
    (hτ : 0 ≤ τ) : t (sampleIndex t τ) ≤ τ :=
  Dynamics.tau_activeEpoch_le ht.isEventSchedule ht.tendsto_atTop hτ

/-- Strict upper bound `τ < t (sampleIndex t τ + 1)` for every `τ : ℝ`. -/
theorem IsSamplingSchedule.lt_t_sampleIndex_succ {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (τ : ℝ) :
    τ < t (sampleIndex t τ + 1) :=
  Dynamics.lt_tau_activeEpoch_succ ht.isEventSchedule ht.tendsto_atTop τ

/-- For `0 ≤ τ`, `τ` belongs to `Set.Ico (t (sampleIndex t τ)) (t (sampleIndex t τ + 1))`. -/
theorem IsSamplingSchedule.mem_Ico_sampleIndex {t : ℕ → ℝ} (ht : IsSamplingSchedule t) {τ : ℝ}
    (hτ : 0 ≤ τ) : τ ∈ Set.Ico (t (sampleIndex t τ)) (t (sampleIndex t τ + 1)) :=
  ⟨ht.t_sampleIndex_le hτ, ht.lt_t_sampleIndex_succ τ⟩

/-- Uniqueness characterization of `sampleIndex`: for `0 ≤ τ`, `sampleIndex t τ = j` if and only
if `τ ∈ Set.Ico (t j) (t (j + 1))`. -/
theorem IsSamplingSchedule.sampleIndex_eq_iff {t : ℕ → ℝ} (ht : IsSamplingSchedule t) {τ : ℝ}
    (hτ : 0 ≤ τ) {j : ℕ} : sampleIndex t τ = j ↔ τ ∈ Set.Ico (t j) (t (j + 1)) := by
  refine ⟨fun h ↦ h ▸ ht.mem_Ico_sampleIndex hτ, fun hj ↦ ?_⟩
  have hi := ht.mem_Ico_sampleIndex hτ
  rcases lt_trichotomy (sampleIndex t τ) j with hlt | heq | hgt
  · linarith [hi.2, hj.1, ht.strictMono.monotone (Nat.succ_le_of_lt hlt)]
  · exact heq
  · linarith [hj.2, hi.1, ht.strictMono.monotone (Nat.succ_le_of_lt hgt)]

/-- At time `0`, `sampleIndex t 0 = 0` for any sampling schedule `t`. -/
theorem IsSamplingSchedule.sampleIndex_zero {t : ℕ → ℝ} (ht : IsSamplingSchedule t) :
    sampleIndex t 0 = 0 :=
  (ht.sampleIndex_eq_iff le_rfl).mpr ⟨ht.zero_eq.le, ht.zero_eq ▸ ht.lt_succ 0⟩

/-- At each sampling instant `t j`, `sampleIndex t (t j) = j`. -/
theorem IsSamplingSchedule.sampleIndex_self {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (j : ℕ) :
    sampleIndex t (t j) = j :=
  (ht.sampleIndex_eq_iff (ht.nonneg j)).mpr ⟨le_rfl, ht.lt_succ j⟩

/-- Monotonicity of `sampleIndex t` on `ℝ`. -/
theorem IsSamplingSchedule.sampleIndex_mono {t : ℕ → ℝ} (ht : IsSamplingSchedule t) {τ₁ τ₂ : ℝ}
    (h₁₂ : τ₁ ≤ τ₂) : sampleIndex t τ₁ ≤ sampleIndex t τ₂ :=
  Dynamics.activeEpoch_mono ht.isEventSchedule ht.tendsto_atTop h₁₂

/-- Under `HasMaxSamplingPeriod t T`, `τ - t (sampleIndex t τ) < T` for every `τ : ℝ`. -/
theorem IsSamplingSchedule.sub_t_sampleIndex_lt {t : ℕ → ℝ} {T : ℝ} (ht : IsSamplingSchedule t)
    (hT : HasMaxSamplingPeriod t T) (τ : ℝ) : τ - t (sampleIndex t τ) < T := by
  linarith [ht.lt_t_sampleIndex_succ τ, hT (sampleIndex t τ)]

/-- Under `HasMaxSamplingPeriod t T`, `τ - t (sampleIndex t τ) ≤ T` for every `τ : ℝ`. -/
theorem IsSamplingSchedule.sub_t_sampleIndex_le {t : ℕ → ℝ} {T : ℝ} (ht : IsSamplingSchedule t)
    (hT : HasMaxSamplingPeriod t T) (τ : ℝ) : τ - t (sampleIndex t τ) ≤ T :=
  (ht.sub_t_sampleIndex_lt hT τ).le

/-! #### Bounded measurement noise on `[0, ∞)` -/

/-- Bounded measurable scalar measurement noise on `[0, ∞)`. -/
def MemLInftyNonneg (ξ : ℝ → ℝ) : Prop := Measurable ξ ∧ Bornology.IsBounded (ξ '' Set.Ici 0)

/-- Equational unfolding of `MemLInftyNonneg`. -/
theorem memLInftyNonneg_def (ξ : ℝ → ℝ) :
    MemLInftyNonneg ξ = (Measurable ξ ∧ Bornology.IsBounded (ξ '' Set.Ici 0)) := by
  rw [MemLInftyNonneg]

/-- Logical unfolding of `MemLInftyNonneg`. -/
@[simp, grind =]
theorem memLInftyNonneg_iff {ξ : ℝ → ℝ} :
    MemLInftyNonneg ξ ↔ Measurable ξ ∧ Bornology.IsBounded (ξ '' Set.Ici 0) := by
  rw [MemLInftyNonneg]

/-- Running supremum $\sup_{s \in [0, t]} |\xi(s)|$ of the measurement noise magnitude on `[0, t]`.
-/
def noiseSup (ξ : ℝ → ℝ) (t : ℝ) : ℝ := sSup ((fun s ↦ |ξ s|) '' Set.Icc 0 t)

/-- Equational unfolding of `noiseSup`. -/
theorem noiseSup_def (ξ : ℝ → ℝ) (t : ℝ) :
    noiseSup ξ t = sSup ((fun s ↦ |ξ s|) '' Set.Icc 0 t) := by rw [noiseSup]

/-- At `t = 0`, `noiseSup ξ 0 = |ξ 0|`. -/
@[simp, grind =]
theorem noiseSup_zero (ξ : ℝ → ℝ) : noiseSup ξ 0 = |ξ 0| := by simp [noiseSup]

private lemma MemLInftyNonneg.bddAbove_abs_image_Icc {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ)
    (t : ℝ) : BddAbove ((fun s ↦ |ξ s|) '' Set.Icc 0 t) := by
  obtain ⟨B, hB⟩ := hξ.2.exists_norm_le
  refine ⟨B, ?_⟩
  rintro _ ⟨s, hs, rfl⟩
  simpa only [Real.norm_eq_abs] using hB (ξ s) ⟨s, hs.1, rfl⟩

/-- For `MemLInftyNonneg ξ` and `0 ≤ t`, `0 ≤ noiseSup ξ t`. -/
theorem MemLInftyNonneg.noiseSup_nonneg {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) {t : ℝ}
    (ht : 0 ≤ t) : 0 ≤ noiseSup ξ t :=
  (abs_nonneg (ξ 0)).trans (le_csSup (hξ.bddAbove_abs_image_Icc t) ⟨0, ⟨le_rfl, ht⟩, rfl⟩)

/-- Monotonicity of `noiseSup ξ` on `[0, ∞)` for `MemLInftyNonneg ξ`. -/
theorem MemLInftyNonneg.noiseSup_mono {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) {t₁ t₂ : ℝ}
    (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) : noiseSup ξ t₁ ≤ noiseSup ξ t₂ :=
  csSup_le_csSup (hξ.bddAbove_abs_image_Icc t₂) ⟨|ξ 0|, 0, ⟨le_rfl, ht₁⟩, rfl⟩
    (Set.image_mono (Set.Icc_subset_Icc_right ht₁₂))

/-- Pointwise bound `|ξ s| ≤ noiseSup ξ t` for `0 ≤ s ≤ t` when `MemLInftyNonneg ξ`. -/
theorem MemLInftyNonneg.abs_le_noiseSup {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) : |ξ s| ≤ noiseSup ξ t :=
  le_csSup (hξ.bddAbove_abs_image_Icc t) ⟨s, ⟨hs, hst⟩, rfl⟩

/-- Least-upper-bound characterization of `noiseSup ξ t` for `0 ≤ t` and `MemLInftyNonneg ξ`. -/
theorem MemLInftyNonneg.noiseSup_le_iff {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) {t C : ℝ}
    (ht : 0 ≤ t) : noiseSup ξ t ≤ C ↔ ∀ s ∈ Set.Icc 0 t, |ξ s| ≤ C := by
  rw [noiseSup_def, csSup_le_iff (hξ.bddAbove_abs_image_Icc t) ⟨|ξ 0|, 0, ⟨le_rfl, ht⟩, rfl⟩]
  exact ⟨fun h s hs ↦ h |ξ s| ⟨s, hs, rfl⟩, by rintro h _ ⟨s, hs, rfl⟩; exact h s hs⟩

/-- Uniform upper bound on `noiseSup ξ t` across all `t ≥ 0` when `MemLInftyNonneg ξ`. -/
theorem MemLInftyNonneg.exists_upperBound_noiseSup {ξ : ℝ → ℝ} (hξ : MemLInftyNonneg ξ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : ℝ, 0 ≤ t → noiseSup ξ t ≤ B := by
  obtain ⟨B₀, hB₀⟩ := hξ.2.exists_norm_le
  refine ⟨max B₀ 0, le_max_right B₀ 0, fun t ht ↦ (hξ.noiseSup_le_iff ht).mpr fun s hs ↦ ?_⟩
  exact (Real.norm_eq_abs (ξ s) ▸ hB₀ (ξ s) ⟨s, hs.1, rfl⟩).trans (le_max_left B₀ 0)

/-! #### Piecewise variation of constants on `[0, ∞)` and scalar inter-sample integration -/

section PiecewiseVariationOfConstants

/-- Every function continuous and bounded on `[a, b)` (`a ≤ b`) into a normed space is interval
integrable on `a..b`. -/
theorem intervalIntegrable_of_continuousOn_Ico_isBounded {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hab : a ≤ b) (hg_cont : ContinuousOn g (Set.Ico a b))
    (hg_bdd : Bornology.IsBounded (g '' Set.Ico a b)) :
    IntervalIntegrable g volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab, IntegrableOn,
    ← MeasureTheory.restrict_Ico_eq_restrict_Ioc]
  obtain ⟨C, hC⟩ := hg_bdd.exists_norm_le
  have hdom : IntegrableOn (fun _ : ℝ ↦ max C 0) (Set.Ico a b) volume :=
    integrableOn_const (hs := measure_Ico_lt_top.ne)
  exact hdom.mono' (hg_cont.aestronglyMeasurable measurableSet_Ico)
    (ae_restrict_of_forall_mem measurableSet_Ico fun s hs ↦
      (hC (g s) ⟨s, hs, rfl⟩).trans (le_max_left C 0))

/-- If `a < b`, `g` is continuous on `[a, b)` into a normed space, and `g` admits a finite
left-hand limit at `b`, then `g '' Set.Ico a b` is bounded. -/
theorem isBounded_image_Ico_of_tendsto_left {E : Type*} [NormedAddCommGroup E]
    {g : ℝ → E} {a b : ℝ} (hab : a < b) (hg_cont : ContinuousOn g (Set.Ico a b))
    (hlim : ∃ L : E, Filter.Tendsto g (nhdsWithin b (Set.Iio b)) (nhds L)) :
    Bornology.IsBounded (g '' Set.Ico a b) := by
  obtain ⟨L, hL⟩ := hlim
  obtain ⟨δ, _, hδ⟩ := Metric.mem_nhdsWithin_iff.mp (hL (Metric.ball_mem_nhds L one_pos))
  let c : ℝ := max a (b - δ / 2)
  have hcb : c < b := max_lt hab (by linarith)
  have hleft : Bornology.IsBounded (g '' Set.Icc a c) :=
    (isCompact_Icc.image_of_continuousOn
      (hg_cont.mono fun s hs ↦ ⟨hs.1, hs.2.trans_lt hcb⟩)).isBounded
  have hright : Bornology.IsBounded (g '' Set.Ioo c b) := by
    refine (Metric.isBounded_ball (x := L) (r := 1)).subset ?_
    rintro _ ⟨s, hs, rfl⟩
    have hdist : s ∈ Metric.ball b δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hs.2)]
      linarith [le_max_right a (b - δ / 2), hs.1]
    exact hδ ⟨hdist, hs.2⟩
  refine (hleft.union hright).subset ?_
  rw [← Set.image_union]
  exact Set.image_mono fun s hs ↦
    (le_or_gt s c).imp (fun hsc ↦ ⟨hs.1, hsc⟩) (fun hcs ↦ ⟨hcs, hs.2⟩)

section MatrixPiecewise

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma exp_smul_add_mul (M : Matrix n n ℝ) (a b : ℝ) :
    NormedSpace.exp ((a + b) • M) = NormedSpace.exp (a • M) * NormedSpace.exp (b • M) := by
  rw [add_smul]
  exact Matrix.exp_add_of_commute (a • M) (b • M) (((Commute.refl M).smul_left a).smul_right b)

private lemma intervalIntegrable_exp_sub_mulVec (M : Matrix n n ℝ) {g : ℝ → n → ℝ}
    {a b : ℝ} (τ : ℝ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((τ - s) • M) *ᵥ g s) volume a b := by
  have heq : (fun s ↦ NormedSpace.exp ((τ - s) • M) *ᵥ g s) =
      ∑ i : n, ∑ j : n, fun s ↦ NormedSpace.exp ((τ - s) • M) i j • Pi.single i (g s j) := by
    ext s i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hcont_exp : Continuous fun s : ℝ ↦ NormedSpace.exp ((τ - s) • M) i j := by
    have hexp : Continuous fun r : ℝ ↦ NormedSpace.exp (r • M) :=
      continuous_iff_continuousAt.mpr fun r ↦ (hasDerivAt_exp_smul_const M r).continuousAt
    exact ((continuous_apply j).comp (continuous_apply i)).comp
      (hexp.comp (continuous_const.sub continuous_id))
  let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
    (LinearMap.single ℝ (fun _ : n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hgij : IntervalIntegrable (fun s ↦ Pi.single (M := fun _ : n ↦ ℝ) i (g s j)) volume a b :=
    ⟨L.integrable_comp hg.1, L.integrable_comp hg.2⟩
  exact hgij.continuousOn_smul hcont_exp.continuousOn

/-- Piecewise variation-of-constants formula on `[0, ∞)` across sampling instants `t j` under
interval integrability on each sampling interval. -/
theorem piecewise_linearVariationOfConstants_of_intervalIntegrable
    {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (M : Matrix n n ℝ)
    {y g : ℝ → n → ℝ} (hy : ContinuousOn y (Set.Ici 0))
    (hg : ∀ j : ℕ, IntervalIntegrable g volume (t j) (t (j + 1)))
    (hderiv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (t j) (t (j + 1)), HasDerivAt y (M *ᵥ y s + g s) s)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    y τ = NormedSpace.exp (τ • M) *ᵥ y 0 +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • M) *ᵥ g s := by
  have hg_prefix : ∀ k : ℕ, IntervalIntegrable g volume 0 (t k) := fun k ↦ by
    induction k with
    | zero => rw [ht.zero_eq]
    | succ k ih => exact ih.trans (hg k)
  have hcombine : ∀ {a c : ℝ}, IntervalIntegrable g volume 0 a →
      IntervalIntegrable g volume a c →
      NormedSpace.exp ((c - a) • M) *ᵥ
          (NormedSpace.exp (a • M) *ᵥ y 0 +
            ∫ s in (0 : ℝ)..a, NormedSpace.exp ((a - s) • M) *ᵥ g s) +
        (∫ s in a..c, NormedSpace.exp ((c - s) • M) *ᵥ g s) =
      NormedSpace.exp (c • M) *ᵥ y 0 +
        ∫ s in (0 : ℝ)..c, NormedSpace.exp ((c - s) • M) *ᵥ g s := by
    intro a c hga hgc
    have hint1 := intervalIntegrable_exp_sub_mulVec M a hga
    have hint1' := intervalIntegrable_exp_sub_mulVec M c hga
    have hint2 := intervalIntegrable_exp_sub_mulVec M c hgc
    have hpush : NormedSpace.exp ((c - a) • M) *ᵥ
        (∫ s in (0 : ℝ)..a, NormedSpace.exp ((a - s) • M) *ᵥ g s) =
        ∫ s in (0 : ℝ)..a, NormedSpace.exp ((c - s) • M) *ᵥ g s := by
      let L : (n → ℝ) →L[ℝ] (n → ℝ) :=
        (NormedSpace.exp ((c - a) • M)).mulVecLin.toContinuousLinearMap
      change L (∫ s in (0 : ℝ)..a, NormedSpace.exp ((a - s) • M) *ᵥ g s) = _
      rw [← L.intervalIntegral_comp_comm hint1]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      change NormedSpace.exp ((c - a) • M) *ᵥ (NormedSpace.exp ((a - s) • M) *ᵥ g s) = _
      rw [Matrix.mulVec_mulVec, ← exp_smul_add_mul, show c - a + (a - s) = c - s by ring]
    rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, ← exp_smul_add_mul, sub_add_cancel, hpush,
      add_assoc, intervalIntegral.integral_add_adjacent_intervals hint1' hint2]
  have hy_sample : ∀ k : ℕ, y (t k) = NormedSpace.exp (t k • M) *ᵥ y 0 +
      ∫ s in (0 : ℝ)..t k, NormedSpace.exp ((t k - s) • M) *ᵥ g s := fun k ↦ by
    induction k with
    | zero => simp [ht.zero_eq]
    | succ k ih =>
      have hstep := Matrix.eq_linearVariationOfConstants_of_hasDerivAt (ht.lt_succ k).le
        (hy.mono fun s hs ↦ (ht.nonneg k).trans hs.1) (hg k) (hderiv k) (t (k + 1))
        ⟨(ht.lt_succ k).le, le_rfl⟩
      rw [Matrix.linearVariationOfConstants_def, ih] at hstep
      exact hstep.trans (hcombine (hg_prefix k) (hg k))
  let j : ℕ := sampleIndex t τ
  have hj_mem : τ ∈ Set.Ico (t j) (t (j + 1)) := ht.mem_Ico_sampleIndex hτ
  have hstep_τ := Matrix.eq_linearVariationOfConstants_of_hasDerivAt (ht.lt_succ j).le
    (hy.mono fun s hs ↦ (ht.nonneg j).trans hs.1) (hg j) (hderiv j) τ ⟨hj_mem.1, hj_mem.2.le⟩
  rw [Matrix.linearVariationOfConstants_def, hy_sample j] at hstep_τ
  have hg_sub : IntervalIntegrable g volume (t j) τ :=
    (hg j).mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc
      (by rw [Set.uIcc_of_le (ht.lt_succ j).le]; exact ⟨hj_mem.1, hj_mem.2.le⟩))
  exact hstep_τ.trans (hcombine (hg_prefix j) hg_sub)

/-- Piecewise continuous variation-of-constants formula on `[0, ∞)` across sampling instants `t j`
when `g` is continuous and bounded on each `[t j, t (j + 1))`. -/
theorem piecewise_linearVariationOfConstants
    {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (M : Matrix n n ℝ)
    {y g : ℝ → n → ℝ} (hy : ContinuousOn y (Set.Ici 0))
    (hg_cont : ∀ j : ℕ, ContinuousOn g (Set.Ico (t j) (t (j + 1))))
    (hg_bdd : ∀ j : ℕ, Bornology.IsBounded (g '' Set.Ico (t j) (t (j + 1))))
    (hderiv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (t j) (t (j + 1)), HasDerivAt y (M *ᵥ y s + g s) s)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    y τ = NormedSpace.exp (τ • M) *ᵥ y 0 +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • M) *ᵥ g s :=
  piecewise_linearVariationOfConstants_of_intervalIntegrable ht M hy
    (fun j ↦ intervalIntegrable_of_continuousOn_Ico_isBounded (ht.lt_succ j).le
      (hg_cont j) (hg_bdd j)) hderiv hτ

/-- Piecewise continuous variation-of-constants formula on `[0, ∞)` when `g` is continuous on each
`[t j, t (j + 1))` and admits a finite left-hand limit at each `t (j + 1)`. -/
theorem piecewise_linearVariationOfConstants_of_tendsto_left
    {t : ℕ → ℝ} (ht : IsSamplingSchedule t) (M : Matrix n n ℝ)
    {y g : ℝ → n → ℝ} (hy : ContinuousOn y (Set.Ici 0))
    (hg_cont : ∀ j : ℕ, ContinuousOn g (Set.Ico (t j) (t (j + 1))))
    (hg_lim : ∀ j : ℕ, ∃ L : n → ℝ,
      Filter.Tendsto g (nhdsWithin (t (j + 1)) (Set.Iio (t (j + 1)))) (nhds L))
    (hderiv : ∀ j : ℕ, ∀ s ∈ Set.Ioo (t j) (t (j + 1)), HasDerivAt y (M *ᵥ y s + g s) s)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    y τ = NormedSpace.exp (τ • M) *ᵥ y 0 +
      ∫ s in (0 : ℝ)..τ, NormedSpace.exp ((τ - s) • M) *ᵥ g s :=
  piecewise_linearVariationOfConstants ht M hy hg_cont
    (fun j ↦ isBounded_image_Ico_of_tendsto_left (ht.lt_succ j) (hg_cont j) (hg_lim j)) hderiv hτ

end MatrixPiecewise

/-- Scalar variation-of-constants formula on `[a, b)` for `w'(s) = h(s) - r * w(s)`. -/
theorem scalar_variationOfConstants_Ico {w h : ℝ → ℝ} {r a b τ : ℝ}
    (hτ : τ ∈ Set.Ico a b) (hw : ContinuousOn w (Set.Ico a b))
    (hh : ContinuousOn h (Set.Ico a b))
    (hderiv : ∀ s ∈ Set.Ioo a b, HasDerivAt w (h s - r * w s) s) :
    w τ = Real.exp (-r * (τ - a)) * w a + ∫ s in a..τ, Real.exp (-r * (τ - s)) * h s := by
  have hsub : Set.Icc a τ ⊆ Set.Ico a b := fun s hs ↦ ⟨hs.1, hs.2.trans_lt hτ.2⟩
  let z : ℝ → ℝ := fun s ↦ Real.exp (r * (s - a)) * w s
  have hexp_cont : Continuous fun s : ℝ ↦ Real.exp (r * (s - a)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_id.sub continuous_const))
  have hz_cont : ContinuousOn z (Set.Icc a τ) := hexp_cont.continuousOn.mul (hw.mono hsub)
  have hz_deriv : ∀ s ∈ Set.Ioo a τ, HasDerivAt z (Real.exp (r * (s - a)) * h s) s := fun s hs ↦ by
    have hlin : HasDerivAt (fun u : ℝ ↦ r * (u - a)) r s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul r
    exact (hlin.exp.mul (hderiv s ⟨hs.1, hs.2.trans_le hτ.2.le⟩)).congr_deriv (by ring)
  have hz_int : IntervalIntegrable (fun s ↦ Real.exp (r * (s - a)) * h s) volume a τ :=
    (Set.uIcc_of_le hτ.1 ▸ hexp_cont.continuousOn.mul (hh.mono hsub)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hτ.1 hz_cont hz_deriv hz_int
  have hza : z a = w a := by simp [z]
  have hzτ : z τ = w a + ∫ s in a..τ, Real.exp (r * (s - a)) * h s :=
    eq_add_of_sub_eq' (hza ▸ hftc.symm)
  have hwτ : w τ = Real.exp (-r * (τ - a)) * z τ := by
    simp only [z, ← mul_assoc, ← Real.exp_add]
    rw [show -r * (τ - a) + r * (τ - a) = 0 by ring, Real.exp_zero, one_mul]
  rw [hwτ, hzτ, mul_add, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  rw [← mul_assoc, ← Real.exp_add, show -r * (τ - a) + r * (s - a) = -r * (τ - s) by ring]

/-- Scalar inter-sample variation of constants on `[t j, t (j + 1))` for `w'(s) = h(s) - r * w(s)`.
-/
theorem scalar_variationOfConstants_sampling {t : ℕ → ℝ} {w h : ℝ → ℝ} {r : ℝ} (j : ℕ) {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t j) (t (j + 1))) (hw : ContinuousOn w (Set.Ico (t j) (t (j + 1))))
    (hh : ContinuousOn h (Set.Ico (t j) (t (j + 1))))
    (hderiv : ∀ s ∈ Set.Ioo (t j) (t (j + 1)), HasDerivAt w (h s - r * w s) s) :
    w τ = Real.exp (-r * (τ - t j)) * w (t j) +
      ∫ s in t j..τ, Real.exp (-r * (τ - s)) * h s :=
  scalar_variationOfConstants_Ico hτ hw hh hderiv

end PiecewiseVariationOfConstants

end SampledDataHelpers

end Papers.arxiv_2212_01752

end

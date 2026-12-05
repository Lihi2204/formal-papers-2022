module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhen Rong, "The dynamic behavior of
   conjugate multipliers on some reflexive Banach spaces of analytic functions",
   arXiv:2209.12187, https://arxiv.org/abs/2209.12187. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2209_12187.Defs
import PaperLib.Analysis.NormedSpace.WeakStarSubspace
import PaperLib.Dynamics.LinearDynamics.Chaos.GodefroyShapiro
import Mathlib.Analysis.Complex.CauchyIntegral
import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator
import TauCeti.Analysis.Normed.Module.Annihilator

/-!
# Section 2 Functional-Analytic and Complex-Analytic Preliminaries

This module formalizes the functional-analytic and complex-analytic preliminaries in Section 2 of
Zhen Rong, *The dynamic behavior of conjugate multipliers on some reflexive Banach spaces of
analytic functions* (`arXiv:2209.12187v2`, 1 June 2023), under standard Lean axioms:

- **Annihilators and preannihilators** (Definition 2.1, `main.tex:360-368`):
  `setAnnihilator_zero_singleton`, `setAnnihilator_closure_eq`,
  `setAnnihilator_eq_orthogonalBilin_span`, `setPreannihilator_eq_orthogonalBilin_span`,
  `setPreannihilator_closure_eq`, `doubleSetAnnihilator_eq_orthogonalBilin_span`.
- **Weak-star closed dual subspaces and reflexivity** (Propositions 2.2–2.3, `main.tex:374-382`):
  `isReflexiveBanach_iff_forall_isClosed_weakStar`,
  `isReflexiveBanach_iff_forall_isClosed_toWeakDual_image`,
  `doubleSetAnnihilator_eq_weakStarClosure_span`,
  `doubleSetAnnihilator_eq_self_of_isClosed_weakStar`.
- **Identity principle and Godefroy–Shapiro criteria** (Propositions 2.4–2.5, `main.tex:386-405`):
  `eqOn_zero_iff_accPt_zeros`, `godefroyShapiro_isTopologicallyMixing_and_isHypercyclic`,
  `godefroyShapiro_isDevaneyChaotic`.
- **Point-evaluation span density and dual separability** (Lemma 2.6 & Remark 2.7,
  `main.tex:409-427`): `IsAnalyticFunctionSpace.zero_apply`, `IsAnalyticFunctionSpace.eq_zero_iff`,
  `IsAnalyticFunctionSpace.neg_apply`, `IsAnalyticFunctionSpace.sub_apply`,
  `dense_span_pointEvalCLM_of_accPt`, `separableSpace_strongDual_of_isAnalyticFunctionSpace`.
-/

public section

namespace Papers.arxiv_2209_12187

open Filter Set Topology

/-! ### Definition 2.1: Set Annihilators and Preannihilators -/

section Annihilators

/-- The continuous set annihilator of `{0}` is all of `StrongDual 𝕜 X`. -/
@[simp]
lemma setAnnihilator_zero_singleton (𝕜 : Type*) {X : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] :
    setAnnihilator 𝕜 {(0 : X)} = Set.univ := by
  ext x'
  rw [mem_setAnnihilator_iff]
  simp

/-- Passing from a subset `A ⊆ X` to its norm closure `closure A` leaves its continuous set
annihilator in `StrongDual 𝕜 X` unchanged. -/
theorem setAnnihilator_closure_eq {𝕜 X : Type*} [NormedRing 𝕜]
    [SeminormedAddCommGroup X] [Module 𝕜 X] (A : Set X) :
    setAnnihilator 𝕜 (closure A) = setAnnihilator 𝕜 A := by
  refine Subset.antisymm (fun _ hx' x hx ↦ hx' x (subset_closure hx)) fun x' hx' ↦ ?_
  rw [mem_setAnnihilator_iff] at hx' ⊢
  have hsub : A ⊆ {x : X | x' x = 0} := fun x hx ↦ hx' x hx
  have hclosed : IsClosed {x : X | x' x = 0} := isClosed_eq x'.continuous continuous_const
  exact fun x hx ↦ closure_minimal hsub hclosed hx

/-- The set annihilator of `A ⊆ X` coincides with the continuous submodule annihilator of the
`𝕜`-linear span of `A` under `(topDualPairing 𝕜 X).flip`. -/
theorem setAnnihilator_eq_orthogonalBilin_span {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (A : Set X) :
    setAnnihilator 𝕜 A =
      ((Submodule.span 𝕜 A).orthogonalBilin (topDualPairing 𝕜 X).flip : Set (StrongDual 𝕜 X)) := by
  ext x'
  simp only [mem_setAnnihilator_iff, SetLike.mem_coe, Submodule.mem_orthogonalBilin,
    LinearMap.flip_apply, topDualPairing_apply]
  refine ⟨fun hx' x hx ↦ ?_, fun hx' x hx ↦ hx' x (Submodule.subset_span hx)⟩
  have hle : Submodule.span 𝕜 A ≤ LinearMap.ker (x' : X →ₗ[𝕜] 𝕜) :=
    Submodule.span_le.mpr fun y hy ↦ LinearMap.mem_ker.mpr (hx' y hy)
  exact LinearMap.mem_ker.mp (hle hx)

/-- The set preannihilator of `F ⊆ StrongDual 𝕜 X` coincides with the submodule preannihilator of
`Submodule.span 𝕜 F` under `topDualPairing 𝕜 X`. -/
theorem setPreannihilator_eq_orthogonalBilin_span {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    setPreannihilator F = ((Submodule.span 𝕜 F).orthogonalBilin (topDualPairing 𝕜 X) : Set X) := by
  ext x
  simp only [mem_setPreannihilator_iff, SetLike.mem_coe, Submodule.mem_orthogonalBilin,
    topDualPairing_apply]
  refine ⟨fun hx x' hx' ↦ ?_, fun hx x' hx' ↦ hx x' (Submodule.subset_span hx')⟩
  have hle : Submodule.span 𝕜 F ≤ LinearMap.ker ((topDualPairing 𝕜 X).flip x) :=
    Submodule.span_le.mpr fun y' hy' ↦ LinearMap.mem_ker.mpr (hx y' hy')
  exact LinearMap.mem_ker.mp (hle hx')

/-- Passing from a subset `F ⊆ StrongDual 𝕜 X` to its operator-norm closure `closure F` leaves its
set preannihilator in `X` unchanged. -/
theorem setPreannihilator_closure_eq {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    setPreannihilator (closure F) = setPreannihilator F := by
  refine Subset.antisymm (fun _ hx x' hx' ↦ hx x' (subset_closure hx')) fun x hx ↦ ?_
  rw [mem_setPreannihilator_iff] at hx ⊢
  have hsub : F ⊆ {x' : StrongDual 𝕜 X | x' x = 0} := fun x' hx' ↦ hx x' hx'
  have hclosed : IsClosed {x' : StrongDual 𝕜 X | x' x = 0} :=
    isClosed_eq (ContinuousLinearMap.apply 𝕜 𝕜 x).continuous continuous_const
  exact fun x' hx' ↦ closure_minimal hsub hclosed hx'

/-- The double set annihilator of `F ⊆ StrongDual 𝕜 X` coincides with the iterated bilinear
orthogonal complement of `Submodule.span 𝕜 F` under `topDualPairing 𝕜 X`. -/
theorem doubleSetAnnihilator_eq_orthogonalBilin_span {𝕜 X : Type*} [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    doubleSetAnnihilator F =
      (((Submodule.span 𝕜 F).orthogonalBilin (topDualPairing 𝕜 X)).orthogonalBilin
        (topDualPairing 𝕜 X).flip : Set (StrongDual 𝕜 X)) := by
  rw [doubleSetAnnihilator_def, setPreannihilator_eq_orthogonalBilin_span,
    setAnnihilator_eq_orthogonalBilin_span, Submodule.span_coe_eq_restrictScalars,
    Submodule.restrictScalars_self]

end Annihilators

/-! ### Propositions 2.2 and 2.3: Reflexive Banach Spaces and Weak-Star Closed Subspaces -/

section WeakStarSubspaces

/-- A normed space `X` over `ℝ` or `ℂ` is a reflexive Banach space if and only if every
norm-closed linear subspace of `StrongDual 𝕜 X` is closed in the weak-star topology
`WeakDual 𝕜 X`. -/
theorem isReflexiveBanach_iff_forall_isClosed_weakStar {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (CompleteSpace X ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) ↔
      ∀ M : Submodule 𝕜 (StrongDual 𝕜 X), IsClosed (M : Set (StrongDual 𝕜 X)) →
        IsClosed ((M.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 X)) :
          Set (WeakDual 𝕜 X)) :=
  NormedSpace.reflexive_banach_iff_forall_isClosed_map_toWeakDual

/-- Image-set formulation of `isReflexiveBanach_iff_forall_isClosed_weakStar`. -/
theorem isReflexiveBanach_iff_forall_isClosed_toWeakDual_image {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] :
    (CompleteSpace X ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 X)) ↔
      ∀ M : Submodule 𝕜 (StrongDual 𝕜 X), IsClosed (M : Set (StrongDual 𝕜 X)) →
        IsClosed (StrongDual.toWeakDual '' (M : Set (StrongDual 𝕜 X))) :=
  NormedSpace.reflexive_banach_iff_forall_isClosed_toWeakDual

/-- For any subset `F ⊆ StrongDual 𝕜 X` of the continuous dual of a normed space over `ℝ` or `ℂ`,
the image of its double set annihilator `F^{⊥⊥}` in `WeakDual 𝕜 X` is the weak-star closed linear
subspace generated by `F`. -/
theorem doubleSetAnnihilator_eq_weakStarClosure_span {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (F : Set (StrongDual 𝕜 X)) :
    StrongDual.toWeakDual '' doubleSetAnnihilator F =
      (((Submodule.span 𝕜 F).map StrongDual.toWeakDual.toLinearMap).topologicalClosure :
        Set (WeakDual 𝕜 X)) := by
  rw [doubleSetAnnihilator_eq_orthogonalBilin_span]
  have hmap :=
    (Submodule.span 𝕜 F).map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure
  simpa only [Submodule.map_coe, LinearEquiv.coe_coe] using
    congrArg (fun S : Submodule 𝕜 (WeakDual 𝕜 X) ↦ (S : Set (WeakDual 𝕜 X))) hmap

/-- If a submodule `M ≤ StrongDual 𝕜 X` is closed in the weak-star topology `WeakDual 𝕜 X`, then
its double set annihilator `M^{⊥⊥}` equals `M`. -/
theorem doubleSetAnnihilator_eq_self_of_isClosed_weakStar {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] (M : Submodule 𝕜 (StrongDual 𝕜 X))
    (hM : IsClosed ((M.map StrongDual.toWeakDual.toLinearMap : Submodule 𝕜 (WeakDual 𝕜 X)) :
      Set (WeakDual 𝕜 X))) :
    doubleSetAnnihilator (M : Set (StrongDual 𝕜 X)) = (M : Set (StrongDual 𝕜 X)) := by
  apply Set.image_injective.mpr StrongDual.toWeakDual.injective
  rw [doubleSetAnnihilator_eq_weakStarClosure_span, Submodule.span_eq,
    hM.submodule_topologicalClosure_eq, Submodule.map_coe, LinearEquiv.coe_coe]

end WeakStarSubspaces

/-! ### Propositions 2.4 and 2.5: Identity Principle and Godefroy–Shapiro Criteria -/

section IdentityPrincipleAndGodefroyShapiro

/-- Every point of an open subset `Ω ⊆ ℂ` is a limit point of a countable subset `Λ ⊆ Ω`. -/
private lemma exists_countable_subset_accPt_of_isOpen {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) :
    ∃ Λ : Set ℂ, Λ ⊆ Ω ∧ Λ.Countable ∧ AccPt z₀ (Filter.principal Λ) := by
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀
  let seq : ℕ → ℂ := fun n ↦ z₀ + ((r / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hseq_dist : ∀ n : ℕ, dist (seq n) z₀ = r / (2 * ((n : ℝ) + 1)) := fun n ↦ by
    have hpos : 0 < r / (2 * ((n : ℝ) + 1)) := by positivity
    have hsub : seq n - z₀ = ((r / (2 * ((n : ℝ) + 1)) : ℝ) : ℂ) := add_sub_cancel_left _ _
    rw [dist_eq_norm, hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
  have hseq_ne : ∀ n : ℕ, seq n ≠ z₀ := fun n hEq ↦ by
    have hpos : 0 < r / (2 * ((n : ℝ) + 1)) := by positivity
    have hd0 : dist (seq n) z₀ = 0 := by simp [hEq]
    linarith [hseq_dist n]
  refine ⟨Set.range seq, ?_, Set.countable_range seq, ?_⟩
  · rintro _ ⟨n, rfl⟩
    apply hr_sub
    rw [Metric.mem_ball, hseq_dist n]
    have hden : (1 : ℝ) < 2 * ((n : ℝ) + 1) := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    exact div_lt_self hr_pos hden
  · rw [accPt_iff_nhds]
    intro U hU
    obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (2 * ε))
    refine ⟨seq n, ⟨hε_sub ?_, ⟨n, rfl⟩⟩, hseq_ne n⟩
    rw [Metric.mem_ball, hseq_dist n]
    have hn1 : r / (2 * ε) < (n : ℝ) + 1 := by linarith
    have hden_pos : 0 < 2 * ((n : ℝ) + 1) := by positivity
    have hε2_pos : (0 : ℝ) < 2 * ε := by positivity
    rw [div_lt_iff₀ hden_pos]
    have hmul : r < ((n : ℝ) + 1) * (2 * ε) := (div_lt_iff₀ hε2_pos).mp hn1
    linarith

/-- An analytic function `f : ℂ → ℂ` on an open connected subset `Ω ⊆ ℂ` vanishes identically on
`Ω` if and only if its zero set `{z ∈ Ω | f z = 0}` has a limit point in `Ω`. -/
theorem eqOn_zero_iff_accPt_zeros {Ω : Set ℂ} (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f Ω) :
    (∀ z ∈ Ω, f z = 0) ↔ ∃ z₀ ∈ Ω, AccPt z₀ (Filter.principal {z ∈ Ω | f z = 0}) := by
  constructor
  · intro hf0
    obtain ⟨z₀, hz₀⟩ := hΩ_conn.nonempty
    obtain ⟨Λ, hΛ_sub, _, hΛ_acc⟩ := exists_countable_subset_accPt_of_isOpen hΩ_open hz₀
    refine ⟨z₀, hz₀, hΛ_acc.mono (Filter.principal_mono.mpr fun z hz ↦ ?_)⟩
    exact ⟨hΛ_sub hz, hf0 z (hΛ_sub hz)⟩
  · rintro ⟨z₀, hz₀, hacc⟩
    have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 :=
      (accPt_iff_frequently_nhdsNE.mp hacc).mono fun _ hz ↦ hz.2
    exact (hf.analyticOnNhd hΩ_open).eqOn_zero_of_preconnected_of_frequently_eq_zero
      hΩ_conn.isPreconnected hz₀ hfreq

/-- Godefroy–Shapiro criterion for topological mixing and hypercyclicity: on a separable Banach
space over `ℝ` or `ℂ`, if the eigenvector spans for eigenvalues of norm `< 1` and norm `> 1` are
both dense, then `T` is topologically mixing and hypercyclic. -/
theorem godefroyShapiro_isTopologicallyMixing_and_isHypercyclic {𝕜 X : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
    [TopologicalSpace.SeparableSpace X] {T : X →L[𝕜] X}
    (h_lt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (h_gt : Dense (Submodule.span 𝕜 {x : X | ∃ μ : 𝕜, 1 < ‖μ‖ ∧ T x = μ • x} : Set X)) :
    IsTopologicallyMixing (⇑T) ∧ IsHypercyclic T :=
  ⟨Dynamics.isTopologicallyMixing_of_dense_span_eigenvectors h_lt h_gt,
    Dynamics.isHypercyclic_of_dense_span_eigenvectors h_lt h_gt⟩

/-- Godefroy–Shapiro criterion for Devaney chaos: on a complex normed space, if the eigenvector
spans for eigenvalues of modulus `< 1`, modulus `> 1`, and rational unimodular phases
`exp (α * π * I)` (`α : ℚ`) are all dense, then `T` is Devaney chaotic. -/
theorem godefroyShapiro_isDevaneyChaotic {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] {T : X →L[ℂ] X}
    (h_lt : Dense (Submodule.span ℂ {x : X | ∃ μ : ℂ, ‖μ‖ < 1 ∧ T x = μ • x} : Set X))
    (h_gt : Dense (Submodule.span ℂ {x : X | ∃ μ : ℂ, 1 < ‖μ‖ ∧ T x = μ • x} : Set X))
    (h_rot : Dense (Submodule.span ℂ
      {x : X | ∃ α : ℚ, T x = Complex.exp ((α : ℂ) * Real.pi * Complex.I) • x} : Set X)) :
    IsDevaneyChaotic (⇑T) :=
  Dynamics.isDevaneyChaotic_of_dense_span_rat_exp_eigenvectors h_lt h_gt h_rot

end IdentityPrincipleAndGodefroyShapiro

/-! ### Lemma 2.6 and Remark 2.7: Point-Evaluation Density and Dual Separability -/

section AnalyticFunctionSpacePointEval

/-- The zero element of an analytic function space on `Ω` vanishes at every point of `Ω`. -/
theorem IsAnalyticFunctionSpace.zero_apply {X : Type*} {Ω : Set ℂ} [AddCommMonoid X] [Module ℂ X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω] {z : ℂ} (hz : z ∈ Ω) : (0 : X) z = 0 := by
  simpa only [zero_smul, zero_mul] using
    IsAnalyticFunctionSpace.smul_apply (0 : ℂ) (0 : X) hz

/-- An element of an analytic function space on `Ω` is zero if and only if it vanishes at every
point of `Ω`. -/
theorem IsAnalyticFunctionSpace.eq_zero_iff {X : Type*} (Ω : Set ℂ) [AddCommMonoid X] [Module ℂ X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω] {f : X} :
    f = 0 ↔ ∀ z ∈ Ω, f z = 0 :=
  ⟨fun hf z hz ↦ by rw [hf, IsAnalyticFunctionSpace.zero_apply hz],
    fun hf ↦ IsAnalyticFunctionSpace.ext_on fun z hz ↦ by
      rw [hf z hz, IsAnalyticFunctionSpace.zero_apply hz]⟩

/-- Negation in an analytic function space on `Ω` acts pointwise at every point of `Ω`. -/
theorem IsAnalyticFunctionSpace.neg_apply {X : Type*} {Ω : Set ℂ} [AddCommGroup X] [Module ℂ X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω] (f : X) {z : ℂ} (hz : z ∈ Ω) :
    (-f) z = -f z := by
  simpa only [neg_one_smul, neg_one_mul] using
    IsAnalyticFunctionSpace.smul_apply (-1 : ℂ) f hz

/-- Subtraction in an analytic function space on `Ω` acts pointwise at every point of `Ω`. -/
theorem IsAnalyticFunctionSpace.sub_apply {X : Type*} {Ω : Set ℂ} [AddCommGroup X] [Module ℂ X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω] (f g : X) {z : ℂ} (hz : z ∈ Ω) :
    (f - g) z = f z - g z := by
  rw [sub_eq_add_neg, IsAnalyticFunctionSpace.add_apply f (-g) hz,
    IsAnalyticFunctionSpace.neg_apply g hz, sub_eq_add_neg]

/-- For a reflexive Banach space `X` of analytic functions on an open connected domain `Ω ⊆ ℂ`
with continuous point evaluations, the `ℂ`-linear span of `{k_z | z ∈ Λ}` is norm-dense in
`StrongDual ℂ X` whenever `Λ ⊆ Ω` has a limit point in `Ω`. -/
theorem dense_span_pointEvalCLM_of_accPt {Ω : Set ℂ} (hΩ_open : IsOpen Ω)
    (hΩ_conn : IsConnected Ω) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (heval : ∀ z ∈ Ω, Continuous (fun f : X ↦ f z))
    {Λ : Set ℂ} (hΛ_sub : Λ ⊆ Ω) (hΛ_acc : ∃ z₀ ∈ Ω, AccPt z₀ (Filter.principal Λ)) :
    Dense (Submodule.span ℂ
      {k : StrongDual ℂ X | ∃ z : ℂ, ∃ hz : z ∈ Λ,
        k = pointEvalCLM (hΛ_sub hz) (heval z (hΛ_sub hz))} : Set (StrongDual ℂ X)) := by
  let K : Set (StrongDual ℂ X) :=
    {k : StrongDual ℂ X | ∃ z : ℂ, ∃ hz : z ∈ Λ,
      k = pointEvalCLM (hΛ_sub hz) (heval z (hΛ_sub hz))}
  let S : Submodule ℂ (StrongDual ℂ X) := Submodule.span ℂ K
  have hpre : setPreannihilator (S : Set (StrongDual ℂ X)) = {(0 : X)} := by
    refine Subset.antisymm (fun f hf ↦ ?_) (fun f hf ↦ ?_)
    · rw [mem_singleton_iff, IsAnalyticFunctionSpace.eq_zero_iff Ω]
      have hΛ_zeros : Λ ⊆ {z ∈ Ω | f z = 0} := by
        intro z hz
        refine ⟨hΛ_sub hz, ?_⟩
        have hk_mem :
            pointEvalCLM (hΛ_sub hz) (heval z (hΛ_sub hz)) ∈ (S : Set (StrongDual ℂ X)) :=
          Submodule.subset_span ⟨z, hz, rfl⟩
        simpa only [pointEvalCLM_apply] using mem_setPreannihilator_iff.mp hf _ hk_mem
      obtain ⟨z₀, hz₀, hacc⟩ := hΛ_acc
      exact (eqOn_zero_iff_accPt_zeros hΩ_open hΩ_conn
        (IsAnalyticFunctionSpace.differentiableOn f)).2
        ⟨z₀, hz₀, hacc.mono (Filter.principal_mono.mpr hΛ_zeros)⟩
    · rw [mem_singleton_iff] at hf
      subst hf
      simp
  let M : Submodule ℂ (StrongDual ℂ X) := S.topologicalClosure
  have hM_coe : (M : Set (StrongDual ℂ X)) = closure (S : Set (StrongDual ℂ X)) :=
    S.topologicalClosure_coe
  have hM_pre : setPreannihilator (M : Set (StrongDual ℂ X)) = {(0 : X)} := by
    rw [hM_coe, setPreannihilator_closure_eq, hpre]
  have hM_double : doubleSetAnnihilator (M : Set (StrongDual ℂ X)) = Set.univ := by
    rw [doubleSetAnnihilator_def, hM_pre, setAnnihilator_zero_singleton]
  have hReflexiveBanach :
      CompleteSpace X ∧ Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X) :=
    ⟨inferInstanceAs (CompleteSpace X), hrefl⟩
  have hM_weakStar :
      IsClosed ((M.map StrongDual.toWeakDual.toLinearMap : Submodule ℂ (WeakDual ℂ X)) :
        Set (WeakDual ℂ X)) :=
    (isReflexiveBanach_iff_forall_isClosed_weakStar.mp hReflexiveBanach) M
      S.isClosed_topologicalClosure
  have hM_univ : (M : Set (StrongDual ℂ X)) = Set.univ := by
    rw [← doubleSetAnnihilator_eq_self_of_isClosed_weakStar M hM_weakStar, hM_double]
  rw [dense_iff_closure_eq, ← hM_coe]
  exact hM_univ

/-- The continuous dual `StrongDual ℂ X` of a reflexive Banach space `X` of analytic functions on
an open connected domain `Ω ⊆ ℂ` with continuous point evaluations is separable. -/
theorem separableSpace_strongDual_of_isAnalyticFunctionSpace {Ω : Set ℂ}
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [FunLike X ℂ ℂ] [IsAnalyticFunctionSpace X Ω]
    (hrefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℂ X))
    (heval : ∀ z ∈ Ω, Continuous (fun f : X ↦ f z)) :
    TopologicalSpace.SeparableSpace (StrongDual ℂ X) := by
  obtain ⟨z₀, hz₀⟩ := hΩ_conn.nonempty
  obtain ⟨Λ, hΛ_sub, hΛ_count, hΛ_acc⟩ := exists_countable_subset_accPt_of_isOpen hΩ_open hz₀
  let K : Set (StrongDual ℂ X) :=
    {k : StrongDual ℂ X | ∃ z : ℂ, ∃ hz : z ∈ Λ,
      k = pointEvalCLM (hΛ_sub hz) (heval z (hΛ_sub hz))}
  have hK_range :
      K = Set.range (fun w : ↥Λ ↦ pointEvalCLM (hΛ_sub w.2) (heval w.1 (hΛ_sub w.2))) := by
    ext k
    simp only [K, mem_ofPred_eq, mem_range, Subtype.exists, eq_comm]
  have : Countable ↥Λ := hΛ_count.to_subtype
  have hK_count : K.Countable := by
    rw [hK_range]
    exact Set.countable_range _
  have hdense : Dense (Submodule.span ℂ K : Set (StrongDual ℂ X)) :=
    dense_span_pointEvalCLM_of_accPt hΩ_open hΩ_conn hrefl heval hΛ_sub ⟨z₀, hz₀, hΛ_acc⟩
  have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (StrongDual ℂ X)) := by
    rw [← hdense.closure_eq]
    exact hK_count.isSeparable.span.closure
  exact TopologicalSpace.isSeparable_univ_iff.mp hsep

end AnalyticFunctionSpacePointEval

end Papers.arxiv_2209_12187

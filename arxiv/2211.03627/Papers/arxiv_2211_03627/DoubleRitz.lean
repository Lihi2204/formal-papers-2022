module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carlos Uriarte, David Pardo, Ignacio Muga,
   Judit Muñoz-Matute, "A Deep Double Ritz Method (D$^2$RM) for solving Partial Differential
   Equations using Neural Networks", arXiv:2211.03627 (v3), https://arxiv.org/abs/2211.03627v3, DOI:
   https://doi.org/10.1016/j.cma.2023.115892. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/
public import PaperLib.NumericalAnalysis.FiniteElement.Galerkin
public import PaperLib.NumericalAnalysis.FiniteElement.SaddlePoint.Basic

/-!
# From Residual Minimization to the Double Ritz Method

This module formalizes the continuous mathematical framework of Sections 2.1–2.3 of Carlos
Uriarte, David Pardo, Ignacio Muga, and Judit Muñoz-Matute, *A Deep Double Ritz Method (D²RM) for
solving Partial Differential Equations using Neural Networks* (`arXiv:2211.03627v3`,
`main.tex`, lines 154–253):

1. **Residual minimization (Section 2.1)**: Petrov–Galerkin variational formulation `b u* v = l v`
   and operator formulation `b u* = l` on real Hilbert spaces `U` and `V` (identifying `StrongDual
   ℝ V` definitionally with `V →L[ℝ] ℝ`), Nečas–Babuška well-posedness (`pgSolution`) under trial
   inf–sup stability `b.SatisfiesInfSupWith γ` and adjoint nondegeneracy `b.IsAdjointNondegenerate`,
   two-sided residual–error equivalence, and unique minimum-residual characterization.
2. **Saddle-point problem (Section 2.2)**: unit-sphere dual norm identity `‖φ‖ = sSup (φ ''
   Metric.sphere 0 1)` on any nontrivial real normed space (plus Hilbert-space attainment), the
   saddle functional `saddleJ b l u v = (b u - l) v`, and unique min–max optimality of
   `pgSolution`.
3. **Double Ritz Method with optimal test functions (Section 2.3)**: the Riesz isomorphism
   `rieszOp`, the trial-to-test operator `trialToTest`, the error–residual Riesz representation
   identity, the symmetric positive definite normal bilinear form `trialToTestForm`, the generalized
   and inner Ritz functionals `ritzFunctional`, `genRitzFunctional`, and `innerRitzFunctional`
   (linked to `ContinuousLinearMap.dirichletEnergy`), the exact quadratic energy identity
   `genRitzFunctional b l u - genRitzFunctional b l u* = (1 / 2) * ‖b u - l‖ ^ 2`, the
   operator-set reformulation over `M : Set (U → V)`, nested double-minimization optimality, and
   exact fixed-point characterizations of the alternating outer–inner Double Ritz iteration.
4. **Domain-authentic non-vacuity witness**: joint instantiation of all hypotheses on
   `EuclideanSpace ℝ (Fin 2)` via the indefinite non-coercive form
   `ContinuousLinearMap.indefiniteInfSupWitness`, non-identity `trialToTest`, nonzero forcing
   `witnessTarget`, exact solution `witnessSolution`, and `M = Set.univ`.

## Main declarations

- **Section 2.1**: `adjoint_annihilator_eq_singleton_zero_iff`,
  `infSup_le_upper_of_nontrivial`, `pgSolution`,
  `pgSolution_def`, `apply_pgSolution`, `apply_pgSolution_apply`,
  `eq_pgSolution`, `eq_pgSolution_of_forall`,
  `apply_eq_iff_eq_pgSolution`, `existsUnique_pg_variational`,
  `existsUnique_pg_operator`, `norm_pgSolution_le`,
  `inv_mul_norm_residual_le_norm_sub`, `norm_sub_le_inv_mul_norm_residual`,
  `residual_error_relation`, `norm_residual_pgSolution_eq_zero`,
  `norm_residual_pgSolution_le`, `norm_residual_eq_zero_iff`,
  `isMinOn_norm_residual_iff`, `existsUnique_isMinOn_norm_residual`.
- **Section 2.2**:
  `norm_eq_sSup_sphere`, `isGreatest_sphere_apply_norm`,
  `saddleJ`, `saddleJ_def`, `saddleJ_apply`,
  `sSup_sphere_saddleJ`, `isGreatest_sphere_saddleJ`,
  `saddleJ_pgSolution`, `sSup_sphere_saddleJ_pgSolution`,
  `isMinOn_sSup_sphere_saddleJ_iff`,
  `existsUnique_isMinOn_sSup_sphere_saddleJ`.
- **Section 2.3**: `rieszOp`, `rieszOp_def`,
  `rieszOp_apply_apply`, `rieszOp_symm_inner`, `norm_rieszOp_symm`,
  `norm_sub_eq_norm_rieszOp_symm`, `trialToTest`,
  `trialToTest_def`, `trialToTest_apply`, `trialToTest_inner`,
  `eq_trialToTest_of_inner`, `existsUnique_trialToTest_inner`,
  `norm_trialToTest_eq`, `trialToTest_injective`,
  `trialToTest_sub_eq_rieszOp_symm_residual`, `trialToTest_sub_pgSolution`,
  `trialToTestForm`, `trialToTestForm_def`,
  `trialToTestForm_apply`, `trialToTestForm_symm`,
  `trialToTestForm_apply_self`, `trialToTestForm_coercive_bound`,
  `isCoercive_trialToTestForm`, `apply_eq_iff_trialToTest_inner`,
  `existsUnique_trialToTestForm`, `pgSolution_eq_trialToTestForm_solution`,
  `eq_pgSolution_iff_forall_trialToTest_inner`, `ritzFunctional`,
  `ritzFunctional_def`, `ritzFunctional_eq_dirichletEnergy`,
  `ritzFunctional_sub_rieszOp_symm`, `ritzFunctional_rieszOp_symm`,
  `ritzFunctional_rieszOp_symm_le`, `ritzFunctional_eq_rieszOp_symm_iff`,
  `genRitzFunctional`, `genRitzFunctional_def`,
  `genRitzFunctional_apply`, `genRitzFunctional_eq_dirichletEnergy`,
  `genRitzFunctional_sub_eq_of_apply_eq`, `genRitzFunctional_eq_of_apply_eq`,
  `genRitzFunctional_sub_pgSolution`, `genRitzFunctional_pgSolution`,
  `genRitzFunctional_pgSolution_le`, `genRitzFunctional_eq_pgSolution_iff`,
  `isMinOn_genRitzFunctional_iff`, `existsUnique_isMinOn_genRitzFunctional`,
  `innerRitzFunctional`, `innerRitzFunctional_def`,
  `innerRitzFunctional_eq_ritzFunctional`,
  `innerRitzFunctional_eq_dirichletEnergy`,
  `innerRitzFunctional_sub_trialToTest`, `innerRitzFunctional_trialToTest`,
  `innerRitzFunctional_trialToTest_le`,
  `innerRitzFunctional_eq_trialToTest_iff`,
  `isMinOn_innerRitzFunctional_iff`,
  `existsUnique_isMinOn_innerRitzFunctional`,
  `isMinOn_innerRitzFunctional_comp_iff`,
  `mem_and_isMinOn_innerRitzFunctional_comp_iff`,
  `genRitzFunctional_eq_ritzFunctional_of_isMinOn`,
  `doubleRitz_nested_optimality_iff`, `doubleRitz_nested_optimality_strict`,
  `doubleRitz_fixedPoint_of_pgSolution`, `doubleRitz_fixedPoint_iff`,
  `doubleRitz_fixedPoint_iff_pgSolution`,
  `doubleRitz_fixedPoint_trialToTest_iff`.
- **Non-vacuity witness**: `witnessTarget`, `witnessSolution`,
  `indefiniteInfSupWitness_upper_bound`, `doubleRitz_witness_joint`.

## Source correspondence

- `main.tex`, Sections 2.1–2.3 (lines 154–253):
  - `\label{PG}`, eqs. (185), (188),
    `\label{residual_error_relation}`: Section 1 (`ResidualMinimization`).
  - `\label{dual}`, `\label{infsup_residual}`: Section 2 (`DualSphereNorm`, `SaddlePoint`).
  - `\label{error_residual_representation}`,
    `\label{alg:outer-inner loop}`: Section 3 (`DoubleRitzMethod`).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2211_03627

open scoped InnerProductSpace

/-! ### 1. Residual Minimization (Section 2.1) -/

section ResidualMinimization

section AdjointSet

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The right annihilator `{v : V | ∀ u : U, b u v = 0}` equals `{0}` if and only if `b` is
adjoint-nondegenerate. -/
theorem adjoint_annihilator_eq_singleton_zero_iff (b : U →L[ℝ] V →L[ℝ] ℝ) :
    {v : V | ∀ u : U, b u v = 0} = {0} ↔ b.IsAdjointNondegenerate := by
  rw [ContinuousLinearMap.isAdjointNondegenerate_iff]
  constructor
  · intro h v hv
    have hmem : v ∈ ({0} : Set V) := h ▸ hv
    simpa using hmem
  · intro h
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨h v, fun hv u ↦ by simp [hv]⟩

end AdjointSet

section Bounds

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- On a nontrivial normed trial space `U`, any inf–sup lower constant `γ` and continuity upper
bound `M` satisfy `γ ≤ M`. -/
theorem infSup_le_upper_of_nontrivial [Nontrivial U] {b : U →L[ℝ] V →L[ℝ] ℝ} {γ M : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hupper : ∀ u : U, ‖b u‖ ≤ M * ‖u‖) : γ ≤ M := by
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U)
  have hpos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  have h1 : γ * ‖u₀‖ ≤ M * ‖u₀‖ := (hγ.mul_norm_le u₀).trans (hupper u₀)
  exact le_of_mul_le_mul_right h1 hpos

/-- Residual-to-error lower bound `(1 / M) * ‖b u - l‖ ≤ ‖u - u*‖` whenever `b u* = l` and
`∀ w : U, ‖b w‖ ≤ M * ‖w‖` with `0 < M`. -/
theorem inv_mul_norm_residual_le_norm_sub {b : U →L[ℝ] V →L[ℝ] ℝ} {M : ℝ}
    (hM : 0 < M) (hupper : ∀ w : U, ‖b w‖ ≤ M * ‖w‖)
    {l : StrongDual ℝ V} {uStar : U} (huStar : b uStar = l) (u : U) :
    (1 / M) * ‖b u - l‖ ≤ ‖u - uStar‖ := by
  have hres : b u - l = b (u - uStar) := by rw [map_sub, huStar]
  rw [hres, one_div, inv_mul_le_iff₀ hM]
  exact hupper (u - uStar)

/-- Error-to-residual upper bound `‖u - u*‖ ≤ (1 / γ) * ‖b u - l‖` whenever `b u* = l` and
`b.SatisfiesInfSupWith γ`. -/
theorem norm_sub_le_inv_mul_norm_residual {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) {l : StrongDual ℝ V} {uStar : U}
    (huStar : b uStar = l) (u : U) :
    ‖u - uStar‖ ≤ (1 / γ) * ‖b u - l‖ := by
  have hres : b u - l = b (u - uStar) := by rw [map_sub, huStar]
  rw [hres, one_div, le_inv_mul_iff₀ hγ.pos]
  exact hγ.mul_norm_le (u - uStar)

end Bounds

section HilbertPG

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The exact Petrov–Galerkin solution `u* ∈ U` solving `b u* = l` (equivalently
`∀ v : V, b u* v = l v`), constructed via the Nečas–Babuška isomorphism
`ContinuousLinearMap.necasBabuskaEquiv`. -/
def pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) : U :=
  (b.necasBabuskaEquiv hγ hnd).symm l

/-- Definitional unfolding of `pgSolution`. -/
lemma pgSolution_def (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    pgSolution b hγ hnd l = (b.necasBabuskaEquiv hγ hnd).symm l := by
  rfl

/-- Applying `b` to `pgSolution b hγ hnd l` returns the right-hand side functional `l`. -/
@[simp, grind =]
lemma apply_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    b (pgSolution b hγ hnd l) = l := by
  ext v
  rw [pgSolution_def]
  exact b.apply_necasBabuskaEquiv_symm hγ hnd l v

/-- Pointwise variational identity `b (pgSolution b hγ hnd l) v = l v`. -/
@[grind =]
lemma apply_pgSolution_apply (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (v : V) :
    b (pgSolution b hγ hnd l) v = l v := by
  rw [apply_pgSolution]

/-- Uniqueness of `pgSolution` for the operator equation `b u = l`. -/
theorem eq_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : b u = l) :
    u = pgSolution b hγ hnd l := by
  rw [pgSolution_def]
  exact b.eq_necasBabuskaEquiv_symm hγ hnd fun v ↦ DFunLike.congr_fun hu v

/-- Uniqueness of `pgSolution` for the variational problem `∀ v : V, b u v = l v`. -/
theorem eq_pgSolution_of_forall {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} (hu : ∀ v : V, b u v = l v) :
    u = pgSolution b hγ hnd l :=
  eq_pgSolution hγ hnd (by ext v; exact hu v)

/-- Equivalence `b u = l ↔ u = pgSolution b hγ hnd l`. -/
theorem apply_eq_iff_eq_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    b u = l ↔ u = pgSolution b hγ hnd l :=
  ⟨eq_pgSolution hγ hnd, fun h ↦ by rw [h, apply_pgSolution]⟩

/-- Unique solvability of the Petrov–Galerkin variational problem `∀ v : V, b u v = l v`. -/
theorem existsUnique_pg_variational (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ∃! u : U, ∀ v : V, b u v = l v :=
  b.existsUnique_of_satisfiesInfSupWith hγ hnd l

/-- Unique solvability of the Petrov–Galerkin operator equation `b u = l`. -/
theorem existsUnique_pg_operator (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ∃! u : U, b u = l :=
  ⟨pgSolution b hγ hnd l, apply_pgSolution b hγ hnd l, fun _ hu ↦ eq_pgSolution hγ hnd hu⟩

/-- A priori bound `‖pgSolution b hγ hnd l‖ ≤ ‖l‖ / γ`. -/
theorem norm_pgSolution_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ‖pgSolution b hγ hnd l‖ ≤ ‖l‖ / γ := by
  rw [pgSolution_def]
  exact b.norm_necasBabuskaEquiv_symm_apply_le hγ hnd l

/-- Two-sided residual–error equivalence `(1 / M) * ‖b u - l‖ ≤ ‖u - u*‖ ≤ (1 / γ) * ‖b u - l‖`
around `u* = pgSolution b hγ hnd l` when `0 < M` and `∀ w : U, ‖b w‖ ≤ M * ‖w‖`. -/
theorem residual_error_relation {b : U →L[ℝ] V →L[ℝ] ℝ} {γ M : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (hM : 0 < M) (hupper : ∀ w : U, ‖b w‖ ≤ M * ‖w‖) (l : StrongDual ℝ V) (u : U) :
    (1 / M) * ‖b u - l‖ ≤ ‖u - pgSolution b hγ hnd l‖ ∧
      ‖u - pgSolution b hγ hnd l‖ ≤ (1 / γ) * ‖b u - l‖ :=
  ⟨inv_mul_norm_residual_le_norm_sub hM hupper (apply_pgSolution b hγ hnd l) u,
    norm_sub_le_inv_mul_norm_residual hγ (apply_pgSolution b hγ hnd l) u⟩

/-- The residual norm vanishes at `pgSolution b hγ hnd l`. -/
theorem norm_residual_pgSolution_eq_zero (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ‖b (pgSolution b hγ hnd l) - l‖ = 0 := by
  rw [apply_pgSolution, sub_self, norm_zero]

/-- `pgSolution b hγ hnd l` attains the global minimum `0` of `u ↦ ‖b u - l‖`. -/
theorem norm_residual_pgSolution_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    ‖b (pgSolution b hγ hnd l) - l‖ ≤ ‖b u - l‖ := by
  rw [norm_residual_pgSolution_eq_zero]
  exact norm_nonneg _

/-- Zero-residual characterization: `‖b u - l‖ = 0` if and only if `u = pgSolution b hγ hnd l`. -/
theorem norm_residual_eq_zero_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    ‖b u - l‖ = 0 ↔ u = pgSolution b hγ hnd l := by
  rw [norm_eq_zero, sub_eq_zero, apply_eq_iff_eq_pgSolution]

/-- Minimum-residual characterization: `u` globally minimizes `w ↦ ‖b w - l‖` over `U` if and only
if `u = pgSolution b hγ hnd l`. -/
theorem isMinOn_norm_residual_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    IsMinOn (fun w : U ↦ ‖b w - l‖) Set.univ u ↔ u = pgSolution b hγ hnd l := by
  constructor
  · intro hmin
    have hle : ‖b u - l‖ ≤ ‖b (pgSolution b hγ hnd l) - l‖ := hmin (Set.mem_univ _)
    rw [norm_residual_pgSolution_eq_zero] at hle
    exact (norm_residual_eq_zero_iff hγ hnd).mp (le_antisymm hle (norm_nonneg _))
  · rintro rfl w -
    exact norm_residual_pgSolution_le b hγ hnd l w

/-- Unique global minimizer of the residual dual norm `w ↦ ‖b w - l‖` over `U`. -/
theorem existsUnique_isMinOn_norm_residual (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ∃! u : U, IsMinOn (fun w : U ↦ ‖b w - l‖) Set.univ u :=
  ⟨pgSolution b hγ hnd l, (isMinOn_norm_residual_iff hγ hnd).mpr rfl,
    fun _ hu ↦ (isMinOn_norm_residual_iff hγ hnd).mp hu⟩

end HilbertPG

end ResidualMinimization

/-! ### 2. Saddle-Point Problem (Section 2.2) -/

section SaddlePointProblem

section DualSphereNorm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

/-- Unit-sphere dual norm characterization: on any nontrivial real normed space `V`, for every
`φ : StrongDual ℝ V`, `‖φ‖ = sSup ((fun v : V ↦ φ v) '' Metric.sphere 0 1)`. -/
theorem norm_eq_sSup_sphere (φ : StrongDual ℝ V) :
    ‖φ‖ = sSup ((fun v : V ↦ φ v) '' Metric.sphere 0 1) := by
  let S₁ : Set ℝ := (fun v : V ↦ φ v) '' Metric.sphere 0 1
  let S₂ : Set ℝ := (fun v : V ↦ ‖φ v‖) '' Metric.sphere 0 1
  have hne₁ : S₁.Nonempty := (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  have hne₂ : S₂.Nonempty := (NormedSpace.sphere_nonempty.mpr zero_le_one).image _
  have hle_norm : ∀ y ∈ S₁, y ≤ ‖φ‖ := by
    rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    calc φ v ≤ |φ v| := le_abs_self _
      _ = ‖φ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ = ‖φ‖ := by rw [hv1, mul_one]
  have hbdd₁ : BddAbove S₁ := ⟨‖φ‖, hle_norm⟩
  have h1 : sSup S₁ ≤ ‖φ‖ := csSup_le hne₁ hle_norm
  have h2 : ‖φ‖ ≤ sSup S₁ := by
    rw [← φ.sSup_sphere_eq_norm]
    refine csSup_le hne₂ ?_
    rintro _ ⟨v, hv, rfl⟩
    have hneg : -v ∈ Metric.sphere (0 : V) 1 := by
      simpa only [mem_sphere_zero_iff_norm, norm_neg] using hv
    have hp1 : φ v ≤ sSup S₁ := le_csSup hbdd₁ ⟨v, hv, rfl⟩
    have hp2 : -φ v ≤ sSup S₁ := by
      simpa only [map_neg] using le_csSup hbdd₁ ⟨-v, hneg, rfl⟩
    dsimp only
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, hp1⟩
  exact le_antisymm h2 h1

end DualSphereNorm

section SaddleDef

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]

/-- The saddle-point residual functional `saddleJ b l u v := (b u - l) v`. -/
def saddleJ (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) : ℝ :=
  (b u - l) v

/-- Definitional unfolding of `saddleJ`. -/
lemma saddleJ_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) :
    saddleJ b l u v = (b u - l) v := by
  rfl

/-- Evaluation formula `saddleJ b l u v = b u v - l v`. -/
@[simp, grind =]
lemma saddleJ_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) (v : V) :
    saddleJ b l u v = b u v - l v := by
  simp [saddleJ_def]

end SaddleDef

section SaddleSup

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V]

/-- Supremum characterization of the residual dual norm:
`sSup ((saddleJ b l u) '' Metric.sphere 0 1) = ‖b u - l‖`. -/
theorem sSup_sphere_saddleJ (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    sSup ((saddleJ b l u) '' Metric.sphere 0 1) = ‖b u - l‖ := by
  have hfun : saddleJ b l u = fun v : V ↦ (b u - l) v := by
    ext v
    exact saddleJ_def b l u v
  rw [hfun, ← norm_eq_sSup_sphere]

end SaddleSup

section SaddleGreatest

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- On a nontrivial real Hilbert space `V`, every `φ : StrongDual ℝ V` attains its dual norm
`‖φ‖` as a maximum on the unit sphere `Metric.sphere 0 1`. -/
theorem isGreatest_sphere_apply_norm [Nontrivial V] (φ : StrongDual ℝ V) :
    IsGreatest ((fun v : V ↦ φ v) '' Metric.sphere 0 1) ‖φ‖ := by
  refine ⟨?_, ?_⟩
  · by_cases hφ : φ = 0
    · obtain ⟨v₀, hv₀⟩ := (NormedSpace.sphere_nonempty (E := V)).mpr zero_le_one
      exact ⟨v₀, hv₀, by simp [hφ]⟩
    · let r : V := (InnerProductSpace.toDual ℝ V).symm φ
      have hr_norm : ‖r‖ = ‖φ‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map φ
      have hr_pos : 0 < ‖r‖ := hr_norm ▸ norm_pos_iff.mpr hφ
      let v₀ : V := ‖r‖⁻¹ • r
      have hv₀ : v₀ ∈ Metric.sphere (0 : V) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hr_pos), inv_mul_cancel₀ hr_pos.ne']
      refine ⟨v₀, hv₀, ?_⟩
      have hinner : φ v₀ = ⟪r, v₀⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
      dsimp only
      rw [hinner, inner_smul_right, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
        inv_mul_cancel₀ hr_pos.ne', one_mul, hr_norm]
  · rintro _ ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.mp hv
    calc φ v ≤ |φ v| := le_abs_self _
      _ = ‖φ v‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖φ‖ * ‖v‖ := φ.le_opNorm v
      _ = ‖φ‖ := by rw [hv1, mul_one]

/-- On a nontrivial real Hilbert test space `V`, `‖b u - l‖` is attained as the maximum of
`saddleJ b l u` on the unit sphere `Metric.sphere 0 1`. -/
theorem isGreatest_sphere_saddleJ [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (u : U) :
    IsGreatest ((saddleJ b l u) '' Metric.sphere 0 1) ‖b u - l‖ := by
  have hfun : saddleJ b l u = fun v : V ↦ (b u - l) v := by
    ext v
    exact saddleJ_def b l u v
  rw [hfun]
  exact isGreatest_sphere_apply_norm (b u - l)

end SaddleGreatest

section SaddleHilbert

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- At `u* = pgSolution b hγ hnd l`, the saddle functional `saddleJ b l u* v` vanishes for all
`v : V`. -/
theorem saddleJ_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (v : V) :
    saddleJ b l (pgSolution b hγ hnd l) v = 0 := by
  simp

/-- At `u* = pgSolution b hγ hnd l`, the unit-sphere supremum of `saddleJ b l u*` equals `0`. -/
theorem sSup_sphere_saddleJ_pgSolution [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    sSup ((saddleJ b l (pgSolution b hγ hnd l)) '' Metric.sphere 0 1) = 0 := by
  rw [sSup_sphere_saddleJ, norm_residual_pgSolution_eq_zero]

/-- Saddle-point min–max optimality characterization: `u` minimizes
`w ↦ sSup ((saddleJ b l w) '' Metric.sphere 0 1)` over `U` if and only if
`u = pgSolution b hγ hnd l`. -/
theorem isMinOn_sSup_sphere_saddleJ_iff [Nontrivial V] {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    IsMinOn (fun w : U ↦ sSup ((saddleJ b l w) '' Metric.sphere 0 1)) Set.univ u ↔
      u = pgSolution b hγ hnd l := by
  simp_rw [sSup_sphere_saddleJ]
  exact isMinOn_norm_residual_iff hγ hnd

/-- Unique min–max optimizer of `saddleJ b l` over `U × Metric.sphere 0 1`. -/
theorem existsUnique_isMinOn_sSup_sphere_saddleJ [Nontrivial V] (b : U →L[ℝ] V →L[ℝ] ℝ)
    {γ : ℝ} (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) :
    ∃! u : U, IsMinOn (fun w : U ↦ sSup ((saddleJ b l w) '' Metric.sphere 0 1)) Set.univ u :=
  ⟨pgSolution b hγ hnd l, (isMinOn_sSup_sphere_saddleJ_iff hγ hnd).mpr rfl,
    fun _ hu ↦ (isMinOn_sSup_sphere_saddleJ_iff hγ hnd).mp hu⟩

end SaddleHilbert

end SaddlePointProblem

/-! ### 3. Double Ritz Method with Optimal Test Functions (Section 2.3) -/

section DoubleRitzMethod

section RieszAndTrialToTest

/-- The Riesz representation operator `V ≃ₗᵢ[ℝ] StrongDual ℝ V`, sending `v` to
`⟪v, ·⟫_ℝ`. -/
def rieszOp (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] :
    V ≃ₗᵢ[ℝ] StrongDual ℝ V :=
  InnerProductSpace.toDual ℝ V

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Definitional unfolding of `rieszOp`. -/
lemma rieszOp_def : rieszOp V = InnerProductSpace.toDual ℝ V := by
  rfl

/-- Evaluation of `rieszOp V v w` equals `⟪v, w⟫_ℝ`. -/
@[simp, grind =]
lemma rieszOp_apply_apply (v w : V) : rieszOp V v w = ⟪v, w⟫_ℝ := by
  rfl

/-- Inverse Riesz representation identity `⟪(rieszOp V).symm φ, v⟫_ℝ = φ v`. -/
@[simp, grind =]
lemma rieszOp_symm_inner (φ : StrongDual ℝ V) (v : V) :
    ⟪(rieszOp V).symm φ, v⟫_ℝ = φ v := by
  rw [rieszOp_def]
  exact InnerProductSpace.toDual_symm_apply

/-- Isometry of `(rieszOp V).symm`: `‖(rieszOp V).symm φ‖ = ‖φ‖`. -/
@[grind =]
lemma norm_rieszOp_symm (φ : StrongDual ℝ V) : ‖(rieszOp V).symm φ‖ = ‖φ‖ :=
  (rieszOp V).symm.norm_map φ

end RieszAndTrialToTest

section TrialToTestDef

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Isometric identification of the residual norm: `‖b u - l‖ = ‖(rieszOp V).symm (b u - l)‖`. -/
theorem norm_sub_eq_norm_rieszOp_symm (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    ‖b u - l‖ = ‖(rieszOp V).symm (b u - l)‖ :=
  (norm_rieszOp_symm (b u - l)).symm

/-- The trial-to-test operator `T := R_V⁻¹ ∘ B : U →L[ℝ] V`, mapping each trial function `u`
to its optimal test function `trialToTest b u`. -/
def trialToTest (b : U →L[ℝ] V →L[ℝ] ℝ) : U →L[ℝ] V :=
  (rieszOp V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b

/-- Definitional unfolding of `trialToTest`. -/
lemma trialToTest_def (b : U →L[ℝ] V →L[ℝ] ℝ) :
    trialToTest b = (rieszOp V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp b := by
  rfl

/-- Pointwise evaluation `trialToTest b u = (rieszOp V).symm (b u)`. -/
@[simp, grind =]
lemma trialToTest_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    trialToTest b u = (rieszOp V).symm (b u) := by
  rfl

/-- Variational characterization of optimal test functions:
`⟪trialToTest b u, v⟫_ℝ = b u v` for all `v : V`. -/
@[grind =]
lemma trialToTest_inner (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    ⟪trialToTest b u, v⟫_ℝ = b u v := by
  rw [trialToTest_apply, rieszOp_symm_inner]

/-- Uniqueness of the optimal test function solving `∀ v : V, ⟪w, v⟫_ℝ = b u v`. -/
theorem eq_trialToTest_of_inner {b : U →L[ℝ] V →L[ℝ] ℝ} {u : U} {w : V}
    (hw : ∀ v : V, ⟪w, v⟫_ℝ = b u v) :
    w = trialToTest b u := by
  apply (rieszOp V).injective
  ext v
  rw [rieszOp_apply_apply, hw v, ← trialToTest_inner b u v, rieszOp_apply_apply]

/-- Existence and uniqueness of the optimal test function `w ∈ V` solving
`⟪w, v⟫_ℝ = b u v` for all `v : V`. -/
theorem existsUnique_trialToTest_inner (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ∃! w : V, ∀ v : V, ⟪w, v⟫_ℝ = b u v :=
  ⟨trialToTest b u, trialToTest_inner b u, fun _ hw ↦ eq_trialToTest_of_inner hw⟩

/-- Norm equality `‖trialToTest b u‖ = ‖b u‖`. -/
@[grind =]
lemma norm_trialToTest_eq (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ‖trialToTest b u‖ = ‖b u‖ := by
  rw [trialToTest_apply, norm_rieszOp_symm]

/-- Error–residual Riesz representation identity:
`trialToTest b (u - u*) = (rieszOp V).symm (b u - l)` whenever `b u* = l`. -/
theorem trialToTest_sub_eq_rieszOp_symm_residual {b : U →L[ℝ] V →L[ℝ] ℝ}
    {l : StrongDual ℝ V} {uStar : U} (huStar : b uStar = l) (u : U) :
    trialToTest b (u - uStar) = (rieszOp V).symm (b u - l) := by
  rw [trialToTest_apply, map_sub, huStar]

end TrialToTestDef

section TrialToTestNormedU

variable {U V : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Injectivity of `trialToTest b` under trial inf–sup stability `b.SatisfiesInfSupWith γ`. -/
theorem trialToTest_injective {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) : Function.Injective (trialToTest b) := by
  intro u₁ u₂ hu
  apply hγ.injective
  apply (rieszOp V).symm.injective
  simpa only [trialToTest_apply] using hu

end TrialToTestNormedU

section TrialToTestFormDef

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- The symmetric positive definite normal bilinear form
`(u₁, u₂) ↦ ⟪trialToTest b u₁, trialToTest b u₂⟫_ℝ` on `U`. -/
def trialToTestForm (b : U →L[ℝ] V →L[ℝ] ℝ) : U →L[ℝ] U →L[ℝ] ℝ :=
  (innerSL ℝ).bilinearComp (trialToTest b) (trialToTest b)

/-- Definitional unfolding of `trialToTestForm`. -/
lemma trialToTestForm_def (b : U →L[ℝ] V →L[ℝ] ℝ) :
    trialToTestForm b = (innerSL ℝ).bilinearComp (trialToTest b) (trialToTest b) := by
  rfl

/-- Evaluation formula `trialToTestForm b u₁ u₂ = ⟪trialToTest b u₁, trialToTest b u₂⟫_ℝ`. -/
@[simp, grind =]
lemma trialToTestForm_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (u₁ u₂ : U) :
    trialToTestForm b u₁ u₂ = ⟪trialToTest b u₁, trialToTest b u₂⟫_ℝ := by
  rfl

/-- Symmetry of `trialToTestForm b`. -/
theorem trialToTestForm_symm (b : U →L[ℝ] V →L[ℝ] ℝ) (u₁ u₂ : U) :
    trialToTestForm b u₁ u₂ = trialToTestForm b u₂ u₁ := by
  rw [trialToTestForm_apply, trialToTestForm_apply, real_inner_comm]

/-- Diagonal formula `trialToTestForm b u u = ‖trialToTest b u‖ ^ 2`. -/
theorem trialToTestForm_apply_self (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    trialToTestForm b u u = ‖trialToTest b u‖ ^ 2 := by
  rw [trialToTestForm_apply, real_inner_self_eq_norm_sq]

/-- Coercivity lower bound `γ ^ 2 * ‖u‖ ^ 2 ≤ trialToTestForm b u u` under
`b.SatisfiesInfSupWith γ`. -/
theorem trialToTestForm_coercive_bound {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (u : U) :
    γ ^ 2 * ‖u‖ ^ 2 ≤ trialToTestForm b u u := by
  rw [trialToTestForm_apply_self, norm_trialToTest_eq]
  have h1 : 0 ≤ γ * ‖u‖ := mul_nonneg hγ.pos.le (norm_nonneg u)
  have h2 : γ * ‖u‖ ≤ ‖b u‖ := hγ.mul_norm_le u
  calc γ ^ 2 * ‖u‖ ^ 2 = (γ * ‖u‖) ^ 2 := by ring
    _ ≤ ‖b u‖ ^ 2 := sq_le_sq' (by linarith [norm_nonneg (b u)]) h2

/-- Under `b.SatisfiesInfSupWith γ`, the normal bilinear form `trialToTestForm b` is coercive with
constant `γ ^ 2`. -/
theorem isCoercive_trialToTestForm (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) :
    IsCoercive (trialToTestForm b) := by
  refine ⟨γ ^ 2, sq_pos_of_pos hγ.pos, fun u ↦ ?_⟩
  simpa only [mul_assoc, ← sq] using trialToTestForm_coercive_bound hγ u

/-- Equivalence between `b u* = l` and the normal variational equation
`∀ u : U, ⟪trialToTest b u*, trialToTest b u⟫_ℝ = l (trialToTest b u)` under adjoint
nondegeneracy. -/
theorem apply_eq_iff_trialToTest_inner {b : U →L[ℝ] V →L[ℝ] ℝ}
    (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) (uStar : U) :
    b uStar = l ↔ ∀ u : U, ⟪trialToTest b uStar, trialToTest b u⟫_ℝ = l (trialToTest b u) := by
  constructor
  · intro huStar u
    rw [trialToTest_inner, huStar]
  · intro hnorm
    let r : V := (rieszOp V).symm (b uStar - l)
    have hr_orth : ∀ u : U, b u r = 0 := by
      intro u
      rw [← trialToTest_inner b u r, real_inner_comm, rieszOp_symm_inner, sub_apply,
        ← trialToTest_inner b uStar (trialToTest b u), hnorm u, sub_self]
    have hr0 : r = 0 := (ContinuousLinearMap.isAdjointNondegenerate_iff.mp hnd) r hr_orth
    have hres0 : b uStar - l = 0 := (rieszOp V).symm.injective (by simpa [r] using hr0)
    exact sub_eq_zero.mp hres0

end TrialToTestFormDef

section RitzDefinitions

section RitzBasic

variable {V : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The traditional Ritz quadratic functional `F(v) := (1 / 2) * ‖v‖ ^ 2 - l v` on `V`. -/
def ritzFunctional (l : StrongDual ℝ V) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - l v

/-- Definitional unfolding of `ritzFunctional`. -/
lemma ritzFunctional_def (l : StrongDual ℝ V) (v : V) :
    ritzFunctional l v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - l v := by
  rfl

end RitzBasic

section RitzDirichlet

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Connection between `ritzFunctional` and `ContinuousLinearMap.dirichletEnergy` for
the inner-product form `innerSL ℝ`. -/
theorem ritzFunctional_eq_dirichletEnergy (l : StrongDual ℝ V) (v : V) :
    ritzFunctional l v = (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).dirichletEnergy l v := by
  rw [ritzFunctional_def, ContinuousLinearMap.dirichletEnergy_def, innerSL_apply_apply,
    real_inner_self_eq_norm_sq]

end RitzDirichlet

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Exact quadratic identity for `ritzFunctional l`:
`ritzFunctional l v - (-(1 / 2) * ‖l‖ ^ 2) = (1 / 2) * ‖v - (rieszOp V).symm l‖ ^ 2`. -/
theorem ritzFunctional_sub_rieszOp_symm (l : StrongDual ℝ V) (v : V) :
    ritzFunctional l v - (-(1 / 2 : ℝ) * ‖l‖ ^ 2) =
      (1 / 2 : ℝ) * ‖v - (rieszOp V).symm l‖ ^ 2 := by
  let r : V := (rieszOp V).symm l
  have hr_norm : ‖r‖ = ‖l‖ := norm_rieszOp_symm l
  have hl : l v = ⟪v, r⟫_ℝ := by
    rw [real_inner_comm]
    exact (rieszOp_symm_inner l v).symm
  rw [ritzFunctional_def, hl, ← hr_norm, norm_sub_sq_real]
  ring

/-- Optimal value `ritzFunctional l ((rieszOp V).symm l) = -(1 / 2) * ‖l‖ ^ 2`. -/
theorem ritzFunctional_rieszOp_symm (l : StrongDual ℝ V) :
    ritzFunctional l ((rieszOp V).symm l) = -(1 / 2 : ℝ) * ‖l‖ ^ 2 := by
  have h := ritzFunctional_sub_rieszOp_symm l ((rieszOp V).symm l)
  simp only [sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero] at h
  linarith

/-- Global lower bound `ritzFunctional l ((rieszOp V).symm l) ≤ ritzFunctional l v`. -/
theorem ritzFunctional_rieszOp_symm_le (l : StrongDual ℝ V) (v : V) :
    ritzFunctional l ((rieszOp V).symm l) ≤ ritzFunctional l v := by
  rw [ritzFunctional_rieszOp_symm]
  have h := ritzFunctional_sub_rieszOp_symm l v
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖v - (rieszOp V).symm l‖ ^ 2 := by positivity
  linarith

/-- Strict uniqueness of `(rieszOp V).symm l` as global minimizer of `ritzFunctional l`. -/
theorem ritzFunctional_eq_rieszOp_symm_iff (l : StrongDual ℝ V) (v : V) :
    ritzFunctional l v = ritzFunctional l ((rieszOp V).symm l) ↔ v = (rieszOp V).symm l := by
  rw [ritzFunctional_rieszOp_symm]
  constructor
  · intro heq
    have h := ritzFunctional_sub_rieszOp_symm l v
    rw [heq, sub_self] at h
    have hsq : ‖v - (rieszOp V).symm l‖ ^ 2 = 0 := by linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
  · rintro rfl
    rw [← ritzFunctional_rieszOp_symm l]

/-- The generalized Ritz functional `F_T(u) := ritzFunctional l (trialToTest b u)`. -/
def genRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) : ℝ :=
  ritzFunctional l (trialToTest b u)

/-- Definitional unfolding of `genRitzFunctional`. -/
lemma genRitzFunctional_def (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    genRitzFunctional b l u = ritzFunctional l (trialToTest b u) := by
  rfl

/-- Evaluation formula
`genRitzFunctional b l u = (1 / 2) * ‖trialToTest b u‖ ^ 2 - l (trialToTest b u)`. -/
@[simp, grind =]
lemma genRitzFunctional_apply (b : U →L[ℝ] V →L[ℝ] ℝ) (l : StrongDual ℝ V) (u : U) :
    genRitzFunctional b l u = (1 / 2 : ℝ) * ‖trialToTest b u‖ ^ 2 - l (trialToTest b u) := by
  rw [genRitzFunctional_def, ritzFunctional_def]

/-- Connection between `genRitzFunctional` and `ContinuousLinearMap.dirichletEnergy` for
the normal bilinear form `trialToTestForm b`. -/
theorem genRitzFunctional_eq_dirichletEnergy (b : U →L[ℝ] V →L[ℝ] ℝ)
    (l : StrongDual ℝ V) (u : U) :
    genRitzFunctional b l u =
      (trialToTestForm b).dirichletEnergy (l.comp (trialToTest b)) u := by
  rw [genRitzFunctional_apply, ContinuousLinearMap.dirichletEnergy_def,
    trialToTestForm_apply_self, ContinuousLinearMap.comp_apply]

/-- Exact energy identity around any solution `b u* = l`:
`genRitzFunctional b l u - genRitzFunctional b l u* = (1 / 2) * ‖b u - l‖ ^ 2`. -/
theorem genRitzFunctional_sub_eq_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ}
    {l : StrongDual ℝ V} {uStar : U} (huStar : b uStar = l) (u : U) :
    genRitzFunctional b l u - genRitzFunctional b l uStar = (1 / 2 : ℝ) * ‖b u - l‖ ^ 2 := by
  have hl_u : l (trialToTest b u) = ⟪trialToTest b u, trialToTest b uStar⟫_ℝ := by
    rw [← huStar, real_inner_comm, trialToTest_inner]
  have hl_star : l (trialToTest b uStar) = ‖trialToTest b uStar‖ ^ 2 := by
    rw [← huStar, ← trialToTest_inner b uStar (trialToTest b uStar), real_inner_self_eq_norm_sq]
  have hdiff_norm : ‖trialToTest b u - trialToTest b uStar‖ = ‖b u - l‖ := by
    rw [← map_sub, trialToTest_sub_eq_rieszOp_symm_residual huStar u, norm_rieszOp_symm]
  rw [genRitzFunctional_apply, genRitzFunctional_apply, hl_u, hl_star, ← hdiff_norm,
    norm_sub_sq_real]
  ring

/-- Optimal value `genRitzFunctional b l u* = -(1 / 2) * ‖l‖ ^ 2` whenever `b u* = l`. -/
theorem genRitzFunctional_eq_of_apply_eq {b : U →L[ℝ] V →L[ℝ] ℝ}
    {l : StrongDual ℝ V} {uStar : U} (huStar : b uStar = l) :
    genRitzFunctional b l uStar = -(1 / 2 : ℝ) * ‖l‖ ^ 2 := by
  have hl : l (trialToTest b uStar) = ‖l‖ ^ 2 := by
    rw [← huStar, ← trialToTest_inner b uStar (trialToTest b uStar), real_inner_self_eq_norm_sq,
      norm_trialToTest_eq, huStar]
  rw [genRitzFunctional_apply, norm_trialToTest_eq, huStar, hl]
  ring

end RitzDefinitions

section InnerRitzBasic

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [SeminormedAddCommGroup V] [NormedSpace ℝ V]

/-- The inner Ritz functional `L_u(v) := (1 / 2) * ‖v‖ ^ 2 - b u v` on `V`. -/
def innerRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) : ℝ :=
  (1 / 2 : ℝ) * ‖v‖ ^ 2 - b u v

/-- Definitional unfolding of `innerRitzFunctional`. -/
lemma innerRitzFunctional_def (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u v = (1 / 2 : ℝ) * ‖v‖ ^ 2 - b u v := by
  rfl

/-- Evaluation formula `innerRitzFunctional b u v = ritzFunctional (b u) v`. -/
@[simp, grind =]
lemma innerRitzFunctional_eq_ritzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u v = ritzFunctional (b u) v := by
  rfl

end InnerRitzBasic

section InnerRitzDirichlet

variable {U V : Type*} [AddCommGroup U] [Module ℝ U] [TopologicalSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Connection between `innerRitzFunctional` and
`ContinuousLinearMap.dirichletEnergy` for `innerSL ℝ`. -/
theorem innerRitzFunctional_eq_dirichletEnergy (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u v = (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ).dirichletEnergy (b u) v := by
  rw [innerRitzFunctional_eq_ritzFunctional, ritzFunctional_eq_dirichletEnergy]

end InnerRitzDirichlet

section InnerRitzComplete

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Optimal value `innerRitzFunctional b u (trialToTest b u) = -(1 / 2) * ‖b u‖ ^ 2`. -/
theorem innerRitzFunctional_trialToTest (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    innerRitzFunctional b u (trialToTest b u) = -(1 / 2 : ℝ) * ‖b u‖ ^ 2 := by
  rw [innerRitzFunctional_eq_ritzFunctional, trialToTest_apply, ritzFunctional_rieszOp_symm]

/-- Exact quadratic energy identity for the inner Ritz functional:
`innerRitzFunctional b u v - innerRitzFunctional b u (trialToTest b u) =
(1 / 2) * ‖v - trialToTest b u‖ ^ 2`. -/
theorem innerRitzFunctional_sub_trialToTest (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u v - innerRitzFunctional b u (trialToTest b u) =
      (1 / 2 : ℝ) * ‖v - trialToTest b u‖ ^ 2 := by
  rw [innerRitzFunctional_trialToTest, innerRitzFunctional_eq_ritzFunctional, trialToTest_apply]
  exact ritzFunctional_sub_rieszOp_symm (b u) v

/-- Global lower bound `innerRitzFunctional b u (trialToTest b u) ≤ innerRitzFunctional b u v`. -/
theorem innerRitzFunctional_trialToTest_le (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u (trialToTest b u) ≤ innerRitzFunctional b u v := by
  rw [innerRitzFunctional_eq_ritzFunctional, trialToTest_apply]
  exact ritzFunctional_rieszOp_symm_le (b u) v

/-- Strict global uniqueness of `trialToTest b u` as minimizer of `innerRitzFunctional b u`. -/
theorem innerRitzFunctional_eq_trialToTest_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    innerRitzFunctional b u v = innerRitzFunctional b u (trialToTest b u) ↔
      v = trialToTest b u := by
  rw [innerRitzFunctional_eq_ritzFunctional, innerRitzFunctional_eq_ritzFunctional,
    trialToTest_apply]
  exact ritzFunctional_eq_rieszOp_symm_iff (b u) v

/-- Global minimizer characterization of `trialToTest b u` for `innerRitzFunctional b u`. -/
theorem isMinOn_innerRitzFunctional_iff (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) (v : V) :
    IsMinOn (innerRitzFunctional b u) Set.univ v ↔ v = trialToTest b u := by
  constructor
  · intro hmin
    have hle : innerRitzFunctional b u v ≤ innerRitzFunctional b u (trialToTest b u) :=
      hmin (Set.mem_univ _)
    exact (innerRitzFunctional_eq_trialToTest_iff b u v).mp
      (le_antisymm hle (innerRitzFunctional_trialToTest_le b u v))
  · rintro rfl w -
    exact innerRitzFunctional_trialToTest_le b u w

/-- Existence and uniqueness of the global minimizer of `innerRitzFunctional b u` over `V`. -/
theorem existsUnique_isMinOn_innerRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) (u : U) :
    ∃! v : V, IsMinOn (innerRitzFunctional b u) Set.univ v :=
  ⟨trialToTest b u, (isMinOn_innerRitzFunctional_iff b u (trialToTest b u)).mpr rfl,
    fun _ hv ↦ (isMinOn_innerRitzFunctional_iff b u _).mp hv⟩

end InnerRitzComplete

section DoubleRitzHilbert

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Error–residual Riesz identity at `pgSolution b hγ hnd l`:
`trialToTest b (u - pgSolution b hγ hnd l) = (rieszOp V).symm (b u - l)`. -/
theorem trialToTest_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    trialToTest b (u - pgSolution b hγ hnd l) = (rieszOp V).symm (b u - l) :=
  trialToTest_sub_eq_rieszOp_symm_residual (apply_pgSolution b hγ hnd l) u

/-- Existence and uniqueness of the solution to the symmetric positive definite normal variational
problem `∀ u : U, ⟪trialToTest b u*, trialToTest b u⟫_ℝ = l (trialToTest b u)` under trial
inf–sup stability. -/
theorem existsUnique_trialToTestForm (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (l : StrongDual ℝ V) :
    ∃! uStar : U, ∀ u : U, ⟪trialToTest b uStar, trialToTest b u⟫_ℝ = l (trialToTest b u) := by
  simpa only [trialToTestForm_apply, ContinuousLinearMap.comp_apply] using
    (isCoercive_trialToTestForm b hγ).existsUnique_forall_eq (l.comp (trialToTest b))

/-- `pgSolution b hγ hnd l` coincides with the Lax–Milgram solution of the coercive normal form
`trialToTestForm b` with forcing `l.comp (trialToTest b)`. -/
theorem pgSolution_eq_trialToTestForm_solution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    pgSolution b hγ hnd l =
      (isCoercive_trialToTestForm b hγ).solutionOfFunctional (l.comp (trialToTest b)) := by
  refine (isCoercive_trialToTestForm b hγ).eq_solutionOfFunctional
    (ℓ := l.comp (trialToTest b)) (u := pgSolution b hγ hnd l) fun u ↦ ?_
  rw [trialToTestForm_apply, ContinuousLinearMap.comp_apply, trialToTest_inner,
    apply_pgSolution]

/-- Characterization of `pgSolution` as the unique solution of the SPD normal variational problem
`∀ u : U, ⟪trialToTest b u*, trialToTest b u⟫_ℝ = l (trialToTest b u)`. -/
theorem eq_pgSolution_iff_forall_trialToTest_inner {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {uStar : U} :
    uStar = pgSolution b hγ hnd l ↔
      ∀ u : U, ⟪trialToTest b uStar, trialToTest b u⟫_ℝ = l (trialToTest b u) := by
  rw [← apply_eq_iff_eq_pgSolution hγ hnd, apply_eq_iff_trialToTest_inner hnd l uStar]

/-- Exact energy identity at `pgSolution b hγ hnd l`:
`genRitzFunctional b l u - genRitzFunctional b l (pgSolution b hγ hnd l) =
(1 / 2) * ‖b u - l‖ ^ 2`. -/
theorem genRitzFunctional_sub_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    genRitzFunctional b l u - genRitzFunctional b l (pgSolution b hγ hnd l) =
      (1 / 2 : ℝ) * ‖b u - l‖ ^ 2 :=
  genRitzFunctional_sub_eq_of_apply_eq (apply_pgSolution b hγ hnd l) u

/-- Optimal value of `genRitzFunctional b l` at `pgSolution b hγ hnd l`:
`genRitzFunctional b l (pgSolution b hγ hnd l) = -(1 / 2) * ‖l‖ ^ 2`. -/
theorem genRitzFunctional_pgSolution (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    genRitzFunctional b l (pgSolution b hγ hnd l) = -(1 / 2 : ℝ) * ‖l‖ ^ 2 :=
  genRitzFunctional_eq_of_apply_eq (apply_pgSolution b hγ hnd l)

/-- Global lower bound `genRitzFunctional b l (pgSolution b hγ hnd l) ≤ genRitzFunctional b l u`. -/
theorem genRitzFunctional_pgSolution_le (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) (u : U) :
    genRitzFunctional b l (pgSolution b hγ hnd l) ≤ genRitzFunctional b l u := by
  have h := genRitzFunctional_sub_pgSolution b hγ hnd l u
  have hnonneg : 0 ≤ (1 / 2 : ℝ) * ‖b u - l‖ ^ 2 := by positivity
  linarith

/-- Strict global uniqueness of `pgSolution b hγ hnd l` as minimizer of `genRitzFunctional b l`. -/
theorem genRitzFunctional_eq_pgSolution_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    genRitzFunctional b l u = genRitzFunctional b l (pgSolution b hγ hnd l) ↔
      u = pgSolution b hγ hnd l := by
  constructor
  · intro heq
    have h := genRitzFunctional_sub_pgSolution b hγ hnd l u
    rw [heq, sub_self] at h
    have hres0 : ‖b u - l‖ = 0 := sq_eq_zero_iff.mp (by linarith)
    exact (norm_residual_eq_zero_iff hγ hnd).mp hres0
  · rintro rfl
    rfl

/-- Global minimizer characterization of `pgSolution b hγ hnd l` for `genRitzFunctional b l`. -/
theorem isMinOn_genRitzFunctional_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    {l : StrongDual ℝ V} {u : U} :
    IsMinOn (genRitzFunctional b l) Set.univ u ↔ u = pgSolution b hγ hnd l := by
  constructor
  · intro hmin
    have hle : genRitzFunctional b l u ≤ genRitzFunctional b l (pgSolution b hγ hnd l) :=
      hmin (Set.mem_univ _)
    exact (genRitzFunctional_eq_pgSolution_iff hγ hnd).mp
      (le_antisymm hle (genRitzFunctional_pgSolution_le b hγ hnd l u))
  · rintro rfl w -
    exact genRitzFunctional_pgSolution_le b hγ hnd l w

/-- Existence and uniqueness of the global minimizer of `genRitzFunctional b l` over `U`. -/
theorem existsUnique_isMinOn_genRitzFunctional (b : U →L[ℝ] V →L[ℝ] ℝ) {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate) (l : StrongDual ℝ V) :
    ∃! u : U, IsMinOn (genRitzFunctional b l) Set.univ u :=
  ⟨pgSolution b hγ hnd l, (isMinOn_genRitzFunctional_iff hγ hnd).mpr rfl,
    fun _ hu ↦ (isMinOn_genRitzFunctional_iff hγ hnd).mp hu⟩

end DoubleRitzHilbert

section OperatorSetBasic

variable {U V : Type*} [SeminormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Operator-set inner minimization characterization: under pointwise attainability of
`trialToTest b u` in `M : Set (U → V)`, an operator `τ_u : U → V` minimizes
`τ ↦ innerRitzFunctional b u (τ u)` over `M` if and only if `τ_u u = trialToTest b u`. -/
theorem isMinOn_innerRitzFunctional_comp_iff {b : U →L[ℝ] V →L[ℝ] ℝ}
    {M : Set (U → V)} {u : U} (hatt : ∃ τ ∈ M, τ u = trialToTest b u)
    (τ_u : U → V) :
    IsMinOn (fun τ : U → V ↦ innerRitzFunctional b u (τ u)) M τ_u ↔
      τ_u u = trialToTest b u := by
  constructor
  · intro hmin
    obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := hatt
    have hle : innerRitzFunctional b u (τ_u u) ≤ innerRitzFunctional b u (τ₀ u) := hmin hτ₀
    rw [hτ₀_eq] at hle
    exact (innerRitzFunctional_eq_trialToTest_iff b u (τ_u u)).mp
      (le_antisymm hle (innerRitzFunctional_trialToTest_le b u (τ_u u)))
  · intro heq τ hτ_mem
    change innerRitzFunctional b u (τ_u u) ≤ innerRitzFunctional b u (τ u)
    rw [heq]
    exact innerRitzFunctional_trialToTest_le b u (τ u)

/-- Membership-guarded operator-set inner minimization characterization: `τ_u ∈ M` minimizes
`τ ↦ innerRitzFunctional b u (τ u)` over `M` if and only if `τ_u ∈ M` and
`τ_u u = trialToTest b u`. -/
theorem mem_and_isMinOn_innerRitzFunctional_comp_iff {b : U →L[ℝ] V →L[ℝ] ℝ}
    {M : Set (U → V)} {u : U} (hatt : ∃ τ ∈ M, τ u = trialToTest b u)
    (τ_u : U → V) :
    (τ_u ∈ M ∧ IsMinOn (fun τ : U → V ↦ innerRitzFunctional b u (τ u)) M τ_u) ↔
      (τ_u ∈ M ∧ τ_u u = trialToTest b u) :=
  and_congr_right fun _ ↦ isMinOn_innerRitzFunctional_comp_iff hatt τ_u

/-- When `τ_u` minimizes `τ ↦ innerRitzFunctional b u (τ u)` over `M` under pointwise
attainability, evaluating `ritzFunctional l (τ_u u)` recovers `genRitzFunctional b l u`. -/
theorem genRitzFunctional_eq_ritzFunctional_of_isMinOn {b : U →L[ℝ] V →L[ℝ] ℝ}
    {M : Set (U → V)} {u : U} (hatt : ∃ τ ∈ M, τ u = trialToTest b u)
    {τ_u : U → V} (hmin : IsMinOn (fun τ : U → V ↦ innerRitzFunctional b u (τ u)) M τ_u)
    (l : StrongDual ℝ V) :
    genRitzFunctional b l u = ritzFunctional l (τ_u u) := by
  have heq : τ_u u = trialToTest b u :=
    (isMinOn_innerRitzFunctional_comp_iff hatt τ_u).mp hmin
  rw [genRitzFunctional_def, heq]

/-- Exact nested Double Ritz fixed-point characterization: under pointwise attainability at `u`,
`(u, τ)` is an `M`-feasible simultaneous inner–outer minimizer if and only if `τ ∈ M`,
`τ u = trialToTest b u`, and `‖trialToTest b u - (rieszOp V).symm l‖ ≤ ‖τ w - (rieszOp V).symm l‖`
for all `w : U`. -/
theorem doubleRitz_fixedPoint_iff {b : U →L[ℝ] V →L[ℝ] ℝ} (l : StrongDual ℝ V)
    {M : Set (U → V)} {u : U} (hatt : ∃ τ' ∈ M, τ' u = trialToTest b u)
    (τ : U → V) :
    (τ ∈ M ∧ IsMinOn (fun τ' : U → V ↦ innerRitzFunctional b u (τ' u)) M τ ∧
      IsMinOn (fun w : U ↦ ritzFunctional l (τ w)) Set.univ u) ↔
      (τ ∈ M ∧ τ u = trialToTest b u ∧
        ∀ w : U, ‖trialToTest b u - (rieszOp V).symm l‖ ≤ ‖τ w - (rieszOp V).symm l‖) := by
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hinner, houter⟩
    have hτu : τ u = trialToTest b u :=
      (isMinOn_innerRitzFunctional_comp_iff hatt τ).mp hinner
    refine ⟨hτu, fun w ↦ ?_⟩
    have hle : ritzFunctional l (τ u) ≤ ritzFunctional l (τ w) := houter (Set.mem_univ w)
    have h1 := ritzFunctional_sub_rieszOp_symm l (τ u)
    have h2 := ritzFunctional_sub_rieszOp_symm l (τ w)
    have hsq : ‖trialToTest b u - (rieszOp V).symm l‖ ^ 2 ≤ ‖τ w - (rieszOp V).symm l‖ ^ 2 := by
      rw [← hτu]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  · rintro ⟨hτu, hdist⟩
    refine ⟨(isMinOn_innerRitzFunctional_comp_iff hatt τ).mpr hτu, fun w hw ↦ ?_⟩
    change ritzFunctional l (τ u) ≤ ritzFunctional l (τ w)
    have h1 := ritzFunctional_sub_rieszOp_symm l (τ u)
    have h2 := ritzFunctional_sub_rieszOp_symm l (τ w)
    have hsq : ‖τ u - (rieszOp V).symm l‖ ^ 2 ≤ ‖τ w - (rieszOp V).symm l‖ ^ 2 := by
      rw [hτu]
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hdist w)
    linarith

end OperatorSetBasic

section OperatorSetReformulation

variable {U V : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Nested double-minimization characterization: under global attainability in `M`, a pair
`(uStar, τStar)` is optimal for the nested outer–inner Ritz problem if and only if
`uStar = pgSolution b hγ hnd l`, `τStar ∈ M`, and `τStar uStar = trialToTest b uStar`. -/
theorem doubleRitz_nested_optimality_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) {M : Set (U → V)}
    (hatt : ∀ u : U, ∃ τ ∈ M, τ u = trialToTest b u)
    (uStar : U) (τStar : U → V) :
    (τStar ∈ M ∧ IsMinOn (fun τ : U → V ↦ innerRitzFunctional b uStar (τ uStar)) M τStar ∧
      ∀ (u : U) (τ : U → V), τ ∈ M →
        IsMinOn (fun τ' : U → V ↦ innerRitzFunctional b u (τ' u)) M τ →
        ritzFunctional l (τStar uStar) ≤ ritzFunctional l (τ u)) ↔
      (uStar = pgSolution b hγ hnd l ∧ τStar ∈ M ∧ τStar uStar = trialToTest b uStar) := by
  constructor
  · rintro ⟨hτStar, hinner, houter⟩
    have hτ_eq : τStar uStar = trialToTest b uStar :=
      (isMinOn_innerRitzFunctional_comp_iff (hatt uStar) τStar).mp hinner
    obtain ⟨τ₀, hτ₀, hτ₀_eq⟩ := hatt (pgSolution b hγ hnd l)
    have hmin₀ : IsMinOn (fun τ' : U → V ↦
        innerRitzFunctional b (pgSolution b hγ hnd l) (τ' (pgSolution b hγ hnd l))) M τ₀ :=
      (isMinOn_innerRitzFunctional_comp_iff (hatt (pgSolution b hγ hnd l)) τ₀).mpr hτ₀_eq
    have hle : ritzFunctional l (τStar uStar) ≤ ritzFunctional l (τ₀ (pgSolution b hγ hnd l)) :=
      houter (pgSolution b hγ hnd l) τ₀ hτ₀ hmin₀
    rw [hτ_eq, hτ₀_eq] at hle
    have hgen_le : genRitzFunctional b l uStar ≤ genRitzFunctional b l (pgSolution b hγ hnd l) :=
      hle
    have hu_eq : uStar = pgSolution b hγ hnd l :=
      (genRitzFunctional_eq_pgSolution_iff hγ hnd).mp
        (le_antisymm hgen_le (genRitzFunctional_pgSolution_le b hγ hnd l uStar))
    exact ⟨hu_eq, hτStar, hτ_eq⟩
  · rintro ⟨rfl, hτStar, hτ_eq⟩
    refine ⟨hτStar, (isMinOn_innerRitzFunctional_comp_iff (hatt _) τStar).mpr hτ_eq, ?_⟩
    intro u τ hτ hmin
    have hτu : τ u = trialToTest b u :=
      (isMinOn_innerRitzFunctional_comp_iff (hatt u) τ).mp hmin
    rw [hτ_eq, hτu]
    exact genRitzFunctional_pgSolution_le b hγ hnd l u

/-- Strict nested double-minimization comparison: for any `u : U` and any inner minimizers
`τ_u, τStar` over `M` at `u` and `u* = pgSolution b hγ hnd l`, `ritzFunctional l (τStar u*) ≤
ritzFunctional l (τ_u u)` with equality if and only if `u = u*`. -/
theorem doubleRitz_nested_optimality_strict {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) {M : Set (U → V)}
    (hatt : ∀ u : U, ∃ τ ∈ M, τ u = trialToTest b u)
    {u : U} {τ_u τStar : U → V}
    (hmin_u : IsMinOn (fun τ : U → V ↦ innerRitzFunctional b u (τ u)) M τ_u)
    (hmin_star : IsMinOn (fun τ : U → V ↦
      innerRitzFunctional b (pgSolution b hγ hnd l) (τ (pgSolution b hγ hnd l))) M τStar) :
    ritzFunctional l (τStar (pgSolution b hγ hnd l)) ≤ ritzFunctional l (τ_u u) ∧
      (ritzFunctional l (τStar (pgSolution b hγ hnd l)) = ritzFunctional l (τ_u u) ↔
        u = pgSolution b hγ hnd l) := by
  have h1 : genRitzFunctional b l u = ritzFunctional l (τ_u u) :=
    genRitzFunctional_eq_ritzFunctional_of_isMinOn (hatt u) hmin_u l
  have h2 : genRitzFunctional b l (pgSolution b hγ hnd l) =
      ritzFunctional l (τStar (pgSolution b hγ hnd l)) :=
    genRitzFunctional_eq_ritzFunctional_of_isMinOn (hatt _) hmin_star l
  rw [← h1, ← h2]
  refine ⟨genRitzFunctional_pgSolution_le b hγ hnd l u, ?_⟩
  rw [eq_comm]
  exact genRitzFunctional_eq_pgSolution_iff hγ hnd

/-- Exact fixed-point property at `(u*, τ*)`: if `u* = pgSolution b hγ hnd l` and `τ* ∈ M`
satisfies `τ* u* = trialToTest b u*`, then `τ* ∈ M` minimizes `τ ↦ innerRitzFunctional b u* (τ u*)`
over `M` and `u*` minimizes `w ↦ ritzFunctional l (τ* w)` over all `w : U`. -/
theorem doubleRitz_fixedPoint_of_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) {M : Set (U → V)}
    (hatt : ∃ τ ∈ M, τ (pgSolution b hγ hnd l) = trialToTest b (pgSolution b hγ hnd l))
    {τStar : U → V} (hτStar : τStar ∈ M)
    (hτStar_eq : τStar (pgSolution b hγ hnd l) = trialToTest b (pgSolution b hγ hnd l)) :
    τStar ∈ M ∧
      IsMinOn (fun τ : U → V ↦
        innerRitzFunctional b (pgSolution b hγ hnd l) (τ (pgSolution b hγ hnd l))) M τStar ∧
      IsMinOn (fun w : U ↦ ritzFunctional l (τStar w)) Set.univ (pgSolution b hγ hnd l) := by
  refine ⟨hτStar, (isMinOn_innerRitzFunctional_comp_iff hatt τStar).mpr hτStar_eq, ?_⟩
  intro w hw
  change ritzFunctional l (τStar (pgSolution b hγ hnd l)) ≤ ritzFunctional l (τStar w)
  have hr : trialToTest b (pgSolution b hγ hnd l) = (rieszOp V).symm l := by
    rw [trialToTest_apply, apply_pgSolution]
  rw [hτStar_eq, hr]
  exact ritzFunctional_rieszOp_symm_le l (τStar w)

/-- Fixed-point equivalence for operators `τ` whose range captures `(rieszOp V).symm l`:
`(u, τ)` is an `M`-feasible fixed point of the alternating Double Ritz loop if and only if
`u = pgSolution b hγ hnd l`, `τ ∈ M`, and `τ u = trialToTest b u`. -/
theorem doubleRitz_fixedPoint_iff_pgSolution {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) {M : Set (U → V)} {u : U}
    (hatt : ∃ τ' ∈ M, τ' u = trialToTest b u) (τ : U → V)
    (hcover : (rieszOp V).symm l ∈ Set.range τ) :
    (τ ∈ M ∧ IsMinOn (fun τ' : U → V ↦ innerRitzFunctional b u (τ' u)) M τ ∧
      IsMinOn (fun w : U ↦ ritzFunctional l (τ w)) Set.univ u) ↔
      (u = pgSolution b hγ hnd l ∧ τ ∈ M ∧ τ u = trialToTest b u) := by
  rw [doubleRitz_fixedPoint_iff l hatt τ]
  constructor
  · rintro ⟨hτ, hτu, hdist⟩
    obtain ⟨w₀, hw₀⟩ := hcover
    have hle : ‖trialToTest b u - (rieszOp V).symm l‖ ≤ 0 := by
      simpa only [hw₀, sub_self, norm_zero] using hdist w₀
    have hteq : trialToTest b u = (rieszOp V).symm l :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
    have hbeq : b u = l := by
      apply (rieszOp V).symm.injective
      simpa only [trialToTest_apply] using hteq
    exact ⟨eq_pgSolution hγ hnd hbeq, hτ, hτu⟩
  · rintro ⟨rfl, hτ, hτu⟩
    refine ⟨hτ, hτu, fun w ↦ ?_⟩
    have hteq : trialToTest b (pgSolution b hγ hnd l) = (rieszOp V).symm l := by
      rw [trialToTest_apply, apply_pgSolution]
    rw [hteq, sub_self, norm_zero]
    exact norm_nonneg _

/-- Exact fixed-point equivalence at the true trial-to-test operator `trialToTest b ∈ M`:
`(u, trialToTest b)` is a simultaneous inner–outer Double Ritz minimizer if and only if
`u = pgSolution b hγ hnd l`. -/
theorem doubleRitz_fixedPoint_trialToTest_iff {b : U →L[ℝ] V →L[ℝ] ℝ} {γ : ℝ}
    (hγ : b.SatisfiesInfSupWith γ) (hnd : b.IsAdjointNondegenerate)
    (l : StrongDual ℝ V) {M : Set (U → V)}
    (htrial_mem : (trialToTest b : U → V) ∈ M) (u : U) :
    (IsMinOn (fun τ' : U → V ↦ innerRitzFunctional b u (τ' u)) M (trialToTest b) ∧
      IsMinOn (fun w : U ↦ ritzFunctional l (trialToTest b w)) Set.univ u) ↔
      u = pgSolution b hγ hnd l := by
  have hatt : ∃ τ' ∈ M, τ' u = trialToTest b u := ⟨trialToTest b, htrial_mem, rfl⟩
  have hcover : (rieszOp V).symm l ∈ Set.range (trialToTest b : U → V) :=
    ⟨pgSolution b hγ hnd l, by rw [trialToTest_apply, apply_pgSolution]⟩
  have hiff := doubleRitz_fixedPoint_iff_pgSolution hγ hnd l hatt (trialToTest b) hcover
  simpa only [htrial_mem, true_and, and_true] using hiff

end OperatorSetReformulation

end DoubleRitzMethod

/-! ### 4. Domain-Authentic Non-Vacuity Witness -/

section NonVacuityWitness

/-- Concrete nonzero right-hand side functional `l(y) = y 0 + 2 * y 1` on
`EuclideanSpace ℝ (Fin 2)`. -/
def witnessTarget : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) :=
  EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
    (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)

/-- Definitional unfolding of `witnessTarget`. -/
lemma witnessTarget_def :
    witnessTarget = EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) +
      (2 : ℝ) • EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) := by
  rfl

/-- Evaluation formula `witnessTarget y = y 0 + 2 * y 1`. -/
@[simp, grind =]
lemma witnessTarget_apply (y : EuclideanSpace ℝ (Fin 2)) :
    witnessTarget y = y 0 + 2 * y 1 := by
  simp [witnessTarget_def]

/-- Exact Petrov–Galerkin solution `(1, -2)` for `ContinuousLinearMap.indefiniteInfSupWitness`
with right-hand side `witnessTarget`. -/
def witnessSolution : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
    (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)

/-- Definitional unfolding of `witnessSolution`. -/
lemma witnessSolution_def :
    witnessSolution = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) -
      (2 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  rfl

/-- Continuity upper bound `‖indefiniteInfSupWitness u‖ ≤ 1 * ‖u‖` for all
`u : EuclideanSpace ℝ (Fin 2)`. -/
theorem indefiniteInfSupWitness_upper_bound (u : EuclideanSpace ℝ (Fin 2)) :
    ‖ContinuousLinearMap.indefiniteInfSupWitness u‖ ≤ 1 * ‖u‖ := by
  rw [one_mul]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun y ↦ ?_
  rw [Real.norm_eq_abs, ContinuousLinearMap.indefiniteInfSupWitness_apply]
  have hu : u 0 ^ 2 + u 1 ^ 2 = ‖u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hy : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  have hsq : (u 0 * y 0 - u 1 * y 1) ^ 2 ≤ (‖u‖ * ‖y‖) ^ 2 := by
    have hdiff : (u 0 ^ 2 + u 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) - (u 0 * y 0 - u 1 * y 1) ^ 2 =
        (u 0 * y 1 + u 1 * y 0) ^ 2 := by ring
    have hnonneg : (u 0 * y 0 - u 1 * y 1) ^ 2 ≤ (u 0 ^ 2 + u 1 ^ 2) * (y 0 ^ 2 + y 1 ^ 2) := by
      linarith [sq_nonneg (u 0 * y 1 + u 1 * y 0)]
    rw [hu, hy] at hnonneg
    linarith [show (‖u‖ * ‖y‖) ^ 2 = ‖u‖ ^ 2 * ‖y‖ ^ 2 by ring]
  exact (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (norm_nonneg u) (norm_nonneg y))).mp
    (by simpa only [sq_abs] using hsq)

/-- Joint domain-authentic non-vacuity verification on `U = V = EuclideanSpace ℝ (Fin 2)` with the
indefinite non-coercive form `b := ContinuousLinearMap.indefiniteInfSupWitness`, forcing
`l := witnessTarget`, solution `u* := witnessSolution`, and `M := Set.univ`. -/
theorem doubleRitz_witness_joint :
    let b := ContinuousLinearMap.indefiniteInfSupWitness
    let hγ := ContinuousLinearMap.indefiniteInfSupWitness_satisfiesInfSupWith
    let hnd := ContinuousLinearMap.indefiniteInfSupWitness_isAdjointNondegenerate
    let l := witnessTarget
    let uStar := witnessSolution
    let M : Set (EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := Set.univ
    let τStar : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := trialToTest b
    Nontrivial (EuclideanSpace ℝ (Fin 2)) ∧
      b.SatisfiesInfSupWith 1 ∧
      b.IsAdjointNondegenerate ∧
      ¬ IsCoercive b ∧
      (∀ u, ‖b u‖ ≤ 1 * ‖u‖) ∧
      trialToTest b ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) ∧
      b uStar = l ∧
      pgSolution b hγ hnd l = uStar ∧
      sSup ((saddleJ b l uStar) '' Metric.sphere 0 1) = 0 ∧
      IsMinOn (fun w ↦ sSup ((saddleJ b l w) '' Metric.sphere 0 1)) Set.univ uStar ∧
      genRitzFunctional b l uStar = -(5 / 2 : ℝ) ∧
      IsMinOn (genRitzFunctional b l) Set.univ uStar ∧
      IsMinOn (innerRitzFunctional b uStar) Set.univ (trialToTest b uStar) ∧
      (∀ u, ∃ τ ∈ M, τ u = trialToTest b u) ∧
      IsMinOn (fun τ ↦ innerRitzFunctional b uStar (τ uStar)) M τStar ∧
      IsMinOn (fun w ↦ ritzFunctional l (τStar w)) Set.univ uStar := by
  intro b hγ hnd l uStar M τStar
  have huStar_eq : b uStar = l := by
    ext y
    simp [b, uStar, l, witnessSolution_def]
  have hpg : pgSolution b hγ hnd l = uStar := (eq_pgSolution hγ hnd huStar_eq).symm
  have hT_ne_id : trialToTest b ≠ ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
    intro hid
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have h1 : ⟪trialToTest b e₁, e₁⟫_ℝ = ⟪e₁, e₁⟫_ℝ := by
      rw [hid, ContinuousLinearMap.id_apply]
    have hleft : ⟪trialToTest b e₁, e₁⟫_ℝ = -1 := by
      rw [trialToTest_inner]
      simp [b, e₁]
    have hright : ⟪e₁, e₁⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    linarith
  have hl_norm_sq : ‖l‖ ^ 2 = 5 := by
    have hbasis := (EuclideanSpace.basisFun (Fin 2) ℝ).norm_dual l
    rw [Fin.sum_univ_two] at hbasis
    have hsum : ‖l‖ ^ 2 = 1 + 2 ^ 2 := by simpa [l] using hbasis
    linarith
  have hgen_val : genRitzFunctional b l uStar = -(5 / 2 : ℝ) := by
    rw [genRitzFunctional_eq_of_apply_eq huStar_eq, hl_norm_sq]
    norm_num
  have hatt : ∀ u, ∃ τ ∈ M, τ u = trialToTest b u := fun _ ↦ ⟨τStar, Set.mem_univ _, rfl⟩
  have hfp := doubleRitz_fixedPoint_of_pgSolution hγ hnd l (hatt (pgSolution b hγ hnd l))
    (Set.mem_univ τStar) rfl
  rw [hpg] at hfp
  refine ⟨inferInstance, hγ, hnd, ContinuousLinearMap.not_isCoercive_indefiniteInfSupWitness,
    indefiniteInfSupWitness_upper_bound, hT_ne_id, huStar_eq, hpg, ?_, ?_, hgen_val, ?_, ?_,
    hatt, hfp.2.1, hfp.2.2⟩
  · rw [← hpg]
    exact sSup_sphere_saddleJ_pgSolution b hγ hnd l
  · rw [← hpg]
    exact (isMinOn_sSup_sphere_saddleJ_iff hγ hnd).mpr rfl
  · rw [← hpg]
    exact (isMinOn_genRitzFunctional_iff hγ hnd).mpr rfl
  · exact (isMinOn_innerRitzFunctional_iff b uStar (trialToTest b uStar)).mpr rfl

end NonVacuityWitness

end Papers.arxiv_2211_03627

end

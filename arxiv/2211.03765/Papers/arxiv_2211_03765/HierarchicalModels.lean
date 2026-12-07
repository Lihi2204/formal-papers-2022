module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wayne A. Johnson, "Exponential Hilbert series
and hierarchical log-linear models", arXiv:2211.03765 (v2), https://arxiv.org/abs/2211.03765v2.
Original paper copyright (c) 2022 Wayne A. Johnson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.RingTheory.StanleyReisner.EVector
public import Papers.arxiv_2211_03765.LogLinearGeometry
public import Papers.arxiv_2211_03765.LogLinearModels

import Mathlib.Data.Fintype.Pi

/-!
# Hierarchical Log-Linear Models, Simplicial Design Matrices, and Model Dimension

This module formalizes Section 2 of `arXiv:2211.03765v2`: hierarchical log-linear models on finite
product state spaces indexed by facets of a finite abstract simplicial complex, their `{0, 1}`
sufficient-statistic design matrices, and the combinatorial rank, smooth embedded submanifold
dimension, degrees-of-freedom, and main-effect / saturated model formulas, all under standard Lean
axioms.

## Main declarations

- `HierarchicalParamIdx`, `hierarchicalParamIdxEquivSigma`, `instFintypeHierarchicalParamIdx`,
  `hierarchicalPartitionFn`, `hierarchicalParamDist`, `hierarchicalModel`, `hierarchicalMatrix`,
  `hierarchicalMatrix_apply_eq_zero_or_one`, `one_mem_realRowSpan_hierarchicalMatrix`,
  `logLinearPartitionFn_hierarchicalMatrix`, `logLinearParamDist_hierarchicalMatrix`,
  `hierarchicalModel_eq_logLinearModel`, `hierarchicalModel_nonempty`.
- `finrank_realRowSpan_hierarchicalMatrix`, `rank_hierarchicalMatrix`,
  `rank_hierarchicalMatrix_fin`, `isEmbeddedSubmanifold_hierarchicalModel`,
  `isEmbeddedSubmanifold_hierarchicalModel_eq_sum`, `finrank_tangent_hierarchicalModel`,
  `codim_tangent_hierarchicalModel`, `rank_hierarchicalMatrix_bot`,
  `rank_hierarchicalMatrix_top`, `hierarchicalModel_top_eq_probSimplexInterior`.

## Source correspondence

- `arXiv:2211.03765v2`, Section 2 (Definition of $\mathcal{M}_\Gamma$ and $\{0, 1\}$-matrix
  $A_\Gamma$): `HierarchicalParamIdx`, `hierarchicalPartitionFn`, `hierarchicalParamDist`,
  `hierarchicalModel`, `hierarchicalMatrix`, `hierarchicalMatrix_apply_eq_zero_or_one`,
  `one_mem_realRowSpan_hierarchicalMatrix`, `logLinearPartitionFn_hierarchicalMatrix`,
  `logLinearParamDist_hierarchicalMatrix`, `hierarchicalModel_eq_logLinearModel`,
  `hierarchicalModel_nonempty`.
- `arXiv:2211.03765v2`, Section 2 (Proposition on $\mathrm{rank}(A_\Gamma)$, model dimension
  $\mathrm{rank}(A_\Gamma) - 1$, degrees of freedom $\#\mathcal{R} - \mathrm{rank}(A_\Gamma)$, and
  main-effect / saturated models): `finrank_realRowSpan_hierarchicalMatrix`,
  `rank_hierarchicalMatrix`, `rank_hierarchicalMatrix_fin`,
  `isEmbeddedSubmanifold_hierarchicalModel`, `isEmbeddedSubmanifold_hierarchicalModel_eq_sum`,
  `finrank_tangent_hierarchicalModel`, `codim_tangent_hierarchicalModel`,
  `rank_hierarchicalMatrix_bot`, `rank_hierarchicalMatrix_top`,
  `hierarchicalModel_top_eq_probSimplexInterior`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2211_03765

open Function Module Set
open scoped Manifold

/-! ### Hierarchical log-linear models and the `{0, 1}`-design matrix `A_Γ` -/

section HierarchicalModel
variable {ι : Type*} [Fintype ι]
/-- Parameter index for the hierarchical log-linear model associated to `Γ` and `Ω`, pairing a
facet `F ∈ Γ.facetsFinset` with a joint state assignment on the vertices of `F`. -/
@[ext]
structure HierarchicalParamIdx (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*) where
  /-- The facet indexing this interaction parameter. -/
  facet : Γ.facetsFinset
  /-- The joint state assignment on the vertices of `facet`. -/
  val : ∀ f : facet.1, Ω f
/-- Equivalence between `HierarchicalParamIdx Γ Ω` and `Σ F : Γ.facetsFinset, ∀ f : F.1, Ω f`. -/
def hierarchicalParamIdxEquivSigma (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*) :
    HierarchicalParamIdx Γ Ω ≃ Σ F : Γ.facetsFinset, ∀ f : F.1, Ω f where
  toFun q := ⟨q.facet, q.val⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
/-- Evaluation of `hierarchicalParamIdxEquivSigma`. -/
@[simp, grind =]
theorem hierarchicalParamIdxEquivSigma_apply (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    (q : HierarchicalParamIdx Γ Ω) :
    hierarchicalParamIdxEquivSigma Γ Ω q = ⟨q.facet, q.val⟩ := by
  rw [hierarchicalParamIdxEquivSigma]; rfl
/-- Evaluation of the inverse of `hierarchicalParamIdxEquivSigma`. -/
@[simp, grind =]
theorem hierarchicalParamIdxEquivSigma_symm_apply (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    (p : Σ F : Γ.facetsFinset, ∀ f : F.1, Ω f) :
    (hierarchicalParamIdxEquivSigma Γ Ω).symm p = ⟨p.1, p.2⟩ := by
  rw [hierarchicalParamIdxEquivSigma]; rfl
/-- Finite type instance on `HierarchicalParamIdx Γ Ω` when each `Ω v` is finite. -/
noncomputable instance instFintypeHierarchicalParamIdx {Γ : AbstractSimplicialComplex ι}
    {Ω : ι → Type*} [∀ v, Fintype (Ω v)] : Fintype (HierarchicalParamIdx Γ Ω) := by classical
  exact Fintype.ofEquiv (Σ F : Γ.facetsFinset, ∀ f : F.1, Ω f)
    (hierarchicalParamIdxEquivSigma Γ Ω).symm
/-- Partition function `Z(θ) = ∑ x : ∀ v, Ω v, ∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩`. -/
noncomputable def hierarchicalPartitionFn (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) : ℝ :=
  have := Classical.decEq ι
  ∑ x : ∀ v, Ω v, ∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩
/-- Unfolding formula for `hierarchicalPartitionFn`. -/
theorem hierarchicalPartitionFn_def (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) :
    hierarchicalPartitionFn Γ Ω θ =
      (have := Classical.decEq ι
      ∑ x : ∀ v, Ω v, ∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩) := by
  rw [hierarchicalPartitionFn]
/-- Finite-sum formula for `hierarchicalPartitionFn Γ Ω θ` for any `[Fintype (∀ v, Ω v)]`. -/
theorem hierarchicalPartitionFn_eq_sum (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) :
    hierarchicalPartitionFn Γ Ω θ =
      ∑ x : ∀ v, Ω v, ∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩ := by
  rw [hierarchicalPartitionFn_def]
  exact congrArg
    (fun inst : Fintype (∀ v, Ω v) ↦ @Finset.sum (∀ v, Ω v) ℝ _ (@Finset.univ _ inst) _)
    (Subsingleton.elim _ _)
/-- For positive parameters `θ` on nonempty finite `Ω`, `0 < hierarchicalPartitionFn Γ Ω θ`. -/
theorem hierarchicalPartitionFn_pos (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] {θ : HierarchicalParamIdx Γ Ω → ℝ}
    (hθ : ∀ q, 0 < θ q) : 0 < hierarchicalPartitionFn Γ Ω θ := by classical
  rw [hierarchicalPartitionFn_eq_sum]
  exact Finset.sum_pos (fun x _ ↦ Finset.prod_pos fun F _ ↦ hθ ⟨F, F.1.restrict x⟩)
    Finset.univ_nonempty
/-- Normalized facet-factored distribution
`p_θ(x) = (∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩) / Z(θ)` on `∀ v, Ω v`. -/
noncomputable def hierarchicalParamDist (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) : (∀ v, Ω v) → ℝ :=
  fun x ↦ (∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩) / hierarchicalPartitionFn Γ Ω θ
/-- Unfolding formula for `hierarchicalParamDist`. -/
theorem hierarchicalParamDist_def (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) :
    hierarchicalParamDist Γ Ω θ =
      fun x ↦ (∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩) / hierarchicalPartitionFn Γ Ω θ := by
  ext x; rw [hierarchicalParamDist]
/-- Pointwise evaluation of `hierarchicalParamDist`. -/
@[simp, grind =]
theorem hierarchicalParamDist_apply (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) (x : ∀ v, Ω v) :
    hierarchicalParamDist Γ Ω θ x =
      (∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩) / hierarchicalPartitionFn Γ Ω θ := by
  rw [hierarchicalParamDist]
/-- For positive `θ` on nonempty finite `Ω`, `hierarchicalParamDist Γ Ω θ` lies in
`probSimplexInterior (∀ v, Ω v)`. -/
theorem hierarchicalParamDist_mem_probSimplexInterior (Γ : AbstractSimplicialComplex ι)
    (Ω : ι → Type*) [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)]
    {θ : HierarchicalParamIdx Γ Ω → ℝ} (hθ : ∀ q, 0 < θ q) :
    hierarchicalParamDist Γ Ω θ ∈ probSimplexInterior (∀ v, Ω v) := by classical
  have hZ : 0 < hierarchicalPartitionFn Γ Ω θ := hierarchicalPartitionFn_pos Γ Ω hθ
  rw [mem_probSimplexInterior_iff]
  refine ⟨fun x ↦ ?_, ?_⟩
  · rw [hierarchicalParamDist_apply]
    exact div_pos (Finset.prod_pos fun F _ ↦ hθ ⟨F, F.1.restrict x⟩) hZ
  · simp_rw [hierarchicalParamDist_apply, div_eq_mul_inv, ← Finset.sum_mul,
      ← hierarchicalPartitionFn_eq_sum]
    exact mul_inv_cancel₀ hZ.ne'
/-- The **hierarchical log-linear model** `𝓜_Γ` associated to `Γ` and `Ω`. -/
def hierarchicalModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] : Set ((∀ v, Ω v) → ℝ) :=
  {p ∈ probSimplex (∀ v, Ω v) |
    ∃ θ : HierarchicalParamIdx Γ Ω → ℝ, (∀ q, 0 < θ q) ∧ p = hierarchicalParamDist Γ Ω θ}
/-- Unfolding formula for `hierarchicalModel`. -/
theorem hierarchicalModel_def (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] :
    hierarchicalModel Γ Ω =
      {p ∈ probSimplex (∀ v, Ω v) |
        ∃ θ : HierarchicalParamIdx Γ Ω → ℝ, (∀ q, 0 < θ q) ∧ p = hierarchicalParamDist Γ Ω θ} := by
  rw [hierarchicalModel]
/-- Membership characterization for `hierarchicalModel`. -/
@[simp, grind =]
theorem mem_hierarchicalModel_iff {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    [∀ v, Fintype (Ω v)] {p : (∀ v, Ω v) → ℝ} :
    p ∈ hierarchicalModel Γ Ω ↔
      p ∈ probSimplex (∀ v, Ω v) ∧
        ∃ θ : HierarchicalParamIdx Γ Ω → ℝ, (∀ q, 0 < θ q) ∧ p = hierarchicalParamDist Γ Ω θ := by
  rw [hierarchicalModel_def]; rfl
/-- The `{0, 1}` sufficient-statistic design matrix `A_Γ` whose `(⟨F, u⟩, x)` entry is `1` if
`F.1.restrict x = u` and `0` otherwise. -/
noncomputable def hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*) :
    Matrix (HierarchicalParamIdx Γ Ω) (∀ v, Ω v) ℤ :=
  have := fun F : Γ.facetsFinset ↦ Classical.decEq (∀ f : F.1, Ω f)
  Matrix.of fun q x ↦ if q.facet.1.restrict x = q.val then 1 else 0
/-- Unfolding formula for `hierarchicalMatrix`. -/
theorem hierarchicalMatrix_def (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*) :
    hierarchicalMatrix Γ Ω =
      (have := fun F : Γ.facetsFinset ↦ Classical.decEq (∀ f : F.1, Ω f)
      Matrix.of fun q x ↦ if q.facet.1.restrict x = q.val then 1 else 0) := by
  rw [hierarchicalMatrix]
/-- When `q.facet.1.restrict x = q.val`, `hierarchicalMatrix Γ Ω q x = 1`. -/
theorem hierarchicalMatrix_apply_of_eq {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    {q : HierarchicalParamIdx Γ Ω} {x : ∀ v, Ω v} (h : q.facet.1.restrict x = q.val) :
    hierarchicalMatrix Γ Ω q x = 1 := by
  rw [hierarchicalMatrix_def, Matrix.of_apply]; split_ifs; rfl
/-- When `q.facet.1.restrict x ≠ q.val`, `hierarchicalMatrix Γ Ω q x = 0`. -/
theorem hierarchicalMatrix_apply_of_ne {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    {q : HierarchicalParamIdx Γ Ω} {x : ∀ v, Ω v} (h : q.facet.1.restrict x ≠ q.val) :
    hierarchicalMatrix Γ Ω q x = 0 := by
  rw [hierarchicalMatrix_def, Matrix.of_apply]; split_ifs <;> first | contradiction | rfl
/-- Every entry of `hierarchicalMatrix Γ Ω` is `0` or `1` (`A_Γ` is a `{0, 1}`-matrix). -/
theorem hierarchicalMatrix_apply_eq_zero_or_one (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    (q : HierarchicalParamIdx Γ Ω) (x : ∀ v, Ω v) :
    hierarchicalMatrix Γ Ω q x = 0 ∨ hierarchicalMatrix Γ Ω q x = 1 := by
  by_cases h : q.facet.1.restrict x = q.val
  · exact Or.inr (hierarchicalMatrix_apply_of_eq h)
  · exact Or.inl (hierarchicalMatrix_apply_of_ne h)
/-- The all-ones vector `1 : (∀ v, Ω v) → ℝ` belongs to `(hierarchicalMatrix Γ Ω).realRowSpan`. -/
theorem one_mem_realRowSpan_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Finite (Ω v)] : (1 : (∀ v, Ω v) → ℝ) ∈ (hierarchicalMatrix Γ Ω).realRowSpan := by
  classical
  have := fun v ↦ Fintype.ofFinite (Ω v)
  obtain ⟨F₀, hF₀⟩ := Γ.facetsFinset_nonempty
  let F : Γ.facetsFinset := ⟨F₀, hF₀⟩
  let row := ((hierarchicalMatrix Γ Ω).map (Int.castRingHom ℝ)).row
  have hsum_mem : ∑ u : ∀ f : F.1, Ω f, row ⟨F, u⟩ ∈ (hierarchicalMatrix Γ Ω).realRowSpan := by
    rw [Matrix.realRowSpan_def]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨⟨F, u⟩, rfl⟩
  suffices hsum_eq : (∑ u : ∀ f : F.1, Ω f, row ⟨F, u⟩) = 1 by rwa [← hsum_eq]
  ext x; rw [Finset.sum_apply, Pi.one_apply, Finset.sum_eq_single (F.1.restrict x)]
  · have h1 : hierarchicalMatrix Γ Ω ⟨F, F.1.restrict x⟩ x = 1 :=
      hierarchicalMatrix_apply_of_eq rfl
    simp [row, h1]
  · intro u _ hu
    have h0 : hierarchicalMatrix Γ Ω ⟨F, u⟩ x = 0 := hierarchicalMatrix_apply_of_ne hu.symm
    simp [row, h0]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
private lemma prod_zpow_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) (x : ∀ v, Ω v) :
    (∏ q : HierarchicalParamIdx Γ Ω, θ q ^ (hierarchicalMatrix Γ Ω q x)) =
      ∏ F : Γ.facetsFinset, θ ⟨F, F.1.restrict x⟩ := by classical
  have hprod_sigma : (∏ q : HierarchicalParamIdx Γ Ω, θ q ^ (hierarchicalMatrix Γ Ω q x)) =
      ∏ F : Γ.facetsFinset, ∏ u : (∀ f : F.1, Ω f),
        θ ⟨F, u⟩ ^ (hierarchicalMatrix Γ Ω ⟨F, u⟩ x) := by
    rw [Fintype.prod_equiv (hierarchicalParamIdxEquivSigma Γ Ω)
      (fun q ↦ θ q ^ (hierarchicalMatrix Γ Ω q x))
      (fun p ↦ θ ⟨p.1, p.2⟩ ^ (hierarchicalMatrix Γ Ω ⟨p.1, p.2⟩ x)) (fun _ ↦ rfl)]
    exact Fintype.prod_sigma (fun p : Σ F : Γ.facetsFinset, ∀ f : F.1, Ω f ↦
      θ ⟨p.1, p.2⟩ ^ (hierarchicalMatrix Γ Ω ⟨p.1, p.2⟩ x))
  rw [hprod_sigma]
  refine Finset.prod_congr rfl fun F _ ↦ ?_
  rw [Finset.prod_eq_single (F.1.restrict x)]
  · rw [hierarchicalMatrix_apply_of_eq rfl, zpow_one]
  · intro u _ hu; rw [hierarchicalMatrix_apply_of_ne hu.symm, zpow_zero]
  · exact fun hnot ↦ absurd (Finset.mem_univ _) hnot
/-- `logLinearPartitionFn (hierarchicalMatrix Γ Ω) θ` equals `hierarchicalPartitionFn Γ Ω θ`. -/
theorem logLinearPartitionFn_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) :
    logLinearPartitionFn (hierarchicalMatrix Γ Ω) θ = hierarchicalPartitionFn Γ Ω θ := by
  rw [logLinearPartitionFn_def, hierarchicalPartitionFn_eq_sum]
  exact Finset.sum_congr rfl fun x _ ↦ prod_zpow_hierarchicalMatrix Γ Ω θ x
/-- `logLinearParamDist (hierarchicalMatrix Γ Ω) θ` equals `hierarchicalParamDist Γ Ω θ`. -/
theorem logLinearParamDist_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] (θ : HierarchicalParamIdx Γ Ω → ℝ) :
    logLinearParamDist (hierarchicalMatrix Γ Ω) θ = hierarchicalParamDist Γ Ω θ := by
  ext x; rw [logLinearParamDist_apply, hierarchicalParamDist_apply, prod_zpow_hierarchicalMatrix,
    logLinearPartitionFn_hierarchicalMatrix]
/-- **Equivalence of hierarchical models and discrete log-linear models.** On nonempty finite `Ω`,
`hierarchicalModel Γ Ω = logLinearModel (hierarchicalMatrix Γ Ω)`. -/
theorem hierarchicalModel_eq_logLinearModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] :
    hierarchicalModel Γ Ω = logLinearModel (hierarchicalMatrix Γ Ω) := by classical
  rw [logLinearModel_eq_paramDist_image (one_mem_realRowSpan_hierarchicalMatrix Γ Ω)]
  ext p
  simp only [mem_hierarchicalModel_iff, Set.mem_ofPred_eq, logLinearParamDist_hierarchicalMatrix]
  exact ⟨fun h ↦ h.2, fun ⟨θ, hθ, hp⟩ ↦
    ⟨hp ▸ probSimplexInterior_subset_probSimplex _
      (hierarchicalParamDist_mem_probSimplexInterior Γ Ω hθ), θ, hθ, hp⟩⟩
/-- On nonempty finite coordinate state spaces `Ω`, `hierarchicalModel Γ Ω` is nonempty. -/
theorem hierarchicalModel_nonempty (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] : (hierarchicalModel Γ Ω).Nonempty := by classical
  rw [hierarchicalModel_eq_logLinearModel]
  exact logLinearModel_nonempty (one_mem_realRowSpan_hierarchicalMatrix Γ Ω)
end HierarchicalModel

/-! ### Rank of `A_Γ`, embedded submanifold dimension, and degrees of freedom -/

section RankAndSubmanifold
variable {ι : Type*}
private noncomputable def cylVec {Ω : ι → Type*} (G : Finset ι) (w : ∀ g : G, Ω g.1) :
    (∀ v, Ω v) → ℝ :=
  have := Classical.decEq (∀ g : G, Ω g.1)
  fun x ↦ if G.restrict x = w then 1 else 0
private lemma cylVec_apply_of_eq {Ω : ι → Type*} {G : Finset ι} {w : ∀ g : G, Ω g.1}
    {x : ∀ v, Ω v} (h : G.restrict x = w) : cylVec G w x = 1 := by
  dsimp only [cylVec]; split_ifs; rfl
private lemma cylVec_apply_of_ne {Ω : ι → Type*} {G : Finset ι} {w : ∀ g : G, Ω g.1}
    {x : ∀ v, Ω v} (h : G.restrict x ≠ w) : cylVec G w x = 0 := by
  dsimp only [cylVec]; split_ifs <;> first | contradiction | rfl
private noncomputable def patchState {Ω : ι → Type*} (o z : ∀ v, Ω v) (T : Finset ι) :
    ∀ v, Ω v :=
  have := Classical.decPred (· ∈ T)
  fun v ↦ if v ∈ T then z v else o v
variable [Fintype ι]
private noncomputable def stateSupport {Ω : ι → Type*} (o x : ∀ v, Ω v) : Finset ι :=
  have := fun v ↦ Classical.decEq (Ω v)
  Finset.univ.filter fun v ↦ x v ≠ o v
@[simp] private lemma mem_stateSupport_iff {Ω : ι → Type*} {o x : ∀ v, Ω v} {v : ι} :
    v ∈ stateSupport o x ↔ x v ≠ o v := by classical simp [stateSupport]
private noncomputable def augStates (Γ : AbstractSimplicialComplex ι) {Ω : ι → Type*}
    [Fintype (∀ v, Ω v)] (o : ∀ v, Ω v) : Finset (∀ v, Ω v) :=
  have := Classical.decPred (fun x : ∀ v, Ω v ↦ stateSupport o x ∈ Γ.augFacesFinset)
  Finset.univ.filter fun x ↦ stateSupport o x ∈ Γ.augFacesFinset
@[simp] private lemma mem_augStates_iff {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    [Fintype (∀ v, Ω v)] {o x : ∀ v, Ω v} :
    x ∈ augStates Γ o ↔ stateSupport o x ∈ Γ.augFacesFinset := by classical simp [augStates]
private noncomputable def stateSupportFiberEquiv {Ω : ι → Type*} (o : ∀ v, Ω v) (F : Finset ι) :
    {x : ∀ v, Ω v // stateSupport o x = F} ≃ (∀ f : F, {a : Ω f.1 // a ≠ o f.1}) where
  toFun x f := ⟨x.1 f.1, by
    have hf : f.1 ∈ stateSupport o x.1 := by rw [x.2]; exact f.2
    exact (mem_stateSupport_iff (o := o) (x := x.1)).mp hf⟩
  invFun g :=
    have := Classical.decPred (· ∈ F)
    ⟨fun v ↦ if hv : v ∈ F then (g ⟨v, hv⟩).1 else o v, by
      ext v; rw [mem_stateSupport_iff]
      by_cases hv : v ∈ F
      · simp [hv, (g ⟨v, hv⟩).2]
      · simp [hv]⟩
  left_inv x := by
    apply Subtype.ext; ext v; dsimp only; split_ifs with hv
    · rfl
    · have hv_not : v ∉ stateSupport o x.1 := by rw [x.2]; exact hv
      exact (not_ne_iff.mp ((mem_stateSupport_iff (o := o) (x := x.1)).not.mp hv_not)).symm
  right_inv g := by
    ext f; dsimp only; split_ifs with hf
    · rfl
    · exact absurd f.2 hf
private lemma card_augStates (Γ : AbstractSimplicialComplex ι) {Ω : ι → Type*}
    [∀ v, Fintype (Ω v)] [Fintype (∀ v, Ω v)] (o : ∀ v, Ω v) :
    (augStates Γ o).card = ∑ F ∈ Γ.augFacesFinset, ∏ f ∈ F, (Fintype.card (Ω f) - 1) := by
  classical
  rw [Finset.card_eq_sum_card_fiberwise (f := stateSupport o) (t := Γ.augFacesFinset)
    (fun x hx ↦ mem_augStates_iff.mp hx)]
  refine Finset.sum_congr rfl fun F hF ↦ ?_
  have hfilter : {x ∈ augStates Γ o | stateSupport o x = F} =
      Finset.univ.filter (fun x : ∀ v, Ω v ↦ stateSupport o x = F) := by
    ext x
    simp only [Finset.mem_filter, mem_augStates_iff, Finset.mem_univ, true_and,
      and_iff_right_iff_imp]
    exact fun hx ↦ hx ▸ hF
  have hcard_ne (v : ι) : Fintype.card {a : Ω v // a ≠ o v} = Fintype.card (Ω v) - 1 := by
    rw [Fintype.card_subtype]
    have herase : Finset.univ.filter (fun a : Ω v ↦ a ≠ o v) = Finset.univ.erase (o v) := by
      ext a; simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ (o v)), Finset.card_univ]
  rw [hfilter, ← Fintype.card_subtype, Fintype.card_congr (stateSupportFiberEquiv o F),
    Fintype.card_pi]
  exact (Finset.prod_congr rfl fun f _ ↦ hcard_ne f.1).trans
    (F.prod_coe_sort (fun v ↦ Fintype.card (Ω v) - 1))
private lemma cylVec_mem_realRowSpan {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    [∀ v, Finite (Ω v)] {G : Finset ι} (hG : G ∈ Γ.augFacesFinset) (w : ∀ g : G, Ω g.1) :
    cylVec G w ∈ (hierarchicalMatrix Γ Ω).realRowSpan := by classical
  have := fun v ↦ Fintype.ofFinite (Ω v)
  obtain ⟨F₀, hF₀, hGF⟩ := Γ.exists_subset_mem_facetsFinset hG
  let F : Γ.facetsFinset := ⟨F₀, hF₀⟩
  let U : Finset (∀ f : F.1, Ω f) := Finset.univ.filter (fun u ↦ Finset.restrict₂ hGF u = w)
  let row := ((hierarchicalMatrix Γ Ω).map (Int.castRingHom ℝ)).row
  have hmem : ∑ u ∈ U, row ⟨F, u⟩ ∈ (hierarchicalMatrix Γ Ω).realRowSpan := by
    rw [Matrix.realRowSpan_def]
    exact Submodule.sum_mem _ fun u _ ↦ Submodule.subset_span ⟨⟨F, u⟩, rfl⟩
  suffices heq : ∑ u ∈ U, row ⟨F, u⟩ = cylVec G w by rwa [← heq]
  ext x; rw [Finset.sum_apply]
  have hrow (u : ∀ f : F.1, Ω f) :
      row ⟨F, u⟩ x = if F.1.restrict x = u then (1 : ℝ) else 0 := by
    by_cases hux : F.1.restrict x = u
    · have h1 : hierarchicalMatrix Γ Ω ⟨F, u⟩ x = 1 := hierarchicalMatrix_apply_of_eq hux
      simp [row, hux, h1]
    · have h0 : hierarchicalMatrix Γ Ω ⟨F, u⟩ x = 0 := hierarchicalMatrix_apply_of_ne hux
      simp [row, hux, h0]
  simp_rw [hrow]; rw [Finset.sum_ite_eq]
  have hres_comp : Finset.restrict₂ hGF (F.1.restrict x) = G.restrict x := rfl
  have hmemU : F.1.restrict x ∈ U ↔ G.restrict x = w := by rw [Finset.mem_filter_univ, hres_comp]
  by_cases hgx : G.restrict x = w
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd (hmemU.mpr hgx) hne, cylVec_apply_of_eq hgx]
  · rw [ite_eq_right_iff.mpr fun hmem ↦ absurd hmem (hmemU.not.mpr hgx), cylVec_apply_of_ne hgx]
private lemma card_augStates_le_finrank_realRowSpan (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [∀ v, Finite (Ω v)] [Fintype (∀ v, Ω v)] (o : ∀ v, Ω v) :
    (augStates Γ o).card ≤ Module.finrank ℝ (hierarchicalMatrix Γ Ω).realRowSpan := by classical
  let S := augStates Γ o
  let e : S → (hierarchicalMatrix Γ Ω).realRowSpan := fun y ↦
    ⟨cylVec (stateSupport o y.1) ((stateSupport o y.1).restrict y.1),
      cylVec_mem_realRowSpan (mem_augStates_iff.mp y.2) _⟩
  have hli : LinearIndependent ℝ e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc y₁; by_contra hy₁
    let N : Finset S := Finset.univ.filter (fun y ↦ c y ≠ 0)
    obtain ⟨y₀, hy₀N, hy₀_min⟩ := Finset.exists_min_image N (fun y : S ↦ (stateSupport o y.1).card)
      ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁⟩⟩
    have hc_y₀ : c y₀ ≠ 0 := (Finset.mem_filter.mp hy₀N).2
    have heval := congr_fun (congr_arg Subtype.val hc) y₀.1
    rw [Submodule.coe_sum, Finset.sum_apply, ZeroMemClass.coe_zero, Pi.zero_apply] at heval
    have hsingle : (∑ y : S, (c y • e y : (hierarchicalMatrix Γ Ω).realRowSpan).1 y₀.1) =
        c y₀ * (e y₀).1 y₀.1 := by
      rw [Finset.sum_eq_single y₀]
      · simp
      · intro y _ hy_ne
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul]
        by_cases hcy : c y = 0
        · simp [hcy]
        · have hyN : y ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hcy⟩
          have he_zero : (e y).1 y₀.1 = 0 := by
            refine cylVec_apply_of_ne fun hres ↦ hy_ne (Subtype.ext ?_)
            have hsub : stateSupport o y.1 ⊆ stateSupport o y₀.1 := by
              intro v hv
              have hvy : y₀.1 v = y.1 v := congr_fun hres ⟨v, hv⟩
              exact (mem_stateSupport_iff (o := o) (x := y₀.1)).mpr
                (hvy ▸ (mem_stateSupport_iff (o := o) (x := y.1)).mp hv)
            have hsupp_eq : stateSupport o y.1 = stateSupport o y₀.1 :=
              Finset.eq_of_subset_of_card_le hsub (hy₀_min y hyN)
            ext v
            by_cases hv : v ∈ stateSupport o y.1
            · exact (congr_fun hres ⟨v, hv⟩).symm
            · have hv₀ : v ∉ stateSupport o y₀.1 := hsupp_eq ▸ hv
              rw [not_ne_iff.mp ((mem_stateSupport_iff (o := o) (x := y.1)).not.mp hv),
                not_ne_iff.mp ((mem_stateSupport_iff (o := o) (x := y₀.1)).not.mp hv₀)]
          simp [he_zero]
      · exact fun hnot ↦ absurd (Finset.mem_univ y₀) hnot
    have he_y₀ : (e y₀).1 y₀.1 = 1 := cylVec_apply_of_eq rfl
    rw [hsingle, he_y₀, mul_one] at heval
    exact hc_y₀ heval
  simpa only [Fintype.card_coe, S] using hli.fintype_card_le_finrank
private lemma patchState_stateSupport_self {Ω : ι → Type*} (o z : ∀ v, Ω v) :
    patchState o z (stateSupport o z) = z := by
  classical ext v; dsimp only [patchState]
  by_cases hv : v ∈ stateSupport o z
  · simp [hv]
  · simp only [hv, ↓reduceIte]
    exact (not_ne_iff.mp ((mem_stateSupport_iff (o := o) (x := z)).not.mp hv)).symm
private lemma stateSupport_patchState_subset {Ω : ι → Type*} (o z : ∀ v, Ω v) (T : Finset ι) :
    stateSupport o (patchState o z T) ⊆ T := by classical
  intro v hv; rw [mem_stateSupport_iff] at hv; dsimp only [patchState] at hv
  by_contra hvT; simp [hvT] at hv
private lemma altSum_row_patchState_eq_zero {Γ : AbstractSimplicialComplex ι} {Ω : ι → Type*}
    (o z : ∀ v, Ω v) {D : Finset ι} (hD : D ∉ Γ.augFacesFinset)
    (q : HierarchicalParamIdx Γ Ω) :
    ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card *
      ((hierarchicalMatrix Γ Ω).map (Int.castRingHom ℝ)).row q (patchState o z T) = 0 := by
  classical
  let row := ((hierarchicalMatrix Γ Ω).map (Int.castRingHom ℝ)).row q
  have hnot_sub : ¬ D ⊆ q.facet.1 := fun hsub ↦
    hD (Γ.augFacesFinset_lower hsub (Γ.mem_augFacesFinset_of_mem_facetsFinset q.facet.2))
  obtain ⟨v₀, hv₀D, hv₀F⟩ := Finset.not_subset.mp hnot_sub
  let P₁ := D.powerset.filter (fun T ↦ v₀ ∈ T)
  let P₀ := D.powerset.filter (fun T ↦ v₀ ∉ T)
  have hpart := Finset.sum_filter_add_sum_filter_not D.powerset (fun T ↦ v₀ ∈ T)
    (fun T ↦ (-1 : ℝ) ^ T.card * row (patchState o z T))
  change (∑ T ∈ P₁, (-1 : ℝ) ^ T.card * row (patchState o z T)) +
      (∑ T ∈ P₀, (-1 : ℝ) ^ T.card * row (patchState o z T)) = _ at hpart
  rw [← hpart]
  have hbij : (∑ S ∈ P₁, (-1 : ℝ) ^ S.card * row (patchState o z S)) =
      ∑ T ∈ P₀, -((-1 : ℝ) ^ T.card * row (patchState o z T)) := by
    symm
    refine Finset.sum_nbij (insert v₀) ?_ ?_ ?_ ?_
    · intro T hT
      obtain ⟨hTD, _⟩ := Finset.mem_filter.mp hT
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.insert_subset hv₀D (Finset.mem_powerset.mp hTD)),
          Finset.mem_insert_self v₀ T⟩
    · intro T₁ hT₁ T₂ hT₂ hins
      have herase := congrArg (fun S : Finset ι ↦ S.erase v₀) hins
      rwa [Finset.erase_insert (Finset.mem_filter.mp hT₁).2,
        Finset.erase_insert (Finset.mem_filter.mp hT₂).2] at herase
    · intro S hS
      obtain ⟨hSD, hv₀S⟩ := Finset.mem_filter.mp hS
      exact ⟨S.erase v₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset v₀ S).trans (Finset.mem_powerset.mp hSD)),
        Finset.notMem_erase v₀ S⟩, Finset.insert_erase hv₀S⟩
    · intro T hT
      have hv₀T : v₀ ∉ T := (Finset.mem_filter.mp hT).2
      have hres_eq : q.facet.1.restrict (patchState o z (insert v₀ T)) =
          q.facet.1.restrict (patchState o z T) := by
        ext f
        have hfv₀ : f.1 ≠ v₀ := fun heq ↦ hv₀F (heq ▸ f.2)
        have hmem_iff : f.1 ∈ insert v₀ T ↔ f.1 ∈ T := Finset.mem_insert.trans (or_iff_right hfv₀)
        dsimp only [Finset.restrict, patchState]
        by_cases hfT : f.1 ∈ T
        · simp [hfT, hmem_iff.mpr hfT]
        · simp [hfT, hmem_iff.not.mpr hfT]
      have hrow_eq : row (patchState o z (insert v₀ T)) = row (patchState o z T) := by
        dsimp only [row, Matrix.row_apply, Matrix.map_apply]
        by_cases hq : q.facet.1.restrict (patchState o z T) = q.val
        · rw [hierarchicalMatrix_apply_of_eq (hres_eq.trans hq), hierarchicalMatrix_apply_of_eq hq]
        · rw [hierarchicalMatrix_apply_of_ne (hres_eq ▸ hq), hierarchicalMatrix_apply_of_ne hq]
      rw [Finset.card_insert_of_notMem hv₀T, pow_succ, hrow_eq]; ring
  rw [hbij, Finset.sum_neg_distrib, neg_add_cancel]
private lemma finrank_realRowSpan_le_card_augStates (Γ : AbstractSimplicialComplex ι)
    {Ω : ι → Type*} [Fintype (∀ v, Ω v)] (o : ∀ v, Ω v) :
    Module.finrank ℝ (hierarchicalMatrix Γ Ω).realRowSpan ≤ (augStates Γ o).card := by classical
  let S := augStates Γ o
  let res : (hierarchicalMatrix Γ Ω).realRowSpan →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun f y ↦ f.1 y.1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hinj : Function.Injective res := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro f hf
    have hfS : ∀ x ∈ S, f.1 x = 0 := fun x hx ↦ congr_fun hf ⟨x, hx⟩
    suffices hall : ∀ (n : ℕ) (z : ∀ v, Ω v), (stateSupport o z).card = n → f.1 z = 0 by
      exact Subtype.ext (funext fun z ↦ hall (stateSupport o z).card z rfl)
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z hn
      let D := stateSupport o z
      by_cases hD : D ∈ Γ.augFacesFinset
      · exact hfS z (mem_augStates_iff.mpr hD)
      · let Φ : ((∀ v, Ω v) → ℝ) →ₗ[ℝ] ℝ :=
          { toFun := fun g ↦ ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card * g (patchState o z T)
            map_add' := fun _ _ ↦ by simp [mul_add, Finset.sum_add_distrib]
            map_smul' := fun _ _ ↦ by simp [Finset.mul_sum, mul_left_comm] }
        have hker : (hierarchicalMatrix Γ Ω).realRowSpan ≤ LinearMap.ker Φ := by
          rw [Matrix.realRowSpan_def, Submodule.span_le]
          rintro _ ⟨q, rfl⟩; exact altSum_row_patchState_eq_zero o z hD q
        have hΦf : ∑ T ∈ D.powerset, (-1 : ℝ) ^ T.card * f.1 (patchState o z T) = 0 := hker f.2
        rw [Finset.sum_eq_single D] at hΦf
        · rw [patchState_stateSupport_self] at hΦf
          exact (mul_eq_zero.mp hΦf).resolve_left (pow_ne_zero _ (by norm_num))
        · intro T hTD hTne
          have hTssub : T ⊂ D :=
            Finset.ssubset_iff_subset_ne.mpr ⟨Finset.mem_powerset.mp hTD, hTne⟩
          have hcard_lt : (stateSupport o (patchState o z T)).card < n :=
            (Finset.card_le_card (stateSupport_patchState_subset o z T)).trans_lt
              (hn ▸ Finset.card_lt_card hTssub)
          rw [ih _ hcard_lt _ rfl, mul_zero]
        · exact fun hnot ↦ absurd (Finset.mem_powerset_self D) hnot
  simpa only [Module.finrank_pi, Fintype.card_coe, S] using res.finrank_le_finrank_of_injective hinj
/-- **Real row-span dimension formula for hierarchical log-linear models.** -/
theorem finrank_realRowSpan_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] :
    Module.finrank ℝ (hierarchicalMatrix Γ Ω).realRowSpan =
      ∑ F ∈ Γ.augFacesFinset, ∏ f ∈ F, (Fintype.card (Ω f) - 1) := by classical
  let o : ∀ v, Ω v := fun v ↦ Classical.arbitrary (Ω v)
  rw [← card_augStates Γ o]
  exact le_antisymm (finrank_realRowSpan_le_card_augStates Γ o)
    (card_augStates_le_finrank_realRowSpan Γ o)
/-- **Combinatorial rank formula for the hierarchical design matrix `A_Γ`.** -/
theorem rank_hierarchicalMatrix (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    (hierarchicalMatrix Γ Ω).rank =
      ∑ F ∈ Γ.augFacesFinset, ∏ f ∈ F, (Fintype.card (Ω f) - 1) := by
  rw [← Matrix.finrank_realRowSpan, finrank_realRowSpan_hierarchicalMatrix]
/-- Specialization of `rank_hierarchicalMatrix` to `Fin m` and `Ω i = Fin (r i)` (`0 < r i`). -/
theorem rank_hierarchicalMatrix_fin {m : ℕ} (Γ : AbstractSimplicialComplex (Fin m))
    {r : Fin m → ℕ} (hr : ∀ i, 0 < r i) :
    (hierarchicalMatrix Γ (fun i ↦ Fin (r i))).rank =
      ∑ F ∈ Γ.augFacesFinset, ∏ f ∈ F, (r f - 1) := by
  have : ∀ i, Nonempty (Fin (r i)) := fun i ↦ Fin.pos_iff_nonempty.mp (hr i)
  simpa only [Fintype.card_fin] using rank_hierarchicalMatrix Γ (fun i ↦ Fin (r i))
/-- **Embedded submanifold theorem for hierarchical log-linear models.** -/
theorem isEmbeddedSubmanifold_hierarchicalModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, (∀ v, Ω v) → ℝ) ⊤ ((hierarchicalMatrix Γ Ω).rank - 1)
      (hierarchicalModel Γ Ω) := by
  have : Nonempty (∀ v, Ω v) := Classical.nonempty_pi.mpr ‹_›
  rw [hierarchicalModel_eq_logLinearModel]
  exact isEmbeddedSubmanifold_logLinearModel (one_mem_realRowSpan_hierarchicalMatrix Γ Ω)
/-- Embedded submanifold theorem for `hierarchicalModel Γ Ω` with explicit face-sum dimension. -/
theorem isEmbeddedSubmanifold_hierarchicalModel_eq_sum (Γ : AbstractSimplicialComplex ι)
    (Ω : ι → Type*) [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)] :
    Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, (∀ v, Ω v) → ℝ) ⊤
      ((∑ F ∈ Γ.augFacesFinset, ∏ f ∈ F, (Fintype.card (Ω f) - 1)) - 1)
      (hierarchicalModel Γ Ω) := by
  rw [← rank_hierarchicalMatrix]
  exact isEmbeddedSubmanifold_hierarchicalModel Γ Ω
/-- At every `p ∈ hierarchicalModel Γ Ω`, the intrinsic tangent subspace has dimension
`(hierarchicalMatrix Γ Ω).rank - 1`. -/
theorem finrank_tangent_hierarchicalModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [Fintype (∀ v, Ω v)]
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ) (hierarchicalModel Γ Ω) p) =
      (hierarchicalMatrix Γ Ω).rank - 1 := by
  have : Nonempty (∀ v, Ω v) := Classical.nonempty_pi.mpr ‹_›
  rw [hierarchicalModel_eq_logLinearModel] at hp ⊢
  exact finrank_tangent_logLinearModel (one_mem_realRowSpan_hierarchicalMatrix Γ Ω) hp
/-- **Degrees-of-freedom (tangent codimension) formula for hierarchical log-linear models.** -/
theorem codim_tangent_hierarchicalModel (Γ : AbstractSimplicialComplex ι) (Ω : ι → Type*)
    [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)] [iF : Fintype (∀ v, Ω v)]
    {p : (∀ v, Ω v) → ℝ} (hp : p ∈ hierarchicalModel Γ Ω) :
    Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ)
          (probSimplexInterior (∀ v, Ω v)) p) -
      Module.finrank ℝ
        (Manifold.submanifoldTangentSubspace 𝓘(ℝ, (∀ v, Ω v) → ℝ) (hierarchicalModel Γ Ω) p) =
      (∏ v, Fintype.card (Ω v)) - (hierarchicalMatrix Γ Ω).rank := by
  have : Nonempty (∀ v, Ω v) := Classical.nonempty_pi.mpr ‹_›
  have hcard : @Fintype.card (∀ v, Ω v) iF = ∏ v, Fintype.card (Ω v) := by
    classical
    have hinst : iF = Pi.instFintype := Subsingleton.elim _ _
    rw [hinst]; exact Fintype.card_pi
  rw [hierarchicalModel_eq_logLinearModel] at hp ⊢
  rw [codim_tangent_logLinearModel (one_mem_realRowSpan_hierarchicalMatrix Γ Ω) hp, hcard]

/-! ### Main-effect (`⊥`) and saturated (`⊤`) hierarchical models -/

/-- For the **main-effect model** (`Γ = ⊥`),
`(hierarchicalMatrix ⊥ Ω).rank = 1 + ∑ v, (Fintype.card (Ω v) - 1)`. -/
theorem rank_hierarchicalMatrix_bot (Ω : ι → Type*) [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)]
    [Fintype (∀ v, Ω v)] :
    (hierarchicalMatrix (⊥ : AbstractSimplicialComplex ι) Ω).rank =
      1 + ∑ v : ι, (Fintype.card (Ω v) - 1) := by classical
  rw [rank_hierarchicalMatrix]
  have hsplit : (⊥ : AbstractSimplicialComplex ι).augFacesFinset =
      insert (∅ : Finset ι) (Finset.univ.image fun v : ι ↦ ({v} : Finset ι)) := by
    ext F
    rw [AbstractSimplicialComplex.mem_augFacesFinset_bot_iff, Finset.mem_insert, Finset.mem_image]
    rcases F.eq_empty_or_nonempty with rfl | hne
    · simp
    · simp only [hne.ne_empty, false_or]
      refine ⟨fun hle ↦ ?_, fun ⟨v, _, hv⟩ ↦ by simp [← hv]⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp (le_antisymm hle (Finset.card_pos.mpr hne))
      exact ⟨v, Finset.mem_univ v, rfl⟩
  have hnot_mem : (∅ : Finset ι) ∉ Finset.univ.image (fun v : ι ↦ ({v} : Finset ι)) := by simp
  rw [hsplit, Finset.sum_insert hnot_mem, Finset.prod_empty,
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.singleton_injective h)]
  simp
/-- For the **saturated model** (`Γ = ⊤`),
`(hierarchicalMatrix ⊤ Ω).rank = ∏ v, Fintype.card (Ω v)`. -/
theorem rank_hierarchicalMatrix_top (Ω : ι → Type*) [∀ v, Fintype (Ω v)] [∀ v, Nonempty (Ω v)]
    [Fintype (∀ v, Ω v)] :
    (hierarchicalMatrix (⊤ : AbstractSimplicialComplex ι) Ω).rank =
      ∏ v : ι, Fintype.card (Ω v) := by classical
  rw [rank_hierarchicalMatrix, AbstractSimplicialComplex.augFacesFinset_top]
  have hprod := Finset.prod_add (fun v : ι ↦ Fintype.card (Ω v) - 1) (fun _ : ι ↦ 1)
    (Finset.univ : Finset ι)
  have lhs_eq : (∏ v ∈ (Finset.univ : Finset ι), ((Fintype.card (Ω v) - 1) + 1)) =
      ∏ v : ι, Fintype.card (Ω v) :=
    Finset.prod_congr rfl fun v _ ↦ Nat.sub_add_cancel Fintype.card_pos
  rw [lhs_eq, Finset.powerset_univ] at hprod
  rw [hprod]
  exact Finset.sum_congr rfl fun F _ ↦ by simp
/-- The **saturated model** (`Γ = ⊤`) coincides with `probSimplexInterior (∀ v, Ω v)`. -/
theorem hierarchicalModel_top_eq_probSimplexInterior (Ω : ι → Type*) [∀ v, Fintype (Ω v)]
    [∀ v, Nonempty (Ω v)] :
    hierarchicalModel (⊤ : AbstractSimplicialComplex ι) Ω =
      probSimplexInterior (∀ v, Ω v) := by classical
  rw [hierarchicalModel_eq_logLinearModel]
  have htop : (hierarchicalMatrix (⊤ : AbstractSimplicialComplex ι) Ω).realRowSpan = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Matrix.finrank_realRowSpan, rank_hierarchicalMatrix_top, Module.finrank_pi,
      Fintype.card_pi]
  ext p; simp [mem_logLinearModel_iff, htop]
end RankAndSubmanifold

end Papers.arxiv_2211_03765

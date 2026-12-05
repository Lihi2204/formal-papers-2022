module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Manuel Klar, Christian Vollmann, Volker Schulz, "nlfem: A flexible 2d FEM Code for Nonlocal
Convection--Diffusion and Mechanics", arXiv:2207.03921 (v1), https://arxiv.org/abs/2207.03921.
Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2207_03921.NonlocalOperator
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic

/-!
# Polyhedral Mesh Subdivision, Local Stiffness Assembly, and Triangle Vertex Counts

Lean 4 formalization of the finite element mesh subdivision, domain-splitting predicate, local
stiffness matrix assembly, four-term local stiffness factorization, support-vanishing sparsity,
2D intersecting triangle vertex and basis-pair counts, and a concrete two-triangle subdivision
witness from Sections 2.2–2.3 and Section 2.4 (Assumption 3) of Manuel Klar, Christian Vollmann,
and Volker Schulz, *`nlfem`: A flexible 2d FEM Code for Nonlocal Convection--Diffusion and
Mechanics* (`arXiv:2207.03921v1`).

## Main declarations

- **Polyhedral subdivision & domain split**:
  - `Papers.«arxiv-2207.03921».PolyhedralSubdivision`,
    `Papers.«arxiv-2207.03921».PolyhedralSubdivision.baseDomain`,
    `Papers.«arxiv-2207.03921».PolyhedralSubdivision.IsDomainSplit`,
    `Papers.«arxiv-2207.03921».PolyhedralSubdivision.Intersecting`,
    `Papers.«arxiv-2207.03921».PolyhedralSubdivision.DisjointPair`,
    `Papers.«arxiv-2207.03921».PolyhedralSubdivision.IsFullyInteracting`,
    `Papers.«arxiv-2207.03921».localStiffness`,
    `Papers.«arxiv-2207.03921».integral_baseDomain_eq_sum_localStiffness`,
    `Papers.«arxiv-2207.03921».weakBilinearForm_eq_sum_localStiffness`,
    `Papers.«arxiv-2207.03921».approxBilinearForm_eq_sum_localStiffness`.
- **Ansatz spaces & degrees of freedom**:
  - `Papers.«arxiv-2207.03921».cgDofCount`, `Papers.«arxiv-2207.03921».dgDofCount`,
    `Papers.«arxiv-2207.03921».ansatzSubspace`,
    `Papers.«arxiv-2207.03921».constrainedAnsatzSubspace`,
    `Papers.«arxiv-2207.03921».constrainedAnsatzSubspace_le_ansatzSubspace`,
    `Papers.«arxiv-2207.03921».finrank_ansatzSubspace_le`,
    `Papers.«arxiv-2207.03921».finrank_constrainedAnsatzSubspace_le`.
- **Four-term local stiffness factorization & support sparsity**:
  - `Papers.«arxiv-2207.03921».localTerm1`–`Papers.«arxiv-2207.03921».localTerm4`,
    `Papers.«arxiv-2207.03921».localStiffness_eq_four_terms`,
    `Papers.«arxiv-2207.03921».localTerm1_eq_zero_of_vanish_left`,
    `Papers.«arxiv-2207.03921».localTerm1_eq_zero_of_vanish_right`,
    `Papers.«arxiv-2207.03921».localTerm2_eq_zero_of_vanish_left`,
    `Papers.«arxiv-2207.03921».localTerm2_eq_zero_of_vanish_right`,
    `Papers.«arxiv-2207.03921».localTerm3_eq_zero_of_vanish_left`,
    `Papers.«arxiv-2207.03921».localTerm3_eq_zero_of_vanish_right`,
    `Papers.«arxiv-2207.03921».localTerm4_eq_zero_of_vanish_left`,
    `Papers.«arxiv-2207.03921».localTerm4_eq_zero_of_vanish_right`,
    `Papers.«arxiv-2207.03921».localStiffness_add_swap_eq_symmetrified`.
- **2D intersecting triangle vertex & basis-pair counts**:
  - `Papers.«arxiv-2207.03921».card_union_of_triangles_vertex_touching`,
    `Papers.«arxiv-2207.03921».card_union_of_triangles_edge_touching`,
    `Papers.«arxiv-2207.03921».card_union_of_triangles_identical`.
- **Concrete two-triangle subdivision witness**:
  - `Papers.«arxiv-2207.03921».unitSquareTwoTriangles`,
    `Papers.«arxiv-2207.03921».unitSquareTwoTriangles_baseDomain`,
    `Papers.«arxiv-2207.03921».unitSquareTwoTriangles_isDomainSplit`,
    `Papers.«arxiv-2207.03921».unitSquareTwoTriangles_isFullyInteracting`.

## Source correspondence

Formalizes Sections 2.2–2.3 and Assumption 3 of Klar, Vollmann, and Schulz (`arXiv:2207.03921v1`):
- Section 2.2 (`\label{subsec:finiteDimensionalApproximation}`), Assumption 2, eqs. (7)–(9),
  (11), (13) (`\label{eq:biFormOverElements}`, `\label{def:localStiffness}`):
  `PolyhedralSubdivision`, `IsDomainSplit`, `cgDofCount`, `dgDofCount`, `ansatzSubspace`,
  `constrainedAnsatzSubspace`, `localStiffness`, `integral_baseDomain_eq_sum_localStiffness`,
  `weakBilinearForm_eq_sum_localStiffness`, `approxBilinearForm_eq_sum_localStiffness`.
- Section 2.3 (`\label{subsec:populationStiffnessMatrix}`):
  - Intersecting and disjoint element pairs: `Intersecting`, `DisjointPair`.
  - Section 2.3.1, eq. (14) (`\label{eq:case-one-factoredOut}`):
    `localTerm1`–`localTerm4`, `localStiffness_eq_four_terms`, support-vanishing lemmas,
    and `localStiffness_add_swap_eq_symmetrified`.
  - Section 2.3.2: `card_union_of_triangles_vertex_touching`,
    `card_union_of_triangles_edge_touching`, `card_union_of_triangles_identical`.
- Section 2.4, Assumption 3 (`\label{assump:fullyInteract}`):
  `PolyhedralSubdivision.IsFullyInteracting`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2207_03921

open MeasureTheory Set
open scoped BigOperators Matrix

/-! ### 1. Polyhedral Subdivision, Domain Split, and Ansatz Spaces -/

/-- A finite subdivision of a domain in `ℝ^d` into `K` measurable elements that are pairwise
almost-everywhere disjoint with respect to Lebesgue measure. -/
@[ext]
structure PolyhedralSubdivision (d K : ℕ) where
  /-- The `k`-th finite element `E_k ⊂ ℝ^d`. -/
  elem : Fin K → Set (EuclideanSpace ℝ (Fin d))
  /-- Each element `E_k` is Lebesgue measurable. -/
  measurableSet_elem : ∀ k, MeasurableSet (elem k)
  /-- Distinct elements overlap only on a set of Lebesgue measure zero. -/
  aeDisjoint_elem : Pairwise (fun k l ↦ AEDisjoint volume (elem k) (elem l))

namespace PolyhedralSubdivision

variable {d K : ℕ}

/-- The base domain covered by a polyhedral subdivision, defined as the union of its elements. -/
def baseDomain (T : PolyhedralSubdivision d K) : Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ k, T.elem k

theorem baseDomain_def (T : PolyhedralSubdivision d K) : T.baseDomain = ⋃ k, T.elem k := rfl

@[simp, grind =]
theorem mem_baseDomain_iff (T : PolyhedralSubdivision d K) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ T.baseDomain ↔ ∃ k, x ∈ T.elem k := by
  simp [baseDomain]

theorem subset_baseDomain (T : PolyhedralSubdivision d K) (k : Fin K) :
    T.elem k ⊆ T.baseDomain := subset_iUnion T.elem k

theorem measurableSet_baseDomain (T : PolyhedralSubdivision d K) :
    MeasurableSet T.baseDomain := MeasurableSet.iUnion T.measurableSet_elem

/-- A subdivision `T` splits into interior elements `k < K_Ω` covering `Ω` and boundary elements
`K_Ω ≤ k` covering `Ω_D` in closure. -/
def IsDomainSplit (T : PolyhedralSubdivision d K) (K_Ω : ℕ)
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  closure Ω = ⋃ k : {k : Fin K // k.val < K_Ω}, closure (T.elem k.1) ∧
    closure Ω_D = ⋃ k : {k : Fin K // K_Ω ≤ k.val}, closure (T.elem k.1)

theorem isDomainSplit_def (T : PolyhedralSubdivision d K) (K_Ω : ℕ)
    (Ω Ω_D : Set (EuclideanSpace ℝ (Fin d))) :
    T.IsDomainSplit K_Ω Ω Ω_D ↔
      closure Ω = ⋃ k : {k : Fin K // k.val < K_Ω}, closure (T.elem k.1) ∧
        closure Ω_D = ⋃ k : {k : Fin K // K_Ω ≤ k.val}, closure (T.elem k.1) := Iff.rfl

/-- Two elements `E_k` and `E_l` of `T` are intersecting if their closures have nonempty
intersection. -/
def Intersecting (T : PolyhedralSubdivision d K) (k l : Fin K) : Prop :=
  (closure (T.elem k) ∩ closure (T.elem l)).Nonempty

theorem intersecting_def (T : PolyhedralSubdivision d K) (k l : Fin K) :
    T.Intersecting k l ↔ (closure (T.elem k) ∩ closure (T.elem l)).Nonempty := Iff.rfl

/-- Two elements `E_k` and `E_l` of `T` are disjoint (non-intersecting) if their closures are
disjoint. -/
def DisjointPair (T : PolyhedralSubdivision d K) (k l : Fin K) : Prop :=
  ¬ T.Intersecting k l

theorem disjointPair_def (T : PolyhedralSubdivision d K) (k l : Fin K) :
    T.DisjointPair k l ↔ ¬ T.Intersecting k l := Iff.rfl

@[simp, grind =]
theorem disjointPair_iff (T : PolyhedralSubdivision d K) (k l : Fin K) :
    T.DisjointPair k l ↔ Disjoint (closure (T.elem k)) (closure (T.elem l)) := by
  simp [DisjointPair, Intersecting, Set.disjoint_iff_inter_eq_empty, Set.not_nonempty_iff_eq_empty]

/-- The intersecting relation on elements of a subdivision is symmetric. -/
theorem intersecting_symm (T : PolyhedralSubdivision d K) {k l : Fin K}
    (h : T.Intersecting k l) : T.Intersecting l k := by
  simpa [Intersecting, Set.inter_comm] using h

/-- Every nonempty element of a subdivision intersects itself. -/
theorem intersecting_refl (T : PolyhedralSubdivision d K) {k : Fin K}
    (hk : (T.elem k).Nonempty) : T.Intersecting k k := by
  obtain ⟨x, hx⟩ := hk
  exact ⟨x, subset_closure hx, subset_closure hx⟩

/-- The disjoint-pair relation on elements of a subdivision is symmetric. -/
theorem disjointPair_symm (T : PolyhedralSubdivision d K) {k l : Fin K}
    (h : T.DisjointPair k l) : T.DisjointPair l k := fun hlk ↦ h (T.intersecting_symm hlk)

/-- Assumption 3 (`\label{assump:fullyInteract}`): every intersecting pair of elements `(k, l)`
satisfies `E_l ⊆ B x` for all `x ∈ E_k`. -/
def IsFullyInteracting (T : PolyhedralSubdivision d K)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∀ k l, T.Intersecting k l → ∀ x ∈ T.elem k, T.elem l ⊆ B x

theorem isFullyInteracting_def (T : PolyhedralSubdivision d K)
    (B : EuclideanSpace ℝ (Fin d) → Set (EuclideanSpace ℝ (Fin d))) :
    T.IsFullyInteracting B ↔
      ∀ k l, T.Intersecting k l → ∀ x ∈ T.elem k, T.elem l ⊆ B x := Iff.rfl

end PolyhedralSubdivision

/-- The local stiffness contribution of an element pair `(E_k, E_l)` for a scalar integrand
`F : ℝ^d → ℝ^d → ℝ`. -/
noncomputable def localStiffness {d K : ℕ} (T : PolyhedralSubdivision d K)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (k l : Fin K) : ℝ :=
  ∫ x in T.elem k, ∫ y in T.elem l, F x y

theorem localStiffness_def {d K : ℕ} (T : PolyhedralSubdivision d K)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) (k l : Fin K) :
    localStiffness T F k l = ∫ x in T.elem k, ∫ y in T.elem l, F x y := rfl

/-- The double integral over `baseDomain × baseDomain` decomposes as the double sum of local
stiffness contributions over all pairs of elements `(k, l)`. -/
theorem integral_baseDomain_eq_sum_localStiffness {d K : ℕ} (T : PolyhedralSubdivision d K)
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF : IntegrableOn (Function.uncurry F) (T.baseDomain ×ˢ T.baseDomain) volume) :
    ∫ x in T.baseDomain, ∫ y in T.baseDomain, F x y =
      ∑ k : Fin K, ∑ l : Fin K, localStiffness T F k l := by
  have hprod : Integrable (Function.uncurry F)
      ((volume.restrict T.baseDomain).prod (volume.restrict T.baseDomain)) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have houter_int : Integrable (fun x ↦ ∫ y in T.baseDomain, F x y)
      (volume.restrict T.baseDomain) := hprod.integral_prod_left
  have houter :
      ∫ x in T.baseDomain, ∫ y in T.baseDomain, F x y =
        ∑ k : Fin K, ∫ x in T.elem k, ∫ y in T.baseDomain, F x y := by
    have houter_int' : Integrable (fun x ↦ ∫ y in T.baseDomain, F x y)
        (volume.restrict (⋃ k, T.elem k)) := by rwa [← PolyhedralSubdivision.baseDomain_def]
    have hsum := integral_iUnion_ae (fun k ↦ (T.measurableSet_elem k).nullMeasurableSet)
      T.aeDisjoint_elem houter_int'
    rw [PolyhedralSubdivision.baseDomain_def]
    exact hsum.trans (tsum_fintype _)
  rw [houter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hprod_k : Integrable (Function.uncurry F)
      ((volume.restrict (T.elem k)).prod (volume.restrict T.baseDomain)) :=
    hprod.mono_measure (Measure.prod_mono (Measure.restrict_mono (T.subset_baseDomain k) le_rfl)
      le_rfl)
  have hinner_eq :
      ∫ x in T.elem k, ∫ y in T.baseDomain, F x y =
        ∫ x in T.elem k, ∑ l : Fin K, ∫ y in T.elem l, F x y := by
    refine integral_congr_ae ?_
    filter_upwards [hprod_k.prod_right_ae] with x hx
    have hx' : IntegrableOn (fun y ↦ F x y) (⋃ l, T.elem l) volume := by
      rwa [← PolyhedralSubdivision.baseDomain_def]
    rw [PolyhedralSubdivision.baseDomain_def,
      integral_iUnion_ae (fun l ↦ (T.measurableSet_elem l).nullMeasurableSet)
        T.aeDisjoint_elem hx',
      tsum_fintype]
  rw [hinner_eq, integral_finsetSum]
  · rfl
  · intro l _
    exact (hprod_k.mono_measure (Measure.prod_mono le_rfl
      (Measure.restrict_mono (T.subset_baseDomain l) le_rfl))).integral_prod_left

/-- Element-pair sum decomposition of the exact weak bilinear form `weakBilinearForm` over a
polyhedral subdivision `T`. -/
theorem weakBilinearForm_eq_sum_localStiffness {d n K : ℕ} (T : PolyhedralSubdivision d K)
    (C : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hF : IntegrableOn (Function.uncurry (nonlocalIntegrand C u v))
      (T.baseDomain ×ˢ T.baseDomain) volume) :
    weakBilinearForm T.baseDomain C u v =
      ∑ k : Fin K, ∑ l : Fin K, localStiffness T (nonlocalIntegrand C u v) k l :=
  integral_baseDomain_eq_sum_localStiffness T hF

/-- Element-pair sum decomposition of the approximate bilinear form `approxBilinearForm` over a
polyhedral subdivision `T`. -/
theorem approxBilinearForm_eq_sum_localStiffness {d n K : ℕ} (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (u v : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (hF : IntegrableOn (Function.uncurry fun x y ↦ ind x y * nonlocalIntegrand Ψ u v x y)
      (T.baseDomain ×ˢ T.baseDomain) volume) :
    approxBilinearForm T.baseDomain ind Ψ u v =
      ∑ k : Fin K, ∑ l : Fin K,
        localStiffness T (fun x y ↦ ind x y * nonlocalIntegrand Ψ u v x y) k l :=
  integral_baseDomain_eq_sum_localStiffness T hF

/-- Number of degrees of freedom `n * M` for continuous piecewise-linear Galerkin ansatz
functions with `n` vector components and `M` mesh nodes. -/
def cgDofCount (n M : ℕ) : ℕ := n * M

theorem cgDofCount_def (n M : ℕ) : cgDofCount n M = n * M := rfl

/-- Number of degrees of freedom `n * (d + 1) * K` for discontinuous piecewise-linear Galerkin
ansatz functions with `n` vector components in dimension `d` on `K` simplicial elements. -/
def dgDofCount (n d K : ℕ) : ℕ := n * (d + 1) * K

theorem dgDofCount_def (n d K : ℕ) : dgDofCount n d K = n * (d + 1) * K := rfl

/-- The finite-dimensional ansatz subspace spanned by basis functions `φ : Fin J → ℝ^d → ℝ^n`. -/
def ansatzSubspace {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :=
  Submodule.span ℝ (Set.range φ)

theorem ansatzSubspace_def {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    ansatzSubspace φ = Submodule.span ℝ (Set.range φ) := rfl

/-- The constrained ansatz subspace spanned by the first `J_Ω` basis functions (those with index
`j.val < J_Ω`). -/
def constrainedAnsatzSubspace {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (J_Ω : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :=
  Submodule.span ℝ (φ '' {j : Fin J | j.val < J_Ω})

theorem constrainedAnsatzSubspace_def {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (J_Ω : ℕ) :
    constrainedAnsatzSubspace φ J_Ω = Submodule.span ℝ (φ '' {j : Fin J | j.val < J_Ω}) := rfl

/-- The constrained ansatz subspace is contained in the full ansatz subspace. -/
theorem constrainedAnsatzSubspace_le_ansatzSubspace {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (J_Ω : ℕ) :
    constrainedAnsatzSubspace φ J_Ω ≤ ansatzSubspace φ :=
  Submodule.span_mono (Set.image_subset_range _ _)

/-- The dimension of the ansatz subspace is at most the number of basis functions `J`. -/
theorem finrank_ansatzSubspace_le {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) :
    Module.finrank ℝ (ansatzSubspace φ) ≤ J := by
  classical
  have hfinset : Set.range φ = ↑(Finset.univ.image φ) := by ext f; simp
  rw [ansatzSubspace_def, hfinset]
  exact (finrank_span_finset_le_card (R := ℝ) (Finset.univ.image φ)).trans
    (Finset.card_image_le.trans (by simp))

/-- The dimension of the constrained ansatz subspace is at most `min J_Ω J`. -/
theorem finrank_constrainedAnsatzSubspace_le {d n J : ℕ}
    (φ : Fin J → EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (J_Ω : ℕ) :
    Module.finrank ℝ (constrainedAnsatzSubspace φ J_Ω) ≤ min J_Ω J := by
  classical
  have hfinset : (φ '' {j : Fin J | j.val < J_Ω}) =
      ↑((Finset.univ.filter (fun j : Fin J ↦ j.val < J_Ω)).image φ) := by ext f; simp
  have hcard_filter : (Finset.univ.filter (fun j : Fin J ↦ j.val < J_Ω)).card = min J_Ω J := by
    have himg : (Finset.univ.filter (fun j : Fin J ↦ j.val < J_Ω)).image Fin.val =
        Finset.range (min J_Ω J) := by
      ext m
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range, lt_min_iff]
      constructor
      · rintro ⟨j, hj, rfl⟩
        exact ⟨hj, j.isLt⟩
      · rintro ⟨hm1, hm2⟩
        exact ⟨⟨m, hm2⟩, hm1, rfl⟩
    rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Finset.card_range]
  rw [constrainedAnsatzSubspace_def, hfinset]
  exact (finrank_span_finset_le_card (R := ℝ)
    ((Finset.univ.filter (fun j : Fin J ↦ j.val < J_Ω)).image φ)).trans
    (Finset.card_image_le.trans (le_of_eq hcard_filter))

/-! ### 2. Four-Term Local Stiffness Factorization and Support Sparsity -/

section FourTermFactorization

variable {d n K : ℕ}

/-- First (local) summand `A^1_{k,l}(φ_j, φ_i)` of the four-term local stiffness factorization. -/
noncomputable def localTerm1 (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) : ℝ :=
  ∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i x ⬝ᵥ (Ψ x y *ᵥ φ_j x))

theorem localTerm1_def (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) :
    localTerm1 T ind Ψ φ_j φ_i k l =
      ∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i x ⬝ᵥ (Ψ x y *ᵥ φ_j x)) := rfl

/-- Second (nonlocal, with leading minus sign) summand `A^2_{k,l}(φ_j, φ_i)` of the four-term
local stiffness factorization. -/
noncomputable def localTerm2 (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) : ℝ :=
  -(∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i x ⬝ᵥ (Ψ y x *ᵥ φ_j y)))

theorem localTerm2_def (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) :
    localTerm2 T ind Ψ φ_j φ_i k l =
      -(∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i x ⬝ᵥ (Ψ y x *ᵥ φ_j y))) := rfl

/-- Third (local-prime) summand `A^3_{k,l}(φ_j, φ_i)` of the four-term local stiffness
factorization. -/
noncomputable def localTerm3 (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) : ℝ :=
  ∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i y ⬝ᵥ (Ψ y x *ᵥ φ_j y))

theorem localTerm3_def (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) :
    localTerm3 T ind Ψ φ_j φ_i k l =
      ∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i y ⬝ᵥ (Ψ y x *ᵥ φ_j y)) := rfl

/-- Fourth (nonlocal-prime, with leading minus sign) summand `A^4_{k,l}(φ_j, φ_i)` of the
four-term local stiffness factorization. -/
noncomputable def localTerm4 (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) : ℝ :=
  -(∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i y ⬝ᵥ (Ψ x y *ᵥ φ_j x)))

theorem localTerm4_def (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K) :
    localTerm4 T ind Ψ φ_j φ_i k l =
      -(∫ x in T.elem k, ∫ y in T.elem l, ind x y * (φ_i y ⬝ᵥ (Ψ x y *ᵥ φ_j x))) := rfl

private theorem dotProduct_sub_mulVec_sub (a b c d_vec : Fin n → ℝ) :
    (a - b) ⬝ᵥ (c - d_vec) = a ⬝ᵥ c - a ⬝ᵥ d_vec + b ⬝ᵥ d_vec - b ⬝ᵥ c := by
  simp only [sub_dotProduct, dotProduct_sub]
  ring

private theorem integral_prod_add_of_integrableOn {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {s : Set α} {t : Set β} {f g : α → β → ℝ}
    (hf : IntegrableOn (Function.uncurry f) (s ×ˢ t) (μ.prod ν))
    (hg : IntegrableOn (Function.uncurry g) (s ×ˢ t) (μ.prod ν)) :
    (∫ x in s, ∫ y in t, (f x y + g x y) ∂ν ∂μ) =
      (∫ x in s, ∫ y in t, f x y ∂ν ∂μ) + (∫ x in s, ∫ y in t, g x y ∂ν ∂μ) := by
  have hf' : Integrable (Function.uncurry f) ((μ.restrict s).prod (ν.restrict t)) := by
    rwa [Measure.prod_restrict]
  have hg' : Integrable (Function.uncurry g) ((μ.restrict s).prod (ν.restrict t)) := by
    rwa [Measure.prod_restrict]
  have h1 : (fun x ↦ ∫ y in t, (f x y + g x y) ∂ν) =ᵐ[μ.restrict s]
      (fun x ↦ (∫ y in t, f x y ∂ν) + ∫ y in t, g x y ∂ν) := by
    filter_upwards [hf'.prod_right_ae, hg'.prod_right_ae] with x hfx hgx
    exact integral_add hfx hgx
  change ∫ x in s, ∫ y in t, (f x y + g x y) ∂ν ∂μ =
      (∫ x in s, ∫ y in t, f x y ∂ν ∂μ) + ∫ x in s, ∫ y in t, g x y ∂ν ∂μ
  rw [integral_congr_ae h1]
  exact integral_add hf'.integral_prod_left hg'.integral_prod_left

/-- Four-term factorization of the local stiffness integral `A^#_{k,l}(φ_j, φ_i)` into
`A^1_{k,l} + A^2_{k,l} + A^3_{k,l} + A^4_{k,l}` when each of the four summands is integrable
on `E_k × E_l`. -/
theorem localStiffness_eq_four_terms (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h1 : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * (φ_i x ⬝ᵥ (Ψ x y *ᵥ φ_j x))) (T.elem k ×ˢ T.elem l) volume)
    (h2 : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * (φ_i x ⬝ᵥ (Ψ y x *ᵥ φ_j y))) (T.elem k ×ˢ T.elem l) volume)
    (h3 : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * (φ_i y ⬝ᵥ (Ψ y x *ᵥ φ_j y))) (T.elem k ×ˢ T.elem l) volume)
    (h4 : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * (φ_i y ⬝ᵥ (Ψ x y *ᵥ φ_j x))) (T.elem k ×ˢ T.elem l) volume) :
    localStiffness T
        (fun x y ↦ ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y))) k l =
      localTerm1 T ind Ψ φ_j φ_i k l + localTerm2 T ind Ψ φ_j φ_i k l +
        localTerm3 T ind Ψ φ_j φ_i k l + localTerm4 T ind Ψ φ_j φ_i k l := by
  let f1 := fun x y ↦ ind x y * (φ_i x ⬝ᵥ (Ψ x y *ᵥ φ_j x))
  let f2 := fun x y ↦ -(ind x y * (φ_i x ⬝ᵥ (Ψ y x *ᵥ φ_j y)))
  let f3 := fun x y ↦ ind x y * (φ_i y ⬝ᵥ (Ψ y x *ᵥ φ_j y))
  let f4 := fun x y ↦ -(ind x y * (φ_i y ⬝ᵥ (Ψ x y *ᵥ φ_j x)))
  have h1' : IntegrableOn (Function.uncurry f1) (T.elem k ×ˢ T.elem l) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have h2n : IntegrableOn (Function.uncurry f2) (T.elem k ×ˢ T.elem l) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h2.neg
  have h3' : IntegrableOn (Function.uncurry f3) (T.elem k ×ˢ T.elem l) (volume.prod volume) := by
    rwa [← Measure.volume_eq_prod]
  have h4n : IntegrableOn (Function.uncurry f4) (T.elem k ×ˢ T.elem l) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]; exact h4.neg
  have heq : ∀ x y, ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y)) =
      ((f1 x y + f2 x y) + f3 x y) + f4 x y := by
    intro x y; rw [dotProduct_sub_mulVec_sub]; dsimp only [f1, f2, f3, f4]; ring
  rw [localStiffness_def]
  simp_rw [heq]
  rw [integral_prod_add_of_integrableOn ((h1'.add h2n).add h3') h4n,
    integral_prod_add_of_integrableOn (h1'.add h2n) h3',
    integral_prod_add_of_integrableOn h1' h2n]
  simp only [f1, f2, f3, f4, integral_neg, localTerm1_def, localTerm2_def, localTerm3_def,
    localTerm4_def]

private theorem setIntegral2_eq_zero_of_left {s t : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x ∈ s, ∀ y, f x y = 0) :
    ∫ x in s, ∫ y in t, f x y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
  simp [hf x hx]

private theorem setIntegral2_eq_zero_of_right {s t : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ∀ x, ∀ y ∈ t, f x y = 0) :
    ∫ x in s, ∫ y in t, f x y = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ ?_
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  exact hf x y hy

/-- `localTerm1` vanishes when `φ_j` vanishes on `E_k`. -/
theorem localTerm1_eq_zero_of_vanish_left (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ x ∈ T.elem k, φ_j x = 0) :
    localTerm1 T ind Ψ φ_j φ_i k l = 0 :=
  setIntegral2_eq_zero_of_left fun x hx _ ↦ by simp [h x hx]

/-- `localTerm1` vanishes when `φ_i` vanishes on `E_k`. -/
theorem localTerm1_eq_zero_of_vanish_right (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ x ∈ T.elem k, φ_i x = 0) :
    localTerm1 T ind Ψ φ_j φ_i k l = 0 :=
  setIntegral2_eq_zero_of_left fun x hx _ ↦ by simp [h x hx]

/-- `localTerm2` vanishes when `φ_j` vanishes on `E_l`. -/
theorem localTerm2_eq_zero_of_vanish_left (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ y ∈ T.elem l, φ_j y = 0) :
    localTerm2 T ind Ψ φ_j φ_i k l = 0 := by
  rw [localTerm2_def, neg_eq_zero]
  exact setIntegral2_eq_zero_of_right fun _ y hy ↦ by simp [h y hy]

/-- `localTerm2` vanishes when `φ_i` vanishes on `E_k`. -/
theorem localTerm2_eq_zero_of_vanish_right (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ x ∈ T.elem k, φ_i x = 0) :
    localTerm2 T ind Ψ φ_j φ_i k l = 0 := by
  rw [localTerm2_def, neg_eq_zero]
  exact setIntegral2_eq_zero_of_left fun x hx _ ↦ by simp [h x hx]

/-- `localTerm3` vanishes when `φ_j` vanishes on `E_l`. -/
theorem localTerm3_eq_zero_of_vanish_left (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ y ∈ T.elem l, φ_j y = 0) :
    localTerm3 T ind Ψ φ_j φ_i k l = 0 :=
  setIntegral2_eq_zero_of_right fun _ y hy ↦ by simp [h y hy]

/-- `localTerm3` vanishes when `φ_i` vanishes on `E_l`. -/
theorem localTerm3_eq_zero_of_vanish_right (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ y ∈ T.elem l, φ_i y = 0) :
    localTerm3 T ind Ψ φ_j φ_i k l = 0 :=
  setIntegral2_eq_zero_of_right fun _ y hy ↦ by simp [h y hy]

/-- `localTerm4` vanishes when `φ_j` vanishes on `E_k`. -/
theorem localTerm4_eq_zero_of_vanish_left (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ x ∈ T.elem k, φ_j x = 0) :
    localTerm4 T ind Ψ φ_j φ_i k l = 0 := by
  rw [localTerm4_def, neg_eq_zero]
  exact setIntegral2_eq_zero_of_left fun x hx _ ↦ by simp [h x hx]

/-- `localTerm4` vanishes when `φ_i` vanishes on `E_l`. -/
theorem localTerm4_eq_zero_of_vanish_right (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (h : ∀ y ∈ T.elem l, φ_i y = 0) :
    localTerm4 T ind Ψ φ_j φ_i k l = 0 := by
  rw [localTerm4_def, neg_eq_zero]
  exact setIntegral2_eq_zero_of_right fun _ y hy ↦ by simp [h y hy]

/-- Adding the local stiffness contributions of `(k, l)` and `(l, k)` yields twice the local
stiffness integral on `(k, l)` with the symmetrified indicator `(ind x y + ind y x) / 2`. -/
theorem localStiffness_add_swap_eq_symmetrified (T : PolyhedralSubdivision d K)
    (ind : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Ψ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Matrix (Fin n) (Fin n) ℝ)
    (φ_j φ_i : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) (k l : Fin K)
    (hkl : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y)))
      (T.elem k ×ˢ T.elem l) volume)
    (hlk : IntegrableOn (Function.uncurry fun x y ↦
      ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y)))
      (T.elem l ×ˢ T.elem k) volume) :
    localStiffness T
        (fun x y ↦ ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y))) k l +
      localStiffness T
        (fun x y ↦ ind x y * ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y))) l k =
      2 * localStiffness T
        (fun x y ↦ ((ind x y + ind y x) / 2) *
          ((φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y))) k l := by
  let Φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x y ↦ (φ_i x - φ_i y) ⬝ᵥ (Ψ x y *ᵥ φ_j x - Ψ y x *ᵥ φ_j y)
  have hΦ_symm : ∀ x y, Φ y x = Φ x y := fun x y ↦ by
    simp only [Φ]
    rw [← neg_sub (φ_i x) (φ_i y), ← neg_sub (Ψ x y *ᵥ φ_j x) (Ψ y x *ᵥ φ_j y),
      neg_dotProduct, dotProduct_neg, neg_neg]
  have hkl_prod : IntegrableOn (Function.uncurry fun x y ↦ ind x y * Φ x y)
      (T.elem k ×ˢ T.elem l) (volume.prod volume) := by rwa [← Measure.volume_eq_prod]
  have hlk_prod : Integrable (Function.uncurry fun x y ↦ ind x y * Φ x y)
      ((volume.restrict (T.elem l)).prod (volume.restrict (T.elem k))) := by
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
  have hswap : localStiffness T (fun x y ↦ ind x y * Φ x y) l k =
      localStiffness T (fun x y ↦ ind y x * Φ x y) k l := by
    rw [localStiffness_def, localStiffness_def, integral_integral_swap hlk_prod]
    congr 1; funext x; congr 1; funext y; rw [hΦ_symm y x]
  have hswap_int : IntegrableOn (Function.uncurry fun x y ↦ ind y x * Φ x y)
      (T.elem k ×ˢ T.elem l) (volume.prod volume) := by
    have hsw' : Integrable (Function.uncurry fun x y ↦ ind y x * Φ x y)
        ((volume.restrict (T.elem k)).prod (volume.restrict (T.elem l))) :=
      hlk_prod.swap.congr (Filter.Eventually.of_forall fun p ↦ by simp [Function.uncurry, hΦ_symm])
    change Integrable (Function.uncurry fun x y ↦ ind y x * Φ x y)
      ((volume.prod volume).restrict (T.elem k ×ˢ T.elem l))
    rwa [← Measure.prod_restrict]
  rw [hswap, localStiffness_def, localStiffness_def,
    ← integral_prod_add_of_integrableOn hkl_prod hswap_int, localStiffness_def]
  have hconst :
      (∫ x in T.elem k, ∫ y in T.elem l, (ind x y * Φ x y + ind y x * Φ x y)) =
        ∫ x in T.elem k, ∫ y in T.elem l, 2 * (((ind x y + ind y x) / 2) * Φ x y) := by
    congr 1; funext x; congr 1; funext y; ring
  rw [hconst]
  simp_rw [integral_const_mul, Φ]

end FourTermFactorization

/-! ### 3. 2D Intersecting Triangle Vertex and Basis-Pair Counts -/

section TriangleVertexCounts

variable {α : Type*} [DecidableEq α]

/-- Vertex-touching triangles (`|V₁| = 3`, `|V₂| = 3`, `|V₁ ∩ V₂| = 1`) have `5` union vertices
and `25` ordered basis-function pairs. -/
theorem card_union_of_triangles_vertex_touching {V₁ V₂ : Finset α}
    (h1 : V₁.card = 3) (h2 : V₂.card = 3) (hinter : (V₁ ∩ V₂).card = 1) :
    (V₁ ∪ V₂).card = 5 ∧ (V₁ ∪ V₂).card ^ 2 = 25 := by
  have := Finset.card_union_add_card_inter V₁ V₂
  have hc : (V₁ ∪ V₂).card = 5 := by omega
  exact ⟨hc, by rw [hc]; norm_num⟩

/-- Edge-touching triangles (`|V₁| = 3`, `|V₂| = 3`, `|V₁ ∩ V₂| = 2`) have `4` union vertices
and `16` ordered basis-function pairs. -/
theorem card_union_of_triangles_edge_touching {V₁ V₂ : Finset α}
    (h1 : V₁.card = 3) (h2 : V₂.card = 3) (hinter : (V₁ ∩ V₂).card = 2) :
    (V₁ ∪ V₂).card = 4 ∧ (V₁ ∪ V₂).card ^ 2 = 16 := by
  have := Finset.card_union_add_card_inter V₁ V₂
  have hc : (V₁ ∪ V₂).card = 4 := by omega
  exact ⟨hc, by rw [hc]; norm_num⟩

/-- Identical triangles (`|V₁| = 3`, `|V₂| = 3`, `|V₁ ∩ V₂| = 3`) have `3` union vertices
and `9` ordered basis-function pairs. -/
theorem card_union_of_triangles_identical {V₁ V₂ : Finset α}
    (h1 : V₁.card = 3) (h2 : V₂.card = 3) (hinter : (V₁ ∩ V₂).card = 3) :
    (V₁ ∪ V₂).card = 3 ∧ (V₁ ∪ V₂).card ^ 2 = 9 := by
  have := Finset.card_union_add_card_inter V₁ V₂
  have hc : (V₁ ∪ V₂).card = 3 := by omega
  exact ⟨hc, by rw [hc]; norm_num⟩

end TriangleVertexCounts

/-! ### 4. Concrete Non-Vacuity Witness: Two-Triangle Subdivision of the Unit Square -/

private theorem volume_diag_zero :
    volume {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 1} = 0 := by
  let L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x 0 + x 1
      map_add' := fun x y ↦ by simp; ring
      map_smul' := fun r x ↦ by simp; ring }
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hker_ne_top : LinearMap.ker L ≠ ⊤ := by
    intro htop
    have hmem : x₀ ∈ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
    have hval : L x₀ = 0 := hmem
    have : (1 : ℝ) + 0 = 0 := hval
    norm_num at this
  have hsub : {x : EuclideanSpace ℝ (Fin 2) | x 0 + x 1 = 1} =
      (fun v ↦ v + x₀) '' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, L,
      LinearMap.coe_mk, AddHom.coe_mk]
    constructor
    · intro hx
      refine ⟨x - x₀, ?_, sub_add_cancel x x₀⟩
      change (x 0 - 1) + (x 1 - 0) = 0; linarith
    · rintro ⟨v, hv, rfl⟩
      change (v 0 + 1) + (v 1 + 0) = 1; linarith
  have himg_eq : (fun v ↦ v + x₀) '' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) =
      (fun v ↦ v + (-x₀)) ⁻¹' (LinearMap.ker L : Set (EuclideanSpace ℝ (Fin 2))) := by
    ext y
    simp only [Set.mem_image, SetLike.mem_coe, LinearMap.mem_ker, Set.mem_preimage]
    constructor
    · rintro ⟨v, hv, rfl⟩
      simpa using hv
    · intro hy
      exact ⟨y + (-x₀), hy, by simp⟩
  rw [hsub, himg_eq, measure_preimage_add_right,
    Measure.addHaar_submodule volume (LinearMap.ker L) hker_ne_top]

/-- Concrete polyhedral subdivision of the unit square `[0, 1]²` into two right triangles split
along the anti-diagonal `x₀ + x₁ = 1`. -/
def unitSquareTwoTriangles : PolyhedralSubdivision 2 2 where
  elem := ![
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 ∧ x 0 + x 1 ≤ 1},
    {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc 0 1 ∧ x 1 ∈ Set.Icc 0 1 ∧ 1 ≤ x 0 + x 1}]
  measurableSet_elem := by
    intro k
    have h0 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 0).measurable
    have h1 : MeasurableSet {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Icc (0 : ℝ) 1} :=
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 _ 1).measurable
    have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1) :=
      (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)
    fin_cases k
    · exact h0.inter (h1.inter (isClosed_le hsum continuous_const).measurableSet)
    · exact h0.inter (h1.inter (isClosed_le continuous_const hsum).measurableSet)
  aeDisjoint_elem := by
    intro k l hkl
    refine measure_mono_null (fun x hx ↦ ?_) volume_diag_zero
    fin_cases k <;> fin_cases l
    · exact absurd rfl hkl
    · exact le_antisymm hx.1.2.2 hx.2.2.2
    · exact le_antisymm hx.2.2.2 hx.1.2.2
    · exact absurd rfl hkl

/-- The base domain of `unitSquareTwoTriangles` is precisely the unit square `[0, 1]²`. -/
theorem unitSquareTwoTriangles_baseDomain :
    unitSquareTwoTriangles.baseDomain =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1} := by
  ext x
  simp only [PolyhedralSubdivision.mem_baseDomain_iff, unitSquareTwoTriangles, Fin.exists_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ by rcases h with ⟨h0, h1, _⟩ | ⟨h0, h1, _⟩ <;> exact ⟨h0, h1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  rcases le_total (x 0 + x 1) 1 with hle | hge
  · exact Or.inl ⟨h0, h1, hle⟩
  · exact Or.inr ⟨h0, h1, hge⟩

private theorem isClosed_unitSquareTri (k : Fin 2) :
    IsClosed (unitSquareTwoTriangles.elem k) := by
  have h0 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 0)
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 2) | x 1 ∈ Set.Icc (0 : ℝ) 1} :=
    isClosed_Icc.preimage (PiLp.continuous_apply 2 _ 1)
  have hsum : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0 + x 1) :=
    (PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1)
  fin_cases k
  · exact h0.inter (h1.inter (isClosed_le hsum continuous_const))
  · exact h0.inter (h1.inter (isClosed_le continuous_const hsum))

/-- Concrete non-vacuity witness for `PolyhedralSubdivision.IsDomainSplit`: `unitSquareTwoTriangles`
splits into interior triangle `0` covering `{x ∈ [0,1]² | x₀ + x₁ < 1}` and boundary triangle `1`
covering `unitSquareTwoTriangles.elem 1`. -/
theorem unitSquareTwoTriangles_isDomainSplit :
    unitSquareTwoTriangles.IsDomainSplit 1
      {x : EuclideanSpace ℝ (Fin 2) |
        x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ x 0 + x 1 < 1}
      (unitSquareTwoTriangles.elem 1) := by
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 ∈ Set.Icc (0 : ℝ) 1 ∧ x 0 + x 1 < 1}
  change unitSquareTwoTriangles.IsDomainSplit 1 Ω (unitSquareTwoTriangles.elem 1)
  have hcl0 : closure Ω = unitSquareTwoTriangles.elem 0 := by
    refine Subset.antisymm (closure_minimal (fun x hx ↦ ⟨hx.1, hx.2.1, hx.2.2.le⟩)
      (isClosed_unitSquareTri 0)) ?_
    intro x hx
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := min (ε / (2 * (‖x‖ + 1))) (1 / 2)
    have ht_pos : 0 < t := lt_min (by positivity) (by norm_num)
    have ht_lt_one : t < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨(1 - t) • x, ?_, ?_⟩
    · have h1mt_pos : 0 < 1 - t := sub_pos.mpr ht_lt_one
      have h1mt_le : 1 - t ≤ 1 := sub_le_self 1 ht_pos.le
      refine ⟨⟨mul_nonneg h1mt_pos.le hx.1.1,
        (mul_le_mul_of_nonneg_left hx.1.2 h1mt_pos.le).trans (by linarith)⟩,
        ⟨mul_nonneg h1mt_pos.le hx.2.1.1,
        (mul_le_mul_of_nonneg_left hx.2.1.2 h1mt_pos.le).trans (by linarith)⟩, ?_⟩
      change (1 - t) * x 0 + (1 - t) * x 1 < 1
      have hsum : (1 - t) * x 0 + (1 - t) * x 1 = (1 - t) * (x 0 + x 1) := by ring
      rw [hsum]
      exact (mul_le_mul_of_nonneg_left hx.2.2 h1mt_pos.le).trans_lt (by linarith)
    · rw [dist_eq_norm, show x - (1 - t) • x = t • x by module, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      have hpos : 0 < ‖x‖ + 1 := by positivity
      have hfrac : ‖x‖ / (2 * (‖x‖ + 1)) < 1 := by
        rw [div_lt_one (by positivity)]; linarith [norm_nonneg x]
      calc
        t * ‖x‖ ≤ (ε / (2 * (‖x‖ + 1))) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg x)
        _ = ε * (‖x‖ / (2 * (‖x‖ + 1))) := by ring
        _ < ε * 1 := mul_lt_mul_of_pos_left hfrac hε
        _ = ε := mul_one ε
  refine ⟨?_, ?_⟩
  · rw [hcl0]; ext x; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hx ↦ ⟨0, by decide, by rwa [(isClosed_unitSquareTri 0).closure_eq]⟩,
      fun ⟨k, hk, hx⟩ ↦ ?_⟩
    have hk0 : k = 0 := by ext; omega
    subst hk0; rwa [(isClosed_unitSquareTri 0).closure_eq] at hx
  · rw [(isClosed_unitSquareTri 1).closure_eq]; ext x; simp only [Set.mem_iUnion, Subtype.exists]
    refine ⟨fun hx ↦ ⟨1, by decide, by rwa [(isClosed_unitSquareTri 1).closure_eq]⟩,
      fun ⟨k, hk, hx⟩ ↦ ?_⟩
    have hk1 : k = 1 := by ext; omega
    subst hk1; rwa [(isClosed_unitSquareTri 1).closure_eq] at hx

/-- Concrete non-vacuity witness for `PolyhedralSubdivision.IsFullyInteracting` and
`PolyhedralSubdivision.Intersecting`: on `unitSquareTwoTriangles`, the two triangles intersect
along the anti-diagonal and every intersecting pair lies inside the Euclidean interaction ball of
radius `2`. -/
theorem unitSquareTwoTriangles_isFullyInteracting :
    unitSquareTwoTriangles.Intersecting 0 1 ∧
      unitSquareTwoTriangles.IsFullyInteracting
        (interactionBall (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))) 2) := by
  refine ⟨⟨WithLp.toLp 2 ![1, 0], ?_, ?_⟩, ?_⟩
  · exact subset_closure ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · exact subset_closure ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩, by norm_num⟩
  · intro k l _ x hx y hy
    have hx_sq := unitSquareTwoTriangles.subset_baseDomain k hx
    have hy_sq := unitSquareTwoTriangles.subset_baseDomain l hy
    rw [unitSquareTwoTriangles_baseDomain] at hx_sq hy_sq
    rw [mem_interactionBall_iff, coe_normSeminorm]
    have hsq : ‖x - y‖ ^ 2 ≤ (2 : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      have h0 : ((x - y) 0) ^ 2 ≤ 1 := by
        rw [PiLp.sub_apply, sq_le_one_iff_abs_le_one]
        exact abs_sub_le_iff.mpr
          ⟨by linarith [hx_sq.1.2, hy_sq.1.1], by linarith [hx_sq.1.1, hy_sq.1.2]⟩
      have h1 : ((x - y) 1) ^ 2 ≤ 1 := by
        rw [PiLp.sub_apply, sq_le_one_iff_abs_le_one]
        exact abs_sub_le_iff.mpr
          ⟨by linarith [hx_sq.2.2, hy_sq.2.1], by linarith [hx_sq.2.1, hy_sq.2.2]⟩
      linarith
    exact le_of_sq_le_sq hsq (by norm_num)

end Papers.arxiv_2207_03921

module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abigail Hickok, "Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards", arXiv:2210.05124 (v2),
https://arxiv.org/abs/2210.05124. Original paper copyright (c) 2022 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2210_05124.Defs
public import Papers.arxiv_2210_05124.ReducedIntersections
public import Papers.arxiv_2210_05124.VineyardUpdates

import Mathlib.Geometry.Manifold.ChartedSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Topology.Connected.LocallyPathConnected
import Papers.arxiv_2210_05124.LocalFlattening
import Papers.arxiv_2210_05124.SubmanifoldTransversality
import TauCeti.Geometry.Manifold.Topology

/-!
# Generic Order Strata, Simultaneous Linearizing Ball Charts, and Local Finiteness

Formalization of Section 4.2 and Appendix A.2 of Abigail Hickok, *Persistence Diagram Bundles: A
Multidimensional Generalization of Vineyards* (`arXiv:2210.05124v2`), proved under standard Lean
axioms.

## Source correspondence (`theory.tex`)

- `\label{eq:strat_def}`, `\label{eq:Ya_def}` (lines 529–552):
  `genericSkeleton`, `genericStrata`, `IsCodimensionProper`,
  `isEmbeddedSubmanifold_diffSkeleton_genericSkeleton`,
  `isEmbeddedSubmanifold_of_mem_genericStrata`, `isPathConnected_of_mem_genericStrata`.
- `\label{lem:constantorder_strata}` (lines 554–560):
  `coincidenceLocus_inter_stratum_eq_empty_or_self`, `simplexOrder_eq_on_genericStratum`.
- `\label{eq:Zdef}`, `\label{lem:Z_decomp}` (lines 591–596, 1182–1188):
  `orderLocus`, `mem_orderLocus_iff_lt_and_eq`, `existsUnique_strataSubset_orderLocus`.
- `\label{lem:uniqueY}`, `\label{lem:locallyfinite}` (lines 598–611, 1190–1234):
  `IsOrderStrataRegular`, `ae_isOrderStrataRegular`, `exists_ballChart_coincidenceLocus`,
  `exists_ballChart_orderLocus_eq_cone`, `exists_open_nhds_subsingleton_orderLocus_strata`,
  `locallyFinite_genericStrata`.

## Formalization notes

In `theory.tex` (Lemmas 4.10, 4.13, 4.14, A.7, and A.8), the compiled hypothesis requires only
that each `S ∈ reducedIntersections idx₀ f a (n - ℓ)` for `ℓ ∈ {1, ..., n}` be empty or an
`ℓ`-dimensional submanifold, omitting `ℓ = 0` and emptiness for `m > n`. `IsCodimensionProper`
includes `ℓ < n` and `∀ m > n, S = ∅`, and `ae_isCodimensionProper` proves both hold a.e. on
`perturbationCone N`.
-/

public section

namespace Papers.arxiv_2210_05124

open Filter Function MeasureTheory Module Set Topology
open scoped ContDiff Manifold MeasureTheory Topology

/-! ### 1. Generic Skeletons and Generic Strata -/

section GenericSkeletons

variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Generic `m`-skeleton `B^m_a`: `Set.univ` for `m = Fin.last n`, and
`⋃ ℓ ≤ m, ⋃ S ∈ reducedIntersections idx₀ f a (n - ℓ), S` for `m < Fin.last n`. -/
noncomputable def genericSkeleton (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (n : ℕ) (m : Fin (n + 1)) : Set B :=
  if m = Fin.last n then Set.univ
  else ⋃ (ℓ : ℕ) (_ : ℓ ≤ m.1) (S ∈ reducedIntersections idx₀ f a (n - ℓ)), S

/-- Unfolding definition of `genericSkeleton`. -/
theorem genericSkeleton_def (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (n : ℕ) (m : Fin (n + 1)) :
    genericSkeleton idx₀ f a n m = if m = Fin.last n then Set.univ
      else ⋃ (ℓ : ℕ) (_ : ℓ ≤ m.1) (S ∈ reducedIntersections idx₀ f a (n - ℓ)), S := by rfl

/-- Top skeleton `B^n_a = Set.univ`. -/
@[simp, grind =]
theorem genericSkeleton_last (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (n : ℕ) : genericSkeleton idx₀ f a n (Fin.last n) = Set.univ := by
  rw [genericSkeleton_def, ite_eq_left rfl]

/-- Skeleton formula for `m < Fin.last n`. -/
theorem genericSkeleton_of_lt (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) {n : ℕ} {m : Fin (n + 1)} (hm : m < Fin.last n) :
    genericSkeleton idx₀ f a n m =
      ⋃ (ℓ : ℕ) (_ : ℓ ≤ m.1) (S ∈ reducedIntersections idx₀ f a (n - ℓ)), S :=
  (genericSkeleton_def idx₀ f a n m).trans (ite_eq_right hm.ne)

/-- Membership characterization for `genericSkeleton`. -/
@[simp, grind =]
theorem mem_genericSkeleton_iff {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ}
    {a : Fin N → ℝ} {n : ℕ} {m : Fin (n + 1)} {p : B} :
    p ∈ genericSkeleton idx₀ f a n m ↔
      m = Fin.last n ∨
        ∃ (ℓ : ℕ), ℓ ≤ m.1 ∧ ∃ S ∈ reducedIntersections idx₀ f a (n - ℓ), p ∈ S := by
  rw [genericSkeleton_def]; split_ifs with hm <;> simp [hm]

/-- Monotonicity `B^{m₁}_a ⊆ B^{m₂}_a` for `m₁ ≤ m₂`. -/
theorem genericSkeleton_mono (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (n : ℕ) : Monotone (genericSkeleton idx₀ f a n) := by
  intro m₁ m₂ hm p hp; rw [mem_genericSkeleton_iff] at hp ⊢
  rcases eq_or_lt_of_le (Fin.le_last m₂) with rfl | hm₂
  · exact Or.inl rfl
  · rcases hp with rfl | ⟨ℓ, hℓ, S, hS, hpS⟩
    exacts [(not_lt_of_ge hm hm₂).elim, Or.inr ⟨ℓ, hℓ.trans hm, S, hS, hpS⟩]

private theorem mem_diffSkeleton_iff {B : Type*} {n : ℕ} {skeleton : Fin (n + 1) → Set B}
    {m : Fin (n + 1)} {p : B} :
    p ∈ diffSkeleton skeleton m ↔
      p ∈ skeleton m ∧ (∀ _hm : m.1 ≠ 0, p ∉ skeleton ⟨m.1 - 1, by omega⟩) := by
  rcases Nat.eq_zero_or_pos m.1 with hm0 | hmpos
  · obtain rfl : m = 0 := Fin.ext hm0; simp [diffSkeleton_zero]
  · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hmpos.ne'
    rw [show m = Fin.succ ⟨k, by omega⟩ from Fin.ext hk, diffSkeleton_succ, Set.mem_sdiff]
    simp [Fin.castSucc_mk]

private noncomputable def prevGenericSkeleton (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n m : ℕ) : Set B :=
  ⋃ (ℓ : ℕ) (_ : ℓ < m) (S ∈ reducedIntersections idx₀ f a (n - ℓ)), S

private theorem diffSkeleton_genericSkeleton_of_lt (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {n : ℕ} {m : Fin (n + 1)} (hm : m < Fin.last n) :
    diffSkeleton (genericSkeleton idx₀ f a n) m =
      ⋃ S ∈ reducedIntersections idx₀ f a (n - m.1),
        (S \ prevGenericSkeleton idx₀ f a n m.1) := by
  ext p; rw [mem_diffSkeleton_iff]; by_cases hm0 : m.1 = 0
  · simp only [mem_genericSkeleton_iff, hm.ne, false_or, mem_iUnion, exists_prop, Set.mem_sdiff,
      prevGenericSkeleton, hm0, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true,
      Nat.not_lt_zero, false_and, exists_false, not_false_eq_true, Nat.le_zero]
    exact ⟨fun ⟨ℓ, hℓ, S, hS, hpS⟩ ↦ ⟨S, hℓ ▸ hS, hpS⟩, fun ⟨S, hS, hpS⟩ ↦ ⟨0, rfl, S, hS, hpS⟩⟩
  · have hprev : p ∈ genericSkeleton idx₀ f a n ⟨m.1 - 1, by omega⟩ ↔
        ∃ ℓ < m.1, ∃ S ∈ reducedIntersections idx₀ f a (n - ℓ), p ∈ S := by
      rw [genericSkeleton_of_lt idx₀ f a (Fin.lt_def.mpr (show m.1 - 1 < n by omega))]
      simpa only [mem_iUnion, exists_prop] using
        exists_congr fun ℓ ↦ and_congr_left fun _ ↦ by omega
    simp only [hprev, mem_genericSkeleton_iff, hm.ne, false_or, Set.mem_sdiff, mem_iUnion,
      exists_prop, prevGenericSkeleton]
    refine ⟨fun ⟨⟨ℓ, hℓ, S, hS, hpS⟩, hp_not⟩ ↦ ?_,
      fun ⟨S, hS, hpS, hp_not⟩ ↦ ⟨⟨m.1, le_rfl, S, hS, hpS⟩, fun _ ↦ hp_not⟩⟩
    rcases eq_or_lt_of_le hℓ with rfl | hlt
    exacts [⟨S, hS, hpS, hp_not hm0⟩, (hp_not hm0 ⟨ℓ, hlt, S, hS, hpS⟩).elim]

/-- Every generic skeleton `genericSkeleton idx₀ f a n m` is closed when `f` is continuous. -/
theorem isClosed_genericSkeleton [TopologicalSpace B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) (a : Fin N → ℝ) (n : ℕ)
    (m : Fin (n + 1)) : IsClosed (genericSkeleton idx₀ f a n m) := by
  rw [genericSkeleton_def]; split_ifs
  · exact isClosed_univ
  · rw [show (⋃ (ℓ : ℕ) (_ : ℓ ≤ m.1) (S ∈ reducedIntersections idx₀ f a (n - ℓ)), S) =
        ⋃ ℓ ∈ (Finset.range (m.1 + 1) : Set ℕ),
          ⋃ S ∈ reducedIntersections idx₀ f a (n - ℓ), S by ext p; simp]
    exact (Finset.range (m.1 + 1)).finite_toSet.isClosed_biUnion fun ℓ _ ↦
      (finite_reducedIntersections idx₀ f a (n - ℓ)).isClosed_biUnion fun _ hS ↦
        isClosed_of_mem_reducedIntersections idx₀ hf hS

/-- Generic strata collection `Y_a`, consisting of the connected components of each difference
skeleton `diffSkeleton (genericSkeleton idx₀ f a n) m`. -/
noncomputable def genericStrata [TopologicalSpace B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) : Set (Set B) :=
  strataSets (genericSkeleton idx₀ f a n)

/-- Unfolding definition of `genericStrata`. -/
theorem genericStrata_def [TopologicalSpace B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) :
    genericStrata idx₀ f a n = strataSets (genericSkeleton idx₀ f a n) := by rfl

/-- Membership characterization for `genericStrata`. -/
@[simp, grind =]
theorem mem_genericStrata_iff [TopologicalSpace B] {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    {f : Finset V → B → ℝ} {a : Fin N → ℝ} {n : ℕ} {Y : Set B} :
    Y ∈ genericStrata idx₀ f a n ↔
      ∃ m : Fin (n + 1),
        Y ∈ connectedComponentsOf (diffSkeleton (genericSkeleton idx₀ f a n) m) :=
  Iff.rfl

private theorem disjoint_diffSkeleton_of_lt {n : ℕ} {skeleton : Fin (n + 1) → Set B}
    (hmono : Monotone skeleton) {m₁ m₂ : Fin (n + 1)} (hlt : m₁ < m₂) :
    Disjoint (diffSkeleton skeleton m₁) (diffSkeleton skeleton m₂) := by
  refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
  rw [mem_diffSkeleton_iff] at hx₁ hx₂
  exact hx₂.2 (by omega) (hmono (Fin.le_def.mpr (Nat.le_sub_one_of_lt hlt)) hx₁.1)

/-- Distinct generic strata are pairwise disjoint. -/
theorem pairwiseDisjoint_genericStrata [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) :
    (genericStrata idx₀ f a n).PairwiseDisjoint id := by
  rintro Y₁ hY₁ Y₂ hY₂ hne
  rcases mem_genericStrata_iff.1 hY₁ with ⟨m₁, x₁, _, rfl⟩
  rcases mem_genericStrata_iff.1 hY₂ with ⟨m₂, x₂, _, rfl⟩
  rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
  · exact (disjoint_diffSkeleton_of_lt (genericSkeleton_mono idx₀ f a n) hlt).mono
      (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)
  · exact Set.disjoint_left.mpr fun _ hz₁ hz₂ ↦
      hne ((connectedComponentIn_eq hz₁).trans (connectedComponentIn_eq hz₂).symm)
  · exact (disjoint_diffSkeleton_of_lt (genericSkeleton_mono idx₀ f a n) hgt).symm.mono
      (connectedComponentIn_subset _ _) (connectedComponentIn_subset _ _)

private theorem exists_min_diffSkeleton_mem (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) (p : B) :
    ∃ m₀ : Fin (n + 1), p ∈ diffSkeleton (genericSkeleton idx₀ f a n) m₀ := by
  classical
  let A : Finset (Fin (n + 1)) := Finset.univ.filter fun m ↦ p ∈ genericSkeleton idx₀ f a n m
  have hA : A.Nonempty := ⟨Fin.last n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  let m₀ := A.min' hA
  refine ⟨m₀, mem_diffSkeleton_iff.2
    ⟨(Finset.mem_filter.mp (Finset.min'_mem A hA)).2, fun hm₀ hp_prev ↦ ?_⟩⟩
  have hle : m₀.1 ≤ m₀.1 - 1 := Fin.le_def.mp
    (Finset.min'_le A ⟨m₀.1 - 1, by omega⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp_prev⟩))
  omega

/-- Every point `p : B` lies in a unique generic stratum `Y ∈ genericStrata idx₀ f a n`. -/
theorem existsUnique_mem_genericStrata [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ)
    (p : B) :
    ∃! Y : Set B, Y ∈ genericStrata idx₀ f a n ∧ p ∈ Y := by
  obtain ⟨m₀, hp_diff⟩ := exists_min_diffSkeleton_mem idx₀ f a n p
  let Y := connectedComponentIn (diffSkeleton (genericSkeleton idx₀ f a n) m₀) p
  refine ⟨Y, ⟨mem_genericStrata_iff.2 ⟨m₀, p, hp_diff, rfl⟩, mem_connectedComponentIn hp_diff⟩,
    fun Y' ⟨hY', hpY'⟩ ↦ ?_⟩
  by_contra hne; exact Set.disjoint_left.1
    (pairwiseDisjoint_genericStrata idx₀ f a n hY' ⟨m₀, p, hp_diff, rfl⟩ hne)
    hpY' (mem_connectedComponentIn hp_diff)

/-- The generic strata cover `B`. -/
theorem biUnion_genericStrata [TopologicalSpace B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) :
    (⋃ Y ∈ genericStrata idx₀ f a n, Y) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦
    let ⟨_, ⟨hY, hpY⟩, _⟩ := existsUnique_mem_genericStrata idx₀ f a n p; Set.mem_biUnion hY hpY

/-- The subtype-indexed union of generic strata covers `B`. -/
theorem iUnion_genericStrata [TopologicalSpace B] (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) :
    (⋃ Y : {Y : Set B // Y ∈ genericStrata idx₀ f a n}, Y.1) = Set.univ :=
  Set.eq_univ_of_forall fun p ↦
    let ⟨Y, ⟨hY, hpY⟩, _⟩ := existsUnique_mem_genericStrata idx₀ f a n p
    Set.mem_iUnion.mpr ⟨⟨Y, hY⟩, hpY⟩

/-- Every generic stratum `Y ∈ genericStrata idx₀ f a n` is nonempty and connected. -/
theorem isConnected_of_mem_genericStrata [TopologicalSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) {n : ℕ}
    {Y : Set B} (hY : Y ∈ genericStrata idx₀ f a n) : IsConnected Y := by
  rcases mem_genericStrata_iff.1 hY with ⟨_, x, hx, rfl⟩
  exact ⟨⟨x, mem_connectedComponentIn hx⟩, isPreconnected_connectedComponentIn⟩

end GenericSkeletons

/-! ### 2. Codimension-Properness and Smooth Manifold Structure on Generic Strata -/

section CodimensionProperAndStrata

variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace B] [ChartedSpace H B] {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Codimension-properness predicate: every `(n - ℓ)`-reduced intersection (`ℓ < n`) is a
smooth `ℓ`-dimensional embedded submanifold, and every `m`-reduced intersection with `m > n` is
empty. -/
def IsCodimensionProper (I : ModelWithCorners ℝ E H) (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) : Prop :=
  (∀ ℓ : ℕ, ℓ < n → ∀ S ∈ reducedIntersections idx₀ f a (n - ℓ),
    Manifold.IsEmbeddedSubmanifold I ∞ ℓ S) ∧
  (∀ m : ℕ, n < m → ∀ S ∈ reducedIntersections idx₀ f a m, S = ∅)

/-- Unfolding definition of `IsCodimensionProper`. -/
theorem isCodimensionProper_def (I : ModelWithCorners ℝ E H)
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ) :
    IsCodimensionProper I idx₀ f a n ↔
      (∀ ℓ : ℕ, ℓ < n → ∀ S ∈ reducedIntersections idx₀ f a (n - ℓ),
        Manifold.IsEmbeddedSubmanifold I ∞ ℓ S) ∧
      (∀ m : ℕ, n < m → ∀ S ∈ reducedIntersections idx₀ f a m, S = ∅) := Iff.rfl

/-- Logical characterization of `IsCodimensionProper`. -/
@[simp, grind =]
theorem isCodimensionProper_iff {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ} {n : ℕ} :
    IsCodimensionProper I idx₀ f a n ↔
      (∀ ℓ : ℕ, ℓ < n → ∀ S ∈ reducedIntersections idx₀ f a (n - ℓ),
        Manifold.IsEmbeddedSubmanifold I ∞ ℓ S) ∧
      (∀ m : ℕ, n < m → ∀ S ∈ reducedIntersections idx₀ f a m, S = ∅) := Iff.rfl

/-- For almost every `a ∈ perturbationCone N`,
`IsCodimensionProper I idx₀ f a (Module.finrank ℝ E)` holds. -/
theorem ae_isCodimensionProper [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ∞ B] [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      IsCodimensionProper I idx₀ f a (Module.finrank ℝ E) := by
  refine (ae_manifolds_and_transverse_graphs idx₀ hf).mono fun a ⟨_, hman, hempty⟩ ↦
    isCodimensionProper_iff.2 ⟨fun ℓ hℓ S hS ↦ ?_, hempty⟩
  have hsub := hman (Module.finrank ℝ E - ℓ) (by omega) (Nat.sub_le _ _) S hS
  rwa [show Module.finrank ℝ E - (Module.finrank ℝ E - ℓ) = ℓ by omega] at hsub

private theorem isClosed_prevGenericSkeleton {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (a : Fin N → ℝ)
    (n m : ℕ) : IsClosed (prevGenericSkeleton idx₀ f a n m) := by
  rw [show prevGenericSkeleton idx₀ f a n m =
      ⋃ ℓ ∈ (Finset.range m : Set ℕ), ⋃ S ∈ reducedIntersections idx₀ f a (n - ℓ), S by
    ext p; simp [prevGenericSkeleton]]
  exact (Finset.range m).finite_toSet.isClosed_biUnion fun ℓ _ ↦
    (finite_reducedIntersections idx₀ f a (n - ℓ)).isClosed_biUnion fun _ hS ↦
      isClosed_of_mem_reducedIntersections idx₀ hf hS

private theorem disjoint_sdiff_prev_of_ne {I : ModelWithCorners ℝ E H}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ)
    {n : ℕ} (hprop : IsCodimensionProper I idx₀ f a n) {m : Fin (n + 1)} (hm : m < Fin.last n)
    {S₁ S₂ : Set B} (hS₁ : S₁ ∈ reducedIntersections idx₀ f a (n - m.1))
    (hS₂ : S₂ ∈ reducedIntersections idx₀ f a (n - m.1)) (hne : S₁ ≠ S₂) :
    Disjoint (S₁ \ prevGenericSkeleton idx₀ f a n m.1)
      (S₂ \ prevGenericSkeleton idx₀ f a n m.1) := by
  obtain ⟨k', hk'gt, hk'mem⟩ := inter_mem_reducedIntersections_gt idx₀ f a hS₁ hS₂ hne
  refine Set.disjoint_left.mpr fun p ⟨hp₁, hp_not⟩ ⟨hp₂, _⟩ ↦ ?_
  by_cases hk'n : n < k'
  · have hmem : p ∈ S₁ ∩ S₂ := ⟨hp₁, hp₂⟩
    rwa [(isCodimensionProper_iff.1 hprop).2 k' hk'n (S₁ ∩ S₂) hk'mem] at hmem
  · have hm_lt : m.1 < n := hm
    exact hp_not (mem_iUnion₂.2 ⟨n - k', by omega, mem_iUnion₂.2
      ⟨S₁ ∩ S₂, by rwa [show n - (n - k') = k' by omega], hp₁, hp₂⟩⟩)

private theorem diffSkeleton_inter_open_eq_of_lt {I : ModelWithCorners ℝ E H}
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) (a : Fin N → ℝ)
    {n : ℕ} (hprop : IsCodimensionProper I idx₀ f a n) {m : Fin (n + 1)} (hm : m < Fin.last n)
    {S : Set B} (hS : S ∈ reducedIntersections idx₀ f a (n - m.1)) :
    ∃ U : Set B, IsOpen U ∧ S \ prevGenericSkeleton idx₀ f a n m.1 ⊆ U ∧
      diffSkeleton (genericSkeleton idx₀ f a n) m ∩ U = S ∩ U := by
  let U : Set B := (⋃ S' ∈ reducedIntersections idx₀ f a (n - m.1) \ {S}, S')ᶜ ∩
    (prevGenericSkeleton idx₀ f a n m.1)ᶜ
  have hU_open : IsOpen U :=
    ((finite_reducedIntersections idx₀ f a (n - m.1)).sdiff.isClosed_biUnion fun _ hS' ↦
      isClosed_of_mem_reducedIntersections idx₀ hf hS'.1).isOpen_compl.inter
      (isClosed_prevGenericSkeleton hf idx₀ a n m.1).isOpen_compl
  refine ⟨U, hU_open, fun p ⟨hpS, hp_not⟩ ↦ ⟨fun hp_other ↦ ?_, hp_not⟩, ?_⟩
  · rcases mem_iUnion₂.1 hp_other with ⟨S', ⟨hS', hS'ne⟩, hpS'⟩
    exact Set.disjoint_left.1 (disjoint_sdiff_prev_of_ne idx₀ f a hprop hm hS hS'
      (fun h ↦ hS'ne (Set.mem_singleton_iff.2 h.symm))) ⟨hpS, hp_not⟩ ⟨hpS', hp_not⟩
  · ext p; rw [diffSkeleton_genericSkeleton_of_lt idx₀ f a hm]
    simp only [mem_inter_iff, mem_iUnion, exists_prop]
    refine ⟨fun ⟨⟨S', hS', hpS', _⟩, hpU⟩ ↦ ?_, fun ⟨hpS, hpU⟩ ↦ ⟨⟨S, hS, hpS, hpU.2⟩, hpU⟩⟩
    by_cases hEq : S' = S
    exacts [⟨hEq ▸ hpS', hpU⟩, (hpU.1 (mem_iUnion₂.2 ⟨S', ⟨hS', hEq⟩, hpS'⟩)).elim]

private theorem isEmbeddedSubmanifold_of_local_eq {I : ModelWithCorners ℝ E H}
    {d : ℕ} {D : Set B} (hd : d ≤ Module.finrank ℝ E)
    (hloc : ∀ p ∈ D, ∃ U : Set B, IsOpen U ∧ p ∈ U ∧
      Manifold.IsEmbeddedSubmanifold I ∞ d (D ∩ U)) :
    Manifold.IsEmbeddedSubmanifold I ∞ d D := by
  refine (Manifold.isEmbeddedSubmanifold_def I ∞ d D).2 ⟨hd, fun p hpD ↦ ?_⟩
  obtain ⟨U, hU_open, hpU, hDU⟩ := hloc p hpD
  obtain ⟨e, hpsrc, hslice, he, hesymm⟩ :=
    ((Manifold.isEmbeddedSubmanifold_def I ∞ d (D ∩ U)).1 hDU).2 p ⟨hpD, hpU⟩
  refine ⟨e.restrOpen U hU_open, ⟨hpsrc, hpU⟩, ?_,
    he.mono (by rw [OpenPartialHomeomorph.restrOpen_source]; exact inter_subset_left),
    hesymm.mono fun w hw ↦ ?_⟩
  · refine TauCeti.isSliceChart_iff.2 fun z hz ↦ ?_
    rw [OpenPartialHomeomorph.restrOpen_source] at hz
    have hmem := hslice.mem_iff hz.1
    change z ∈ D ↔ e z ∈ Set.univ ×ˢ ({0} : Set (Fin (Module.finrank ℝ E - d) → ℝ))
    simpa only [mem_inter_iff, hz.2, and_true] using hmem
  · rw [OpenPartialHomeomorph.restrOpen_toPartialEquiv, PartialEquiv.restr_target] at hw
    exact hw.1

/-- Difference-skeleton manifold theorem: under `IsContinuousFiltration` and
`IsCodimensionProper`, each `diffSkeleton (genericSkeleton idx₀ f a (finrank ℝ E)) m` is a smooth
`m.1`-dimensional embedded submanifold of `B`. -/
theorem isEmbeddedSubmanifold_diffSkeleton_genericSkeleton [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    (m : Fin (Module.finrank ℝ E + 1)) :
    Manifold.IsEmbeddedSubmanifold I ∞ m.1
      (diffSkeleton (genericSkeleton idx₀ f a (Module.finrank ℝ E)) m) := by
  let n := Module.finrank ℝ E
  rcases eq_or_lt_of_le (Fin.le_last m) with rfl | hm
  · by_cases hn : n = 0
    · have h0 : Fin.last n = 0 := Fin.ext (by simp [hn])
      rw [Fin.val_last, h0, diffSkeleton_zero, ← h0, genericSkeleton_last]
      exact Manifold.isEmbeddedSubmanifold_univ (M := B) I ∞
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
      have hlast : Fin.last n = Fin.succ ⟨k, by omega⟩ := Fin.ext (by simp [hk])
      have hopen : IsOpen (diffSkeleton (genericSkeleton idx₀ f a n) (Fin.last n)) := by
        rw [hlast, diffSkeleton_succ, Fin.castSucc_mk, ← hlast, genericSkeleton_last,
          ← Set.compl_eq_univ_sdiff]
        exact (isClosed_genericSkeleton idx₀ hf a n ⟨k, by omega⟩).isOpen_compl
      simpa only [Fin.val_last] using Manifold.isEmbeddedSubmanifold_isOpen (r := ∞) hopen
  · refine isEmbeddedSubmanifold_of_local_eq (by change m.1 ≤ n; exact (hm : m.1 < n).le)
        fun p hpD ↦ ?_
    rw [diffSkeleton_genericSkeleton_of_lt idx₀ f a hm] at hpD
    rcases mem_iUnion₂.1 hpD with ⟨S, hS, hpS, hp_not⟩
    obtain ⟨U, hU_open, hsub, heq⟩ := diffSkeleton_inter_open_eq_of_lt idx₀ hf a hprop hm hS
    refine ⟨U, hU_open, hsub ⟨hpS, hp_not⟩, ?_⟩; rw [heq]
    exact Manifold.isEmbeddedSubmanifold_inter_isOpen
      ((isCodimensionProper_iff.1 hprop).1 m.1 hm S hS) hU_open

private theorem connectedComponentIn_isOpen_and_isPathConnected
    {I : ModelWithCorners ℝ E H}
    {d : ℕ} {D : Set B} (hD : Manifold.IsEmbeddedSubmanifold I ∞ d D) {x : B} (hx : x ∈ D) :
    (∃ W : Set B, IsOpen W ∧ connectedComponentIn D x = D ∩ W) ∧
      IsPathConnected (connectedComponentIn D x) := by
  obtain ⟨C, _, _⟩ := hD.exists_inducedManifold; let _ := C
  have : LocallyPathConnectedSpace D :=
    ModelWithCorners.locallyPathConnectedSpace_of_chartedSpace 𝓘(ℝ, Fin d → ℝ) D
  have hopen_D : IsOpen (connectedComponent (⟨x, hx⟩ : D)) := isOpen_connectedComponent
  have himg : connectedComponentIn D x = Subtype.val '' connectedComponent (⟨x, hx⟩ : D) :=
    connectedComponentIn_eq_image hx
  have hpre : (Subtype.val : D → B) ⁻¹' (connectedComponentIn D x) =
      connectedComponent (⟨x, hx⟩ : D) := by ext ⟨y, hy⟩; simp [himg]
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.1 (hpre ▸ hopen_D)
  have hYW : connectedComponentIn D x = D ∩ W := Set.ext fun y ↦
    ⟨fun hy ↦ ⟨connectedComponentIn_subset D x hy,
      (Set.ext_iff.1 hW_eq ⟨y, connectedComponentIn_subset D x hy⟩).2 hy⟩,
    fun ⟨hyD, hyW⟩ ↦ (Set.ext_iff.1 hW_eq ⟨y, hyD⟩).1 hyW⟩
  have hpath_D : IsPathConnected (connectedComponent (⟨x, hx⟩ : D)) :=
    hopen_D.isConnected_iff_isPathConnected.1
      ⟨⟨⟨x, hx⟩, mem_connectedComponent⟩, isPreconnected_connectedComponent⟩
  exact ⟨⟨W, hW_open, hYW⟩, himg ▸ hpath_D.image' continuous_subtype_val.continuousOn⟩

/-- Every generic stratum `Y ∈ genericStrata idx₀ f a (finrank ℝ E)` is open in its ambient
difference skeleton and is a smooth `m.1`-dimensional embedded submanifold of `B`. -/
theorem isEmbeddedSubmanifold_of_mem_genericStrata [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    {m : Fin (Module.finrank ℝ E + 1)} {Y : Set B}
    (hY : Y ∈ connectedComponentsOf
      (diffSkeleton (genericSkeleton idx₀ f a (Module.finrank ℝ E)) m)) :
    Manifold.IsEmbeddedSubmanifold I ∞ m.1 Y := by
  rcases hY with ⟨x, hx, rfl⟩
  have hD := isEmbeddedSubmanifold_diffSkeleton_genericSkeleton idx₀ hf hprop m
  obtain ⟨⟨W, hW_open, hYW⟩, _⟩ := connectedComponentIn_isOpen_and_isPathConnected hD hx
  rw [hYW]; exact Manifold.isEmbeddedSubmanifold_inter_isOpen hD hW_open

/-- Every generic stratum `Y ∈ genericStrata idx₀ f a (finrank ℝ E)` is path-connected when
`f` is continuous and `IsCodimensionProper` holds. -/
theorem isPathConnected_of_mem_genericStrata [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    {Y : Set B} (hY : Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E)) :
    IsPathConnected Y := by
  rcases mem_genericStrata_iff.1 hY with ⟨m, x, hx, rfl⟩
  exact (connectedComponentIn_isOpen_and_isPathConnected
    (isEmbeddedSubmanifold_diffSkeleton_genericSkeleton idx₀ hf hprop m) hx).2

end CodimensionProperAndStrata

/-! ### 3. Reduced Tuple Helper and Constant-Order Property on Generic Strata -/

section ConstantOrderStrata

private theorem forall_equiv_subtype_iff {α : Type*} {n : ℕ} {S : Finset α} (e : Fin n ≃ S)
    (P : α → Prop) : (∀ t : Fin n, P (e t).1) ↔ ∀ x ∈ S, P x :=
  ⟨fun h x hx ↦ (congrArg (fun z : S ↦ P z.1) (e.apply_symm_apply ⟨x, hx⟩)).mp
    (h (e.symm ⟨x, hx⟩)), fun h t ↦ h (e t).1 (e t).2⟩

private theorem mem_ker_pairDiffLinearMap_iff {N m : ℕ} {i j : Fin m → Fin N} {x : Fin N → ℝ} :
    x ∈ LinearMap.ker (pairDiffLinearMap i j) ↔ ∀ r : Fin m, x (i r) = x (j r) := by
  simp only [LinearMap.mem_ker, funext_iff, pairDiffLinearMap_apply, Pi.zero_apply, sub_eq_zero]
  exact forall_congr' fun _ ↦ eq_comm

private theorem exists_isMReducedTuple_ker_eq {N : ℕ} :
    ∀ (k m : ℕ) (i j : Fin m → Fin N), (∀ r, i r ≠ j r) →
      (∀ r, (i r).1 < k ∧ (j r).1 < k) → ∃ (m' : ℕ) (i' j' : Fin m' → Fin N),
        m' ≤ m ∧ IsMReducedTuple i' j' ∧ (∀ s, (i' s).1 < k) ∧
        LinearMap.ker (pairDiffLinearMap i' j') = LinearMap.ker (pairDiffLinearMap i j) := by
  intro k; induction k with
  | zero =>
    intro m i j _ hlt; rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨0, i, j, le_rfl, ⟨fun ⦃r⦄ _ _ ↦ r.elim0, fun r ↦ r.elim0⟩, fun s ↦ s.elim0, rfl⟩
    · exact (Nat.not_lt_zero _ (hlt ⟨0, hm⟩).1).elim
  | succ k ih =>
    intro m i j hij hlt
    let u : Fin m → Fin N := fun r ↦ max (i r) (j r)
    let v : Fin m → Fin N := fun r ↦ min (i r) (j r)
    have hvu : ∀ r, v r < u r := fun r ↦ min_lt_max.2 (hij r)
    have hu_lt : ∀ r, (u r).1 < k + 1 := fun r ↦ max_lt_iff.2 ⟨(hlt r).1, (hlt r).2⟩
    have hv_lt : ∀ r, (v r).1 < k := fun r ↦
      Nat.lt_of_lt_of_le (hvu r) (Nat.le_of_lt_succ (hu_lt r))
    have hker_uv :
        LinearMap.ker (pairDiffLinearMap u v) = LinearMap.ker (pairDiffLinearMap i j) := by
      ext x; simp only [mem_ker_pairDiffLinearMap_iff, u, v]; refine forall_congr' fun r ↦ ?_
      rcases le_total (i r) (j r) with hle | hle <;> simp [hle, eq_comm]
    by_cases hex : ∃ r₀, (u r₀).1 = k
    · obtain ⟨r₀, hr₀⟩ := hex; classical
      let S : Finset (Fin m) := (Finset.univ.erase r₀).filter fun r ↦ ¬ (u r = u r₀ ∧ v r = v r₀)
      let uS : Fin m → Fin N := fun r ↦ if u r = u r₀ then v r₀ else u r
      have huS_ne : ∀ r ∈ S, uS r ≠ v r := fun r hr ↦ by
        dsimp only [uS]; split_ifs with hur
        exacts [fun heq ↦ (Finset.mem_filter.1 hr).2 ⟨hur, heq.symm⟩, (hvu r).ne']
      have huS_lt : ∀ r ∈ S, (uS r).1 < k ∧ (v r).1 < k := fun r _ ↦ by
        refine ⟨?_, hv_lt r⟩; dsimp only [uS]; split_ifs with hur
        · exact hv_lt r₀
        · have : (u r).1 ≠ k := fun hval ↦ hur (Fin.ext (hval.trans hr₀.symm))
          have := hu_lt r; omega
      have heq_sys : ∀ x : Fin N → ℝ, (∀ r, x (u r) = x (v r)) ↔
          x (u r₀) = x (v r₀) ∧ ∀ r ∈ S, x (uS r) = x (v r) := fun x ↦ by
        refine ⟨fun hx ↦ ⟨hx r₀, fun r _ ↦ ?_⟩, fun ⟨hx₀, hxS⟩ r ↦ ?_⟩
        · dsimp only [uS]; split_ifs with hur <;> [rw [← hx r₀, ← hur, hx r]; exact hx r]
        · by_cases hrr₀ : r = r₀
          · subst hrr₀; exact hx₀
          · by_cases hdup : u r = u r₀ ∧ v r = v r₀
            · rw [hdup.1, hdup.2, hx₀]
            · have hSr := hxS r
                (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hrr₀, Finset.mem_univ r⟩, hdup⟩)
              dsimp only [uS] at hSr; split_ifs at hSr with hur
              exacts [by rw [hur, hx₀, hSr], hSr]
      let e : Fin S.card ≃ S := S.equivFin.symm
      obtain ⟨m'', i'', j'', hm''le, hred'', hlt'', hker''⟩ := ih S.card (fun t ↦ uS (e t).1)
        (fun t ↦ v (e t).1) (fun t ↦ huS_ne (e t).1 (e t).2) (fun t ↦ huS_lt (e t).1 (e t).2)
      let i' : Fin (m'' + 1) → Fin N := Fin.cons (u r₀) i''
      let j' : Fin (m'' + 1) → Fin N := Fin.cons (v r₀) j''
      have hScard : S.card ≤ m - 1 :=
        (Finset.card_filter_le _ _).trans (by simp [Finset.card_erase_of_mem])
      have hred' : IsMReducedTuple i' j' := by
        refine ⟨Fin.cases (Fin.cases (fun h ↦ (lt_irrefl _ h).elim)
            (fun b' _ ↦ by simpa [i', Fin.lt_def, hr₀] using hlt'' b'))
            (fun a' ↦ Fin.cases (fun h ↦ (Nat.not_lt_zero _ h).elim)
              (fun b' h ↦ hred''.1 (Fin.succ_lt_succ_iff.1 h))),
          Fin.cases (hvu r₀) hred''.2⟩
      refine ⟨m'' + 1, i', j', by have := r₀.2; omega, hred', Fin.cases
          (by simp [i', hr₀]) (fun t ↦ Nat.lt_succ_of_lt (hlt'' t)), ?_⟩
      rw [← hker_uv]; ext x
      rw [mem_ker_pairDiffLinearMap_iff, mem_ker_pairDiffLinearMap_iff, heq_sys,
        Fin.forall_iff_succ]
      have hker_x := SetLike.ext_iff.1 hker'' x
      rw [mem_ker_pairDiffLinearMap_iff, mem_ker_pairDiffLinearMap_iff,
        forall_equiv_subtype_iff e (fun r ↦ x (uS r) = x (v r))] at hker_x
      simpa only [i', j', Fin.cons_zero, Fin.cons_succ] using and_congr_right fun _ ↦ hker_x
    · push Not at hex
      obtain ⟨m', i', j', hm'le, hred', hlt', hker'⟩ := ih m u v (fun r ↦ (hvu r).ne')
        fun r ↦ ⟨by have := hu_lt r; have := hex r; omega, hv_lt r⟩
      exact ⟨m', i', j', hm'le, hred', fun s ↦ Nat.lt_succ_of_lt (hlt' s), hker'.trans hker_uv⟩

private theorem iInter_perturbedCoincidenceLocus_eq_preimage_ker {V B : Type*} {N : ℕ}
    {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {m : ℕ} (i j : Fin m → Fin N) :
    (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) =
      (fun p k ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 p) ⁻¹'
        (LinearMap.ker (pairDiffLinearMap i j) : Set (Fin N → ℝ)) := by
  ext p; simp only [mem_iInter, mem_perturbedCoincidenceLocus_iff, mem_preimage, SetLike.mem_coe,
    mem_ker_pairDiffLinearMap_iff]

private theorem subset_sdiff_prev_of_mem_connectedComponents {E H B V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
    {N : ℕ} {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ} {n : ℕ}
    (hprop : IsCodimensionProper I idx₀ f a n) {m : Fin (n + 1)} (hm : m < Fin.last n)
    {Y : Set B} (hY : Y ∈ connectedComponentsOf (diffSkeleton (genericSkeleton idx₀ f a n) m)) :
    ∃ S ∈ reducedIntersections idx₀ f a (n - m.1),
      Y ⊆ S \ prevGenericSkeleton idx₀ f a n m.1 := by
  rcases hY with ⟨x, hxD, rfl⟩
  let D := diffSkeleton (genericSkeleton idx₀ f a n) m
  have hmemD : ∀ y ∈ connectedComponentIn D x,
      ∃ S' ∈ reducedIntersections idx₀ f a (n - m.1),
        y ∈ S' ∧ y ∉ prevGenericSkeleton idx₀ f a n m.1 := fun y hy ↦ by
    have hyD := connectedComponentIn_subset D x hy; dsimp only [D] at hyD
    rw [diffSkeleton_genericSkeleton_of_lt idx₀ f a hm] at hyD
    rcases mem_iUnion₂.1 hyD with ⟨S', hS', hyS', hy_not⟩; exact ⟨S', hS', hyS', hy_not⟩
  obtain ⟨S, hS, hxS, hx_not⟩ := hmemD x (mem_connectedComponentIn hxD)
  refine ⟨S, hS, ?_⟩
  let T : Set B := ⋃ S' ∈ reducedIntersections idx₀ f a (n - m.1) \ {S}, S'
  have hdisj_S : ∀ {y S'}, S' ∈ reducedIntersections idx₀ f a (n - m.1) \ {S} →
      y ∈ S → y ∈ S' → y ∉ prevGenericSkeleton idx₀ f a n m.1 → False := fun hS' hyS hyS' hy_n ↦
    Set.disjoint_left.1 (disjoint_sdiff_prev_of_ne idx₀ f a hprop hm hS hS'.1
      (fun h ↦ hS'.2 (Set.mem_singleton_iff.2 h.symm))) ⟨hyS, hy_n⟩ ⟨hyS', hy_n⟩
  have hY_union : connectedComponentIn D x ⊆ S ∪ T := fun y hy ↦ by
    obtain ⟨S', hS', hyS', _⟩ := hmemD y hy
    exact (eq_or_ne S' S).elim (fun h ↦ Or.inl (h ▸ hyS'))
      fun h ↦ Or.inr (mem_iUnion₂.2 ⟨S', ⟨hS', h⟩, hyS'⟩)
  have hY_disj : connectedComponentIn D x ∩ (S ∩ T) = ∅ := by
    rw [eq_empty_iff_forall_notMem]; rintro y ⟨hyY, hyS, hyT⟩
    obtain ⟨_, _, _, hy_not⟩ := hmemD y hyY
    rcases mem_iUnion₂.1 hyT with ⟨S', hS', hyS'⟩; exact hdisj_S hS' hyS hyS' hy_not
  have hY_sub_S : connectedComponentIn D x ⊆ S :=
    (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn S T
        (isClosed_of_mem_reducedIntersections idx₀ hf hS)
        ((finite_reducedIntersections idx₀ f a (n - m.1)).sdiff.isClosed_biUnion fun _ hS' ↦
          isClosed_of_mem_reducedIntersections idx₀ hf hS'.1) hY_union hY_disj).resolve_right
      fun h ↦ let ⟨_, hS', hxS'⟩ := mem_iUnion₂.1 (h (mem_connectedComponentIn hxD))
        (hdisj_S hS' hxS hxS' hx_not).elim
  exact fun y hy ↦ ⟨hY_sub_S hy, (hmemD y hy).choose_spec.2.2⟩

/-- Equivalence between `perturbedCoincidenceLocus` at `idx₀` symbols and `coincidenceLocus` of
`perturbedFiltration`. -/
@[simp]
theorem perturbedCoincidenceLocus_idx_eq {V B : Type*} {N : ℕ}
    {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (σ τ : TauCeti.SetLike.Face K) :
    perturbedCoincidenceLocus idx₀ f a (idx₀ σ) (idx₀ τ) =
      coincidenceLocus (perturbedFiltration idx₀ f a) σ.1 τ.1 := by
  ext p; simp [mem_perturbedCoincidenceLocus_iff, mem_coincidenceLocus_iff]

/-- Every coincidence locus `perturbedCoincidenceLocus idx₀ f a (idx₀ σ) (idx₀ τ)` either misses
or contains each generic stratum `Y ∈ genericStrata idx₀ f a (finrank ℝ E)`. -/
theorem coincidenceLocus_inter_stratum_eq_empty_or_self {E H B V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
    {N : ℕ} {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    {Y : Set B} (hY : Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E))
    (σ τ : TauCeti.SetLike.Face K) :
    perturbedCoincidenceLocus idx₀ f a (idx₀ σ) (idx₀ τ) ∩ Y = ∅ ∨
      perturbedCoincidenceLocus idx₀ f a (idx₀ σ) (idx₀ τ) ∩ Y = Y := by
  let n := Module.finrank ℝ E
  by_cases hστ : σ = τ
  · subst hστ; rw [perturbedCoincidenceLocus_self, Set.univ_inter]; exact Or.inr rfl
  · let u := idx₀ σ; let v := idx₀ τ; let u' := max u v; let v' := min u v
    have huv : u ≠ v := fun h ↦ hστ (idx₀.injective h)
    have hv'u' : v' < u' := min_lt_max.2 huv
    have hred_uv : IsMReducedTuple (fun _ : Fin 1 ↦ u') (fun _ : Fin 1 ↦ v') :=
      ⟨fun a b hab ↦ (lt_irrefl _ (Subsingleton.elim a b ▸ hab)).elim, fun _ ↦ hv'u'⟩
    have hI_eq : perturbedCoincidenceLocus idx₀ f a u v =
        ⋂ _ : Fin 1, perturbedCoincidenceLocus idx₀ f a u' v' := by
      ext p; simp only [mem_iInter, Fin.forall_fin_one, u', v']
      rcases le_total u v with hle | hle <;>
        simp [hle, perturbedCoincidenceLocus_comm idx₀ f a u v]
    have hI_mem : perturbedCoincidenceLocus idx₀ f a u v ∈ reducedIntersections idx₀ f a 1 :=
      ⟨fun _ ↦ u', fun _ ↦ v', hred_uv, hI_eq⟩
    by_cases hn0 : n = 0
    · rw [(isCodimensionProper_iff.1 hprop).2 1 (by omega) _ hI_mem, Set.empty_inter]
      exact Or.inl rfl
    · rcases mem_genericStrata_iff.1 hY with ⟨m, Y_comp⟩
      rcases eq_or_lt_of_le (Fin.le_last m) with rfl | hm
      · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun p ⟨hpI, hpY⟩ ↦ ?_)
        rcases Y_comp with ⟨x, _, rfl⟩
        exact (mem_diffSkeleton_iff.1 (connectedComponentIn_subset _ _ hpY)).2
          (by simpa [Fin.val_last] using hn0) (mem_genericSkeleton_iff.2 (Or.inr ⟨n - 1, le_rfl,
            perturbedCoincidenceLocus idx₀ f a u v,
            by rw [show Module.finrank ℝ E - (Module.finrank ℝ E - 1) = 1 by omega]
               exact hI_mem, hpI⟩))
      · obtain ⟨S, hS, hYS⟩ :=
          subset_sdiff_prev_of_mem_connectedComponents idx₀ hf hprop hm Y_comp
        rcases hS with ⟨i₁, j₁, hred₁, hSeq⟩
        let W₁ := LinearMap.ker (pairDiffLinearMap i₁ j₁)
        let W₂ := LinearMap.ker (pairDiffLinearMap (fun _ : Fin 1 ↦ u') (fun _ : Fin 1 ↦ v'))
        by_cases hle : W₁ ≤ W₂
        · refine Or.inr (Set.inter_eq_right.2 fun p hpY ↦ ?_)
          have hpS := (hYS hpY).1
          rw [hSeq, iInter_perturbedCoincidenceLocus_eq_preimage_ker] at hpS
          rw [hI_eq, iInter_perturbedCoincidenceLocus_eq_preimage_ker]; exact hle hpS
        · obtain ⟨_, hd₁⟩ := finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred₁
          have hdim_inf : Module.finrank ℝ ↥(W₁ ⊓ W₂) < N - (n - m.1) :=
            hd₁ ▸ Submodule.finrank_lt_finrank_of_lt
              (lt_of_le_of_ne inf_le_left fun heq ↦ hle (inf_eq_left.1 heq))
          let i₁₂ : Fin (n - m.1 + 1) → Fin N := Fin.addCases i₁ (fun _ : Fin 1 ↦ u')
          let j₁₂ : Fin (n - m.1 + 1) → Fin N := Fin.addCases j₁ (fun _ : Fin 1 ↦ v')
          have hker₁₂ : LinearMap.ker (pairDiffLinearMap i₁₂ j₁₂) = W₁ ⊓ W₂ := by
            ext x; simp only [Submodule.mem_inf, mem_ker_pairDiffLinearMap_iff, W₁, W₂]
            exact ⟨fun h ↦ ⟨fun r ↦ by simpa [i₁₂, j₁₂] using h (Fin.castAdd 1 r),
                fun r ↦ by simpa [i₁₂, j₁₂] using h (Fin.natAdd (n - m.1) r)⟩,
              fun ⟨h₁, h₂⟩ ↦ Fin.addCases (fun s ↦ by simpa [i₁₂, j₁₂] using h₁ s)
                (fun s ↦ by simpa [i₁₂, j₁₂] using h₂ s)⟩
          obtain ⟨m', i', j', _, hred', _, hker'⟩ :=
            exists_isMReducedTuple_ker_eq (N := N) N (n - m.1 + 1) i₁₂ j₁₂
              (Fin.addCases (fun s ↦ by simp [i₁₂, j₁₂, (hred₁.2 s).ne'])
                (fun _ ↦ by simp [i₁₂, j₁₂, hv'u'.ne'])) fun r ↦ ⟨(i₁₂ r).2, (j₁₂ r).2⟩
          obtain ⟨_, hd'⟩ := finrank_ker_pairDiffLinearMap_of_isMReducedTuple hred'
          have hdim_eq : Module.finrank ℝ ↥(W₁ ⊓ W₂) = N - m' := by rw [← hker₁₂, ← hker', hd']
          have hSI_mem : S ∩ perturbedCoincidenceLocus idx₀ f a u v ∈
              reducedIntersections idx₀ f a m' := ⟨i', j', hred', by
            simp_rw [hSeq, hI_eq, iInter_perturbedCoincidenceLocus_eq_preimage_ker]
            rw [← preimage_inter]
            exact congrArg (preimage _) (show (W₁ : Set (Fin N → ℝ)) ∩ (W₂ : Set (Fin N → ℝ)) =
              (LinearMap.ker (pairDiffLinearMap i' j') : Set (Fin N → ℝ)) from
              (hker'.trans hker₁₂) ▸ rfl)⟩
          refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun p ⟨hpI, hpY⟩ ↦ ?_)
          obtain ⟨hpS, hp_not⟩ := hYS hpY
          by_cases hm'n : n < m'
          · exact (Set.eq_empty_iff_forall_notMem.1
              ((isCodimensionProper_iff.1 hprop).2 m' hm'n _ hSI_mem) p) ⟨hpS, hpI⟩
          · exact hp_not (mem_iUnion₂.2 ⟨n - m', by have : m.1 < n := hm; omega,
              mem_iUnion₂.2 ⟨S ∩ perturbedCoincidenceLocus idx₀ f a u v,
                by rwa [show n - (n - m') = m' by omega], hpS, hpI⟩⟩)

/-- The perturbed simplex order `simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ y)` is
constant on every generic stratum `Y ∈ genericStrata idx₀ f a (finrank ℝ E)`. -/
theorem simplexOrder_eq_on_genericStratum {E H B V : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]
    {N : ℕ} {K : PreAbstractSimplicialComplex V} (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    {Y : Set B} (hY : Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E)) :
    ∃ prec_Y : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop,
      ∀ y ∈ Y, simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ y) = prec_Y := by
  refine simplexOrder_eq_on_of_isPreconnected
    (isContinuousFiltration_perturbedFiltration idx₀ hf a)
    (isConnected_of_mem_genericStrata idx₀ f a hY).isPreconnected fun σ τ ↦ ?_
  rw [← perturbedCoincidenceLocus_idx_eq idx₀ f a σ τ]
  exact coincidenceLocus_inter_stratum_eq_empty_or_self idx₀ hf hprop hY σ τ

end ConstantOrderStrata

/-! ### 4. Order Loci and Strata Decomposition -/

section OrderLoci

variable {V B : Type*} {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Order locus `Z^prec_a`: the set of `p : B` where the perturbed simplex order
`simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p)` equals `prec`. -/
noncomputable def orderLocus (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) : Set B :=
  {p : B | simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p) = prec}

/-- Unfolding definition of `orderLocus`. -/
theorem orderLocus_def (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    orderLocus idx₀ f a prec =
      {p : B | simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p) = prec} := by rfl

/-- Membership characterization for `orderLocus`. -/
@[simp, grind =]
theorem mem_orderLocus_iff {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ}
    {a : Fin N → ℝ} {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop} {p : B} :
    p ∈ orderLocus idx₀ f a prec ↔
      simplexOrder K (fun σ ↦ perturbedFiltration idx₀ f a σ p) = prec := Iff.rfl

/-- Strict/equal equivalence for `orderLocus`: `p ∈ orderLocus idx₀ f a prec` iff `prec` forces
`<` and incomparability forces `=`. -/
theorem mem_orderLocus_iff_lt_and_eq {idx₀ : TauCeti.SetLike.Face K ≃ Fin N}
    {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop} {p : B} :
    p ∈ orderLocus idx₀ f a prec ↔
      (∀ σ τ : TauCeti.SetLike.Face K, prec σ τ →
        perturbedFiltration idx₀ f a σ.1 p < perturbedFiltration idx₀ f a τ.1 p) ∧
      (∀ σ τ : TauCeti.SetLike.Face K, ¬ prec σ τ → ¬ prec τ σ →
        perturbedFiltration idx₀ f a σ.1 p = perturbedFiltration idx₀ f a τ.1 p) := by
  rw [mem_orderLocus_iff]; refine ⟨fun h ↦ ?_, fun ⟨hlt, heq⟩ ↦ ?_⟩
  · have hiff (σ τ : TauCeti.SetLike.Face K) :
        perturbedFiltration idx₀ f a σ.1 p < perturbedFiltration idx₀ f a τ.1 p ↔ prec σ τ := by
      simpa only [simplexOrder_iff] using Iff.of_eq (congrFun (congrFun h σ) τ)
    exact ⟨fun σ τ hστ ↦ (hiff σ τ).2 hστ, fun σ τ h1 h2 ↦
      le_antisymm (not_lt.1 ((hiff τ σ).not.2 h2)) (not_lt.1 ((hiff σ τ).not.2 h1))⟩
  · refine funext fun σ ↦ funext fun τ ↦ propext ⟨fun hlt_f ↦ ?_, hlt σ τ⟩
    by_contra hnot; by_cases hrev : prec τ σ
    exacts [lt_asymm hlt_f (hlt τ σ hrev), hlt_f.ne (heq σ τ hnot hrev)]

/-- Distinct order relations have disjoint order loci. -/
theorem disjoint_orderLocus (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ)
    (a : Fin N → ℝ) {prec₁ prec₂ : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hne : prec₁ ≠ prec₂) :
    Disjoint (orderLocus idx₀ f a prec₁) (orderLocus idx₀ f a prec₂) :=
  Set.disjoint_left.2 fun _ hp₁ hp₂ ↦
    hne ((mem_orderLocus_iff.1 hp₁).symm.trans (mem_orderLocus_iff.1 hp₂))

/-- An order relation that is not a strict weak order has empty `orderLocus`. -/
theorem orderLocus_eq_empty_of_not_isStrictWeakOrder (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ)
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hnot : ¬ IsStrictWeakOrder (TauCeti.SetLike.Face K) prec) :
    orderLocus idx₀ f a prec = ∅ := by
  rw [eq_empty_iff_forall_notMem]; intro p hp
  exact hnot (mem_orderLocus_iff.1 hp ▸ isStrictWeakOrder_simplexOrder K _)

/-- Every point `q ∈ orderLocus idx₀ f a prec` determines coincidence membership purely from
`prec`. -/
theorem mem_perturbedCoincidenceLocus_iff_of_mem_orderLocus
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop} {q : B}
    (hq : q ∈ orderLocus idx₀ f a prec) (i j : Fin N) :
    q ∈ perturbedCoincidenceLocus idx₀ f a i j ↔
      ¬ prec (idx₀.symm i) (idx₀.symm j) ∧ ¬ prec (idx₀.symm j) (idx₀.symm i) := by
  rw [mem_perturbedCoincidenceLocus_iff]
  have hiff (σ τ : TauCeti.SetLike.Face K) :
      perturbedFiltration idx₀ f a σ.1 q < perturbedFiltration idx₀ f a τ.1 q ↔ prec σ τ := by
    simpa only [simplexOrder_iff] using
      Iff.of_eq (congrFun (congrFun (mem_orderLocus_iff.1 hq) σ) τ)
  rw [← hiff (idx₀.symm i) (idx₀.symm j), ← hiff (idx₀.symm j) (idx₀.symm i)]
  exact ⟨fun h ↦ ⟨by simp [h], by simp [h]⟩,
    fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.1 h2) (not_lt.1 h1)⟩

/-- All points of `orderLocus idx₀ f a prec` lie in the same difference skeleton
`diffSkeleton (genericSkeleton idx₀ f a n) m`. -/
theorem exists_orderLocus_subset_diffSkeleton (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) (n : ℕ)
    (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    ∃ m : Fin (n + 1),
      orderLocus idx₀ f a prec ⊆ diffSkeleton (genericSkeleton idx₀ f a n) m := by
  by_cases hne : (orderLocus idx₀ f a prec).Nonempty
  · obtain ⟨q₀, hq₀⟩ := hne
    have hskel_iff (k : Fin (n + 1)) {q : B} (hq : q ∈ orderLocus idx₀ f a prec) :
        q ∈ genericSkeleton idx₀ f a n k ↔ q₀ ∈ genericSkeleton idx₀ f a n k := by
      simp only [mem_genericSkeleton_iff]
      refine or_congr_right (exists_congr fun ℓ ↦ and_congr_right fun _ ↦
        exists_congr fun S ↦ and_congr_right fun hS ↦ ?_)
      rcases hS with ⟨i, j, -, rfl⟩; simp only [mem_iInter]
      exact forall_congr' fun t ↦ by
        rw [mem_perturbedCoincidenceLocus_iff_of_mem_orderLocus hq,
          mem_perturbedCoincidenceLocus_iff_of_mem_orderLocus hq₀]
    obtain ⟨m₀, hq₀_diff⟩ := exists_min_diffSkeleton_mem idx₀ f a n q₀
    refine ⟨m₀, fun q hq ↦ ?_⟩
    have heqv : q ∈ diffSkeleton (genericSkeleton idx₀ f a n) m₀ ↔
        q₀ ∈ diffSkeleton (genericSkeleton idx₀ f a n) m₀ := by
      simp only [mem_diffSkeleton_iff]
      exact and_congr (hskel_iff m₀ hq) (forall_congr' fun _ ↦ not_congr (hskel_iff _ hq))
    exact heqv.2 hq₀_diff
  · exact ⟨0, by rw [Set.not_nonempty_iff_eq_empty.1 hne]; exact Set.empty_subset _⟩

section StrataDecomp
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace B] [ChartedSpace H B]

/-- If a generic stratum meets `orderLocus idx₀ f a prec`, it is contained in `orderLocus idx₀ f a
prec`. -/
theorem subset_orderLocus_of_inter_nonempty (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    {Y : Set B} (hY : Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E))
    (hne : (Y ∩ orderLocus idx₀ f a prec).Nonempty) :
    Y ⊆ orderLocus idx₀ f a prec := by
  obtain ⟨y₀, hy₀Y, hy₀Z⟩ := hne
  obtain ⟨prec_Y, hconst⟩ := simplexOrder_eq_on_genericStratum idx₀ hf hprop hY
  exact fun y hyY ↦ mem_orderLocus_iff.2
    ((hconst y hyY).trans ((hconst y₀ hy₀Y).symm.trans (mem_orderLocus_iff.1 hy₀Z)))

/-- Under `IsContinuousFiltration` and `IsCodimensionProper`, each `orderLocus idx₀ f a prec` is
uniquely a union of generic strata. -/
theorem existsUnique_strataSubset_orderLocus (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    ∃! S_prec : Set (Set B),
      S_prec ⊆ genericStrata idx₀ f a (Module.finrank ℝ E) ∧
        orderLocus idx₀ f a prec = ⋃ Y ∈ S_prec, Y := by
  let S_prec : Set (Set B) :=
    {Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E) | (Y ∩ orderLocus idx₀ f a prec).Nonempty}
  refine ⟨S_prec, ⟨fun _ hY ↦ hY.1, Set.ext fun p ↦ ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩⟩,
      fun S' ⟨hS'_sub, hS'_eq⟩ ↦ Set.ext fun Y ↦ ⟨fun hY ↦ ?_, fun hY ↦ ?_⟩⟩
  · obtain ⟨Y, ⟨hY, hpY⟩, -⟩ := existsUnique_mem_genericStrata idx₀ f a (Module.finrank ℝ E) p
    exact Set.mem_biUnion ⟨hY, ⟨p, hpY, hp⟩⟩ hpY
  · rcases Set.mem_iUnion₂.1 hp with ⟨Y, hYS, hpY⟩
    exact subset_orderLocus_of_inter_nonempty idx₀ hf hprop hYS.1 hYS.2 hpY
  · exact ⟨hS'_sub hY, (isConnected_of_mem_genericStrata idx₀ f a (hS'_sub hY)).nonempty.elim
      fun y hyY ↦ ⟨y, hyY, hS'_eq ▸ Set.mem_biUnion hY hyY⟩⟩
  · obtain ⟨y, hyY, hyZ⟩ := hY.2
    rcases Set.mem_iUnion₂.1 (hS'_eq ▸ hyZ) with ⟨Y', hY', hyY'⟩
    by_cases hEq : Y = Y'
    exacts [hEq ▸ hY', (Set.disjoint_left.1 (pairwiseDisjoint_genericStrata idx₀ f a
      (Module.finrank ℝ E) hY.1 (hS'_sub hY') hEq) hyY hyY').elim]

/-- Explicit characterization of the unique strata subset for `orderLocus`:
`{Y ∈ genericStrata ... | Y ⊆ orderLocus idx₀ f a prec}`. -/
theorem orderLocus_eq_biUnion_strataSubset (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsContinuousFiltration K f) {a : Fin N → ℝ}
    (hprop : IsCodimensionProper I idx₀ f a (Module.finrank ℝ E))
    (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) :
    orderLocus idx₀ f a prec =
      ⋃ Y ∈ {Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E) | Y ⊆ orderLocus idx₀ f a prec},
        Y :=
  Set.ext fun p ↦ ⟨fun hp ↦ let ⟨_, ⟨hY, hpY⟩, _⟩ :=
      existsUnique_mem_genericStrata idx₀ f a (Module.finrank ℝ E) p
    Set.mem_biUnion ⟨hY, subset_orderLocus_of_inter_nonempty idx₀ hf hprop hY ⟨p, hpY, hp⟩⟩ hpY,
  fun hp ↦ let ⟨_, hYS, hpY⟩ := Set.mem_iUnion₂.1 hp; hYS.2 hpY⟩
end StrataDecomp
end OrderLoci

/-! ### 5. Regularity Bundle, Simultaneous Linearizing Ball Chart, and Local Finiteness -/

section RegularityAndLinearizingChart

private def coordDiffLinearMap {N : ℕ} (i j : Fin N) : (Fin N → ℝ) →ₗ[ℝ] ℝ where
  toFun x := x j - x i
  map_add' _ _ := by dsimp; ring
  map_smul' _ _ := by dsimp; ring

private theorem exists_weights_of_ker_le {N m : ℕ} {i' j' : Fin m → Fin N}
    (hred : IsMReducedTuple i' j') (φ : (Fin N → ℝ) →ₗ[ℝ] ℝ)
    (hle : LinearMap.ker (pairDiffLinearMap i' j') ≤ LinearMap.ker φ) :
    ∃ w : Fin m → ℝ, ∀ x : Fin N → ℝ, φ x = ∑ r : Fin m, w r * (x (j' r) - x (i' r)) := by
  let L := pairDiffLinearMap i' j'
  let q := L.quotKerEquivOfSurjective (surjective_reducedDiffLinearMap hred.1 hred.2)
  let ψ : (Fin m → ℝ) →ₗ[ℝ] ℝ := ((LinearMap.ker L).liftQ φ hle).comp q.symm.toLinearMap
  refine ⟨fun r ↦ ψ (Pi.single r 1), fun x ↦ ?_⟩
  have hψ : ψ (L x) = φ x := by
    change (LinearMap.ker L).liftQ φ hle (q.symm (L x)) = φ x
    rw [LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  rw [← hψ, pi_eq_sum_univ' (L x), map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [map_smul, smul_eq_mul, mul_comm, pairDiffLinearMap_apply]

section Regularity

variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace B] [ChartedSpace H B] {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Regularity bundle combining codimension-properness, pairwise graph transversality, and
regular-intersection tangent-space identities. -/
def IsOrderStrataRegular (I : ModelWithCorners ℝ E H) (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) : Prop :=
  IsCodimensionProper I idx₀ f a (Module.finrank ℝ E) ∧
  (∀ i j : Fin N, i ≠ j → IsTransverseSubmanifolds (I.prod 𝓘(ℝ))
    (perturbedSimplexGraph idx₀ f a i) (perturbedSimplexGraph idx₀ f a j)) ∧
  (∀ (m : ℕ) (i j : Fin m → Fin N),
    ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
      (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
  (∀ (m : ℕ) (i j : Fin m → Fin N),
    ∀ p ∈ ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r),
      Manifold.submanifoldTangentSubspace I
          (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p =
        ⨅ r, Manifold.submanifoldTangentSubspace I
          (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p)

/-- Unfolding definition of `IsOrderStrataRegular`. -/
theorem isOrderStrataRegular_def (I : ModelWithCorners ℝ E H)
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) (f : Finset V → B → ℝ) (a : Fin N → ℝ) :
    IsOrderStrataRegular I idx₀ f a ↔
      IsCodimensionProper I idx₀ f a (Module.finrank ℝ E) ∧
      (∀ i j : Fin N, i ≠ j → IsTransverseSubmanifolds (I.prod 𝓘(ℝ))
        (perturbedSimplexGraph idx₀ f a i) (perturbedSimplexGraph idx₀ f a j)) ∧
      (∀ (m : ℕ) (i j : Fin m → Fin N),
        ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
          (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
      (∀ (m : ℕ) (i j : Fin m → Fin N),
        ∀ p ∈ ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r),
          Manifold.submanifoldTangentSubspace I
              (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p =
            ⨅ r, Manifold.submanifoldTangentSubspace I
              (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p) := Iff.rfl

/-- Logical characterization of `IsOrderStrataRegular`. -/
theorem isOrderStrataRegular_iff {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ} :
    IsOrderStrataRegular I idx₀ f a ↔
      IsCodimensionProper I idx₀ f a (Module.finrank ℝ E) ∧
      (∀ i j : Fin N, i ≠ j → IsTransverseSubmanifolds (I.prod 𝓘(ℝ))
        (perturbedSimplexGraph idx₀ f a i) (perturbedSimplexGraph idx₀ f a j)) ∧
      (∀ (m : ℕ) (i j : Fin m → Fin N),
        ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
          (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r))) ∧
      (∀ (m : ℕ) (i j : Fin m → Fin N),
        ∀ p ∈ ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r),
          Manifold.submanifoldTangentSubspace I
              (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p =
            ⨅ r, Manifold.submanifoldTangentSubspace I
              (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p) := Iff.rfl

/-- Extract `IsCodimensionProper` from `IsOrderStrataRegular`. -/
theorem IsOrderStrataRegular.codimensionProper {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    (h : IsOrderStrataRegular I idx₀ f a) :
    IsCodimensionProper I idx₀ f a (Module.finrank ℝ E) := h.1

/-- Extract pairwise graph transversality from `IsOrderStrataRegular`. -/
theorem IsOrderStrataRegular.isTransverseSubmanifolds {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    (h : IsOrderStrataRegular I idx₀ f a) {i j : Fin N} (hij : i ≠ j) :
    IsTransverseSubmanifolds (I.prod 𝓘(ℝ))
      (perturbedSimplexGraph idx₀ f a i) (perturbedSimplexGraph idx₀ f a j) := h.2.1 i j hij

/-- Extract submanifold structure on arbitrary coincidence intersections. -/
theorem IsOrderStrataRegular.exists_isEmbeddedSubmanifold_iInter {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    (h : IsOrderStrataRegular I idx₀ f a) {m : ℕ} (i j : Fin m → Fin N) :
    ∃ d ≤ Module.finrank ℝ E, Manifold.IsEmbeddedSubmanifold I ∞ d
      (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) := h.2.2.1 m i j

/-- Extract the tangent-space intersection identity from `IsOrderStrataRegular`. -/
theorem IsOrderStrataRegular.submanifoldTangentSubspace_iInter {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    (h : IsOrderStrataRegular I idx₀ f a) {m : ℕ} (i j : Fin m → Fin N) {p : B}
    (hp : p ∈ ⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) :
    Manifold.submanifoldTangentSubspace I
        (⋂ r, perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p =
      ⨅ r, Manifold.submanifoldTangentSubspace I
        (perturbedCoincidenceLocus idx₀ f a (i r) (j r)) p := h.2.2.2 m i j p hp

/-- For almost every `a ∈ perturbationCone N`, `IsOrderStrataRegular I idx₀ f a` holds. -/
theorem ae_isOrderStrataRegular [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] [IsManifold I ∞ B] [CompactSpace B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ}
    (hf : IsSmoothFiltration I K f) :
    ∀ᵐ a ∂(MeasureTheory.volume.restrict (perturbationCone N)),
      IsOrderStrataRegular I idx₀ f a := by
  refine ((ae_isCodimensionProper idx₀ hf).and
    ((ae_manifolds_and_transverse_graphs idx₀ hf).and
      (ae_tangent_spaces_inter_coincidenceLocus idx₀ hf))).mono fun a ⟨h1, ⟨h2, _, _⟩, h34⟩ ↦
    isOrderStrataRegular_iff.2 ⟨h1, h2, fun m i j ↦ (h34 m i j).1,
      fun m i j p hp ↦ (h34 m i j).2 p hp⟩

private theorem shrink_ballChart
    {U₁ U₀ : Set B} (hU₁ : IsOpen U₁) (hU₀ : IsOpen U₀) {p : B} (hpU₁ : p ∈ U₁) (hpU₀ : p ∈ U₀)
    (φ₁ : U₁ ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
    (hφ₁p : (φ₁ ⟨p, hpU₁⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0) :
    ∃ (U : Set B) (hpU : p ∈ U) (δ : ℝ)
      (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1),
      IsOpen U ∧ U ⊆ U₁ ∧ U ⊆ U₀ ∧ 0 < δ ∧
      (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 ∧
      ∀ (q : U) (hq₁ : q.1 ∈ U₁),
        (φ q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) =
          δ⁻¹ • (φ₁ ⟨q.1, hq₁⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := by
  let E_n := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let Ball1 := Metric.ball (0 : E_n) 1
  have h0_mem : (0 : E_n) ∈ Ball1 := Metric.mem_ball_self zero_lt_one
  have hsymm0 : φ₁.symm ⟨0, h0_mem⟩ = ⟨p, hpU₁⟩ :=
    φ₁.injective (Subtype.ext (by simp [hφ₁p]))
  obtain ⟨W_amb, hW_amb_open, hW_amb_eq⟩ := isOpen_induced_iff.1
    ((hU₀.preimage continuous_subtype_val).preimage φ₁.symm.continuous)
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.isOpen_iff.1 (hW_amb_open.inter Metric.isOpen_ball) 0
    ⟨(Set.ext_iff.1 hW_amb_eq ⟨0, h0_mem⟩).2
      (by change (φ₁.symm ⟨0, h0_mem⟩).1 ∈ U₀; rw [hsymm0]; exact hpU₀), h0_mem⟩
  let V_sub : Set U₁ := φ₁ ⁻¹' {y : Ball1 | y.1 ∈ Metric.ball (0 : E_n) δ}
  let U : Set B := Subtype.val '' V_sub
  have hU_open : IsOpen U := hU₁.isOpenEmbedding_subtypeVal.isOpenMap V_sub
    ((Metric.isOpen_ball.preimage continuous_subtype_val).preimage φ₁.continuous)
  have hU_sub₁ : U ⊆ U₁ := by rintro _ ⟨q₁, -, rfl⟩; exact q₁.2
  have hU_sub₀ : U ⊆ U₀ := by
    rintro _ ⟨q₁, hq₁V, rfl⟩
    simpa only [mem_preimage, φ₁.symm_apply_apply] using
      (Set.ext_iff.1 hW_amb_eq (φ₁ q₁)).1 (hball_sub hq₁V).1
  have hpU : p ∈ U := ⟨⟨p, hpU₁⟩, by
    change (φ₁ ⟨p, hpU₁⟩).1 ∈ Metric.ball _ δ; rw [hφ₁p]; exact Metric.mem_ball_self hδ_pos, rfl⟩
  let toBall : U → Ball1 := fun q ↦ ⟨δ⁻¹ • (φ₁ ⟨q.1, hU_sub₁ q.2⟩).1, by
    rcases q.2 with ⟨q₁, hq₁V, hq₁eq⟩
    have hq_eq : (⟨q.1, hU_sub₁ q.2⟩ : U₁) = q₁ := Subtype.ext hq₁eq.symm
    have hlt : ‖(φ₁ ⟨q.1, hU_sub₁ q.2⟩).1‖ < δ := by
      have h' : (φ₁ q₁).1 ∈ Metric.ball (0 : E_n) δ := hq₁V
      rwa [← hq_eq, Metric.mem_ball, dist_zero_right] at h'
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hδ_pos.le)]
    exact (mul_lt_mul_of_pos_left hlt (inv_pos.2 hδ_pos)).trans_eq (inv_mul_cancel₀ hδ_pos.ne')⟩
  have hzδ_of : ∀ z : Ball1, δ • z.1 ∈ Metric.ball (0 : E_n) δ := fun z ↦ by
    have hz : ‖z.1‖ < 1 := by simpa only [dist_zero_right] using Metric.mem_ball.1 z.2
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg hδ_pos.le]; nlinarith
  let φ : U ≃ₜ Ball1 :=
    { toFun := toBall
      invFun := fun z ↦ ⟨(φ₁.symm ⟨δ • z.1, (hball_sub (hzδ_of z)).2⟩).1,
        ⟨φ₁.symm ⟨δ • z.1, (hball_sub (hzδ_of z)).2⟩, by
          change (φ₁ (φ₁.symm _)).1 ∈ Metric.ball _ δ
          rw [φ₁.apply_symm_apply]; exact hzδ_of z, rfl⟩⟩
      left_inv := fun q ↦ Subtype.ext <| by
        have h_eq : (⟨δ • (toBall q).1, (hball_sub (hzδ_of (toBall q))).2⟩ : Ball1) =
            φ₁ ⟨q.1, hU_sub₁ q.2⟩ := Subtype.ext <| by
          change δ • (δ⁻¹ • _) = _; rw [smul_smul, mul_inv_cancel₀ hδ_pos.ne', one_smul]
        simp only [h_eq, φ₁.symm_apply_apply]
      right_inv := fun z ↦ Subtype.ext <| by
        have h_eq : ∀ (x : U₁) (hx : x.1 ∈ U₁), (⟨x.1, hx⟩ : U₁) = x := fun _ _ ↦ Subtype.ext rfl
        dsimp only [toBall]; rw [h_eq (φ₁.symm _), φ₁.apply_symm_apply]
        change δ⁻¹ • (δ • z.1) = z.1; rw [smul_smul, inv_mul_cancel₀ hδ_pos.ne', one_smul]
      continuous_toFun := ((continuous_subtype_val.comp
        (φ₁.continuous.comp (continuous_subtype_val.subtype_mk _))).const_smul δ⁻¹).subtype_mk _
      continuous_invFun := (continuous_subtype_val.comp (φ₁.symm.continuous.comp
        ((continuous_subtype_val.const_smul δ).subtype_mk _))).subtype_mk _ }
  have hφ_eq (q : U) (hq₁ : q.1 ∈ U₁) : (φ q : E_n) = δ⁻¹ • (φ₁ ⟨q.1, hq₁⟩ : E_n) := rfl
  exact ⟨U, hpU, δ, φ, hU_open, hU_sub₁, hU_sub₀, hδ_pos,
    by rw [hφ_eq ⟨p, hpU⟩ hpU₁, hφ₁p, smul_zero], hφ_eq⟩

private theorem isEmbeddedSubmanifold_of_mem_reduced_aux {I : ModelWithCorners ℝ E H}
    {idx₀ : TauCeti.SetLike.Face K ≃ Fin N} {f : Finset V → B → ℝ} {a : Fin N → ℝ}
    {n m : ℕ} (hprop : IsCodimensionProper I idx₀ f a n) (_hm1 : 1 ≤ m) (hmn : m ≤ n)
    {S : Set B} (hS : S ∈ reducedIntersections idx₀ f a m) :
    Manifold.IsEmbeddedSubmanifold I ∞ (n - m) S :=
  hprop.1 (n - m) (by omega) S (by rwa [show n - (n - m) = m by omega])

/-- Simultaneous linearizing ball chart at `p : B`: under `IsSmoothFiltration` and
`IsOrderStrataRegular`, strict inequalities at `p` persist on `U` and every coincidence locus
containing `p` becomes the hyperplane `L i j (φ q) = 0` with strict halves `0 < L i j (φ q)`. -/
theorem exists_ballChart_coincidenceLocus [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] [IsManifold I ∞ B]
    (idx₀ : TauCeti.SetLike.Face K ≃ Fin N) {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f)
    {a : Fin N → ℝ} (hreg : IsOrderStrataRegular I idx₀ f a) (p : B) :
    ∃ (U : Set B) (hpU : p ∈ U)
      (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
      (L : Fin N → Fin N → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)),
      IsOpen U ∧
      (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 ∧
      (∀ i j : Fin N,
        perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
          perturbedFiltration idx₀ f a (idx₀.symm j).1 p → ∀ q : U,
        perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
          perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1) ∧
      (∀ i j : Fin N, p ∈ perturbedCoincidenceLocus idx₀ f a i j → ∀ q : U,
        (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 =
          perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ L i j (φ q) = 0) ∧
        (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
          perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ 0 < L i j (φ q))) := by
  classical
  let n := Module.finrank ℝ E
  let fa : Fin N → B → ℝ := fun k q ↦ perturbedFiltration idx₀ f a (idx₀.symm k).1 q
  have hfa_cont (k : Fin N) : Continuous (fa k) :=
    isContinuousFiltration_perturbedFiltration idx₀ hf.isContinuousFiltration a _ (idx₀.symm k).2
  have hfa_smooth (k : Fin N) : ContMDiff I 𝓘(ℝ) ∞ (fa k) :=
    isSmoothFiltration_perturbedFiltration idx₀ hf a _ (idx₀.symm k).2
  let U₀ : Set B := ⋂ (i : Fin N) (j : Fin N) (_ : fa i p < fa j p), {q : B | fa i q < fa j q}
  have hU₀_open : IsOpen U₀ := isOpen_iInter_of_finite fun _ ↦
    isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hfa_cont _) (hfa_cont _)
  have hpU₀ : p ∈ U₀ := by simp only [U₀, mem_iInter, mem_ofPred_eq]; exact fun _ _ h ↦ h
  let P_p : Finset (Fin N × Fin N) :=
    Finset.univ.filter fun ij ↦ ij.2 < ij.1 ∧ p ∈ perturbedCoincidenceLocus idx₀ f a ij.1 ij.2
  let e_p : Fin P_p.card ≃ P_p := P_p.equivFin.symm
  obtain ⟨m, i', j', _, hred', _, hker'⟩ := exists_isMReducedTuple_ker_eq (N := N) N P_p.card
    (fun t ↦ (e_p t).1.1) (fun t ↦ (e_p t).1.2)
    (fun t ↦ (Finset.mem_filter.1 (e_p t).2).2.1.ne') fun t ↦ ⟨(e_p t).1.1.2, (e_p t).1.2.2⟩
  have hp_inter : p ∈ ⋂ r : Fin m, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r) := by
    rw [iInter_perturbedCoincidenceLocus_eq_preimage_ker]
    change (fun k ↦ fa k p) ∈ LinearMap.ker (pairDiffLinearMap i' j')
    rw [hker', mem_ker_pairDiffLinearMap_iff,
      forall_equiv_subtype_iff e_p (fun ij ↦ fa ij.1 p = fa ij.2 p)]
    exact fun ij hij ↦ (Finset.mem_filter.1 hij).2.2
  have hmn : m ≤ n := le_of_not_gt fun hlt ↦ (Set.eq_empty_iff_forall_notMem.1
    (hreg.codimensionProper.2 m hlt _ ⟨i', j', hred', rfl⟩) p) hp_inter
  let u : B → (Fin m → ℝ) := fun q r ↦ fa (j' r) q - fa (i' r) q
  have hu_smooth : ContMDiff I 𝓘(ℝ, Fin m → ℝ) ∞ u := contMDiff_pi_module_iff.2 fun r ↦
    (contDiff_fst.sub contDiff_snd).contMDiff.comp
      ((hfa_smooth (j' r)).prodMk_space (hfa_smooth (i' r)))
  have hup : u p = 0 := funext fun r ↦
    sub_eq_zero.2 ((mem_perturbedCoincidenceLocus_iff idx₀ f a).1 (mem_iInter.1 hp_inter r)).symm
  have hsurj : Surjective (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p) := by
    by_cases hm0 : m = 0
    · subst hm0; intro _; exact ⟨0, funext fun r ↦ r.elim0⟩
    · have hfin_tan := (isEmbeddedSubmanifold_of_mem_reduced_aux hreg.codimensionProper
        (Nat.pos_of_ne_zero hm0) hmn ⟨i', j', hred', rfl⟩).finrank_submanifoldTangentSubspace
        (by simp : (1 : ℕ∞ω) ≤ ∞) hp_inter
      have hker_eq : LinearMap.ker (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p).toLinearMap =
          Manifold.submanifoldTangentSubspace I
            (⋂ r, perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) p := by
        rw [hreg.submanifoldTangentSubspace_iInter i' j' hp_inter]
        have hu_mdiff := (hu_smooth p).mdifferentiableAt (by simp)
        have hcoord (r : Fin m) :
            Manifold.submanifoldTangentSubspace I
                (perturbedCoincidenceLocus idx₀ f a (i' r) (j' r)) p =
              LinearMap.ker (mfderiv I 𝓘(ℝ) (fun q ↦ u q r) p).toLinearMap := by
          have hpre_r : (fun q ↦ u q r) ⁻¹' {0} =
              perturbedCoincidenceLocus idx₀ f a (i' r) (j' r) := by
            ext q; simp only [u, mem_preimage, mem_singleton_iff,
              mem_perturbedCoincidenceLocus_iff, fa]
            rw [sub_eq_zero, eq_comm]
          rw [← hpre_r]
          exact Manifold.submanifoldTangentSubspace_preimage_regularValue (by simp)
            ((contDiff_fst.sub contDiff_snd).contMDiff.comp
              ((hfa_smooth (j' r)).prodMk_space (hfa_smooth (i' r))))
            BoundarylessManifold.isInteriorPoint
            ((isTransverseSubmanifolds_functionGraph_iff (hfa_smooth (j' r))
              (hfa_smooth (i' r))).1 (hreg.isTransverseSubmanifolds (hred'.2 r).ne))
            (hpre_r.symm ▸ mem_iInter.1 hp_inter r)
        simp_rw [hcoord]; ext v
        simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_iInf]
        refine ⟨fun hv r ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p r)).injective ?_,
          fun hv ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) (u p)).injective ?_⟩
        · have hv0 : mvfderiv I u p v = 0 := by rw [mvfderiv_apply_eq_mfderiv_apply, hv]; rfl
          rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply,
            TauCeti.mvfderiv_apply hu_mdiff r, ContinuousLinearMap.comp_apply, hv0, map_zero]
        · rw [map_zero, NormedSpace.fromTangentSpace_apply, ← mvfderiv_apply_eq_mfderiv_apply]
          ext r; have hr' : mvfderiv I (fun q ↦ u q r) p v = 0 := by
            rw [mvfderiv_apply_eq_mfderiv_apply, hv r]; rfl
          rwa [TauCeti.mvfderiv_apply hu_mdiff r, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply] at hr'
      have hrn :=
        LinearMap.finrank_range_add_finrank_ker (mfderiv I 𝓘(ℝ, Fin m → ℝ) u p).toLinearMap
      rw [hker_eq, hfin_tan, show Module.finrank ℝ (TangentSpace I p) = n from rfl] at hrn
      exact LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
        (by rw [show Module.finrank ℝ (TangentSpace 𝓘(ℝ, Fin m → ℝ) (u p)) = m from
          Module.finrank_fin_fun ℝ]; omega))
  obtain ⟨U₁, hpU₁, _, φ₁, hU₁_open, _, hφ₁_p, _, hφ₁_equiv⟩ :=
    exists_localLinearizingBallChart hmn hu_smooth hup hsurj
  obtain ⟨U, hpU, δ, φ, hU_open, hU_sub₁, hU_sub₀, hδ_pos, hφ_p, hφ_eq⟩ :=
    shrink_ballChart hU₁_open hU₀_open hpU₁ hpU₀ φ₁ hφ₁_p
  have hker_sub (i j : Fin N) (hpij : p ∈ perturbedCoincidenceLocus idx₀ f a i j) :
      LinearMap.ker (pairDiffLinearMap i' j') ≤ LinearMap.ker (coordDiffLinearMap i j) := by
    intro x hx; rw [hker', mem_ker_pairDiffLinearMap_iff,
      forall_equiv_subtype_iff e_p (fun ab ↦ x ab.1 = x ab.2)] at hx
    change x j - x i = 0; rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hx (j, i) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hij,
        (perturbedCoincidenceLocus_comm idx₀ f a i j) ▸ hpij⟩), sub_self]
    · exact sub_self _
    · rw [hx (i, j) (Finset.mem_filter.2 ⟨Finset.mem_univ _, hji, hpij⟩), sub_self]
  let w_ij : Fin N → Fin N → (Fin m → ℝ) := fun i j ↦
    if hpij : p ∈ perturbedCoincidenceLocus idx₀ f a i j then
      (exists_weights_of_ker_le hred' (coordDiffLinearMap i j) (hker_sub i j hpij)).choose
    else 0
  refine ⟨U, hpU, φ, fun i j ↦ firstCoordLinearFunctional hmn (w_ij i j), hU_open, hφ_p,
    fun i j hij q ↦ ?_, fun i j hpij q ↦ ?_⟩
  · have hq₀ := hU_sub₀ q.2; simp only [U₀, mem_iInter, mem_ofPred_eq] at hq₀; exact hq₀ i j hij
  have hw_eq : w_ij i j = (exists_weights_of_ker_le hred' (coordDiffLinearMap i j)
      (hker_sub i j hpij)).choose := dite_eq_left hpij
  have hsum_eq : fa j q.1 - fa i q.1 = ∑ r : Fin m, w_ij i j r * u q.1 r := by
    rw [hw_eq]; exact (exists_weights_of_ker_le hred' (coordDiffLinearMap i j)
      (hker_sub i j hpij)).choose_spec (fun k ↦ fa k q.1)
  have hq₁ : q.1 ∈ U₁ := hU_sub₁ q.2
  have hL_scale : firstCoordLinearFunctional hmn (w_ij i j) (φ q) =
      δ⁻¹ * firstCoordLinearFunctional hmn (w_ij i j) (φ₁ ⟨q.1, hq₁⟩) := by
    rw [hφ_eq q hq₁, map_smul, smul_eq_mul]
  have hequiv := hφ₁_equiv ⟨q.1, hq₁⟩ (w_ij i j)
  rw [← hsum_eq] at hequiv; rw [hL_scale]
  have hδ_inv_pos : 0 < δ⁻¹ := inv_pos.2 hδ_pos; refine ⟨?_, ?_⟩
  · rw [sub_eq_zero, eq_comm] at hequiv
    exact hequiv.1.trans ⟨fun h0 ↦ by rw [h0, mul_zero],
      fun h0 ↦ (mul_eq_zero.1 h0).resolve_left hδ_inv_pos.ne'⟩
  · rw [sub_pos] at hequiv
    exact hequiv.2.trans ⟨fun hpos ↦ mul_pos hδ_inv_pos hpos,
      fun hpos ↦ pos_of_mul_pos_right hpos hδ_inv_pos.le⟩

end Regularity

section BallChartOrderLocus

variable {E B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace B]
  {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Ball-chart cone characterization for a fixed chart `(U, φ, L)` satisfying the conclusion of
`exists_ballChart_coincidenceLocus`, when `prec` is a strict weak order compatible with `p`. -/
theorem ballChart_orderLocus_eq_cone (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {p : B} {U : Set B}
    {φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1}
    {L : Fin N → Fin N → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)}
    (hU_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → ∀ q : U,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1)
    (hU_eq : ∀ i j : Fin N, p ∈ perturbedCoincidenceLocus idx₀ f a i j → ∀ q : U,
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 =
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ L i j (φ q) = 0) ∧
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ 0 < L i j (φ q)))
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hsw : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec)
    (hcompat_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → prec (idx₀.symm i) (idx₀.symm j))
    (hcompat_incomp : ∀ i j : Fin N,
      ¬ prec (idx₀.symm i) (idx₀.symm j) → ¬ prec (idx₀.symm j) (idx₀.symm i) →
      p ∈ perturbedCoincidenceLocus idx₀ f a i j) :
    let ι := {ij : Fin N × Fin N //
      ¬ prec (idx₀.symm ij.1) (idx₀.symm ij.2) ∧ ¬ prec (idx₀.symm ij.2) (idx₀.symm ij.1)}
    let κ := {ij : Fin N × Fin N //
      p ∈ perturbedCoincidenceLocus idx₀ f a ij.1 ij.2 ∧ prec (idx₀.symm ij.1) (idx₀.symm ij.2)}
    let α : ι → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) := fun ij ↦ L ij.1.1 ij.1.2
    let β : κ → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ) := fun ij ↦ L ij.1.1 ij.1.2
    (∀ q : U, q.1 ∈ orderLocus idx₀ f a prec ↔
      (∀ e : ι, α e (φ q) = 0) ∧ (∀ s : κ, 0 < β s (φ q))) ∧
    (Subtype.val ∘ φ.symm) ''
      {x : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 |
        x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ∧
        (∀ e : ι, α e x.1 = 0) ∧ (∀ s : κ, 0 < β s x.1)} = orderLocus idx₀ f a prec ∩ U := by
  intro ι κ α β
  have hasym : ∀ σ τ : TauCeti.SetLike.Face K, prec σ τ → ¬ prec τ σ := fun σ τ h₁ h₂ ↦
    hsw.irrefl σ (hsw.trans σ τ σ h₁ h₂)
  have hiff : ∀ q : U, q.1 ∈ orderLocus idx₀ f a prec ↔
      (∀ e : ι, α e (φ q) = 0) ∧ (∀ s : κ, 0 < β s (φ q)) := fun q ↦ by
    rw [mem_orderLocus_iff_lt_and_eq]
    refine ⟨fun ⟨hlt, heq⟩ ↦ ⟨fun ⟨⟨i, j⟩, h1, h2⟩ ↦
        ((hU_eq i j (hcompat_incomp i j h1 h2) q).1).1 (heq _ _ h1 h2),
        fun ⟨⟨i, j⟩, hpij, hprec⟩ ↦ ((hU_eq i j hpij q).2).1 (hlt _ _ hprec)⟩,
      fun ⟨hα, hβ⟩ ↦ ⟨fun σ τ hστ ↦ ?_, fun σ τ h1 h2 ↦ ?_⟩⟩
    · obtain ⟨i, rfl⟩ := idx₀.symm.surjective σ; obtain ⟨j, rfl⟩ := idx₀.symm.surjective τ
      rcases lt_trichotomy (perturbedFiltration idx₀ f a (idx₀.symm i).1 p)
          (perturbedFiltration idx₀ f a (idx₀.symm j).1 p) with hlt | heq | hgt
      · exact hU_lt i j hlt q
      · exact ((hU_eq i j heq q).2).2 (hβ ⟨(i, j), heq, hστ⟩)
      · exact (hasym _ _ hστ (hcompat_lt j i hgt)).elim
    · obtain ⟨i, rfl⟩ := idx₀.symm.surjective σ; obtain ⟨j, rfl⟩ := idx₀.symm.surjective τ
      exact ((hU_eq i j (hcompat_incomp i j h1 h2) q).1).2 (hα ⟨(i, j), h1, h2⟩)
  refine ⟨hiff, ?_⟩
  ext z; simp only [mem_image, mem_ofPred_eq, Function.comp_apply, mem_inter_iff]
  exact ⟨fun ⟨x, ⟨_, hxα, hxβ⟩, hzx⟩ ↦
      hzx ▸ ⟨(hiff (φ.symm x)).2 (by simpa using ⟨hxα, hxβ⟩), (φ.symm x).2⟩,
    fun ⟨hzZ, hzU⟩ ↦ ⟨φ ⟨z, hzU⟩, ⟨(φ ⟨z, hzU⟩).2, (hiff ⟨z, hzU⟩).1 hzZ⟩, by simp⟩⟩

private theorem orderLocus_ballChart_props_aux (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {p : B} {U : Set B}
    {φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1}
    {L : Fin N → Fin N → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)}
    (hU_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → ∀ q : U,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1)
    (hU_eq : ∀ i j : Fin N, p ∈ perturbedCoincidenceLocus idx₀ f a i j → ∀ q : U,
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 =
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ L i j (φ q) = 0) ∧
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ 0 < L i j (φ q)))
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hne : (orderLocus idx₀ f a prec ∩ U).Nonempty) :
    IsPathConnected (orderLocus idx₀ f a prec ∩ U) ∧
      ∀ (hpU : p ∈ U), (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 →
        p ∈ closure (orderLocus idx₀ f a prec) := by
  obtain ⟨q₀, hq₀Z, hq₀U⟩ := hne
  have hsw : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec :=
    (mem_orderLocus_iff.1 hq₀Z) ▸ isStrictWeakOrder_simplexOrder K _
  have hcompat_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → prec (idx₀.symm i) (idx₀.symm j) :=
    fun i j hlt ↦ (congrFun (congrFun (mem_orderLocus_iff.1 hq₀Z) (idx₀.symm i)) (idx₀.symm j)) ▸
      hU_lt i j hlt ⟨q₀, hq₀U⟩
  have hcompat_incomp : ∀ i j : Fin N,
      ¬ prec (idx₀.symm i) (idx₀.symm j) → ¬ prec (idx₀.symm j) (idx₀.symm i) →
      p ∈ perturbedCoincidenceLocus idx₀ f a i j := fun i j h1 h2 ↦ by
    by_contra hpij
    exact (lt_or_gt_of_ne hpij).elim (fun h ↦ h1 (hcompat_lt i j h)) fun h ↦ h2 (hcompat_lt j i h)
  obtain ⟨hiff, himg⟩ :=
    ballChart_orderLocus_eq_cone idx₀ f a hU_lt hU_eq hsw hcompat_lt hcompat_incomp
  let E_n := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let ι := {ij : Fin N × Fin N //
    ¬ prec (idx₀.symm ij.1) (idx₀.symm ij.2) ∧ ¬ prec (idx₀.symm ij.2) (idx₀.symm ij.1)}
  let κ := {ij : Fin N × Fin N //
    p ∈ perturbedCoincidenceLocus idx₀ f a ij.1 ij.2 ∧ prec (idx₀.symm ij.1) (idx₀.symm ij.2)}
  let α : ι → (E_n →L[ℝ] ℝ) := fun ij ↦ L ij.1.1 ij.1.2
  let β : κ → (E_n →L[ℝ] ℝ) := fun ij ↦ L ij.1.1 ij.1.2
  let C_amb : Set E_n := {x | x ∈ Metric.ball 0 1 ∧ (∀ e : ι, α e x = 0) ∧ (∀ s : κ, 0 < β s x)}
  have hC_ne : C_amb.Nonempty := ⟨(φ ⟨q₀, hq₀U⟩).1, (φ ⟨q₀, hq₀U⟩).2, (hiff ⟨q₀, hq₀U⟩).1 hq₀Z⟩
  refine ⟨?_, fun hpU hφp ↦ ?_⟩
  · obtain ⟨x₀, hx₀C, hpath⟩ := isPathConnected_ball_inter_hyperplanes_halfspaces α β hC_ne
    have hC_ball : IsPathConnected ((Subtype.val : Metric.ball (0 : E_n) 1 → _) ⁻¹' C_amb) :=
      ⟨⟨x₀, hx₀C.1⟩, hx₀C, fun y hy ↦ (hpath hy).elim fun γ hγ ↦
        ⟨⟨⟨fun t ↦ ⟨γ t, (hγ t).1⟩, continuous_induced_rng.2 γ.continuous⟩,
          Subtype.ext γ.source, Subtype.ext γ.target⟩, fun t ↦ hγ t⟩⟩
    exact himg ▸ hC_ball.image' (continuous_subtype_val.comp φ.symm.continuous).continuousOn
  · rw [mem_closure_iff]; intro W hW_open hpW
    obtain ⟨W_amb, hW_amb_open, hW_amb_eq⟩ := isOpen_induced_iff.1
      ((hW_open.preimage continuous_subtype_val).preimage φ.symm.continuous)
    have h0_ball : (0 : E_n) ∈ Metric.ball 0 1 := Metric.mem_ball_self zero_lt_one
    have hsymm0 : φ.symm ⟨0, h0_ball⟩ = ⟨p, hpU⟩ := φ.injective (Subtype.ext (by simp [hφp]))
    obtain ⟨x, hxW_amb, hxC⟩ := mem_closure_iff.1
      (zero_mem_closure_ball_inter_hyperplanes_halfspaces α β hC_ne) W_amb hW_amb_open
      ((Set.ext_iff.1 hW_amb_eq ⟨0, h0_ball⟩).2
        (by change (φ.symm ⟨0, h0_ball⟩).1 ∈ W; rw [hsymm0]; exact hpW))
    exact ⟨(φ.symm ⟨x, hxC.1⟩).1, (Set.ext_iff.1 hW_amb_eq ⟨x, hxC.1⟩).1 hxW_amb,
      (hiff (φ.symm ⟨x, hxC.1⟩)).2 (by simpa only [φ.apply_symm_apply] using hxC.2)⟩

/-- On any ball chart `(U, φ, L)` from `exists_ballChart_coincidenceLocus`, if
`orderLocus idx₀ f a prec ∩ U` is nonempty, then it is path-connected. -/
theorem isPathConnected_orderLocus_inter_of_ballChart (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {p : B} {U : Set B}
    {φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1}
    {L : Fin N → Fin N → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)}
    (hU_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → ∀ q : U,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1)
    (hU_eq : ∀ i j : Fin N, p ∈ perturbedCoincidenceLocus idx₀ f a i j → ∀ q : U,
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 =
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ L i j (φ q) = 0) ∧
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ 0 < L i j (φ q)))
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hne : (orderLocus idx₀ f a prec ∩ U).Nonempty) :
    IsPathConnected (orderLocus idx₀ f a prec ∩ U) :=
  (orderLocus_ballChart_props_aux idx₀ f a hU_lt hU_eq hne).1

/-- On any ball chart `(U, φ, L)` from `exists_ballChart_coincidenceLocus`, if
`orderLocus idx₀ f a prec ∩ U` is nonempty and `(φ ⟨p, hpU⟩).1 = 0`, then
`p ∈ closure (orderLocus idx₀ f a prec)`. -/
theorem mem_closure_orderLocus_of_ballChart (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    (f : Finset V → B → ℝ) (a : Fin N → ℝ) {p : B} {U : Set B} {hpU : p ∈ U}
    {φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1}
    {L : Fin N → Fin N → (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)}
    (hφp : (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0)
    (hU_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → ∀ q : U,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1)
    (hU_eq : ∀ i j : Fin N, p ∈ perturbedCoincidenceLocus idx₀ f a i j → ∀ q : U,
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 =
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ L i j (φ q) = 0) ∧
      (perturbedFiltration idx₀ f a (idx₀.symm i).1 q.1 <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 q.1 ↔ 0 < L i j (φ q)))
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hne : (orderLocus idx₀ f a prec ∩ U).Nonempty) :
    p ∈ closure (orderLocus idx₀ f a prec) :=
  (orderLocus_ballChart_props_aux idx₀ f a hU_lt hU_eq hne).2 hpU hφp

end BallChartOrderLocus

section FinalStrataLemmas

variable {E H B V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold I ∞ B] {N : ℕ} {K : PreAbstractSimplicialComplex V}

/-- Existence of a linearizing ball chart representing `orderLocus idx₀ f a prec ∩ U` as a
hyperplane/half-space cone whenever `prec` is a strict weak order compatible with `p`. -/
theorem exists_ballChart_orderLocus_eq_cone (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) (p : B)
    {prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop}
    (hsw : IsStrictWeakOrder (TauCeti.SetLike.Face K) prec)
    (hcompat_lt : ∀ i j : Fin N,
      perturbedFiltration idx₀ f a (idx₀.symm i).1 p <
        perturbedFiltration idx₀ f a (idx₀.symm j).1 p → prec (idx₀.symm i) (idx₀.symm j))
    (hcompat_incomp : ∀ i j : Fin N,
      ¬ prec (idx₀.symm i) (idx₀.symm j) → ¬ prec (idx₀.symm j) (idx₀.symm i) →
      p ∈ perturbedCoincidenceLocus idx₀ f a i j) :
    ∃ (U : Set B) (hpU : p ∈ U)
      (φ : U ≃ₜ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1)
      (ι κ : Type) (α : ι → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ)
      (β : κ → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] ℝ),
      IsOpen U ∧
      (φ ⟨p, hpU⟩ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) = 0 ∧
      (Subtype.val ∘ φ.symm) ''
        {x : Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 |
          x.1 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1 ∧
          (∀ e : ι, α e x.1 = 0) ∧ (∀ s : κ, 0 < β s x.1)} = orderLocus idx₀ f a prec ∩ U ∧
      ((orderLocus idx₀ f a prec ∩ U).Nonempty →
        IsPathConnected (orderLocus idx₀ f a prec ∩ U) ∧
        p ∈ closure (orderLocus idx₀ f a prec)) := by
  obtain ⟨U, hpU, φ, L, hU_open, hφp, hU_lt, hU_eq⟩ :=
    exists_ballChart_coincidenceLocus idx₀ hf hreg p
  obtain ⟨_, hcone⟩ :=
    ballChart_orderLocus_eq_cone idx₀ f a hU_lt hU_eq hsw hcompat_lt hcompat_incomp
  let ι := {ij : Fin N × Fin N //
    ¬ prec (idx₀.symm ij.1) (idx₀.symm ij.2) ∧ ¬ prec (idx₀.symm ij.2) (idx₀.symm ij.1)}
  let κ := {ij : Fin N × Fin N //
    p ∈ perturbedCoincidenceLocus idx₀ f a ij.1 ij.2 ∧ prec (idx₀.symm ij.1) (idx₀.symm ij.2)}
  exact ⟨U, hpU, φ, ι, κ, fun ij ↦ L ij.1.1 ij.1.2, fun ij ↦ L ij.1.1 ij.1.2,
    hU_open, hφp, hcone, fun hne ↦
      ⟨isPathConnected_orderLocus_inter_of_ballChart idx₀ f a hU_lt hU_eq hne,
       mem_closure_orderLocus_of_ballChart idx₀ f a hφp hU_lt hU_eq hne⟩⟩

/-- Local uniqueness on order loci: for every `prec` and `p : B`, under `IsSmoothFiltration` and
`IsOrderStrataRegular`, there exists an open neighborhood `U` of `p` meeting at most one stratum
`Y ∈ genericStrata idx₀ f a (finrank ℝ E)` contained in `orderLocus idx₀ f a prec`. -/
theorem exists_open_nhds_subsingleton_orderLocus_strata (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a)
    (prec : TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop) (p : B) :
    ∃ U : Set B, IsOpen U ∧ p ∈ U ∧
      {Y : Set B | Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E) ∧
        Y ⊆ orderLocus idx₀ f a prec ∧ (Y ∩ U).Nonempty}.Subsingleton := by
  let n := Module.finrank ℝ E
  obtain ⟨U, hpU, _, _, hU_open, _, hU_lt, hU_eq⟩ :=
    exists_ballChart_coincidenceLocus idx₀ hf hreg p
  refine ⟨U, hU_open, hpU, fun Y₁ ⟨hY₁_gen, hY₁_sub, ⟨y₁, hy₁Y₁, hy₁U⟩⟩
      Y₂ ⟨hY₂_gen, hY₂_sub, ⟨y₂, hy₂Y₂, hy₂U⟩⟩ ↦ ?_⟩
  have hpath := isPathConnected_orderLocus_inter_of_ballChart idx₀ f a hU_lt hU_eq
    ⟨y₁, hY₁_sub hy₁Y₁, hy₁U⟩
  obtain ⟨m₀, hm₀⟩ := exists_orderLocus_subset_diffSkeleton idx₀ f a n prec
  have hZU_sub : orderLocus idx₀ f a prec ∩ U ⊆ diffSkeleton (genericSkeleton idx₀ f a n) m₀ :=
    Set.inter_subset_left.trans hm₀
  rcases mem_genericStrata_iff.1 hY₁_gen with ⟨m₁, x₁, _, rfl⟩
  obtain rfl : m₁ = m₀ := by
    have hmono := genericSkeleton_mono idx₀ f a n
    by_contra hne; rcases lt_or_gt_of_ne hne with h | h
    · exact Set.disjoint_left.1 (disjoint_diffSkeleton_of_lt hmono h)
        (connectedComponentIn_subset _ _ hy₁Y₁) (hZU_sub ⟨hY₁_sub hy₁Y₁, hy₁U⟩)
    · exact Set.disjoint_left.1 (disjoint_diffSkeleton_of_lt hmono h)
        (hZU_sub ⟨hY₁_sub hy₁Y₁, hy₁U⟩) (connectedComponentIn_subset _ _ hy₁Y₁)
  have hy₂_in_Y₁ : y₂ ∈ connectedComponentIn (diffSkeleton (genericSkeleton idx₀ f a n) m₁) x₁ :=
    (connectedComponentIn_eq hy₁Y₁) ▸ hpath.isConnected.isPreconnected.subset_connectedComponentIn
      ⟨hY₁_sub hy₁Y₁, hy₁U⟩ hZU_sub ⟨hY₂_sub hy₂Y₂, hy₂U⟩
  by_contra hne; exact Set.disjoint_left.1
    (pairwiseDisjoint_genericStrata idx₀ f a n hY₁_gen hY₂_gen hne) hy₂_in_Y₁ hy₂Y₂

/-- Local finiteness of generic strata: under `IsSmoothFiltration` and `IsOrderStrataRegular`,
`genericStrata idx₀ f a (finrank ℝ E)` is locally finite in `B`. -/
theorem locallyFinite_genericStrata (idx₀ : TauCeti.SetLike.Face K ≃ Fin N)
    {f : Finset V → B → ℝ} (hf : IsSmoothFiltration I K f) {a : Fin N → ℝ}
    (hreg : IsOrderStrataRegular I idx₀ f a) :
    LocallyFinite
      (fun Y : {Y : Set B // Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E)} ↦ Y.1) := by
  classical
  intro p; have : Finite (TauCeti.SetLike.Face K) := Finite.of_equiv _ idx₀.symm
  let Rel := TauCeti.SetLike.Face K → TauCeti.SetLike.Face K → Prop
  choose U_prec hU_open hpU hsub using
    fun prec : Rel ↦ exists_open_nhds_subsingleton_orderLocus_strata idx₀ hf hreg prec p
  let U : Set B := ⋂ prec : Rel, U_prec prec
  let precOf : {Y : Set B // Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E)} → Rel := fun Y ↦
    (simplexOrder_eq_on_genericStratum idx₀ hf.isContinuousFiltration hreg.codimensionProper
      Y.2).choose
  have hsub_precOf : ∀ Y : {Y : Set B // Y ∈ genericStrata idx₀ f a (Module.finrank ℝ E)},
      Y.1 ⊆ orderLocus idx₀ f a (precOf Y) := fun Y y hyY ↦
    (simplexOrder_eq_on_genericStratum idx₀ hf.isContinuousFiltration hreg.codimensionProper
      Y.2).choose_spec y hyY
  exact ⟨U, (isOpen_iInter_of_finite hU_open).mem_nhds (mem_iInter.2 hpU),
    Set.Finite.of_finite_image (Set.toFinite (precOf '' _))
      fun Y₁ ⟨y₁, hy₁Y, hy₁U⟩ Y₂ ⟨y₂, hy₂Y, hy₂U⟩ hEq ↦
        Subtype.ext (hsub (precOf Y₁) ⟨Y₁.2, hsub_precOf Y₁, ⟨y₁, hy₁Y, mem_iInter.1 hy₁U _⟩⟩
          ⟨Y₂.2, hEq ▸ hsub_precOf Y₂, ⟨y₂, hy₂Y, mem_iInter.1 hy₂U _⟩⟩)⟩

end FinalStrataLemmas

end RegularityAndLinearizingChart

end Papers.arxiv_2210_05124

end

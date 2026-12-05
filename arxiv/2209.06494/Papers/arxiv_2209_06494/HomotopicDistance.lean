module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyed Abolfazl Aghili, Hanieh Mirebrahimi,
   Ameneh Babaee, "On the Targeted Complexity of a Map", arXiv:2209.06494 (v1),
   https://arxiv.org/abs/2209.06494. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Topology.Homotopy.SectionalCategory
public import PaperLib.Topology.Homotopy.HomotopicDistance

import Mathlib.Topology.UrysohnsLemma

/-!
# Higher Homotopic Distance and Product Inequalities on Normal Spaces

This module provides the paper-facing API for the higher homotopic distance
$D(f_0, \ldots, f_{m-1})$ of Macías-Virgós and Mosquera-Lois and Borat and Vergili by reusing the
canonical definitions and calculus from `PaperLib.Topology.Homotopy.HomotopicDistance`
(`TauCeti.HigherHomotopicCover`, `TauCeti.homotopicDistanceCount`, `TauCeti.homotopicDistance`,
`TauCeti.binaryHomotopicDistance`), together with sharpened product inequalities for both homotopic
distance and Schwarz sectional category assuming only individual factor normality
(`[NormalSpace X] [NormalSpace Z]` and `[NormalSpace B] [NormalSpace B']`), and the
Lusternik--Schnirelmann category $\mathrm{cat}(f)$ of a continuous map.

## Main declarations

- `Papers.arxiv_2209_06494.HomotopicDistanceCover`,
  `Papers.arxiv_2209_06494.homotopicDistanceCount`,
  `Papers.arxiv_2209_06494.homotopicDistance`,
  `Papers.arxiv_2209_06494.homotopicDistance₂`: canonical abbreviations recalling
  `TauCeti.HigherHomotopicCover`, `TauCeti.homotopicDistanceCount`, `TauCeti.homotopicDistance`,
  and `TauCeti.binaryHomotopicDistance`, together with Section 2 characterization and calculus
  theorems (`homotopicDistance_congr_homotopic`, `homotopicDistance_comp_left_le`,
  `homotopicDistance_comp_right_le`, `homotopicDistance_reindex_le`,
  `homotopicDistance_castSucc_le`).
- `Papers.arxiv_2209_06494.homotopicDistance_prodMap_le`,
  `Papers.arxiv_2209_06494.sectionalCategory_prodMap_le`: product subadditivity for homotopic
  distance under `[NormalSpace X] [NormalSpace Z]` and for Schwarz sectional category under
  `[NormalSpace B] [NormalSpace B']`, via Urysohn's lemma on each factor and pairwise-disjoint
  threshold covers.
- `Papers.arxiv_2209_06494.lsCategoryMap`: normalized Lusternik--Schnirelmann category
  $\mathrm{cat}(f)$ of a continuous map $f : C(X, Y)$.

## Source correspondence

- Specification file: `arxiv.tex` (`arXiv:2209.06494v1`):
- Section 2 (, lines 238--255): `homotopicDistance`, `homotopicDistance₂`,
  `homotopicDistance_comp_left_le`.
- Section 3 (line 327) & Section 5 (line 595): `sectionalCategory_prodMap_le`.
- Section 4 (lines 392--397): `lsCategoryMap`.
- Section 6 (lines 612--626, 689--705): `homotopicDistance_congr_homotopic`,
  `homotopicDistance_prodMap_le`, `homotopicDistance_reindex_le`.
-/

public section

open Set ContinuousMap TopologicalSpace Topology
open scoped unitInterval Function

namespace Papers.arxiv_2209_06494

/-! ### 1. Higher Homotopic Distance -/

section HomotopicDistance

/-- An open cover of `X` of size `k` witnessing local homotopies among a family of continuous
maps `f : ι → C(X, Y)`: on each open set `opens i`, any two maps `f a` and `f b` restrict to
homotopic maps. -/
public abbrev HomotopicDistanceCover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {ι : Type*} (f : ι → C(X, Y)) (k : ℕ) : Type _ :=
  TauCeti.HigherHomotopicCover f univ k

section Definitions

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {ι : Type*}

/-- Unnormalized homotopic-distance cover count `D_0(f) ∈ ℕ∞`: the least size `k : ℕ` of an open
cover of `X` on each member of which all maps `f a` are pairwise homotopic, or `⊤` if none
exists. -/
public noncomputable abbrev homotopicDistanceCount (f : ι → C(X, Y)) : ℕ∞ :=
  TauCeti.homotopicDistanceCount f univ

/-- Definitional unfolding of `homotopicDistanceCount`. -/
theorem homotopicDistanceCount_def (f : ι → C(X, Y)) :
    homotopicDistanceCount f = ⨅ (k : ℕ) (_ : Nonempty (HomotopicDistanceCover f k)), (k : ℕ∞) :=
  TauCeti.homotopicDistanceCount_def f univ

/-- Normalized higher homotopic distance `D(f) := homotopicDistanceCount f - 1 ∈ ℕ∞`. -/
public noncomputable abbrev homotopicDistance (f : ι → C(X, Y)) : ℕ∞ :=
  TauCeti.homotopicDistance f

/-- Definitional unfolding of `homotopicDistance`. -/
theorem homotopicDistance_def (f : ι → C(X, Y)) :
    homotopicDistance f = homotopicDistanceCount f - 1 :=
  TauCeti.homotopicDistance_def f

/-- Normalized homotopic distance `D(f, g) ∈ ℕ∞` between two continuous maps `f, g : C(X, Y)`. -/
public noncomputable abbrev homotopicDistance₂ (f g : C(X, Y)) : ℕ∞ :=
  TauCeti.binaryHomotopicDistance f g

/-- Definitional unfolding of `homotopicDistance₂`. -/
theorem homotopicDistance₂_def (f g : C(X, Y)) :
    homotopicDistance₂ f g = homotopicDistance (fun b : Bool ↦ cond b g f) :=
  rfl

/-- Inequality characterization `homotopicDistance f ≤ n ↔ homotopicDistanceCount f ≤ n + 1`. -/
theorem homotopicDistance_le_iff {f : ι → C(X, Y)} {n : ℕ∞} :
    homotopicDistance f ≤ n ↔ homotopicDistanceCount f ≤ n + 1 :=
  TauCeti.homotopicDistance_le_iff

/-- On an empty space `X`, `homotopicDistance f = 0`. -/
theorem homotopicDistance_of_isEmpty [IsEmpty X] (f : ι → C(X, Y)) :
    homotopicDistance f = 0 :=
  TauCeti.homotopicDistance_of_isEmpty f

/-- `homotopicDistance f = ⊤` holds if and only if no finite cover exists. -/
theorem homotopicDistance_eq_top_iff {f : ι → C(X, Y)} :
    homotopicDistance f = ⊤ ↔ homotopicDistanceCount f = ⊤ :=
  TauCeti.homotopicDistance_eq_top_iff

/-- `homotopicDistance f = 0` holds if and only if all maps `f a` are pairwise homotopic. -/
theorem homotopicDistance_eq_zero_iff {f : ι → C(X, Y)} :
    homotopicDistance f = 0 ↔ ∀ a b : ι, (f a).Homotopic (f b) :=
  TauCeti.homotopicDistance_eq_zero_iff

/-- `homotopicDistance₂ f g = 0` holds if and only if `f` and `g` are homotopic. -/
theorem homotopicDistance₂_eq_zero_iff {f g : C(X, Y)} :
    homotopicDistance₂ f g = 0 ↔ f.Homotopic g :=
  TauCeti.binaryHomotopicDistance_eq_zero_iff_homotopic f g

/-- Symmetry of binary homotopic distance: `D(f, g) = D(g, f)`. -/
theorem homotopicDistance₂_comm (f g : C(X, Y)) :
    homotopicDistance₂ f g = homotopicDistance₂ g f :=
  TauCeti.binaryHomotopicDistance_symm f g

end Definitions

/-! ### 2. Homotopy Invariance, Composition Bounds, and Index Monotonicity -/

section Calculus

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X']
  [TopologicalSpace Y] [TopologicalSpace Y'] {ι ι' : Type*}

/-- Homotopy invariance of homotopic distance. -/
theorem homotopicDistance_congr_homotopic {f g : ι → C(X, Y)}
    (hfg : ∀ a, (f a).Homotopic (g a)) : homotopicDistance f = homotopicDistance g :=
  TauCeti.homotopicDistance_congr hfg

/-- Left composition inequality: `D(h ∘ f) ≤ D(f)`. -/
theorem homotopicDistance_comp_left_le (h : C(Y, Y')) (f : ι → C(X, Y)) :
    homotopicDistance (fun a ↦ h.comp (f a)) ≤ homotopicDistance f :=
  TauCeti.homotopicDistance_comp_left_le f h (fun _ ↦ Homotopic.refl h)

/-- Right composition inequality: `D(f ∘ g) ≤ D(f)`. -/
theorem homotopicDistance_comp_right_le (f : ι → C(X, Y)) (g : C(X', X)) :
    homotopicDistance (fun a ↦ (f a).comp g) ≤ homotopicDistance f :=
  TauCeti.homotopicDistance_comp_right_le f g

/-- Index-reindexing monotonicity: `D(f ∘ φ) ≤ D(f)` for any map `φ : ι' → ι`. -/
theorem homotopicDistance_reindex_le (f : ι → C(X, Y)) (φ : ι' → ι) :
    homotopicDistance (fun j ↦ f (φ j)) ≤ homotopicDistance f :=
  TauCeti.homotopicDistance_reparam_le f φ

/-- Fin-step monotonicity `D(f ∘ Fin.castSucc) ≤ D(f)`. -/
theorem homotopicDistance_castSucc_le {n : ℕ} (f : Fin (n + 1) → C(X, Y)) :
    homotopicDistance (fun i : Fin n ↦ f i.castSucc) ≤ homotopicDistance f :=
  homotopicDistance_reindex_le f Fin.castSucc

end Calculus

/-! ### 3. Normal-Space Urysohn Partition and Product Inequalities -/

section NormalProduct

private lemma exists_urysohn_open_shrink {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {F U : Set Z} (hF : IsClosed F) (hU : IsOpen U) (hFU : F ⊆ U) :
    ∃ (G : Opens Z) (φ : C(Z, ℝ)),
      F ⊆ (G : Set Z) ∧ (G : Set Z) ⊆ U ∧ ∀ z, (0 : ℝ) < φ z ↔ z ∈ (G : Set Z) := by
  have hdisj : Disjoint F Uᶜ := Set.disjoint_compl_right_iff_subset.mpr hFU
  obtain ⟨φ, hφ0, hφ1, _⟩ :=
    exists_continuous_zero_one_of_isClosed hU.isClosed_compl hF hdisj.symm
  let G : Opens Z := ⟨{z | (0 : ℝ) < φ z}, isOpen_lt continuous_const φ.continuous⟩
  refine ⟨G, φ, ?_, ?_, fun _ ↦ Iff.rfl⟩
  · intro z hz
    change (0 : ℝ) < φ z
    rw [hφ1 hz]
    exact zero_lt_one
  · intro z hz
    by_contra hzU
    have hpos : (0 : ℝ) < φ z := hz
    rw [hφ0 hzU] at hpos
    exact lt_irrefl (0 : ℝ) hpos

private theorem exists_urysohn_shrink_prefix {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {k : ℕ} (U : Fin k → Opens Z) (hU : (⋃ i, (U i : Set Z)) = univ) :
    ∀ m ≤ k, ∃ (G : Fin k → Opens Z) (φ : Fin k → C(Z, ℝ)),
      (∀ i : Fin k, (i : ℕ) < m →
        (G i : Set Z) ⊆ (U i : Set Z) ∧ ∀ z, (0 : ℝ) < φ i z ↔ z ∈ (G i : Set Z)) ∧
      (∀ i : Fin k, m ≤ (i : ℕ) → G i = U i) ∧
      ((⋃ i, (G i : Set Z)) = univ)
  | 0, _ =>
    ⟨U, fun _ ↦ ContinuousMap.const Z 0, fun _ hi ↦ absurd hi (Nat.not_lt_zero _),
      fun _ _ ↦ rfl, hU⟩
  | m + 1, hm => by
    obtain ⟨G, φ, hGlt, hGge, hGcov⟩ :=
      exists_urysohn_shrink_prefix U hU m (Nat.le_of_succ_le hm)
    let im : Fin k := ⟨m, hm⟩
    let other : Set Z := ⋃ (i : Fin k) (_ : i ≠ im), (G i : Set Z)
    have hother_open : IsOpen other :=
      isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦ (G i).isOpen
    have hcomp_sub : otherᶜ ⊆ (U im : Set Z) := by
      intro z hz
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hGcov ▸ mem_univ z)
      by_cases him : i = im
      · rwa [him, hGge im le_rfl] at hi
      · exact False.elim (hz (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨him, hi⟩⟩))
    obtain ⟨Gm, φm, hcompGm, hGmUm, hφm_iff⟩ :=
      exists_urysohn_open_shrink hother_open.isClosed_compl (U im).isOpen hcomp_sub
    classical
    let G' : Fin k → Opens Z := fun i ↦ if i = im then Gm else G i
    let φ' : Fin k → C(Z, ℝ) := fun i ↦ if i = im then φm else φ i
    refine ⟨G', φ', ?_, ?_, ?_⟩
    · intro i hi
      by_cases him : i = im
      · subst him
        refine ⟨?_, fun z ↦ by simpa [G', φ'] using hφm_iff z⟩
        simpa [G'] using hGmUm
      · have hilt : (i : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp hi)
          (fun hval ↦ him (Fin.ext hval))
        simpa [G', φ', him] using hGlt i hilt
    · intro i hi
      have him : i ≠ im := fun h ↦ by subst h; exact Nat.not_succ_le_self m hi
      have hge : m ≤ (i : ℕ) := Nat.le_of_succ_le hi
      simpa [G', him] using hGge i hge
    · refine eq_univ_of_forall fun z ↦ ?_
      by_cases hzother : z ∈ other
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hzother
        obtain ⟨him, hzi⟩ := mem_iUnion.mp hi
        refine mem_iUnion.mpr ⟨i, ?_⟩
        simpa [G', him] using hzi
      · refine mem_iUnion.mpr ⟨im, ?_⟩
        simpa [G'] using hcompGm hzother

private theorem exists_urysohn_positive_cover {Z : Type*} [TopologicalSpace Z] [NormalSpace Z]
    {k : ℕ} (U : Fin k → Opens Z) (hU : (⋃ i, (U i : Set Z)) = univ) :
    ∃ φ : Fin k → C(Z, ℝ),
      (∀ i z, (0 : ℝ) < φ i z → z ∈ (U i : Set Z)) ∧
      (∀ z, ∃ i, (0 : ℝ) < φ i z) := by
  obtain ⟨G, φ, hGlt, _, hGcov⟩ := exists_urysohn_shrink_prefix U hU k le_rfl
  refine ⟨φ, ?_, ?_⟩
  · intro i z hpos
    exact (hGlt i i.isLt).1 (((hGlt i i.isLt).2 z).mp hpos)
  · intro z
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hGcov ▸ mem_univ z)
    exact ⟨i, ((hGlt i i.isLt).2 z).mpr hi⟩

private lemma exists_real_in_Ioo_avoiding {a b : ℝ} (hab : a < b) (S : Finset ℝ) :
    ∃ t : ℝ, a < t ∧ t < b ∧ t ∉ S := by
  by_contra hall
  push Not at hall
  have hsub : Ioo a b ⊆ (S : Set ℝ) := fun t ht ↦ hall t ht.1 ht.2
  exact (Set.Ioo_infinite hab) (S.finite_toSet.subset hsub)

/-- Threshold open piece `W(S, T) ⊆ Z` where all coordinates in `S ⊕ T` exceed all coordinates
outside `S ⊕ T`, and all coordinates in `S ⊕ T` are strictly positive. -/
private def thresholdOpen {Z : Type*} [TopologicalSpace Z] {r s : ℕ}
    (φ : Fin (r + 1) → C(Z, ℝ)) (ψ : Fin (s + 1) → C(Z, ℝ))
    (S : Finset (Fin (r + 1))) (T : Finset (Fin (s + 1))) : Opens Z where
  carrier :=
    (⋂ (i : Fin (r + 1)) (i' : Fin (r + 1)),
      {z : Z | i ∈ S → i' ∉ S → φ i' z < φ i z}) ∩
    (⋂ (j : Fin (s + 1)) (j' : Fin (s + 1)),
      {z : Z | j ∈ T → j' ∉ T → ψ j' z < ψ j z}) ∩
    (⋂ (i : Fin (r + 1)) (j' : Fin (s + 1)),
      {z : Z | i ∈ S → j' ∉ T → ψ j' z < φ i z}) ∩
    (⋂ (j : Fin (s + 1)) (i' : Fin (r + 1)),
      {z : Z | j ∈ T → i' ∉ S → φ i' z < ψ j z}) ∩
    (⋂ (i : Fin (r + 1)), {z : Z | i ∈ S → (0 : ℝ) < φ i z}) ∩
    (⋂ (j : Fin (s + 1)), {z : Z | j ∈ T → (0 : ℝ) < ψ j z})
  is_open' := by
    have h1 : IsOpen (⋂ (i : Fin (r + 1)) (i' : Fin (r + 1)),
        {z : Z | i ∈ S → i' ∉ S → φ i' z < φ i z}) := by
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun i' ↦ ?_
      by_cases h : i ∈ S ∧ i' ∉ S
      · have heq : {z : Z | i ∈ S → i' ∉ S → φ i' z < φ i z} = {z : Z | φ i' z < φ i z} := by
          ext z; simp [h.1, h.2]
        rw [heq]
        exact isOpen_lt (φ i').continuous (φ i).continuous
      · have heq : {z : Z | i ∈ S → i' ∉ S → φ i' z < φ i z} = univ := by
          ext z
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hi hi'
          exact False.elim (h ⟨hi, hi'⟩)
        rw [heq]
        exact isOpen_univ
    have h2 : IsOpen (⋂ (j : Fin (s + 1)) (j' : Fin (s + 1)),
        {z : Z | j ∈ T → j' ∉ T → ψ j' z < ψ j z}) := by
      refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun j' ↦ ?_
      by_cases h : j ∈ T ∧ j' ∉ T
      · have heq : {z : Z | j ∈ T → j' ∉ T → ψ j' z < ψ j z} = {z : Z | ψ j' z < ψ j z} := by
          ext z; simp [h.1, h.2]
        rw [heq]
        exact isOpen_lt (ψ j').continuous (ψ j).continuous
      · have heq : {z : Z | j ∈ T → j' ∉ T → ψ j' z < ψ j z} = univ := by
          ext z
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hj hj'
          exact False.elim (h ⟨hj, hj'⟩)
        rw [heq]
        exact isOpen_univ
    have h3 : IsOpen (⋂ (i : Fin (r + 1)) (j' : Fin (s + 1)),
        {z : Z | i ∈ S → j' ∉ T → ψ j' z < φ i z}) := by
      refine isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j' ↦ ?_
      by_cases h : i ∈ S ∧ j' ∉ T
      · have heq : {z : Z | i ∈ S → j' ∉ T → ψ j' z < φ i z} = {z : Z | ψ j' z < φ i z} := by
          ext z; simp [h.1, h.2]
        rw [heq]
        exact isOpen_lt (ψ j').continuous (φ i).continuous
      · have heq : {z : Z | i ∈ S → j' ∉ T → ψ j' z < φ i z} = univ := by
          ext z
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hi hj'
          exact False.elim (h ⟨hi, hj'⟩)
        rw [heq]
        exact isOpen_univ
    have h4 : IsOpen (⋂ (j : Fin (s + 1)) (i' : Fin (r + 1)),
        {z : Z | j ∈ T → i' ∉ S → φ i' z < ψ j z}) := by
      refine isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun i' ↦ ?_
      by_cases h : j ∈ T ∧ i' ∉ S
      · have heq : {z : Z | j ∈ T → i' ∉ S → φ i' z < ψ j z} = {z : Z | φ i' z < ψ j z} := by
          ext z; simp [h.1, h.2]
        rw [heq]
        exact isOpen_lt (φ i').continuous (ψ j).continuous
      · have heq : {z : Z | j ∈ T → i' ∉ S → φ i' z < ψ j z} = univ := by
          ext z
          simp only [mem_ofPred_eq, mem_univ, iff_true]
          intro hj hi'
          exact False.elim (h ⟨hj, hi'⟩)
        rw [heq]
        exact isOpen_univ
    have h5 : IsOpen (⋂ (i : Fin (r + 1)), {z : Z | i ∈ S → (0 : ℝ) < φ i z}) := by
      refine isOpen_iInter_of_finite fun i ↦ ?_
      by_cases hi : i ∈ S
      · have heq : {z : Z | i ∈ S → (0 : ℝ) < φ i z} = {z : Z | (0 : ℝ) < φ i z} := by
          ext z; simp [hi]
        rw [heq]
        exact isOpen_lt continuous_const (φ i).continuous
      · have heq : {z : Z | i ∈ S → (0 : ℝ) < φ i z} = univ := by
          ext z; simp [hi]
        rw [heq]
        exact isOpen_univ
    have h6 : IsOpen (⋂ (j : Fin (s + 1)), {z : Z | j ∈ T → (0 : ℝ) < ψ j z}) := by
      refine isOpen_iInter_of_finite fun j ↦ ?_
      by_cases hj : j ∈ T
      · have heq : {z : Z | j ∈ T → (0 : ℝ) < ψ j z} = {z : Z | (0 : ℝ) < ψ j z} := by
          ext z; simp [hj]
        rw [heq]
        exact isOpen_lt continuous_const (ψ j).continuous
      · have heq : {z : Z | j ∈ T → (0 : ℝ) < ψ j z} = univ := by
          ext z; simp [hj]
        rw [heq]
        exact isOpen_univ
    exact ((((h1.inter h2).inter h3).inter h4).inter h5).inter h6

private lemma mem_thresholdOpen_iff {Z : Type*} [TopologicalSpace Z] {r s : ℕ}
    (φ : Fin (r + 1) → C(Z, ℝ)) (ψ : Fin (s + 1) → C(Z, ℝ))
    (S : Finset (Fin (r + 1))) (T : Finset (Fin (s + 1))) (z : Z) :
    z ∈ (thresholdOpen φ ψ S T : Set Z) ↔
      (∀ i ∈ S, ∀ i' ∉ S, φ i' z < φ i z) ∧
      (∀ j ∈ T, ∀ j' ∉ T, ψ j' z < ψ j z) ∧
      (∀ i ∈ S, ∀ j' ∉ T, ψ j' z < φ i z) ∧
      (∀ j ∈ T, ∀ i' ∉ S, φ i' z < ψ j z) ∧
      (∀ i ∈ S, (0 : ℝ) < φ i z) ∧
      (∀ j ∈ T, (0 : ℝ) < ψ j z) := by
  dsimp only [thresholdOpen]
  simp only [SetLike.mem_coe, Opens.mem_mk, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  tauto

private lemma thresholdOpen_disjoint {Z : Type*} [TopologicalSpace Z] {r s : ℕ}
    (φ : Fin (r + 1) → C(Z, ℝ)) (ψ : Fin (s + 1) → C(Z, ℝ))
    {S₁ S₂ : Finset (Fin (r + 1))} {T₁ T₂ : Finset (Fin (s + 1))}
    (hcard : S₁.card + T₁.card = S₂.card + T₂.card) (hne : (S₁, T₁) ≠ (S₂, T₂)) :
    Disjoint (thresholdOpen φ ψ S₁ T₁ : Set Z) (thresholdOpen φ ψ S₂ T₂ : Set Z) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rw [mem_thresholdOpen_iff] at hz₁ hz₂
  let A₁ : Finset (Fin (r + 1) ⊕ Fin (s + 1)) := S₁.disjSum T₁
  let A₂ : Finset (Fin (r + 1) ⊕ Fin (s + 1)) := S₂.disjSum T₂
  have hAcard : A₁.card = A₂.card := by simp [A₁, A₂, Finset.card_disjSum, hcard]
  have hAne : A₁ ≠ A₂ := by
    intro heq
    apply hne
    ext i : 2
    · have := Finset.ext_iff.mp heq (Sum.inl i)
      simpa [A₁, A₂] using this
    · have := Finset.ext_iff.mp heq (Sum.inr i)
      simpa [A₁, A₂] using this
  have hnot_sub₁ : ¬ A₁ ⊆ A₂ :=
    fun hsub ↦ hAne (Finset.eq_of_subset_of_card_le hsub hAcard.ge)
  have hnot_sub₂ : ¬ A₂ ⊆ A₁ :=
    fun hsub ↦ hAne.symm (Finset.eq_of_subset_of_card_le hsub hAcard.le)
  obtain ⟨x, hx₁, hx₂⟩ := Finset.not_subset.mp hnot_sub₁
  obtain ⟨y, hy₂, hy₁⟩ := Finset.not_subset.mp hnot_sub₂
  let val : Fin (r + 1) ⊕ Fin (s + 1) → ℝ := Sum.elim (fun i ↦ φ i z) (fun j ↦ ψ j z)
  have hlt1 : val y < val x := by
    rcases x with i | j <;> rcases y with i' | j'
    · exact hz₁.1 i (by simpa [A₁] using hx₁) i' (by simpa [A₁] using hy₁)
    · exact hz₁.2.2.1 i (by simpa [A₁] using hx₁) j' (by simpa [A₁] using hy₁)
    · exact hz₁.2.2.2.1 j (by simpa [A₁] using hx₁) i' (by simpa [A₁] using hy₁)
    · exact hz₁.2.1 j (by simpa [A₁] using hx₁) j' (by simpa [A₁] using hy₁)
  have hlt2 : val x < val y := by
    rcases y with i | j <;> rcases x with i' | j'
    · exact hz₂.1 i (by simpa [A₂] using hy₂) i' (by simpa [A₂] using hx₂)
    · exact hz₂.2.2.1 i (by simpa [A₂] using hy₂) j' (by simpa [A₂] using hx₂)
    · exact hz₂.2.2.2.1 j (by simpa [A₂] using hy₂) i' (by simpa [A₂] using hx₂)
    · exact hz₂.2.1 j (by simpa [A₂] using hy₂) j' (by simpa [A₂] using hx₂)
  exact lt_asymm hlt1 hlt2

/-- Gluing a family of continuous maps `g a : C(O a, α)` on pairwise disjoint open sets
`O a : Opens Z` into a continuous map on `⋃ a, (O a : Set Z)`. -/
private noncomputable def gluePairwiseDisjointOpens {Z α : Type*} [TopologicalSpace Z]
    [TopologicalSpace α] {ι : Type*} (O : ι → Opens Z)
    (hdisj : Pairwise (Disjoint on fun a ↦ (O a : Set Z)))
    (g : ∀ a, C(O a, α)) : C((⋃ a, (O a : Set Z) : Set Z), α) where
  toFun z :=
    let ha := mem_iUnion.mp z.2
    g ha.choose ⟨z.1, ha.choose_spec⟩
  continuous_toFun := by
    classical
    rw [continuous_iff_continuousAt]
    intro z
    obtain ⟨a, hza⟩ := mem_iUnion.mp z.2
    let V : Set (⋃ b, (O b : Set Z) : Set Z) := Subtype.val ⁻¹' (O a : Set Z)
    have hVopen : IsOpen V := isOpen_induced (O a).isOpen
    have hzV : z ∈ V := hza
    have heq : ∀ w (hw : w ∈ V),
        (let hb := mem_iUnion.mp w.2; g hb.choose ⟨w.1, hb.choose_spec⟩) =
        g a ⟨w.1, hw⟩ := by
      intro w hw
      dsimp only
      have hb := mem_iUnion.mp w.2
      have hba : hb.choose = a := by
        by_contra hne
        exact Set.disjoint_left.mp (hdisj hne) hb.choose_spec hw
      subst hba
      rfl
    have hcontOn : ContinuousOn (fun w : (⋃ b, (O b : Set Z) : Set Z) ↦
        if hw : w.1 ∈ (O a : Set Z) then g a ⟨w.1, hw⟩ else g a ⟨z.1, hza⟩) V := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub_eq : (V.domRestrict fun w : (⋃ b, (O b : Set Z) : Set Z) ↦
          if hw : w.1 ∈ (O a : Set Z) then g a ⟨w.1, hw⟩ else g a ⟨z.1, hza⟩) =
          fun w : V ↦ g a ⟨w.1.1, w.2⟩ := by
        ext w
        dsimp only [Set.domRestrict_apply]
        split_ifs with hmem
        · rfl
        · exact False.elim (hmem w.2)
      rw [hsub_eq]
      exact (g a).continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
    have hcont_a : ContinuousAt (fun w : (⋃ b, (O b : Set Z) : Set Z) ↦
        if hw : w.1 ∈ (O a : Set Z) then g a ⟨w.1, hw⟩ else g a ⟨z.1, hza⟩) z :=
      hcontOn.continuousAt (hVopen.mem_nhds hzV)
    refine hcont_a.congr (Filter.eventuallyEq_of_mem (hVopen.mem_nhds hzV) fun w hw ↦ ?_)
    have h1 := heq w hw
    dsimp only
    split_ifs with hmem
    · exact h1.symm
    · exact False.elim (hmem hw)

private lemma gluePairwiseDisjointOpens_apply {Z α : Type*} [TopologicalSpace Z]
    [TopologicalSpace α] {ι : Type*} (O : ι → Opens Z)
    (hdisj : Pairwise (Disjoint on fun a ↦ (O a : Set Z)))
    (g : ∀ a, C(O a, α)) (a : ι) (z : Z) (hza : z ∈ (O a : Set Z))
    (hzU : z ∈ (⋃ b, (O b : Set Z) : Set Z)) :
    gluePairwiseDisjointOpens O hdisj g ⟨z, hzU⟩ = g a ⟨z, hza⟩ := by
  dsimp only [gluePairwiseDisjointOpens, ContinuousMap.coe_mk]
  have hb := mem_iUnion.mp hzU
  have hba : hb.choose = a := by
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) hb.choose_spec hza
  subst hba
  rfl

private structure NormalProdCoverData {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {r s : ℕ} (U : Fin (r + 1) → Opens X) (V : Fin (s + 1) → Opens Y) where
  opens : Fin (r + s + 1) → Opens (X × Y)
  iUnion_eq : (⋃ k, (opens k : Set (X × Y))) = univ
  indexType : Fin (r + s + 1) → Type
  piece : ∀ k, indexType k → Opens (X × Y)
  disjoint : ∀ k, Pairwise (Disjoint on fun a ↦ (piece k a : Set (X × Y)))
  piece_iUnion : ∀ k, (⋃ a, (piece k a : Set (X × Y))) = (opens k : Set (X × Y))
  fstIdx : ∀ k, indexType k → Fin (r + 1)
  sndIdx : ∀ k, indexType k → Fin (s + 1)
  piece_subset : ∀ k a,
    (piece k a : Set (X × Y)) ⊆ (U (fstIdx k a) : Set X) ×ˢ (V (sndIdx k a) : Set Y)

private theorem exists_normal_prod_cover {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormalSpace X] [NormalSpace Y] {r s : ℕ} (U : Fin (r + 1) → Opens X) (V : Fin (s + 1) →
      Opens Y)
    (hU : (⋃ i, (U i : Set X)) = univ) (hV : (⋃ j, (V j : Set Y)) = univ) :
    Nonempty (NormalProdCoverData U V) := by
  classical
  obtain ⟨φ₀, hφ₀_sub, hφ₀_pos⟩ := exists_urysohn_positive_cover U hU
  obtain ⟨ψ₀, hψ₀_sub, hψ₀_pos⟩ := exists_urysohn_positive_cover V hV
  let φ : Fin (r + 1) → C(X × Y, ℝ) := fun i ↦ (φ₀ i).comp ContinuousMap.fst
  let ψ : Fin (s + 1) → C(X × Y, ℝ) := fun j ↦ (ψ₀ j).comp ContinuousMap.snd
  have hφ_sub : ∀ i (z : X × Y), (0 : ℝ) < φ i z → z.1 ∈ (U i : Set X) :=
    fun i z hz ↦ hφ₀_sub i z.1 hz
  have hψ_sub : ∀ j (z : X × Y), (0 : ℝ) < ψ j z → z.2 ∈ (V j : Set Y) :=
    fun j z hz ↦ hψ₀_sub j z.2 hz
  have hφ_pos : ∀ z : X × Y, ∃ i, (0 : ℝ) < φ i z := fun z ↦ hφ₀_pos z.1
  have hψ_pos : ∀ z : X × Y, ∃ j, (0 : ℝ) < ψ j z := fun z ↦ hψ₀_pos z.2
  let P (k : Fin (r + s + 1)) (ST : Finset (Fin (r + 1)) × Finset (Fin (s + 1))) : Prop :=
    ST.1.Nonempty ∧ ST.2.Nonempty ∧ ST.1.card + ST.2.card = (k : ℕ) + 2
  let W : Fin (r + s + 1) → Opens (X × Y) := fun k ↦
    ⨆ (ST : Finset (Fin (r + 1)) × Finset (Fin (s + 1))) (_ : P k ST),
      thresholdOpen φ ψ ST.1 ST.2
  refine ⟨{
    opens := W
    iUnion_eq := ?_
    indexType := fun k ↦ {ST : Finset (Fin (r + 1)) × Finset (Fin (s + 1)) // P k ST}
    piece := fun _ a ↦ thresholdOpen φ ψ a.1.1 a.1.2
    disjoint := fun k a b hab ↦
      thresholdOpen_disjoint φ ψ (a.2.2.2.trans b.2.2.2.symm) (Subtype.coe_ne_coe.mpr hab)
    piece_iUnion := fun k ↦ by
      simp only [W, Opens.coe_iSup]
      ext z
      simp
    fstIdx := fun _ a ↦ a.1.1.min' a.2.1
    sndIdx := fun _ a ↦ a.1.2.min' a.2.2.1
    piece_subset := fun _ a z hz ↦ by
      rw [mem_thresholdOpen_iff] at hz
      exact ⟨hφ_sub _ z (hz.2.2.2.2.1 _ (Finset.min'_mem _ _)),
        hψ_sub _ z (hz.2.2.2.2.2 _ (Finset.min'_mem _ _))⟩ }⟩
  refine eq_univ_of_forall fun z ↦ ?_
  obtain ⟨i₀, hi₀⟩ := hφ_pos z
  obtain ⟨j₀, hj₀⟩ := hψ_pos z
  let M : ℝ := min (φ i₀ z) (ψ j₀ z)
  have hM : 0 < M := lt_min hi₀ hj₀
  let vals : Finset ℝ :=
    (Finset.univ.image fun i ↦ φ i z) ∪ (Finset.univ.image fun j ↦ ψ j z)
  obtain ⟨t, ht0, htM, htvals⟩ := exists_real_in_Ioo_avoiding hM vals
  let S : Finset (Fin (r + 1)) := Finset.univ.filter fun i ↦ t < φ i z
  let T : Finset (Fin (s + 1)) := Finset.univ.filter fun j ↦ t < ψ j z
  have hi₀S : i₀ ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le htM (min_le_left _ _)⟩
  have hj₀T : j₀ ∈ T := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, lt_of_lt_of_le htM (min_le_right _ _)⟩
  have hcard_ge : 2 ≤ S.card + T.card :=
    Nat.add_le_add (Finset.card_pos.mpr ⟨i₀, hi₀S⟩) (Finset.card_pos.mpr ⟨j₀, hj₀T⟩)
  have hcard_le : S.card + T.card ≤ r + s + 2 := by
    have hS := Finset.card_le_univ S
    have hT := Finset.card_le_univ T
    simp only [Fintype.card_fin] at hS hT
    omega
  let k : Fin (r + s + 1) := ⟨S.card + T.card - 2, by omega⟩
  have hPk : P k (S, T) := ⟨⟨i₀, hi₀S⟩, ⟨j₀, hj₀T⟩, by simp [k]; omega⟩
  have hzST : z ∈ (thresholdOpen φ ψ S T : Set (X × Y)) := by
    rw [mem_thresholdOpen_iff]
    have hφ_ne : ∀ i, φ i z ≠ t := fun i heq ↦
      htvals (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, heq⟩))
    have hψ_ne : ∀ j, ψ j z ≠ t := fun j heq ↦
      htvals (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, heq⟩))
    refine ⟨fun i hi i' hi' ↦ ?_, fun j hj j' hj' ↦ ?_,
      fun i hi j' hj' ↦ ?_, fun j hj i' hi' ↦ ?_,
      fun i hi ↦ ht0.trans (Finset.mem_filter.mp hi).2,
      fun j hj ↦ ht0.trans (Finset.mem_filter.mp hj).2⟩
    · have hi_gt : t < φ i z := (Finset.mem_filter.mp hi).2
      have hi'_lt : φ i' z < t := lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (hφ_ne i')
      exact hi'_lt.trans hi_gt
    · have hj_gt : t < ψ j z := (Finset.mem_filter.mp hj).2
      have hj'_lt : ψ j' z < t := lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (hψ_ne j')
      exact hj'_lt.trans hj_gt
    · have hi_gt : t < φ i z := (Finset.mem_filter.mp hi).2
      have hj'_lt : ψ j' z < t := lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hj' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (hψ_ne j')
      exact hj'_lt.trans hi_gt
    · have hj_gt : t < ψ j z := (Finset.mem_filter.mp hj).2
      have hi'_lt : φ i' z < t := lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hi' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)) (hφ_ne i')
      exact hi'_lt.trans hj_gt
  refine mem_iUnion.mpr ⟨k, ?_⟩
  simp only [W, Opens.coe_iSup, mem_iUnion]
  exact ⟨(S, T), hPk, hzST⟩

/-- **Product inequality for higher homotopic distance** (`\cite[Theorem 3.13]{bib12}`): when
`X` and `Z` are normal, `D(f_a × g_a) ≤ D(f_a) + D(g_a)`. -/
theorem homotopicDistance_prodMap_le {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] [TopologicalSpace W] [NormalSpace X] [NormalSpace Z] {ι : Type*}
    (f : ι → C(X, Y)) (g : ι → C(Z, W)) :
    homotopicDistance (fun a ↦ (f a).prodMap (g a)) ≤
      homotopicDistance f + homotopicDistance g := by
  cases hf : homotopicDistance f with
  | top => simp
  | coe r =>
  cases hg : homotopicDistance g with
  | top => simp
  | coe s =>
  rcases isEmpty_or_nonempty (X × Z) with hemp | hne
  · simp
  · have hneX : Nonempty X := ⟨(Classical.arbitrary (X × Z)).1⟩
    have hneZ : Nonempty Z := ⟨(Classical.arbitrary (X × Z)).2⟩
    have hfc : homotopicDistanceCount f = ((r + 1 : ℕ) : ℕ∞) :=
      (TauCeti.homotopicDistance_univ_eq_add_one f).trans
        (by rw [show TauCeti.homotopicDistance f = r from hf, Nat.cast_add, Nat.cast_one])
    have hgc : homotopicDistanceCount g = ((s + 1 : ℕ) : ℕ∞) :=
      (TauCeti.homotopicDistance_univ_eq_add_one g).trans
        (by rw [show TauCeti.homotopicDistance g = s from hg, Nat.cast_add, Nat.cast_one])
    obtain ⟨cf⟩ := TauCeti.nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hfc
    obtain ⟨cg⟩ := TauCeti.nonempty_higherHomotopicCover_of_homotopicDistanceCount_eq hgc
    have hcfU : (⋃ i, (cf.opens i : Set X)) = univ :=
      eq_univ_of_forall fun x ↦ cf.subset_iUnion (mem_univ x)
    have hcgV : (⋃ j, (cg.opens j : Set Z)) = univ :=
      eq_univ_of_forall fun z ↦ cg.subset_iUnion (mem_univ z)
    obtain ⟨data⟩ := exists_normal_prod_cover cf.opens cg.opens hcfU hcgV
    have hcov : HomotopicDistanceCover (fun a ↦ (f a).prodMap (g a)) (r + s + 1) := {
      opens := data.opens
      subset_iUnion := fun z _ ↦ data.iUnion_eq ▸ mem_univ z
      pairwise_homotopic := fun k a b ↦ by
        let pieceHom (idx : data.indexType k) :
            (((f a).prodMap (g a)).comp (subtypeVal (data.piece k idx : Set (X × Z)))).Homotopy
              (((f b).prodMap (g b)).comp (subtypeVal (data.piece k idx : Set (X × Z)))) :=
          let i := data.fstIdx k idx
          let j := data.sndIdx k idx
          let Hf := (cf.pairwise_homotopic i a b).some
          let Hg := (cg.pairwise_homotopic j a b).some
          let sub := data.piece_subset k idx
          { toFun := fun p ↦
              (Hf (p.1, ⟨p.2.1.1, (sub p.2.2).1⟩), Hg (p.1, ⟨p.2.1.2, (sub p.2.2).2⟩))
            continuous_toFun :=
              (Hf.continuous.comp (continuous_fst.prodMk
                ((continuous_fst.comp
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).prodMk
              (Hg.continuous.comp (continuous_fst.prodMk
                ((continuous_snd.comp
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
            map_zero_left := fun z ↦ Prod.ext
              (Hf.apply_zero ⟨z.1.1, (sub z.2).1⟩) (Hg.apply_zero ⟨z.1.2, (sub z.2).2⟩)
            map_one_left := fun z ↦ Prod.ext
              (Hf.apply_one ⟨z.1.1, (sub z.2).1⟩) (Hg.apply_one ⟨z.1.2, (sub z.2).2⟩) }
        let cylOpens : data.indexType k → Opens (I × (X × Z)) := fun idx ↦
          Opens.comap ContinuousMap.snd (data.piece k idx)
        let pieceCyl (idx : data.indexType k) : C(cylOpens idx, Y × W) :=
          { toFun := fun p ↦ pieceHom idx (p.1.1, ⟨p.1.2, p.2⟩)
            continuous_toFun := (pieceHom idx).continuous.comp
              ((continuous_fst.comp continuous_subtype_val).prodMk
                ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
        have hcylDisj : Pairwise (Disjoint on fun idx ↦ (cylOpens idx : Set (I × (X × Z)))) := by
          intro idx₁ idx₂ hne'
          change Disjoint (cylOpens idx₁ : Set (I × (X × Z))) (cylOpens idx₂ : Set (I × (X × Z)))
          rw [Set.disjoint_left]
          intro p hp₁ hp₂
          exact Set.disjoint_left.mp (data.disjoint k hne') hp₁ hp₂
        let glued := gluePairwiseDisjointOpens cylOpens hcylDisj pieceCyl
        have hcylUnion : (⋃ idx, (cylOpens idx : Set (I × (X × Z)))) =
            (univ : Set I) ×ˢ (data.opens k : Set (X × Z)) := by
          rw [← data.piece_iUnion k]
          ext p
          simp [cylOpens]
        let toCyl : C(I × (data.opens k : Set (X × Z)),
            (⋃ idx, (cylOpens idx : Set (I × (X × Z))) : Set (I × (X × Z)))) :=
          { toFun := fun p ↦ ⟨(p.1, p.2.1), hcylUnion ▸ ⟨mem_univ p.1, p.2.2⟩⟩
            continuous_toFun :=
              ((continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
        refine ⟨{
          toContinuousMap := glued.comp toCyl
          map_zero_left := fun z ↦ by
            have hmem := (hcylUnion ▸ ⟨mem_univ (0 : I), z.2⟩ :
              ((0 : I), z.1) ∈ ⋃ idx, (cylOpens idx : Set (I × (X × Z))))
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp hmem
            change glued ⟨((0 : I), z.1), hmem⟩ = _
            rw [gluePairwiseDisjointOpens_apply cylOpens hcylDisj pieceCyl idx _ hidx hmem]
            exact (pieceHom idx).apply_zero ⟨z.1, hidx⟩
          map_one_left := fun z ↦ by
            have hmem := (hcylUnion ▸ ⟨mem_univ (1 : I), z.2⟩ :
              ((1 : I), z.1) ∈ ⋃ idx, (cylOpens idx : Set (I × (X × Z))))
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp hmem
            change glued ⟨((1 : I), z.1), hmem⟩ = _
            rw [gluePairwiseDisjointOpens_apply cylOpens hcylDisj pieceCyl idx _ hidx hmem]
            exact (pieceHom idx).apply_one ⟨z.1, hidx⟩ }⟩ }
    have hle := hcov.homotopicDistanceCount_le
    rw [homotopicDistance_def, ← Nat.cast_add]
    exact tsub_le_iff_right.mpr (by simpa [Nat.cast_add] using hle)

/-- **Product inequality for Schwarz sectional category** (`\cite[Proposition 2.4]{bib7}`): when
`B` and `B'` are normal, `secat(p × q) ≤ secat(p) + secat(q)`. -/
theorem sectionalCategory_prodMap_le {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B]
    [TopologicalSpace E'] [TopologicalSpace B'] [NormalSpace B] [NormalSpace B']
    (p : C(E, B)) (q : C(E', B')) :
    TauCeti.sectionalCategory (p.prodMap q) ≤
      TauCeti.sectionalCategory p + TauCeti.sectionalCategory q := by
  cases hp : TauCeti.sectionalCategory p with
  | top => simp
  | coe r =>
  cases hq : TauCeti.sectionalCategory q with
  | top => simp
  | coe s =>
  rcases isEmpty_or_nonempty (B × B') with hemp | hne
  · simp
  · have hneB : Nonempty B := ⟨(Classical.arbitrary (B × B')).1⟩
    have hneB' : Nonempty B' := ⟨(Classical.arbitrary (B × B')).2⟩
    have hpc : TauCeti.sectionalCategoryCount p univ = ((r + 1 : ℕ) : ℕ∞) := by
      rw [TauCeti.sectionalCategoryCount_univ_eq_sectionalCategory_add_one, hp,
        Nat.cast_add, Nat.cast_one]
    have hqc : TauCeti.sectionalCategoryCount q univ = ((s + 1 : ℕ) : ℕ∞) := by
      rw [TauCeti.sectionalCategoryCount_univ_eq_sectionalCategory_add_one, hq,
        Nat.cast_add, Nat.cast_one]
    obtain ⟨cp⟩ := TauCeti.nonempty_sectionalCover_of_sectionalCategoryCount_eq hpc
    obtain ⟨cq⟩ := TauCeti.nonempty_sectionalCover_of_sectionalCategoryCount_eq hqc
    have hcpU : (⋃ i, (cp.opens i : Set B)) = univ :=
      eq_univ_of_forall fun b ↦ cp.subset_iUnion (mem_univ b)
    have hcqV : (⋃ j, (cq.opens j : Set B')) = univ :=
      eq_univ_of_forall fun b' ↦ cq.subset_iUnion (mem_univ b')
    obtain ⟨data⟩ := exists_normal_prod_cover cp.opens cq.opens hcpU hcqV
    let scov : TauCeti.SectionalCover (p.prodMap q) univ (r + s + 1) := {
      opens := data.opens
      subset_iUnion := fun z _ ↦ data.iUnion_eq ▸ mem_univ z
      hasHomotopySection := fun k ↦ by
        let pieceSec (idx : data.indexType k) : C(data.piece k idx, E × E') :=
          let i := data.fstIdx k idx
          let j := data.sndIdx k idx
          let sp := (cp.hasHomotopySection i).choose
          let sq := (cq.hasHomotopySection j).choose
          let sub := data.piece_subset k idx
          { toFun := fun z ↦ (sp ⟨z.1.1, (sub z.2).1⟩, sq ⟨z.1.2, (sub z.2).2⟩)
            continuous_toFun :=
              (sp.continuous.comp
                ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
              (sq.continuous.comp
                ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
        let pieceHom (idx : data.indexType k) :
            ((p.prodMap q).comp (pieceSec idx)).Homotopy
              (subtypeVal (data.piece k idx : Set (B × B'))) :=
          let i := data.fstIdx k idx
          let j := data.sndIdx k idx
          let Hp := (cp.hasHomotopySection i).choose_spec.some
          let Hq := (cq.hasHomotopySection j).choose_spec.some
          let sub := data.piece_subset k idx
          { toFun := fun q' ↦
              (Hp (q'.1, ⟨q'.2.1.1, (sub q'.2.2).1⟩), Hq (q'.1, ⟨q'.2.1.2, (sub q'.2.2).2⟩))
            continuous_toFun :=
              (Hp.continuous.comp (continuous_fst.prodMk
                ((continuous_fst.comp
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _))).prodMk
              (Hq.continuous.comp (continuous_fst.prodMk
                ((continuous_snd.comp
                  (continuous_subtype_val.comp continuous_snd)).subtype_mk _)))
            map_zero_left := fun z ↦ Prod.ext
              (Hp.apply_zero ⟨z.1.1, (sub z.2).1⟩) (Hq.apply_zero ⟨z.1.2, (sub z.2).2⟩)
            map_one_left := fun z ↦ Prod.ext
              (Hp.apply_one ⟨z.1.1, (sub z.2).1⟩) (Hq.apply_one ⟨z.1.2, (sub z.2).2⟩) }
        let gluedSec := gluePairwiseDisjointOpens (data.piece k) (data.disjoint k) pieceSec
        let toUnion : C(data.opens k, (⋃ idx, (data.piece k idx : Set (B × B')) : Set (B × B'))) :=
          { toFun := fun z ↦ ⟨z.1, (data.piece_iUnion k).symm ▸ z.2⟩
            continuous_toFun := continuous_subtype_val.subtype_mk _ }
        let cylOpens : data.indexType k → Opens (I × (B × B')) := fun idx ↦
          Opens.comap ContinuousMap.snd (data.piece k idx)
        let pieceCyl (idx : data.indexType k) : C(cylOpens idx, B × B') :=
          { toFun := fun q' ↦ pieceHom idx (q'.1.1, ⟨q'.1.2, q'.2⟩)
            continuous_toFun := (pieceHom idx).continuous.comp
              ((continuous_fst.comp continuous_subtype_val).prodMk
                ((continuous_snd.comp continuous_subtype_val).subtype_mk _)) }
        have hcylDisj : Pairwise (Disjoint on fun idx ↦ (cylOpens idx : Set (I × (B × B')))) := by
          intro idx₁ idx₂ hne'
          change Disjoint (cylOpens idx₁ : Set (I × (B × B'))) (cylOpens idx₂ : Set (I × (B × B')))
          rw [Set.disjoint_left]
          intro q' hq₁ hq₂
          exact Set.disjoint_left.mp (data.disjoint k hne') hq₁ hq₂
        let gluedHom := gluePairwiseDisjointOpens cylOpens hcylDisj pieceCyl
        have hcylUnion : (⋃ idx, (cylOpens idx : Set (I × (B × B')))) =
            (univ : Set I) ×ˢ (data.opens k : Set (B × B')) := by
          rw [← data.piece_iUnion k]
          ext q'
          simp [cylOpens]
        let toCyl : C(I × (data.opens k : Set (B × B')),
            (⋃ idx, (cylOpens idx : Set (I × (B × B'))) : Set (I × (B × B')))) :=
          { toFun := fun q' ↦ ⟨(q'.1, q'.2.1), hcylUnion ▸ ⟨mem_univ q'.1, q'.2.2⟩⟩
            continuous_toFun :=
              (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _ }
        refine ⟨gluedSec.comp toUnion, ⟨{
          toContinuousMap := gluedHom.comp toCyl
          map_zero_left := fun z ↦ by
            have hmem := (hcylUnion ▸ ⟨mem_univ (0 : I), z.2⟩ :
              ((0 : I), z.1) ∈ ⋃ idx, (cylOpens idx : Set (I × (B × B'))))
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp hmem
            change gluedHom ⟨((0 : I), z.1), hmem⟩ = (p.prodMap q) (gluedSec (toUnion z))
            rw [gluePairwiseDisjointOpens_apply cylOpens hcylDisj pieceCyl idx _ hidx hmem]
            have hsec := gluePairwiseDisjointOpens_apply (data.piece k) (data.disjoint k)
              pieceSec idx z.1 hidx ((data.piece_iUnion k).symm ▸ z.2)
            change (pieceHom idx) ((0 : I), ⟨z.1, hidx⟩) =
              (p.prodMap q) (gluedSec ⟨z.1, (data.piece_iUnion k).symm ▸ z.2⟩)
            rw [hsec]
            exact (pieceHom idx).apply_zero ⟨z.1, hidx⟩
          map_one_left := fun z ↦ by
            have hmem := (hcylUnion ▸ ⟨mem_univ (1 : I), z.2⟩ :
              ((1 : I), z.1) ∈ ⋃ idx, (cylOpens idx : Set (I × (B × B'))))
            obtain ⟨idx, hidx⟩ := mem_iUnion.mp hmem
            change gluedHom ⟨((1 : I), z.1), hmem⟩ = z
            rw [gluePairwiseDisjointOpens_apply cylOpens hcylDisj pieceCyl idx _ hidx hmem]
            exact (pieceHom idx).apply_one ⟨z.1, hidx⟩ }⟩⟩ }
    have hle := scov.sectionalCategoryCount_le
    rw [TauCeti.sectionalCategory_def, ← Nat.cast_add]
    exact tsub_le_iff_right.mpr (by simpa [Nat.cast_add] using hle)

end NormalProduct

/-! ### 4. Lusternik--Schnirelmann Category of a Map -/

section MapLSCategory

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Normalized Lusternik--Schnirelmann category `cat(f) ∈ ℕ∞` of a continuous map `f : C(X, Y)`:
the least `n ≥ 0` such that `X` can be covered by `n + 1` open subsets on each of which the
restriction of `f` is nullhomotopic (truncated to `0` on empty `X`). -/
@[expose] noncomputable def lsCategoryMap (f : C(X, Y)) : ℕ∞ :=
  (⨅ (k : ℕ) (_ : ∃ U : Fin k → Opens X, (⋃ i, (U i : Set X)) = univ ∧
    ∀ i, (f.comp (subtypeVal (U i : Set X))).Nullhomotopic), (k : ℕ∞)) - 1

/-- Definitional unfolding of `lsCategoryMap`. -/
theorem lsCategoryMap_def (f : C(X, Y)) :
    lsCategoryMap f =
      (⨅ (k : ℕ) (_ : ∃ U : Fin k → Opens X, (⋃ i, (U i : Set X)) = univ ∧
        ∀ i, (f.comp (subtypeVal (U i : Set X))).Nullhomotopic), (k : ℕ∞)) - 1 := rfl

/-- For any constant map `f`, `lsCategoryMap f = 0`. -/
theorem lsCategoryMap_const (y₀ : Y) :
    lsCategoryMap (ContinuousMap.const X y₀) = 0 := by
  rw [lsCategoryMap_def]
  have h1 : (⨅ (k : ℕ) (_ : ∃ U : Fin k → Opens X, (⋃ i, (U i : Set X)) = univ ∧
      ∀ i, ((ContinuousMap.const X y₀).comp (subtypeVal (U i : Set X))).Nullhomotopic),
      (k : ℕ∞)) ≤ 1 := by
    refine iInf₂_le 1 ⟨fun _ ↦ ⊤, by ext x; simp, fun _ ↦ ?_⟩
    exact ⟨y₀, Homotopic.refl _⟩
  exact tsub_eq_zero_iff_le.mpr h1

/-- For the identity map on `X`, `lsCategoryMap (ContinuousMap.id X) = normalizedLSCategory X`. -/
theorem lsCategoryMap_id_eq :
    lsCategoryMap (ContinuousMap.id X) = TauCeti.normalizedLSCategory X := by
  rw [lsCategoryMap_def, TauCeti.normalizedLSCategory_def]
  congr 1
  refine le_antisymm ?_ ?_
  · cases hcat : TauCeti.lsCategoryCount X univ with
    | top => exact le_top
    | coe k =>
      obtain ⟨c⟩ := TauCeti.nonempty_lsCategoricalCover_of_lsCategoryCount_eq hcat
      refine iInf₂_le k ⟨c.opens, ?_, fun i ↦ ?_⟩
      · exact eq_univ_of_forall fun x ↦ c.subset_iUnion (mem_univ x)
      · simpa [ContinuousMap.id_comp] using c.nullhomotopic i
  · refine le_iInf₂ fun k h ↦ ?_
    obtain ⟨U, hU, hnull⟩ := h
    exact TauCeti.LSCategoricalCover.lsCategoryCount_le {
      opens := U
      subset_iUnion := fun x _ ↦ hU ▸ mem_univ x
      nullhomotopic := fun i ↦ by simpa [ContinuousMap.id_comp] using hnull i }

end MapLSCategory

end HomotopicDistance

end Papers.arxiv_2209_06494

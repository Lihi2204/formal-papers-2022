module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sinan Hu, Yuejian Peng, "The Ramsey Number
   for a Forest versus Disjoint Union of Complete Graphs", arXiv:2201.04884,
   https://arxiv.org/abs/2201.04884. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Ramsey.BurrGoodness
public import PaperLib.Combinatorics.Domination.Product
public import TauCeti.Combinatorics.SimpleGraph.PathGraph

import PaperLib.Combinatorics.GirthRamseyTheory.ForestRamsey
import PaperLib.Combinatorics.Ramsey.StahlMatching

/-!
# Gould–Jacobson Bounds and Disconnected Ramsey Goodness

This module formalizes the component-order invariants, the Gould–Jacobson lower bound (together
with its sharp repair under $s(H) \le j_0$ and counterexample without $s(H) \le j_0$), and
disconnected Ramsey goodness (together with its consistency with Burr's connected definition and
counterexamples to the literal reversed inequality $s(H) \ge j_0$) from Section 4 of Sinan Hu and
Yuejian Peng, *The Ramsey Number for a Forest versus Disjoint Union of Complete Graphs*
(`arXiv:2201.04884v2`).

## Main declarations

- **Invariants**: `componentOrder`, `componentOrderSet`, `maxComponentOrder`,
  `componentMultiplicity`, `tailVertexCount`, `gouldJacobsonObjInt`, `gouldJacobsonBoundInt`,
  `gouldJacobsonMaxOrder`, `componentExcessInt`.
- **Theorem 4.1 (`\label{GJ}`) lower bound**: `le_edgeRamseyNumber₂_gouldJacobsonObjInt`,
  `gouldJacobsonBoundInt_le_edgeRamseyNumber₂`,
  `gouldJacobsonBoundInt_le_edgeRamseyNumber₂_of_hasNoIsolatedVertices`, and the literal lower-bound
  refutation `not_gouldJacobsonBoundInt_le_cliqueUnion_four_two_doubleStar` (`4 K_2` vs `S_{2,2}`).
- **Disconnected Ramsey goodness**: `IsDisconnectedRamseyGood`,
  `isDisconnectedRamseyGood_iff_of_iso`, `isDisconnectedRamseyGood_iff_isRamseyGood_of_connected`,
  plus the literal reversed-inequality predicate `IsLiteralPaperDisconnectedGood` and refutations
  `not_isLiteralPaperDisconnectedGood_pathGraph_three_top_three` and
  `not_isLiteralPaperDisconnectedGood_sum_pathGraph_top_three`.

## Source correspondence

Corresponds to `HSNPYJ.tex` (`arXiv:2201.04884v2`):
- Theorem 4.1 (`\label{GJ}`, lines 537–543) lower bound and counterexample.
- Section 4 disconnected Ramsey goodness and consistency with Burr's definition (lines 545–546).

## Formalization notes

Documents two repairable Section 4 discrepancies in `arXiv:2201.04884v2` (see
`Papers/arxiv-2201.04884/README.md` under `## Formalization Notes`): missing $s(H) \le j_0$ in
Theorem 4.1 (`4 K_2` vs `S_{2,2}`) and reversed $s(H) \ge j_0$ in Section 4 goodness (`P_3` and
`P_3 ⊕_g P_4` vs `K_3`).
-/

public section

namespace Papers.arxiv_2201_04884

open SimpleGraph

/-! ### 1. Component-Order and Gould–Jacobson Invariants -/

section Invariants

variable {V W : Type*}

/-- Vertex order $|V(c)|$ of a connected component `c` of a simple graph `F`. -/
noncomputable def componentOrder (F : SimpleGraph V) (c : F.ConnectedComponent) : ℕ := Nat.card c

/-- Definitional unfolding of `componentOrder`. -/
lemma componentOrder_def (F : SimpleGraph V) (c : F.ConnectedComponent) :
    componentOrder F c = Nat.card c := by rfl

/-- Every connected component of a finite simple graph has at least one vertex. -/
theorem one_le_componentOrder [Finite V] (F : SimpleGraph V) (c : F.ConnectedComponent) :
    1 ≤ componentOrder F c := by
  have := c.nonempty_supp.to_subtype; rw [componentOrder_def]; exact Nat.card_pos

/-- In a connected graph, every connected component has order equal to `Nat.card V`. -/
theorem componentOrder_eq_of_connected {F : SimpleGraph V} (hF : F.Connected)
    (c : F.ConnectedComponent) : componentOrder F c = Nat.card V := by
  have hmem : ∀ v : V, v ∈ c := fun v ↦ by
    induction c using ConnectedComponent.ind with
    | h u => exact ConnectedComponent.eq.mpr (hF.preconnected v u)
  rw [componentOrder_def]; exact Nat.card_congr (Equiv.subtypeUnivEquiv hmem)

/-- Finite set of distinct connected-component orders of a finite simple graph `F`. -/
noncomputable def componentOrderSet [Finite V] (F : SimpleGraph V) : Finset ℕ :=
  (Set.finite_range (componentOrder F)).toFinset

/-- Definitional unfolding of `componentOrderSet`. -/
lemma componentOrderSet_def [Finite V] (F : SimpleGraph V) :
    componentOrderSet F = (Set.finite_range (componentOrder F)).toFinset := by rfl

/-- Membership characterization for `componentOrderSet`. -/
@[simp, grind =]
theorem mem_componentOrderSet_iff [Finite V] {F : SimpleGraph V} {j : ℕ} :
    j ∈ componentOrderSet F ↔ ∃ c : F.ConnectedComponent, componentOrder F c = j := by
  rw [componentOrderSet_def, Set.Finite.mem_toFinset, Set.mem_range]

/-- The order of any connected component belongs to `componentOrderSet F`. -/
theorem componentOrder_mem_componentOrderSet [Finite V] (F : SimpleGraph V)
    (c : F.ConnectedComponent) : componentOrder F c ∈ componentOrderSet F :=
  mem_componentOrderSet_iff.mpr ⟨c, rfl⟩

/-- A nonempty finite graph has a nonempty set of component orders. -/
theorem componentOrderSet_nonempty [Finite V] [Nonempty V] (F : SimpleGraph V) :
    (componentOrderSet F).Nonempty :=
  ⟨_, componentOrder_mem_componentOrderSet F (F.connectedComponentMk (Classical.arbitrary V))⟩

/-- Every order occurring in `componentOrderSet F` is at least `1`. -/
theorem one_le_of_mem_componentOrderSet [Finite V] {F : SimpleGraph V} {j : ℕ}
    (hj : j ∈ componentOrderSet F) : 1 ≤ j := by
  obtain ⟨c, rfl⟩ := mem_componentOrderSet_iff.mp hj; exact one_le_componentOrder F c

/-- For a finite connected graph on `V`, `componentOrderSet F = {Nat.card V}`. -/
theorem componentOrderSet_eq_singleton_of_connected [Finite V] {F : SimpleGraph V}
    (hF : F.Connected) : componentOrderSet F = {Nat.card V} := by
  ext j; rw [mem_componentOrderSet_iff, Finset.mem_singleton]
  refine ⟨fun ⟨c, hc⟩ ↦ hc ▸ componentOrder_eq_of_connected hF c, fun hj ↦ ?_⟩
  have := hF.nonempty; let c := F.connectedComponentMk (Classical.arbitrary V)
  exact ⟨c, (componentOrder_eq_of_connected hF c).trans hj.symm⟩

/-- Maximum connected-component order of a finite simple graph `F` (`0` when `V` is empty). -/
noncomputable def maxComponentOrder [Finite V] (F : SimpleGraph V) : ℕ :=
  (componentOrderSet F).sup id

/-- Definitional unfolding of `maxComponentOrder`. -/
lemma maxComponentOrder_def [Finite V] (F : SimpleGraph V) :
    maxComponentOrder F = (componentOrderSet F).sup id := by rfl

/-- Every connected component order is at most `maxComponentOrder F`. -/
theorem le_maxComponentOrder [Finite V] (F : SimpleGraph V) (c : F.ConnectedComponent) :
    componentOrder F c ≤ maxComponentOrder F :=
  Finset.le_sup (f := id) (componentOrder_mem_componentOrderSet F c)

/-- Every element of `componentOrderSet F` is at most `maxComponentOrder F`. -/
theorem le_maxComponentOrder_of_mem [Finite V] {F : SimpleGraph V} {j : ℕ}
    (hj : j ∈ componentOrderSet F) : j ≤ maxComponentOrder F := Finset.le_sup (f := id) hj

/-- In a nonempty finite graph, `maxComponentOrder F` is attained by some component. -/
theorem maxComponentOrder_mem [Finite V] [Nonempty V] (F : SimpleGraph V) :
    maxComponentOrder F ∈ componentOrderSet F := by
  obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_sup' (componentOrderSet_nonempty F) (id : ℕ → ℕ)
  rw [maxComponentOrder_def, ← Finset.sup'_eq_sup (componentOrderSet_nonempty F), eq]; exact hj

/-- For a finite connected graph on `V`, `maxComponentOrder F = Nat.card V`. -/
theorem maxComponentOrder_eq_card_of_connected [Finite V] {F : SimpleGraph V}
    (hF : F.Connected) : maxComponentOrder F = Nat.card V := by
  rw [maxComponentOrder_def, componentOrderSet_eq_singleton_of_connected hF]; simp

/-- Number of connected components of `F` having exactly `i` vertices. -/
noncomputable def componentMultiplicity (F : SimpleGraph V) (i : ℕ) : ℕ :=
  Nat.card {c : F.ConnectedComponent // componentOrder F c = i}

/-- Definitional unfolding of `componentMultiplicity`. -/
lemma componentMultiplicity_def (F : SimpleGraph V) (i : ℕ) :
    componentMultiplicity F i = Nat.card {c : F.ConnectedComponent // componentOrder F c = i} := by
  rfl

/-- `componentMultiplicity F i` is positive if and only if `i ∈ componentOrderSet F`. -/
theorem componentMultiplicity_pos_iff [Finite V] {F : SimpleGraph V} {i : ℕ} :
    0 < componentMultiplicity F i ↔ i ∈ componentOrderSet F := by
  rw [componentMultiplicity_def, mem_componentOrderSet_iff, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨c, hc⟩, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨⟨c, hc⟩, inferInstance⟩⟩

/-- Total number of vertices of `F` lying in connected components of order at least `j`. -/
noncomputable def tailVertexCount [Finite V] (F : SimpleGraph V) (j : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc j (maxComponentOrder F), i * componentMultiplicity F i

/-- Definitional unfolding of `tailVertexCount`. -/
lemma tailVertexCount_def [Finite V] (F : SimpleGraph V) (j : ℕ) :
    tailVertexCount F j =
      ∑ i ∈ Finset.Icc j (maxComponentOrder F), i * componentMultiplicity F i := by rfl

/-- `tailVertexCount F j` equals the sum of component orders over components of order `≥ j`. -/
theorem tailVertexCount_eq_sum_connectedComponents [Finite V] (F : SimpleGraph V)
    [Fintype F.ConnectedComponent] (j : ℕ) : tailVertexCount F j =
      ∑ c : F.ConnectedComponent, if j ≤ componentOrder F c then componentOrder F c else 0 := by
  classical
  rw [tailVertexCount_def, ← Finset.sum_filter, ← Finset.sum_fiberwise_of_maps_to fun c hc ↦
    Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hc).2, le_maxComponentOrder F c⟩]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ (Finset.mem_filter.mp hc).2, Finset.sum_const, smul_eq_mul,
    mul_comm, componentMultiplicity_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine congrArg (· * i) <| Fintype.card_congr <| Equiv.subtypeEquivRight fun c ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ ⟨(Finset.mem_Icc.mp hi).1.trans_eq h.symm, h⟩, And.right⟩

/-- `tailVertexCount F j` equals the number of vertices in components of order at least `j`. -/
theorem tailVertexCount_eq_card_subtype [Finite V] (F : SimpleGraph V) (j : ℕ) :
    tailVertexCount F j = Nat.card {v : V // j ≤ componentOrder F (F.connectedComponentMk v)} := by
  classical
  have : Fintype F.ConnectedComponent := Fintype.ofFinite _
  let s := Finset.univ.filter fun c : F.ConnectedComponent ↦ j ≤ componentOrder F c
  let e : {v : V // j ≤ componentOrder F (F.connectedComponentMk v)} ≃ Σ c : s, c.1 :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨⟨_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩, ⟨v, rfl⟩⟩
      invFun := fun ⟨⟨c, hc⟩, ⟨v, hv⟩⟩ ↦ ⟨v, by
        rw [show F.connectedComponentMk v = c from hv]; exact (Finset.mem_filter.mp hc).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨c, _⟩, ⟨v, hv⟩⟩ ↦ by have h : _ = c := hv; subst h; rfl }
  rw [tailVertexCount_eq_sum_connectedComponents, ← Finset.sum_filter, Nat.card_congr e,
    Nat.card_sigma, Finset.sum_coe_sort s (fun c ↦ Nat.card c)]
  exact Finset.sum_congr rfl fun c _ ↦ componentOrder_def F c

/-- `tailVertexCount F 0` equals `Nat.card V`. -/
theorem tailVertexCount_zero [Finite V] (F : SimpleGraph V) :
    tailVertexCount F 0 = Nat.card V := by
  rw [tailVertexCount_eq_card_subtype]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Nat.zero_le _)

/-- If `j ∈ componentOrderSet F`, then `j ≤ tailVertexCount F j`. -/
theorem le_tailVertexCount_of_mem [Finite V] {F : SimpleGraph V} {j : ℕ}
    (hj : j ∈ componentOrderSet F) : j ≤ tailVertexCount F j := by
  rw [tailVertexCount_def]
  exact (Nat.le_mul_of_pos_right j (componentMultiplicity_pos_iff.mpr hj)).trans
    (Finset.single_le_sum (f := fun i ↦ i * componentMultiplicity F i)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨le_rfl, le_maxComponentOrder_of_mem hj⟩))

/-- For a connected finite graph `F` and `j ≤ Nat.card V`, `tailVertexCount F j = Nat.card V`. -/
theorem tailVertexCount_eq_card_of_connected_of_le [Finite V] {F : SimpleGraph V}
    (hF : F.Connected) {j : ℕ} (hj : j ≤ Nat.card V) : tailVertexCount F j = Nat.card V := by
  rw [tailVertexCount_eq_card_subtype]
  exact Nat.card_congr (Equiv.subtypeUnivEquiv fun v ↦ by rwa [componentOrder_eq_of_connected hF])

/-- Integer-valued objective at component order `j` in the Gould–Jacobson formula. -/
noncomputable def gouldJacobsonObjInt [Finite V]
    (F : SimpleGraph V) (H : SimpleGraph W) (j : ℕ) : ℤ :=
  ((j : ℤ) - 1) * ((H.chromaticNumber.toNat : ℤ) - 2) + (tailVertexCount F j : ℤ)

/-- Definitional unfolding of `gouldJacobsonObjInt`. -/
lemma gouldJacobsonObjInt_def [Finite V] (F : SimpleGraph V) (H : SimpleGraph W)
    (j : ℕ) : gouldJacobsonObjInt F H j =
      ((j : ℤ) - 1) * ((H.chromaticNumber.toNat : ℤ) - 2) + (tailVertexCount F j : ℤ) := by rfl

/-- The Gould–Jacobson integer lower bound `p(F, H)`, evaluating to `0` when `V` is empty. -/
noncomputable def gouldJacobsonBoundInt [Finite V]
    (F : SimpleGraph V) (H : SimpleGraph W) : ℤ :=
  if h : (componentOrderSet F).Nonempty then
    (componentOrderSet F).sup' h (gouldJacobsonObjInt F H) + (H.chromaticSurplus : ℤ) - 1
  else 0

/-- Definitional unfolding of `gouldJacobsonBoundInt`. -/
lemma gouldJacobsonBoundInt_def [Finite V] (F : SimpleGraph V) (H : SimpleGraph W) :
    gouldJacobsonBoundInt F H = if h : (componentOrderSet F).Nonempty then
      (componentOrderSet F).sup' h (gouldJacobsonObjInt F H) + (H.chromaticSurplus : ℤ) - 1
    else 0 := by rfl

/-- Any `j ∈ componentOrderSet F` obeys `gouldJacobsonObjInt F H j + s(H) - 1 ≤ p(F, H)`. -/
theorem gouldJacobsonObjInt_add_le_gouldJacobsonBoundInt [Finite V]
    {F : SimpleGraph V} {H : SimpleGraph W} {j : ℕ} (hj : j ∈ componentOrderSet F) :
    gouldJacobsonObjInt F H j + (H.chromaticSurplus : ℤ) - 1 ≤ gouldJacobsonBoundInt F H := by
  have hne : (componentOrderSet F).Nonempty := ⟨j, hj⟩
  rw [gouldJacobsonBoundInt_def]; simp only [hne, ↓reduceDIte]
  linarith [Finset.le_sup' (gouldJacobsonObjInt F H) hj]

/-- Largest component order `j₀ ∈ componentOrderSet F` attaining `sup' (gouldJacobsonObjInt)`. -/
noncomputable def gouldJacobsonMaxOrder [Finite V]
    (F : SimpleGraph V) (H : SimpleGraph W) : ℕ :=
  if h : (componentOrderSet F).Nonempty then
    ((componentOrderSet F).filter fun j ↦
      gouldJacobsonObjInt F H j = (componentOrderSet F).sup' h (gouldJacobsonObjInt F H)).max'
      (by obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_sup' h (gouldJacobsonObjInt F H)
          exact ⟨j, Finset.mem_filter.mpr ⟨hj, eq.symm⟩⟩)
  else 0

/-- Definitional unfolding of `gouldJacobsonMaxOrder`. -/
lemma gouldJacobsonMaxOrder_def [Finite V] (F : SimpleGraph V) (H : SimpleGraph W) :
    gouldJacobsonMaxOrder F H = if h : (componentOrderSet F).Nonempty then
      ((componentOrderSet F).filter fun j ↦ gouldJacobsonObjInt F H j =
        (componentOrderSet F).sup' h (gouldJacobsonObjInt F H)).max'
        (by obtain ⟨j, hj, eq⟩ := Finset.exists_mem_eq_sup' h (gouldJacobsonObjInt F H)
            exact ⟨j, Finset.mem_filter.mpr ⟨hj, eq.symm⟩⟩)
    else 0 := by rfl

/-- When `V` is nonempty, `gouldJacobsonMaxOrder F H ∈ componentOrderSet F`. -/
theorem gouldJacobsonMaxOrder_mem [Finite V] [Nonempty V]
    (F : SimpleGraph V) (H : SimpleGraph W) : gouldJacobsonMaxOrder F H ∈ componentOrderSet F := by
  rw [gouldJacobsonMaxOrder_def]; simp only [componentOrderSet_nonempty F, ↓reduceDIte]
  exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1

/-- At `j₀ = gouldJacobsonMaxOrder F H`, `gouldJacobsonObjInt F H j₀ + s(H) - 1 = p(F, H)`. -/
theorem gouldJacobsonObjInt_maxOrder [Finite V] [Nonempty V]
    (F : SimpleGraph V) (H : SimpleGraph W) :
    gouldJacobsonObjInt F H (gouldJacobsonMaxOrder F H) + (H.chromaticSurplus : ℤ) - 1 =
      gouldJacobsonBoundInt F H := by
  rw [gouldJacobsonMaxOrder_def, gouldJacobsonBoundInt_def]
  simp only [componentOrderSet_nonempty F, ↓reduceDIte]
  set s := (componentOrderSet F).filter fun j ↦ gouldJacobsonObjInt F H j =
    (componentOrderSet F).sup' (componentOrderSet_nonempty F) (gouldJacobsonObjInt F H)
  have hmem : ∀ hne : s.Nonempty, gouldJacobsonObjInt F H (s.max' hne) =
      (componentOrderSet F).sup' (componentOrderSet_nonempty F) (gouldJacobsonObjInt F H) :=
    fun hne ↦ (Finset.mem_filter.mp (Finset.max'_mem s hne)).2
  rw [hmem]

/-- Any `j ∈ componentOrderSet F` attaining the maximum objective obeys `j ≤ j₀`. -/
theorem le_gouldJacobsonMaxOrder_of_eq [Finite V] [Nonempty V]
    {F : SimpleGraph V} {H : SimpleGraph W} {j : ℕ} (hj : j ∈ componentOrderSet F)
    (heq : gouldJacobsonObjInt F H j = gouldJacobsonObjInt F H (gouldJacobsonMaxOrder F H)) :
    j ≤ gouldJacobsonMaxOrder F H := by
  have hne := componentOrderSet_nonempty F; have h1 := gouldJacobsonObjInt_maxOrder F H
  rw [gouldJacobsonBoundInt_def] at h1; simp only [hne, ↓reduceDIte] at h1
  rw [gouldJacobsonMaxOrder_def]; simp only [hne, ↓reduceDIte]
  exact Finset.le_max' _ j (Finset.mem_filter.mpr ⟨hj, by omega⟩)

/-- For a finite connected graph `F` on `V`, `gouldJacobsonMaxOrder F H = Nat.card V`. -/
theorem gouldJacobsonMaxOrder_eq_card_of_connected [Finite V] {F : SimpleGraph V}
    (hF : F.Connected) (H : SimpleGraph W) : gouldJacobsonMaxOrder F H = Nat.card V := by
  have := hF.nonempty; have hmem := gouldJacobsonMaxOrder_mem F H
  rwa [componentOrderSet_eq_singleton_of_connected hF, Finset.mem_singleton] at hmem

/-- For connected `F`, `gouldJacobsonBoundInt F H = (|V| - 1)(χ(H) - 1) + s(H)` in `ℤ`. -/
theorem gouldJacobsonBoundInt_eq_of_connected [Finite V] {F : SimpleGraph V}
    (hF : F.Connected) (H : SimpleGraph W) : gouldJacobsonBoundInt F H =
      ((Nat.card V : ℤ) - 1) * ((H.chromaticNumber.toNat : ℤ) - 1) +
        (H.chromaticSurplus : ℤ) := by
  have := hF.nonempty
  rw [← gouldJacobsonObjInt_maxOrder F H, gouldJacobsonMaxOrder_eq_card_of_connected hF,
    gouldJacobsonObjInt_def, tailVertexCount_eq_card_of_connected_of_le hF le_rfl]; ring

/-- Excess `β_c` of a connected component `c` of `F` over Burr's lower bound against `H`. -/
noncomputable def componentExcessInt (F : SimpleGraph V) (H : SimpleGraph W)
    (c : F.ConnectedComponent) : ℤ :=
  (edgeRamseyNumber₂ c.toSimpleGraph H : ℤ) -
    ((componentOrder F c : ℤ) - 1) * ((H.chromaticNumber.toNat : ℤ) - 1) - (H.chromaticSurplus : ℤ)

/-- Definitional unfolding of `componentExcessInt`. -/
lemma componentExcessInt_def (F : SimpleGraph V) (H : SimpleGraph W) (c : F.ConnectedComponent) :
    componentExcessInt F H c = (edgeRamseyNumber₂ c.toSimpleGraph H : ℤ) -
      ((componentOrder F c : ℤ) - 1) * ((H.chromaticNumber.toNat : ℤ) - 1) -
      (H.chromaticSurplus : ℤ) := by rfl

end Invariants

/-! ### 2. Gould–Jacobson Lower Bound, Repair, and Counterexample -/

section GouldJacobsonLowerBound

variable {V W : Type*}

/-- **Gould–Jacobson lower bound for a single component order `j`.** -/
theorem le_edgeRamseyNumber₂_gouldJacobsonObjInt [Finite V] [Finite W] [Nonempty W]
    {F : SimpleGraph V} {H : SimpleGraph W} {j : ℕ} (hj : j ∈ componentOrderSet F)
    (hsj : H.chromaticSurplus ≤ j) (hk2 : 2 ≤ H.chromaticNumber.toNat) :
    gouldJacobsonObjInt F H j + (H.chromaticSurplus : ℤ) - 1 ≤ (edgeRamseyNumber₂ F H : ℤ) := by
  set k := H.chromaticNumber.toNat; set s := H.chromaticSurplus; set T := tailVertexCount F j
  have hs1 : 1 ≤ s := one_le_chromaticSurplus H; have hjT : j ≤ T := le_tailVertexCount_of_mem hj
  let sizes : Fin k → ℕ := fun t ↦ if t.val = 0 then T - 1 else if t.val = 1 then s - 1 else j - 1
  let Γ := cliqueUnion sizes
  have hsig : ∀ {a b : Σ t : Fin k, Fin (sizes t)}, a.1 = b.1 → (a.2 : ℕ) = (b.2 : ℕ) → a = b :=
    by rintro ⟨t, _⟩ ⟨_, _⟩ rfl h; exact congrArg (Sigma.mk t) (Fin.ext h)
  have havoidH : ¬ H ⊑ Γᶜ := by
    rintro ⟨f⟩
    let c : Γᶜ.Coloring (Fin k) := Coloring.mk (fun u ↦ u.1) fun {u v} huv hq ↦ by
      rw [compl_adj] at huv; exact huv.2 ⟨huv.1, hq⟩
    let i₁ : Fin k := ⟨1, by omega⟩
    have hsurp := chromaticSurplus_le_card_fiber (c.comp f.toHom) i₁
    have hinj := Nat.card_le_card_of_injective
      (fun ⟨w, hw⟩ ↦ Fin.cast (congrArg sizes hw) (f w).2 :
        {w : W // (c.comp f.toHom) w = i₁} → Fin (sizes i₁)) fun ⟨_, hw₁⟩ ⟨_, hw₂⟩ heq ↦
        Subtype.ext (f.injective (hsig (hw₁.trans hw₂.symm) (congrArg Fin.val heq)))
    rw [Nat.card_fin] at hinj; have : sizes i₁ = s - 1 := by simp [sizes, i₁]
    omega
  have havoidF : ¬ F ⊑ Γ := by
    rintro ⟨f⟩
    let S := {v : V // j ≤ componentOrder F (F.connectedComponentMk v)}
    let i₀ : Fin k := ⟨0, by omega⟩
    have hwalk : ∀ {u v : V}, F.Walk u v → (f u).1 = (f v).1 := fun p ↦ by
      induction p with | nil => rfl | cons h _ ih => exact (f.toHom.map_adj h).2.trans ih
    have hzero : ∀ v : S, (f v.1).1 = i₀ := fun ⟨v, hv⟩ ↦ by
      set t₀ := (f v).1; let c := F.connectedComponentMk v
      have hconst : ∀ x : c, (f x.1).1 = t₀ := fun ⟨x, hx⟩ ↦ by
        obtain ⟨p⟩ := c.connected_toSimpleGraph.preconnected ⟨v, rfl⟩ ⟨x, hx⟩
        exact (hwalk (p.map c.toSimpleGraph_hom)).symm
      have hle := Nat.card_le_card_of_injective
        (fun x : c ↦ Fin.cast (congrArg sizes (hconst x)) (f x.1).2) fun x y hxy ↦
          Subtype.ext (f.injective (hsig ((hconst x).trans (hconst y).symm) (congrArg Fin.val hxy)))
      rw [Nat.card_fin] at hle; change j ≤ Nat.card c at hv; refine Fin.ext ?_; by_contra hne0
      dsimp [sizes] at hle; split_ifs at hle with h0 h1; exacts [hne0 h0, by omega, by omega]
    have hle := Nat.card_le_card_of_injective
      (fun v : S ↦ Fin.cast (congrArg sizes (hzero v)) (f v.1).2) fun u v huv ↦
        Subtype.ext (f.injective (hsig ((hzero u).trans (hzero v).symm) (congrArg Fin.val huv)))
    have : sizes i₀ = T - 1 := by simp [sizes, i₀]
    rw [Nat.card_fin, ← tailVertexCount_eq_card_subtype] at hle; omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid havoidF havoidH
  have hcard : Nat.card (Σ t : Fin k, Fin (sizes t)) = (T - 1) + (s - 1) + (k - 2) * (j - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]; simp_rw [Fintype.card_fin]
    obtain ⟨k', hk'⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [Fintype.sum_equiv (finCongr hk') _ (fun t : Fin (k' + 2) ↦
          if t.val = 0 then T - 1 else if t.val = 1 then s - 1 else j - 1)
          (fun _ ↦ by simp [sizes]), Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp [Fin.val_succ, show k' = k - 2 by omega]; ring
  rw [hcard] at hlt; have hltZ := Int.ofNat_lt.mpr hlt
  have hsub : ((T - 1 : ℕ) : ℤ) = (T : ℤ) - 1 ∧ ((s - 1 : ℕ) : ℤ) = (s : ℤ) - 1 ∧
      ((k - 2 : ℕ) : ℤ) = (k : ℤ) - 2 ∧ ((j - 1 : ℕ) : ℤ) = (j : ℤ) - 1 := by omega
  rw [gouldJacobsonObjInt_def]; push_cast at hltZ ⊢
  rw [hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2] at hltZ; linarith

/-- **Repaired Gould–Jacobson lower bound.** When `2 ≤ H.chromaticNumber.toNat` and
`H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H`, `p(F, H) ≤ R(F, H)`. -/
theorem gouldJacobsonBoundInt_le_edgeRamseyNumber₂ [Finite V] [Finite W] [Nonempty V] [Nonempty W]
    {F : SimpleGraph V} {H : SimpleGraph W} (hk2 : 2 ≤ H.chromaticNumber.toNat)
    (hs : H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H) :
    gouldJacobsonBoundInt F H ≤ (edgeRamseyNumber₂ F H : ℤ) := by
  rw [← gouldJacobsonObjInt_maxOrder F H]
  exact le_edgeRamseyNumber₂_gouldJacobsonObjInt (gouldJacobsonMaxOrder_mem F H) hs hk2

/-- Variant of `gouldJacobsonBoundInt_le_edgeRamseyNumber₂` assuming `H.HasNoIsolatedVertices`. -/
theorem gouldJacobsonBoundInt_le_edgeRamseyNumber₂_of_hasNoIsolatedVertices [Finite V] [Finite W]
    [Nonempty V] [Nonempty W] {F : SimpleGraph V} {H : SimpleGraph W}
    (hH : H.HasNoIsolatedVertices) (hs : H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H) :
    gouldJacobsonBoundInt F H ≤ (edgeRamseyNumber₂ F H : ℤ) :=
  gouldJacobsonBoundInt_le_edgeRamseyNumber₂ hH.two_le_chromaticNumber_toNat hs

private lemma doubleStar_two_two_isContained_compl {U : Type*} {Γ : SimpleGraph U}
    {c₁ c₂ x₁ x₂ y₁ y₂ : U} (hnodup : [c₁, c₂, x₁, x₂, y₁, y₂].Nodup)
    (hc12 : ¬ Γ.Adj c₁ c₂) (hx1 : ¬ Γ.Adj c₁ x₁) (hx2 : ¬ Γ.Adj c₁ x₂)
    (hy1 : ¬ Γ.Adj c₂ y₁) (hy2 : ¬ Γ.Adj c₂ y₂) : doubleStar 2 2 ⊑ Γᶜ := by
  let l : List U := [c₁, c₂, x₁, x₂, y₁, y₂]
  have hl : Function.Injective l.get := List.nodup_iff_injective_get.mp hnodup
  let idx : Option (Fin 2) ⊕ Option (Fin 2) → Fin 6
    | .inl none => 0 | .inr none => 1 | .inl (some 0) => 2 | .inl (some 1) => 3
    | .inr (some 0) => 4 | .inr (some 1) => 5
  have hidx : Function.Injective idx := by decide
  let g := l.get ∘ Fin.cast (rfl : 6 = l.length) ∘ idx
  have hg : Function.Injective g := hl.comp ((Fin.cast_injective rfl).comp hidx)
  have hsym : ¬ Γ.Adj c₂ c₁ ∧ ¬ Γ.Adj x₁ c₁ ∧ ¬ Γ.Adj x₂ c₁ ∧ ¬ Γ.Adj y₁ c₂ ∧ ¬ Γ.Adj y₂ c₂ :=
    ⟨fun h ↦ hc12 h.symm, fun h ↦ hx1 h.symm, fun h ↦ hx2 h.symm,
      fun h ↦ hy1 h.symm, fun h ↦ hy2 h.symm⟩
  refine ⟨⟨⟨g, fun {a b} hadj ↦ ?_⟩, hg⟩⟩
  rw [compl_adj]; refine ⟨hg.ne ((doubleStar 2 2).ne_of_adj hadj), ?_⟩
  fin_cases a <;> fin_cases b <;>
    simp only [doubleStar_adj_inl_inl, doubleStar_adj_inl_inr, doubleStar_adj_inr_inl,
      doubleStar_adj_inr_inr] at hadj <;> simp_all [g, l, idx]

private lemma nodup_six {α : Type*} {a b c d e f : α} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f)
    (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f) (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    [a, b, c, d, e, f].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true]
  exact ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩

private lemma two_of_two_le_card {α : Type*} {s : Finset α} (hs : 2 ≤ s.card) :
    ∃ a ∈ s, ∃ b ∈ s, a ≠ b := by
  classical
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hs
  obtain ⟨a, b, hab, hteq⟩ := Finset.card_eq_two.mp ht
  exact ⟨a, hts (hteq ▸ by simp), b, hts (hteq ▸ by simp), hab⟩

private lemma erase_nonempty {α : Type*} [DecidableEq α] {s : Finset α} {a : α}
    (hs : 2 ≤ s.card) : (s.erase a).Nonempty :=
  Finset.card_pos.mp (by have := Finset.pred_card_le_card_erase (s := s) (a := a); omega)

private lemma snoc_inj_of_not_mem {U : Type*} {k : ℕ} {f : Fin k → U} {u : U}
    (hf : Function.Injective f) (hu : ∀ i, f i ≠ u) :
    Function.Injective (Fin.snoc (α := fun _ ↦ U) f u) := fun x y hxy ↦ by
  induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc] at hxy
  exacts [rfl, (hu _ hxy.symm).elim, (hu _ hxy).elim, congrArg Fin.castSucc (hf hxy)]

private lemma snoc_disj {U : Type*} {k : ℕ} {f g : Fin k → U} {u v : U}
    (hfg : ∀ i j, f i ≠ g j) (hu : ∀ i, g i ≠ u) (hv : ∀ j, f j ≠ v) (huv : u ≠ v) :
    ∀ x y, Fin.snoc (α := fun _ ↦ U) f u x ≠ Fin.snoc (α := fun _ ↦ U) g v y := fun x y ↦ by
  induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
    simp only [Fin.snoc_last, Fin.snoc_castSucc]
  exacts [huv, fun h ↦ hu _ h.symm, hv _, hfg _ _]

private lemma matching_no_augment {U : Type*} [DecidableEq U] {Γ : SimpleGraph U} {k : ℕ}
    (hno : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ Γ) {a b : Fin k → U}
    (ha : Function.Injective a) (hb : Function.Injective b) (hab : ∀ i j, a i ≠ b j)
    (hadj : ∀ i, Γ.Adj (a i) (b i)) {u v : U}
    (huM : u ∉ Finset.univ.image a ∪ Finset.univ.image b)
    (hvM : v ∉ Finset.univ.image a ∪ Finset.univ.image b) (huv : u ≠ v)
    (i : Fin k) (hau : Γ.Adj (a i) u) (hbv : Γ.Adj (b i) v) : False := by
  let M := Finset.univ.image a ∪ Finset.univ.image b
  have haM (j) : a j ∈ M := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  have hbM (j) : b j ∈ M := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
  apply hno; rw [cliqueUnion_two_isContained_iff]; let b' := Function.update b i u
  have hb' : Function.Injective b' := fun j₁ j₂ h ↦ by
    simp only [b', Function.update_apply] at h; split_ifs at h with h1 h2 h2
    exacts [h1.trans h2.symm, absurd h fun e ↦ huM (e ▸ hbM _),
      absurd h.symm fun e ↦ huM (e ▸ hbM _), hb h]
  refine ⟨Fin.snoc (α := fun _ ↦ U) a (b i), Fin.snoc (α := fun _ ↦ U) b' v,
    snoc_inj_of_not_mem ha (fun j ↦ hab j i),
    snoc_inj_of_not_mem hb' (fun j ↦ by
      simp only [b', Function.update_apply]; split_ifs; exacts [huv, fun h ↦ hvM (h ▸ hbM j)]),
    snoc_disj (fun j₁ j₂ ↦ by
      simp only [b', Function.update_apply]; split_ifs; exacts [fun h ↦ huM (h.symm ▸ haM j₁),
        hab j₁ j₂]) (fun j ↦ by
      simp only [b', Function.update_apply]; split_ifs with hj; exacts [fun h ↦ huM (h ▸ hbM i),
        hb.ne hj]) (fun j h ↦ hvM (h ▸ haM j)) (fun h ↦ hvM (h ▸ hbM i)),
    fun x ↦ by induction x using Fin.lastCases with
      | last => simpa using hbv
      | cast j => simp only [Fin.snoc_castSucc, b', Function.update_apply]
                  split_ifs with hj; · subst hj; exact hau
                  · exact hadj j⟩

private lemma matching_remainder_setup {U : Type*} [Fintype U] [DecidableEq U]
    {Γ : SimpleGraph U} {k : ℕ} (hno : ¬ cliqueUnion (fun _ : Fin (k + 1) ↦ 2) ⊑ Γ)
    {a b : Fin k → U} (ha : Function.Injective a) (hb : Function.Injective b)
    (hab : ∀ i j, a i ≠ b j) (hadj : ∀ i, Γ.Adj (a i) (b i)) :
    let M := Finset.univ.image a ∪ Finset.univ.image b; let R := Finset.univ \ M
    R.card = Fintype.card U - 2 * k ∧
      (∀ u ∈ R, ∀ v ∈ R, ¬ Γ.Adj u v) ∧ (∀ i, a i ∈ M) ∧ (∀ i, b i ∈ M) := by
  intro M R
  have haM (i) : a i ∈ M := Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hbM (i) : b i ∈ M := Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) :=
    Finset.disjoint_left.mpr fun _ hxa hxb ↦ by
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxa
      obtain ⟨j, -, hij⟩ := Finset.mem_image.mp hxb; exact hab i j hij.symm
  have hMcard : M.card = 2 * k := by
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ ha,
      Finset.card_image_of_injective _ hb, Finset.card_univ, Fintype.card_fin]; omega
  refine ⟨by rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ, hMcard],
    fun u hu v hv huv ↦ ?_, haM, hbM⟩
  apply hno; rw [cliqueUnion_two_isContained_iff]
  have huM := (Finset.mem_sdiff.mp hu).2; have hvM := (Finset.mem_sdiff.mp hv).2
  exact ⟨Fin.snoc (α := fun _ ↦ U) a u, Fin.snoc (α := fun _ ↦ U) b v,
    snoc_inj_of_not_mem ha (fun j h ↦ huM (h ▸ haM j)),
    snoc_inj_of_not_mem hb (fun j h ↦ hvM (h ▸ hbM j)),
    snoc_disj hab (fun j h ↦ huM (h ▸ hbM j)) (fun j h ↦ hvM (h ▸ haM j)) huv.ne,
    fun i ↦ by induction i using Fin.lastCases <;> simp [huv, hadj]⟩

private lemma two_matching_step_card_five {U : Type*} {Γ : SimpleGraph U} [Fintype U]
    (hcard : Fintype.card U = 9) (h2 : cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ Γ)
    (h3 : ¬ cliqueUnion (fun _ : Fin 3 ↦ 2) ⊑ Γ) : doubleStar 2 2 ⊑ Γᶜ := by
  classical
  obtain ⟨a, b, ha, hb, hab, hadj⟩ := cliqueUnion_two_isContained_iff.mp h2
  set M := Finset.univ.image a ∪ Finset.univ.image b; set R := Finset.univ \ M
  obtain ⟨hRcard, hRind, haM, hbM⟩ := matching_remainder_setup h3 ha hb hab hadj
  rw [hcard] at hRcard; change R.card = 5 at hRcard
  have hdeg : (R.filter fun u ↦ Γ.Adj (a 0) u).card ≤ 1 ∨
      (R.filter fun u ↦ Γ.Adj (b 0) u).card ≤ 1 := by
    by_contra! hboth
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (R.filter fun u ↦ Γ.Adj (a 0) u).card)
    obtain ⟨v, hv⟩ := erase_nonempty (a := u) (by omega : 2 ≤ (R.filter fun v ↦ Γ.Adj (b 0) v).card)
    exact matching_no_augment h3 ha hb hab hadj (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu).1).2
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).1).2
      (Finset.ne_of_mem_erase hv).symm 0 (Finset.mem_filter.mp hu).2
      (Finset.mem_filter.mp (Finset.mem_erase.mp hv).2).2
  obtain ⟨c₁, hc₁M, hc₁non⟩ : ∃ c₁ ∈ M, 4 ≤ (R.filter fun u ↦ ¬ Γ.Adj c₁ u).card := by
    have hpart (x : U) := Finset.card_filter_add_card_filter_not (s := R) fun u ↦ Γ.Adj x u
    rcases hdeg with h | h
    · exact ⟨a 0, haM 0, by have := hpart (a 0); omega⟩
    · exact ⟨b 0, hbM 0, by have := hpart (b 0); omega⟩
  obtain ⟨S3, hS3sub, hS3card⟩ :=
    Finset.exists_subset_card_eq (by omega : 3 ≤ (R.filter fun u ↦ ¬ Γ.Adj c₁ u).card)
  have hS3R : S3 ⊆ R := hS3sub.trans (Finset.filter_subset _ _)
  obtain ⟨c₂, x₁, x₂, hc₂x₁, hc₂x₂, hx₁x₂, hS3eq⟩ := Finset.card_eq_three.mp hS3card
  obtain ⟨y₁, y₂, hy₁y₂, hRemeq⟩ := Finset.card_eq_two.mp
    (by rw [Finset.card_sdiff_of_subset hS3R, hRcard, hS3card] : (R \ S3).card = 2)
  have hS3mem : ∀ z ∈ S3, z ∈ R ∧ ¬ Γ.Adj c₁ z ∧ z ≠ c₁ ∧ z ≠ y₁ ∧ z ≠ y₂ := fun z hz ↦
    ⟨hS3R hz, (Finset.mem_filter.mp (hS3sub hz)).2,
     fun h ↦ (Finset.mem_sdiff.mp (hS3R hz)).2 (by rw [← h] at hc₁M; exact hc₁M),
     fun h ↦ (Finset.mem_sdiff.mp (hRemeq ▸ Finset.mem_insert_self _ _)).2 (h ▸ hz),
     fun h ↦ (Finset.mem_sdiff.mp (hRemeq ▸ Finset.mem_insert_of_mem
       (Finset.mem_singleton_self _))).2 (h ▸ hz)⟩
  have hRm : ∀ y ∈ R \ S3, y ∈ R ∧ c₁ ≠ y := fun y hy ↦ ⟨(Finset.mem_sdiff.mp hy).1,
    fun h ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2 (h ▸ hc₁M)⟩
  have hc₂ := hS3mem c₂ (hS3eq ▸ by simp); have hx₁ := hS3mem x₁ (hS3eq ▸ by simp)
  have hx₂ := hS3mem x₂ (hS3eq ▸ by simp)
  have hy₁ := hRm y₁ (hRemeq ▸ by simp); have hy₂ := hRm y₂ (hRemeq ▸ by simp)
  exact doubleStar_two_two_isContained_compl
    (nodup_six hc₂.2.2.1.symm hx₁.2.2.1.symm hx₂.2.2.1.symm hy₁.2 hy₂.2 hc₂x₁ hc₂x₂
      hc₂.2.2.2.1 hc₂.2.2.2.2 hx₁x₂ hx₁.2.2.2.1 hx₁.2.2.2.2 hx₂.2.2.2.1 hx₂.2.2.2.2 hy₁y₂)
    hc₂.2.1 hx₁.2.1 hx₂.2.1 (hRind c₂ hc₂.1 y₁ hy₁.1) (hRind c₂ hc₂.1 y₂ hy₂.1)

private lemma three_matching_step_card_three {U : Type*} {Γ : SimpleGraph U} [Fintype U]
    (hcard : Fintype.card U = 9) (h3 : cliqueUnion (fun _ : Fin 3 ↦ 2) ⊑ Γ)
    (h4 : ¬ cliqueUnion (fun _ : Fin 4 ↦ 2) ⊑ Γ) : doubleStar 2 2 ⊑ Γᶜ := by
  classical
  obtain ⟨a, b, ha, hb, hab, hadj⟩ := cliqueUnion_two_isContained_iff.mp h3
  set M := Finset.univ.image a ∪ Finset.univ.image b; set R := Finset.univ \ M
  obtain ⟨hRcard, hRind, haM, hbM⟩ := matching_remainder_setup h4 ha hb hab hadj
  rw [hcard] at hRcard; change R.card = 3 at hRcard
  have hno_aug : ∀ i : Fin 3, ∀ u ∈ R, ∀ v ∈ R, Γ.Adj (a i) u → Γ.Adj (b i) v → u = v :=
    fun i u huR v hvR hau hbv ↦ by_contra fun huv ↦ matching_no_augment h4 ha hb hab hadj
      (Finset.mem_sdiff.mp huR).2 (Finset.mem_sdiff.mp hvR).2 huv i hau hbv
  let IsFree (i : Fin 3) : Prop := ∃ v ∈ ({a i, b i} : Finset U), ∀ u ∈ R, ¬ Γ.Adj v u
  let IsPinned (i : Fin 3) : Prop :=
    ∃ u₀ ∈ R, ∀ w ∈ R, w ≠ u₀ → ¬ Γ.Adj (a i) w ∧ ¬ Γ.Adj (b i) w
  have hkind : ∀ i : Fin 3, IsFree i ∨ IsPinned i := fun i ↦ by
    by_cases ha_n : ∃ u ∈ R, Γ.Adj (a i) u
    · by_cases hb_n : ∃ v ∈ R, Γ.Adj (b i) v
      · obtain ⟨u₀, hu₀R, hau₀⟩ := ha_n; obtain ⟨v₀, hv₀R, hbv₀⟩ := hb_n
        obtain rfl := hno_aug i u₀ hu₀R v₀ hv₀R hau₀ hbv₀
        exact Or.inr ⟨u₀, hu₀R, fun w hwR hwu ↦
          ⟨fun haw ↦ hwu (hno_aug i w hwR u₀ hu₀R haw hbv₀),
           fun hbw ↦ hwu (hno_aug i u₀ hu₀R w hwR hau₀ hbw).symm⟩⟩
      · push Not at hb_n; exact Or.inl ⟨b i, by simp, hb_n⟩
    · push Not at ha_n; exact Or.inl ⟨a i, by simp, ha_n⟩
  have hmemM : ∀ {v : U} {i : Fin 3}, v ∈ ({a i, b i} : Finset U) → v ∈ M := fun {v i} hv ↦ by
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact haM i
    · exact (Finset.mem_singleton.mp hv') ▸ hbM i
  have hne_pair : ∀ {x y : U} {i k : Fin 3}, i ≠ k →
      x ∈ ({a i, b i} : Finset U) → y ∈ ({a k, b k} : Finset U) → x ≠ y := fun hik hx hy ↦ by
    rcases Finset.mem_insert.mp hx with rfl | hx' <;> rcases Finset.mem_insert.mp hy with rfl | hy'
    exacts [ha.ne hik, (Finset.mem_singleton.mp hy') ▸ hab _ _,
      (Finset.mem_singleton.mp hx') ▸ (hab _ _).symm,
      (Finset.mem_singleton.mp hx') ▸ (Finset.mem_singleton.mp hy') ▸ hb.ne hik]
  have hRM : ∀ u ∈ R, ∀ m ∈ M, u ≠ m := fun u hu _ hm h ↦ (Finset.mem_sdiff.mp hu).2 (h ▸ hm)
  let Pset := Finset.univ.filter IsPinned; let Fset := Finset.univ.filter IsFree
  by_cases hP : 2 ≤ Pset.card
  · obtain ⟨i₁, hi₁, i₂, hi₂, hi₁₂⟩ := two_of_two_le_card hP
    obtain ⟨u₁, _, hu₁⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨u₂, _, hu₂⟩ := (Finset.mem_filter.mp hi₂).2
    obtain ⟨c₁, hc₁⟩ := erase_nonempty (a := u₁) (by omega : 2 ≤ R.card)
    have hc₁R := Finset.mem_of_mem_erase hc₁
    obtain ⟨c₂, hc₂⟩ := erase_nonempty (a := u₂) (by rw [Finset.card_erase_of_mem hc₁R]; omega)
    have hc₂R := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₂)
    exact doubleStar_two_two_isContained_compl
      (nodup_six (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hc₂)).symm
        (hRM _ hc₁R _ (haM _)) (hRM _ hc₁R _ (hbM _)) (hRM _ hc₁R _ (haM _))
        (hRM _ hc₁R _ (hbM _)) (hRM _ hc₂R _ (haM _)) (hRM _ hc₂R _ (hbM _))
        (hRM _ hc₂R _ (haM _)) (hRM _ hc₂R _ (hbM _))
        (hab i₁ i₁) (ha.ne hi₁₂) (hab i₁ i₂) (hab i₂ i₁).symm (hb.ne hi₁₂) (hab i₂ i₂))
      (hRind c₁ hc₁R c₂ hc₂R)
      (fun h ↦ (hu₁ c₁ hc₁R (Finset.ne_of_mem_erase hc₁)).1 h.symm)
      (fun h ↦ (hu₁ c₁ hc₁R (Finset.ne_of_mem_erase hc₁)).2 h.symm)
      (fun h ↦ (hu₂ c₂ hc₂R (Finset.ne_of_mem_erase hc₂)).1 h.symm)
      (fun h ↦ (hu₂ c₂ hc₂R (Finset.ne_of_mem_erase hc₂)).2 h.symm)
  · have hFcard : 2 ≤ Fset.card := by
      have hunion : Fset ∪ Pset = Finset.univ := by
        ext i; simp only [Fset, Pset, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; exact hkind i
      have := Finset.card_union_le Fset Pset
      rw [hunion, Finset.card_univ, Fintype.card_fin] at this; omega
    obtain ⟨i₀, hi₀, i₁, hi₁, hi₀₁⟩ := two_of_two_le_card hFcard
    obtain ⟨v₀, hv₀mem, hv₀⟩ := (Finset.mem_filter.mp hi₀).2
    obtain ⟨v₁, hv₁mem, hv₁⟩ := (Finset.mem_filter.mp hi₁).2
    obtain ⟨j, hj⟩ : (Finset.univ \ ({i₀, i₁} : Finset (Fin 3))).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin]
      have := Finset.card_le_two (a := i₀) (b := i₁); omega
    have ⟨hji₀, hji₁⟩ : j ≠ i₀ ∧ j ≠ i₁ := by simpa using hj
    have hj_step : ∃ c₂ ∈ R, ∃ v₂ ∈ ({a j, b j} : Finset U), ¬ Γ.Adj c₂ v₂ := by
      rcases hkind j with ⟨v₂, hv₂mem, hv₂⟩ | ⟨uj, _, huj⟩
      · obtain ⟨c₂, hc₂R⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
        exact ⟨c₂, hc₂R, v₂, hv₂mem, fun h ↦ hv₂ c₂ hc₂R h.symm⟩
      · obtain ⟨c₂, hc₂⟩ := erase_nonempty (a := uj) (by omega : 2 ≤ R.card)
        exact ⟨c₂, Finset.mem_of_mem_erase hc₂, a j, by simp,
          fun h ↦ (huj c₂ (Finset.mem_of_mem_erase hc₂) (Finset.ne_of_mem_erase hc₂)).1 h.symm⟩
    obtain ⟨c₂, hc₂R, v₂, hv₂mem, hcv2⟩ := hj_step
    obtain ⟨x₁, x₂, hx₁₂, hRemeq⟩ := Finset.card_eq_two.mp
      (by rw [Finset.card_erase_of_mem hc₂R, hRcard] : (R.erase c₂).card = 2)
    have hx₁er : x₁ ∈ R.erase c₂ := hRemeq ▸ Finset.mem_insert_self _ _
    have hx₂er : x₂ ∈ R.erase c₂ := hRemeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hx₁R := Finset.mem_of_mem_erase hx₁er; have hx₂R := Finset.mem_of_mem_erase hx₂er
    have hv₀M := hmemM hv₀mem; have hv₁M := hmemM hv₁mem; have hv₂M := hmemM hv₂mem
    exact doubleStar_two_two_isContained_compl
      (nodup_six (hRM _ hc₂R _ hv₀M).symm (hRM _ hx₁R _ hv₀M).symm (hRM _ hx₂R _ hv₀M).symm
        (hne_pair hi₀₁ hv₀mem hv₁mem) (hne_pair hji₀.symm hv₀mem hv₂mem)
        (Finset.ne_of_mem_erase hx₁er).symm (Finset.ne_of_mem_erase hx₂er).symm
        (hRM _ hc₂R _ hv₁M) (hRM _ hc₂R _ hv₂M) hx₁₂ (hRM _ hx₁R _ hv₁M) (hRM _ hx₁R _ hv₂M)
        (hRM _ hx₂R _ hv₁M) (hRM _ hx₂R _ hv₂M) (hne_pair hji₁.symm hv₁mem hv₂mem))
      (hv₀ c₂ hc₂R) (hv₀ x₁ hx₁R) (hv₀ x₂ hx₂R) (fun h ↦ hv₁ c₂ hc₂R h.symm) hcv2

/-- Upper bound `R(4 K_2, S_{2,2}) ≤ 9`. -/
theorem edgeRamseyNumber₂_cliqueUnion_four_two_doubleStar_le :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) ≤ 9 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro Γ; rw [or_iff_not_imp_left]; intro h4
  by_cases h3 : cliqueUnion (fun _ : Fin 3 ↦ 2) ⊑ Γ
  · exact three_matching_step_card_three (Fintype.card_fin 9) h3 h4
  · by_cases h2 : cliqueUnion (fun _ : Fin 2 ↦ 2) ⊑ Γ
    · exact two_matching_step_card_five (Fintype.card_fin 9) h2 h3
    · by_cases h1 : cliqueUnion (fun _ : Fin 1 ↦ 2) ⊑ Γ
      · obtain ⟨a, b, ha, hb, hab, hadj⟩ := cliqueUnion_two_isContained_iff.mp h1
        set M := Finset.univ.image a ∪ Finset.univ.image b; set R := Finset.univ \ M
        obtain ⟨hRcard, hRind, _, _⟩ := matching_remainder_setup h2 ha hb hab hadj
        rw [Fintype.card_fin] at hRcard; change R.card = 9 - 2 * 1 at hRcard
        obtain ⟨S, hSR, hScard⟩ := Finset.exists_subset_card_eq (by omega : 6 ≤ R.card)
        let e : Fin 6 ≃ S := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hScard])
        let p : Fin 6 → Fin 9 := fun i ↦ (e i).1
        have hp_inj : Function.Injective p := Subtype.val_injective.comp e.injective
        have hp_R : ∀ i, p i ∈ R := fun i ↦ hSR (e i).2
        exact doubleStar_two_two_isContained_compl (by simp [hp_inj.ne_iff])
          (hRind _ (hp_R 0) _ (hp_R 1)) (hRind _ (hp_R 0) _ (hp_R 2))
          (hRind _ (hp_R 0) _ (hp_R 3)) (hRind _ (hp_R 1) _ (hp_R 4))
          (hRind _ (hp_R 1) _ (hp_R 5))
      · have hno : ∀ u v : Fin 9, ¬ Γ.Adj u v := fun u v huv ↦
          h1 (cliqueUnion_two_isContained_one_iff.mpr ⟨u, v, huv⟩)
        exact doubleStar_two_two_isContained_compl (by decide)
          (hno 0 1) (hno 0 2) (hno 0 3) (hno 1 4) (hno 1 5)

/-- Component order of any connected component of `cliqueUnion (fun _ : Fin t ↦ m)`. -/
theorem componentOrder_cliqueUnion_const {t m : ℕ}
    (c : (cliqueUnion (fun _ : Fin t ↦ m)).ConnectedComponent) :
    componentOrder (cliqueUnion (fun _ : Fin t ↦ m)) c = m := by
  let F := cliqueUnion (fun _ : Fin t ↦ m)
  induction c using ConnectedComponent.ind with | h u =>
  rcases u with ⟨i, x⟩
  have hwalk : ∀ {a b : Σ _ : Fin t, Fin m}, F.Walk a b → a.1 = b.1 := fun q ↦ by
    induction q with | nil => rfl | cons hadj _ ih => exact (cliqueUnion_adj.mp hadj).2.trans ih
  have hmem : ∀ v : Σ _ : Fin t, Fin m, v ∈ F.connectedComponentMk ⟨i, x⟩ ↔ v.1 = i := by
    rintro ⟨j, y⟩; change F.connectedComponentMk ⟨j, y⟩ = F.connectedComponentMk ⟨i, x⟩ ↔ j = i
    rw [ConnectedComponent.eq]; refine ⟨fun ⟨p⟩ ↦ hwalk p, fun hj ↦ ?_⟩
    subst hj; by_cases hxy : y = x
    · subst hxy; exact Reachable.refl _
    · exact (cliqueUnion_adj_mk_self.mpr hxy).reachable
  have heqv : (F.connectedComponentMk ⟨i, x⟩) ≃ Fin m :=
    { toFun := fun ⟨⟨_, y⟩, _⟩ ↦ y, invFun := fun y ↦ ⟨⟨i, y⟩, (hmem ⟨i, y⟩).mpr rfl⟩
      left_inv := fun ⟨⟨j, y⟩, hj⟩ ↦ by have := (hmem ⟨j, y⟩).mp hj; subst this; rfl
      right_inv := fun _ ↦ rfl }
  rw [componentOrder_def, Nat.card_congr heqv, Nat.card_fin]

/-- Tail vertex count of `cliqueUnion (fun _ : Fin t ↦ m)` at order `m`. -/
theorem tailVertexCount_cliqueUnion_const {t m : ℕ} :
    tailVertexCount (cliqueUnion (fun _ : Fin t ↦ m)) m = t * m := by
  have hp : ∀ v : Σ _ : Fin t, Fin m,
      m ≤ componentOrder _ ((cliqueUnion (fun _ : Fin t ↦ m)).connectedComponentMk v) :=
    fun v ↦ (componentOrder_cliqueUnion_const _).ge
  rw [tailVertexCount_eq_card_subtype, Nat.card_congr (Equiv.subtypeUnivEquiv hp),
    Nat.card_eq_fintype_card, Fintype.card_sigma]; simp

/-- Exact Gould–Jacobson parameters for `4 K_2` vs `S_{2,2}` (`j₀ = 2`, `p = 10`). -/
theorem gouldJacobsonMaxOrder_cliqueUnion_four_two_doubleStar :
    gouldJacobsonMaxOrder (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) = 2 ∧
      gouldJacobsonBoundInt (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) = 10 := by
  let F := cliqueUnion (fun _ : Fin 4 ↦ 2); let H := doubleStar 2 2
  obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp (gouldJacobsonMaxOrder_mem F H)
  have hmax : gouldJacobsonMaxOrder F H = 2 := by
    rw [← hc]; exact componentOrder_cliqueUnion_const c
  refine ⟨hmax, ?_⟩
  rw [← gouldJacobsonObjInt_maxOrder F H, hmax, gouldJacobsonObjInt_def,
    tailVertexCount_cliqueUnion_const, chromaticNumber_toNat_doubleStar,
    chromaticSurplus_doubleStar]; norm_num

/-- **Refutation of the literal Gould–Jacobson lower bound.** -/
theorem not_gouldJacobsonBoundInt_le_cliqueUnion_four_two_doubleStar :
    (cliqueUnion (fun _ : Fin 4 ↦ 2)).HasNoIsolatedVertices ∧
      (doubleStar 2 2).HasNoIsolatedVertices ∧
      gouldJacobsonMaxOrder (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) <
        (doubleStar 2 2).chromaticSurplus ∧
      ¬ (gouldJacobsonBoundInt (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) ≤
        (edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 4 ↦ 2)) (doubleStar 2 2) : ℤ)) := by
  obtain ⟨hmax, hbound⟩ := gouldJacobsonMaxOrder_cliqueUnion_four_two_doubleStar
  have hR := edgeRamseyNumber₂_cliqueUnion_four_two_doubleStar_le
  refine ⟨hasNoIsolatedVertices_cliqueUnion_const (by decide),
    hasNoIsolatedVertices_doubleStar 2 2, ?_, by omega⟩
  rw [hmax, chromaticSurplus_doubleStar]; decide

end GouldJacobsonLowerBound

/-! ### 3. Disconnected Ramsey Goodness and Literal Source Discrepancies -/

section DisconnectedGoodness

variable {V W : Type*}

/-- **Repaired disconnected Ramsey goodness.** `F` is Ramsey-good for `H` when both vertex types
are nonempty, `H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H`, and `R(F, H) = p(F, H)`. -/
def IsDisconnectedRamseyGood [Finite V] (F : SimpleGraph V) (H : SimpleGraph W) :
    Prop := Nonempty V ∧ Nonempty W ∧ H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H ∧
  (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H

/-- Definitional unfolding of `IsDisconnectedRamseyGood`. -/
lemma isDisconnectedRamseyGood_def [Finite V] (F : SimpleGraph V) (H : SimpleGraph W) :
    IsDisconnectedRamseyGood F H = (Nonempty V ∧ Nonempty W ∧
      H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H ∧
      (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H) := by rfl

/-- Characterization of `IsDisconnectedRamseyGood`. -/
@[simp, grind =]
theorem isDisconnectedRamseyGood_iff [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} : IsDisconnectedRamseyGood F H ↔ Nonempty V ∧ Nonempty W ∧
      H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H ∧
      (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H := by rfl

/-- Left vertex nonemptiness extracted from `IsDisconnectedRamseyGood F H`. -/
theorem IsDisconnectedRamseyGood.nonempty_left [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} (h : IsDisconnectedRamseyGood F H) : Nonempty V := h.1

/-- Right vertex nonemptiness extracted from `IsDisconnectedRamseyGood F H`. -/
theorem IsDisconnectedRamseyGood.nonempty_right [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} (h : IsDisconnectedRamseyGood F H) : Nonempty W := h.2.1

/-- Chromatic-surplus threshold extracted from `IsDisconnectedRamseyGood F H`. -/
theorem IsDisconnectedRamseyGood.chromaticSurplus_le [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} (h : IsDisconnectedRamseyGood F H) :
    H.chromaticSurplus ≤ gouldJacobsonMaxOrder F H := h.2.2.1

/-- Exact Ramsey-number evaluation extracted from `IsDisconnectedRamseyGood F H`. -/
theorem IsDisconnectedRamseyGood.edgeRamseyNumber₂_eq [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} (h : IsDisconnectedRamseyGood F H) :
    (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H := h.2.2.2

private lemma iso_componentOrderSet_eq {V V' : Type*} [Finite V] [Finite V']
    {F : SimpleGraph V} {F' : SimpleGraph V'} (e : F ≃g F') :
    componentOrderSet F = componentOrderSet F' := by
  ext j; simp only [mem_componentOrderSet_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨e.connectedComponentEquiv c,
      hc ▸ (Nat.card_congr (c.isoEquivSupp e)).symm⟩,
    fun ⟨c', hc'⟩ ↦ ⟨e.connectedComponentEquiv.symm c', ?_⟩⟩
  rw [← hc', componentOrder_def, componentOrder_def]
  exact (Nat.card_congr ((e.connectedComponentEquiv.symm c').isoEquivSupp e)).trans (by simp)

private lemma iso_tailVertexCount_eq {V V' : Type*} [Finite V] [Finite V']
    {F : SimpleGraph V} {F' : SimpleGraph V'} (e : F ≃g F') (j : ℕ) :
    tailVertexCount F j = tailVertexCount F' j := by
  rw [tailVertexCount_eq_card_subtype, tailVertexCount_eq_card_subtype]
  have hord : ∀ v : V, componentOrder F (F.connectedComponentMk v) =
      componentOrder F' (F'.connectedComponentMk (e v)) := fun v ↦ by
    simpa [componentOrder_def] using Nat.card_congr ((F.connectedComponentMk v).isoEquivSupp e)
  exact Nat.card_congr
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, (hord v) ▸ hv⟩
      invFun := fun ⟨v', hv'⟩ ↦ ⟨e.symm v', by
        have h := hord (e.symm v'); rw [e.apply_symm_apply] at h; exact h ▸ hv'⟩
      left_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.symm_apply_apply _)
      right_inv := fun ⟨_, _⟩ ↦ Subtype.ext (e.apply_symm_apply _) }

private lemma iso_gouldJacobsonObjInt_eq {V V' W W' : Type*} [Finite V] [Finite V']
    {F : SimpleGraph V} {F' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eF : F ≃g F') (eH : H ≃g H') (j : ℕ) :
    gouldJacobsonObjInt F H j = gouldJacobsonObjInt F' H' j := by
  rw [gouldJacobsonObjInt_def, gouldJacobsonObjInt_def, iso_tailVertexCount_eq eF j,
    congrArg ENat.toNat (chromaticNumber_congr eH)]

/-- Isomorphism invariance of `IsDisconnectedRamseyGood` in both graph arguments. -/
theorem isDisconnectedRamseyGood_iff_of_iso {V V' W W' : Type*} [Finite V] [Finite V']
    {F : SimpleGraph V} {F' : SimpleGraph V'}
    {H : SimpleGraph W} {H' : SimpleGraph W'} (eF : F ≃g F') (eH : H ≃g H') :
    IsDisconnectedRamseyGood F H ↔ IsDisconnectedRamseyGood F' H' := by
  have hmax : gouldJacobsonMaxOrder F H = gouldJacobsonMaxOrder F' H' := by
    rw [gouldJacobsonMaxOrder_def, gouldJacobsonMaxOrder_def]
    simp_rw [iso_componentOrderSet_eq eF, funext (iso_gouldJacobsonObjInt_eq eF eH)]
  have hbnd : gouldJacobsonBoundInt F H = gouldJacobsonBoundInt F' H' := by
    rw [gouldJacobsonBoundInt_def, gouldJacobsonBoundInt_def, eH.chromaticSurplus_eq]
    simp_rw [iso_componentOrderSet_eq eF, funext (iso_gouldJacobsonObjInt_eq eF eH)]
  rw [isDisconnectedRamseyGood_def F H, isDisconnectedRamseyGood_def F' H']
  refine and_congr eF.toEquiv.nonempty_congr (and_congr eH.toEquiv.nonempty_congr ?_)
  rw [eH.chromaticSurplus_eq, hmax, edgeRamseyNumber₂_eq_of_iso eF eH, hbnd]

/-- For every connected finite graph `F`, `IsDisconnectedRamseyGood F H ↔ F.IsRamseyGood H`. -/
theorem isDisconnectedRamseyGood_iff_isRamseyGood_of_connected [Finite V] [Nonempty V] [Finite W]
    [Nonempty W] {F : SimpleGraph V} {H : SimpleGraph W} (hF : F.Connected) :
    IsDisconnectedRamseyGood F H ↔ F.IsRamseyGood H := by
  rw [isDisconnectedRamseyGood_def F H, SimpleGraph.isRamseyGood_iff,
    gouldJacobsonMaxOrder_eq_card_of_connected hF, gouldJacobsonBoundInt_eq_of_connected hF]
  have hV1 : 1 ≤ Nat.card V := Nat.card_pos
  have hk1 : 1 ≤ H.chromaticNumber.toNat := one_le_chromaticNumber_toNat H
  have hsubV : ((Nat.card V - 1 : ℕ) : ℤ) = (Nat.card V : ℤ) - 1 := Int.ofNat_sub hV1
  have hsubk : ((H.chromaticNumber.toNat - 1 : ℕ) : ℤ) = (H.chromaticNumber.toNat : ℤ) - 1 :=
    Int.ofNat_sub hk1
  constructor
  · rintro ⟨_, _, hs, heq⟩; refine ⟨hF, hs, ?_⟩; zify; rw [hsubV, hsubk]; exact heq
  · rintro ⟨_, hs, heq⟩; refine ⟨inferInstance, inferInstance, hs, ?_⟩
    have heqZ := congrArg (Nat.cast (R := ℤ)) heq; push_cast at heqZ; rwa [hsubV, hsubk] at heqZ

/-- **Literal disconnected goodness predicate from the source text**
(`gouldJacobsonMaxOrder ≤ s(H)` with reversed inequality). -/
def IsLiteralPaperDisconnectedGood [Finite V] (F : SimpleGraph V) (H : SimpleGraph W) :
    Prop := Nonempty V ∧ Nonempty W ∧ gouldJacobsonMaxOrder F H ≤ H.chromaticSurplus ∧
  (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H

/-- Definitional unfolding of `IsLiteralPaperDisconnectedGood`. -/
lemma isLiteralPaperDisconnectedGood_def [Finite V] (F : SimpleGraph V)
    (H : SimpleGraph W) : IsLiteralPaperDisconnectedGood F H = (Nonempty V ∧ Nonempty W ∧
      gouldJacobsonMaxOrder F H ≤ H.chromaticSurplus ∧
      (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H) := by rfl

/-- Logical characterization of `IsLiteralPaperDisconnectedGood`. -/
@[simp, grind =]
theorem isLiteralPaperDisconnectedGood_iff [Finite V] {F : SimpleGraph V}
    {H : SimpleGraph W} : IsLiteralPaperDisconnectedGood F H ↔ Nonempty V ∧ Nonempty W ∧
      gouldJacobsonMaxOrder F H ≤ H.chromaticSurplus ∧
      (edgeRamseyNumber₂ F H : ℤ) = gouldJacobsonBoundInt F H := by rfl

/-- **Refutation of the literal consistency claim:** `P_3` is `K_3`-good, yet fails
`IsLiteralPaperDisconnectedGood (pathGraph 3) K_3`. -/
theorem not_isLiteralPaperDisconnectedGood_pathGraph_three_top_three :
    (pathGraph 3).IsRamseyGood (⊤ : SimpleGraph (Fin 3)) ∧
      ¬ IsLiteralPaperDisconnectedGood (pathGraph 3) (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨isRamseyGood_pathGraph_completeGraph 2 (by decide), fun h ↦ ?_⟩
  have hmax : gouldJacobsonMaxOrder (pathGraph 3) (⊤ : SimpleGraph (Fin 3)) = 3 := by
    rw [gouldJacobsonMaxOrder_eq_card_of_connected (isTree_pathGraph_add_one 2).connected,
      Nat.card_fin]
  have hs := chromaticSurplus_top_fin (m := 3) (by decide); have hle := h.2.2.1; omega

/-- **Disconnected witness failing the literal condition:** `P_3 ⊕ P_4` fails
`IsLiteralPaperDisconnectedGood` against `K_3`. -/
theorem not_isLiteralPaperDisconnectedGood_sum_pathGraph_top_three :
    ¬ IsLiteralPaperDisconnectedGood (pathGraph 3 ⊕g pathGraph 4) (⊤ : SimpleGraph (Fin 3)) := by
  intro h
  obtain ⟨c, hc⟩ := mem_componentOrderSet_iff.mp
    (gouldJacobsonMaxOrder_mem (pathGraph 3 ⊕g pathGraph 4) (⊤ : SimpleGraph (Fin 3)))
  have hge3 : 3 ≤ componentOrder (pathGraph 3 ⊕g pathGraph 4) c := by
    induction c using ConnectedComponent.ind with | h v =>
    rcases v with x | y
    · let φ : Fin 3 → (pathGraph 3 ⊕g pathGraph 4).connectedComponentMk (.inl x) := fun a ↦
        ⟨.inl a, ConnectedComponent.eq.mpr ⟨((isTree_pathGraph_add_one 2).connected.preconnected
          a x).some.map ⟨Sum.inl, fun hadj ↦ sum_adj_inl.mpr hadj⟩⟩⟩
      simpa [componentOrder_def] using Nat.card_le_card_of_injective φ
        fun _ _ hab ↦ Sum.inl.inj (congrArg Subtype.val hab)
    · let ψ : Fin 4 → (pathGraph 3 ⊕g pathGraph 4).connectedComponentMk (.inr y) := fun b ↦
        ⟨.inr b, ConnectedComponent.eq.mpr ⟨((isTree_pathGraph_add_one 3).connected.preconnected
          b y).some.map ⟨Sum.inr, fun hadj ↦ sum_adj_inr.mpr hadj⟩⟩⟩
      have := Nat.card_le_card_of_injective ψ fun _ _ hab ↦ Sum.inr.inj (congrArg Subtype.val hab)
      rw [Nat.card_fin, ← componentOrder_def] at this; omega
  have hs := chromaticSurplus_top_fin (m := 3) (by decide); have hle := h.2.2.1; omega

end DisconnectedGoodness

end Papers.arxiv_2201_04884

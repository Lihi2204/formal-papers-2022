module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Pinzauti, Daniela Bubboloni, "Power
   Graphs of Finite Groups", arXiv:2208.13042, https://arxiv.org/abs/2208.13042. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_13042.Equivalence
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.GroupTheory.Perm.Cycle.Type

import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Tactic.FinCases

/-!
# Quotient Power Graphs and Twin Reductions

This module formalizes Chapter 5 of Pinzauti–Bubboloni, *Power Graphs of
Finite Groups* (`arXiv:2208.13042`, dated `2022-08-27`; version tag `vN` unstated in staged
`SOURCE_LICENSE.txt`), connecting directly to `SimpleGraph.closedNeighborSet`,
`SimpleGraph.neighborSet`, and `SimpleGraph.quotientGraph`:

1. **Looped graphs and graph quotients**: `LoopedGraph`, `loopify`,
   `LoopedGraph.toSimpleGraph`, and `loopQuotient`, together with the identification
   `(loopQuotient (loopify Γ) s).toSimpleGraph = Γ.quotientGraph s` connecting to
   `SimpleGraph.quotientGraph` from `PaperLib.Combinatorics.GraphMinor.Contraction`.
2. **Twin reductions (Section 5.1)**: `closedTwinRel`, `openTwinRel`, `twinRel`, their induced
   setoids, disjointness on distinct vertices (`closedTwin_and_openTwin_disjoint`), and the
   repaired characterization `openTwinRel_iff_repaired` (`\label{open_twins=involution}`, requiring
   `x ≠ y`).
3. **Homomorphisms and `N`-quotients (Section 5.2)**: `LoopedGraph.Hom`, the seven homomorphism
   properties, `loopQuotientProj_surj_hom`, `nQuotientProj_adj_iff` and
   `nQuotientProj_locallyStrong`, and `nQuotientProj_properties`.
4. **Connected components and tame quotients**: `numComponents` and
   `tame_quotient_le_and_iff` (proving the repaired inequality
   `numComponents (Γ.quotientGraph s) ≤ numComponents Γ` for `[Finite V]`, equality iff tame, and
   the connectedness characterization).
5. **Proper power graph quotients**: `properDiamondQuotient_tame_pseudoCovering`,
`properNQuotient_tame_pseudoCovering`,
   `properOpenTwinQuotient_tame_iff`, and `properTwinQuotient_tame_iff`.
6. **Worked examples in `S_4 = Equiv.Perm (Fin 4)`**: quotient cardinalities (`17`, `14`, `19`,
   and `9`), the open-twin class of transpositions, and the 3-step iterated twin reduction collapse
   `9 → 2 → 1`.
-/

@[expose] public section

namespace Papers.arxiv_2208_13042

/-! ### 1. Looped Graphs and Graph Quotients -/

section LoopedGraphs

variable {V : Type*}

/-- A *looped graph* on `V`, with symmetric adjacency `adj` permitting self-loops (`Γ_ℓ`). -/
@[ext]
structure LoopedGraph (V : Type*) where
  /-- Symmetric adjacency relation (self-loops permitted). -/
  adj : V → V → Prop
  /-- Adjacency is symmetric. -/
  symm : Std.Symm adj

/-- Symmetry of adjacency in a `LoopedGraph`. -/
theorem LoopedGraph.adj_symm (Γ : LoopedGraph V) {x y : V} (h : Γ.adj x y) : Γ.adj y x :=
  Γ.symm.symm _ _ h

/-- Symmetry equivalence for adjacency in a `LoopedGraph`. -/
theorem LoopedGraph.adj_comm (Γ : LoopedGraph V) {x y : V} : Γ.adj x y ↔ Γ.adj y x :=
  ⟨Γ.adj_symm, Γ.adj_symm⟩

/-- The looped graph `Γ_ℓ` obtained from a simple graph `Γ` by adjoining a loop at every vertex. -/
def loopify (Γ : SimpleGraph V) : LoopedGraph V where
  adj x y := x = y ∨ Γ.Adj x y
  symm := ⟨fun _ _ h ↦ h.elim (fun heq ↦ Or.inl heq.symm) (fun hadj ↦ Or.inr hadj.symm)⟩

/-- Adjacency characterization for `loopify`. -/
@[simp] theorem loopify_adj {Γ : SimpleGraph V} {x y : V} :
    (loopify Γ).adj x y ↔ x = y ∨ Γ.Adj x y := Iff.rfl

/-- Every vertex has a self-loop in `loopify Γ`. -/
theorem loopify_adj_self (Γ : SimpleGraph V) (x : V) : (loopify Γ).adj x x := Or.inl rfl

/-- The underlying simple graph `Γ.toSimpleGraph` obtained by removing self-loops. -/
def LoopedGraph.toSimpleGraph (Γ : LoopedGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ Γ.adj x y
  symm := ⟨fun _ _ ⟨hne, hadj⟩ ↦ ⟨hne.symm, Γ.adj_symm hadj⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Adjacency characterization for `LoopedGraph.toSimpleGraph`. -/
@[simp] theorem LoopedGraph.toSimpleGraph_adj {Γ : LoopedGraph V} {x y : V} :
    Γ.toSimpleGraph.Adj x y ↔ x ≠ y ∧ Γ.adj x y := Iff.rfl

/-- Removing self-loops from `loopify Γ` recovers the simple graph `Γ`. -/
@[simp] theorem toSimpleGraph_loopify (Γ : SimpleGraph V) : (loopify Γ).toSimpleGraph = Γ := by
  ext x y
  simp only [LoopedGraph.toSimpleGraph_adj, loopify_adj]
  exact ⟨fun ⟨hne, h⟩ ↦ h.resolve_left hne, fun h ↦ ⟨h.ne, Or.inr h⟩⟩

/-- The *closed neighborhood* of a vertex `x` in a `LoopedGraph`. -/
def LoopedGraph.closedNeighbor (Γ : LoopedGraph V) (x : V) : Set V :=
  insert x {y : V | Γ.adj x y}

/-- Membership characterization for `LoopedGraph.closedNeighbor`. -/
@[simp] theorem LoopedGraph.mem_closedNeighbor_iff {Γ : LoopedGraph V} {x y : V} :
    y ∈ Γ.closedNeighbor x ↔ y = x ∨ Γ.adj x y := Iff.rfl

/-- A vertex belongs to its own closed neighborhood in a `LoopedGraph`. -/
theorem LoopedGraph.self_mem_closedNeighbor (Γ : LoopedGraph V) (x : V) :
    x ∈ Γ.closedNeighbor x := Or.inl rfl

/-- Closed neighborhoods in `Γ : LoopedGraph V` agree with those in `Γ.toSimpleGraph`. -/
theorem closedNeighbor_toSimpleGraph (Γ : LoopedGraph V) (x : V) :
    Γ.closedNeighbor x = Γ.toSimpleGraph.closedNeighborSet x := by
  classical
  ext y
  simp only [LoopedGraph.mem_closedNeighbor_iff, SimpleGraph.mem_closedNeighborSet,
    LoopedGraph.toSimpleGraph_adj]
  exact ⟨fun hy ↦ hy.elim Or.inl fun hadj ↦
      if hyx : y = x then Or.inl hyx else Or.inr ⟨Ne.symm hyx, hadj⟩,
    fun hy ↦ hy.elim Or.inl fun ⟨_, hadj⟩ ↦ Or.inr hadj⟩

/-- Closed neighborhoods in `loopify Γ` agree with those in `Γ`. -/
@[simp] theorem closedNeighbor_loopify (Γ : SimpleGraph V) (x : V) :
    (loopify Γ).closedNeighbor x = Γ.closedNeighborSet x := by
  rw [closedNeighbor_toSimpleGraph, toSimpleGraph_loopify]

/-- **Definition**: the quotient looped graph `Γ / s` on `Quotient s`. -/
def loopQuotient (Γ : LoopedGraph V) (s : Setoid V) : LoopedGraph (Quotient s) where
  adj c₁ c₂ := ∃ x₁ x₂ : V, Quotient.mk s x₁ = c₁ ∧ Quotient.mk s x₂ = c₂ ∧ Γ.adj x₁ x₂
  symm := ⟨by rintro c₁ c₂ ⟨x₁, x₂, hx₁, hx₂, h⟩; exact ⟨x₂, x₁, hx₂, hx₁, Γ.adj_symm h⟩⟩

/-- Adjacency characterization for `loopQuotient`. -/
@[simp] theorem loopQuotient_adj_iff {Γ : LoopedGraph V} {s : Setoid V} {c₁ c₂ : Quotient s} :
    (loopQuotient Γ s).adj c₁ c₂ ↔
      ∃ x₁ x₂ : V, Quotient.mk s x₁ = c₁ ∧ Quotient.mk s x₂ = c₂ ∧ Γ.adj x₁ x₂ := Iff.rfl

/-- Removing self-loops from `loopQuotient (loopify Γ) s` yields `Γ.quotientGraph s`. -/
@[simp] theorem toSimpleGraph_loopQuotient_loopify (Γ : SimpleGraph V) (s : Setoid V) :
    (loopQuotient (loopify Γ) s).toSimpleGraph = Γ.quotientGraph s := by
  ext c₁ c₂
  simp only [LoopedGraph.toSimpleGraph_adj, loopQuotient_adj_iff, loopify_adj,
    SimpleGraph.quotientGraph_adj_iff]
  refine ⟨fun ⟨hne, x₁, x₂, hx₁, hx₂, h⟩ ↦ ⟨hne, x₁, x₂, ?_, hx₁, hx₂⟩,
    fun ⟨hne, x₁, x₂, h, hx₁, hx₂⟩ ↦ ⟨hne, x₁, x₂, hx₁, hx₂, Or.inr h⟩⟩
  rcases h with rfl | hadj
  · exact (hne (hx₁.symm.trans hx₂)).elim
  · exact hadj

end LoopedGraphs

/-! ### 2. Twin Reductions and Open Twins (Section 5.1) -/

section TwinRelations

variable {V : Type*}

/-- **Definition (Section 5.1)**: `x, y` are *closed twins* in `Γ` if `N_Γ[x] = N_Γ[y]`. -/
def closedTwinRel (Γ : SimpleGraph V) (x y : V) : Prop :=
  Γ.closedNeighborSet x = Γ.closedNeighborSet y

/-- On `Group.powerGraph G`, `closedTwinRel` coincides with `nRel G`. -/
theorem closedTwinRel_powerGraph_eq_nRel (G : Type*) [Group G] :
    closedTwinRel (Group.powerGraph G) = nRel G := rfl

/-- Equivalence relation instance for `closedTwinRel`. -/
theorem closedTwinRel_equivalence (Γ : SimpleGraph V) : Equivalence (closedTwinRel Γ) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid` on `V` induced by `closedTwinRel Γ`. -/
def closedTwinSetoid (Γ : SimpleGraph V) : Setoid V where
  r := closedTwinRel Γ
  iseqv := closedTwinRel_equivalence Γ

/-- **Definition (`\label{RelationOeT}`, `O`)**: `x, y` are *open twins* if `N_Γ(x) = N_Γ(y)`. -/
def openTwinRel (Γ : SimpleGraph V) (x y : V) : Prop := Γ.neighborSet x = Γ.neighborSet y

/-- **Remark (Section 5.1, `O` part)**: `openTwinRel Γ` is an equivalence relation on `V`. -/
theorem openTwinRel_equivalence (Γ : SimpleGraph V) : Equivalence (openTwinRel Γ) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- The `Setoid` on `V` induced by `openTwinRel Γ`. -/
def openTwinSetoid (Γ : SimpleGraph V) : Setoid V where
  r := openTwinRel Γ
  iseqv := openTwinRel_equivalence Γ

/-- **Definition (`\label{RelationOeT}`, `T`)**: `x, y` are *twins* if closed or open twins. -/
def twinRel (Γ : SimpleGraph V) (x y : V) : Prop := closedTwinRel Γ x y ∨ openTwinRel Γ x y

/-- Characterization of `twinRel`. -/
theorem twinRel_iff {Γ : SimpleGraph V} {x y : V} :
    twinRel Γ x y ↔ closedTwinRel Γ x y ∨ openTwinRel Γ x y := Iff.rfl

/-- Distinct closed twins are adjacent in `Γ`. -/
theorem adj_of_closedTwinRel {Γ : SimpleGraph V} {x y : V} (hne : x ≠ y)
    (h : closedTwinRel Γ x y) : Γ.Adj x y := by
  have hy : y ∈ Γ.closedNeighborSet y := SimpleGraph.self_mem_closedNeighborSet Γ y
  rw [← h, SimpleGraph.mem_closedNeighborSet] at hy
  exact hy.resolve_left hne.symm

/-- Open twins are never adjacent in `Γ`. -/
theorem not_adj_of_openTwinRel {Γ : SimpleGraph V} {x y : V} (h : openTwinRel Γ x y) :
    ¬ Γ.Adj x y := by
  intro hadj
  have hx : x ∈ Γ.neighborSet y := hadj.symm
  rw [← h, SimpleGraph.mem_neighborSet] at hx
  exact hx.ne rfl

/-- **Remark (Section 5.1)**: distinct vertices cannot be both closed twins and open twins. -/
theorem closedTwin_and_openTwin_disjoint {Γ : SimpleGraph V} {x y : V} (hne : x ≠ y) :
    ¬ (closedTwinRel Γ x y ∧ openTwinRel Γ x y) :=
  fun ⟨hc, ho⟩ ↦ not_adj_of_openTwinRel ho (adj_of_closedTwinRel hne hc)

private lemma closedTwin_openTwin_false {Γ : SimpleGraph V} {a b c : V}
    (hab : a ≠ b) (hbc : b ≠ c) (hN : closedTwinRel Γ a b) (hO : openTwinRel Γ b c) :
    False := by
  have hac : a ∈ Γ.neighborSet c := hO ▸ (adj_of_closedTwinRel hab hN).symm
  have hcb_mem : c ∈ Γ.closedNeighborSet b := hN ▸ Or.inr hac.symm
  have hcb_adj : Γ.Adj b c :=
    ((SimpleGraph.mem_closedNeighborSet Γ b c).mp hcb_mem).resolve_left (Ne.symm hbc)
  exact ((hO ▸ hcb_adj : c ∈ Γ.neighborSet c)).ne rfl

/-- **Remark (Section 5.1, `T` part)**: `twinRel Γ` is an equivalence relation on `V`. -/
theorem twinRel_equivalence (Γ : SimpleGraph V) : Equivalence (twinRel Γ) := by
  classical
  refine ⟨fun _ ↦ Or.inr rfl, fun h ↦ h.elim (fun hc ↦ Or.inl hc.symm) (fun ho ↦ Or.inr ho.symm),
    fun {x y z} hxy hyz ↦ ?_⟩
  rcases hxy with hxyN | hxyO <;> rcases hyz with hyzN | hyzO
  · exact Or.inl (hxyN.trans hyzN)
  · exact if h1 : x = y then Or.inr (h1 ▸ hyzO)
      else if h2 : y = z then Or.inl (h2 ▸ hxyN)
      else (closedTwin_openTwin_false h1 h2 hxyN hyzO).elim
  · exact if h1 : x = y then Or.inl (h1 ▸ hyzN)
      else if h2 : y = z then Or.inr (h2 ▸ hxyO)
      else (closedTwin_openTwin_false (Ne.symm h2) (Ne.symm h1) hyzN.symm hxyO.symm).elim
  · exact Or.inr (hxyO.trans hyzO)

/-- The `Setoid` on `V` induced by `twinRel Γ`. -/
def twinSetoid (Γ : SimpleGraph V) : Setoid V where
  r := twinRel Γ
  iseqv := twinRel_equivalence Γ

private lemma zpow_mod_orderOf_double_eq {G : Type*} [Group G] {z w : G} {m : ℤ}
    (hw1 : w ≠ 1) (hwo : orderOf w = 2) (hzm : z ^ m = w) :
    m % (orderOf z : ℤ) * 2 = (orderOf z : ℤ) := by
  have hw2 : w ^ (2 : ℤ) = 1 := by exact_mod_cast (hwo ▸ pow_orderOf_eq_one w)
  have hz2m : z ^ (m * 2) = 1 := by rw [zpow_mul, hzm, hw2]
  by_cases hoz : orderOf z = 0
  · have hm2 : m * 2 = 0 := by simpa [hoz] using orderOf_dvd_iff_zpow_eq_one.mpr hz2m
    rw [(by omega : m = 0), zpow_zero] at hzm
    exact (hw1 hzm.symm).elim
  · have hpos : 0 < orderOf z := Nat.pos_of_ne_zero hoz
    set r := m % (orderOf z : ℤ)
    have hzm' : z ^ r = w := by rwa [zpow_mod_orderOf]
    have hr0 : 0 ≤ r := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hoz)
    have hrn : r < (orderOf z : ℤ) := Int.emod_lt_of_pos m (Int.natCast_pos.mpr hpos)
    have hr_pos : 0 < r := lt_of_le_of_ne hr0 fun h ↦ hw1 (by rw [← hzm', ← h, zpow_zero])
    have hz2r : z ^ (r * 2) = 1 := by rw [zpow_mul, hzm', hw2]
    obtain ⟨q, hq⟩ := orderOf_dvd_iff_zpow_eq_one.mpr hz2r
    have hq_pos : 0 < q := by nlinarith
    have hq_lt2 : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    nlinarith

/-- **Proposition (`\label{open_twins=involution}`, repaired with `x ≠ y`)**: for distinct
`x ≠ y` in a group `G`, `x` and `y` are open twins in `Group.powerGraph G` iff both are
involutions (`orderOf = 2`) with `(Group.powerGraph G).neighborSet _ = {1}`. -/
theorem openTwinRel_iff_repaired {G : Type*} [Group G] {x y : G} (hne : x ≠ y) :
    openTwinRel (Group.powerGraph G) x y ↔
      orderOf x = 2 ∧ orderOf y = 2 ∧
        (Group.powerGraph G).neighborSet x = {1} ∧
        (Group.powerGraph G).neighborSet y = {1} := by
  refine ⟨fun hO ↦ ?_, fun ⟨_, _, hx1, hy1⟩ ↦ by rw [openTwinRel, hx1, hy1]⟩
  have hnot_adj : ¬ (Group.powerGraph G).Adj x y := not_adj_of_openTwinRel hO
  have hx1 : x ≠ 1 := fun hx ↦
    hnot_adj (hx ▸ Group.powerGraph_adj_one_left.mpr fun hy ↦ hne (hx.trans hy.symm))
  have hy1 : y ≠ 1 := fun hy ↦
    hnot_adj (hy ▸ Group.powerGraph_adj_one_right.mpr fun hx ↦ hne (hx.trans hy.symm))
  have hn_triv : ∀ {a b : G}, a ≠ b → openTwinRel (Group.powerGraph G) a b →
      ∀ z : G, nRel G a z → z = a := by
    intro a b hab hOab z haz
    by_contra hza
    have hz_in : z ∈ (Group.powerGraph G).neighborSet a :=
      ((SimpleGraph.mem_closedNeighborSet _ _ _).mp
        (haz ▸ SimpleGraph.self_mem_closedNeighborSet _ z)).resolve_left hza
    have hbz : z ∈ (Group.powerGraph G).neighborSet b := hOab ▸ hz_in
    have hba : b ∈ (Group.powerGraph G).closedNeighborSet a :=
      haz ▸ Or.inr ((SimpleGraph.mem_neighborSet _ _ _).mp hbz).symm
    exact not_adj_of_openTwinRel hOab
      (((SimpleGraph.mem_closedNeighborSet _ _ _).mp hba).resolve_left hab.symm)
  have hord2 : ∀ {a b : G}, a ≠ 1 → a ≠ b → openTwinRel (Group.powerGraph G) a b →
      orderOf a = 2 := by
    intro a b ha1 hab hOab
    have hainv : a⁻¹ = a :=
      hn_triv hab hOab a⁻¹ (diamondRel_le_nRel (diamondRel_iff_zpowers_eq.mpr (by simp)))
    have hsq : a ^ 2 = 1 := by simpa [sq, hainv] using inv_mul_cancel a
    exact ((Nat.dvd_prime Nat.prime_two).mp (orderOf_dvd_iff_pow_eq_one.mpr hsq)).resolve_left
      fun h1 ↦ ha1 (orderOf_eq_one_iff.mp h1)
  have hx_ord : orderOf x = 2 := hord2 hx1 hne hO
  have hy_ord : orderOf y = 2 := hord2 hy1 hne.symm hO.symm
  have hopen_x : (Group.powerGraph G).neighborSet x = {1} := by
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
    refine ⟨fun hxz ↦ ?_, fun hz ↦ hz ▸ Group.powerGraph_adj_one_right.mpr hx1⟩
    by_contra hz1
    have hyz : (Group.powerGraph G).Adj y z :=
      (SimpleGraph.mem_neighborSet _ _ _).mp
        (hO ▸ (hxz : z ∈ (Group.powerGraph G).neighborSet x))
    have hmem_z : ∀ {a : G}, orderOf a = 2 → (Group.powerGraph G).Adj a z →
        a ∈ Subgroup.zpowers z := by
      intro a hao haz
      rcases haz.2 with haz' | hza'
      · exact haz'
      · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hza'
        rw [← zpow_mod_orderOf a k, hao] at hk
        norm_cast at hk
        have hm2 : k % (2 : ℤ) = 0 ∨ k % (2 : ℤ) = 1 := by omega
        rcases hm2 with h0' | h1'
        · rw [h0', zpow_zero] at hk; exact (hz1 hk.symm).elim
        · rw [h1', zpow_one] at hk; exact (haz.1 hk).elim
    obtain ⟨a, ha⟩ := Subgroup.mem_zpowers_iff.mp (hmem_z hx_ord hxz)
    obtain ⟨b, hb⟩ := Subgroup.mem_zpowers_iff.mp (hmem_z hy_ord hyz)
    have hax := zpow_mod_orderOf_double_eq hx1 hx_ord ha
    have hby := zpow_mod_orderOf_double_eq hy1 hy_ord hb
    have hmod_eq : a % (orderOf z : ℤ) = b % (orderOf z : ℤ) := by omega
    exact hne (by rw [← ha, ← hb, ← zpow_mod_orderOf z a, ← zpow_mod_orderOf z b, hmod_eq])
  exact ⟨hx_ord, hy_ord, hopen_x, hO.symm ▸ hopen_x⟩

end TwinRelations

/-! ### 3. Homomorphisms of Looped Graphs and `N`-Quotient Properties (Section 5.2) -/

section LoopedHomomorphisms

variable {V V₁ V₂ : Type*}

/-- A homomorphism `Γ₁.Hom Γ₂` between looped graphs preserves adjacency (self-loops allowed). -/
@[ext]
structure LoopedGraph.Hom (Γ₁ : LoopedGraph V₁) (Γ₂ : LoopedGraph V₂) where
  /-- Underlying vertex map. -/
  toFun : V₁ → V₂
  /-- Adjacency preservation. -/
  map_adj' : ∀ {x y : V₁}, Γ₁.adj x y → Γ₂.adj (toFun x) (toFun y)

instance {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} : FunLike (Γ₁.Hom Γ₂) V₁ V₂ where
  coe := LoopedGraph.Hom.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Evaluation of a `LoopedGraph.Hom` constructed from `toFun` and `map_adj'`. -/
@[simp] theorem LoopedGraph.Hom.coe_mk {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂}
    (f : V₁ → V₂) (hf : ∀ {x y : V₁}, Γ₁.adj x y → Γ₂.adj (f x) (f y)) (x : V₁) :
    (LoopedGraph.Hom.mk f hf) x = f x := rfl

/-- Homomorphisms of looped graphs preserve adjacency. -/
theorem LoopedGraph.Hom.map_adj {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂}
    (ψ : Γ₁.Hom Γ₂) {x y : V₁} (h : Γ₁.adj x y) : Γ₂.adj (ψ x) (ψ y) := ψ.map_adj' h

/-- Every looped-graph homomorphism maps `Γ₁.closedNeighbor x` into `Γ₂.closedNeighbor (ψ x)`. -/
theorem LoopedGraph.Hom.mapsTo_closedNeighbor {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂}
    (ψ : Γ₁.Hom Γ₂) (x : V₁) :
    Set.MapsTo ψ (Γ₁.closedNeighbor x) (Γ₂.closedNeighbor (ψ x)) := by
  rintro y (rfl | hadj)
  · exact Or.inl rfl
  · exact Or.inr (ψ.map_adj hadj)

/-- **Definition (`\label{Properties-graph-homomorphism}` a)**: `ψ` is *complete* if surjective on
vertices and every edge of `Γ₂` lifts to an edge of `Γ₁`. -/
def IsComplete {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  Function.Surjective ψ ∧
    ∀ y₁ y₂ : V₂, Γ₂.adj y₁ y₂ → ∃ x₁ x₂ : V₁, Γ₁.adj x₁ x₂ ∧ ψ x₁ = y₁ ∧ ψ x₂ = y₂

/-- **Definition (`\label{Properties-graph-homomorphism}` b)**: `ψ` is *tame* if vertices in the
same fiber of `ψ` are joined by a path in `Γ₁`. -/
def IsTame {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  ∀ x y : V₁, ψ x = ψ y → Γ₁.toSimpleGraph.Reachable x y

/-- **Definition (`\label{Properties-graph-homomorphism}` c)**: `ψ` is *locally surjective* if
`ψ` maps `Γ₁.closedNeighbor x` surjectively onto `Γ₂.closedNeighbor (ψ x)` for every `x`. -/
def IsLocallySurjective {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  ∀ x : V₁, Set.SurjOn ψ (Γ₁.closedNeighbor x) (Γ₂.closedNeighbor (ψ x))

/-- **Definition (`\label{Properties-graph-homomorphism}` c)**: `ψ` is *locally injective* if
`ψ` is injective on `Γ₁.closedNeighbor x` for every `x`. -/
def IsLocallyInjective {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  ∀ x : V₁, Set.InjOn ψ (Γ₁.closedNeighbor x)

/-- **Definition (`\label{Properties-graph-homomorphism}` c)**: `ψ` is *locally bijective* if
`ψ` maps `Γ₁.closedNeighbor x` bijectively onto `Γ₂.closedNeighbor (ψ x)` for every `x`. -/
def IsLocallyBijective {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  ∀ x : V₁, Set.BijOn ψ (Γ₁.closedNeighbor x) (Γ₂.closedNeighbor (ψ x))

/-- A homomorphism is locally bijective iff it is locally injective and locally surjective. -/
theorem isLocallyBijective_iff {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} {ψ : Γ₁.Hom Γ₂} :
    IsLocallyBijective ψ ↔ IsLocallyInjective ψ ∧ IsLocallySurjective ψ :=
  ⟨fun h ↦ ⟨fun x ↦ (h x).injOn, fun x ↦ (h x).surjOn⟩,
    fun ⟨hi, hs⟩ x ↦ ⟨ψ.mapsTo_closedNeighbor x, hi x, hs x⟩⟩

/-- **Definition (`\label{Properties-graph-homomorphism}` d)**: `ψ` is *locally strong* if every
edge `{ψ x₁, ψ x₂}` lifts from any `x₁' ∈ ψ⁻¹(ψ x₁)` to some `x₂' ∈ ψ⁻¹(ψ x₂)`. -/
def IsLocallyStrong {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  ∀ x₁ x₂ : V₁, Γ₂.adj (ψ x₁) (ψ x₂) →
    ∀ x₁' : V₁, ψ x₁' = ψ x₁ → ∃ x₂' : V₁, ψ x₂' = ψ x₂ ∧ Γ₁.adj x₁' x₂'

/-- **Definition (`\label{Properties-graph-homomorphism}` e)**: `ψ` is *pseudo-covering* if it
is locally strong and surjective. -/
def IsPseudoCovering {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂} (ψ : Γ₁.Hom Γ₂) : Prop :=
  IsLocallyStrong ψ ∧ Function.Surjective ψ

/-- Every pseudo-covering homomorphism is locally surjective. -/
theorem IsPseudoCovering.isLocallySurjective {Γ₁ : LoopedGraph V₁} {Γ₂ : LoopedGraph V₂}
    {ψ : Γ₁.Hom Γ₂} (h : IsPseudoCovering ψ) : IsLocallySurjective ψ := by
  intro x y hy
  rcases hy with rfl | hadj
  · exact ⟨x, Γ₁.self_mem_closedNeighbor x, rfl⟩
  · obtain ⟨x₂, rfl⟩ := h.2 y
    obtain ⟨x₂', hx₂', hadj'⟩ := h.1 x x₂ hadj x rfl
    exact ⟨x₂', Or.inr hadj', hx₂'⟩

/-- The canonical quotient projection `π_s : Γ → Γ / s` as a `LoopedGraph.Hom`. -/
def loopQuotientProj (Γ : LoopedGraph V) (s : Setoid V) : Γ.Hom (loopQuotient Γ s) where
  toFun := Quotient.mk s
  map_adj' hadj := ⟨_, _, rfl, rfl, hadj⟩

/-- Evaluation of `loopQuotientProj`. -/
@[simp] theorem loopQuotientProj_apply (Γ : LoopedGraph V) (s : Setoid V) (x : V) :
    loopQuotientProj Γ s x = Quotient.mk s x := rfl

/-- **Remark**: `loopQuotientProj Γ s` is a surjective
homomorphism from `Γ` onto `loopQuotient Γ s`. -/
theorem loopQuotientProj_surj_hom (Γ : LoopedGraph V) (s : Setoid V) :
    Function.Surjective (loopQuotientProj Γ s) := Quotient.exists_rep

/-- The quotient projection `loopQuotientProj Γ s` is always complete. -/
theorem loopQuotientProj_isComplete (Γ : LoopedGraph V) (s : Setoid V) :
    IsComplete (loopQuotientProj Γ s) :=
  ⟨loopQuotientProj_surj_hom Γ s, fun _ _ hc ↦
    let ⟨x₁, x₂, hx₁, hx₂, hadj⟩ := loopQuotient_adj_iff.mp hc; ⟨x₁, x₂, hadj, hx₁, hx₂⟩⟩

/-- Unfolding characterization of `IsTame` for `loopQuotientProj (loopify Γ) s`. -/
theorem isTame_loopQuotientProj_loopify_iff (Γ : SimpleGraph V) (s : Setoid V) :
    IsTame (loopQuotientProj (loopify Γ) s) ↔
      ∀ x y : V, Quotient.mk s x = Quotient.mk s y → Γ.Reachable x y := by simp [IsTame]

/-- **Remark (`\label{pi_psudo-covering}`, adjacency)**: `x` and `y` are adjacent in the looped
power graph iff their `N`-classes are adjacent in the looped `N`-quotient. -/
theorem nQuotientProj_adj_iff {G : Type*} [Group G] (x y : G) :
    (loopify (Group.powerGraph G)).adj x y ↔
      (loopQuotient (loopify (Group.powerGraph G)) (nSetoid G)).adj
        (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G) x)
        (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G) y) := by
  refine ⟨fun h ↦ (loopQuotientProj _ _).map_adj h, fun h ↦ ?_⟩
  by_cases hxy : x = y
  · exact Or.inl hxy
  · right
    obtain ⟨x₀, y₀, hx₀, hy₀, hadj₀⟩ := loopQuotient_adj_iff.mp h
    have hx₀N : nRel G x₀ x := Quotient.exact (s := nSetoid G) hx₀
    have hy₀N : nRel G y₀ y := Quotient.exact (s := nSetoid G) hy₀
    rcases hadj₀ with rfl | hadj₀
    · exact adj_of_nRel (nRel_trans (nRel_symm hx₀N) hy₀N) hxy
    · have hy₀_mem : y₀ ∈ (Group.powerGraph G).closedNeighborSet x := hx₀N ▸ Or.inr hadj₀
      rcases (SimpleGraph.mem_closedNeighborSet _ _ _).mp hy₀_mem with rfl | hxy₀
      · exact adj_of_nRel hy₀N hxy
      · have hx_mem : x ∈ (Group.powerGraph G).closedNeighborSet y := hy₀N ▸ Or.inr hxy₀.symm
        exact (((SimpleGraph.mem_closedNeighborSet _ _ _).mp hx_mem).resolve_left hxy).symm

/-- **Remark (`\label{pi_psudo-covering}`, locally strong)**: the `N`-quotient projection on the
looped power graph is locally strong. -/
theorem nQuotientProj_locallyStrong (G : Type*) [Group G] :
    IsLocallyStrong (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G)) := by
  intro x₁ x₂ hadj x₁' hx₁'
  refine ⟨x₂, rfl, ?_⟩; rw [nQuotientProj_adj_iff]; simpa [hx₁'] using hadj

/-- **Remark (`\label{pi_psudo-covering}`, pseudo-covering)**: the `N`-quotient projection on the
looped power graph is pseudo-covering. -/
theorem nQuotientProj_pseudoCovering (G : Type*) [Group G] :
    IsPseudoCovering (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G)) :=
  ⟨nQuotientProj_locallyStrong G, loopQuotientProj_surj_hom _ _⟩

/-- **Lemma**: the `N`-quotient projection on the looped power graph of
any group `G` is complete, tame, and pseudo-covering. -/
theorem nQuotientProj_properties (G : Type*) [Group G] :
    let π := loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G)
    IsComplete π ∧ IsTame π ∧ IsPseudoCovering π := by
  classical
  refine ⟨loopQuotientProj_isComplete _ _, ?_, nQuotientProj_pseudoCovering G⟩
  rw [isTame_loopQuotientProj_loopify_iff]
  exact fun x y hxy ↦ if h : x = y then h ▸ .refl _
    else (adj_of_nRel (Quotient.exact (s := nSetoid G) hxy) h).reachable

end LoopedHomomorphisms

/-! ### 4. Connected Components and Tame Quotients -/

section TameQuotient

variable {V : Type*}

/-- The number of connected components `c(Γ)` of a simple graph `Γ`. -/
noncomputable def numComponents (Γ : SimpleGraph V) : ℕ := Nat.card Γ.ConnectedComponent

/-- Definitional expansion of `numComponents`. -/
lemma numComponents_def (Γ : SimpleGraph V) :
    numComponents Γ = Nat.card Γ.ConnectedComponent := rfl

/-- Reachability pushes forward along `Quotient.mk s` into `Γ.quotientGraph s`. -/
theorem reachable_quotientGraph_of_reachable (Γ : SimpleGraph V) (s : Setoid V)
    {x y : V} (h : Γ.Reachable x y) :
    (Γ.quotientGraph s).Reachable (Quotient.mk s x) (Quotient.mk s y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact .refl _
  | @cons a b _ hab _ ih =>
    by_cases heq : Quotient.mk s a = Quotient.mk s b
    · rwa [heq]
    · exact (SimpleGraph.Adj.reachable
        (SimpleGraph.quotientGraph_adj_iff.mpr ⟨heq, a, b, hab, rfl, rfl⟩)).trans ih

/-- Along a tame quotient projection, reachability in `Γ.quotientGraph s` lifts back to `Γ`. -/
theorem reachable_of_reachable_quotientGraph_of_isTame {Γ : SimpleGraph V} {s : Setoid V}
    (htame : IsTame (loopQuotientProj (loopify Γ) s)) {x y : V}
    (h : (Γ.quotientGraph s).Reachable (Quotient.mk s x) (Quotient.mk s y)) :
    Γ.Reachable x y := by
  rw [isTame_loopQuotientProj_loopify_iff] at htame
  have hgen : ∀ {c₁ c₂ : Quotient s} (w : (Γ.quotientGraph s).Walk c₁ c₂)
      {a b : V}, Quotient.mk s a = c₁ → Quotient.mk s b = c₂ → Γ.Reachable a b := by
    intro c₁ c₂ w
    induction w with
    | nil => intro a b ha hb; exact htame a b (ha.trans hb.symm)
    | @cons _ c' _ hadj _ ih =>
      intro a b ha hb
      obtain ⟨_, u, v, huv, hu, hv⟩ := SimpleGraph.quotientGraph_adj_iff.mp hadj
      exact (htame a u (ha.trans hu.symm)).trans (huv.reachable.trans (ih hv hb))
  obtain ⟨w⟩ := h
  exact hgen w rfl rfl

private def quotientComponentMap (Γ : SimpleGraph V) (s : Setoid V) :
    Γ.ConnectedComponent → (Γ.quotientGraph s).ConnectedComponent :=
  SimpleGraph.ConnectedComponent.lift
    (fun x ↦ (Γ.quotientGraph s).connectedComponentMk (Quotient.mk s x))
    (fun _ _ h _ ↦ SimpleGraph.ConnectedComponent.eq.mpr
      (reachable_quotientGraph_of_reachable Γ s h.reachable))

private lemma quotientComponentMap_surjective (Γ : SimpleGraph V) (s : Setoid V) :
    Function.Surjective (quotientComponentMap Γ s) := by
  intro C; obtain ⟨c, rfl⟩ := C.exists_rep; obtain ⟨x, rfl⟩ := Quotient.exists_rep c
  exact ⟨Γ.connectedComponentMk x, rfl⟩

private lemma finite_connectedComponent [Finite V] (Γ : SimpleGraph V) :
    Finite Γ.ConnectedComponent :=
  Finite.of_surjective Γ.connectedComponentMk fun C ↦ C.exists_rep

/-- Tame quotients induce a bijection on connected components and preserve `numComponents`. -/
theorem numComponents_eq_of_isTame {Γ : SimpleGraph V} {s : Setoid V}
    (htame : IsTame (loopQuotientProj (loopify Γ) s)) :
    numComponents Γ = numComponents (Γ.quotientGraph s) := by
  refine Nat.card_congr (Equiv.ofBijective (quotientComponentMap Γ s) ⟨?_, ?_⟩)
  · intro C₁ C₂ heq
    obtain ⟨x, rfl⟩ := C₁.exists_rep
    obtain ⟨y, rfl⟩ := C₂.exists_rep
    change Γ.connectedComponentMk x = Γ.connectedComponentMk y
    change (Γ.quotientGraph s).connectedComponentMk (Quotient.mk s x) =
      (Γ.quotientGraph s).connectedComponentMk (Quotient.mk s y) at heq
    rw [SimpleGraph.ConnectedComponent.eq]
    exact reachable_of_reachable_quotientGraph_of_isTame htame
      (SimpleGraph.ConnectedComponent.eq.mp heq)
  · exact quotientComponentMap_surjective Γ s

/-- **Proposition (`\label{tame_quotient}` i, repaired)**: for `[Finite V]`,
`numComponents (Γ.quotientGraph s) ≤ numComponents Γ`. -/
theorem numComponents_quotientGraph_le [Finite V] (Γ : SimpleGraph V) (s : Setoid V) :
    numComponents (Γ.quotientGraph s) ≤ numComponents Γ := by
  have := finite_connectedComponent Γ
  have : Finite (Γ.quotientGraph s).ConnectedComponent :=
    Finite.of_surjective _ (quotientComponentMap_surjective Γ s)
  let _ := Fintype.ofFinite Γ.ConnectedComponent
  let _ := Fintype.ofFinite (Γ.quotientGraph s).ConnectedComponent
  simpa [numComponents, Nat.card_eq_fintype_card] using
    Fintype.card_le_of_surjective _ (quotientComponentMap_surjective Γ s)

/-- **Proposition (`\label{tame_quotient}` ii)**: for `[Finite V]`,
`numComponents Γ = numComponents (Γ.quotientGraph s)` iff the quotient projection is tame. -/
theorem numComponents_eq_quotientGraph_iff [Finite V] (Γ : SimpleGraph V) (s : Setoid V) :
    numComponents Γ = numComponents (Γ.quotientGraph s) ↔
      IsTame (loopQuotientProj (loopify Γ) s) := by
  refine ⟨fun hcard ↦ ?_, fun htame ↦ numComponents_eq_of_isTame htame⟩
  have := finite_connectedComponent Γ
  have : Finite (Γ.quotientGraph s).ConnectedComponent :=
    Finite.of_surjective _ (quotientComponentMap_surjective Γ s)
  let _ := Fintype.ofFinite Γ.ConnectedComponent
  let _ := Fintype.ofFinite (Γ.quotientGraph s).ConnectedComponent
  have hbij : Function.Bijective (quotientComponentMap Γ s) :=
    (Fintype.bijective_iff_surjective_and_card (quotientComponentMap Γ s)).mpr
      ⟨quotientComponentMap_surjective Γ s,
        by simpa [numComponents, Nat.card_eq_fintype_card] using hcard⟩
  rw [isTame_loopQuotientProj_loopify_iff]
  intro x y hxy
  rw [← SimpleGraph.ConnectedComponent.eq]
  apply hbij.injective
  change (Γ.quotientGraph s).connectedComponentMk (Quotient.mk s x) =
    (Γ.quotientGraph s).connectedComponentMk (Quotient.mk s y)
  rw [hxy]

/-- **Proposition (`\label{tame_quotient}` iii)**: `Γ.Connected` iff `(Γ.quotientGraph s).Connected`
and the quotient projection is tame. -/
theorem connected_iff_quotientGraph_connected_and_isTame (Γ : SimpleGraph V) (s : Setoid V) :
    Γ.Connected ↔ (Γ.quotientGraph s).Connected ∧ IsTame (loopQuotientProj (loopify Γ) s) := by
  rw [SimpleGraph.connected_iff, SimpleGraph.connected_iff, isTame_loopQuotientProj_loopify_iff]
  refine ⟨fun ⟨hreach, ⟨v⟩⟩ ↦ ⟨⟨fun c₁ c₂ ↦ ?_, ⟨Quotient.mk s v⟩⟩, fun x y _ ↦ hreach x y⟩,
    fun ⟨⟨hreach, ⟨c⟩⟩, htame⟩ ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := Quotient.exists_rep c₁
    obtain ⟨y, rfl⟩ := Quotient.exists_rep c₂
    exact reachable_quotientGraph_of_reachable Γ s (hreach x y)
  · obtain ⟨v, _⟩ := Quotient.exists_rep c
    refine ⟨fun x y ↦ reachable_of_reachable_quotientGraph_of_isTame ?_ (hreach _ _), ⟨v⟩⟩
    rwa [isTame_loopQuotientProj_loopify_iff]

/-- **Proposition (`\label{tame_quotient}`, repaired i–iii)**: for `[Finite V]`, combines
`numComponents_quotientGraph_le`, `numComponents_eq_quotientGraph_iff`, and
`connected_iff_quotientGraph_connected_and_isTame`. -/
theorem tame_quotient_le_and_iff [Finite V] (Γ : SimpleGraph V) (s : Setoid V) :
    numComponents (Γ.quotientGraph s) ≤ numComponents Γ ∧
      (numComponents Γ = numComponents (Γ.quotientGraph s) ↔
        IsTame (loopQuotientProj (loopify Γ) s)) ∧
      (Γ.Connected ↔ (Γ.quotientGraph s).Connected ∧
        IsTame (loopQuotientProj (loopify Γ) s)) :=
  ⟨numComponents_quotientGraph_le Γ s,
    numComponents_eq_quotientGraph_iff Γ s,
    connected_iff_quotientGraph_connected_and_isTame Γ s⟩

end TameQuotient

/-! ### 5. Proper Power Graph Quotients (Chapter 5 End) -/

section ProperPowerGraphQuotients

variable {G : Type*} [Group G]

variable (G) in
/-- Restriction of `diamondSetoid G` to `G \ {1}`. -/
def properDiamondSetoid : Setoid {g : G // g ≠ 1} := Setoid.comap Subtype.val (diamondSetoid G)

variable (G) in
/-- Restriction of `nSetoid G` to `G \ {1}`. -/
def properNSetoid : Setoid {g : G // g ≠ 1} := Setoid.comap Subtype.val (nSetoid G)

variable (G) in
/-- Restriction of `openTwinSetoid (Group.powerGraph G)` to `G \ {1}`. -/
def properOpenTwinSetoid : Setoid {g : G // g ≠ 1} :=
  Setoid.comap Subtype.val (openTwinSetoid (Group.powerGraph G))

variable (G) in
/-- Restriction of `twinSetoid (Group.powerGraph G)` to `G \ {1}`. -/
def properTwinSetoid : Setoid {g : G // g ≠ 1} :=
  Setoid.comap Subtype.val (twinSetoid (Group.powerGraph G))

/-- On `G \ {1}`, `properNSetoid G` coincides with `closedTwinRel (properPowerGraph G)`. -/
theorem properNSetoid_iff_closedTwinRel {x y : {g : G // g ≠ 1}} :
    (properNSetoid G).r x y ↔ closedTwinRel (properPowerGraph G) x y := by
  classical
  change nRel G x.1 y.1 ↔
    (properPowerGraph G).closedNeighborSet x = (properPowerGraph G).closedNeighborSet y
  simp only [nRel_def, Set.ext_iff, SimpleGraph.mem_closedNeighborSet, properPowerGraph_adj]
  exact ⟨fun h z ↦ by simpa [Subtype.ext_iff] using h z.1, fun h z ↦
    if hz1 : z = 1 then by subst hz1; simp [x.2, y.2]
    else by simpa [Subtype.ext_iff] using h ⟨z, hz1⟩⟩

/-- On `G \ {1}`, `properOpenTwinSetoid G` coincides with `openTwinRel (properPowerGraph G)`. -/
theorem properOpenTwinSetoid_iff_openTwinRel {x y : {g : G // g ≠ 1}} :
    (properOpenTwinSetoid G).r x y ↔ openTwinRel (properPowerGraph G) x y := by
  classical
  change openTwinRel (Group.powerGraph G) x.1 y.1 ↔
    (properPowerGraph G).neighborSet x = (properPowerGraph G).neighborSet y
  simp only [openTwinRel, Set.ext_iff, SimpleGraph.mem_neighborSet, properPowerGraph_adj]
  exact ⟨fun h z ↦ h z.1, fun h z ↦
    if hz1 : z = 1 then by subst hz1; simp [x.2, y.2] else h ⟨z, hz1⟩⟩

/-- On `G \ {1}`, `properTwinSetoid G` coincides with `twinRel (properPowerGraph G)`. -/
theorem properTwinSetoid_iff_twinRel {x y : {g : G // g ≠ 1}} :
    (properTwinSetoid G).r x y ↔ twinRel (properPowerGraph G) x y :=
  or_congr properNSetoid_iff_closedTwinRel properOpenTwinSetoid_iff_openTwinRel

variable (G) in
/-- **Lemma (`\label{LemmaBubboloni}`, Bubboloni et al. Lemma 3.6)**: `P*(G) / ◇` is a tame and
pseudo-covering quotient of `P*(G)`, and `c*(G) = c_◇*(G)`. -/
theorem properDiamondQuotient_tame_pseudoCovering :
    let π := loopQuotientProj (loopify (properPowerGraph G)) (properDiamondSetoid G)
    IsTame π ∧ IsPseudoCovering π ∧
      numComponents (properPowerGraph G) =
        numComponents ((properPowerGraph G).quotientGraph (properDiamondSetoid G)) := by
  classical
  have htame :
      IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properDiamondSetoid G)) := by
    rw [isTame_loopQuotientProj_loopify_iff]
    exact fun x y hxy ↦ if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable
      ⟨Subtype.coe_ne_coe.mpr h, Or.inl (diamondRel_iff_zpowers_eq.mp
        (Quotient.exact (s := properDiamondSetoid G) hxy) ▸ Subgroup.mem_zpowers x.1)⟩
  refine ⟨htame, ⟨?_, loopQuotientProj_surj_hom _ _⟩, numComponents_eq_of_isTame htame⟩
  intro x₁ x₂ hadj x₁' hx₁'
  refine ⟨x₂, rfl, ?_⟩
  by_cases hne : x₁' = x₂
  · exact hne ▸ loopify_adj_self _ _
  · right; rw [properPowerGraph_adj, Group.powerGraph_adj]
    refine ⟨Subtype.coe_ne_coe.mpr hne, ?_⟩
    obtain ⟨a, b, ha, hb, hab⟩ := loopQuotient_adj_iff.mp hadj
    have ha_sub : Subgroup.zpowers a.1 = Subgroup.zpowers x₁'.1 :=
      diamondRel_iff_zpowers_eq.mp (diamondRel_trans
        (Quotient.exact (s := properDiamondSetoid G) ha)
        (diamondRel_symm (Quotient.exact (s := properDiamondSetoid G) hx₁')))
    have hb_sub : Subgroup.zpowers b.1 = Subgroup.zpowers x₂.1 :=
      diamondRel_iff_zpowers_eq.mp (Quotient.exact (s := properDiamondSetoid G) hb)
    rcases hab with rfl | hab
    · left; rw [← hb_sub, ha_sub]; exact Subgroup.mem_zpowers x₁'.1
    · rcases (properPowerGraph_adj.trans Group.powerGraph_adj |>.mp hab).2 with ha_b | hb_a
      · left; exact (by rw [← ha_sub, ← hb_sub]; exact Subgroup.zpowers_le.mpr ha_b :
          Subgroup.zpowers x₁'.1 ≤ Subgroup.zpowers x₂.1) (Subgroup.mem_zpowers x₁'.1)
      · right; exact (by rw [← ha_sub, ← hb_sub]; exact Subgroup.zpowers_le.mpr hb_a :
          Subgroup.zpowers x₂.1 ≤ Subgroup.zpowers x₁'.1) (Subgroup.mem_zpowers x₂.1)

variable (G) in
/-- **Lemma (Chapter 5, `N`-quotient of `P*(G)`)**: `P*(G) / N` is a tame and pseudo-covering
quotient of `P*(G)`, and `c*(G) = c_N*(G)`. -/
theorem properNQuotient_tame_pseudoCovering :
    let π := loopQuotientProj (loopify (properPowerGraph G)) (properNSetoid G)
    IsTame π ∧ IsPseudoCovering π ∧
      numComponents (properPowerGraph G) =
        numComponents ((properPowerGraph G).quotientGraph (properNSetoid G)) := by
  classical
  have htame :
      IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properNSetoid G)) := by
    rw [isTame_loopQuotientProj_loopify_iff]
    exact fun x y hxy ↦ if h : x = y then h ▸ .refl _ else SimpleGraph.Adj.reachable
      (adj_of_nRel (Quotient.exact (s := properNSetoid G) hxy) (Subtype.coe_ne_coe.mpr h))
  refine ⟨htame, ⟨?_, loopQuotientProj_surj_hom _ _⟩, numComponents_eq_of_isTame htame⟩
  intro x₁ x₂ hadj x₁' hx₁'
  refine ⟨x₂, rfl, ?_⟩
  by_cases hne : x₁' = x₂
  · exact hne ▸ loopify_adj_self _ _
  · right
    obtain ⟨a, b, ha, hb, hab⟩ := loopQuotient_adj_iff.mp hadj
    have hq : (loopQuotient (loopify (Group.powerGraph G)) (nSetoid G)).adj
        (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G) x₁'.1)
        (loopQuotientProj (loopify (Group.powerGraph G)) (nSetoid G) x₂.1) :=
      ⟨a.1, b.1,
        Quotient.sound (nRel_trans (Quotient.exact (s := properNSetoid G) ha)
          (nRel_symm (Quotient.exact (s := properNSetoid G) hx₁'))),
        Quotient.sound (Quotient.exact (s := properNSetoid G) hb),
        hab.elim (fun heq ↦ Or.inl (congrArg Subtype.val heq)) Or.inr⟩
    exact ((nQuotientProj_adj_iff x₁'.1 x₂.1).mpr hq).resolve_left (Subtype.coe_ne_coe.mpr hne)

private lemma not_reachable_properPowerGraph_of_openTwin {x y : {g : G // g ≠ 1}}
    (hne : x ≠ y) (hO : openTwinRel (Group.powerGraph G) x.1 y.1) :
    ¬ (properPowerGraph G).Reachable x y := by
  intro ⟨w⟩
  have h1 : (Group.powerGraph G).neighborSet x.1 = {1} :=
    (openTwinRel_iff_repaired (Subtype.coe_ne_coe.mpr hne)).mp hO |>.2.2.1
  cases w with
  | nil => exact hne rfl
  | @cons _ z _ hadj _ =>
    exact z.2 (Set.mem_singleton_iff.mp
      (h1 ▸ (SimpleGraph.mem_neighborSet _ _ _).mpr (properPowerGraph_adj.mp hadj)))

variable (G) in
/-- **Lemma**: `P*(G) / O` is tame iff no two distinct elements of `G \ {1}`
are open twins in `Group.powerGraph G`. -/
theorem properOpenTwinQuotient_tame_iff :
    IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properOpenTwinSetoid G)) ↔
      ∀ x y : {g : G // g ≠ 1}, openTwinRel (Group.powerGraph G) x.1 y.1 → x = y := by
  rw [isTame_loopQuotientProj_loopify_iff]
  refine ⟨fun htame x y hO ↦ ?_, fun hinj x y hxy ↦ ?_⟩
  · by_contra hne
    exact not_reachable_properPowerGraph_of_openTwin hne hO
      (htame x y (Quotient.sound (s := properOpenTwinSetoid G) hO))
  · rw [hinj x y (Quotient.exact (s := properOpenTwinSetoid G) hxy)]

variable (G) in
/-- **Remark (Chapter 5, after `\label{piO_tame}`)**: `P*(G) / O` is tame iff its quotient map
is injective. -/
theorem properOpenTwinQuotient_tame_iff_nonempty_iso :
    IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properOpenTwinSetoid G)) ↔
      ∀ x y : {g : G // g ≠ 1},
        Quotient.mk (properOpenTwinSetoid G) x =
          Quotient.mk (properOpenTwinSetoid G) y ↔ x = y := by
  rw [properOpenTwinQuotient_tame_iff]
  exact ⟨fun h x y ↦ ⟨fun heq ↦ h x y (Quotient.exact heq), fun heq ↦ congrArg _ heq⟩,
    fun h x y hO ↦ (h x y).mp (Quotient.sound hO)⟩

variable (G) in
/-- **Corollary (Chapter 5, twin quotient)**: `P*(G) / T` is tame iff every twin pair in
`G \ {1}` is a closed-twin pair (`N`-equivalent). -/
theorem properTwinQuotient_tame_iff :
    IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properTwinSetoid G)) ↔
      ∀ x y : {g : G // g ≠ 1}, twinRel (Group.powerGraph G) x.1 y.1 → nRel G x.1 y.1 := by
  rw [isTame_loopQuotientProj_loopify_iff]
  refine ⟨fun htame x y hT ↦ ?_, fun hTN x y hxy ↦ ?_⟩
  · rcases hT with hN | hO
    · exact hN
    · by_cases hxy_eq : x = y
      · rw [hxy_eq]; exact nRel_refl y.1
      · exact (not_reachable_properPowerGraph_of_openTwin hxy_eq hO
          (htame x y (Quotient.sound (s := properTwinSetoid G) (Or.inr hO)))).elim
  · have hN := (properNQuotient_tame_pseudoCovering G).1 x y (Quotient.sound
      (s := properNSetoid G) (hTN x y (Quotient.exact (s := properTwinSetoid G) hxy)))
    simpa using hN

variable (G) in
/-- **Remark (Chapter 5 end)**: `P*(G) / T` is tame iff `properTwinSetoid G = properNSetoid G`. -/
theorem properTwinQuotient_tame_iff_setoid_eq :
    IsTame (loopQuotientProj (loopify (properPowerGraph G)) (properTwinSetoid G)) ↔
      properTwinSetoid G = properNSetoid G := by
  rw [properTwinQuotient_tame_iff]
  exact ⟨fun h ↦ Setoid.ext fun x y ↦ ⟨fun hT ↦ h x y hT, fun hN ↦ Or.inl hN⟩,
    fun h x y hT ↦ (Setoid.ext_iff.mp h x y).mp hT⟩

end ProperPowerGraphQuotients

/-! ### 6. Worked Examples in `S_4 = Equiv.Perm (Fin 4)` (Lines 3779–3781, 3854–3857) -/

section S4QuotientExamples

private lemma s4_pow_eq_one_cases :
    ∀ σ : Equiv.Perm (Fin 4), σ ^ 1 = 1 ∨ σ ^ 2 = 1 ∨ σ ^ 3 = 1 ∨ σ ^ 4 = 1 := by
  decide

private lemma s4_orderOf_cases (σ : Equiv.Perm (Fin 4)) :
    orderOf σ = 1 ∨ orderOf σ = 2 ∨ orderOf σ = 3 ∨ orderOf σ = 4 := by
  rcases s4_pow_eq_one_cases σ with h1 | h2 | h3 | h4
  · rw [pow_one] at h1; exact Or.inl (orderOf_eq_one_iff.mpr h1)
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h2
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases orderOf σ <;> simp
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h3
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases orderOf σ <;> simp at hd ⊢
  · have hd := orderOf_dvd_iff_pow_eq_one.mpr h4
    have hle := Nat.le_of_dvd (by decide) hd; have hpos := orderOf_pos σ
    interval_cases h : orderOf σ
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · simp at hd
    · exact Or.inr (Or.inr (Or.inr rfl))

private lemma s4_mem_zpowers_iff (σ τ : Equiv.Perm (Fin 4)) :
    τ ∈ Subgroup.zpowers σ ↔ τ = 1 ∨ τ = σ ∨ τ = σ ^ 2 ∨ τ = σ ^ 3 := by
  refine ⟨fun hτ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hτ
    have hord_pos : 0 < orderOf σ := orderOf_pos σ
    have hord_le : orderOf σ ≤ 4 := by
      rcases s4_orderOf_cases σ with h | h | h | h <;> omega
    have h0 : 0 ≤ k % (orderOf σ : ℤ) := Int.emod_nonneg k (by omega)
    have hlt : k % (orderOf σ : ℤ) < orderOf σ := Int.emod_lt_of_pos k (by omega)
    set r : ℕ := (k % (orderOf σ : ℤ)).toNat
    have hr_lt : r < 4 := by omega
    have hpow : σ ^ r = τ := by
      have hk' : σ ^ k = τ := hk
      rw [← hk', ← zpow_mod_orderOf, ← zpow_natCast, Int.toNat_of_nonneg h0]
    interval_cases r
    · exact Or.inl (by simpa using hpow.symm)
    · exact Or.inr (Or.inl (by simpa using hpow.symm))
    · exact Or.inr (Or.inr (Or.inl hpow.symm))
    · exact Or.inr (Or.inr (Or.inr hpow.symm))
  · rcases h with rfl | h | rfl | rfl
    · exact one_mem _
    · rw [h]; exact Subgroup.mem_zpowers σ
    · exact Subgroup.npow_mem_zpowers σ 2
    · exact Subgroup.npow_mem_zpowers σ 3

/-- Every transposition `τ` (`τ.cycleType = {2}`) in `S_4 = Equiv.Perm (Fin 4)` has open
neighborhood `{1}` in `Group.powerGraph (Equiv.Perm (Fin 4))` (via sign parity: `τ.sign = -1`
whereas `(z ^ 2).sign = 1`), and all transpositions form a single `openTwinRel` class. -/
theorem s4_transposition_neighborSet_eq_one {τ : Equiv.Perm (Fin 4)} (hτ : τ.cycleType = {2}) :
    (Group.powerGraph (Equiv.Perm (Fin 4))).neighborSet τ = {1} := by
  have hswap : τ.IsSwap := Equiv.Perm.isSwap_iff_cycleType.mpr hτ
  have hsq : τ ^ 2 = 1 := by
    obtain ⟨a, b, _, rfl⟩ := hswap
    rw [sq, Equiv.swap_mul_self]
  have hne1 : τ ≠ 1 := by
    obtain ⟨a, b, hab, rfl⟩ := hswap
    intro h
    have ha := congrArg (fun f : Equiv.Perm (Fin 4) ↦ f a) h
    simp only [Equiv.swap_apply_left, Equiv.Perm.one_apply] at ha
    exact hab ha.symm
  have hsign : Equiv.Perm.sign τ = -1 := by
    obtain ⟨a, b, hab, rfl⟩ := hswap
    exact Equiv.Perm.sign_swap hab
  ext z
  simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
  refine ⟨fun hadj ↦ ?_, fun hz ↦ hz ▸ Group.powerGraph_adj_one_right.mpr hne1⟩
  by_contra hz1
  rcases hadj.2 with hτ_in | hz_in
  · rcases (s4_mem_zpowers_iff z τ).mp hτ_in with rfl | h1 | h2 | h3
    · exact hne1 rfl
    · exact hadj.1 h1
    · have hsign2 : Equiv.Perm.sign (z ^ 2) = 1 := by
        rw [sq, Equiv.Perm.sign_mul, Int.units_mul_self]
      have h2sign := congrArg Equiv.Perm.sign h2
      rw [hsign, hsign2] at h2sign
      cases h2sign
    · rcases s4_pow_eq_one_cases z with hz1' | hz2' | hz3' | hz4'
      · rw [pow_one] at hz1'; exact hz1 hz1'
      · have : z ^ 3 = z := by rw [pow_succ, hz2', one_mul]
        exact hadj.1 (h3.trans this)
      · rw [hz3'] at h3; exact hne1 h3
      · have hz6 : z ^ 6 = 1 := by
          rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, ← h3, hsq]
        have hz2 : z ^ 2 = 1 := by
          rw [show (6 : ℕ) = 4 + 2 from rfl, pow_add, hz4', one_mul] at hz6
          exact hz6
        have : z ^ 3 = z := by rw [pow_succ, hz2, one_mul]
        exact hadj.1 (h3.trans this)
  · rcases (s4_mem_zpowers_iff τ z).mp hz_in with rfl | rfl | h2 | h3
    · exact hz1 rfl
    · exact hadj.1 rfl
    · exact hz1 (h2.trans hsq)
    · have : τ ^ 3 = τ := by rw [pow_succ, hsq, one_mul]
      exact hadj.1 (by rw [h3, this])

private lemma s4_involution_swap_or_square :
    ∀ σ : Equiv.Perm (Fin 4), σ ≠ 1 → σ ^ 2 = 1 →
      (∃ a b : Fin 4, a ≠ b ∧ σ = Equiv.swap a b) ∨
        ∃ ρ : Equiv.Perm (Fin 4), ρ ≠ σ ∧ ρ ^ 2 = σ := by
  decide

/-- In `S_4 = Equiv.Perm (Fin 4)`, distinct elements are open twins in `Group.powerGraph` iff
both are transpositions (`cycleType = {2}`), so all `6` transpositions form a single `O`-class
disjoint from all non-transpositions. -/
theorem s4_transposition_openTwin_class (σ τ : Equiv.Perm (Fin 4)) :
    openTwinRel (Group.powerGraph (Equiv.Perm (Fin 4))) σ τ ↔
      σ = τ ∨ (σ.cycleType = {2} ∧ τ.cycleType = {2}) := by
  refine ⟨fun hO ↦ ?_, fun h ↦ ?_⟩
  · by_cases heq : σ = τ
    · exact Or.inl heq
    · obtain ⟨hσ2, hτ2, hσN, hτN⟩ := (openTwinRel_iff_repaired heq).mp hO
      have isSwap_of_n1 : ∀ x : Equiv.Perm (Fin 4), orderOf x = 2 →
          (Group.powerGraph (Equiv.Perm (Fin 4))).neighborSet x = {1} →
          x.cycleType = {2} := by
        intro x hx2 hxN
        have hx1 : x ≠ 1 := fun h ↦ by rw [h, orderOf_one] at hx2; omega
        have hxsq : x ^ 2 = 1 := hx2 ▸ pow_orderOf_eq_one x
        rcases s4_involution_swap_or_square x hx1 hxsq with ⟨a, b, hab, rfl⟩ | ⟨ρ, hρx, hρ2⟩
        · exact Equiv.Perm.isSwap_iff_cycleType.mp ⟨a, b, hab, rfl⟩
        · exfalso
          have hadj : (Group.powerGraph (Equiv.Perm (Fin 4))).Adj x ρ :=
            ⟨hρx.symm, Or.inl (hρ2 ▸ Subgroup.npow_mem_zpowers ρ 2)⟩
          have hρ1 : ρ = 1 := Set.mem_singleton_iff.mp (hxN ▸ hadj)
          rw [hρ1, one_pow] at hρ2
          exact hx1 hρ2.symm
      exact Or.inr ⟨isSwap_of_n1 σ hσ2 hσN, isSwap_of_n1 τ hτ2 hτN⟩
  · rcases h with rfl | ⟨hσ, hτ⟩
    · rfl
    · rw [openTwinRel, s4_transposition_neighborSet_eq_one hσ,
        s4_transposition_neighborSet_eq_one hτ]

private def s4PowB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide (τ = 1 ∨ τ = σ ∨ τ = σ ^ 2 ∨ τ = σ ^ 3)

private def s4DiamondB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  s4PowB σ τ && s4PowB τ σ

private def s4AdjB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide (σ ≠ τ) && (s4PowB σ τ || s4PowB τ σ)

private def s4ClosedB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide (σ = τ) || s4AdjB σ τ

private def s4NRelB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∀ z : Equiv.Perm (Fin 4), s4ClosedB σ z = s4ClosedB τ z)

private def s4IsSwapB (σ : Equiv.Perm (Fin 4)) : Bool :=
  decide (∃ a b : Fin 4, a ≠ b ∧ σ = Equiv.swap a b)

private def s4OpenB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  decide (σ = τ) || (s4IsSwapB σ && s4IsSwapB τ)

private def s4TwinB (σ τ : Equiv.Perm (Fin 4)) : Bool :=
  s4NRelB σ τ || s4OpenB σ τ

private lemma s4_diamondRel_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    diamondRel (Equiv.Perm (Fin 4)) σ τ ↔ s4DiamondB σ τ = true := by
  rw [diamondRel_iff_zpowers_eq, le_antisymm_iff, Subgroup.zpowers_le, Subgroup.zpowers_le,
    s4_mem_zpowers_iff, s4_mem_zpowers_iff]
  simp [s4DiamondB, s4PowB, and_comm]

private lemma s4_adj_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    (Group.powerGraph (Equiv.Perm (Fin 4))).Adj σ τ ↔ s4AdjB σ τ = true := by
  simp only [Group.powerGraph_adj, s4_mem_zpowers_iff, s4AdjB, s4PowB, Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  tauto

private lemma s4_closed_iff_b (σ z : Equiv.Perm (Fin 4)) :
    z ∈ (Group.powerGraph (Equiv.Perm (Fin 4))).closedNeighborSet σ ↔ s4ClosedB σ z = true := by
  rw [SimpleGraph.mem_closedNeighborSet, s4_adj_iff_b, s4ClosedB, Bool.or_eq_true,
    decide_eq_true_eq, eq_comm]

private lemma s4_nRel_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    nRel (Equiv.Perm (Fin 4)) σ τ ↔ s4NRelB σ τ = true := by
  rw [nRel_def, Set.ext_iff]
  simp only [s4_closed_iff_b, s4NRelB, decide_eq_true_eq]
  exact ⟨fun h z ↦ Bool.eq_iff_iff.mpr (h z), fun h z ↦ by rw [h z]⟩

private lemma s4_openTwinRel_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    openTwinRel (Group.powerGraph (Equiv.Perm (Fin 4))) σ τ ↔ s4OpenB σ τ = true := by
  rw [s4_transposition_openTwin_class, ← Equiv.Perm.isSwap_iff_cycleType,
    ← Equiv.Perm.isSwap_iff_cycleType]
  simp only [Equiv.Perm.IsSwap, s4OpenB, s4IsSwapB, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq]

private lemma s4_twinRel_iff_b (σ τ : Equiv.Perm (Fin 4)) :
    twinRel (Group.powerGraph (Equiv.Perm (Fin 4))) σ τ ↔ s4TwinB σ τ = true := by
  rw [twinRel_iff, closedTwinRel_powerGraph_eq_nRel, s4_nRel_iff_b, s4_openTwinRel_iff_b,
    s4TwinB, Bool.or_eq_true]

private lemma s4_adj_implies_one_or_twin :
    ∀ σ τ : Equiv.Perm (Fin 4),
      s4AdjB σ τ = true → σ = 1 ∨ τ = 1 ∨ s4TwinB σ τ = true := by
  decide

private def s4DiamondReps : List (Equiv.Perm (Fin 4)) :=
  [1,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
    Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2,
    ([0, 1, 2] : List (Fin 4)).formPerm, ([0, 1, 3] : List (Fin 4)).formPerm,
    ([0, 2, 3] : List (Fin 4)).formPerm, ([1, 2, 3] : List (Fin 4)).formPerm,
    ([0, 1, 2, 3] : List (Fin 4)).formPerm, ([0, 1, 3, 2] : List (Fin 4)).formPerm,
    ([0, 2, 1, 3] : List (Fin 4)).formPerm]

private def s4NReps : List (Equiv.Perm (Fin 4)) :=
  [1,
    Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
    Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3,
    ([0, 1, 2] : List (Fin 4)).formPerm, ([0, 1, 3] : List (Fin 4)).formPerm,
    ([0, 2, 3] : List (Fin 4)).formPerm, ([1, 2, 3] : List (Fin 4)).formPerm,
    ([0, 1, 2, 3] : List (Fin 4)).formPerm, ([0, 1, 3, 2] : List (Fin 4)).formPerm,
    ([0, 2, 1, 3] : List (Fin 4)).formPerm]

private def s4OpenReps : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 1,
    Equiv.swap 0 1 * Equiv.swap 2 3,
    Equiv.swap 0 2 * Equiv.swap 1 3,
    Equiv.swap 0 3 * Equiv.swap 1 2,
    ([0, 1, 2] : List (Fin 4)).formPerm, ([0, 2, 1] : List (Fin 4)).formPerm,
    ([0, 1, 3] : List (Fin 4)).formPerm, ([0, 3, 1] : List (Fin 4)).formPerm,
    ([0, 2, 3] : List (Fin 4)).formPerm, ([0, 3, 2] : List (Fin 4)).formPerm,
    ([1, 2, 3] : List (Fin 4)).formPerm, ([1, 3, 2] : List (Fin 4)).formPerm,
    ([0, 1, 2, 3] : List (Fin 4)).formPerm, ([0, 3, 2, 1] : List (Fin 4)).formPerm,
    ([0, 1, 3, 2] : List (Fin 4)).formPerm, ([0, 2, 3, 1] : List (Fin 4)).formPerm,
    ([0, 2, 1, 3] : List (Fin 4)).formPerm, ([0, 3, 1, 2] : List (Fin 4)).formPerm]

private def s4TwinReps : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 1,
    ([0, 1, 2] : List (Fin 4)).formPerm, ([0, 1, 3] : List (Fin 4)).formPerm,
    ([0, 2, 3] : List (Fin 4)).formPerm, ([1, 2, 3] : List (Fin 4)).formPerm,
    ([0, 1, 2, 3] : List (Fin 4)).formPerm, ([0, 1, 3, 2] : List (Fin 4)).formPerm,
    ([0, 2, 1, 3] : List (Fin 4)).formPerm]

private lemma s4DiamondReps_len : s4DiamondReps.length = 17 := rfl
private lemma s4NReps_len : s4NReps.length = 14 := rfl
private lemma s4OpenReps_len : s4OpenReps.length = 19 := rfl
private lemma s4TwinReps_len : s4TwinReps.length = 9 := rfl

private lemma s4DiamondReps_pair_ne :
    ∀ i j : Fin 17, i ≠ j →
      s4DiamondB (s4DiamondReps.get (i.cast s4DiamondReps_len.symm))
        (s4DiamondReps.get (j.cast s4DiamondReps_len.symm)) = false := by
  decide

private lemma s4DiamondReps_cover :
    ∀ σ : Equiv.Perm (Fin 4),
      ∃ i : Fin 17, s4DiamondB σ
        (s4DiamondReps.get (i.cast s4DiamondReps_len.symm)) = true := by
  decide

private lemma s4NReps_pair_ne :
    ∀ i j : Fin 14, i ≠ j →
      s4NRelB (s4NReps.get (i.cast s4NReps_len.symm))
        (s4NReps.get (j.cast s4NReps_len.symm)) = false := by
  decide

private lemma s4NReps_cover :
    ∀ σ : Equiv.Perm (Fin 4),
      ∃ i : Fin 14, s4NRelB σ
        (s4NReps.get (i.cast s4NReps_len.symm)) = true := by
  decide

private lemma s4OpenReps_pair_ne :
    ∀ i j : Fin 19, i ≠ j →
      s4OpenB (s4OpenReps.get (i.cast s4OpenReps_len.symm))
        (s4OpenReps.get (j.cast s4OpenReps_len.symm)) = false := by
  decide

private lemma s4OpenReps_cover :
    ∀ σ : Equiv.Perm (Fin 4),
      ∃ i : Fin 19, s4OpenB σ
        (s4OpenReps.get (i.cast s4OpenReps_len.symm)) = true := by
  decide

private lemma s4TwinReps_pair_ne :
    ∀ i j : Fin 9, i ≠ j →
      s4TwinB (s4TwinReps.get (i.cast s4TwinReps_len.symm))
        (s4TwinReps.get (j.cast s4TwinReps_len.symm)) = false := by
  decide

private lemma s4TwinReps_cover :
    ∀ σ : Equiv.Perm (Fin 4),
      ∃ i : Fin 9, s4TwinB σ
        (s4TwinReps.get (i.cast s4TwinReps_len.symm)) = true := by
  decide

private lemma quotient_card_of_reps {V : Type*} (s : Setoid V) {n : ℕ}
    (reps : List V) (hlen : reps.length = n)
    (bRel : V → V → Bool) (hb : ∀ x y : V, s.r x y ↔ bRel x y = true)
    (hpair : ∀ i j : Fin n, i ≠ j →
      bRel (reps.get (i.cast hlen.symm)) (reps.get (j.cast hlen.symm)) = false)
    (hcov : ∀ x : V, ∃ i : Fin n, bRel x (reps.get (i.cast hlen.symm)) = true) :
    Nat.card (Quotient s) = n := by
  let f : Fin n → Quotient s := fun k ↦ Quotient.mk s (reps.get (k.cast hlen.symm))
  have hbij : Function.Bijective f := by
    refine ⟨fun a b hab ↦ ?_, fun c ↦ ?_⟩
    · by_contra hne
      have hfalse := (hb _ _).mp (Quotient.exact hab)
      rw [hpair a b hne] at hfalse
      cases hfalse
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      obtain ⟨k, hk⟩ := hcov x
      exact ⟨k, Quotient.sound (Setoid.symm ((hb _ _).mpr hk))⟩
  rw [← Nat.card_fin n]
  exact (Nat.card_congr (Equiv.ofBijective f hbij)).symm

/-- **Chapter 5 Example (`S_4 = Equiv.Perm (Fin 4)`, lines 3779–3781, 3854–3857)**:
- `|P(S_4) / ◇| = 17`;
- `|P(S_4) / N| = 14`;
- `|P(S_4) / O| = 19`;
- `|P(S_4) / T| = 9` (the star graph `K_{1,8}`), and `3`-step iterated twin reduction collapses
  `9 → 2 → 1`. -/
theorem s4_quotients_example :
    let G := Equiv.Perm (Fin 4)
    let Γ₀ := Group.powerGraph G
    let Γ₁ := Γ₀.quotientGraph (twinSetoid Γ₀)
    let Γ₂ := Γ₁.quotientGraph (twinSetoid Γ₁)
    Nat.card (Quotient (diamondSetoid G)) = 17 ∧
      Nat.card (Quotient (nSetoid G)) = 14 ∧
      Nat.card (Quotient (openTwinSetoid Γ₀)) = 19 ∧
      Nat.card (Quotient (twinSetoid Γ₀)) = 9 ∧
      Nat.card (Quotient (twinSetoid Γ₁)) = 2 ∧
      Nat.card (Quotient (twinSetoid Γ₂)) = 1 := by
  intro G Γ₀ Γ₁ Γ₂
  have h17 : Nat.card (Quotient (diamondSetoid G)) = 17 :=
    quotient_card_of_reps (diamondSetoid G) s4DiamondReps s4DiamondReps_len s4DiamondB
      s4_diamondRel_iff_b s4DiamondReps_pair_ne s4DiamondReps_cover
  have h14 : Nat.card (Quotient (nSetoid G)) = 14 :=
    quotient_card_of_reps (nSetoid G) s4NReps s4NReps_len s4NRelB
      s4_nRel_iff_b s4NReps_pair_ne s4NReps_cover
  have h19 : Nat.card (Quotient (openTwinSetoid Γ₀)) = 19 :=
    quotient_card_of_reps (openTwinSetoid Γ₀) s4OpenReps s4OpenReps_len s4OpenB
      s4_openTwinRel_iff_b s4OpenReps_pair_ne s4OpenReps_cover
  have h9 : Nat.card (Quotient (twinSetoid Γ₀)) = 9 :=
    quotient_card_of_reps (twinSetoid Γ₀) s4TwinReps s4TwinReps_len s4TwinB
      s4_twinRel_iff_b s4TwinReps_pair_ne s4TwinReps_cover
  let c₀ : Quotient (twinSetoid Γ₀) := Quotient.mk (twinSetoid Γ₀) (1 : G)
  let c₁ : Quotient (twinSetoid Γ₀) := Quotient.mk (twinSetoid Γ₀) (Equiv.swap 0 1)
  have hc₀₁ : c₀ ≠ c₁ := fun h ↦ by
    have hfalse := (s4_twinRel_iff_b _ _).mp (Quotient.exact h)
    have : s4TwinB (1 : G) (Equiv.swap 0 1) = false := by decide
    rw [this] at hfalse
    cases hfalse
  have hΓ₁_adj : ∀ u v : Quotient (twinSetoid Γ₀),
      Γ₁.Adj u v ↔ (u = c₀ ∧ v ≠ c₀) ∨ (v = c₀ ∧ u ≠ c₀) := by
    intro u v
    refine ⟨fun huv ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hne, x, y, hxy, rfl, rfl⟩ := SimpleGraph.quotientGraph_adj_iff.mp huv
      rcases s4_adj_implies_one_or_twin x y ((s4_adj_iff_b x y).mp hxy) with rfl | rfl | ht
      · exact Or.inl ⟨rfl, hne.symm⟩
      · exact Or.inr ⟨rfl, hne⟩
      · exfalso; exact hne (Quotient.sound ((s4_twinRel_iff_b x y).mpr ht))
    · rcases h with ⟨rfl, hvc⟩ | ⟨rfl, huc⟩
      · obtain ⟨y, rfl⟩ := Quotient.exists_rep v
        have hy1 : y ≠ 1 := fun hy ↦ hvc (hy ▸ rfl)
        exact SimpleGraph.quotientGraph_adj_iff.mpr
          ⟨hvc.symm, 1, y, Group.powerGraph_adj_one_left.mpr hy1, rfl, rfl⟩
      · obtain ⟨x, rfl⟩ := Quotient.exists_rep u
        have hx1 : x ≠ 1 := fun hx ↦ huc (hx ▸ rfl)
        exact SimpleGraph.quotientGraph_adj_iff.mpr
          ⟨huc, x, 1, Group.powerGraph_adj_one_right.mpr hx1, rfl, rfl⟩
  have hΓ₁_closed_c₀ : Γ₁.closedNeighborSet c₀ = Set.univ := by
    ext v; simp only [SimpleGraph.mem_closedNeighborSet, Set.mem_univ, iff_true]
    by_cases hv : v = c₀
    · exact Or.inl hv
    · exact Or.inr ((hΓ₁_adj c₀ v).mpr (Or.inl ⟨rfl, hv⟩))
  have hΓ₁_open_ne : ∀ {u : Quotient (twinSetoid Γ₀)}, u ≠ c₀ →
      Γ₁.neighborSet u = {c₀} := by
    intro u hu
    ext v; simp only [SimpleGraph.mem_neighborSet, Set.mem_singleton_iff, hΓ₁_adj]
    exact ⟨fun h ↦ h.elim (fun ⟨huc, _⟩ ↦ (hu huc).elim) (fun ⟨hvc, _⟩ ↦ hvc),
      fun hv ↦ Or.inr ⟨hv, hu⟩⟩
  have hc₂ : ∃ c₂ : Quotient (twinSetoid Γ₀), c₂ ≠ c₀ ∧ c₂ ≠ c₁ := by
    classical
    by_contra hno; push Not at hno
    let g : Quotient (twinSetoid Γ₀) → Bool := fun u ↦ decide (u = c₀)
    have hle : Nat.card (Quotient (twinSetoid Γ₀)) ≤ 2 := by
      have hinj : Function.Injective g := fun a b hab ↦ by
        by_cases ha : a = c₀ <;> by_cases hb : b = c₀
        · exact ha.trans hb.symm
        · simp [g, ha, hb] at hab
        · simp [g, ha, hb] at hab
        · exact (hno a ha).trans (hno b hb).symm
      simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective g hinj
    omega
  obtain ⟨c₂, hc₂₀, hc₂₁⟩ := hc₂
  have htwin₁ : ∀ u v : Quotient (twinSetoid Γ₀),
      twinRel Γ₁ u v ↔ (u = c₀ ∧ v = c₀) ∨ (u ≠ c₀ ∧ v ≠ c₀) := by
    have hnot_twin_c₀ : ∀ {v : Quotient (twinSetoid Γ₀)}, v ≠ c₀ → ¬ twinRel Γ₁ c₀ v := by
      classical
      intro v hv hT
      rcases hT with hN | hO
      · let w : Quotient (twinSetoid Γ₀) := if v = c₁ then c₂ else c₁
        have hw0 : w ≠ c₀ := by
          by_cases h : v = c₁
          · simp [w, h, hc₂₀]
          · simp [w, h, hc₀₁.symm]
        have hwv : w ≠ v := by
          by_cases h : v = c₁
          · simp [w, h, hc₂₁]
          · simp [w, h, Ne.symm h]
        have hw_in : w ∈ Γ₁.closedNeighborSet v := by
          rw [← hN, hΓ₁_closed_c₀]; exact Set.mem_univ w
        rcases (SimpleGraph.mem_closedNeighborSet Γ₁ v w).mp hw_in with hwv' | hadj
        · exact hwv hwv'
        · rcases (hΓ₁_adj v w).mp hadj with ⟨hvc, _⟩ | ⟨hwc, _⟩
          · exact hv hvc
          · exact hw0 hwc
      · exact not_adj_of_openTwinRel hO ((hΓ₁_adj c₀ v).mpr (Or.inl ⟨rfl, hv⟩))
    intro u v
    refine ⟨fun hT ↦ ?_, fun h ↦ ?_⟩
    · by_cases hu : u = c₀
      · subst hu; by_cases hv : v = c₀
        · exact Or.inl ⟨rfl, hv⟩
        · exact (hnot_twin_c₀ hv hT).elim
      · by_cases hv : v = c₀
        · subst hv; exact (hnot_twin_c₀ hu ((twinRel_equivalence Γ₁).symm hT)).elim
        · exact Or.inr ⟨hu, hv⟩
    · rcases h with ⟨rfl, rfl⟩ | ⟨hu, hv⟩
      · exact Or.inl rfl
      · exact Or.inr (by rw [openTwinRel, hΓ₁_open_ne hu, hΓ₁_open_ne hv])
  let d₀ : Quotient (twinSetoid Γ₁) := Quotient.mk (twinSetoid Γ₁) c₀
  let d₁ : Quotient (twinSetoid Γ₁) := Quotient.mk (twinSetoid Γ₁) c₁
  have hd₀₁ : d₀ ≠ d₁ := fun h ↦ by
    rcases (htwin₁ c₀ c₁).mp (Quotient.exact h) with ⟨_, h1⟩ | ⟨h0, _⟩
    · exact hc₀₁ h1.symm
    · exact h0 rfl
  let e : Quotient (twinSetoid Γ₁) ≃ Bool :=
    { toFun := fun d ↦ by classical exact if d = d₀ then false else true
      invFun := fun b ↦ if b then d₁ else d₀
      left_inv := fun d ↦ by
        classical
        obtain ⟨u, rfl⟩ := Quotient.exists_rep d
        by_cases hu : u = c₀
        · subst hu; simp [d₀]
        · have hne : Quotient.mk (twinSetoid Γ₁) u ≠ d₀ := fun h ↦ by
            rcases (htwin₁ u c₀).mp (Quotient.exact h) with ⟨h0, _⟩ | ⟨_, h0⟩
            · exact hu h0
            · exact h0 rfl
          have heq : d₁ = Quotient.mk (twinSetoid Γ₁) u :=
            Quotient.sound ((htwin₁ c₁ u).mpr (Or.inr ⟨hc₀₁.symm, hu⟩))
          simp [hne, heq]
      right_inv := fun b ↦ by
        classical
        cases b
        · simp [d₀]
        · simp [hd₀₁.symm] }
  have h2 : Nat.card (Quotient (twinSetoid Γ₁)) = 2 := by
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]; decide
  have hΓ₂_adj : Γ₂.Adj d₀ d₁ := SimpleGraph.quotientGraph_adj_iff.mpr
    ⟨hd₀₁, c₀, c₁, (hΓ₁_adj c₀ c₁).mpr (Or.inl ⟨rfl, hc₀₁.symm⟩), rfl, rfl⟩
  have hΓ₂_cov : ∀ q : Quotient (twinSetoid Γ₁), q = d₀ ∨ q = d₁ := fun q ↦ by
    obtain ⟨u, rfl⟩ := Quotient.exists_rep q
    by_cases hu : u = c₀
    · left; rw [hu]
    · right; exact Quotient.sound ((htwin₁ u c₁).mpr (Or.inr ⟨hu, hc₀₁.symm⟩))
  have hΓ₂_closed : ∀ q : Quotient (twinSetoid Γ₁), Γ₂.closedNeighborSet q = Set.univ := by
    intro q; ext r; simp only [SimpleGraph.mem_closedNeighborSet, Set.mem_univ, iff_true]
    rcases hΓ₂_cov q with rfl | rfl <;> rcases hΓ₂_cov r with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr hΓ₂_adj
    · exact Or.inr hΓ₂_adj.symm
    · exact Or.inl rfl
  have hsub : Subsingleton (Quotient (twinSetoid Γ₂)) := ⟨fun x y ↦ by
    obtain ⟨q₁, rfl⟩ := Quotient.exists_rep x
    obtain ⟨q₂, rfl⟩ := Quotient.exists_rep y
    exact Quotient.sound (Or.inl (by rw [closedTwinRel, hΓ₂_closed, hΓ₂_closed]))⟩
  have hne : Nonempty (Quotient (twinSetoid Γ₂)) := ⟨Quotient.mk (twinSetoid Γ₂) d₀⟩
  exact ⟨h17, h14, h19, h9, h2, Nat.card_unique⟩

end S4QuotientExamples

end Papers.arxiv_2208_13042

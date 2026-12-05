module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elhamdadi, Tushar Gona, Hitakshi
   Lahrani, "Topologies, Posets and Finite Quandles", arXiv:2209.14518,
   https://arxiv.org/abs/2209.14518. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Quandle
public import PaperLib.Algebra.Quandle.Basic
public import PaperLib.Algebra.Quandle.UniversalQuotient
public import Mathlib.Topology.Specialization
public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.Homeomorph.Lemmas
public import PaperLib.Combinatorics.SimpleGraph.TransitiveOrientation
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.Digraph.Basic

import Mathlib.GroupTheory.OrderOfElement

/-!
# Foundations: Right-Distributive Quandles, Topologies, Digraphs, and Posets

This module formalizes Sections 2 and 3 (and Definition 4.3) of Mohamed Elhamdadi, Tushar Gona,
and Hitakshi Lahrani, "Topologies, Posets and Finite Quandles" (`arXiv:2209.14518v1`), under
standard Lean axioms:

1. **Right-distributive quandle convention**: `qMul`, `qMul_self`, `existsUnique_qMul_eq`,
   `qMul_right_distrib`, `qLeftMul`, `qRightMul`, `qRightMul_eq_innerAut`, `qRightMul_bijective`,
   `qRightMul_injective`, `qRightMul_surjective`, `qRightMul_mem_orbit`,
   `orbit_innerAutSubgroup_eq_same`, `mem_orbit_innerAutSubgroup_iff_orbitRel`,
   `orbitRel_innerAutSubgroup_iff`, `qMul_eq_of_shelfHom`.
2. **Topological, right-topological, and left-topological quandles**: `IsTopologicalQuandle`,
   `IsRightTopologicalQuandle`, `IsLeftTopologicalQuandle`, `isTopologicalQuandle_of_discrete`,
   `isHomeomorph_qRightMul_of_finite`, `continuous_of_continuous_left_right_alexandrov`,
   `continuous_qMul_of_right_left_alexandrov`, `isTopologicalQuandle_of_right_left_finite`.
3. **Digraphs, bipartite and complete bipartite digraphs, and connected posets**:
   `digraphOfPartialOrder`, `Digraph.IsIndepSet`, `Digraph.IsBipartiteWith`,
   `Digraph.IsCompleteBipartiteWith`, `Digraph.IsBipartite`, `Digraph.IsCompleteBipartite`,
   `IsConnectedPoset`, `isConnectedPoset_iff_exists_list`.
4. **Alexandroff-$T_0$ / poset correspondence and continuous posets**:
   `discreteTopology_of_finite_t1`, `t0Space_withUpperSet`, `t0Space_upperSet`,
   `isUpperSet_specializationOrder`, `isUpperSet_specializationOrder_of_finite`,
   `specializationOrder_le_iff_nhdsKer_subset`, `mem_nhdsKer_singleton_iff_specializationOrder_le`,
   `mem_compl_nhdsKer_singleton_iff_not_specializationOrder_le`,
   `specializationOrder_upperSet`, `topologicalSpace_eq_iff_specializationOrder_eq`,
   `finiteT0TopologyEquivPartialOrder`, `continuous_iff_monotone_of_alexandrov`,
   `continuous_iff_monotone_of_finite_t0`, `discreteTopology_iff_trivial_specializationOrder`,
   `discreteTopology_iff_no_strict_specializationOrder`, `IsRightContinuousPoset`,
   `IsLeftContinuousPoset`, `monotone_innerAutSubgroup_of_finite`,
   `isRightContinuousPoset_withUpperSet_iff`, `isRightTopologicalQuandle_upperSet_iff`,
   `isRightTopologicalQuandle_iff_isRightContinuousPoset`.
5. **Poset-from-relation builder**:
   `acyclic_reflTransGen_partialOrder`, `acyclic_reflTransGen_partialOrder_lt_iff_transGen`,
   `acyclic_of_rank`, `monotone_of_reflTransGen`, `monotone_of_rel_preserve`,
   `isRightContinuousPoset_acyclic_reflTransGen`.
-/

@[expose] public section

namespace Papers.arxiv_2209_14518

open scoped Quandles

/-! ### 1. Right-Distributive Quandle Convention -/

section QuandleConvention

/-- Right-distributive quandle multiplication `x * y := y ◃ x`. -/
def qMul {Q : Type*} [Shelf Q] (x y : Q) : Q := y ◃ x
/-- Definitional unfolding of `qMul` as `fun x y ↦ y ◃ x`. -/
theorem qMul_def (Q : Type*) [Shelf Q] : (qMul : Q → Q → Q) = fun x y ↦ y ◃ x := rfl
/-- Simplification of `qMul x y` to `y ◃ x`. -/
@[simp, grind =] theorem qMul_eq_act {Q : Type*} [Shelf Q] (x y : Q) : qMul x y = y ◃ x := rfl
/-- Quandle axiom (1): idempotence `qMul x x = x`. -/
theorem qMul_self {Q : Type*} [Quandle Q] (x : Q) : qMul x x = x := Quandle.fix
/-- Quandle axiom (2): unique right division `∃! x, qMul x y = z`. -/
theorem existsUnique_qMul_eq {Q : Type*} [Rack Q] (y z : Q) : ∃! x : Q, qMul x y = z :=
  ⟨y ◃⁻¹ z, Rack.act_invAct_eq y z,
    fun _ hx ↦ (Rack.left_cancel y).mp (hx.trans (Rack.act_invAct_eq y z).symm)⟩
/-- Quandle axiom (3): right self-distributivity `(x * y) * z = (x * z) * (y * z)`. -/
theorem qMul_right_distrib {Q : Type*} [Shelf Q] (x y z : Q) :
    qMul (qMul x y) z = qMul (qMul x z) (qMul y z) := Shelf.self_distrib

/-- Left multiplication map `L_y(x) = qMul y x = x ◃ y`. -/
def qLeftMul {Q : Type*} [Shelf Q] (y x : Q) : Q := qMul y x
/-- Definitional unfolding of `qLeftMul y`. -/
theorem qLeftMul_def {Q : Type*} [Shelf Q] (y : Q) : qLeftMul y = fun x ↦ qMul y x := rfl
/-- Evaluation of `qLeftMul y x` as `x ◃ y`. -/
@[simp, grind =] theorem qLeftMul_apply {Q : Type*} [Shelf Q] (y x : Q) :
    qLeftMul y x = x ◃ y := rfl

/-- Right multiplication map `R_y(x) = qMul x y = y ◃ x`. -/
def qRightMul {Q : Type*} [Shelf Q] (y x : Q) : Q := qMul x y
/-- Definitional unfolding of `qRightMul y`. -/
theorem qRightMul_def {Q : Type*} [Shelf Q] (y : Q) : qRightMul y = fun x ↦ qMul x y := rfl
/-- Evaluation of `qRightMul y x` as `y ◃ x`. -/
@[simp, grind =] theorem qRightMul_apply {Q : Type*} [Shelf Q] (y x : Q) :
    qRightMul y x = y ◃ x := rfl
/-- On a rack, `qRightMul y` agrees with `Rack.innerAut y`. -/
theorem qRightMul_eq_innerAut {Q : Type*} [Rack Q] (y : Q) :
    qRightMul y = ⇑(Rack.innerAut y) := rfl
/-- Every right multiplication `qRightMul y` on a rack is bijective. -/
theorem qRightMul_bijective {Q : Type*} [Rack Q] (y : Q) : Function.Bijective (qRightMul y) :=
  (Rack.innerAut y).bijective
/-- Every right multiplication `qRightMul y` on a rack is injective. -/
theorem qRightMul_injective {Q : Type*} [Rack Q] (y : Q) : Function.Injective (qRightMul y) :=
  (Rack.innerAut y).injective
/-- Every right multiplication `qRightMul y` on a rack is surjective. -/
theorem qRightMul_surjective {Q : Type*} [Rack Q] (y : Q) : Function.Surjective (qRightMul y) :=
  (Rack.innerAut y).surjective
/-- Cancellation law for right multiplication `qRightMul y`. -/
theorem qRightMul_inj {Q : Type*} [Rack Q] (y : Q) {x₁ x₂ : Q} :
    qRightMul y x₁ = qRightMul y x₂ ↔ x₁ = x₂ := Rack.left_cancel y

/-- Every right translate `qRightMul y x` lies in the `Inn(Q)`-orbit of `x`. -/
theorem qRightMul_mem_orbit {Q : Type*} [Rack Q] (y x : Q) :
    qRightMul y x ∈ MulAction.orbit (Rack.innerAutSubgroup Q) x :=
  ⟨⟨Rack.innerAut y, Rack.innerAut_mem_innerAutSubgroup y⟩, rfl⟩
/-- Elements in the same `Inn(Q)`-orbit have equal orbits. -/
theorem orbit_innerAutSubgroup_eq_same {Q : Type*} [Rack Q] {x y : Q}
    (h : y ∈ MulAction.orbit (Rack.innerAutSubgroup Q) x) :
    MulAction.orbit (Rack.innerAutSubgroup Q) y = MulAction.orbit (Rack.innerAutSubgroup Q) x :=
  MulAction.orbit_eq_iff.mpr h
/-- Membership in `MulAction.orbit (Rack.innerAutSubgroup Q) y` via `MulAction.orbitRel`. -/
theorem mem_orbit_innerAutSubgroup_iff_orbitRel {Q : Type*} [Rack Q] {x y : Q} :
    x ∈ MulAction.orbit (Rack.innerAutSubgroup Q) y ↔
      MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y := MulAction.orbitRel_apply.symm
/-- Explicit characterization of `MulAction.orbitRel (Rack.innerAutSubgroup Q) Q`. -/
theorem orbitRel_innerAutSubgroup_iff {Q : Type*} [Rack Q] {x y : Q} :
    MulAction.orbitRel (Rack.innerAutSubgroup Q) Q x y ↔
      ∃ g : Rack.innerAutSubgroup Q, g • y = x := by
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
/-- In a connected rack, every `Inn(Q)`-orbit is `Set.univ`. -/
theorem orbit_innerAutSubgroup_eq_univ_of_isConnected {Q : Type*} [Rack Q]
    (h : Rack.IsConnected Q) (x : Q) :
    MulAction.orbit (Rack.innerAutSubgroup Q) x = Set.univ := by
  rw [Rack.isConnected_iff] at h
  exact Set.eq_univ_of_forall fun y ↦ MulAction.mem_orbit_iff.mpr (h.2 x y)
/-- Any `ShelfHom` preserves the right-distributive multiplication `qMul`. -/
theorem qMul_eq_of_shelfHom {Q₁ Q₂ : Type*} [Shelf Q₁] [Shelf Q₂]
    (f : Q₁ →◃ Q₂) (x y : Q₁) : f (qMul x y) = qMul (f x) (f y) := f.map_act

end QuandleConvention

/-! ### 2. Topological, Right-Topological, and Left-Topological Quandles -/

section TopologicalQuandles

/-- A *topological quandle* (Definition 2.1): `qMul` is jointly continuous and every right
multiplication `qRightMul y` is a homeomorphism. -/
class IsTopologicalQuandle (Q : Type*) [Quandle Q] [TopologicalSpace Q] : Prop where
  /-- Joint continuity of `(x, y) ↦ qMul x y`. -/
  continuous_qMul : Continuous (fun p : Q × Q ↦ qMul p.1 p.2)
  /-- Every right multiplication `qRightMul y` is a homeomorphism. -/
  isHomeomorph_qRightMul : ∀ y : Q, IsHomeomorph (qRightMul y)

/-- A *right-topological quandle* (Definition 4.3): every `qRightMul y` is continuous. -/
class IsRightTopologicalQuandle (Q : Type*) [Shelf Q] [TopologicalSpace Q] : Prop where
  /-- Continuity of every right multiplication `qRightMul y`. -/
  continuous_qRightMul : ∀ y : Q, Continuous (qRightMul y)

/-- A *left-topological quandle* (Definition 4.3): every `qLeftMul y` is continuous. -/
class IsLeftTopologicalQuandle (Q : Type*) [Shelf Q] [TopologicalSpace Q] : Prop where
  /-- Continuity of every left multiplication `qLeftMul y`. -/
  continuous_qLeftMul : ∀ y : Q, Continuous (qLeftMul y)

/-- Characterization of `IsTopologicalQuandle Q`. -/
@[grind =] theorem isTopologicalQuandle_iff (Q : Type*) [Quandle Q] [TopologicalSpace Q] :
    IsTopologicalQuandle Q ↔
      Continuous (fun p : Q × Q ↦ qMul p.1 p.2) ∧ ∀ y : Q, IsHomeomorph (qRightMul y) :=
  ⟨fun h ↦ ⟨h.1, h.2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩
/-- Characterization of `IsRightTopologicalQuandle Q`. -/
@[grind =] theorem isRightTopologicalQuandle_iff (Q : Type*) [Shelf Q] [TopologicalSpace Q] :
    IsRightTopologicalQuandle Q ↔ ∀ y : Q, Continuous (qRightMul y) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
/-- Characterization of `IsLeftTopologicalQuandle Q`. -/
@[grind =] theorem isLeftTopologicalQuandle_iff (Q : Type*) [Shelf Q] [TopologicalSpace Q] :
    IsLeftTopologicalQuandle Q ↔ ∀ y : Q, Continuous (qLeftMul y) :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩

/-- Every topological quandle is a right-topological quandle. -/
scoped instance IsTopologicalQuandle.toIsRightTopologicalQuandle
    {Q : Type*} [Quandle Q] [TopologicalSpace Q] [h : IsTopologicalQuandle Q] :
    IsRightTopologicalQuandle Q where
  continuous_qRightMul y := (h.isHomeomorph_qRightMul y).continuous
/-- Every topological quandle is a left-topological quandle. -/
scoped instance IsTopologicalQuandle.toIsLeftTopologicalQuandle
    {Q : Type*} [Quandle Q] [TopologicalSpace Q] [h : IsTopologicalQuandle Q] :
    IsLeftTopologicalQuandle Q where
  continuous_qLeftMul y := h.continuous_qMul.comp ((continuous_const (y := y)).prodMk continuous_id)

/-- Every quandle endowed with the discrete topology is a topological quandle. -/
theorem isTopologicalQuandle_of_discrete (Q : Type*) [Quandle Q] [TopologicalSpace Q]
    [DiscreteTopology Q] : IsTopologicalQuandle Q where
  continuous_qMul := continuous_of_discreteTopology
  isHomeomorph_qRightMul y := (Rack.innerAut y).toEquiv.isHomeomorph_of_discrete

/-- On a finite right-topological rack or quandle, every `qRightMul y` is a homeomorphism. -/
theorem isHomeomorph_qRightMul_of_finite {Q : Type*} [Rack Q] [Finite Q] [TopologicalSpace Q]
    [IsRightTopologicalQuandle Q] (y : Q) : IsHomeomorph (qRightMul y) := by
  let e : Equiv.Perm Q := (Rack.innerAut y).toEquiv
  have hcont : Continuous (e : Q → Q) := IsRightTopologicalQuandle.continuous_qRightMul y
  have hpow : ∀ n : ℕ, ⇑(e ^ n) = (⇑e)^[n] := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih => ext x; rw [pow_succ', Equiv.Perm.mul_apply, ih, Function.iterate_succ_apply']
  have hinv : e.symm = e ^ (orderOf e - 1) := by
    change e⁻¹ = e ^ (orderOf e - 1)
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
  exact (Equiv.isHomeomorph_iff e).mpr ⟨hcont, by rw [hinv, hpow]; exact hcont.iterate _⟩

/-- Separately continuous maps on a product of Alexandrov-discrete spaces are continuous. -/
theorem continuous_of_continuous_left_right_alexandrov {X Y Z : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [AlexandrovDiscrete X] [AlexandrovDiscrete Y] {f : X × Y → Z}
    (hl : ∀ y : Y, Continuous fun x ↦ f (x, y))
    (hr : ∀ x : X, Continuous fun y ↦ f (x, y)) : Continuous f := by
  rw [continuous_def]; intro U hU; rw [isOpen_iff_forall_specializes]
  rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ hspec hmem
  obtain ⟨hx, hy⟩ := specializes_prod.mp hspec
  exact ((hx.map (hl y₁)).trans (hy.map (hr x₂))).mem_open hU hmem

/-- On an Alexandrov-discrete shelf with continuous right & left multiplications, `qMul` is
jointly continuous. -/
theorem continuous_qMul_of_right_left_alexandrov {Q : Type*} [Shelf Q] [TopologicalSpace Q]
    [AlexandrovDiscrete Q] [IsRightTopologicalQuandle Q] [IsLeftTopologicalQuandle Q] :
    Continuous (fun p : Q × Q ↦ qMul p.1 p.2) :=
  continuous_of_continuous_left_right_alexandrov
    IsRightTopologicalQuandle.continuous_qRightMul IsLeftTopologicalQuandle.continuous_qLeftMul

/-- Any finite quandle whose left and right multiplications are continuous is topological. -/
theorem isTopologicalQuandle_of_right_left_finite {Q : Type*} [Quandle Q] [Finite Q]
    [TopologicalSpace Q] [IsRightTopologicalQuandle Q] [IsLeftTopologicalQuandle Q] :
    IsTopologicalQuandle Q where
  continuous_qMul := continuous_qMul_of_right_left_alexandrov
  isHomeomorph_qRightMul := isHomeomorph_qRightMul_of_finite

end TopologicalQuandles

/-! ### 3. Digraphs, Bipartite and Complete Bipartite Graphs, and Connected Posets -/

section GraphsAndPosets

/-- The directed graph `(P, <)` associated to a partial order `P`. -/
def digraphOfPartialOrder (P : Type*) [PartialOrder P] : Digraph P := ⟨fun x y ↦ x < y⟩
/-- Definitional unfolding of `digraphOfPartialOrder`. -/
theorem digraphOfPartialOrder_def (P : Type*) [PartialOrder P] :
    digraphOfPartialOrder P = ⟨fun x y ↦ x < y⟩ := rfl
/-- Adjacency in `digraphOfPartialOrder P` is strict order `x < y`. -/
@[simp, grind =] theorem digraphOfPartialOrder_adj {P : Type*} [PartialOrder P] (x y : P) :
    (digraphOfPartialOrder P).Adj x y ↔ x < y := Iff.rfl

namespace Digraph

/-- An *independent set* in a directed graph `D` (Definition 3.3). -/
def IsIndepSet {V : Type*} (D : _root_.Digraph V) (S : Set V) : Prop :=
  S.Pairwise fun x y ↦ ¬ D.Adj x y
/-- Definitional unfolding of `Digraph.IsIndepSet`. -/
theorem isIndepSet_def {V : Type*} (D : _root_.Digraph V) (S : Set V) :
    IsIndepSet D S = S.Pairwise fun x y ↦ ¬ D.Adj x y := rfl
/-- Explicit two-sided non-adjacency characterization of `Digraph.IsIndepSet`. -/
@[grind =] theorem isIndepSet_iff {V : Type*} (D : _root_.Digraph V) (S : Set V) :
    IsIndepSet D S ↔ ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → x ≠ y → ¬ D.Adj x y ∧ ¬ D.Adj y x :=
  ⟨fun h _ _ hx hy hne ↦ ⟨h hx hy hne, h hy hx hne.symm⟩, fun h _ hx _ hy hne ↦ (h hx hy hne).1⟩
/-- For a loopless digraph, `Digraph.IsIndepSet` requires no `x ≠ y` guard. -/
theorem isIndepSet_iff_of_irrefl {V : Type*} {D : _root_.Digraph V}
    (hirr : ∀ x : V, ¬ D.Adj x x) (S : Set V) :
    IsIndepSet D S ↔ ∀ ⦃x y : V⦄, x ∈ S → y ∈ S → ¬ D.Adj x y :=
  ⟨fun h x y hx hy ↦ (eq_or_ne x y).elim (fun e ↦ e ▸ hirr x) (h hx hy),
    fun h _ hx _ hy _ ↦ h hx hy⟩
/-- An independent set in `digraphOfPartialOrder P` agrees with `Order.comparabilityGraph P`. -/
theorem isIndepSet_digraphOfPartialOrder_iff {P : Type*} [PartialOrder P] (S : Set P) :
    IsIndepSet (digraphOfPartialOrder P) S ↔ (Order.comparabilityGraph P).IsIndepSet S := by
  rw [isIndepSet_iff, SimpleGraph.isIndepSet_iff]
  exact ⟨fun h x hx y hy hne hor ↦ hor.elim (h hx hy hne).1 (h hx hy hne).2,
    fun h x y hx hy hne ↦ ⟨fun hxy ↦ h hx hy hne (Or.inl hxy), fun hyx ↦ h hx hy hne (Or.inr hyx)⟩⟩

/-- A directed graph `D` is *bipartite with parts `s` and `t`* (Definition 3.4). -/
def IsBipartiteWith {V : Type*} (D : _root_.Digraph V) (s t : Set V) : Prop :=
  Disjoint s t ∧ s ∪ t = Set.univ ∧ IsIndepSet D s ∧ IsIndepSet D t
/-- Definitional unfolding of `Digraph.IsBipartiteWith`. -/
theorem isBipartiteWith_def {V : Type*} (D : _root_.Digraph V) (s t : Set V) :
    IsBipartiteWith D s t = (Disjoint s t ∧ s ∪ t = Set.univ ∧ IsIndepSet D s ∧ IsIndepSet D t) :=
  rfl
/-- Equivalence unfolding `Digraph.IsBipartiteWith`. -/
@[grind =] theorem isBipartiteWith_iff {V : Type*} (D : _root_.Digraph V) (s t : Set V) :
    IsBipartiteWith D s t ↔ Disjoint s t ∧ s ∪ t = Set.univ ∧ IsIndepSet D s ∧ IsIndepSet D t :=
  Iff.rfl
/-- Symmetry of `Digraph.IsBipartiteWith` in its two parts. -/
theorem IsBipartiteWith.symm {V : Type*} {D : _root_.Digraph V} {s t : Set V}
    (h : IsBipartiteWith D s t) : IsBipartiteWith D t s :=
  ⟨h.1.symm, by rw [Set.union_comm, h.2.1], h.2.2.2, h.2.2.1⟩
/-- Commutativity equivalence for `Digraph.IsBipartiteWith`. -/
theorem isBipartiteWith_comm {V : Type*} {D : _root_.Digraph V} {s t : Set V} :
    IsBipartiteWith D s t ↔ IsBipartiteWith D t s := ⟨IsBipartiteWith.symm, IsBipartiteWith.symm⟩

/-- For a loopless digraph, `Digraph.IsBipartiteWith D s t` holds iff `s, t` partition `Set.univ`
and every arc joins `s` to `t` or `t` to `s`. -/
theorem isBipartiteWith_iff_mem_of_adj_of_loopless {V : Type*} {D : _root_.Digraph V}
    (hirr : ∀ x : V, ¬ D.Adj x x) {s t : Set V} :
    IsBipartiteWith D s t ↔ Disjoint s t ∧ s ∪ t = Set.univ ∧
      ∀ ⦃u v : V⦄, D.Adj u v → (u ∈ s ∧ v ∈ t) ∨ (u ∈ t ∧ v ∈ s) := by
  refine ⟨fun ⟨hd, hun, hs, ht⟩ ↦ ⟨hd, hun, fun u v huv ↦ ?_⟩,
    fun ⟨hd, hun, hadj⟩ ↦ ⟨hd, hun, ?_, ?_⟩⟩
  · rcases hun ▸ Set.mem_univ u with hus | hut <;> rcases hun ▸ Set.mem_univ v with hvs | hvt
    · exact ((isIndepSet_iff_of_irrefl hirr s).mp hs hus hvs huv).elim
    · exact Or.inl ⟨hus, hvt⟩
    · exact Or.inr ⟨hut, hvs⟩
    · exact ((isIndepSet_iff_of_irrefl hirr t).mp ht hut hvt huv).elim
  · exact (isIndepSet_iff_of_irrefl hirr s).mpr fun x y hx hy hxy ↦
      (hadj hxy).elim (fun ⟨_, hyt⟩ ↦ Set.disjoint_left.mp hd hy hyt)
        fun ⟨hxt, _⟩ ↦ Set.disjoint_left.mp hd hx hxt
  · exact (isIndepSet_iff_of_irrefl hirr t).mpr fun x y hx hy hxy ↦
      (hadj hxy).elim (fun ⟨hxs, _⟩ ↦ Set.disjoint_right.mp hd hx hxs)
        fun ⟨_, hys⟩ ↦ Set.disjoint_right.mp hd hy hys

/-- Bridge from `Digraph.IsBipartiteWith (digraphOfPartialOrder P) s t` to
`SimpleGraph.IsBipartiteWith (Order.comparabilityGraph P) s t`. -/
theorem isBipartiteWith_digraphOfPartialOrder_iff {P : Type*} [PartialOrder P] {s t : Set P} :
    IsBipartiteWith (digraphOfPartialOrder P) s t ↔
      s ∪ t = Set.univ ∧ (Order.comparabilityGraph P).IsBipartiteWith s t := by
  rw [isBipartiteWith_iff_mem_of_adj_of_loopless (fun x ↦ lt_irrefl x)]
  refine ⟨fun ⟨hd, hun, hadj⟩ ↦ ⟨hun, hd, fun u v huv ↦ huv.elim (hadj ·) fun hvu ↦
      (hadj hvu).elim (fun ⟨hvt, hus⟩ ↦ Or.inr ⟨hus, hvt⟩) fun ⟨hvs, hut⟩ ↦ Or.inl ⟨hut, hvs⟩⟩,
    fun ⟨hun, hb⟩ ↦ ⟨hb.disjoint, hun, fun u v huv ↦ hb.mem_of_adj (Or.inl huv)⟩⟩

/-- Projecting a bipartition of `digraphOfPartialOrder P` to `Order.comparabilityGraph P`. -/
theorem IsBipartiteWith.toSimpleGraph {P : Type*} [PartialOrder P] {s t : Set P}
    (h : IsBipartiteWith (digraphOfPartialOrder P) s t) :
    (Order.comparabilityGraph P).IsBipartiteWith s t :=
  (isBipartiteWith_digraphOfPartialOrder_iff.mp h).2

/-- A directed graph `D` is *complete bipartite with parts `s` and `t`* (Definition 3.5). -/
def IsCompleteBipartiteWith {V : Type*} (D : _root_.Digraph V) (s t : Set V) : Prop :=
  IsBipartiteWith D s t ∧ ∀ ⦃u v : V⦄, u ∈ s → v ∈ t → D.Adj u v ∨ D.Adj v u
/-- Definitional unfolding of `Digraph.IsCompleteBipartiteWith`. -/
theorem isCompleteBipartiteWith_def {V : Type*} (D : _root_.Digraph V) (s t : Set V) :
    IsCompleteBipartiteWith D s t =
      (IsBipartiteWith D s t ∧ ∀ ⦃u v : V⦄, u ∈ s → v ∈ t → D.Adj u v ∨ D.Adj v u) := rfl
/-- Equivalence unfolding `Digraph.IsCompleteBipartiteWith`. -/
@[grind =] theorem isCompleteBipartiteWith_iff {V : Type*} (D : _root_.Digraph V) (s t : Set V) :
    IsCompleteBipartiteWith D s t ↔
      IsBipartiteWith D s t ∧ ∀ ⦃u v : V⦄, u ∈ s → v ∈ t → D.Adj u v ∨ D.Adj v u := Iff.rfl
/-- Symmetry of `Digraph.IsCompleteBipartiteWith` in its two parts. -/
theorem IsCompleteBipartiteWith.symm {V : Type*} {D : _root_.Digraph V} {s t : Set V}
    (h : IsCompleteBipartiteWith D s t) : IsCompleteBipartiteWith D t s :=
  ⟨h.1.symm, fun _ _ hu hv ↦ (h.2 hv hu).symm⟩
/-- Bridge from `Digraph.IsCompleteBipartiteWith (digraphOfPartialOrder P) s t` to
`Order.comparabilityGraph P`. -/
theorem isCompleteBipartiteWith_digraphOfPartialOrder_iff {P : Type*} [PartialOrder P]
    {s t : Set P} :
    IsCompleteBipartiteWith (digraphOfPartialOrder P) s t ↔
      s ∪ t = Set.univ ∧ (Order.comparabilityGraph P).IsBipartiteWith s t ∧
        ∀ ⦃u v : P⦄, u ∈ s → v ∈ t → (Order.comparabilityGraph P).Adj u v := by
  rw [isCompleteBipartiteWith_iff, isBipartiteWith_digraphOfPartialOrder_iff, and_assoc]; rfl

/-- A directed graph `D` is bipartite (Definition 3.4) if it admits a bipartition `s, t`. -/
def IsBipartite {V : Type*} (D : _root_.Digraph V) : Prop := ∃ s t : Set V, IsBipartiteWith D s t
/-- Definitional unfolding of `Digraph.IsBipartite`. -/
theorem isBipartite_def {V : Type*} (D : _root_.Digraph V) :
    IsBipartite D = ∃ s t : Set V, IsBipartiteWith D s t := rfl
/-- Equivalence unfolding `Digraph.IsBipartite`. -/
@[grind =] theorem isBipartite_iff {V : Type*} (D : _root_.Digraph V) :
    IsBipartite D ↔ ∃ s t : Set V, IsBipartiteWith D s t := Iff.rfl

/-- A directed graph `D` is complete bipartite (Definition 3.5). -/
def IsCompleteBipartite {V : Type*} (D : _root_.Digraph V) : Prop :=
  ∃ s t : Set V, IsCompleteBipartiteWith D s t
/-- Definitional unfolding of `Digraph.IsCompleteBipartite`. -/
theorem isCompleteBipartite_def {V : Type*} (D : _root_.Digraph V) :
    IsCompleteBipartite D = ∃ s t : Set V, IsCompleteBipartiteWith D s t := rfl
/-- Equivalence unfolding `Digraph.IsCompleteBipartite`. -/
@[grind =] theorem isCompleteBipartite_iff {V : Type*} (D : _root_.Digraph V) :
    IsCompleteBipartite D ↔ ∃ s t : Set V, IsCompleteBipartiteWith D s t := Iff.rfl

end Digraph

/-- A poset `(P, ≤)` is *connected* (`\label{ConnPoset}`) if its comparability graph is
preconnected. -/
def IsConnectedPoset (P : Type*) [PartialOrder P] : Prop :=
  (Order.comparabilityGraph P).Preconnected
/-- Definitional unfolding of `IsConnectedPoset`. -/
theorem isConnectedPoset_def (P : Type*) [PartialOrder P] :
    IsConnectedPoset P = (Order.comparabilityGraph P).Preconnected := rfl
/-- Equivalence unfolding `IsConnectedPoset`. -/
@[grind =] theorem isConnectedPoset_iff (P : Type*) [PartialOrder P] :
    IsConnectedPoset P ↔ (Order.comparabilityGraph P).Preconnected := Iff.rfl

/-- Equivalence between `IsConnectedPoset P` and finite comparable-chain sequences
(`\label{ConnPoset}`). -/
theorem isConnectedPoset_iff_exists_list (P : Type*) [PartialOrder P] :
    IsConnectedPoset P ↔ ∀ x y : P, ∃ l : List P,
      l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (fun a b ↦ a < b ∨ b < a) := by
  rw [isConnectedPoset_iff]; refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · obtain ⟨w⟩ := h x y
    exact ⟨w.support, by rw [List.head?_eq_some_head w.support_ne_nil, w.head_support],
      by rw [List.getLast?_eq_some_getLast w.support_ne_nil, w.getLast_support],
      w.isChain_adj_support⟩
  · obtain ⟨l, hx, hy, hchain⟩ := h x y
    have hne : l ≠ [] := fun hnil ↦ by simp [hnil] at hx
    have hx' : l.head hne = x := Option.some.inj ((List.head?_eq_some_head hne).symm.trans hx)
    have hy' : l.getLast hne = y :=
      Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hy)
    rw [← hx', ← hy']; exact ⟨SimpleGraph.Walk.ofSupport l hne hchain⟩

end GraphsAndPosets

/-! ### 4. Alexandroff-$T_0$ / Poset Correspondence and Continuous Posets -/

section AlexandroffPosetCorrespondence

/-- Any finite `T₁` topological space is discrete (Section 3). -/
theorem discreteTopology_of_finite_t1 (X : Type*) [Finite X] [TopologicalSpace X] [T1Space X] :
    DiscreteTopology X :=
  DiscreteTopology.of_finite_of_isClosed_singleton fun _ ↦ isClosed_singleton

/-- The upper-set topology `Topology.WithUpperSet P` on any partial order `P` is `T₀`. -/
theorem t0Space_withUpperSet (P : Type*) [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) where
  t0 x y h := by
    rw [inseparable_iff_specializes_and, Topology.IsUpperSet.specializes_iff_le,
      Topology.IsUpperSet.specializes_iff_le] at h
    exact Topology.WithUpperSet.ofUpperSet.injective
      (le_antisymm (Topology.WithUpperSet.ofUpperSet_le_iff.mpr h.2)
        (Topology.WithUpperSet.ofUpperSet_le_iff.mpr h.1))
/-- Scoped `T0Space` instance for `Topology.WithUpperSet P` on any partial order `P`. -/
scoped instance instT0SpaceWithUpperSet (P : Type*) [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) := t0Space_withUpperSet P
/-- Direct `T0Space` witness for `@Topology.upperSet P _` on any partial order `P`. -/
theorem t0Space_upperSet (P : Type*) [PartialOrder P] : @T0Space P (Topology.upperSet P) :=
  t0Space_withUpperSet P

/-- Every Alexandrov-discrete `T₀` space has the upper-set topology of `specializationOrder X`. -/
theorem isUpperSet_specializationOrder (X : Type*) [TopologicalSpace X]
    [AlexandrovDiscrete X] [T0Space X] :
    @Topology.IsUpperSet X _ (specializationOrder X).toPreorder := by
  let _ : PartialOrder X := specializationOrder X
  refine ⟨TopologicalSpace.ext_iff.mpr fun s ↦ ?_⟩
  change IsOpen s ↔ IsUpperSet s; rw [isOpen_iff_forall_specializes]
  exact ⟨fun h _ _ hab ha ↦ h _ _ hab ha, fun h _ _ hxy hy ↦ h hxy hy⟩
/-- Every finite `T₀` space has the upper-set topology of `specializationOrder X`. -/
theorem isUpperSet_specializationOrder_of_finite (X : Type*) [Finite X] [TopologicalSpace X]
    [T0Space X] : @Topology.IsUpperSet X _ (specializationOrder X).toPreorder :=
  isUpperSet_specializationOrder X

/-- In a `T₀` space, `x ≤ y` in `specializationOrder X` iff `nhdsKer {y} ⊆ nhdsKer {x}`. -/
theorem specializationOrder_le_iff_nhdsKer_subset {X : Type*} [TopologicalSpace X] [T0Space X]
    (x y : X) : (@specializationOrder X _ _).le x y ↔ nhdsKer {y} ⊆ nhdsKer {x} :=
  specializes_iff_nhdsKer_subset
/-- In a `T₀` space, `nhdsKer {x} = {w | x ≤ w}` under `specializationOrder X`. -/
theorem mem_nhdsKer_singleton_iff_specializationOrder_le {X : Type*} [TopologicalSpace X]
    [T0Space X] (x y : X) : y ∈ nhdsKer {x} ↔ (@specializationOrder X _ _).le x y :=
  mem_nhdsKer_singleton
/-- In a `T₀` space, `C_x = (nhdsKer {x})ᶜ = {v | ¬ x ≤ v}` under `specializationOrder X`. -/
theorem mem_compl_nhdsKer_singleton_iff_not_specializationOrder_le {X : Type*} [TopologicalSpace X]
    [T0Space X] (x v : X) : v ∈ (nhdsKer {x})ᶜ ↔ ¬ (@specializationOrder X _ _).le x v := by
  rw [Set.mem_compl_iff, mem_nhdsKer_singleton_iff_specializationOrder_le]
/-- In a `T₀` space, `x ≤ y` in `specializationOrder X` iff `(nhdsKer {x})ᶜ ⊆ (nhdsKer {y})ᶜ`. -/
theorem specializationOrder_le_iff_compl_nhdsKer_subset {X : Type*} [TopologicalSpace X] [T0Space X]
    (x y : X) : (@specializationOrder X _ _).le x y ↔ (nhdsKer {x})ᶜ ⊆ (nhdsKer {y})ᶜ :=
  (specializationOrder_le_iff_nhdsKer_subset x y).trans Set.compl_subset_compl.symm
/-- Taking `specializationOrder` of `Topology.upperSet P` recovers `PartialOrder P`. -/
theorem specializationOrder_upperSet (P : Type*) [PartialOrder P] :
    @specializationOrder P (Topology.upperSet P) (t0Space_upperSet P) = ‹PartialOrder P› := by
  let _ : TopologicalSpace P := Topology.upperSet P
  have _ : T0Space P := t0Space_upperSet P
  exact PartialOrder.ext fun _ _ ↦ Topology.IsUpperSet.specializes_iff_le
/-- Two finite `T₀` topologies on `X` coincide iff their specialization orders coincide. -/
theorem topologicalSpace_eq_iff_specializationOrder_eq {X : Type*} [Finite X]
    (t₁ t₂ : TopologicalSpace X) (ht₁ : @T0Space X t₁) (ht₂ : @T0Space X t₂) :
    t₁ = t₂ ↔ @specializationOrder X t₁ ht₁ = @specializationOrder X t₂ ht₂ := by
  refine ⟨fun h ↦ by subst h; rfl, fun h ↦ ?_⟩
  rw [(@isUpperSet_specializationOrder X t₁ _ ht₁).topology_eq_upperSetTopology,
    (@isUpperSet_specializationOrder X t₂ _ ht₂).topology_eq_upperSetTopology, h]
/-- Bijection between `T₀` topologies on a finite type `X` and partial orders on `X`. -/
def finiteT0TopologyEquivPartialOrder (X : Type*) [Finite X] :
    {t : TopologicalSpace X // @T0Space X t} ≃ PartialOrder X where
  toFun t := @specializationOrder X t.1 t.2
  invFun p := ⟨@Topology.upperSet X p.toPreorder, @t0Space_upperSet X p⟩
  left_inv t := Subtype.ext
    (@isUpperSet_specializationOrder X t.1 _ t.2).topology_eq_upperSetTopology.symm
  right_inv p := @specializationOrder_upperSet X p
/-- Equivalence between poset isomorphisms `p₁ ≃o p₂` and homeomorphisms between their upper-set
`T₀` topologies. -/
def orderIsoEquivHomeomorphUpperSet {α β : Type*} (p₁ : PartialOrder α) (p₂ : PartialOrder β) :
    @OrderIso α β p₁.toLE p₂.toLE ≃
      @Homeomorph α β (@Topology.upperSet α p₁.toPreorder)
        (@Topology.upperSet β p₂.toPreorder) where
  toFun e :=
    let _ : PartialOrder α := p₁
    let _ : PartialOrder β := p₂
    let _ : TopologicalSpace α := Topology.upperSet α
    let _ : TopologicalSpace β := Topology.upperSet β
    { toEquiv := e.toEquiv
      continuous_toFun := Topology.IsUpperSet.monotone_iff_continuous.mp e.monotone
      continuous_invFun := Topology.IsUpperSet.monotone_iff_continuous.mp e.symm.monotone }
  invFun h :=
    let _ : PartialOrder α := p₁
    let _ : PartialOrder β := p₂
    let _ : TopologicalSpace α := Topology.upperSet α
    let _ : TopologicalSpace β := Topology.upperSet β
    have hm : Monotone h := Topology.IsUpperSet.monotone_iff_continuous.mpr h.continuous
    have hm_symm : Monotone h.symm :=
      Topology.IsUpperSet.monotone_iff_continuous.mpr h.symm.continuous
    { toEquiv := h.toEquiv
      map_rel_iff' := fun {x y} ↦
        ⟨fun hle ↦ by
            simpa only [Homeomorph.coe_toEquiv, Homeomorph.symm_apply_apply] using hm_symm hle,
          fun hle ↦ hm hle⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-- A map from an Alexandrov-discrete `T₀` space to a `T₀` space is continuous iff monotone. -/
theorem continuous_iff_monotone_of_alexandrov {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] [AlexandrovDiscrete X] [T0Space X] [T0Space Y]
    {f : X → Y} : Continuous f ↔
      @Monotone X Y (specializationOrder X).toPreorder (specializationOrder Y).toPreorder f := by
  let _ := specializationOrder X; let _ := specializationOrder Y
  refine ⟨fun hf _ _ hab ↦ hab.map hf, fun hf ↦ continuous_def.mpr fun U hU ↦ ?_⟩
  rw [isOpen_iff_forall_specializes]
  exact fun _ _ hxy hy ↦ (hf (show _ ≤ _ from hxy)).mem_open hU hy
/-- A map from a finite `T₀` space to a `T₀` space is continuous iff monotone. -/
theorem continuous_iff_monotone_of_finite_t0 {X Y : Type*}
    [Finite X] [TopologicalSpace X] [TopologicalSpace Y] [T0Space X] [T0Space Y] {f : X → Y} :
    Continuous f ↔
      @Monotone X Y (specializationOrder X).toPreorder (specializationOrder Y).toPreorder f :=
  continuous_iff_monotone_of_alexandrov

/-- An Alexandrov-discrete `T₀` space is discrete iff its specialization order is trivial. -/
theorem discreteTopology_iff_trivial_specializationOrder_of_alexandrov (X : Type*)
    [TopologicalSpace X] [AlexandrovDiscrete X] [T0Space X] :
    DiscreteTopology X ↔ ∀ x y : X, (@specializationOrder X _ _).le x y → x = y := by
  refine ⟨fun _ x y hxy ↦ ?_, fun h ↦ discreteTopology_iff_isOpen_singleton.mpr fun x ↦ ?_⟩
  · exact ((show y ⤳ x from hxy).mem_open (isOpen_discrete {x}) rfl).symm
  · have hker : nhdsKer ({x} : Set X) = {x} := by
      ext y; exact ⟨fun hy ↦ (h x y (mem_nhdsKer_singleton.mp hy)).symm,
        fun hy ↦ hy ▸ subset_nhdsKer rfl⟩
    rw [← hker]; exact isOpen_nhdsKer
/-- A finite `T₀` space is discrete iff its specialization order is trivial (`x ≤ y → x = y`). -/
theorem discreteTopology_iff_trivial_specializationOrder (X : Type*)
    [Finite X] [TopologicalSpace X] [T0Space X] :
    DiscreteTopology X ↔ ∀ x y : X, (@specializationOrder X _ _).le x y → x = y :=
  discreteTopology_iff_trivial_specializationOrder_of_alexandrov X
/-- A finite `T₀` space is discrete iff its specialization order has no strict comparability. -/
theorem discreteTopology_iff_no_strict_specializationOrder (X : Type*)
    [Finite X] [TopologicalSpace X] [T0Space X] :
    DiscreteTopology X ↔ ∀ x y : X, ¬ (@specializationOrder X _ _).lt x y := by
  let _ := specializationOrder X
  rw [discreteTopology_iff_trivial_specializationOrder]
  exact ⟨fun h x y hxy ↦ hxy.ne (h x y hxy.le),
    fun h x y hxy ↦ by_contra fun hne ↦ h x y (lt_of_le_of_ne hxy hne)⟩

/-- A *right-continuous poset*: every right multiplication `qRightMul z` is monotone. -/
class IsRightContinuousPoset (Q : Type*) [Shelf Q] [PartialOrder Q] : Prop where
  /-- Order-preservation of every right multiplication `qRightMul z`. -/
  monotone_qRightMul : ∀ z : Q, Monotone (qRightMul z)
/-- A *left-continuous poset*: every left multiplication `qLeftMul z` is monotone. -/
class IsLeftContinuousPoset (Q : Type*) [Shelf Q] [PartialOrder Q] : Prop where
  /-- Order-preservation of every left multiplication `qLeftMul z`. -/
  monotone_qLeftMul : ∀ z : Q, Monotone (qLeftMul z)

/-- Characterization of `IsRightContinuousPoset Q`. -/
@[grind =] theorem isRightContinuousPoset_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    IsRightContinuousPoset Q ↔ ∀ z : Q, Monotone (qRightMul z) := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
/-- Strict-order characterization of `IsRightContinuousPoset Q`: `x < y → qMul x z < qMul y z`. -/
theorem isRightContinuousPoset_iff_lt (Q : Type*) [Rack Q] [PartialOrder Q] :
    IsRightContinuousPoset Q ↔ ∀ x y z : Q, x < y → qMul x z < qMul y z := by
  rw [isRightContinuousPoset_iff]
  refine ⟨fun h x y z hxy ↦
      lt_of_le_of_ne (h z hxy.le) fun heq ↦ hxy.ne (qRightMul_injective z heq),
    fun h z x y hxy ↦ (eq_or_lt_of_le hxy).elim (fun e ↦ e ▸ le_rfl) fun hlt ↦ (h x y z hlt).le⟩
/-- Characterization of `IsLeftContinuousPoset Q`. -/
@[grind =] theorem isLeftContinuousPoset_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    IsLeftContinuousPoset Q ↔ ∀ z : Q, Monotone (qLeftMul z) := ⟨fun h ↦ h.1, fun h ↦ ⟨h⟩⟩
/-- Strict-to-weak characterization of `IsLeftContinuousPoset Q`: `x < y → qMul z x ≤ qMul z y`. -/
theorem isLeftContinuousPoset_iff_lt (Q : Type*) [Shelf Q] [PartialOrder Q] :
    IsLeftContinuousPoset Q ↔ ∀ x y z : Q, x < y → qMul z x ≤ qMul z y := by
  rw [isLeftContinuousPoset_iff]
  exact ⟨fun h x y z hxy ↦ h z hxy.le,
    fun h z x y hxy ↦ (eq_or_lt_of_le hxy).elim (fun e ↦ e ▸ le_rfl) (h x y z)⟩

private lemma monotone_perm_symm_of_finite {α : Type*} [Finite α] [Preorder α]
    (e : Equiv.Perm α) (he : Monotone (e : α → α)) : Monotone (e.symm : α → α) := by
  have hpow : ∀ n : ℕ, Monotone (⇑(e ^ n)) := fun n ↦ by
    induction n with
    | zero => exact monotone_id
    | succ k ih =>
      exact fun _ _ hxy ↦ by simpa only [pow_succ', Equiv.Perm.mul_apply] using he (ih hxy)
  have hinv : e.symm = e ^ (orderOf e - 1) := by
    change e⁻¹ = e ^ (orderOf e - 1)
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos e), pow_orderOf_eq_one]
  rw [hinv]; exact hpow (orderOf e - 1)

/-- In a finite right-continuous rack/quandle, every `g ∈ Inn(Q)` is monotone. -/
theorem monotone_innerAutSubgroup_of_finite {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {g : Q ≃◃ Q} (hg : g ∈ Rack.innerAutSubgroup Q) :
    Monotone (g : Q → Q) := by
  induction hg using Subgroup.closure_induction with
  | mem _ hu => obtain ⟨z, rfl⟩ := hu; exact IsRightContinuousPoset.monotone_qRightMul z
  | one => exact monotone_id
  | mul _ _ _ _ ihu ihv => exact fun _ _ hxy ↦ ihu (ihv hxy)
  | inv u _ ihu => exact monotone_perm_symm_of_finite u.toEquiv ihu
/-- In a finite right-continuous rack/quandle, every `g ∈ Inn(Q)` is strictly monotone. -/
theorem strictMono_innerAutSubgroup_of_finite {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {g : Q ≃◃ Q} (hg : g ∈ Rack.innerAutSubgroup Q) :
    StrictMono (g : Q → Q) :=
  (monotone_innerAutSubgroup_of_finite hg).strictMono_of_injective g.injective
/-- In a finite right-continuous rack/quandle, every `g ∈ Inn(Q)` preserves and reflects `≤`. -/
theorem le_iff_of_mem_innerAutSubgroup_of_finite {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {g : Q ≃◃ Q} (hg : g ∈ Rack.innerAutSubgroup Q) (x y : Q) :
    g x ≤ g y ↔ x ≤ y :=
  ⟨fun hxy ↦ by simpa using monotone_innerAutSubgroup_of_finite (Subgroup.inv_mem _ hg) hxy,
    fun hxy ↦ monotone_innerAutSubgroup_of_finite hg hxy⟩
/-- In a finite right-continuous rack/quandle, every `g ∈ Inn(Q)` preserves and reflects `<`. -/
theorem lt_iff_of_mem_innerAutSubgroup_of_finite {Q : Type*} [Rack Q] [Finite Q] [PartialOrder Q]
    [IsRightContinuousPoset Q] {g : Q ≃◃ Q} (hg : g ∈ Rack.innerAutSubgroup Q) (x y : Q) :
    g x < g y ↔ x < y := by
  simp only [lt_iff_le_not_ge, le_iff_of_mem_innerAutSubgroup_of_finite hg]

/-- Scoped `Shelf` structure transferred onto `Topology.WithUpperSet Q`. -/
scoped instance instShelfWithUpperSet (Q : Type*) [Shelf Q] :
    Shelf (Topology.WithUpperSet Q) where
  act x y := Topology.WithUpperSet.toUpperSet
    (Topology.WithUpperSet.ofUpperSet x ◃ Topology.WithUpperSet.ofUpperSet y)
  self_distrib := congrArg Topology.WithUpperSet.toUpperSet Shelf.self_distrib
/-- Scoped `Rack` structure transferred onto `Topology.WithUpperSet Q`. -/
scoped instance instRackWithUpperSet (Q : Type*) [Rack Q] :
    Rack (Topology.WithUpperSet Q) where
  invAct x y := Topology.WithUpperSet.toUpperSet
    (Topology.WithUpperSet.ofUpperSet x ◃⁻¹ Topology.WithUpperSet.ofUpperSet y)
  left_inv x y := congrArg Topology.WithUpperSet.toUpperSet
    (Rack.left_inv (Topology.WithUpperSet.ofUpperSet x) (Topology.WithUpperSet.ofUpperSet y))
  right_inv x y := congrArg Topology.WithUpperSet.toUpperSet
    (Rack.right_inv (Topology.WithUpperSet.ofUpperSet x) (Topology.WithUpperSet.ofUpperSet y))
/-- Scoped `Quandle` structure transferred onto `Topology.WithUpperSet Q`. -/
scoped instance instQuandleWithUpperSet (Q : Type*) [Quandle Q] :
    Quandle (Topology.WithUpperSet Q) where
  fix := congrArg Topology.WithUpperSet.toUpperSet Quandle.fix

/-- Evaluation of `◃` on `Topology.WithUpperSet Q`. -/
@[simp, grind =] theorem withUpperSet_act {Q : Type*} [Shelf Q]
    (x y : Topology.WithUpperSet Q) :
    x ◃ y = Topology.WithUpperSet.toUpperSet
      (Topology.WithUpperSet.ofUpperSet x ◃ Topology.WithUpperSet.ofUpperSet y) := rfl
/-- Evaluation of `◃⁻¹` on `Topology.WithUpperSet Q`. -/
@[simp, grind =] theorem withUpperSet_invAct {Q : Type*} [Rack Q]
    (x y : Topology.WithUpperSet Q) :
    x ◃⁻¹ y = Topology.WithUpperSet.toUpperSet
      (Topology.WithUpperSet.ofUpperSet x ◃⁻¹ Topology.WithUpperSet.ofUpperSet y) := rfl

/-- `Q` with `Topology.upperSet Q` is right-topological iff `Q` is right-continuous. -/
theorem isRightTopologicalQuandle_upperSet_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    @IsRightTopologicalQuandle Q _ (Topology.upperSet Q) ↔ IsRightContinuousPoset Q := by
  let _ : TopologicalSpace Q := Topology.upperSet Q
  rw [isRightTopologicalQuandle_iff, isRightContinuousPoset_iff]
  exact forall_congr' fun _ ↦ Topology.IsUpperSet.monotone_iff_continuous.symm
/-- `Q` with `Topology.upperSet Q` is left-topological iff `Q` is left-continuous. -/
theorem isLeftTopologicalQuandle_upperSet_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    @IsLeftTopologicalQuandle Q _ (Topology.upperSet Q) ↔ IsLeftContinuousPoset Q := by
  let _ : TopologicalSpace Q := Topology.upperSet Q
  rw [isLeftTopologicalQuandle_iff, isLeftContinuousPoset_iff]
  exact forall_congr' fun _ ↦ Topology.IsUpperSet.monotone_iff_continuous.symm
/-- `Topology.WithUpperSet Q` is right-topological iff `Q` is a right-continuous poset. -/
theorem isRightContinuousPoset_withUpperSet_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    IsRightTopologicalQuandle (Topology.WithUpperSet Q) ↔ IsRightContinuousPoset Q := by
  rw [isRightTopologicalQuandle_iff, isRightContinuousPoset_iff]
  exact forall_congr' fun _ ↦ by rw [← Topology.IsUpperSet.monotone_iff_continuous]; rfl
/-- `Topology.WithUpperSet Q` is left-topological iff `Q` is a left-continuous poset. -/
theorem isLeftContinuousPoset_withUpperSet_iff (Q : Type*) [Shelf Q] [PartialOrder Q] :
    IsLeftTopologicalQuandle (Topology.WithUpperSet Q) ↔ IsLeftContinuousPoset Q := by
  rw [isLeftTopologicalQuandle_iff, isLeftContinuousPoset_iff]
  exact forall_congr' fun _ ↦ by rw [← Topology.IsUpperSet.monotone_iff_continuous]; rfl

/-- An Alexandrov-discrete `T₀` topological shelf is right-topological iff right-continuous under
`specializationOrder Q`. -/
theorem isRightTopologicalQuandle_iff_isRightContinuousPoset_of_alexandrov
    {Q : Type*} [Shelf Q] [TopologicalSpace Q] [AlexandrovDiscrete Q] [T0Space Q] :
    IsRightTopologicalQuandle Q ↔ @IsRightContinuousPoset Q _ (specializationOrder Q) := by
  rw [isRightTopologicalQuandle_iff, @isRightContinuousPoset_iff Q _ (specializationOrder Q)]
  exact forall_congr' fun _ ↦ continuous_iff_monotone_of_alexandrov
/-- A finite `T₀` topological shelf is right-topological iff right-continuous under
`specializationOrder Q`. -/
theorem isRightTopologicalQuandle_iff_isRightContinuousPoset
    {Q : Type*} [Shelf Q] [Finite Q] [TopologicalSpace Q] [T0Space Q] :
    IsRightTopologicalQuandle Q ↔ @IsRightContinuousPoset Q _ (specializationOrder Q) :=
  isRightTopologicalQuandle_iff_isRightContinuousPoset_of_alexandrov
/-- An Alexandrov-discrete `T₀` topological shelf is left-topological iff left-continuous under
`specializationOrder Q`. -/
theorem isLeftTopologicalQuandle_iff_isLeftContinuousPoset_of_alexandrov
    {Q : Type*} [Shelf Q] [TopologicalSpace Q] [AlexandrovDiscrete Q] [T0Space Q] :
    IsLeftTopologicalQuandle Q ↔ @IsLeftContinuousPoset Q _ (specializationOrder Q) := by
  rw [isLeftTopologicalQuandle_iff, @isLeftContinuousPoset_iff Q _ (specializationOrder Q)]
  exact forall_congr' fun _ ↦ continuous_iff_monotone_of_alexandrov
/-- A finite `T₀` topological shelf is left-topological iff left-continuous under
`specializationOrder Q`. -/
theorem isLeftTopologicalQuandle_iff_isLeftContinuousPoset
    {Q : Type*} [Shelf Q] [Finite Q] [TopologicalSpace Q] [T0Space Q] :
    IsLeftTopologicalQuandle Q ↔ @IsLeftContinuousPoset Q _ (specializationOrder Q) :=
  isLeftTopologicalQuandle_iff_isLeftContinuousPoset_of_alexandrov

end AlexandroffPosetCorrespondence

/-! ### 5. Reusable Poset-from-Relation Builder -/

section PosetBuilder

/-- Builds a `PartialOrder α` from an acyclic generating relation `r : α → α → Prop` by taking
its reflexive-transitive closure `Relation.ReflTransGen r`. -/
@[instance_reducible]
def acyclic_reflTransGen_partialOrder {α : Type*} (r : α → α → Prop)
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) : PartialOrder α where
  le := Relation.ReflTransGen r
  le_refl _ := Relation.ReflTransGen.refl
  le_trans _ _ _ := Relation.ReflTransGen.trans
  le_antisymm a _ hab hba := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp hab with rfl | hab'
    · rfl
    · rcases Relation.reflTransGen_iff_eq_or_transGen.mp hba with rfl | hba'
      · rfl
      · exact False.elim (hacyc a (hab'.trans hba'))

/-- Definitional unfolding of `le` in `acyclic_reflTransGen_partialOrder`. -/
theorem acyclic_reflTransGen_partialOrder_le_def {α : Type*} (r : α → α → Prop)
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) :
    (acyclic_reflTransGen_partialOrder r hacyc).le = Relation.ReflTransGen r := rfl
/-- Characterization of `≤` in `acyclic_reflTransGen_partialOrder`. -/
theorem acyclic_reflTransGen_partialOrder_le_iff {α : Type*} {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) (x y : α) :
    (acyclic_reflTransGen_partialOrder r hacyc).le x y ↔ Relation.ReflTransGen r x y := Iff.rfl

/-- Characterization of `<` in `acyclic_reflTransGen_partialOrder` as `Relation.TransGen r`. -/
theorem acyclic_reflTransGen_partialOrder_lt_iff_transGen {α : Type*} {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) (x y : α) :
    (acyclic_reflTransGen_partialOrder r hacyc).lt x y ↔ Relation.TransGen r x y := by
  let _ := acyclic_reflTransGen_partialOrder r hacyc
  change x < y ↔ Relation.TransGen r x y; rw [lt_iff_le_not_ge]
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ?_, fun hxy ↦ ⟨hxy.to_reflTransGen, fun hyx ↦ ?_⟩⟩
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp hxy).elim
      (fun heq ↦ False.elim (hyx (heq ▸ Relation.ReflTransGen.refl))) id
  · exact (Relation.reflTransGen_iff_eq_or_transGen.mp hyx).elim
      (fun heq ↦ hacyc x (heq ▸ hxy)) fun htr ↦ hacyc x (hxy.trans htr)

/-- A relation `r` admitting a strictly increasing map `rk : α → β` is acyclic. -/
theorem acyclic_of_rank {α β : Type*} [Preorder β] (r : α → α → Prop) (rk : α → β)
    (hrk : ∀ ⦃x y : α⦄, r x y → rk x < rk y) : ∀ x : α, ¬ Relation.TransGen r x x := by
  have htr : ∀ ⦃x y : α⦄, Relation.TransGen r x y → rk x < rk y := fun x y h ↦ by
    induction h with
    | single hxy => exact hrk hxy
    | tail _ hyz ih => exact ih.trans (hrk hyz)
  exact fun x hxx ↦ lt_irrefl (rk x) (htr hxx)

/-- Monotonicity of `f : α → α` with respect to `acyclic_reflTransGen_partialOrder r hacyc`. -/
theorem monotone_of_reflTransGen {α : Type*} {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) {f : α → α}
    (hf : ∀ a b : α, r a b → Relation.ReflTransGen r (f a) (f b)) :
    @Monotone α α (acyclic_reflTransGen_partialOrder r hacyc).toPreorder
      (acyclic_reflTransGen_partialOrder r hacyc).toPreorder f := by
  let _ := acyclic_reflTransGen_partialOrder r hacyc
  intro a b hab; induction hab with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

/-- Monotonicity of `f : α → α` for `acyclic_reflTransGen_partialOrder` when `f` preserves `r`. -/
theorem monotone_of_rel_preserve {α : Type*} {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) {f : α → α}
    (hf : ∀ a b : α, r a b → r (f a) (f b)) :
    @Monotone α α (acyclic_reflTransGen_partialOrder r hacyc).toPreorder
      (acyclic_reflTransGen_partialOrder r hacyc).toPreorder f :=
  monotone_of_reflTransGen hacyc fun a b hab ↦ Relation.ReflTransGen.single (hf a b hab)

/-- Monotonicity of `f : α → β` out of `acyclic_reflTransGen_partialOrder r hacyc`. -/
theorem monotone_of_reflTransGen_to {α β : Type*} {r : α → α → Prop}
    (hacyc : ∀ x : α, ¬ Relation.TransGen r x x) [Preorder β] {f : α → β}
    (hf : ∀ a b : α, r a b → f a ≤ f b) :
    @Monotone α β (acyclic_reflTransGen_partialOrder r hacyc).toPreorder _ f := by
  let _ := acyclic_reflTransGen_partialOrder r hacyc
  intro a b hab; induction hab with
  | refl => exact le_rfl
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc)

/-- A shelf `Q` ordered by `acyclic_reflTransGen_partialOrder r hacyc` is right-continuous
whenever `r x y` implies `ReflTransGen r (qMul x z) (qMul y z)`. -/
theorem isRightContinuousPoset_acyclic_reflTransGen {Q : Type*} [Shelf Q]
    (r : Q → Q → Prop) (hacyc : ∀ x : Q, ¬ Relation.TransGen r x x)
    (hr : ∀ x y z : Q, r x y → Relation.ReflTransGen r (qMul x z) (qMul y z)) :
    @IsRightContinuousPoset Q _ (acyclic_reflTransGen_partialOrder r hacyc) :=
  let _ := acyclic_reflTransGen_partialOrder r hacyc
  ⟨fun z ↦ monotone_of_reflTransGen hacyc fun x y hxy ↦ hr x y z hxy⟩

end PosetBuilder

end Papers.arxiv_2209_14518

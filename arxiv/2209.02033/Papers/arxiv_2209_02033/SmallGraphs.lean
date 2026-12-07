module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Wiedmer, "Right-angled Artin groups
   as finite-index subgroups of their outer automorphism groups", arXiv:2209.02033v2,
   https://arxiv.org/abs/2209.02033, DOI: https://doi.org/10.1112/blms.12975. Original paper
   copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.SupportGraph
public import PaperLib.GroupTheory.RightAngledArtin.OuterAut.WadeBruck
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-!
# Rigid Realizations for Graphs with Fewer Than Three Vertices

For every simple graph `Λ : SimpleGraph (Fin n)` with `n < 3`, this module constructs an explicit
finite simple graph `Γ` such that every support graph `supportGraph Γ v` is acyclic, the Day--Wade
graph `dayWadeGraph Γ` is isomorphic to `Λ`, `Γ` has no transvections (`HasNoTransvections Γ`),
and `Γ` has trivial graph automorphism group (`Subsingleton (Γ ≃g Γ)`):

- `⊤ : SimpleGraph (Fin 1)` realizes the empty graph `⊥ : SimpleGraph (Fin 0)`.
- `smallGamma1 : SimpleGraph (Fin 11)` realizes the one-vertex graph `⊥ : SimpleGraph (Fin 1)`.
- `smallGamma2 : SimpleGraph (Fin 9)` realizes the edgeless two-vertex graph
  `⊥ : SimpleGraph (Fin 2)`.
- `smallGamma3 : SimpleGraph (Fin 11)` realizes the complete two-vertex graph
  `⊤ : SimpleGraph (Fin 2)`.
- `exists_rigid_realization_of_lt_three` unifies all four cases for `n < 3`.

All proofs use only standard Lean axioms.
-/

public section

namespace Papers.arxiv_2209_02033

open SimpleGraph SimpleGraph.RightAngledArtinGroup

section FiniteGraphHelpers

private lemma hasNoTransvections_of_witness {m : ℕ} {G : SimpleGraph (Fin m)}
    (h : ∀ v w : Fin m, v ≠ w → ∃ u : Fin m, G.Adj v u ∧ u ≠ w ∧ ¬ G.Adj w u) :
    HasNoTransvections G := by
  rw [hasNoTransvections_iff]
  intro v w hsub
  by_contra hne
  obtain ⟨u, hvu, huw, hnwu⟩ := h v w hne
  exact (mem_closedStar_iff.mp (hsub hvu)).elim huw hnwu

private def finDeg {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj] (x : Fin m) : ℕ :=
  (Finset.univ.filter fun y ↦ G.Adj x y).card

private def finDegCount {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (x : Fin m) (d : ℕ) : ℕ :=
  (Finset.univ.filter fun y ↦ G.Adj x y ∧ finDeg G y = d).card

private lemma finDeg_map {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    (φ : G ≃g G) (x : Fin m) : finDeg G (φ x) = finDeg G x := by
  symm
  refine Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact φ.map_rel_iff.mpr hy
  · intro y₁ _ y₂ _ h
    exact φ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hy' : G.Adj (φ x) (φ (φ.symm y)) := by simpa using hy
    exact φ.map_rel_iff.mp hy'

private lemma finDegCount_map {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    (φ : G ≃g G) (x : Fin m) (d : ℕ) : finDegCount G (φ x) d = finDegCount G x d := by
  symm
  refine Finset.card_bij (fun y _ ↦ φ y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact ⟨φ.map_rel_iff.mpr hy.1, by rw [finDeg_map φ y, hy.2]⟩
  · intro y₁ _ y₂ _ h
    exact φ.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    have hy' : G.Adj (φ x) (φ (φ.symm y)) := by simpa using hy.1
    refine ⟨φ.map_rel_iff.mp hy', ?_⟩
    have hd := finDeg_map φ (φ.symm y)
    simpa [hy.2] using hd.symm

private lemma adj_of_fix {m : ℕ} {G : SimpleGraph (Fin m)} (φ : G ≃g G) {a x : Fin m}
    (ha : φ a = a) (hax : G.Adj a x) : G.Adj a (φ x) := by
  rw [← ha]
  exact φ.map_rel_iff.mpr hax

private lemma not_adj_of_fix {m : ℕ} {G : SimpleGraph (Fin m)} (φ : G ≃g G) {a x : Fin m}
    (ha : φ a = a) (hax : ¬ G.Adj a x) : ¬ G.Adj a (φ x) := by
  rw [← ha]
  intro h
  exact hax (φ.map_rel_iff.mp h)

private lemma ne_of_fix {m : ℕ} {G : SimpleGraph (Fin m)} (φ : G ≃g G) {a x : Fin m}
    (ha : φ a = a) (hax : x ≠ a) : φ x ≠ a := by
  intro h
  exact hax (φ.injective (h.trans ha.symm))

private def growReach {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (v : Fin m) (xs : List (Fin m)) : List (Fin m) :=
  (List.finRange m).filter fun x ↦
    x ∈ xs || xs.any fun z ↦ decide (z ≠ v ∧ ¬ G.Adj v z ∧ G.Adj x z)

private def reachList {m : ℕ} (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    (v a : Fin m) : ℕ → List (Fin m)
  | 0 => [a]
  | k + 1 => growReach G v (reachList G v a k)

private lemma reachable_of_mem_reachList {m : ℕ} {G : SimpleGraph (Fin m)} [DecidableRel G.Adj]
    {v : Fin m} {a : ((closedStar G v)ᶜ : Set (Fin m))} :
    ∀ {k : ℕ} {x : ((closedStar G v)ᶜ : Set (Fin m))},
      x.1 ∈ reachList G v a.1 k → (deletedStar G v).Reachable x a
  | 0, x, hx => by
    simp only [reachList, List.mem_singleton] at hx
    exact (Subtype.ext hx) ▸ SimpleGraph.Reachable.refl x
  | k + 1, x, hx => by
    simp only [reachList, growReach, List.mem_filter, List.mem_finRange, true_and,
      Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hx
    rcases hx with hx | ⟨z, hzmem, hzne, hznadj, hxz⟩
    · exact reachable_of_mem_reachList hx
    · have hz : z ∉ closedStar G v := by
        rw [mem_closedStar_iff]
        push Not
        exact ⟨hzne, hznadj⟩
      exact (deletedStar_adj.mpr hxz).reachable.trans
        (reachable_of_mem_reachList (x := ⟨z, hz⟩) hzmem)

private lemma connected_deletedStar_of_exists_anchor {m : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {v : Fin m} {k : ℕ}
    (h : ∃ a : Fin m, a ≠ v ∧ ¬ G.Adj v a ∧
      ∀ x : Fin m, x ≠ v → ¬ G.Adj v x → x ∈ reachList G v a k) :
    (deletedStar G v).Connected := by
  obtain ⟨a, hne, hnadj, hall⟩ := h
  have ha : a ∉ closedStar G v := by
    rw [mem_closedStar_iff]
    push Not
    exact ⟨hne, hnadj⟩
  have hne_sub : Nonempty ((closedStar G v)ᶜ : Set (Fin m)) := ⟨⟨a, ha⟩⟩
  refine ⟨fun x y ↦ ?_⟩
  have hx : x.1 ≠ v ∧ ¬ G.Adj v x.1 := by
    have hx' : x.1 ∉ closedStar G v := x.2
    rw [mem_closedStar_iff] at hx'
    push Not at hx'
    exact hx'
  have hy : y.1 ≠ v ∧ ¬ G.Adj v y.1 := by
    have hy' : y.1 ∉ closedStar G v := y.2
    rw [mem_closedStar_iff] at hy'
    push Not at hy'
    exact hy'
  exact (reachable_of_mem_reachList (a := ⟨a, ha⟩) (hall x.1 hx.1 hx.2)).trans
    (reachable_of_mem_reachList (a := ⟨a, ha⟩) (hall y.1 hy.1 hy.2)).symm

private lemma unique_deletedStarComponent_of_connected {V : Type*} {G : SimpleGraph V} {v : V}
    (hconn : (deletedStar G v).Connected) :
    Nonempty (Unique (deletedStar G v).ConnectedComponent) := by
  obtain ⟨x⟩ := hconn.nonempty
  refine ⟨{
    default := (deletedStar G v).connectedComponentMk x
    uniq := fun C ↦ by
      obtain ⟨y, rfl⟩ := C.exists_rep
      exact ConnectedComponent.eq.mpr (hconn y x)
  }⟩

private lemma isAcyclic_of_subsingleton {α : Type*} [Subsingleton α] (H : SimpleGraph α) :
    H.IsAcyclic := by
  intro v p hp
  cases p with
  | nil => exact hp.ne_nil rfl
  | cons hadj _ => exact hadj.ne (Subsingleton.elim _ _)

private lemma isAcyclic_of_equiv_fin2 {α : Type*} {H : SimpleGraph α} (e : α ≃ Fin 2) :
    H.IsAcyclic := by
  let iso : H ≃g H.comap e.symm :=
    { toEquiv := e
      map_rel_iff' := by intro x y; simp }
  exact iso.isAcyclic_iff.mpr (SimpleGraph.IsAcyclic.of_card_le_two (by simp))

private lemma supportGraph_properties_of_connected_deletedStar {V : Type*}
    {G : SimpleGraph V} {v : V} (hconn : (deletedStar G v).Connected) :
    (supportGraph G v).IsAcyclic ∧
    (∀ A B, ¬ (supportGraph G v).Adj A B) ∧
    supportGraphComponentCount G v = 1 := by
  obtain ⟨huniq⟩ := unique_deletedStarComponent_of_connected hconn
  refine ⟨isAcyclic_of_subsingleton _, fun A B h ↦ h.1 (Subsingleton.elim A B),
    supportGraphComponentCount_eq_one_of_unique G v⟩

private lemma not_supportGraph_adj_of_connected_deletedStar {V : Type*}
    {G : SimpleGraph V} {v : V}
    (hconn : ∀ w : V, w ∉ closedStar G v → (deletedStar G w).Connected)
    (A B : (deletedStar G v).ConnectedComponent) :
    ¬ (supportGraph G v).Adj A B := by
  rw [supportGraph_adj]
  rintro ⟨_, ⟨b, hb, C, hEq⟩ | ⟨a, ha, C, hEq⟩⟩
  · have hbv : b ∉ closedStar G v := notMem_closedStar_of_mem_deletedStarComponentSet hb
    have hvb : v ∉ closedStar G b := fun h ↦ hbv (mem_closedStar_iff.mpr
      ((mem_closedStar_iff.mp h).elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)))
    have hvC : v ∈ deletedStarComponentSet G b C := by
      rw [mem_deletedStarComponentSet_iff]
      obtain ⟨y, rfl⟩ := C.exists_rep
      exact ⟨hvb, ConnectedComponent.eq.mpr ((hconn b hbv) ⟨v, hvb⟩ y)⟩
    rw [hEq] at hvC
    exact notMem_closedStar_of_mem_deletedStarComponentSet hvC (self_mem_closedStar G v)
  · have hav : a ∉ closedStar G v := notMem_closedStar_of_mem_deletedStarComponentSet ha
    have hva : v ∉ closedStar G a := fun h ↦ hav (mem_closedStar_iff.mpr
      ((mem_closedStar_iff.mp h).elim (fun h' ↦ Or.inl h'.symm) (fun h' ↦ Or.inr h'.symm)))
    have hvC : v ∈ deletedStarComponentSet G a C := by
      rw [mem_deletedStarComponentSet_iff]
      obtain ⟨y, rfl⟩ := C.exists_rep
      exact ⟨hva, ConnectedComponent.eq.mpr ((hconn a hav) ⟨v, hva⟩ y)⟩
    rw [hEq] at hvC
    exact notMem_closedStar_of_mem_deletedStarComponentSet hvC (self_mem_closedStar G v)

private lemma eq_of_walk_sep {m : ℕ} {G : SimpleGraph (Fin m)} {v : Fin m}
    (P : Fin m → Bool)
    (hsep : ∀ x y : Fin m, x ≠ v → ¬ G.Adj v x → y ≠ v → ¬ G.Adj v y →
      G.Adj x y → P x = P y)
    {x y : ((closedStar G v)ᶜ : Set (Fin m))}
    (p : (deletedStar G v).Walk x y) : P x.1 = P y.1 := by
  induction p with
  | nil => rfl
  | @cons u w z huw _ ih =>
    have hu : u.1 ≠ v ∧ ¬ G.Adj v u.1 := by
      have hu' : u.1 ∉ closedStar G v := u.2
      rw [mem_closedStar_iff] at hu'; push Not at hu'; exact hu'
    have hw : w.1 ≠ v ∧ ¬ G.Adj v w.1 := by
      have hw' : w.1 ∉ closedStar G v := w.2
      rw [mem_closedStar_iff] at hw'; push Not at hw'; exact hw'
    exact (hsep u.1 w.1 hu.1 hu.2 hw.1 hw.2 (deletedStar_adj.mp huw)).trans ih

private lemma deletedStar_two_components {m : ℕ} {G : SimpleGraph (Fin m)}
    [DecidableRel G.Adj] {v a b : Fin m} {k : ℕ} (P : Fin m → Bool)
    (ha : a ∉ closedStar G v) (hb : b ∉ closedStar G v)
    (hPa : P a = true) (hPb : P b = false)
    (hsep : ∀ x y : Fin m, x ≠ v → ¬ G.Adj v x → y ≠ v → ¬ G.Adj v y →
      G.Adj x y → P x = P y)
    (hreach : ∀ x : Fin m, x ≠ v → ¬ G.Adj v x →
      if P x then x ∈ reachList G v a k else x ∈ reachList G v b k) :
    let Ca := deletedStarComponent G v ha
    let Cb := deletedStarComponent G v hb
    Ca ≠ Cb ∧
    (∀ C : (deletedStar G v).ConnectedComponent, C = Ca ∨ C = Cb) ∧
    (∀ u : Fin m, u ∈ deletedStarComponentSet G v Ca ↔
      u ≠ v ∧ ¬ G.Adj v u ∧ P u = true) ∧
    (∀ u : Fin m, u ∈ deletedStarComponentSet G v Cb ↔
      u ≠ v ∧ ¬ G.Adj v u ∧ P u = false) := by
  intro Ca Cb
  have hne : Ca ≠ Cb := by
    intro heq
    obtain ⟨p⟩ := ConnectedComponent.exact heq
    have hP := eq_of_walk_sep P hsep p
    simp [hPa, hPb] at hP
  have hcov : ∀ C : (deletedStar G v).ConnectedComponent, C = Ca ∨ C = Cb := by
    intro C
    obtain ⟨x, rfl⟩ := C.exists_rep
    have hx : x.1 ≠ v ∧ ¬ G.Adj v x.1 := by
      have hx' : x.1 ∉ closedStar G v := x.2
      rw [mem_closedStar_iff] at hx'; push Not at hx'; exact hx'
    have hr := hreach x.1 hx.1 hx.2
    cases hPx : P x.1
    · simp only [hPx, Bool.false_eq_true, ↓reduceIte] at hr
      exact Or.inr (ConnectedComponent.eq.mpr (reachable_of_mem_reachList (a := ⟨b, hb⟩) hr))
    · simp only [hPx, ↓reduceIte] at hr
      exact Or.inl (ConnectedComponent.eq.mpr (reachable_of_mem_reachList (a := ⟨a, ha⟩) hr))
  have hmemA : ∀ u : Fin m, u ∈ deletedStarComponentSet G v Ca ↔
      u ≠ v ∧ ¬ G.Adj v u ∧ P u = true := by
    intro u
    rw [mem_deletedStarComponentSet_iff]
    constructor
    · rintro ⟨hu, hC⟩
      have hu' : u ≠ v ∧ ¬ G.Adj v u := by
        rw [mem_closedStar_iff] at hu; push Not at hu; exact hu
      obtain ⟨p⟩ := ConnectedComponent.exact hC
      have hP := eq_of_walk_sep P hsep p
      exact ⟨hu'.1, hu'.2, hP.trans hPa⟩
    · rintro ⟨hne_u, hnadj_u, hPu⟩
      have hu : u ∉ closedStar G v := by
        rw [mem_closedStar_iff]; push Not; exact ⟨hne_u, hnadj_u⟩
      have hr := hreach u hne_u hnadj_u
      simp only [hPu, ↓reduceIte] at hr
      exact ⟨hu, ConnectedComponent.eq.mpr (reachable_of_mem_reachList (a := ⟨a, ha⟩) hr)⟩
  have hmemB : ∀ u : Fin m, u ∈ deletedStarComponentSet G v Cb ↔
      u ≠ v ∧ ¬ G.Adj v u ∧ P u = false := by
    intro u
    rw [mem_deletedStarComponentSet_iff]
    constructor
    · rintro ⟨hu, hC⟩
      have hu' : u ≠ v ∧ ¬ G.Adj v u := by
        rw [mem_closedStar_iff] at hu; push Not at hu; exact hu
      obtain ⟨p⟩ := ConnectedComponent.exact hC
      have hP := eq_of_walk_sep P hsep p
      exact ⟨hu'.1, hu'.2, hP.trans hPb⟩
    · rintro ⟨hne_u, hnadj_u, hPu⟩
      have hu : u ∉ closedStar G v := by
        rw [mem_closedStar_iff]; push Not; exact ⟨hne_u, hnadj_u⟩
      have hr := hreach u hne_u hnadj_u
      simp only [hPu, Bool.false_eq_true, ↓reduceIte] at hr
      exact ⟨hu, ConnectedComponent.eq.mpr (reachable_of_mem_reachList (a := ⟨b, hb⟩) hr)⟩
  exact ⟨hne, hcov, hmemA, hmemB⟩

private noncomputable def equivFin2OfTwo {α : Type*} (a b : α) (hne : a ≠ b)
    (hcov : ∀ x : α, x = a ∨ x = b) : α ≃ Fin 2 := by
  classical
  exact
    { toFun := fun x ↦ if x = a then 0 else 1
      invFun := fun i ↦ if i = 0 then a else b
      left_inv := fun x ↦ by
        rcases hcov x with rfl | rfl
        · simp
        · simp [hne.symm]
      right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm] }

private lemma supportGraphComponentCount_eq_two_of_edgeless {V : Type*}
    {G : SimpleGraph V} {v : V}
    {a b : (deletedStar G v).ConnectedComponent} (hne : a ≠ b)
    (hcov : ∀ C : (deletedStar G v).ConnectedComponent, C = a ∨ C = b)
    (hnoEdge : ∀ A B, ¬ (supportGraph G v).Adj A B) :
    supportGraphComponentCount G v = 2 := by
  rw [supportGraphComponentCount_def]
  have hbij : Function.Bijective (supportGraph G v).connectedComponentMk := by
    refine ⟨fun A B h ↦ ?_, fun C ↦ C.exists_rep⟩
    obtain ⟨p⟩ := ConnectedComponent.exact h
    cases p with
    | nil => rfl
    | cons hadj _ => exact absurd hadj (hnoEdge _ _)
  let e1 := Equiv.ofBijective (supportGraph G v).connectedComponentMk hbij
  let e2 := equivFin2OfTwo a b hne hcov
  rw [Nat.card_congr (e1.symm.trans e2), Nat.card_fin]

private lemma supportGraph_connected_of_two_adj {V : Type*} {G : SimpleGraph V} {v : V}
    {a b : (deletedStar G v).ConnectedComponent}
    (hcov : ∀ C : (deletedStar G v).ConnectedComponent, C = a ∨ C = b)
    (hadj : (supportGraph G v).Adj a b) :
    (supportGraph G v).Connected := by
  have hne : Nonempty (deletedStar G v).ConnectedComponent := ⟨a⟩
  refine ⟨fun A B ↦ ?_⟩
  rcases hcov A with rfl | rfl <;> rcases hcov B with rfl | rfl
  · exact SimpleGraph.Reachable.refl _
  · exact hadj.reachable
  · exact hadj.symm.reachable
  · exact SimpleGraph.Reachable.refl _

private lemma edgeSet_eq_singleton_of_two {V : Type*} {H : SimpleGraph V} {a b : V}
    (hcov : ∀ x : V, x = a ∨ x = b) (e : H.edgeSet) :
    e.1 = s(a, b) := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : H.Adj x y := he
    rcases hcov x with rfl | rfl <;> rcases hcov y with rfl | rfl
    · exact absurd rfl hxy.ne
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hxy.ne

private lemma not_edge_of_no_adj {V : Type*} {H : SimpleGraph V}
    (h : ∀ x y : V, ¬ H.Adj x y) (e : H.edgeSet) : False := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | _ x y => exact h x y he

private def dayWadeVertexBase {V : Type*} {G : SimpleGraph V} : DayWadeVertex G → V
  | .typeI v _ => v
  | .typeII v _ => v

end FiniteGraphHelpers

section SmallGamma1

private def adj1Ordered : ℕ → ℕ → Bool
  | 0, 1 | 0, 3 | 0, 4 => true
  | 1, 2 | 1, 5 | 1, 7 => true
  | 2, 3 | 2, 5 | 2, 7 => true
  | 3, 8 | 3, 9 | 3, 10 => true
  | 4, 5 | 4, 8 | 4, 9 => true
  | 5, 6 | 5, 8 => true
  | 6, 7 | 6, 8 | 6, 10 => true
  | 7, 8 | 7, 9 => true
  | 9, 10 => true
  | _, _ => false

private def adj1 (u v : Fin 11) : Bool :=
  adj1Ordered u.1 v.1 || adj1Ordered v.1 u.1

/-- The 11-vertex rigid simple graph with 23 edges whose Day--Wade graph is a single vertex. -/
def smallGamma1 : SimpleGraph (Fin 11) where
  Adj u v := adj1 u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 11, adj1 u v = true → adj1 v u = true := by decide
    exact fun u v huv ↦ h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 11, ¬ adj1 u u = true := by decide
    exact h⟩

private instance instDecidableRelSmallGamma1Adj : DecidableRel smallGamma1.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj1 u v = true))

/-- Explicit undirected edge characterization of `smallGamma1`. -/
theorem smallGamma1_adj (u v : Fin 11) :
    smallGamma1.Adj u v ↔
      let E : List (Fin 11 × Fin 11) :=
        [(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (1, 7), (2, 3), (2, 5), (2, 7),
         (3, 8), (3, 9), (3, 10), (4, 5), (4, 8), (4, 9), (5, 6), (5, 8),
         (6, 7), (6, 8), (6, 10), (7, 8), (7, 9), (9, 10)]
      (u, v) ∈ E ∨ (v, u) ∈ E := by
  have h : ∀ a b : Fin 11,
      smallGamma1.Adj a b ↔
        let E : List (Fin 11 × Fin 11) :=
          [(0, 1), (0, 3), (0, 4), (1, 2), (1, 5), (1, 7), (2, 3), (2, 5), (2, 7),
           (3, 8), (3, 9), (3, 10), (4, 5), (4, 8), (4, 9), (5, 6), (5, 8),
           (6, 7), (6, 8), (6, 10), (7, 8), (7, 9), (9, 10)]
        (a, b) ∈ E ∨ (b, a) ∈ E := by decide
  exact h u v

private lemma connected_deletedStar_smallGamma1_of_ne_eight {v : Fin 11} (hv : v ≠ 8) :
    (deletedStar smallGamma1 v).Connected := by
  have hall : ∀ w : Fin 11, w ≠ 8 → ∃ a : Fin 11, a ≠ w ∧ ¬ smallGamma1.Adj w a ∧
      ∀ x : Fin 11, x ≠ w → ¬ smallGamma1.Adj w x → x ∈ reachList smallGamma1 w a 3 := by
    decide
  exact connected_deletedStar_of_exists_anchor (hall v hv)

private lemma smallGamma1_eight_props :
    (supportGraph smallGamma1 8).IsAcyclic ∧
    (∀ A B, ¬ (supportGraph smallGamma1 8).Adj A B) ∧
    supportGraphComponentCount smallGamma1 8 = 2 := by
  have h1 : (1 : Fin 11) ∉ closedStar smallGamma1 8 := by
    rw [mem_closedStar_iff]; decide
  have h9 : (9 : Fin 11) ∉ closedStar smallGamma1 8 := by
    rw [mem_closedStar_iff]; decide
  let P : Fin 11 → Bool := fun x ↦ decide (x.1 ≤ 2)
  obtain ⟨hne, hcov, _, _⟩ :=
    deletedStar_two_components (G := smallGamma1) (v := 8) (a := 1) (b := 9) (k := 1)
      P h1 h9 (by decide) (by decide) (by decide) (by decide)
  have hnoEdge : ∀ A B, ¬ (supportGraph smallGamma1 8).Adj A B :=
    not_supportGraph_adj_of_connected_deletedStar fun w hw ↦
      connected_deletedStar_smallGamma1_of_ne_eight fun h ↦
        hw (h ▸ self_mem_closedStar smallGamma1 8)
  refine ⟨isAcyclic_of_equiv_fin2 (equivFin2OfTwo _ _ hne hcov), hnoEdge,
    supportGraphComponentCount_eq_two_of_edgeless hne hcov hnoEdge⟩

/-- Every support graph of `smallGamma1` is acyclic. -/
theorem isAcyclic_supportGraph_smallGamma1 (v : Fin 11) :
    (supportGraph smallGamma1 v).IsAcyclic := by
  by_cases hv : v = 8
  · subst hv; exact smallGamma1_eight_props.1
  · exact (supportGraph_properties_of_connected_deletedStar
      (connected_deletedStar_smallGamma1_of_ne_eight hv)).1

/-- The support graph of `smallGamma1` at vertex `8` (`v₉`) has `2` connected components. -/
theorem supportGraphComponentCount_smallGamma1_eight :
    supportGraphComponentCount smallGamma1 8 = 2 :=
  smallGamma1_eight_props.2.2

/-- Every support graph of `smallGamma1` has no edges. -/
theorem not_supportGraph_adj_smallGamma1 (v : Fin 11)
    (A B : (deletedStar smallGamma1 v).ConnectedComponent) :
    ¬ (supportGraph smallGamma1 v).Adj A B := by
  by_cases hv : v = 8
  · subst hv; exact smallGamma1_eight_props.2.1 A B
  · exact (supportGraph_properties_of_connected_deletedStar
      (connected_deletedStar_smallGamma1_of_ne_eight hv)).2.1 A B

/-- The Day--Wade graph of `smallGamma1` is isomorphic to the single-vertex graph. -/
noncomputable def dayWadeGraphSmallGamma1Equiv :
    dayWadeGraph smallGamma1 ≃g (⊥ : SimpleGraph (Fin 1)) := by
  have hcount8 : supportGraphComponentCount smallGamma1 8 = 2 :=
    supportGraphComponentCount_smallGamma1_eight
  have hnoEdge : ∀ v : Fin 11, ∀ A B, ¬ (supportGraph smallGamma1 v).Adj A B :=
    not_supportGraph_adj_smallGamma1
  have hcount_ne : ∀ v : Fin 11, v ≠ 8 → supportGraphComponentCount smallGamma1 v = 1 :=
    fun v hv ↦ (supportGraph_properties_of_connected_deletedStar
      (connected_deletedStar_smallGamma1_of_ne_eight hv)).2.2
  let u0 : DayWadeVertex smallGamma1 := .typeII 8 ⟨0, by omega⟩
  have huniq : ∀ x : DayWadeVertex smallGamma1, x = u0 := by
    rintro (⟨v, e⟩ | ⟨v, i⟩)
    · exact False.elim (not_edge_of_no_adj (hnoEdge v) e)
    · by_cases hv : v = 8
      · subst hv
        have hi : i = ⟨0, by omega⟩ := by
          ext; have := i.2; omega
        rw [hi]
      · exfalso
        have hi := i.isLt
        have hc := hcount_ne v hv
        omega
  exact
    { toFun := fun _ ↦ 0
      invFun := fun _ ↦ u0
      left_inv := fun x ↦ (huniq x).symm
      right_inv := fun _ ↦ Subsingleton.elim _ _
      map_rel_iff' := by
        intro x y
        simp only [bot_adj, false_iff]
        intro hadj
        exact hadj.ne ((huniq x).trans (huniq y).symm) }

/-- `smallGamma1` has no transvections. -/
theorem hasNoTransvections_smallGamma1 : HasNoTransvections smallGamma1 :=
  hasNoTransvections_of_witness (by decide)

/-- `smallGamma1` has no nontrivial graph automorphisms. -/
theorem subsingleton_aut_smallGamma1 : Subsingleton (smallGamma1 ≃g smallGamma1) := by
  suffices h : ∀ φ : smallGamma1 ≃g smallGamma1, ∀ x : Fin 11, φ x = x from
    ⟨fun φ ψ ↦ DFunLike.ext _ _ (fun x ↦ (h φ x).trans (h ψ x).symm)⟩
  intro φ
  have h3 : φ 3 = 3 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 5 ∧ finDegCount smallGamma1 y 3 = 2 → y = 3 := by decide
    exact huniq (φ 3) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h8 : φ 8 = 8 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 5 ∧ finDegCount smallGamma1 y 5 = 3 → y = 8 := by decide
    exact huniq (φ 8) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h2 : φ 2 = 2 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 4 ∧ finDegCount smallGamma1 y 3 = 0 → y = 2 := by decide
    exact huniq (φ 2) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h6 : φ 6 = 6 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 4 ∧ finDegCount smallGamma1 y 5 = 3 ∧
        finDegCount smallGamma1 y 3 = 1 → y = 6 := by decide
    exact huniq (φ 6) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide,
      by rw [finDegCount_map]; decide⟩
  have h10 : φ 10 = 10 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 3 ∧ smallGamma1.Adj 6 y → y = 10 := by decide
    exact huniq (φ 10) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h6 (by decide)⟩
  have h0 : φ 0 = 0 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 3 ∧ ¬ smallGamma1.Adj 6 y → y = 0 := by decide
    exact huniq (φ 0) ⟨by rw [finDeg_map]; decide, not_adj_of_fix φ h6 (by decide)⟩
  have h9 : φ 9 = 9 := by
    have huniq : ∀ y : Fin 11,
        smallGamma1.Adj 10 y ∧ y ≠ 3 ∧ y ≠ 6 → y = 9 := by decide
    exact huniq (φ 9) ⟨adj_of_fix φ h10 (by decide),
      ne_of_fix φ h3 (by decide), ne_of_fix φ h6 (by decide)⟩
  have h7 : φ 7 = 7 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 5 ∧ smallGamma1.Adj 9 y ∧ y ≠ 3 → y = 7 := by decide
    exact huniq (φ 7) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h9 (by decide),
      ne_of_fix φ h3 (by decide)⟩
  have h5 : φ 5 = 5 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 5 ∧ ¬ smallGamma1.Adj 9 y ∧ y ≠ 8 → y = 5 := by decide
    exact huniq (φ 5) ⟨by rw [finDeg_map]; decide, not_adj_of_fix φ h9 (by decide),
      ne_of_fix φ h8 (by decide)⟩
  have h1 : φ 1 = 1 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 4 ∧ smallGamma1.Adj 7 y ∧
        y ≠ 2 ∧ y ≠ 6 ∧ y ≠ 9 → y = 1 := by decide
    exact huniq (φ 1) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h7 (by decide),
      ne_of_fix φ h2 (by decide), ne_of_fix φ h6 (by decide), ne_of_fix φ h9 (by decide)⟩
  have h4 : φ 4 = 4 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma1 y = 4 ∧ smallGamma1.Adj 0 y ∧ y ≠ 1 → y = 4 := by decide
    exact huniq (φ 4) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h0 (by decide),
      ne_of_fix φ h1 (by decide)⟩
  intro x
  fin_cases x <;> assumption

end SmallGamma1

section SmallGamma2

private def adj2Ordered : ℕ → ℕ → Bool
  | 0, 1 | 0, 2 | 0, 4 | 0, 5 => true
  | 1, 2 | 1, 3 | 1, 6 => true
  | 2, 5 | 2, 6 | 2, 7 => true
  | 3, 5 | 3, 6 | 3, 7 | 3, 8 => true
  | 4, 5 | 4, 6 | 4, 8 => true
  | 7, 8 => true
  | _, _ => false

private def adj2 (u v : Fin 9) : Bool :=
  adj2Ordered u.1 v.1 || adj2Ordered v.1 u.1

/-- The 9-vertex rigid simple graph with 18 edges whose Day--Wade graph is two isolated
vertices. -/
def smallGamma2 : SimpleGraph (Fin 9) where
  Adj u v := adj2 u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 9, adj2 u v = true → adj2 v u = true := by decide
    exact fun u v huv ↦ h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 9, ¬ adj2 u u = true := by decide
    exact h⟩

private instance instDecidableRelSmallGamma2Adj : DecidableRel smallGamma2.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj2 u v = true))

/-- Explicit undirected edge characterization of `smallGamma2`. -/
theorem smallGamma2_adj (u v : Fin 9) :
    smallGamma2.Adj u v ↔
      let E : List (Fin 9 × Fin 9) :=
        [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (2, 5), (2, 6),
         (2, 7), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8), (7, 8)]
      (u, v) ∈ E ∨ (v, u) ∈ E := by
  have h : ∀ a b : Fin 9,
      smallGamma2.Adj a b ↔
        let E : List (Fin 9 × Fin 9) :=
          [(0, 1), (0, 2), (0, 4), (0, 5), (1, 2), (1, 3), (1, 6), (2, 5), (2, 6),
           (2, 7), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 8), (7, 8)]
        (a, b) ∈ E ∨ (b, a) ∈ E := by decide
  exact h u v

private lemma connected_deletedStar_smallGamma2_of_ne {v : Fin 9} (hv5 : v ≠ 5) (hv6 : v ≠ 6) :
    (deletedStar smallGamma2 v).Connected := by
  have hall : ∀ w : Fin 9, w ≠ 5 → w ≠ 6 → ∃ a : Fin 9, a ≠ w ∧ ¬ smallGamma2.Adj w a ∧
      ∀ x : Fin 9, x ≠ w → ¬ smallGamma2.Adj w x → x ∈ reachList smallGamma2 w a 2 := by
    decide
  exact connected_deletedStar_of_exists_anchor (hall v hv5 hv6)

private lemma smallGamma2_6_notMem_star5 : (6 : Fin 9) ∉ closedStar smallGamma2 5 := by
  rw [mem_closedStar_iff]; decide

private lemma smallGamma2_7_notMem_star5 : (7 : Fin 9) ∉ closedStar smallGamma2 5 := by
  rw [mem_closedStar_iff]; decide

private lemma smallGamma2_5_notMem_star6 : (5 : Fin 9) ∉ closedStar smallGamma2 6 := by
  rw [mem_closedStar_iff]; decide

private lemma smallGamma2_7_notMem_star6 : (7 : Fin 9) ∉ closedStar smallGamma2 6 := by
  rw [mem_closedStar_iff]; decide

private lemma smallGamma2_sep_data :
    let C5a := deletedStarComponent smallGamma2 5 smallGamma2_6_notMem_star5
    let C5b := deletedStarComponent smallGamma2 5 smallGamma2_7_notMem_star5
    let C6a := deletedStarComponent smallGamma2 6 smallGamma2_5_notMem_star6
    let C6b := deletedStarComponent smallGamma2 6 smallGamma2_7_notMem_star6
    C5a ≠ C5b ∧ (∀ C, C = C5a ∨ C = C5b) ∧
    C6a ≠ C6b ∧ (∀ C, C = C6a ∨ C = C6b) ∧
    deletedStarComponentSet smallGamma2 5 C5b = deletedStarComponentSet smallGamma2 6 C6b ∧
    (supportGraph smallGamma2 5).Adj C5a C5b ∧
    (supportGraph smallGamma2 6).Adj C6a C6b := by
  let P : Fin 9 → Bool := fun x ↦ decide (x.1 ≤ 6)
  obtain ⟨hne5, hcov5, _, hmem5b⟩ :=
    deletedStar_two_components (G := smallGamma2) (v := 5) (a := 6) (b := 7) (k := 1)
      P smallGamma2_6_notMem_star5 smallGamma2_7_notMem_star5
      (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hne6, hcov6, _, hmem6b⟩ :=
    deletedStar_two_components (G := smallGamma2) (v := 6) (a := 5) (b := 7) (k := 1)
      P smallGamma2_5_notMem_star6 smallGamma2_7_notMem_star6
      (by decide) (by decide) (by decide) (by decide)
  have h78 :
      deletedStarComponentSet smallGamma2 5
        (deletedStarComponent smallGamma2 5 smallGamma2_7_notMem_star5) =
      deletedStarComponentSet smallGamma2 6
        (deletedStarComponent smallGamma2 6 smallGamma2_7_notMem_star6) := by
    ext u
    rw [hmem5b u, hmem6b u]
    have h : ∀ x : Fin 9,
        (x ≠ 5 ∧ ¬ smallGamma2.Adj 5 x ∧ P x = false) ↔
        (x ≠ 6 ∧ ¬ smallGamma2.Adj 6 x ∧ P x = false) := by decide
    exact h u
  have hadj5 : (supportGraph smallGamma2 5).Adj
      (deletedStarComponent smallGamma2 5 smallGamma2_6_notMem_star5)
      (deletedStarComponent smallGamma2 5 smallGamma2_7_notMem_star5) := by
    rw [supportGraph_adj]
    refine ⟨hne5, Or.inr ⟨6, mem_deletedStarComponentSet_self _ _ _,
      deletedStarComponent smallGamma2 6 smallGamma2_7_notMem_star6, h78.symm⟩⟩
  have hadj6 : (supportGraph smallGamma2 6).Adj
      (deletedStarComponent smallGamma2 6 smallGamma2_5_notMem_star6)
      (deletedStarComponent smallGamma2 6 smallGamma2_7_notMem_star6) := by
    rw [supportGraph_adj]
    refine ⟨hne6, Or.inr ⟨5, mem_deletedStarComponentSet_self _ _ _,
      deletedStarComponent smallGamma2 5 smallGamma2_7_notMem_star5, h78⟩⟩
  exact ⟨hne5, hcov5, hne6, hcov6, h78, hadj5, hadj6⟩

/-- Every support graph of `smallGamma2` is acyclic. -/
theorem isAcyclic_supportGraph_smallGamma2 (v : Fin 9) :
    (supportGraph smallGamma2 v).IsAcyclic := by
  obtain ⟨hne5, hcov5, hne6, hcov6, _, _, _⟩ := smallGamma2_sep_data
  by_cases hv5 : v = 5
  · subst hv5; exact isAcyclic_of_equiv_fin2 (equivFin2OfTwo _ _ hne5 hcov5)
  · by_cases hv6 : v = 6
    · subst hv6; exact isAcyclic_of_equiv_fin2 (equivFin2OfTwo _ _ hne6 hcov6)
    · exact (supportGraph_properties_of_connected_deletedStar
        (connected_deletedStar_smallGamma2_of_ne hv5 hv6)).1

/-- The Day--Wade graph of `smallGamma2` is isomorphic to the edgeless two-vertex graph. -/
noncomputable def dayWadeGraphSmallGamma2Equiv :
    dayWadeGraph smallGamma2 ≃g (⊥ : SimpleGraph (Fin 2)) := by
  obtain ⟨_, hcov5, _, hcov6, h78, hadj5, hadj6⟩ := smallGamma2_sep_data
  let C5a := deletedStarComponent smallGamma2 5 smallGamma2_6_notMem_star5
  let C5b := deletedStarComponent smallGamma2 5 smallGamma2_7_notMem_star5
  let C6a := deletedStarComponent smallGamma2 6 smallGamma2_5_notMem_star6
  let C6b := deletedStarComponent smallGamma2 6 smallGamma2_7_notMem_star6
  let e5 : (supportGraph smallGamma2 5).edgeSet := ⟨s(C5a, C5b), hadj5⟩
  let e6 : (supportGraph smallGamma2 6).edgeSet := ⟨s(C6a, C6b), hadj6⟩
  let w5 : DayWadeVertex smallGamma2 := .typeI 5 e5
  let w6 : DayWadeVertex smallGamma2 := .typeI 6 e6
  have hcount : ∀ v : Fin 9, supportGraphComponentCount smallGamma2 v = 1 := by
    intro v
    by_cases hv5 : v = 5
    · subst hv5
      exact (supportGraphComponentCount_eq_one_iff smallGamma2 5).mpr
        (supportGraph_connected_of_two_adj hcov5 hadj5)
    · by_cases hv6 : v = 6
      · subst hv6
        exact (supportGraphComponentCount_eq_one_iff smallGamma2 6).mpr
          (supportGraph_connected_of_two_adj hcov6 hadj6)
      · exact (supportGraph_properties_of_connected_deletedStar
          (connected_deletedStar_smallGamma2_of_ne hv5 hv6)).2.2
  have hclass : ∀ x : DayWadeVertex smallGamma2, x = w5 ∨ x = w6 := by
    rintro (⟨v, e⟩ | ⟨v, i⟩)
    · by_cases hv5 : v = 5
      · subst hv5
        exact Or.inl (congrArg (DayWadeVertex.typeI 5)
          (Subtype.ext (edgeSet_eq_singleton_of_two hcov5 e)))
      · by_cases hv6 : v = 6
        · subst hv6
          exact Or.inr (congrArg (DayWadeVertex.typeI 6)
            (Subtype.ext (edgeSet_eq_singleton_of_two hcov6 e)))
        · exact False.elim (not_edge_of_no_adj
            (supportGraph_properties_of_connected_deletedStar
              (connected_deletedStar_smallGamma2_of_ne hv5 hv6)).2.1 e)
    · exfalso
      have hi := i.isLt
      have hc := hcount v
      omega
  have hobs : IsDayWadeSILObstruction smallGamma2 5 e5 6 e6 := by
    rw [isDayWadeSILObstruction_iff]
    refine ⟨by decide, by decide, ?_, C5b, C6b, h78, rfl, rfl⟩
    rw [isSILPair_iff_exists_common_deletedStarComponentSet]
    exact ⟨by decide, by decide, C5b, C6b, h78⟩
  exact
    { toFun := fun
        | .typeI v _ => if v = 5 then 0 else 1
        | .typeII v i => False.elim (by have hi := i.isLt; have hc := hcount v; omega)
      invFun := fun i ↦ if i = 0 then w5 else w6
      left_inv := fun x ↦ by
        rcases hclass x with rfl | rfl <;> simp [w5, w6]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [w5, w6]
      map_rel_iff' := by
        intro x y
        simp only [bot_adj, false_iff]
        intro hadj
        rcases hclass x with rfl | rfl <;> rcases hclass y with rfl | rfl
        · exact hadj.ne rfl
        · exact ((dayWadeGraph_adj_typeI_typeI.mp hadj).2) hobs
        · exact ((dayWadeGraph_adj_typeI_typeI.mp hadj).2) hobs.symm
        · exact hadj.ne rfl }

/-- `smallGamma2` has no transvections. -/
theorem hasNoTransvections_smallGamma2 : HasNoTransvections smallGamma2 :=
  hasNoTransvections_of_witness (by decide)

/-- `smallGamma2` has no nontrivial graph automorphisms. -/
theorem subsingleton_aut_smallGamma2 : Subsingleton (smallGamma2 ≃g smallGamma2) := by
  suffices h : ∀ φ : smallGamma2 ≃g smallGamma2, ∀ x : Fin 9, φ x = x from
    ⟨fun φ ψ ↦ DFunLike.ext _ _ (fun x ↦ (h φ x).trans (h ψ x).symm)⟩
  intro φ
  have h7 : φ 7 = 7 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 3 ∧ finDegCount smallGamma2 y 5 = 2 → y = 7 := by decide
    exact huniq (φ 7) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h8 : φ 8 = 8 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 3 ∧ finDegCount smallGamma2 y 5 = 1 → y = 8 := by decide
    exact huniq (φ 8) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h2 : φ 2 = 2 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 5 ∧ finDegCount smallGamma2 y 3 = 1 → y = 2 := by decide
    exact huniq (φ 2) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h3 : φ 3 = 3 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 5 ∧ finDegCount smallGamma2 y 3 = 2 → y = 3 := by decide
    exact huniq (φ 3) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h4 : φ 4 = 4 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 4 ∧ finDegCount smallGamma2 y 3 = 1 → y = 4 := by decide
    exact huniq (φ 4) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h0 : φ 0 = 0 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 4 ∧ finDegCount smallGamma2 y 5 = 1 → y = 0 := by decide
    exact huniq (φ 0) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h1 : φ 1 = 1 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 4 ∧ ¬ smallGamma2.Adj 4 y ∧ y ≠ 4 → y = 1 := by decide
    exact huniq (φ 1) ⟨by rw [finDeg_map]; decide, not_adj_of_fix φ h4 (by decide),
      ne_of_fix φ h4 (by decide)⟩
  have h5 : φ 5 = 5 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 4 ∧ smallGamma2.Adj 0 y ∧ smallGamma2.Adj 4 y → y = 5 := by
      decide
    exact huniq (φ 5) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h0 (by decide),
      adj_of_fix φ h4 (by decide)⟩
  have h6 : φ 6 = 6 := by
    have huniq : ∀ y : Fin 9,
        finDeg smallGamma2 y = 4 ∧ y ≠ 0 ∧ ¬ smallGamma2.Adj 0 y ∧
        smallGamma2.Adj 4 y → y = 6 := by decide
    exact huniq (φ 6) ⟨by rw [finDeg_map]; decide, ne_of_fix φ h0 (by decide),
      not_adj_of_fix φ h0 (by decide), adj_of_fix φ h4 (by decide)⟩
  intro x
  fin_cases x <;> assumption

end SmallGamma2

section SmallGamma3

private def adj3Ordered : ℕ → ℕ → Bool
  | 0, 1 | 0, 2 | 0, 4 | 0, 5 => true
  | 1, 3 | 1, 4 | 1, 6 => true
  | 2, 3 | 2, 7 => true
  | 3, 4 | 3, 7 | 3, 8 | 3, 9 => true
  | 4, 5 | 4, 8 => true
  | 5, 7 | 5, 8 | 5, 10 => true
  | 6, 7 | 6, 8 | 6, 10 => true
  | 7, 8 => true
  | 9, 10 => true
  | _, _ => false

private def adj3 (u v : Fin 11) : Bool :=
  adj3Ordered u.1 v.1 || adj3Ordered v.1 u.1

/-- The 11-vertex rigid simple graph with 23 edges whose Day--Wade graph is a single edge
(`⊤ : SimpleGraph (Fin 2)`). -/
def smallGamma3 : SimpleGraph (Fin 11) where
  Adj u v := adj3 u v = true
  symm := ⟨by
    have h : ∀ u v : Fin 11, adj3 u v = true → adj3 v u = true := by decide
    exact fun u v huv ↦ h u v huv⟩
  loopless := ⟨by
    have h : ∀ u : Fin 11, ¬ adj3 u u = true := by decide
    exact h⟩

private instance instDecidableRelSmallGamma3Adj : DecidableRel smallGamma3.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (adj3 u v = true))

/-- Explicit undirected edge characterization of `smallGamma3`. -/
theorem smallGamma3_adj (u v : Fin 11) :
    smallGamma3.Adj u v ↔
      let E : List (Fin 11 × Fin 11) :=
        [(0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 6), (2, 3), (2, 7),
         (3, 4), (3, 7), (3, 8), (3, 9), (4, 5), (4, 8), (5, 7), (5, 8), (5, 10),
         (6, 7), (6, 8), (6, 10), (7, 8), (9, 10)]
      (u, v) ∈ E ∨ (v, u) ∈ E := by
  have h : ∀ a b : Fin 11,
      smallGamma3.Adj a b ↔
        let E : List (Fin 11 × Fin 11) :=
          [(0, 1), (0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 6), (2, 3), (2, 7),
           (3, 4), (3, 7), (3, 8), (3, 9), (4, 5), (4, 8), (5, 7), (5, 8), (5, 10),
           (6, 7), (6, 8), (6, 10), (7, 8), (9, 10)]
        (a, b) ∈ E ∨ (b, a) ∈ E := by decide
  exact h u v

private lemma connected_deletedStar_smallGamma3_of_ne {v : Fin 11} (hv7 : v ≠ 7) (hv8 : v ≠ 8) :
    (deletedStar smallGamma3 v).Connected := by
  have hall : ∀ w : Fin 11, w ≠ 7 → w ≠ 8 → ∃ a : Fin 11, a ≠ w ∧ ¬ smallGamma3.Adj w a ∧
      ∀ x : Fin 11, x ≠ w → ¬ smallGamma3.Adj w x → x ∈ reachList smallGamma3 w a 4 := by
    decide
  exact connected_deletedStar_of_exists_anchor (hall v hv7 hv8)

private lemma smallGamma3_seven_props :
    (supportGraph smallGamma3 7).IsAcyclic ∧
    (∀ A B, ¬ (supportGraph smallGamma3 7).Adj A B) ∧
    supportGraphComponentCount smallGamma3 7 = 2 := by
  have h0 : (0 : Fin 11) ∉ closedStar smallGamma3 7 := by
    rw [mem_closedStar_iff]; decide
  have h9 : (9 : Fin 11) ∉ closedStar smallGamma3 7 := by
    rw [mem_closedStar_iff]; decide
  let P : Fin 11 → Bool := fun x ↦ decide (x.1 ≤ 4)
  obtain ⟨hne, hcov, _, _⟩ :=
    deletedStar_two_components (G := smallGamma3) (v := 7) (a := 0) (b := 9) (k := 1)
      P h0 h9 (by decide) (by decide) (by decide) (by decide)
  have hnoEdge : ∀ A B, ¬ (supportGraph smallGamma3 7).Adj A B :=
    not_supportGraph_adj_of_connected_deletedStar fun w hw ↦
      connected_deletedStar_smallGamma3_of_ne
        (fun h ↦ hw (h ▸ self_mem_closedStar smallGamma3 7))
        (fun h ↦ hw (mem_closedStar_iff.mpr (Or.inr (h ▸ (by decide : smallGamma3.Adj 7 8)))))
  refine ⟨isAcyclic_of_equiv_fin2 (equivFin2OfTwo _ _ hne hcov), hnoEdge,
    supportGraphComponentCount_eq_two_of_edgeless hne hcov hnoEdge⟩

private lemma smallGamma3_eight_props :
    (supportGraph smallGamma3 8).IsAcyclic ∧
    (∀ A B, ¬ (supportGraph smallGamma3 8).Adj A B) ∧
    supportGraphComponentCount smallGamma3 8 = 2 := by
  have h0 : (0 : Fin 11) ∉ closedStar smallGamma3 8 := by
    rw [mem_closedStar_iff]; decide
  have h9 : (9 : Fin 11) ∉ closedStar smallGamma3 8 := by
    rw [mem_closedStar_iff]; decide
  let P : Fin 11 → Bool := fun x ↦ decide (x.1 ≤ 2)
  obtain ⟨hne, hcov, _, _⟩ :=
    deletedStar_two_components (G := smallGamma3) (v := 8) (a := 0) (b := 9) (k := 1)
      P h0 h9 (by decide) (by decide) (by decide) (by decide)
  have hnoEdge : ∀ A B, ¬ (supportGraph smallGamma3 8).Adj A B :=
    not_supportGraph_adj_of_connected_deletedStar fun w hw ↦
      connected_deletedStar_smallGamma3_of_ne
        (fun h ↦ hw (mem_closedStar_iff.mpr (Or.inr (h ▸ (by decide : smallGamma3.Adj 8 7)))))
        (fun h ↦ hw (h ▸ self_mem_closedStar smallGamma3 8))
  refine ⟨isAcyclic_of_equiv_fin2 (equivFin2OfTwo _ _ hne hcov), hnoEdge,
    supportGraphComponentCount_eq_two_of_edgeless hne hcov hnoEdge⟩

/-- Every support graph of `smallGamma3` is acyclic. -/
theorem isAcyclic_supportGraph_smallGamma3 (v : Fin 11) :
    (supportGraph smallGamma3 v).IsAcyclic := by
  by_cases hv7 : v = 7
  · subst hv7; exact smallGamma3_seven_props.1
  · by_cases hv8 : v = 8
    · subst hv8; exact smallGamma3_eight_props.1
    · exact (supportGraph_properties_of_connected_deletedStar
        (connected_deletedStar_smallGamma3_of_ne hv7 hv8)).1

/-- The Day--Wade graph of `smallGamma3` is isomorphic to the complete two-vertex graph. -/
noncomputable def dayWadeGraphSmallGamma3Equiv :
    dayWadeGraph smallGamma3 ≃g (⊤ : SimpleGraph (Fin 2)) := by
  have hcount7 : supportGraphComponentCount smallGamma3 7 = 2 := smallGamma3_seven_props.2.2
  have hcount8 : supportGraphComponentCount smallGamma3 8 = 2 := smallGamma3_eight_props.2.2
  have hnoEdge : ∀ v : Fin 11, ∀ A B, ¬ (supportGraph smallGamma3 v).Adj A B := by
    intro v
    by_cases hv7 : v = 7
    · subst hv7; exact smallGamma3_seven_props.2.1
    · by_cases hv8 : v = 8
      · subst hv8; exact smallGamma3_eight_props.2.1
      · exact (supportGraph_properties_of_connected_deletedStar
          (connected_deletedStar_smallGamma3_of_ne hv7 hv8)).2.1
  have hcount_ne : ∀ v : Fin 11, v ≠ 7 → v ≠ 8 → supportGraphComponentCount smallGamma3 v = 1 :=
    fun v hv7 hv8 ↦ (supportGraph_properties_of_connected_deletedStar
      (connected_deletedStar_smallGamma3_of_ne hv7 hv8)).2.2
  let u7 : DayWadeVertex smallGamma3 := .typeII 7 ⟨0, by omega⟩
  let u8 : DayWadeVertex smallGamma3 := .typeII 8 ⟨0, by omega⟩
  have hclass : ∀ x : DayWadeVertex smallGamma3, x = u7 ∨ x = u8 := by
    rintro (⟨v, e⟩ | ⟨v, i⟩)
    · exact False.elim (not_edge_of_no_adj (hnoEdge v) e)
    · by_cases hv7 : v = 7
      · subst hv7
        have hi : i = ⟨0, by omega⟩ := by ext; have := i.2; omega
        exact Or.inl (by rw [hi])
      · by_cases hv8 : v = 8
        · subst hv8
          have hi : i = ⟨0, by omega⟩ := by ext; have := i.2; omega
          exact Or.inr (by rw [hi])
        · exfalso
          have hi := i.isLt
          have hc := hcount_ne v hv7 hv8
          omega
  have hu78 : u7 ≠ u8 := by
    intro h
    have h78 : (7 : Fin 11) = 8 := by
      simpa [u7, u8, dayWadeVertexBase] using congrArg dayWadeVertexBase h
    exact absurd h78 (by decide)
  exact
    { toFun := fun
        | .typeI v e => False.elim (not_edge_of_no_adj (hnoEdge v) e)
        | .typeII v _ => if v = 7 then 0 else 1
      invFun := fun i ↦ if i = 0 then u7 else u8
      left_inv := fun x ↦ by
        rcases hclass x with rfl | rfl <;> simp [u7, u8]
      right_inv := fun i ↦ by
        fin_cases i <;> simp [u7, u8]
      map_rel_iff' := by
        intro x y
        rcases hclass x with rfl | rfl <;> rcases hclass y with rfl | rfl
        · simp [u7]
        · simp [u7, u8, hu78]
        · simp [u7, u8, hu78.symm]
        · simp [u8] }

/-- `smallGamma3` has no transvections. -/
theorem hasNoTransvections_smallGamma3 : HasNoTransvections smallGamma3 :=
  hasNoTransvections_of_witness (by decide)

/-- `smallGamma3` has no nontrivial graph automorphisms. -/
theorem subsingleton_aut_smallGamma3 : Subsingleton (smallGamma3 ≃g smallGamma3) := by
  suffices h : ∀ φ : smallGamma3 ≃g smallGamma3, ∀ x : Fin 11, φ x = x from
    ⟨fun φ ψ ↦ DFunLike.ext _ _ (fun x ↦ (h φ x).trans (h ψ x).symm)⟩
  intro φ
  have h9 : φ 9 = 9 := by
    have huniq : ∀ y : Fin 11, finDeg smallGamma3 y = 2 → y = 9 := by decide
    exact huniq (φ 9) (by rw [finDeg_map]; decide)
  have h3 : φ 3 = 3 := by
    have huniq : ∀ y : Fin 11, finDeg smallGamma3 y = 6 → y = 3 := by decide
    exact huniq (φ 3) (by rw [finDeg_map]; decide)
  have h10 : φ 10 = 10 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 3 ∧ smallGamma3.Adj 9 y → y = 10 := by decide
    exact huniq (φ 10) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h9 (by decide)⟩
  have h2 : φ 2 = 2 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 3 ∧ ¬ smallGamma3.Adj 9 y → y = 2 := by decide
    exact huniq (φ 2) ⟨by rw [finDeg_map]; decide, not_adj_of_fix φ h9 (by decide)⟩
  have h7 : φ 7 = 7 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 5 ∧ smallGamma3.Adj 2 y → y = 7 := by decide
    exact huniq (φ 7) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h2 (by decide)⟩
  have h5 : φ 5 = 5 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 5 ∧ smallGamma3.Adj 10 y → y = 5 := by decide
    exact huniq (φ 5) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h10 (by decide)⟩
  have h4 : φ 4 = 4 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 5 ∧ finDegCount smallGamma3 y 4 = 2 → y = 4 := by decide
    exact huniq (φ 4) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide⟩
  have h8 : φ 8 = 8 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 5 ∧ finDegCount smallGamma3 y 3 = 0 ∧
        finDegCount smallGamma3 y 4 = 1 → y = 8 := by decide
    exact huniq (φ 8) ⟨by rw [finDeg_map]; decide, by rw [finDegCount_map]; decide,
      by rw [finDegCount_map]; decide⟩
  have h1 : φ 1 = 1 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 4 ∧ smallGamma3.Adj 3 y → y = 1 := by decide
    exact huniq (φ 1) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h3 (by decide)⟩
  have h0 : φ 0 = 0 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 4 ∧ smallGamma3.Adj 2 y → y = 0 := by decide
    exact huniq (φ 0) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h2 (by decide)⟩
  have h6 : φ 6 = 6 := by
    have huniq : ∀ y : Fin 11,
        finDeg smallGamma3 y = 4 ∧ smallGamma3.Adj 10 y → y = 6 := by decide
    exact huniq (φ 6) ⟨by rw [finDeg_map]; decide, adj_of_fix φ h10 (by decide)⟩
  intro x
  fin_cases x <;> assumption

end SmallGamma3

section EmptyGraphAndUnified

/-- Every support graph of the one-vertex complete graph `⊤ : SimpleGraph (Fin 1)` is acyclic. -/
theorem isAcyclic_supportGraph_top_fin1 (v : Fin 1) :
    (supportGraph (⊤ : SimpleGraph (Fin 1)) v).IsAcyclic :=
  fun C _ _ ↦ (isEmpty_deletedStarComponent_top (Fin 1) v).elim C

/-- The Day--Wade graph of `⊤ : SimpleGraph (Fin 1)` is isomorphic to the empty graph
`⊥ : SimpleGraph (Fin 0)`. -/
def dayWadeGraphTopFin1Equiv :
    dayWadeGraph (⊤ : SimpleGraph (Fin 1)) ≃g (⊥ : SimpleGraph (Fin 0)) :=
  have : IsEmpty (DayWadeVertex (⊤ : SimpleGraph (Fin 1))) := isEmpty_dayWadeVertex_top (Fin 1)
  { toEquiv := Equiv.equivOfIsEmpty _ _
    map_rel_iff' := fun {x} _ ↦ (isEmpty_dayWadeVertex_top (Fin 1)).elim x }

/-- The one-vertex complete graph `⊤ : SimpleGraph (Fin 1)` has no transvections. -/
theorem hasNoTransvections_top_fin1 :
    HasNoTransvections (⊤ : SimpleGraph (Fin 1)) := by
  rw [hasNoTransvections_iff]
  intro v w _
  exact Subsingleton.elim v w

/-- The one-vertex complete graph `⊤ : SimpleGraph (Fin 1)` has no nontrivial automorphisms. -/
theorem subsingleton_aut_top_fin1 :
    Subsingleton ((⊤ : SimpleGraph (Fin 1)) ≃g (⊤ : SimpleGraph (Fin 1))) :=
  ⟨fun _ _ ↦ DFunLike.ext _ _ (fun _ ↦ Subsingleton.elim _ _)⟩

/-- Every simple graph `Λ` on `Fin n` with `n < 3` is realized as the Day--Wade graph of a finite
rigid simple graph `Γ` with acyclic support graphs and no transvections. -/
theorem exists_rigid_realization_of_lt_three {n : ℕ} (hn : n < 3)
    (Λ : SimpleGraph (Fin n)) :
    ∃ (m : ℕ) (Γ : SimpleGraph (Fin m)),
      (∀ v, (supportGraph Γ v).IsAcyclic) ∧
      Nonempty (dayWadeGraph Γ ≃g Λ) ∧
      HasNoTransvections Γ ∧
      Subsingleton (Γ ≃g Γ) := by
  match n with
  | 0 =>
    have hΛ : Λ = ⊥ := by ext x; exact Fin.elim0 x
    subst hΛ
    exact ⟨1, ⊤, isAcyclic_supportGraph_top_fin1, ⟨dayWadeGraphTopFin1Equiv⟩,
      hasNoTransvections_top_fin1, subsingleton_aut_top_fin1⟩
  | 1 =>
    have hΛ : Λ = ⊥ := by
      ext x y
      simp [Subsingleton.elim x y]
    subst hΛ
    exact ⟨11, smallGamma1, isAcyclic_supportGraph_smallGamma1, ⟨dayWadeGraphSmallGamma1Equiv⟩,
      hasNoTransvections_smallGamma1, subsingleton_aut_smallGamma1⟩
  | 2 =>
    by_cases h01 : Λ.Adj 0 1
    · have hΛ : Λ = ⊤ := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [h01, h01.symm]
      subst hΛ
      exact ⟨11, smallGamma3, isAcyclic_supportGraph_smallGamma3, ⟨dayWadeGraphSmallGamma3Equiv⟩,
        hasNoTransvections_smallGamma3, subsingleton_aut_smallGamma3⟩
    · have h10 : ¬ Λ.Adj 1 0 := fun h ↦ h01 h.symm
      have hΛ : Λ = ⊥ := by
        ext x y
        fin_cases x <;> fin_cases y <;> simp [h01, h10]
      subst hΛ
      exact ⟨9, smallGamma2, isAcyclic_supportGraph_smallGamma2, ⟨dayWadeGraphSmallGamma2Equiv⟩,
        hasNoTransvections_smallGamma2, subsingleton_aut_smallGamma2⟩
  | k + 3 => omega

end EmptyGraphAndUnified

end Papers.arxiv_2209_02033

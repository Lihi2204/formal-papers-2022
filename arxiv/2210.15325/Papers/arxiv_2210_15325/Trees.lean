module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Manuel, Boštjan Brešar, Sandi Klavžar,
   "Geodesic packing in graphs", arXiv:2210.15325v3, https://arxiv.org/abs/2210.15325. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeSmoothing
public import Papers.arxiv_2210_15325.Defs

/-!
# Geodesic Packing in Graphs: Trees and Degree-Two Smoothing

This module formalizes Section 3 (Lemma 3.1 / `lem:treesmoothing`, Figure 1 / `fig:CounterExSM`,
Lemma 3.2 / `lem:treetransversal`, Lemma 3.3 / `lem:treepacking`, and Theorem 3.4 /
`thm:treeequality`) of *Geodesic packing in graphs* (Manuel, Brešar, Klavžar,
`arXiv:2210.15325v3`) under standard Lean axioms:

1. **Degree-two smoothing invariance on trees (`lem:treesmoothing`)**:
   `geodesicPackingNum_suppressDegTwo_of_isTree`, showing `T.suppressDegTwo.geodesicPackingNum =
   T.geodesicPackingNum` for every finite tree `T`.
2. **Non-tree counterexample (`fig:CounterExSM`)**: `counterExSmGraph` on `Fin 13` and its smoothed
   `9`-vertex graph `counterExSmSmoothedGraph` (`counterExSmSmoothIso`), proving
   `counterExSmGraph.geodesicPackingNum = 4` and `counterExSmGraph.suppressDegTwo.geodesicPackingNum
   = 3`.
3. **End-support reduction and `K₂` base cases (`lem:treetransversal`, `lem:treepacking`)**:
   `geodesicTransversalNum_eraseEndSupport`, `geodesicPackingNum_eraseEndSupport`, and `K₁`/`K₂`
   evaluations.
4. **Min-max equality on trees (`thm:treeequality`)**:
   `geodesicPackingNum_eq_geodesicTransversalNum_of_isTree`, proving `T.geodesicPackingNum =
   T.geodesicTransversalNum` for every finite tree `T`.
-/

public section

namespace Papers.arxiv_2210_15325

open SimpleGraph

/-! ### 1. Degree-Two Smoothing Invariance on Trees (`lem:treesmoothing`) -/

section TreeSmoothing

private lemma two_le_card_nonDegTwo_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : 2 ≤ Nat.card V) :
    2 ≤ Nat.card {v : V | (T.neighborSet v).ncard ≠ 2} := by
  have _ : Nonempty V := hT.connected.nonempty
  obtain ⟨u, v, p, hp⟩ := T.exists_isMaximalGeodesic_of_nonempty
  obtain ⟨_, hu, hv, huv⟩ := (hT.isMaximalGeodesic_iff_isLeaf h2 p).mp hp
  have hu2 : (T.neighborSet u).ncard ≠ 2 := by
    rw [isLeaf_iff_ncard_neighborSet_eq_one.mp hu]; decide
  have hv2 : (T.neighborSet v).ncard ≠ 2 := by
    rw [isLeaf_iff_ncard_neighborSet_eq_one.mp hv]; decide
  exact Finite.one_lt_card_iff_nontrivial.mpr
    ⟨⟨⟨u, hu2⟩, ⟨v, hv2⟩, fun h ↦ huv (congrArg Subtype.val h)⟩⟩

/-- **Lemma `lem:treesmoothing`**: smoothing all degree-`2` vertices of a finite tree `T`
preserves its geodesic packing number. -/
theorem geodesicPackingNum_suppressDegTwo_of_isTree {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) :
    T.suppressDegTwo.geodesicPackingNum = T.geodesicPackingNum := by
  classical
  have _ : Nonempty V := hT.connected.nonempty
  rcases le_or_gt (Nat.card V) 1 with h1 | h2
  · have hss : Subsingleton V := Finite.card_le_one_iff_subsingleton.mp h1
    have hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2 := fun v ↦ by
      have hempty : T.neighborSet v = ∅ := by
        ext w; simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hvw; exact T.ne_of_adj hvw (Subsingleton.elim v w)
      rw [hempty, Set.ncard_empty]; decide
    exact (hT.suppressDegTwoIsoOfNoDegTwo hdeg2).geodesicPackingNum_eq
  · have h2V : 2 ≤ Nat.card V := h2
    let V' := {v : V | (T.neighborSet v).ncard ≠ 2}
    let T' := T.suppressDegTwo
    have hT' : T'.IsTree := hT.isTree_suppressDegTwo
    have h2V' : 2 ≤ Nat.card V' := two_le_card_nonDegTwo_of_isTree hT h2V
    refine le_antisymm ?_ ?_
    · obtain ⟨ℱ', hℱ'card, hℱ'⟩ := T'.exists_finset_card_eq_geodesicPackingNum
      let f : {q // q ∈ ℱ'} → Σ x y : V, T.Walk x y := fun ⟨q, _⟩ ↦
        ⟨q.1.1, q.2.1.1, hT.uniquePath q.1.1 q.2.1.1⟩
      have hf_inj : Function.Injective f := by
        rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
        by_contra hne
        have hqne : q₁ ≠ q₂ := fun h ↦ hne (Subtype.ext h)
        have hx : q₁.1 = q₂.1 := Subtype.ext (congrArg Sigma.fst heq)
        exact hℱ'.2 hq₁ hq₂ hqne q₁.1 q₁.2.2.start_mem_support
          (by rw [hx]; exact q₂.2.2.start_mem_support)
      let ℱ : Finset (Σ x y : V, T.Walk x y) := ℱ'.attach.map ⟨f, hf_inj⟩
      have hpack : T.IsGeodesicPacking (ℱ : Set _) := by
        refine ⟨?_, ?_⟩
        · intro p hp
          simp only [ℱ, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hp
          obtain ⟨q, hq, rfl⟩ := hp
          obtain ⟨_, hq1, hq2, hqne⟩ :=
            (hT'.isMaximalGeodesic_iff_isLeaf h2V' q.2.2).mp (hℱ'.1 q hq)
          exact hT.isMaximalGeodesic_uniquePath_of_isLeaf
            ((hT.isLeaf_suppressDegTwo_iff q.1).mp hq1)
            ((hT.isLeaf_suppressDegTwo_iff q.2.1).mp hq2) (fun h ↦ hqne (Subtype.ext h))
        · intro p₁ hp₁ p₂ hp₂ hpne w hw₁ hw₂
          simp only [ℱ, Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hp₁ hp₂
          obtain ⟨q₁, hq₁, rfl⟩ := hp₁
          obtain ⟨q₂, hq₂, rfl⟩ := hp₂
          have hqne : q₁ ≠ q₂ := fun h ↦ hpne (by subst h; rfl)
          have hq₁_path := (hT'.isMaximalGeodesic_iff_isLeaf h2V' q₁.2.2).mp (hℱ'.1 q₁ hq₁)
          have hq₂_path := (hT'.isMaximalGeodesic_iff_isLeaf h2V' q₂.2.2).mp (hℱ'.1 q₂ hq₂)
          have hdisj : ∀ z, z ∈ (hT'.uniquePath q₁.1 q₁.2.1).support →
              z ∉ (hT'.uniquePath q₂.1 q₂.2.1).support := by
            rw [← hT'.uniquePath_eq_of_isPath hq₁_path.1,
              ← hT'.uniquePath_eq_of_isPath hq₂_path.1]
            exact hℱ'.2 hq₁ hq₂ hqne
          exact hT.disjoint_uniquePath_of_suppressDegTwo hdisj w hw₁ hw₂
      have hcard : ℱ.card = ℱ'.card := by rw [Finset.card_map, Finset.card_attach]
      exact hℱ'card ▸ hcard ▸ T.card_le_geodesicPackingNum hpack
    · obtain ⟨ℱ, hℱcard, hℱ⟩ := T.exists_finset_card_eq_geodesicPackingNum
      have hleaf_mem : ∀ q ∈ ℱ, (T.neighborSet q.1).ncard ≠ 2 ∧ (T.neighborSet q.2.1).ncard ≠ 2 :=
        fun q hq ↦ by
          obtain ⟨_, hq1, hq2, _⟩ := (hT.isMaximalGeodesic_iff_isLeaf h2V q.2.2).mp (hℱ.1 q hq)
          exact ⟨by rw [isLeaf_iff_ncard_neighborSet_eq_one.mp hq1]; decide,
            by rw [isLeaf_iff_ncard_neighborSet_eq_one.mp hq2]; decide⟩
      let g : {q // q ∈ ℱ} → Σ x y : V', T'.Walk x y := fun ⟨q, hq⟩ ↦
        ⟨⟨q.1, (hleaf_mem q hq).1⟩, ⟨q.2.1, (hleaf_mem q hq).2⟩,
          hT'.uniquePath ⟨q.1, (hleaf_mem q hq).1⟩ ⟨q.2.1, (hleaf_mem q hq).2⟩⟩
      have hg_inj : Function.Injective g := by
        rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
        by_contra hne
        have hqne : q₁ ≠ q₂ := fun h ↦ hne (Subtype.ext h)
        have hx : q₁.1 = q₂.1 := congrArg (fun z ↦ z.1.1) heq
        exact hℱ.2 hq₁ hq₂ hqne q₁.1 q₁.2.2.start_mem_support
          (by rw [hx]; exact q₂.2.2.start_mem_support)
      let ℱ' : Finset (Σ x y : V', T'.Walk x y) := ℱ.attach.map ⟨g, hg_inj⟩
      have hpack' : T'.IsGeodesicPacking (ℱ' : Set _) := by
        refine ⟨?_, ?_⟩
        · intro q' hq'
          simp only [ℱ', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hq'
          obtain ⟨q, hq, rfl⟩ := hq'
          obtain ⟨_, hq1, hq2, hqne⟩ := (hT.isMaximalGeodesic_iff_isLeaf h2V q.2.2).mp (hℱ.1 q hq)
          exact hT'.isMaximalGeodesic_uniquePath_of_isLeaf
            ((hT.isLeaf_suppressDegTwo_iff _).mpr hq1)
            ((hT.isLeaf_suppressDegTwo_iff _).mpr hq2)
            (fun h ↦ hqne (congrArg Subtype.val h))
        · intro p₁ hp₁ p₂ hp₂ hpne w hw₁ hw₂
          simp only [ℱ', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
            Subtype.exists] at hp₁ hp₂
          obtain ⟨q₁, hq₁, rfl⟩ := hp₁
          obtain ⟨q₂, hq₂, rfl⟩ := hp₂
          have hqne : q₁ ≠ q₂ := fun h ↦ hpne (by subst h; rfl)
          have hq₁_path := (hT.isMaximalGeodesic_iff_isLeaf h2V q₁.2.2).mp (hℱ.1 q₁ hq₁)
          have hq₂_path := (hT.isMaximalGeodesic_iff_isLeaf h2V q₂.2.2).mp (hℱ.1 q₂ hq₂)
          have hw₁' : w.1 ∈ q₁.2.2.support := by
            rw [hT.uniquePath_eq_of_isPath hq₁_path.1]
            exact hT.support_uniquePath_suppressDegTwo_subset w hw₁
          have hw₂' : w.1 ∈ q₂.2.2.support := by
            rw [hT.uniquePath_eq_of_isPath hq₂_path.1]
            exact hT.support_uniquePath_suppressDegTwo_subset w hw₂
          exact hℱ.2 hq₁ hq₂ hqne w.1 hw₁' hw₂'
      have hcard' : ℱ'.card = ℱ.card := by rw [Finset.card_map, Finset.card_attach]
      exact hℱcard ▸ hcard' ▸ T'.card_le_geodesicPackingNum hpack'

end TreeSmoothing

/-! ### 2. Non-Tree Counterexample (`fig:CounterExSM`) -/

section CounterExSM

private def counterExSmAdj (a b : Fin 13) : Bool :=
  (a == 0 && b == 2) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 3 && b == 4) || (a == 4 && b == 5) || (a == 5 && b == 6) ||
  (a == 6 && b == 7) || (a == 7 && b == 10) || (a == 10 && b == 2) ||
  (a == 10 && b == 12) || (a == 10 && b == 11) || (a == 7 && b == 9) ||
  (a == 7 && b == 8)

/-- The `13`-vertex graph from Figure `fig:CounterExSM` (with `0`-indexed vertices `i ↦ i - 1`
from the TikZ source), having `gpack(G) = 4` and `gpack(SM(G)) = 3`. -/
def counterExSmGraph : SimpleGraph (Fin 13) where
  Adj a b := (counterExSmAdj a b || counterExSmAdj b a) = true
  symm := ⟨fun _ _ h ↦ by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all [counterExSmAdj]⟩

/-- Definitional expansion of `counterExSmGraph`. -/
theorem counterExSmGraph_def (a b : Fin 13) :
    counterExSmGraph.Adj a b ↔
      s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
      s(a, b) = s(3, 4) ∨ s(a, b) = s(4, 5) ∨ s(a, b) = s(5, 6) ∨
      s(a, b) = s(6, 7) ∨ s(a, b) = s(7, 10) ∨ s(a, b) = s(10, 2) ∨
      s(a, b) = s(10, 12) ∨ s(a, b) = s(10, 11) ∨ s(a, b) = s(7, 9) ∨
      s(a, b) = s(7, 8) := by
  change (counterExSmAdj a b || counterExSmAdj b a) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

private instance instDecidableRelCounterExSmGraphAdj : DecidableRel counterExSmGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((counterExSmAdj a b || counterExSmAdj b a) = true))

private def counterExSmSmoothedAdj (a b : Fin 9) : Bool :=
  (a == 0 && b == 2) || (a == 1 && b == 2) || (a == 2 && b == 3) ||
  (a == 2 && b == 6) || (a == 3 && b == 6) || (a == 3 && b == 4) ||
  (a == 3 && b == 5) || (a == 6 && b == 7) || (a == 6 && b == 8)

/-- The `9`-vertex smoothed graph `SM(G)` from Figure `fig:CounterExSM` (with `0`-indexed vertices
`i ↦ i - 1` from the second diagram of the TikZ source). -/
def counterExSmSmoothedGraph : SimpleGraph (Fin 9) where
  Adj a b := (counterExSmSmoothedAdj a b || counterExSmSmoothedAdj b a) = true
  symm := ⟨fun _ _ h ↦ by simpa [Bool.or_comm] using h⟩
  loopless := ⟨fun a h ↦ by fin_cases a <;> simp_all [counterExSmSmoothedAdj]⟩

/-- Definitional expansion of `counterExSmSmoothedGraph`. -/
theorem counterExSmSmoothedGraph_def (a b : Fin 9) :
    counterExSmSmoothedGraph.Adj a b ↔
      s(a, b) = s(0, 2) ∨ s(a, b) = s(1, 2) ∨ s(a, b) = s(2, 3) ∨
      s(a, b) = s(2, 6) ∨ s(a, b) = s(3, 6) ∨ s(a, b) = s(3, 4) ∨
      s(a, b) = s(3, 5) ∨ s(a, b) = s(6, 7) ∨ s(a, b) = s(6, 8) := by
  change (counterExSmSmoothedAdj a b || counterExSmSmoothedAdj b a) = true ↔ _
  fin_cases a <;> fin_cases b <;> decide

private instance instDecidableRelCounterExSmSmoothedGraphAdj :
    DecidableRel counterExSmSmoothedGraph.Adj :=
  fun a b ↦
    inferInstanceAs (Decidable ((counterExSmSmoothedAdj a b || counterExSmSmoothedAdj b a) = true))

private lemma ncard_neighborSet_counterExSmGraph (v : Fin 13) :
    (counterExSmGraph.neighborSet v).ncard =
      if v = 3 ∨ v = 4 ∨ v = 5 ∨ v = 6 then 2
      else if v = 2 ∨ v = 7 ∨ v = 10 then 4 else 1 := by
  rw [← SimpleGraph.coe_neighborFinset, Set.ncard_coe_finset]
  fin_cases v <;> decide

private lemma not_deg_two_counterExSmGraph_iff (v : Fin 13) :
    (counterExSmGraph.neighborSet v).ncard ≠ 2 ↔ v ≠ 3 ∧ v ≠ 4 ∧ v ≠ 5 ∧ v ≠ 6 := by
  rw [ncard_neighborSet_counterExSmGraph]
  fin_cases v <;> decide

private def counterExSmToFin9 : Fin 13 → Fin 9
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 7 => 6
  | 8 => 8
  | 9 => 7
  | 10 => 3
  | 11 => 5
  | 12 => 4
  | _ => 0

private def counterExSmOfFin9 : Fin 9 → Fin 13
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 10
  | 4 => 12
  | 5 => 11
  | 6 => 7
  | 7 => 9
  | 8 => 8

private lemma counterExSmOfFin9_nonDegTwo (i : Fin 9) :
    (counterExSmGraph.neighborSet (counterExSmOfFin9 i)).ncard ≠ 2 := by
  rw [not_deg_two_counterExSmGraph_iff]
  fin_cases i <;> decide

private def walkTwoToSeven : counterExSmGraph.Walk 2 7 :=
  Walk.cons (v := 3) (by decide) (Walk.cons (v := 4) (by decide) (Walk.cons (v := 5) (by decide)
    (Walk.cons (v := 6) (by decide) (Walk.cons (v := 7) (by decide) Walk.nil))))

private lemma walkTwoToSeven_isPath : walkTwoToSeven.IsPath := by
  refine Walk.IsPath.mk' ?_
  rw [show walkTwoToSeven.support = [2, 3, 4, 5, 6, 7] by rfl]
  decide

private lemma walkTwoToSeven_internal :
    ∀ w ∈ walkTwoToSeven.internalVertices, (counterExSmGraph.neighborSet w).ncard = 2 := by
  intro w hw
  have hmem : w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 := by
    change w ∈ ([2, 3, 4, 5, 6, 7] : List (Fin 13)).tail.dropLast at hw
    simpa using hw
  rw [ncard_neighborSet_counterExSmGraph]
  rcases hmem with rfl | rfl | rfl | rfl <;> decide

private lemma counterExSm_smooth_path_endpoints {a b : Fin 13}
    (ha : (counterExSmGraph.neighborSet a).ncard ≠ 2)
    (hb : (counterExSmGraph.neighborSet b).ncard ≠ 2)
    (hne : a ≠ b) (p : counterExSmGraph.Walk a b) (hp_len : 1 ≤ p.length)
    (hp_int : ∀ w ∈ p.internalVertices, (counterExSmGraph.neighborSet w).ncard = 2) :
    counterExSmGraph.Adj a b ∨ (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2) := by
  rw [not_deg_two_counterExSmGraph_iff] at ha hb
  cases p with
  | nil => simp at hp_len
  | @cons _ x _ hax q =>
    cases q with
    | nil => exact Or.inl hax
    | @cons _ y _ hxy r =>
      right
      have hx_mem : x ∈ (Walk.cons hax (Walk.cons hxy r)).internalVertices := by
        rw [Walk.internalVertices_def, Walk.support_cons, Walk.support_cons, List.tail_cons,
          List.dropLast_cons_of_ne_nil (Walk.support_ne_nil r)]
        exact List.mem_cons_self
      have hx_deg : (counterExSmGraph.neighborSet x).ncard = 2 := hp_int x hx_mem
      have hxa : (a = 2 ∨ a = 7) := by
        rw [ncard_neighborSet_counterExSmGraph] at hx_deg
        have hx36 : x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 := by
          by_contra h
          simp [h] at hx_deg
          split_ifs at hx_deg <;> omega
        fin_cases a <;> fin_cases x <;>
          first | (exfalso; exact absurd hax (by decide)) | simp_all
      have hrev_int : ∀ w ∈ (Walk.cons hax (Walk.cons hxy r)).reverse.internalVertices,
          (counterExSmGraph.neighborSet w).ncard = 2 := by
        intro w hw
        rw [Walk.internalVertices_reverse, List.mem_reverse] at hw
        exact hp_int w hw
      cases hrev : (Walk.cons hax (Walk.cons hxy r)).reverse with
      | nil =>
        have hlen := congrArg Walk.length hrev
        simp at hlen
      | @cons _ u _ hbu s =>
        cases s with
        | nil =>
          have hlen := congrArg Walk.length hrev
          simp at hlen
        | @cons _ v _ huv t =>
          have hu_mem : u ∈ (Walk.cons hbu (Walk.cons huv t)).internalVertices := by
            rw [Walk.internalVertices_def, Walk.support_cons, Walk.support_cons, List.tail_cons,
              List.dropLast_cons_of_ne_nil (Walk.support_ne_nil t)]
            exact List.mem_cons_self
          have hu_deg : (counterExSmGraph.neighborSet u).ncard = 2 := by
            rw [← hrev] at hu_mem; exact hrev_int u hu_mem
          have hub : (b = 2 ∨ b = 7) := by
            rw [ncard_neighborSet_counterExSmGraph] at hu_deg
            have hu36 : u = 3 ∨ u = 4 ∨ u = 5 ∨ u = 6 := by
              by_contra h
              simp [h] at hu_deg
              split_ifs at hu_deg <;> omega
            fin_cases b <;> fin_cases u <;>
              first | (exfalso; exact absurd hbu (by decide)) | simp_all
          rcases hxa with rfl | rfl <;> rcases hub with rfl | rfl
          · exact (hne rfl).elim
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact (hne rfl).elim

private lemma counterExSmSmoothedGraph_adj_toFin9 {a b : Fin 13}
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6) (hb : b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 6)
    (hab : counterExSmGraph.Adj a b) :
    counterExSmSmoothedGraph.Adj (counterExSmToFin9 a) (counterExSmToFin9 b) := by
  fin_cases a <;> first
    | exact absurd rfl ha.1 | exact absurd rfl ha.2.1
    | exact absurd rfl ha.2.2.1 | exact absurd rfl ha.2.2.2
    | (fin_cases b <;> first
      | exact absurd rfl hb.1 | exact absurd rfl hb.2.1
      | exact absurd rfl hb.2.2.1 | exact absurd rfl hb.2.2.2
      | exact absurd hab (by decide) | decide)

private lemma counterExSmGraph_27_of_smoothed_not_adj {a b : Fin 13}
    (ha : a ≠ 3 ∧ a ≠ 4 ∧ a ≠ 5 ∧ a ≠ 6) (hb : b ≠ 3 ∧ b ≠ 4 ∧ b ≠ 5 ∧ b ≠ 6)
    (hadj : counterExSmSmoothedGraph.Adj (counterExSmToFin9 a) (counterExSmToFin9 b))
    (hnadj : ¬ counterExSmGraph.Adj a b) :
    (a = 2 ∧ b = 7) ∨ (a = 7 ∧ b = 2) := by
  fin_cases a <;> first
    | exact absurd rfl ha.1 | exact absurd rfl ha.2.1
    | exact absurd rfl ha.2.2.1 | exact absurd rfl ha.2.2.2
    | (fin_cases b <;> first
      | exact absurd rfl hb.1 | exact absurd rfl hb.2.1
      | exact absurd rfl hb.2.2.1 | exact absurd rfl hb.2.2.2
      | exact absurd (by decide) hnadj | exact absurd hadj (by decide)
      | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩)

/-- Graph isomorphism between `counterExSmGraph.suppressDegTwo` and `counterExSmSmoothedGraph`. -/
def counterExSmSmoothIso : counterExSmGraph.suppressDegTwo ≃g counterExSmSmoothedGraph where
  toFun v := counterExSmToFin9 v.1
  invFun i := ⟨counterExSmOfFin9 i, counterExSmOfFin9_nonDegTwo i⟩
  left_inv v := by
    obtain ⟨v, hv⟩ := v
    change (counterExSmGraph.neighborSet v).ncard ≠ 2 at hv
    rw [not_deg_two_counterExSmGraph_iff] at hv
    apply Subtype.ext
    fin_cases v <;> first
      | exact absurd rfl hv.1 | exact absurd rfl hv.2.1
      | exact absurd rfl hv.2.2.1 | exact absurd rfl hv.2.2.2
      | rfl
  right_inv i := by fin_cases i <;> rfl
  map_rel_iff' {a b} := by
    change counterExSmSmoothedGraph.Adj (counterExSmToFin9 a.1) (counterExSmToFin9 b.1) ↔
      counterExSmGraph.suppressDegTwo.Adj a b
    rw [suppressDegTwo_adj]
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    change (counterExSmGraph.neighborSet a).ncard ≠ 2 at ha
    change (counterExSmGraph.neighborSet b).ncard ≠ 2 at hb
    have ha' := (not_deg_two_counterExSmGraph_iff a).mp ha
    have hb' := (not_deg_two_counterExSmGraph_iff b).mp hb
    refine ⟨fun hadj ↦ ⟨?_, ?_⟩, fun ⟨hne, h⟩ ↦ ?_⟩
    · intro heq
      obtain rfl : a = b := congrArg Subtype.val heq
      exact counterExSmSmoothedGraph.loopless.irrefl _ hadj
    · by_cases hadjG : counterExSmGraph.Adj a b
      · exact Or.inl hadjG
      · rcases counterExSmGraph_27_of_smoothed_not_adj ha' hb' hadj hadjG with
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inr ⟨walkTwoToSeven, walkTwoToSeven_isPath,
            by simp [walkTwoToSeven], walkTwoToSeven_internal⟩
        · refine Or.inr ⟨walkTwoToSeven.reverse, walkTwoToSeven_isPath.reverse,
            by simp [walkTwoToSeven], fun w hw ↦ ?_⟩
          rw [Walk.internalVertices_reverse, List.mem_reverse] at hw
          exact walkTwoToSeven_internal w hw
    · have hne' : a ≠ b := fun heq ↦ hne (Subtype.ext heq)
      rcases h with hadjG | ⟨p, _, hp_len, hp_int⟩
      · exact counterExSmSmoothedGraph_adj_toFin9 ha' hb' hadjG
      · rcases counterExSm_smooth_path_endpoints ha hb hne' p hp_len hp_int with
          hadjG | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact counterExSmSmoothedGraph_adj_toFin9 ha' hb' hadjG
        · dsimp; decide
        · dsimp; decide

private lemma isMaximalGeodesic_leafPair_length_two {V : Type*} {G : SimpleGraph V}
    {u c v : V} (huc : G.Adj u c) (hcv : G.Adj c v) (huv : u ≠ v) (hnadj : ¬ G.Adj u v)
    (hu_uniq : ∀ x : V, G.Adj x u → x = c) (hv_uniq : ∀ y : V, G.Adj v y → y = c) :
    (Walk.cons huc (Walk.cons hcv Walk.nil)).IsMaximalGeodesic := by
  let p : G.Walk u v := Walk.cons huc (Walk.cons hcv Walk.nil)
  have hp_len : p.length = 2 := rfl
  have hd : G.dist u v = 2 := by
    have h1 : 1 < G.dist u v :=
      Reachable.one_lt_dist_of_ne_of_not_adj ⟨p⟩ huv hnadj
    have h2 : G.dist u v ≤ 2 := dist_le p
    omega
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨Walk.isGeodesic_iff.mpr (hp_len.trans hd.symm), fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
  · rw [hu_uniq u' hu', hd, dist_eq_one_iff_adj.mpr hcv]; omega
  · rw [hv_uniq v' hv', hd, dist_eq_one_iff_adj.mpr huc]; omega

private lemma exists_walk_length_lt_of_dist_lt {V : Type*} {G : SimpleGraph V} {u v : V} {k : ℕ}
    (hreach : G.Reachable u v) (hlt : G.dist u v < k) :
    ∃ p : G.Walk u v, p.length < k := by
  obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_dist
  exact ⟨p, hp ▸ hlt⟩

private lemma length_ge_two_of_isMaximalGeodesic_counterExSm
    {u v : Fin 13} (p : counterExSmGraph.Walk u v) (hp : p.IsMaximalGeodesic) :
    2 ≤ p.length := by
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  rw [Walk.isGeodesic_iff.mp hfa.1]
  by_contra! hlt
  have hcases : u = v ∨ counterExSmGraph.Adj u v := by
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ huw q =>
      cases q with
      | nil => exact Or.inr huw
      | cons _ _ =>
        have hlen := Walk.isGeodesic_iff.mp hfa.1
        simp only [Walk.length_cons] at hlen
        omega
  rcases hcases with rfl | huv
  · have hex : ∃ w : Fin 13, counterExSmGraph.Adj u w := by fin_cases u <;> decide
    obtain ⟨w, huw⟩ := hex
    have hle := hfa.2.2 w huw
    rw [dist_eq_one_iff_adj.mpr huw, dist_self] at hle
    omega
  · have hdeg : ∀ a b : Fin 13, counterExSmGraph.Adj a b →
        (∃ a' : Fin 13, counterExSmGraph.Adj a' a ∧ a' ≠ b ∧ ¬ counterExSmGraph.Adj a' b) ∨
        (∃ b' : Fin 13, counterExSmGraph.Adj b b' ∧ a ≠ b' ∧ ¬ counterExSmGraph.Adj a b') := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | decide
    rcases hdeg u v huv with ⟨u', hu'u, hu'v, hna⟩ | ⟨v', hvv', huv', hna⟩
    · have h1 : 1 < counterExSmGraph.dist u' v :=
        Reachable.one_lt_dist_of_ne_of_not_adj ⟨Walk.cons hu'u p⟩ hu'v hna
      have hle := hfa.2.1 u' hu'u
      rw [dist_eq_one_iff_adj.mpr huv] at hle
      omega
    · have h1 : 1 < counterExSmGraph.dist u v' :=
        Reachable.one_lt_dist_of_ne_of_not_adj ⟨p.concat hvv'⟩ huv' hna
      have hle := hfa.2.2 v' hvv'
      rw [dist_eq_one_iff_adj.mpr huv] at hle
      omega

private lemma isMaximalGeodesic_walk36_counterExSm :
    (Walk.cons (v := 4) (by decide : counterExSmGraph.Adj 3 4)
      (Walk.cons (v := 5) (by decide : counterExSmGraph.Adj 4 5)
        (Walk.cons (by decide : counterExSmGraph.Adj 5 6) Walk.nil))).IsMaximalGeodesic := by
  let p : counterExSmGraph.Walk 3 6 :=
    Walk.cons (v := 4) (by decide)
      (Walk.cons (v := 5) (by decide) (Walk.cons (by decide) Walk.nil))
  have hle3 : counterExSmGraph.dist 3 6 ≤ 3 := dist_le p
  have hge3 : 3 ≤ counterExSmGraph.dist 3 6 := by
    by_contra! hlt
    obtain ⟨q, hq⟩ := exists_walk_length_lt_of_dist_lt ⟨p⟩ hlt
    cases q with
    | @cons _ x _ h3x r =>
      cases r with
      | nil => exact absurd h3x (by decide)
      | @cons _ y _ hxy s =>
        cases s with
        | nil =>
          have : ¬ (counterExSmGraph.Adj 3 x ∧ counterExSmGraph.Adj x 6) := by
            fin_cases x <;> decide
          exact this ⟨h3x, hxy⟩
        | cons _ _ =>
          simp only [Walk.length_cons] at hq
          omega
  have hd : counterExSmGraph.dist 3 6 = 3 := by omega
  rw [Walk.isMaximalGeodesic_iff_forall_adj]
  refine ⟨Walk.isGeodesic_iff.mpr (by rw [hd]; rfl), fun u' hu' ↦ ?_, fun v' hv' ↦ ?_⟩
  · have hu'24 : u' = 2 ∨ u' = 4 := by
      fin_cases u' <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hu' (by decide)
    rcases hu'24 with rfl | rfl
    · have h26 := dist_le (Walk.cons (by decide : counterExSmGraph.Adj 2 10)
        (Walk.cons (by decide : counterExSmGraph.Adj 10 7)
          (Walk.cons (by decide : counterExSmGraph.Adj 7 6) Walk.nil)))
      simp only [Walk.length_cons, Walk.length_nil] at h26
      omega
    · have h46 := dist_le (Walk.cons (by decide : counterExSmGraph.Adj 4 5)
        (Walk.cons (by decide : counterExSmGraph.Adj 5 6) Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at h46
      omega
  · have hv'57 : v' = 5 ∨ v' = 7 := by
      fin_cases v' <;> first
        | exact Or.inl rfl | exact Or.inr rfl | exact absurd hv' (by decide)
    rcases hv'57 with rfl | rfl
    · have h35 := dist_le (Walk.cons (by decide : counterExSmGraph.Adj 3 4)
        (Walk.cons (by decide : counterExSmGraph.Adj 4 5) Walk.nil))
      simp only [Walk.length_cons, Walk.length_nil] at h35
      omega
    · have h37 := dist_le (Walk.cons (by decide : counterExSmGraph.Adj 3 2)
        (Walk.cons (by decide : counterExSmGraph.Adj 2 10)
          (Walk.cons (by decide : counterExSmGraph.Adj 10 7) Walk.nil)))
      simp only [Walk.length_cons, Walk.length_nil] at h37
      omega

/-- On `counterExSmGraph`, the geodesic packing number is `4`. -/
theorem counterExSmGraph_geodesicPackingNum : counterExSmGraph.geodesicPackingNum = 4 := by
  refine le_antisymm ?_ ?_
  · have hle := geodesicPackingNum_le_card_div_of_forall_length (G := counterExSmGraph) (d := 2)
      (fun _ _ p hp ↦ length_ge_two_of_isMaximalGeodesic_counterExSm p hp)
    simpa using hle
  · let w01 : Σ u v : Fin 13, counterExSmGraph.Walk u v :=
      ⟨0, 1, Walk.cons (v := 2) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let w89 : Σ u v : Fin 13, counterExSmGraph.Walk u v :=
      ⟨8, 9, Walk.cons (v := 7) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let w1112 : Σ u v : Fin 13, counterExSmGraph.Walk u v :=
      ⟨11, 12, Walk.cons (v := 10) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let w36 : Σ u v : Fin 13, counterExSmGraph.Walk u v :=
      ⟨3, 6, Walk.cons (v := 4) (by decide)
        (Walk.cons (v := 5) (by decide) (Walk.cons (by decide) Walk.nil))⟩
    let ℱ : Finset (Σ u v : Fin 13, counterExSmGraph.Walk u v) := {w01, w89, w1112, w36}
    have hpack : counterExSmGraph.IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
        · exact isMaximalGeodesic_walk36_counterExSm
      · intro p hp q hq hpq z hzp hzq
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl | rfl <;>
          first
          | exact absurd rfl hpq
          | (simp only [w01, w89, w1112, w36, Walk.support_cons, Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hzp hzq
             rcases hzp with rfl | rfl | rfl | rfl <;> rcases hzq with h | h | h | h <;>
               revert h <;> decide)
    have hcard : ℱ.card = 4 := by
      have hne1 : w01 ∉ ({w89, w1112, w36} : Finset _) := by
        simp [w01, w89, w1112, w36, Sigma.ext_iff]
      have hne2 : w89 ∉ ({w1112, w36} : Finset _) := by
        simp [w89, w1112, w36, Sigma.ext_iff]
      have hne3 : w1112 ∉ ({w36} : Finset _) := by
        simp [w1112, w36, Sigma.ext_iff]
      rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
        Finset.card_insert_of_notMem hne3, Finset.card_singleton]
    exact hcard ▸ counterExSmGraph.card_le_geodesicPackingNum hpack

private lemma length_ge_two_of_isMaximalGeodesic_counterExSmSmoothed
    {u v : Fin 9} (p : counterExSmSmoothedGraph.Walk u v) (hp : p.IsMaximalGeodesic) :
    2 ≤ p.length := by
  have hfa := (Walk.isMaximalGeodesic_iff_forall_adj p).mp hp
  rw [Walk.isGeodesic_iff.mp hfa.1]
  by_contra! hlt
  have hcases : u = v ∨ counterExSmSmoothedGraph.Adj u v := by
    cases p with
    | nil => exact Or.inl rfl
    | @cons _ w _ huw q =>
      cases q with
      | nil => exact Or.inr huw
      | cons _ _ =>
        have hlen := Walk.isGeodesic_iff.mp hfa.1
        simp only [Walk.length_cons] at hlen
        omega
  rcases hcases with rfl | huv
  · have hex : ∃ w : Fin 9, counterExSmSmoothedGraph.Adj u w := by fin_cases u <;> decide
    obtain ⟨w, huw⟩ := hex
    have hle := hfa.2.2 w huw
    rw [dist_eq_one_iff_adj.mpr huw, dist_self] at hle
    omega
  · have hdeg : ∀ a b : Fin 9, counterExSmSmoothedGraph.Adj a b →
        (∃ a' : Fin 9, counterExSmSmoothedGraph.Adj a' a ∧ a' ≠ b ∧
          ¬ counterExSmSmoothedGraph.Adj a' b) ∨
        (∃ b' : Fin 9, counterExSmSmoothedGraph.Adj b b' ∧ a ≠ b' ∧
          ¬ counterExSmSmoothedGraph.Adj a b') := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> first | (exfalso; revert hab; decide) | decide
    rcases hdeg u v huv with ⟨u', hu'u, hu'v, hna⟩ | ⟨v', hvv', huv', hna⟩
    · have h1 : 1 < counterExSmSmoothedGraph.dist u' v :=
        Reachable.one_lt_dist_of_ne_of_not_adj ⟨Walk.cons hu'u p⟩ hu'v hna
      have hle := hfa.2.1 u' hu'u
      rw [dist_eq_one_iff_adj.mpr huv] at hle
      omega
    · have h1 : 1 < counterExSmSmoothedGraph.dist u v' :=
        Reachable.one_lt_dist_of_ne_of_not_adj ⟨p.concat hvv'⟩ huv' hna
      have hle := hfa.2.2 v' hvv'
      rw [dist_eq_one_iff_adj.mpr huv] at hle
      omega

/-- On `counterExSmSmoothedGraph`, the geodesic packing number is `3`. -/
theorem counterExSmSmoothedGraph_geodesicPackingNum :
    counterExSmSmoothedGraph.geodesicPackingNum = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := geodesicPackingNum_le_card_div_of_forall_length (G := counterExSmSmoothedGraph)
      (d := 2) (fun _ _ p hp ↦ length_ge_two_of_isMaximalGeodesic_counterExSmSmoothed p hp)
    simpa using hle
  · let w01 : Σ u v : Fin 9, counterExSmSmoothedGraph.Walk u v :=
      ⟨0, 1, Walk.cons (v := 2) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let w45 : Σ u v : Fin 9, counterExSmSmoothedGraph.Walk u v :=
      ⟨4, 5, Walk.cons (v := 3) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let w78 : Σ u v : Fin 9, counterExSmSmoothedGraph.Walk u v :=
      ⟨7, 8, Walk.cons (v := 6) (by decide) (Walk.cons (by decide) Walk.nil)⟩
    let ℱ : Finset (Σ u v : Fin 9, counterExSmSmoothedGraph.Walk u v) := {w01, w45, w78}
    have hpack : counterExSmSmoothedGraph.IsGeodesicPacking (ℱ : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
        · exact isMaximalGeodesic_leafPair_length_two (by decide) (by decide) (by decide)
            (by decide) (fun x hx ↦ by fin_cases x <;> first | rfl | exact absurd hx (by decide))
            (fun y hy ↦ by fin_cases y <;> first | rfl | exact absurd hy (by decide))
      · intro p hp q hq hpq z hzp hzq
        simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hp hq
        rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
          first
          | exact absurd rfl hpq
          | (simp only [w01, w45, w78, Walk.support_cons, Walk.support_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hzp hzq
             rcases hzp with rfl | rfl | rfl <;> rcases hzq with h | h | h <;>
               revert h <;> decide)
    have hcard : ℱ.card = 3 := by
      have hne1 : w01 ∉ ({w45, w78} : Finset _) := by simp [w01, w45, w78, Sigma.ext_iff]
      have hne2 : w45 ∉ ({w78} : Finset _) := by simp [w45, w78, Sigma.ext_iff]
      rw [Finset.card_insert_of_notMem hne1, Finset.card_insert_of_notMem hne2,
        Finset.card_singleton]
    exact hcard ▸ counterExSmSmoothedGraph.card_le_geodesicPackingNum hpack

/-- On the degree-`2` smoothing of `counterExSmGraph`, the geodesic packing number is `3`. -/
theorem counterExSmGraph_suppressDegTwo_geodesicPackingNum :
    counterExSmGraph.suppressDegTwo.geodesicPackingNum = 3 :=
  counterExSmSmoothIso.geodesicPackingNum_eq.trans counterExSmSmoothedGraph_geodesicPackingNum

/-- **Figure `fig:CounterExSM`**: smoothing degree-`2` vertices need not preserve `gpack` on
non-trees, witnessed by `counterExSmGraph` with `gpack(G) = 4 ≠ 3 = gpack(SM(G))`. -/
theorem counterExSmGraph_separation :
    counterExSmGraph.geodesicPackingNum = 4 ∧
      counterExSmGraph.suppressDegTwo.geodesicPackingNum = 3 ∧
      counterExSmGraph.geodesicPackingNum ≠ counterExSmGraph.suppressDegTwo.geodesicPackingNum := by
  refine ⟨counterExSmGraph_geodesicPackingNum,
    counterExSmGraph_suppressDegTwo_geodesicPackingNum, ?_⟩
  rw [counterExSmGraph_geodesicPackingNum, counterExSmGraph_suppressDegTwo_geodesicPackingNum]
  decide

end CounterExSM

/-! ### 3. Base Cases and End-Support Reduction for Transversals (`lem:treetransversal`) -/

section TreeTransversal

/-- On any `1`-vertex tree (`K₁`), `gt(T) = 1` and `gpack(T) = 1`. -/
theorem geodesicPackingNum_and_transversalNum_of_card_eq_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (h1 : Nat.card V = 1) :
    T.geodesicPackingNum = 1 ∧ T.geodesicTransversalNum = 1 := by
  classical
  let _ := Fintype.ofFinite V
  have _ : Nonempty V := hT.connected.nonempty
  have hgt_le : T.geodesicTransversalNum ≤ 1 := by
    have hcard := T.geodesicTransversalNum_le_card
    rwa [Fintype.card_eq_nat_card, h1] at hcard
  have hgp_ge := T.one_le_geodesicPackingNum
  have hle := T.geodesicPackingNum_le_geodesicTransversalNum
  exact ⟨by omega, by omega⟩

/-- On any `2`-vertex tree (`K₂`), `gt(T) = 1`. -/
theorem geodesicTransversalNum_eq_one_of_card_eq_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : Nat.card V = 2) :
    T.geodesicTransversalNum = 1 := by
  classical
  have _ : Nonempty V := hT.connected.nonempty
  obtain ⟨u⟩ := ‹Nonempty V›
  have htrans : T.IsGeodesicTransversal ({u} : Set V) := by
    intro a b p hp
    obtain ⟨_, _, _, hab⟩ := (hT.isMaximalGeodesic_iff_isLeaf (by omega) p).mp hp
    by_cases hua : u = a
    · exact ⟨a, p.start_mem_support, hua.symm⟩
    · by_cases hub : u = b
      · exact ⟨b, p.end_mem_support, hub.symm⟩
      · have h3 : 3 ≤ Nat.card V := by
          have hnot : u ∉ ({a, b} : Set V) := fun h ↦ h.elim hua hub
          have hsub := Set.ncard_le_ncard (Set.subset_univ ({u, a, b} : Set V)) (Set.toFinite _)
          rw [Set.ncard_univ, Set.ncard_insert_of_notMem hnot, Set.ncard_pair hab] at hsub
          exact hsub
        omega
  have hle : T.geodesicTransversalNum ≤ 1 := by
    simpa using geodesicTransversalNum_le_of_isGeodesicTransversal (S := ({u} : Finset V))
      (by simpa using htrans)
  have hge := T.one_le_geodesicTransversalNum
  omega

/-- On any `2`-vertex tree (`K₂`), `gpack(T) = 1`. -/
theorem geodesicPackingNum_eq_one_of_card_eq_two {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (h2 : Nat.card V = 2) :
    T.geodesicPackingNum = 1 := by
  have _ : Nonempty V := hT.connected.nonempty
  have hge := T.one_le_geodesicPackingNum
  have hle := T.geodesicPackingNum_le_geodesicTransversalNum.trans_eq
    (geodesicTransversalNum_eq_one_of_card_eq_two hT h2)
  omega

/-- **Lemma `lem:treetransversal`**: in a finite tree `T` with no degree-`2` vertices, deleting
an end-support vertex `u` and its leaf neighbors decreases `gt(T)` by `1`, and there is a
`gt`-set of `T` containing `u`. -/
theorem geodesicTransversalNum_eraseEndSupport {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2)
    {u : V} (hu : T.IsEndSupportVertex u) :
    T.geodesicTransversalNum =
      (T.induce (insert u (T.leafNeighbors u))ᶜ).geodesicTransversalNum + 1 ∧
      ∃ S : Finset V, IsGtSet T S ∧ u ∈ S := by
  obtain ⟨heq, S, hScard, hStrans, huS⟩ :=
    hT.geodesicTransversalNum_eraseEndSupport hdeg2 hu
  exact ⟨heq, S, (isGtSet_iff T S).mpr ⟨hStrans, hScard⟩, huS⟩

end TreeTransversal

/-! ### 4. End-Support Reduction for Geodesic Packings (`lem:treepacking`) -/

section TreePacking

/-- In a finite tree with at least `3` vertices and no degree-`2` vertices, every end-support
vertex `u` has at least two distinct leaf neighbors. -/
theorem exists_leafNeighbors_ne_of_isEndSupportVertex {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (h3 : 3 ≤ Nat.card V)
    {u : V} (hu : T.IsEndSupportVertex u) :
    ∃ u₁ u₂ : V, u₁ ∈ T.leafNeighbors u ∧ u₂ ∈ T.leafNeighbors u ∧ u₁ ≠ u₂ := by
  have h2 := two_le_ncard_leafNeighbors_of_isEndSupportVertex hT hdeg2 h3 hu
  obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
    Set.one_lt_ncard_iff_nontrivial.mp (Nat.lt_of_lt_of_le (by decide) h2)
  exact ⟨u₁, u₂, hu₁, hu₂, hne⟩

private lemma mem_support_of_adj_leafNeighbor_left {V : Type*} {T : SimpleGraph V} {u x y : V}
    {p : T.Walk x y} (hp : p.IsMaximalGeodesic) (hx : x ∈ T.leafNeighbors u) :
    u ∈ p.support := by
  have hne : x ≠ y := by
    rintro rfl
    have hle := ((Walk.isMaximalGeodesic_iff_forall_adj p).mp hp).2.1 u hx.1
    rw [dist_eq_one_iff_adj.mpr hx.1, dist_self] at hle
    omega
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ hxz q =>
    obtain rfl : z = u := hx.2.eq_of_adj hxz hx.1.symm
    exact List.mem_cons_of_mem _ (Walk.start_mem_support q)

private lemma mem_support_of_adj_leafNeighbor {V : Type*} {T : SimpleGraph V} {u x y : V}
    {p : T.Walk x y} (hp : p.IsMaximalGeodesic)
    (hx : x ∈ T.leafNeighbors u ∨ y ∈ T.leafNeighbors u) :
    u ∈ p.support :=
  hx.elim (mem_support_of_adj_leafNeighbor_left hp) fun hy ↦ by
    rw [← List.mem_reverse, ← Walk.support_reverse]
    exact mem_support_of_adj_leafNeighbor_left hp.reverse hy

private lemma nontrivial_compl_endSupport {V : Type*} {T : SimpleGraph V} {u : V}
    (hT : T.IsTree) (hnonempty : ((insert u (T.leafNeighbors u))ᶜ : Set V).Nonempty) :
    Nontrivial ((insert u (T.leafNeighbors u))ᶜ : Set V) := by
  obtain ⟨z, hz⟩ := hnonempty
  by_contra hss
  rw [not_nontrivial_iff_subsingleton] at hss
  have hz_ne_u : z ≠ u := fun h ↦ hz (Or.inl h)
  have hsub_u : T.neighborSet z ⊆ {u} := fun y hy ↦ by
    by_contra hyu
    have hyR : y ∈ ((insert u (T.leafNeighbors u))ᶜ : Set V) := fun h ↦
      h.elim hyu fun ⟨huy, hyl⟩ ↦ hz_ne_u (hyl.eq_of_adj hy.symm huy.symm)
    exact T.ne_of_adj hy (congrArg Subtype.val (@Subsingleton.elim _ hss ⟨y, hyR⟩ ⟨z, hz⟩)).symm
  have _ : Nontrivial V := ⟨⟨z, u, hz_ne_u⟩⟩
  have hex : ∃ y₀ : V, T.Adj z y₀ := by
    obtain ⟨w, hzw⟩ := exists_ne z
    obtain ⟨p⟩ := hT.connected z w
    cases p with
    | nil => exact absurd rfl hzw
    | cons hadj _ => exact ⟨_, hadj⟩
  obtain ⟨y₀, hy₀⟩ := hex
  have hyeq : y₀ = u := hsub_u hy₀
  subst hyeq
  exact hz (Or.inr ⟨hy₀.symm, ⟨y₀, hy₀, fun w hw ↦ hsub_u hw⟩⟩)

private def liftEndSupportWalk {V : Type*} (T : SimpleGraph V) (R : Set V) :
    (Σ a b : R, (T.induce R).Walk a b) ↪ (Σ x y : V, T.Walk x y) where
  toFun q := ⟨q.1.1, q.2.1.1, q.2.2.map (Embedding.induce R).toHom⟩
  inj' := by
    rintro ⟨a₁, b₁, p₁⟩ ⟨a₂, b₂, p₂⟩ heq
    have ha : a₁ = a₂ := Subtype.ext (congrArg Sigma.fst heq)
    subst ha
    have h2 :
        (⟨b₁.1, p₁.map (Embedding.induce R).toHom⟩ : Σ y : V, T.Walk a₁.1 y) =
          ⟨b₂.1, p₂.map (Embedding.induce R).toHom⟩ :=
      eq_of_heq (Sigma.ext_iff.mp heq).2
    have hb : b₁ = b₂ := Subtype.ext (congrArg Sigma.fst h2)
    subst hb
    have hp : p₁.map (Embedding.induce R).toHom = p₂.map (Embedding.induce R).toHom :=
      eq_of_heq (Sigma.ext_iff.mp h2).2
    have hpeq := Walk.map_injective_of_injective (f := (Embedding.induce R).toHom)
      Subtype.val_injective a₁ b₁ hp
    subst hpeq
    rfl

private lemma mem_support_liftEndSupportWalk {V : Type*} {T : SimpleGraph V} {R : Set V}
    (q : Σ a b : R, (T.induce R).Walk a b) {w : V} :
    w ∈ (liftEndSupportWalk T R q).2.2.support → ∃ w' ∈ q.2.2.support, w'.1 = w := by
  intro hw
  change w ∈ (q.2.2.map (Embedding.induce R).toHom).support at hw
  rw [Walk.support_map, List.mem_map] at hw
  obtain ⟨w', hw', rfl⟩ := hw
  exact ⟨w', hw', rfl⟩

private lemma support_uniquePath_induce_subset {V : Type*} {T : SimpleGraph V} {R : Set V}
    (hT : T.IsTree) (hTR : (T.induce R).IsTree) {a b : R} {p : T.Walk a.1 b.1}
    (hp : p.IsPath) {w : R} (hw : w ∈ (hTR.uniquePath a b).support) :
    w.1 ∈ p.support := by
  have hmap_path : ((hTR.uniquePath a b).map (Embedding.induce (G := T) R).toHom).IsPath :=
    (hTR.uniquePath_isPath a b).map Subtype.val_injective
  have hmem : w.1 ∈
      ((hTR.uniquePath a b).map (Embedding.induce (G := T) R).toHom).support := by
    rw [Walk.support_map, List.mem_map]
    exact ⟨w, hw, rfl⟩
  have heq : (hTR.uniquePath a b).map (Embedding.induce (G := T) R).toHom =
      hT.uniquePath a.1 b.1 :=
    hT.uniquePath_eq_of_isPath hmap_path
  rw [heq, ← hT.uniquePath_eq_of_isPath hp] at hmem
  exact hmem

private lemma isPath_twoLeafWalk {V : Type*} {T : SimpleGraph V} {u u₁ u₂ : V}
    (hu₁ : T.Adj u u₁) (hu₂ : T.Adj u u₂) (hne : u₁ ≠ u₂) :
    (Walk.cons hu₁.symm (Walk.cons hu₂ Walk.nil) : T.Walk u₁ u₂).IsPath := by
  rw [Walk.cons_isPath_iff, Walk.cons_isPath_iff]
  refine ⟨⟨Walk.IsPath.nil, fun hm ↦ (T.ne_of_adj hu₂) (List.mem_singleton.mp hm)⟩, ?_⟩
  intro hm
  rcases List.mem_cons.mp hm with h1 | h2
  · exact T.ne_of_adj hu₁ h1.symm
  · exact hne (List.mem_singleton.mp h2)

/-- **Lemma `lem:treepacking`**: in a finite tree `T` with at least `3` vertices and no degree-`2`
vertices, deleting an end-support vertex `u` and its leaf neighbors decreases `gpack(T)` by `1`.
Moreover, for any two distinct leaf neighbors `u₁, u₂` of `u`, there exists a `gpack`-set of `T`
containing the geodesic `u₁ — u — u₂`. -/
theorem geodesicPackingNum_eraseEndSupport {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) (hdeg2 : ∀ v : V, (T.neighborSet v).ncard ≠ 2) (h3 : 3 ≤ Nat.card V)
    {u : V} (hu : T.IsEndSupportVertex u) {u₁ u₂ : V}
    (hu₁ : u₁ ∈ T.leafNeighbors u) (hu₂ : u₂ ∈ T.leafNeighbors u) (hne : u₁ ≠ u₂) :
    T.geodesicPackingNum =
      (T.induce (insert u (T.leafNeighbors u))ᶜ).geodesicPackingNum + 1 ∧
      ∃ ℱ : Finset (Σ x y : V, T.Walk x y), IsGpackSet T ℱ ∧
        (⟨u₁, u₂, Walk.cons hu₁.1.symm (Walk.cons hu₂.1 Walk.nil)⟩ :
          Σ x y : V, T.Walk x y) ∈ ℱ := by
  classical
  let R : Set V := (insert u (T.leafNeighbors u))ᶜ
  let T' := T.induce R
  let p₁₂ : T.Walk u₁ u₂ := Walk.cons hu₁.1.symm (Walk.cons hu₂.1 Walk.nil)
  let P₁₂ : Σ x y : V, T.Walk x y := ⟨u₁, u₂, p₁₂⟩
  have h2V : 2 ≤ Nat.card V := by omega
  have hp₁₂_max : p₁₂.IsMaximalGeodesic :=
    (hT.isMaximalGeodesic_iff_isLeaf h2V p₁₂).mpr
      ⟨isPath_twoLeafWalk hu₁.1 hu₂.1 hne, hu₁.2, hu₂.2, hne⟩
  have hu_sup : T.IsSupportVertex u :=
    isSupportVertex_iff.mpr (isEndSupportVertex_iff.mp hu).1
  have hnot_leaf_u : ¬ T.IsLeaf u :=
    (hu_sup.isNonLeaf_of_three_le_card hT.connected h3).not_isLeaf
  rcases Set.eq_empty_or_nonempty R with hR_empty | hR_ne
  · have : IsEmpty R := Set.isEmpty_coe_sort.mpr hR_empty
    have hgp'_zero : T'.geodesicPackingNum = 0 :=
      Nat.eq_zero_of_le_zero ((T'.geodesicPackingNum_le_geodesicTransversalNum).trans
        (geodesicTransversalNum_le_of_isGeodesicTransversal
          (S := (∅ : Finset R)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x))
    have htrans_u : T.IsGeodesicTransversal ({u} : Set V) := fun x _ p hp ↦ by
      obtain ⟨_, hx_leaf, _, _⟩ := (hT.isMaximalGeodesic_iff_isLeaf h2V p).mp hp
      have hx_mem : x ∈ insert u (T.leafNeighbors u) := by
        by_contra hnot
        have hxR : x ∈ R := hnot
        rw [hR_empty] at hxR
        exact hxR
      exact ⟨u, mem_support_of_adj_leafNeighbor hp
        (Or.inl (hx_mem.resolve_left fun h ↦ hnot_leaf_u (h ▸ hx_leaf))), rfl⟩
    have hgt_le : T.geodesicTransversalNum ≤ 1 := by
      simpa using geodesicTransversalNum_le_of_isGeodesicTransversal (S := ({u} : Finset V))
        (by simpa using htrans_u)
    have _ : Nonempty V := hT.connected.nonempty
    have hgp_one : T.geodesicPackingNum = 1 := by
      have := T.one_le_geodesicPackingNum
      have := T.geodesicPackingNum_le_geodesicTransversalNum
      omega
    refine ⟨by rw [hgp'_zero, hgp_one], {P₁₂}, ?_, Finset.mem_singleton_self P₁₂⟩
    rw [isGpackSet_iff, Finset.coe_singleton]
    exact ⟨isGeodesicPacking_singleton hp₁₂_max, by simp [hgp_one]⟩
  · have hTR : T'.IsTree := hT.isTree_induce_compl_endSupport hu hR_ne
    have h2R : 2 ≤ Nat.card R :=
      Finite.one_lt_card_iff_nontrivial.mpr (nontrivial_compl_endSupport hT hR_ne)
    obtain ⟨ℱ', hℱ'card, hℱ'⟩ := T'.exists_finset_card_eq_geodesicPackingNum
    let ℱ_up : Finset (Σ x y : V, T.Walk x y) := insert P₁₂ (ℱ'.map (liftEndSupportWalk T R))
    have hP₁₂_notMem : P₁₂ ∉ ℱ'.map (liftEndSupportWalk T R) := by
      simp only [Finset.mem_map, liftEndSupportWalk, not_exists, not_and]
      intro q _ heq
      have h1 : q.1.1 = u₁ := congrArg Sigma.fst heq
      exact q.1.2 (Or.inr (h1 ▸ hu₁))
    have hℱ_up_card : ℱ_up.card = T'.geodesicPackingNum + 1 := by
      rw [Finset.card_insert_of_notMem hP₁₂_notMem, Finset.card_map, hℱ'card]
    have hℱ_up_pack : T.IsGeodesicPacking (ℱ_up : Set _) := by
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [ℱ_up, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_map] at hp
        rcases hp with rfl | ⟨q, hq, rfl⟩
        · exact hp₁₂_max
        · obtain ⟨hq_path, hq1, hq2, hqne⟩ :=
            (hTR.isMaximalGeodesic_iff_isLeaf h2R q.2.2).mp (hℱ'.1 q hq)
          exact (hT.isMaximalGeodesic_iff_isLeaf h2V _).mpr
            ⟨hq_path.map Subtype.val_injective,
              (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu q.1).mp hq1,
              (hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu q.2.1).mp hq2,
              fun h ↦ hqne (Subtype.ext h)⟩
      · have hp₁₂_notR : ∀ w ∈ p₁₂.support, w ∉ R := by
          intro w hw hR
          simp only [p₁₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
            or_false] at hw
          rcases hw with rfl | rfl | rfl
          · exact hR (Or.inr hu₁)
          · exact hR (Or.inl rfl)
          · exact hR (Or.inr hu₂)
        intro p hp q hq hpq w hwp hwq
        simp only [ℱ_up, Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
          Finset.mem_map] at hp hq
        rcases hp with rfl | ⟨q₁, hq₁, rfl⟩ <;> rcases hq with rfl | ⟨q₂, hq₂, rfl⟩
        · exact hpq rfl
        · obtain ⟨w', _, rfl⟩ := mem_support_liftEndSupportWalk q₂ hwq
          exact hp₁₂_notR w'.1 hwp w'.2
        · obtain ⟨w', _, rfl⟩ := mem_support_liftEndSupportWalk q₁ hwp
          exact hp₁₂_notR w'.1 hwq w'.2
        · have hqne : q₁ ≠ q₂ := fun h ↦ hpq (congrArg (liftEndSupportWalk T R) h)
          obtain ⟨w₁, hw₁, rfl⟩ := mem_support_liftEndSupportWalk q₁ hwp
          obtain ⟨w₂, hw₂, hw₂_eq⟩ := mem_support_liftEndSupportWalk q₂ hwq
          exact hℱ'.2 hq₁ hq₂ hqne w₁ hw₁ ((Subtype.ext hw₂_eq.symm) ▸ hw₂)
    have hge : T'.geodesicPackingNum + 1 ≤ T.geodesicPackingNum :=
      hℱ_up_card ▸ T.card_le_geodesicPackingNum hℱ_up_pack
    obtain ⟨ℱ, hℱcard, hℱ⟩ := T.exists_finset_card_eq_geodesicPackingNum
    let ℱ_R := ℱ.filter (fun q ↦ u ∉ q.2.2.support)
    have hcard_u : (ℱ.filter (fun q ↦ u ∈ q.2.2.support)).card ≤ 1 :=
      Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ ↦ by
        simp only [Finset.mem_filter] at hq₁ hq₂
        by_contra hne
        exact hℱ.2 hq₁.1 hq₂.1 hne u hq₁.2 hq₂.2
    have hsum := Finset.card_filter_add_card_filter_not (s := ℱ) (fun q ↦ u ∈ q.2.2.support)
    have hℱ_le : ℱ.card ≤ ℱ_R.card + 1 := by
      change (ℱ.filter (fun q ↦ u ∈ q.2.2.support)).card + ℱ_R.card = ℱ.card at hsum
      omega
    have hmem_R : ∀ q ∈ ℱ_R, q.1 ∈ R ∧ q.2.1 ∈ R := fun q hq ↦ by
      simp only [ℱ_R, Finset.mem_filter] at hq
      have hqmax := hℱ.1 q hq.1
      obtain ⟨_, hq1, hq2, _⟩ := (hT.isMaximalGeodesic_iff_isLeaf h2V q.2.2).mp hqmax
      refine ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩
      · rcases hm with heq | hln
        · exact hnot_leaf_u (heq ▸ hq1)
        · exact hq.2 (mem_support_of_adj_leafNeighbor hqmax (Or.inl hln))
      · rcases hm with heq | hln
        · exact hnot_leaf_u (heq ▸ hq2)
        · exact hq.2 (mem_support_of_adj_leafNeighbor hqmax (Or.inr hln))
    let g : {q // q ∈ ℱ_R} → Σ a b : R, T'.Walk a b := fun ⟨q, hq⟩ ↦
      ⟨⟨q.1, (hmem_R q hq).1⟩, ⟨q.2.1, (hmem_R q hq).2⟩,
        hTR.uniquePath ⟨q.1, (hmem_R q hq).1⟩ ⟨q.2.1, (hmem_R q hq).2⟩⟩
    have hg_inj : Function.Injective g := by
      rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
      by_contra hne
      have hqne : q₁ ≠ q₂ := fun h ↦ hne (Subtype.ext h)
      have hq₁_mem : q₁ ∈ ℱ := (Finset.mem_filter.mp hq₁).1
      have hq₂_mem : q₂ ∈ ℱ := (Finset.mem_filter.mp hq₂).1
      have hx : q₁.1 = q₂.1 := congrArg (fun z ↦ z.1.1) heq
      exact hℱ.2 hq₁_mem hq₂_mem hqne q₁.1 q₁.2.2.start_mem_support
        (by rw [hx]; exact q₂.2.2.start_mem_support)
    let ℱ'' : Finset (Σ a b : R, T'.Walk a b) := ℱ_R.attach.map ⟨g, hg_inj⟩
    have hpack'' : T'.IsGeodesicPacking (ℱ'' : Set _) := by
      refine ⟨?_, ?_⟩
      · intro r hr
        simp only [ℱ'', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hr
        obtain ⟨q, hq, rfl⟩ := hr
        have hq_mem : q ∈ ℱ := (Finset.mem_filter.mp hq).1
        obtain ⟨_, hq1, hq2, hqne⟩ :=
          (hT.isMaximalGeodesic_iff_isLeaf h2V q.2.2).mp (hℱ.1 q hq_mem)
        exact hTR.isMaximalGeodesic_uniquePath_of_isLeaf
          ((hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu _).mpr hq1)
          ((hT.isLeaf_induce_compl_endSupport_iff hdeg2 hu _).mpr hq2)
          (fun h ↦ hqne (congrArg Subtype.val h))
      · intro r₁ hr₁ r₂ hr₂ hrne w hw₁ hw₂
        simp only [ℱ'', Finset.mem_coe, Finset.mem_map, Finset.mem_attach, true_and,
          Subtype.exists] at hr₁ hr₂
        obtain ⟨q₁, hq₁, rfl⟩ := hr₁
        obtain ⟨q₂, hq₂, rfl⟩ := hr₂
        have hqne : q₁ ≠ q₂ := fun h ↦ hrne (by subst h; rfl)
        have hq₁_mem : q₁ ∈ ℱ := (Finset.mem_filter.mp hq₁).1
        have hq₂_mem : q₂ ∈ ℱ := (Finset.mem_filter.mp hq₂).1
        have hq₁_path := ((hT.isMaximalGeodesic_iff_isLeaf h2V q₁.2.2).mp (hℱ.1 q₁ hq₁_mem)).1
        have hq₂_path := ((hT.isMaximalGeodesic_iff_isLeaf h2V q₂.2.2).mp (hℱ.1 q₂ hq₂_mem)).1
        have hw₁' : w.1 ∈ q₁.2.2.support :=
          support_uniquePath_induce_subset hT hTR hq₁_path hw₁
        have hw₂' : w.1 ∈ q₂.2.2.support :=
          support_uniquePath_induce_subset hT hTR hq₂_path hw₂
        exact hℱ.2 hq₁_mem hq₂_mem hqne w.1 hw₁' hw₂'
    have hcard'' : ℱ''.card = ℱ_R.card := by rw [Finset.card_map, Finset.card_attach]
    have hle'' : ℱ_R.card ≤ T'.geodesicPackingNum :=
      hcard'' ▸ T'.card_le_geodesicPackingNum hpack''
    have hle : T.geodesicPackingNum ≤ T'.geodesicPackingNum + 1 := by omega
    have heq : T.geodesicPackingNum = T'.geodesicPackingNum + 1 := le_antisymm hle hge
    refine ⟨heq, ℱ_up, ?_, Finset.mem_insert_self P₁₂ _⟩
    rw [isGpackSet_iff]
    exact ⟨hℱ_up_pack, hℱ_up_card.trans heq.symm⟩

end TreePacking

/-! ### 5. Min-Max Equality on Trees (`thm:treeequality`) -/

section TreeEquality

universe u

private lemma geodesicPackingNum_eq_geodesicTransversalNum_aux :
    ∀ n : ℕ, ∀ (V : Type u) [Finite V] (T : SimpleGraph V),
      T.IsTree → Nat.card V = n → T.geodesicPackingNum = T.geodesicTransversalNum := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ T hT hcard
    let V₁ := {v : V | (T.neighborSet v).ncard ≠ 2}
    let T₁ := T.suppressDegTwo
    have hT₁ : T₁.IsTree := hT.isTree_suppressDegTwo
    have hdeg2 : ∀ v : V₁, (T₁.neighborSet v).ncard ≠ 2 := hT.no_deg_two_suppressDegTwo
    have hgp_sm : T₁.geodesicPackingNum = T.geodesicPackingNum :=
      geodesicPackingNum_suppressDegTwo_of_isTree hT
    have hgt_sm : T₁.geodesicTransversalNum = T.geodesicTransversalNum :=
      hT.geodesicTransversalNum_suppressDegTwo
    have hle_card : Nat.card V₁ ≤ Nat.card V :=
      Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
    have _ : Nonempty V₁ := hT₁.connected.nonempty
    have hpos : 1 ≤ Nat.card V₁ := Nat.card_pos
    rcases Nat.lt_trichotomy (Nat.card V₁) 2 with h1 | h2 | h3
    · have h1' : Nat.card V₁ = 1 := by omega
      obtain ⟨hgp1, hgt1⟩ := geodesicPackingNum_and_transversalNum_of_card_eq_one hT₁ h1'
      rw [← hgp_sm, ← hgt_sm, hgp1, hgt1]
    · have hgp2 := geodesicPackingNum_eq_one_of_card_eq_two hT₁ h2
      have hgt2 := geodesicTransversalNum_eq_one_of_card_eq_two hT₁ h2
      rw [← hgp_sm, ← hgt_sm, hgp2, hgt2]
    · have h2' : 2 ≤ Nat.card V₁ := Nat.le_of_lt h3
      have h3' : 3 ≤ Nat.card V₁ := Nat.succ_le_of_lt h3
      obtain ⟨v, hv⟩ := hT₁.exists_isEndSupportVertex h2'
      obtain ⟨v₁, v₂, hv₁, hv₂, hne⟩ :=
        exists_leafNeighbors_ne_of_isEndSupportVertex hT₁ hdeg2 h3' hv
      let R : Set V₁ := (insert v (T₁.leafNeighbors v))ᶜ
      let T₂ := T₁.induce R
      have hgp_red := (geodesicPackingNum_eraseEndSupport hT₁ hdeg2 h3' hv hv₁ hv₂ hne).1
      have hgt_red := (geodesicTransversalNum_eraseEndSupport hT₁ hdeg2 hv).1
      rcases Set.eq_empty_or_nonempty R with hR_empty | hR_ne
      · have : IsEmpty R := Set.isEmpty_coe_sort.mpr hR_empty
        have hgp2_zero : T₂.geodesicPackingNum = 0 :=
          Nat.eq_zero_of_le_zero ((T₂.geodesicPackingNum_le_geodesicTransversalNum).trans
            (geodesicTransversalNum_le_of_isGeodesicTransversal
              (S := (∅ : Finset R)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x))
        have hgt2_zero : T₂.geodesicTransversalNum = 0 :=
          Nat.eq_zero_of_le_zero (geodesicTransversalNum_le_of_isGeodesicTransversal
            (S := (∅ : Finset R)) fun x _ _ _ ↦ IsEmpty.elim' inferInstance x)
        rw [← hgp_sm, ← hgt_sm, hgp_red, hgt_red, hgp2_zero, hgt2_zero]
      · have hT₂ : T₂.IsTree := hT₁.isTree_induce_compl_endSupport hv hR_ne
        have hlt_R : Nat.card R < Nat.card V₁ := by
          have hsub : R ⊂ (Set.univ : Set V₁) :=
            Set.ssubset_univ_iff.mpr fun h ↦ by
              have : v ∈ R := h ▸ Set.mem_univ v
              exact this (Or.inl rfl)
          have hlt := Set.ncard_lt_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_univ, ← Nat.card_coe_set_eq] at hlt
        have hlt_n : Nat.card R < n := by
          dsimp only [V₁] at hle_card hlt_R
          omega
        have hih := ih (Nat.card R) hlt_n R T₂ hT₂ rfl
        rw [← hgp_sm, ← hgt_sm, hgp_red, hgt_red, hih]

/-- **Theorem `thm:treeequality`**: for every finite tree `T`, `gpack(T) = gt(T)`. -/
theorem geodesicPackingNum_eq_geodesicTransversalNum_of_isTree {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) :
    T.geodesicPackingNum = T.geodesicTransversalNum :=
  geodesicPackingNum_eq_geodesicTransversalNum_aux (Nat.card V) V T hT rfl

end TreeEquality

end Papers.arxiv_2210_15325

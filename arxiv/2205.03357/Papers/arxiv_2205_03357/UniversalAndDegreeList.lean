module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Matteo Mazzamurro,
   "Resolution of Yan's conjecture on entropy of graphs", arXiv:2205.03357,
   https://arxiv.org/abs/2205.03357. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.SimpleGraph.GraphicalBell.Join
public import PaperLib.Combinatorics.SimpleGraph.ThresholdDecomposition
public import Papers.arxiv_2205_03357.GraphSurgery

import Mathlib.Tactic.Linarith

/-!
# Universal-Vertex Join, Degree Lists, and Support Decompositions

Structural lemmas for `(⊤ : SimpleGraph Unit).join H` (reusing `SimpleGraph.join` and
`SimpleGraph.Iso.induceComplJoinTopUnitOfIsUniversal`), `IsThresholdGraph` preservation,
descending degree lists `degreeList`, and support / pendant-leaf graph isomorphisms in
`namespace Papers.arxiv_2205_03357`.
-/

public section

open Finset SimpleGraph

namespace Papers.arxiv_2205_03357

section UniversalJoinAndThreshold

variable {V W : Type*} {G : SimpleGraph V}

/-- The complement of a singleton vertex in a finite vertex type of size `n` has size `n - 1`. -/
theorem card_induce_compl_singleton [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card ({v}ᶜ : Set V) = Fintype.card V - 1 := by
  rw [Fintype.card_compl_set]
  simp

/-- Deleting a universal vertex `v` from `G` removes `Fintype.card V - 1` edges. -/
theorem isUniversal_card_edgeFinset_induce_compl_singleton [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {v : V} (hv : G.IsUniversal v) :
    #(G.induce ({v}ᶜ : Set V)).edgeFinset = #G.edgeFinset - (Fintype.card V - 1) := by
  rw [SimpleGraph.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet v,
    (G.degree_eq_card_sub_one v).mpr hv]

/-- Deleting a universal vertex `v` decreases the degree of every other vertex by `1`. -/
theorem degree_induce_compl_singleton [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {v : V}
    (hv : G.IsUniversal v) (w : ({v}ᶜ : Set V)) :
    (G.induce ({v}ᶜ : Set V)).degree w + 1 = G.degree w.1 := by
  have hm := congrArg Finset.card (G.map_neighborFinset_induce (s := ({v}ᶜ : Set V)) w)
  have hset : G.neighborFinset w.1 ∩ ({v}ᶜ : Set V).toFinset = (G.neighborFinset w.1).erase v := by
    ext x
    simp only [Finset.mem_inter, mem_neighborFinset, Set.mem_toFinset, Set.mem_compl_iff,
      Set.mem_singleton_iff, Finset.mem_erase]
    tauto
  have hv_mem : v ∈ G.neighborFinset w.1 := by
    rw [mem_neighborFinset]
    exact (hv (Ne.symm w.2)).symm
  rw [Finset.card_map, hset, card_neighborFinset_eq_degree] at hm
  rw [hm, ← card_neighborFinset_eq_degree]
  exact Finset.card_erase_add_one hv_mem

/-- The apex `Sum.inl ()` is a universal vertex in `(⊤ : SimpleGraph Unit).join H`. -/
theorem isUniversal_join_top_unit_inl (H : SimpleGraph W) :
    ((⊤ : SimpleGraph Unit).join H).IsUniversal (.inl ()) := by
  rintro (⟨⟩ | w) hne
  · exact (hne rfl).elim
  · simp

/-- `(⊤ : SimpleGraph Unit).join H` is always connected. -/
theorem connected_join_top_unit (H : SimpleGraph W) : ((⊤ : SimpleGraph Unit).join H).Connected :=
  Connected.of_isUniversal (isUniversal_join_top_unit_inl H)

/-- Adding a universal vertex to a finite graph `H` via `(⊤ : SimpleGraph Unit).join H` adds
`Fintype.card W` edges. -/
theorem card_edgeFinset_join_top_unit [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    #((⊤ : SimpleGraph Unit).join H).edgeFinset = #H.edgeFinset + Fintype.card W := by
  have htop : #(⊤ : SimpleGraph Unit).edgeFinset = 0 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_unit]
    decide
  rw [card_edgeFinset_join, htop, zero_add, Fintype.card_unit, one_mul, add_comm]

/-- The apex `Sum.inl ()` in `(⊤ : SimpleGraph Unit).join H` has degree `Fintype.card W`. -/
theorem degree_join_top_unit_inl [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    ((⊤ : SimpleGraph Unit).join H).degree (.inl ()) = Fintype.card W := by
  rw [degree_join_inl]
  simp

/-- Every vertex `Sum.inr w` in `(⊤ : SimpleGraph Unit).join H` has degree `H.degree w + 1`. -/
theorem degree_join_top_unit_inr [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] (w : W) :
    ((⊤ : SimpleGraph Unit).join H).degree (.inr w) = H.degree w + 1 := by
  rw [degree_join_inr, Fintype.card_unit]

/-- Any graph `G` with a universal vertex `v` is isomorphic to
`(⊤ : SimpleGraph Unit).join (G.induce ({v}ᶜ : Set V))`, via `SimpleGraph.Iso.joinComm` and
`SimpleGraph.Iso.induceComplJoinTopUnitOfIsUniversal`. -/
theorem exists_iso_join_top_unit_of_isUniversal {v : V} (hv : G.IsUniversal v) :
    Nonempty (G ≃g (⊤ : SimpleGraph Unit).join (G.induce ({v}ᶜ : Set V))) :=
  ⟨((Iso.joinComm).trans (Iso.induceComplJoinTopUnitOfIsUniversal (G := G) hv)).symm⟩

/-- Every star graph `starGraph (0 : Fin (m + 1))` is a threshold graph. -/
theorem isThresholdGraph_starGraph (m : ℕ) : (starGraph (0 : Fin (m + 1))).IsThresholdGraph := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hbot : starGraph (0 : Fin 1) = (⊥ : SimpleGraph (Fin 1)) := by
      ext x y; simp [Subsingleton.elim x y]
    rw [hbot]
    exact isThresholdGraph_bot
  · have hbot_univ : (⊥ : SimpleGraph (Fin m)).IsThresholdGraph := isThresholdGraph_bot
    have hjoin : ((⊥ : SimpleGraph (Fin m)).join (⊤ : SimpleGraph Unit)).IsThresholdGraph :=
      hbot_univ.join_top Unit
    have hiso : starGraph (0 : Fin (m + 1)) ≃g
        ((⊥ : SimpleGraph (Fin m)).join (⊤ : SimpleGraph Unit)) :=
      { toFun := fun i ↦ if hi : i = 0 then .inr () else .inl ⟨i.val - 1, by omega⟩
        invFun := fun
          | .inr () => 0
          | .inl j => ⟨j.val + 1, by omega⟩
        left_inv := fun i ↦ by
          by_cases hi : i = 0
          · subst hi; simp
          · simp only [hi, ↓reduceDIte]
            have h0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
            ext; dsimp; omega
        right_inv := fun
          | .inr () => by simp
          | .inl j => by
            have hne : (⟨j.val + 1, by omega⟩ : Fin (m + 1)) ≠ 0 := by
              intro h; exact absurd (congrArg Fin.val h) (by simp)
            simp [hne]
        map_rel_iff' := fun {a b} ↦ by
          by_cases ha : a = 0 <;> by_cases hb : b = 0
          · subst ha hb; simp
          · subst ha
            have hbne : (0 : Fin (m + 1)) ≠ b := fun h ↦ hb h.symm
            simp [hb, hbne]
          · subst hb
            simp [ha]
          · simp [ha, hb] }
    exact (hiso.isThresholdGraph_iff).mpr hjoin

/-- If `G` has a universal vertex `v` and `G.induce ({v}ᶜ : Set V)` is a threshold graph, then `G`
is a threshold graph. -/
theorem isThresholdGraph_of_isUniversal [Finite V] {v : V} (hv : G.IsUniversal v)
    (hcompl : (G.induce ({v}ᶜ : Set V)).IsThresholdGraph) : G.IsThresholdGraph := by
  have hjoin : ((G.induce ({v}ᶜ : Set V)).join (⊤ : SimpleGraph Unit)).IsThresholdGraph :=
    hcompl.join_top Unit
  exact ((Iso.induceComplJoinTopUnitOfIsUniversal (G := G) hv).symm.isThresholdGraph_iff).mpr hjoin

end UniversalJoinAndThreshold

/-! ### Descending degree lists (`degreeList`) -/

section DegreeList

variable {V W : Type*}

/-- Isomorphic finite graphs have identical descending degree lists. -/
theorem iso_degreeList_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (e : G ≃g H) :
    degreeList G = degreeList H := by
  have huniv : Finset.univ.val.map e.toEquiv = (Finset.univ : Finset W).val := by
    have hmap : Finset.univ.map e.toEquiv.toEmbedding = (Finset.univ : Finset W) :=
      Finset.map_univ_equiv e.toEquiv
    exact congrArg Finset.val hmap
  have hmult : (Finset.univ.val.map fun w ↦ H.degree w) =
      Finset.univ.val.map fun v ↦ G.degree v := by
    rw [← huniv, Multiset.map_map]
    refine Multiset.map_congr rfl fun v _ ↦ ?_
    exact e.degree_eq v
  rw [degreeList_def, degreeList_def, hmult]

/-- The length of `degreeList G` equals the number of vertices `Fintype.card V`. -/
theorem length_degreeList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeList G).length = Fintype.card V := by
  rw [degreeList_def, Multiset.length_sort, Multiset.card_map, Finset.card_val, Finset.card_univ]

/-- The sum of `degreeList G` equals twice the number of edges of `G`. -/
theorem sum_degreeList [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (degreeList G).sum = 2 * #G.edgeFinset := by
  rw [← Multiset.sum_coe, coe_degreeList]
  exact G.sum_degrees_eq_twice_card_edges

/-- Joining a universal vertex via `(⊤ : SimpleGraph Unit).join H` prepends `Fintype.card W` and
increments every entry of `degreeList H` by `1`. -/
theorem degreeList_join_top_unit [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj] :
    degreeList ((⊤ : SimpleGraph Unit).join H) = Fintype.card W :: (degreeList H).map (· + 1) := by
  classical
  have huniv : (Finset.univ : Finset (Unit ⊕ W)) =
      insert (Sum.inl ()) ((Finset.univ : Finset W).map Function.Embedding.inr) := by
    ext x
    rcases x with ⟨⟩ | w <;> simp
  have hnot : Sum.inl () ∉ (Finset.univ : Finset W).map Function.Embedding.inr := by simp
  have hval : (Finset.univ : Finset (Unit ⊕ W)).val =
      Sum.inl () ::ₘ (Finset.univ : Finset W).val.map Sum.inr := by
    have h := congrArg Finset.val huniv
    rw [Finset.insert_val_of_notMem hnot, Finset.map_val] at h
    exact h
  have hmult : ((Finset.univ : Finset (Unit ⊕ W)).val.map
      fun x ↦ ((⊤ : SimpleGraph Unit).join H).degree x) =
      Fintype.card W ::ₘ ((Finset.univ : Finset W).val.map fun w ↦ H.degree w).map (· + 1) := by
    rw [hval, Multiset.map_cons, degree_join_top_unit_inl, Multiset.map_map, Multiset.map_map]
    congr 1
    refine Multiset.map_congr rfl fun w _ ↦ ?_
    exact degree_join_top_unit_inr H w
  have hle : ∀ b ∈ ((Finset.univ : Finset W).val.map fun w ↦ H.degree w).map (· + 1),
      Fintype.card W ≥ b := by
    intro b hb
    rw [Multiset.mem_map] at hb
    obtain ⟨d, hd, rfl⟩ := hb
    rw [Multiset.mem_map] at hd
    obtain ⟨w, _, rfl⟩ := hd
    exact H.degree_lt_card_verts w
  rw [degreeList_def, hmult, Multiset.sort_cons _ _ (· ≥ ·) hle, degreeList_def,
    Multiset.map_sort (· + 1) _ (· ≥ ·) (· ≥ ·)]
  intro a _ b _
  omega

end DegreeList

/-! ### Support decompositions and pendant-leaf star extensions -/

section SupportAndStarHelpers

variable {V W U : Type*}

/-- Restricting a graph isomorphism `G ≃g H` to the non-isolated supports `G.support` and
`H.support`. -/
def isoInduceSupport {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.induce G.support ≃g H.induce H.support :=
  e.induce ⟨fun _ ⟨w, h⟩ ↦ ⟨e w, e.map_adj_iff.mpr h⟩, e.injective.injOn,
    fun y ⟨z, h⟩ ↦ ⟨e.symm y, ⟨e.symm z, e.symm.map_adj_iff.mpr h⟩, e.apply_symm_apply y⟩⟩

/-- When `G.support = Set.univ`, `G.induce G.support ≃g G`. -/
noncomputable def isoInduceUniv {G : SimpleGraph V} (h : G.support = Set.univ) :
    G.induce G.support ≃g G :=
  (Iso.refl.induce (by rw [h]; exact Set.bijOn_id Set.univ)).trans (induceUnivIso G)

private lemma mem_support_sum_bot_iff {G : SimpleGraph V} {X : Type*} {x : V ⊕ X} :
    x ∈ (G ⊕g (⊥ : SimpleGraph X)).support ↔ ∃ v ∈ G.support, x = .inl v := by
  rcases x with v | w
  · simp only [mem_support, Sum.exists, not_adj_sum_inl_inr, exists_false, or_false,
      sum_adj_inl, Sum.inl.injEq, exists_eq_right']
  · simp only [mem_support, Sum.exists, reduceCtorEq, exists_false, and_false, iff_false]
    rintro (⟨_, h⟩ | ⟨_, h⟩) <;> simp at h

private def sumBotInduceSupportIso (G : SimpleGraph V) (X : Type*) :
    (G ⊕g (⊥ : SimpleGraph X)).induce (G ⊕g (⊥ : SimpleGraph X)).support ≃g G.induce G.support where
  toFun
    | ⟨.inl v, hv⟩ => ⟨v, by
        obtain ⟨_, hv', h⟩ := mem_support_sum_bot_iff.mp hv; cases Sum.inl.inj h; exact hv'⟩
    | ⟨.inr _, hw⟩ => (Sum.inr_ne_inl (mem_support_sum_bot_iff.mp hw).choose_spec.2).elim
  invFun v := ⟨.inl v.1, mem_support_sum_bot_iff.mpr ⟨v.1, v.2, rfl⟩⟩
  left_inv
    | ⟨.inl _, _⟩ => rfl
    | ⟨.inr _, hw⟩ => (Sum.inr_ne_inl (mem_support_sum_bot_iff.mp hw).choose_spec.2).elim
  right_inv _ := rfl
  map_rel_iff' {a b} := by
    rcases a with ⟨va | _, ha⟩
    · rcases b with ⟨vb | _, hb⟩
      · simp
      · exact (Sum.inr_ne_inl (mem_support_sum_bot_iff.mp hb).choose_spec.2).elim
    · exact (Sum.inr_ne_inl (mem_support_sum_bot_iff.mp ha).choose_spec.2).elim

/-- Any finite graph whose induced subgraph on its non-isolated support is isomorphic to `H` is
isomorphic to `H ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - Fintype.card W)))`. -/
theorem exists_iso_sum_bot_of_card_verts_ge [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hiso : Nonempty (G.induce G.support ≃g H)) :
    Nonempty (G ≃g H ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - Fintype.card W)))) := by
  classical
  obtain ⟨e⟩ := hiso
  have hc : Fintype.card (G.supportᶜ : Set V) = Fintype.card V - Fintype.card W := by
    rw [Fintype.card_compl_set, Fintype.card_congr e.toEquiv]
  let eC : (G.supportᶜ : Set V) ≃ Fin (Fintype.card V - Fintype.card W) :=
    Fintype.equivFinOfCardEq hc
  let fFun : V → W ⊕ Fin (Fintype.card V - Fintype.card W) := fun x ↦
    if hx : x ∈ G.support then .inl (e ⟨x, hx⟩) else .inr (eC ⟨x, hx⟩)
  let f : V ≃ W ⊕ Fin (Fintype.card V - Fintype.card W) :=
    { toFun := fFun, invFun := fun | .inl w => (e.symm w).1 | .inr i => (eC.symm i).1
      left_inv := fun x ↦ by dsimp only [fFun]; by_cases hx : x ∈ G.support <;> simp [hx]
      right_inv := fun
        | .inl w => by dsimp only [fFun]; simp [(e.symm w).2]
        | .inr i => by
          dsimp only [fFun]; have hi : (eC.symm i).1 ∉ G.support := (eC.symm i).2; simp [hi] }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change (H ⊕g (⊥ : SimpleGraph (Fin (Fintype.card V - Fintype.card W)))).Adj (fFun a) (fFun b) ↔
    G.Adj a b
  dsimp only [fFun]; by_cases ha : a ∈ G.support <;> by_cases hb : b ∈ G.support
  · simp only [ha, hb, ↓reduceDIte, sum_adj_inl, e.map_rel_iff, induce_adj]
  · simp only [ha, hb, ↓reduceDIte]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.right_mem_support hb⟩
  · simp only [ha, hb, ↓reduceDIte]
    exact ⟨fun h ↦ by simp at h, fun h ↦ absurd h.left_mem_support ha⟩
  · simp only [ha, hb, ↓reduceDIte, sum_adj_inr, bot_adj]
    exact ⟨False.elim, fun h ↦ absurd h.left_mem_support ha⟩

/-- If `G` is isomorphic to `H ⊕g (⊥ : SimpleGraph U)` and `H` has no isolated vertices, then the
induced subgraph of `G` on its non-isolated support is isomorphic to `H`. -/
theorem iso_induce_support_of_sum_bot {G : SimpleGraph V} {H : SimpleGraph W}
    (hsupp : H.support = Set.univ) (hiso : Nonempty (G ≃g H ⊕g (⊥ : SimpleGraph U))) :
    Nonempty (G.induce G.support ≃g H) := by
  obtain ⟨e⟩ := hiso
  exact ⟨((isoInduceSupport e).trans (sumBotInduceSupportIso H U)).trans (isoInduceUniv hsupp)⟩

/-- Any finite graph with exactly one edge has non-isolated support isomorphic to
`starGraph (0 : Fin 2)`. -/
theorem exists_iso_starGraph_two_of_card_edgeFinset_one [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (hm : #H.edgeFinset = 1) :
    Nonempty (H.induce H.support ≃g starGraph (0 : Fin 2)) := by
  classical
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hm
  have he_mem : e ∈ H.edgeFinset := by rw [he_eq]; exact Finset.mem_singleton_self e
  induction e using Sym2.ind with | _ a b =>
  have hab : H.Adj a b := (H.mem_edgeFinset).mp he_mem
  have hne : a ≠ b := hab.ne
  have hsupp : ∀ x : W, x ∈ H.support ↔ x = a ∨ x = b := fun x ↦ by
    refine ⟨fun ⟨y, hxy⟩ ↦ ?_,
      fun h ↦ h.elim (· ▸ hab.left_mem_support) (· ▸ hab.right_mem_support)⟩
    have hmem : s(x, y) ∈ H.edgeFinset := (H.mem_edgeFinset).mpr hxy
    rw [he_eq, Finset.mem_singleton, Sym2.eq_iff] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  refine ⟨{
    toFun := fun x ↦ if x.1 = a then 0 else 1
    invFun := fun i ↦ if i = 0 then ⟨a, hab.left_mem_support⟩ else ⟨b, hab.right_mem_support⟩
    left_inv := fun ⟨x, hx⟩ ↦ by rcases (hsupp x).mp hx with rfl | rfl <;> simp [hne.symm]
    right_inv := fun i ↦ by fin_cases i <;> simp [hne.symm]
    map_rel_iff' := fun {x y} ↦ by
      rcases (hsupp x.1).mp x.2 with hxa | hxb <;> rcases (hsupp y.1).mp y.2 with hya | hyb
      · simp [hxa, hya]
      · simp [hxa, hyb, hab, hne.symm]
      · simp [hxb, hya, hne.symm, hab.symm]
      · simp [hxb, hyb, hne.symm] }⟩

/-- Attaching a degree-`1` leaf `v` to the center `u` of an `m`-edge star graph (`1 ≤ m`) yields
a graph whose non-isolated support is isomorphic to `starGraph (0 : Fin (m + 2))`. -/
theorem exists_iso_starGraph_of_delete_leaf [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {v u : W} [DecidableRel (H.deleteIncidenceSet v).Adj]
    (hv : H.degree v = 1) (hadj : H.Adj v u) {m : ℕ} (hm : 1 ≤ m)
    (hiso : Nonempty ((H.deleteIncidenceSet v).induce
      (H.deleteIncidenceSet v).support ≃g starGraph (0 : Fin (m + 1))))
    (hdeg : (H.deleteIncidenceSet v).degree u = m) :
    Nonempty (H.induce H.support ≃g starGraph (0 : Fin (m + 2))) := by
  classical
  let H' : SimpleGraph W := H.deleteIncidenceSet v; obtain ⟨e₀⟩ := hiso
  have huniq : ∀ x : W, H.Adj v x ↔ x = u := fun x ↦
    ⟨fun h ↦ by obtain ⟨_, _, hw⟩ := (H.degree_eq_one_iff_existsUnique_adj (v := v)).mp hv
                exact (hw x h).trans (hw u hadj).symm, fun hx ↦ hx ▸ hadj⟩
  have hu_supp : u ∈ H'.support := (H'.degree_pos_iff_mem_support u).mp (hdeg ▸ hm)
  have hv_notSupp : v ∉ H'.support := by
    rw [← H'.degree_eq_zero_iff_notMem_support]; exact degree_deleteIncidenceSet_self H v
  have hsupp_eq : ∀ x : W, x ∈ H.support ↔ x = v ∨ x ∈ H'.support := fun x ↦ by
    refine ⟨fun ⟨y, hxy⟩ ↦ ?_, fun h ↦ h.elim (· ▸ hadj.left_mem_support)
      fun ⟨y, hy⟩ ↦ ((H.deleteIncidenceSet_adj).mp hy).1.left_mem_support⟩
    by_cases hxv : x = v
    · exact Or.inl hxv
    · by_cases hyv : y = v
      · exact Or.inr (((huniq x).mp (hyv ▸ hxy).symm) ▸ hu_supp)
      · exact Or.inr ⟨y, (H.deleteIncidenceSet_adj).mpr ⟨hxy, hxv, hyv⟩⟩
  have he : ∃ e : H'.induce H'.support ≃g starGraph (0 : Fin (m + 1)), e ⟨u, hu_supp⟩ = 0 := by
    by_cases hc : e₀ ⟨u, hu_supp⟩ = 0
    · exact ⟨e₀, hc⟩
    · have hdeg_c : (starGraph (0 : Fin (m + 1))).degree (e₀ ⟨u, hu_supp⟩) = H'.degree u := by
        rw [← H'.degree_induce_support ⟨u, hu_supp⟩,
          ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree]
        exact Fintype.card_congr
          ⟨fun x ↦ ⟨e₀.symm x.1, by
              have hx := e₀.symm.map_adj_iff.mpr x.2
              rw [e₀.symm_apply_apply, induce_adj] at hx; exact hx⟩,
           fun x ↦ ⟨e₀ x.1, e₀.map_adj_iff.mpr ((induce_adj ..).mpr x.2)⟩,
           fun x ↦ Subtype.ext (e₀.apply_symm_apply _), fun x ↦ Subtype.ext (e₀.symm_apply_apply _)⟩
      have hdeg_one : (starGraph (0 : Fin (m + 1))).degree (e₀ ⟨u, hu_supp⟩) = 1 := by
        convert degree_starGraph_of_ne_center hc
      have hm1 : m = 1 := hdeg.symm.trans (hdeg_c.symm.trans hdeg_one)
      subst hm1
      have hc1 : e₀ ⟨u, hu_supp⟩ = 1 := by
        rcases he₀ : e₀ ⟨u, hu_supp⟩ with ⟨_ | _ | j, hj⟩
        · exact absurd (Fin.ext (by simp [he₀])) hc
        · rfl
        · omega
      exact ⟨e₀.trans ⟨_root_.Equiv.swap 0 1,
        fun {a b} ↦ by fin_cases a <;> fin_cases b <;> simp⟩, by simp [hc1]⟩
  obtain ⟨e, heu⟩ := he
  have hmem_of_ne : ∀ {x : W}, x ∈ H.support → x ≠ v → x ∈ H'.support := fun {x} hx hxv ↦
    ((hsupp_eq x).mp hx).resolve_left hxv
  have hne_of_mem : ∀ {x : W}, x ∈ H'.support → x ≠ v := fun hx heq ↦ hv_notSupp (heq ▸ hx)
  have hleaf : ∀ {x : W} (hx : x ∈ H.support) (hxv : x ≠ v),
      (starGraph (0 : Fin (m + 2))).Adj (Fin.last (m + 1))
        (e ⟨x, hmem_of_ne hx hxv⟩).castSucc ↔ H.Adj v x := by
    intro x hx hxv
    have hne0 : (Fin.last (m + 1) : Fin (m + 2)) ≠ 0 :=
      fun h ↦ by have := congrArg Fin.val h; simp at this
    have heq_u : (e ⟨x, hmem_of_ne hx hxv⟩).castSucc = 0 ↔ x = u := by
      have hval : (e ⟨x, hmem_of_ne hx hxv⟩).castSucc = 0 ↔ e ⟨x, hmem_of_ne hx hxv⟩ = 0 :=
        ⟨fun h ↦ Fin.ext (by simpa using congrArg Fin.val h), fun h ↦ Fin.ext (by simp [h])⟩
      have hu_eq : e ⟨x, hmem_of_ne hx hxv⟩ = e ⟨u, hu_supp⟩ ↔ x = u := by
        rw [e.injective.eq_iff]; simp [Subtype.ext_iff]
      rw [heu] at hu_eq; exact hval.trans hu_eq
    rw [starGraph_adj]
    simp only [ne_eq, (Fin.castSucc_ne_last _).symm, not_false_eq_true, hne0, false_or, true_and]
    exact heq_u.trans (huniq x).symm
  let fFun : H.support → Fin (m + 2) := fun x ↦
    if hxv : x.1 = v then Fin.last (m + 1) else (e ⟨x.1, hmem_of_ne x.2 hxv⟩).castSucc
  let f : H.support ≃ Fin (m + 2) :=
    { toFun := fFun
      invFun := Fin.lastCases ⟨v, hadj.left_mem_support⟩
        fun i ↦ ⟨(e.symm i).1, (hsupp_eq _).mpr (Or.inr (e.symm i).2)⟩
      left_inv := fun ⟨x, _⟩ ↦ by
        dsimp only [fFun]; by_cases hxv : x = v
        · subst hxv; simp only [↓reduceDIte, Fin.lastCases_last]
        · simp only [hxv, ↓reduceDIte, Fin.lastCases_castSucc]; simp
      right_inv := fun k ↦ by
        dsimp only [fFun]; induction k using Fin.lastCases with
        | last => simp only [Fin.lastCases_last, ↓reduceDIte]
        | cast i =>
          simp only [Fin.lastCases_castSucc, hne_of_mem (e.symm i).2, ↓reduceDIte]; simp }
  refine ⟨{ toEquiv := f, map_rel_iff' := fun {a b} ↦ ?_ }⟩
  change (starGraph (0 : Fin (m + 2))).Adj (fFun a) (fFun b) ↔ H.Adj a.1 b.1
  dsimp only [fFun]; by_cases hav : a.1 = v <;> by_cases hbv : b.1 = v
  · simp only [hav, hbv, ↓reduceDIte, starGraph_adj, ne_eq, not_true_eq_false, false_and,
      false_iff]
    exact H.loopless.irrefl v
  · simp only [hav, hbv, ↓reduceDIte]; exact hleaf b.2 hbv
  · simp only [hav, hbv, ↓reduceDIte]
    rw [H.adj_comm, (starGraph (0 : Fin (m + 2))).adj_comm]; exact hleaf a.2 hav
  · simp only [hav, hbv, ↓reduceDIte]
    have h0 : (0 : Fin (m + 2)) = (0 : Fin (m + 1)).castSucc := rfl
    have hstar : (starGraph (0 : Fin (m + 2))).Adj
        (e ⟨a.1, hmem_of_ne a.2 hav⟩).castSucc (e ⟨b.1, hmem_of_ne b.2 hbv⟩).castSucc ↔
        (starGraph (0 : Fin (m + 1))).Adj
          (e ⟨a.1, hmem_of_ne a.2 hav⟩) (e ⟨b.1, hmem_of_ne b.2 hbv⟩) := by
      rw [starGraph_adj, starGraph_adj, h0, ne_eq, ne_eq,
        Fin.castSucc_inj, Fin.castSucc_inj, Fin.castSucc_inj]
    rw [hstar, e.map_rel_iff, induce_adj]
    exact (H.deleteIncidenceSet_adj).trans ⟨fun h ↦ h.1, fun h ↦ ⟨h, hav, hbv⟩⟩

end SupportAndStarHelpers

end Papers.arxiv_2205_03357

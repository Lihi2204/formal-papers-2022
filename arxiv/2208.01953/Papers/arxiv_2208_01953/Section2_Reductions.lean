module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajinkya Gaikwad, Hitendra Kumar, Soumen
   Maity, Saket Saurabh, Shuvam Kant Tripathi, "Maximum Minimal Feedback Vertex Set: A
   Parameterized Perspective", arXiv:2208.01953, https://arxiv.org/abs/2208.01953. Original
   paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_01953.Defs

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Card
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Section 2: Extension Max Min FVS Reductions and Counterexamples

Formalizes the reduction rules and structural counterexamples of Section 2 (`main.tex:260-574`) of
`arXiv:2208.01953`:

* **Reduction EMMFVS 2** (`Red2`, `main.tex:286-289`): proved sound for all $k \in \mathbb{N}$
  (`reduction_emmfvs_2_safe`).
* **Reduction EMMFVS 3** (`Red3`, `main.tex:293-295`): proved sound via edge contraction
  (`contractEdge`, `reduction_emmfvs_3_safe`).
* **Reduction EMMFVS 1** (`Red1`, `main.tex:278-281`): refuted on valid instances
  (`refutation_reduction_emmfvs_1_k1`, `refutation_reduction_emmfvs_1_minimal`), with sharp repairs
  (`reduction_emmfvs_1_repaired_isolated`, `reduction_emmfvs_1_repaired_exclude`).
* **Intermediate §2.1 claims**: refutation of the $k = 0$ stopping rule (`main.tex:543-547`,
  `refutation_emmfvs_k_zero_base_case`) and the Subsubcase 2.2.1 vertex swap
  (`main.tex:532-533`, `refutation_subsubcase_2_2_1_replacement`).

## Main definitions

* `Papers.arxiv_2208_01953.contractEdge`: contraction of an edge $(u, v)$ onto
  $V \setminus \{v\}$.
* `Papers.arxiv_2208_01953.twoTriangles`, `diamondGraph`, `swapCounterGraph`: finite witness
  graphs for the Section 2 refutations.

## Main results

* `Papers.arxiv_2208_01953.isAcyclic_induce_insert_iff`,
  `Papers.arxiv_2208_01953.isAcyclic_induce_insert_of_deg_le_one`: acyclicity under inserting a
  vertex.
* `Papers.arxiv_2208_01953.reduction_emmfvs_2_safe`: safety of Reduction EMMFVS 2.
* `Papers.arxiv_2208_01953.reduction_emmfvs_3_safe`: safety of Reduction EMMFVS 3.
* `Papers.arxiv_2208_01953.refutation_reduction_emmfvs_1_k1`,
  `Papers.arxiv_2208_01953.refutation_reduction_emmfvs_1_minimal`,
  `Papers.arxiv_2208_01953.reduction_emmfvs_1_repaired_isolated`,
  `Papers.arxiv_2208_01953.reduction_emmfvs_1_repaired_exclude`: refutation and sharp repairs of
  Reduction EMMFVS 1.
* `Papers.arxiv_2208_01953.refutation_emmfvs_k_zero_base_case`,
  `Papers.arxiv_2208_01953.refutation_subsubcase_2_2_1_replacement`: refutations of the §2.1
  base case and Subsubcase 2.2.1 vertex swap.
-/

public section

namespace Papers.arxiv_2208_01953

/-! ### Helper lemmas: inserting a vertex into an acyclic induced subgraph -/

section AcyclicHelpers

variable {V : Type*} {G : SimpleGraph V}

/-- Inserting `a ∉ A` into an acyclic induced subgraph `G[A]` preserves acyclicity iff no two
distinct neighbors of `a` in `A` are reachable from each other in `G[A]`. -/
theorem isAcyclic_induce_insert_iff {A : Set V} (hA : (G.induce A).IsAcyclic)
    {a : V} (ha : a ∉ A) :
    (G.induce (insert a A)).IsAcyclic ↔
      ∀ x (hx : x ∈ A) y (hy : y ∈ A), x ≠ y → G.Adj a x → G.Adj a y →
        ¬ (G.induce A).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hEq : insert a A = A ∪ {a} := Set.union_singleton.symm
  rw [hEq, ← not_iff_not, acyclic_add_vertex_iff ha hA]
  push Not
  rfl

/-- Adding a vertex `a ∉ A` with at most one neighbor in `A` preserves acyclicity of `G[A]`. -/
theorem isAcyclic_induce_insert_of_deg_le_one {A : Set V} (hA : (G.induce A).IsAcyclic)
    {a : V} (ha : a ∉ A) (hdeg : ∀ x ∈ A, ∀ y ∈ A, G.Adj a x → G.Adj a y → x = y) :
    (G.induce (insert a A)).IsAcyclic := by
  rw [isAcyclic_induce_insert_iff hA ha]
  intro x hx y hy hne hax hay _
  exact hne (hdeg x hx y hy hax hay)

/-- Removing a vertex `v` from an induced subgraph corresponds to restricting the complement. -/
private def induceComplDeleteIso {V : Type*} (G : SimpleGraph V) (v : V) (S : Set V)
    (hv : v ∈ S) :
    G.induce Sᶜ ≃g (G.induce {w : V | w ≠ v}).induce
      ({x : {w // w ≠ v} | x.1 ∈ S}ᶜ) where
  toFun x := ⟨⟨x.1, fun h => x.2 (h ▸ hv)⟩, x.2⟩
  invFun x := ⟨x.1.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end AcyclicHelpers

/-! ### Reduction EMMFVS 2 (`Red2`, `main.tex:286-289`) -/

section Reduction2

variable {V : Type*} [Finite V] [DecidableEq V]

/-- **Reduction EMMFVS 2** (`main.tex:286-289`): if `v ∉ W₁ ∪ W₂` creates a cycle with `W₂`,
then every solution contains `v`, and deleting `v` while decreasing `k` by `1` (in `ℕ`) yields an
equivalent instance. -/
theorem reduction_emmfvs_2_safe (G : SimpleGraph V) (W1 W2 : Finset V) (k : ℕ)
    {v : V} (hv1 : v ∉ W1) (hv2 : v ∉ W2)
    (hcyc : ¬ (G.induce (insert v (W2 : Set V))).IsAcyclic) :
    (∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧
      W1 ⊆ S ∧ Disjoint W2 S ∧ k ≤ (S \ W1).card) ↔
    (∃ S' : Finset {w : V // w ≠ v},
      IsMinimalFeedbackVertexSet (G.induce {w : V | w ≠ v}) (S' : Set _) ∧
      (∀ x : {w : V // w ≠ v}, x.1 ∈ W1 → x ∈ S') ∧
      (∀ x : {w : V // w ≠ v}, x.1 ∈ W2 → x ∉ S') ∧
      k - 1 ≤ (S'.filter fun x => x.1 ∉ W1).card) := by
  have := Fintype.ofFinite V
  let G' := G.induce {w : V | w ≠ v}
  constructor
  · rintro ⟨S, hS, hW1, hW2, hcard⟩
    have hvS : v ∈ S := by
      by_contra hvnot
      have hsub : insert v (W2 : Set V) ⊆ (S : Set V)ᶜ := by
        intro x hx
        rcases Set.mem_insert_iff.mp hx with rfl | hx2
        · exact hvnot
        · exact Finset.disjoint_left.mp hW2 hx2
      exact hcyc ((isMinimalFeedbackVertexSet_iff.mp hS).1.embedding (G.induceHomOfLE hsub))
    let S' : Finset {w : V // w ≠ v} := Finset.univ.filter fun x => x.1 ∈ S
    have hS'_set : (S' : Set {w : V // w ≠ v}) = {x | x.1 ∈ (S : Set V)} := by
      ext x; simp [S']
    refine ⟨S', ?_, ?_, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff] at hS ⊢
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.isFeedbackVertexSet_iff, hS'_set]
        exact (induceComplDeleteIso G v (S : Set V) hvS).isAcyclic_iff.mp hS.1
      · intro x hx hFVS'
        have hxS : x.1 ∈ (S : Set V) := by simpa [S'] using hx
        have hEq : ({y : {w // w ≠ v} | y.1 ∈ (S : Set V) \ {x.1}}) =
            (S' : Set _) \ {x} := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
            Finset.mem_coe, S', Finset.mem_filter, Finset.mem_univ, true_and, Subtype.ext_iff]
        have hv_diff : v ∈ (S : Set V) \ {x.1} := ⟨hvS, x.2.symm⟩
        rw [SimpleGraph.isFeedbackVertexSet_iff, ← hEq] at hFVS'
        have hFVS : G.IsFeedbackVertexSet ((S : Set V) \ {x.1}) := by
          rw [SimpleGraph.isFeedbackVertexSet_iff]
          exact (induceComplDeleteIso G v ((S : Set V) \ {x.1}) hv_diff).isAcyclic_iff.mpr hFVS'
        exact hS.2 x.1 hxS hFVS
    · intro x hx
      simp [S', hW1 hx]
    · intro x hx
      simp [S', Finset.disjoint_left.mp hW2 hx]
    · have hbij : (S'.filter fun x => x.1 ∉ W1).card = ((S \ W1).erase v).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, S', Finset.mem_univ, true_and] at hx
          exact Finset.mem_erase.mpr ⟨x.2, Finset.mem_sdiff.mpr ⟨hx.1, hx.2⟩⟩
        · intro _ _ _ _ h
          exact Subtype.ext h
        · intro y hy
          obtain ⟨hyne, hysdiff⟩ := Finset.mem_erase.mp hy
          obtain ⟨hyS, hyW1⟩ := Finset.mem_sdiff.mp hysdiff
          exact ⟨⟨y, hyne⟩, by simp [S', hyS, hyW1], rfl⟩
      have hv_in : v ∈ S \ W1 := Finset.mem_sdiff.mpr ⟨hvS, hv1⟩
      rw [hbij, Finset.card_erase_of_mem hv_in]
      omega
  · rintro ⟨S', hS', hW1', hW2', hcard'⟩
    let S : Finset V := insert v (S'.map ⟨Subtype.val, Subtype.val_injective⟩)
    have hvS : v ∈ (S : Set V) := Finset.mem_insert_self v _
    have hS'_eq : {x : {w : V // w ≠ v} | x.1 ∈ (S : Set V)} = (S' : Set _) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_insert, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro (h | ⟨y, hy, hyx⟩)
        · exact (x.2 h).elim
        · exact Subtype.ext hyx ▸ hy
      · intro hx
        exact Or.inr ⟨x, hx, rfl⟩
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff] at hS' ⊢
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.isFeedbackVertexSet_iff]
        have hFVS' : (G'.induce {x : {w // w ≠ v} | x.1 ∈ (S : Set V)}ᶜ).IsAcyclic := by
          rw [hS'_eq]
          exact hS'.1
        exact (induceComplDeleteIso G v (S : Set V) hvS).isAcyclic_iff.mpr hFVS'
      · intro u hu hFVS
        by_cases huv : u = v
        · subst huv
          have hsub : insert u (W2 : Set V) ⊆ ((S : Set V) \ {u})ᶜ := by
            intro x hx
            simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff, not_and,
              not_not]
            intro hxS
            rcases Set.mem_insert_iff.mp hx with rfl | hx2
            · rfl
            · by_contra hne
              have hxS' : (⟨x, hne⟩ : {w // w ≠ u}) ∈ S' := by
                have : (⟨x, hne⟩ : {w // w ≠ u}) ∈ (S' : Set _) := by
                  rw [← hS'_eq]; exact hxS
                exact this
              exact hW2' ⟨x, hne⟩ hx2 hxS'
          exact hcyc (hFVS.embedding (G.induceHomOfLE hsub))
        · have huS' : (⟨u, huv⟩ : {w // w ≠ v}) ∈ (S' : Set _) := by
            rw [← hS'_eq]; exact hu
          have hv_diff : v ∈ (S : Set V) \ {u} := ⟨hvS, fun h => huv h.symm⟩
          have hEq : {x : {w // w ≠ v} | x.1 ∈ (S : Set V) \ {u}} =
              (S' : Set _) \ {⟨u, huv⟩} := by
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff,
              Subtype.ext_iff]
            have : x.1 ∈ (S : Set V) ↔ x ∈ (S' : Set _) := by
              rw [← hS'_eq]; rfl
            rw [this]
          have hFVS' : G'.IsFeedbackVertexSet ((S' : Set _) \ {⟨u, huv⟩}) := by
            rw [SimpleGraph.isFeedbackVertexSet_iff, ← hEq]
            exact (induceComplDeleteIso G v ((S : Set V) \ {u}) hv_diff).isAcyclic_iff.mp hFVS
          exact hS'.2 ⟨u, huv⟩ huS' hFVS'
    · intro x hx
      have hne : x ≠ v := fun h => hv1 (h ▸ hx)
      exact Finset.mem_insert_of_mem
        (Finset.mem_map.mpr ⟨⟨x, hne⟩, hW1' ⟨x, hne⟩ hx, rfl⟩)
    · rw [Finset.disjoint_left]
      intro x hx2 hxS
      rcases Finset.mem_insert.mp hxS with rfl | hxmap
      · exact hv2 hx2
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hxmap
        exact hW2' y hx2 hy
    · have hbij : (S'.filter fun x => x.1 ∉ W1).card = ((S \ W1).erase v).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxS', hxW1⟩ := Finset.mem_filter.mp hx
          refine Finset.mem_erase.mpr ⟨x.2, Finset.mem_sdiff.mpr ⟨?_, hxW1⟩⟩
          exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨x, hxS', rfl⟩)
        · intro _ _ _ _ h
          exact Subtype.ext h
        · intro y hy
          obtain ⟨hyne, hysdiff⟩ := Finset.mem_erase.mp hy
          obtain ⟨hyS, hyW1⟩ := Finset.mem_sdiff.mp hysdiff
          rcases Finset.mem_insert.mp hyS with rfl | hymap
          · exact (hyne rfl).elim
          · obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hymap
            exact ⟨z, Finset.mem_filter.mpr ⟨hz, hyW1⟩, rfl⟩
      have hv_in : v ∈ S \ W1 := Finset.mem_sdiff.mpr ⟨Finset.mem_insert_self v _, hv1⟩
      have hpos : 1 ≤ (S \ W1).card := Finset.one_le_card.mpr ⟨v, hv_in⟩
      rw [Finset.card_erase_of_mem hv_in] at hbij
      omega

end Reduction2

/-! ### Reduction EMMFVS 3 (`Red3`, `main.tex:293-295`) -/

section Reduction3

variable {V : Type*}

/-- Edge contraction of `(u, v)` in `G`: merge `v` into `u` on the vertex set `{w : V // w ≠ v}`. -/
def contractEdge (G : SimpleGraph V) (u v : V) : SimpleGraph {w : V // w ≠ v} where
  Adj a b := a ≠ b ∧ (G.Adj a.1 b.1 ∨ (a.1 = u ∧ G.Adj v b.1) ∨ (b.1 = u ∧ G.Adj v a.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by
    rcases h with h | ⟨ha, hvb⟩ | ⟨hb, hva⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨ha, hvb⟩)
    · exact Or.inr (Or.inl ⟨hb, hva⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

private lemma reachable_insert_leaf_iff {G : SimpleGraph V} {A : Set V} {u x y : V}
    (hu : u ∉ A) (hx : x ∈ A) (hy : y ∈ A) (hux : G.Adj u x)
    (huniq : ∀ w ∈ A, G.Adj u w → w = x) :
    (G.induce (insert u A)).Reachable ⟨u, Or.inl rfl⟩ ⟨y, Or.inr hy⟩ ↔
      (G.induce A).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  constructor
  · intro hr
    obtain ⟨p, hp⟩ := hr.exists_isPath
    cases hp_eq : p with
    | nil =>
      exact (hu (by simpa [Subtype.ext_iff] using hy)).elim
    | @cons _ b _ hadj rest =>
      have hb_ne : b ≠ ⟨u, Or.inl rfl⟩ := hadj.ne.symm
      have hbA : b.1 ∈ A := by
        rcases b.2 with hbu | h
        · exact (hb_ne (Subtype.ext hbu)).elim
        · exact h
      have hbx : b.1 = x := huniq b.1 hbA hadj
      have hnd : p.support.Nodup := hp.support_nodup
      rw [hp_eq, SimpleGraph.Walk.support_cons] at hnd
      have hu_not_rest : (⟨u, Or.inl rfl⟩ : {w // w ∈ insert u A}) ∉ rest.support :=
        (List.nodup_cons.mp hnd).1
      have hlift : ∀ {a c : {w // w ∈ insert u A}} (q : (G.induce (insert u A)).Walk a c),
          (⟨u, Or.inl rfl⟩ : {w // w ∈ insert u A}) ∉ q.support →
          ∀ (haA : a.1 ∈ A) (hcA : c.1 ∈ A), (G.induce A).Reachable ⟨a.1, haA⟩ ⟨c.1, hcA⟩ := by
        intro a c q
        induction q with
        | @nil u1 =>
          intro _ haA _
          exact SimpleGraph.Reachable.refl (⟨u1.1, haA⟩ : {w // w ∈ A})
        | @cons a1 b1 c1 hadj1 q1 ih1 =>
          intro hnot haA hcA
          have hb1_ne : b1 ≠ ⟨u, Or.inl rfl⟩ := fun h =>
            hnot (by
              rw [SimpleGraph.Walk.support_cons]
              exact List.mem_cons_of_mem _ (h ▸ q1.start_mem_support))
          have hb1A : b1.1 ∈ A := by
            rcases b1.2 with h | h
            · exact (hb1_ne (Subtype.ext h)).elim
            · exact h
          have hnot1 : (⟨u, Or.inl rfl⟩ : {w // w ∈ insert u A}) ∉ q1.support := fun h =>
            hnot (by rw [SimpleGraph.Walk.support_cons]; exact List.mem_cons_of_mem _ h)
          have hstep : (G.induce A).Adj ⟨a1.1, haA⟩ ⟨b1.1, hb1A⟩ := hadj1
          exact hstep.reachable.trans (ih1 hnot1 hb1A hcA)
      have hreach := hlift rest hu_not_rest hbA hy
      exact (show (⟨b.1, hbA⟩ : {w // w ∈ A}) = ⟨x, hx⟩ from Subtype.ext hbx) ▸ hreach
  · rintro ⟨p⟩
    have hstep : (G.induce (insert u A)).Adj ⟨u, Or.inl rfl⟩ ⟨x, Or.inr hx⟩ := hux
    have hmap := p.map (G.induceHomOfLE (Set.subset_insert u A)).toHom
    exact hstep.reachable.trans (SimpleGraph.Walk.reachable hmap)

private lemma contractEdge_fvs_equivalences {G : SimpleGraph V} {u v x y : V}
    (huv : G.Adj u v) (hux : G.Adj u x) (hvy : G.Adj v y)
    (hNu : ∀ w, G.Adj u w → w = v ∨ w = x)
    (hNv : ∀ w, G.Adj v w → w = u ∨ w = y)
    (hxy : x ≠ y) (hyu : y ≠ u)
    {T : Set V} (huT : u ∉ T) (hvT : v ∉ T) :
    let T' : Set {w : V // w ≠ v} := {w | w.1 ∈ T}
    let u' : {w : V // w ≠ v} := ⟨u, huv.ne⟩
    (G.IsFeedbackVertexSet T ↔ (contractEdge G u v).IsFeedbackVertexSet T') ∧
    (G.IsFeedbackVertexSet (insert u T) ↔
      (contractEdge G u v).IsFeedbackVertexSet (insert u' T')) ∧
    (G.IsFeedbackVertexSet (insert v T) ↔
      (contractEdge G u v).IsFeedbackVertexSet (insert u' T')) := by
  intro T' u'
  let A : Set V := (insert u (insert v T))ᶜ
  let A' : Set {w : V // w ≠ v} := (insert u' T')ᶜ
  have huA : u ∉ A := fun h => h (Or.inl rfl)
  have hvA : v ∉ A := fun h => h (Or.inr (Or.inl rfl))
  have hu'A' : u' ∉ A' := fun h => h (Or.inl rfl)
  let eA : G.induce A ≃g (contractEdge G u v).induce A' :=
    { toFun := fun a => ⟨⟨a.1, fun h => hvA (h ▸ a.2)⟩, by
        intro h
        rcases h with h1 | h2
        · have ha_eq : a.1 = u := congrArg Subtype.val h1
          exact huA (ha_eq ▸ a.2)
        · exact a.2 (Or.inr (Or.inr h2))⟩
      invFun := fun a => ⟨a.1.1, by
        intro h
        rcases h with h1 | h2 | h3
        · exact a.2 (Or.inl (Subtype.ext h1))
        · exact a.1.2 h2
        · exact a.2 (Or.inr h3)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := by
        intro a b
        constructor
        · rintro ⟨_, h | ⟨ha, _⟩ | ⟨hb, _⟩⟩
          · exact h
          · exact (huA (ha ▸ a.2)).elim
          · exact (huA (hb ▸ b.2)).elim
        · intro hab
          exact ⟨fun h => hab.ne (Subtype.ext (congrArg (fun z : {w // w ≠ v} => z.1) h)),
            Or.inl hab⟩ }
  have hT_u : (insert u T)ᶜ = insert v A := by
    ext w
    simp only [A, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
    by_cases hwv : w = v
    · subst hwv; simp [huv.ne.symm, hvT]
    · simp [hwv]
  have hT_v : (insert v T)ᶜ = insert u A := by
    ext w
    simp only [A, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
    by_cases hwu : w = u
    · subst hwu; simp [huv.ne, huT]
    · simp [hwu]
  have hT_eq : Tᶜ = insert v (insert u A) := by
    ext w
    simp only [A, Set.mem_compl_iff, Set.mem_insert_iff, not_or]
    by_cases hwv : w = v
    · subst hwv; simp [hvT]
    · by_cases hwu : w = u
      · subst hwu; simp [huT]
      · simp [hwu, hwv]
  have hT'_eq : T'ᶜ = insert u' A' := by
    ext w
    simp only [A', Set.mem_compl_iff, Set.mem_insert_iff, not_or]
    by_cases hwu : w = u'
    · subst hwu; simp [T', u', huT]
    · simp [hwu]
  have hdeg_v_A : ∀ a ∈ A, ∀ b ∈ A, G.Adj v a → G.Adj v b → a = b := by
    intro a ha b hb hva hvb
    have ha' : a = y := (hNv a hva).resolve_left (fun h => huA (h ▸ ha))
    have hb' : b = y := (hNv b hvb).resolve_left (fun h => huA (h ▸ hb))
    exact ha'.trans hb'.symm
  have hdeg_u_A : ∀ a ∈ A, ∀ b ∈ A, G.Adj u a → G.Adj u b → a = b := by
    intro a ha b hb hua hub
    have ha' : a = x := (hNu a hua).resolve_left (fun h => hvA (h ▸ ha))
    have hb' : b = x := (hNu b hub).resolve_left (fun h => hvA (h ▸ hb))
    exact ha'.trans hb'.symm
  have h2 : G.IsFeedbackVertexSet (insert u T) ↔
      (contractEdge G u v).IsFeedbackVertexSet (insert u' T') := by
    rw [SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff, hT_u]
    change (G.induce (insert v A)).IsAcyclic ↔ ((contractEdge G u v).induce A').IsAcyclic
    rw [← eA.isAcyclic_iff]
    exact ⟨fun h => h.embedding (G.induceHomOfLE (Set.subset_insert v A)),
      fun h => isAcyclic_induce_insert_of_deg_le_one h hvA hdeg_v_A⟩
  have h3 : G.IsFeedbackVertexSet (insert v T) ↔
      (contractEdge G u v).IsFeedbackVertexSet (insert u' T') := by
    rw [SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff, hT_v]
    change (G.induce (insert u A)).IsAcyclic ↔ ((contractEdge G u v).induce A').IsAcyclic
    rw [← eA.isAcyclic_iff]
    exact ⟨fun h => h.embedding (G.induceHomOfLE (Set.subset_insert u A)),
      fun h => isAcyclic_induce_insert_of_deg_le_one h huA hdeg_u_A⟩
  refine ⟨?_, h2, h3⟩
  rw [SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff, hT_eq, hT'_eq]
  have h1_iff : (G.induce (insert v (insert u A))).IsAcyclic ↔
      (G.induce A).IsAcyclic ∧
        ¬ ∃ (hxA : x ∈ A) (hyA : y ∈ A), (G.induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ := by
    constructor
    · intro hG
      have hAu : (G.induce (insert u A)).IsAcyclic :=
        hG.embedding (G.induceHomOfLE (Set.subset_insert v _))
      have hA : (G.induce A).IsAcyclic := hAu.embedding (G.induceHomOfLE (Set.subset_insert u A))
      refine ⟨hA, ?_⟩
      rintro ⟨hxA, hyA, hreach⟩
      have hv_not : v ∉ insert u A := fun h => by
        rcases h with h1 | h2
        · exact huv.ne h1.symm
        · exact hvA h2
      have hcrit := (isAcyclic_induce_insert_iff hAu hv_not).mp hG
      have hreach_u : (G.induce (insert u A)).Reachable ⟨u, Or.inl rfl⟩ ⟨y, Or.inr hyA⟩ :=
        (reachable_insert_leaf_iff huA hxA hyA hux fun w hw h =>
          (hNu w h).resolve_left fun h' => hvA (h' ▸ hw)).mpr hreach
      exact hcrit u (Or.inl rfl) y (Or.inr hyA) hyu.symm huv.symm hvy hreach_u
    · rintro ⟨hA, hnoreach⟩
      have hAu : (G.induce (insert u A)).IsAcyclic :=
        isAcyclic_induce_insert_of_deg_le_one hA huA hdeg_u_A
      have hv_not : v ∉ insert u A := fun h => by
        rcases h with h1 | h2
        · exact huv.ne h1.symm
        · exact hvA h2
      rw [isAcyclic_induce_insert_iff hAu hv_not]
      intro a ha b hb hne hva hvb hreach
      have ha_eq : a = u ∨ a = y := hNv a hva
      have hb_eq : b = u ∨ b = y := hNv b hvb
      have hcase : ∀ (hyA : y ∈ A),
          (G.induce (insert u A)).Reachable ⟨u, Or.inl rfl⟩ ⟨y, Or.inr hyA⟩ → False := by
        intro hyA hr
        by_cases hxA : x ∈ A
        · exact hnoreach ⟨hxA, hyA, (reachable_insert_leaf_iff huA hxA hyA hux fun w hw h =>
            (hNu w h).resolve_left fun h' => hvA (h' ▸ hw)).mp hr⟩
        · obtain ⟨p, _⟩ := hr.exists_isPath
          cases p with
          | nil => exact hyu rfl
          | @cons _ w _ hadj _ =>
            rcases hNu w.1 hadj with hwv | hwx
            · exact hv_not (hwv ▸ w.2)
            · rcases w.2 with hwu | hwA
              · exact hux.ne (hwu.symm.trans hwx)
              · exact hxA (hwx ▸ hwA)
      rcases ha_eq with hau | hay <;> rcases hb_eq with hbu | hby
      · exact hne (hau.trans hbu.symm)
      · have hyA : y ∈ A := by
          rcases hb with h | h
          · exact (hyu (hby.symm.trans h)).elim
          · exact hby ▸ h
        exact hcase hyA ((show (⟨a, ha⟩ : {w // w ∈ insert u A}) = ⟨u, Or.inl rfl⟩ from
          Subtype.ext hau) ▸ (show (⟨b, hb⟩ : {w // w ∈ insert u A}) = ⟨y, Or.inr hyA⟩ from
          Subtype.ext hby) ▸ hreach)
      · have hyA : y ∈ A := by
          rcases ha with h | h
          · exact (hyu (hay.symm.trans h)).elim
          · exact hay ▸ h
        exact hcase hyA ((show (⟨b, hb⟩ : {w // w ∈ insert u A}) = ⟨u, Or.inl rfl⟩ from
          Subtype.ext hbu) ▸ (show (⟨a, ha⟩ : {w // w ∈ insert u A}) = ⟨y, Or.inr hyA⟩ from
          Subtype.ext hay) ▸ hreach.symm)
      · exact hne (hay.trans hby.symm)
  have h2_iff : ((contractEdge G u v).induce (insert u' A')).IsAcyclic ↔
      (G.induce A).IsAcyclic ∧
        ¬ ∃ (hxA : x ∈ A) (hyA : y ∈ A), (G.induce A).Reachable ⟨x, hxA⟩ ⟨y, hyA⟩ := by
    constructor
    · intro hG'
      have hA' : ((contractEdge G u v).induce A').IsAcyclic :=
        hG'.embedding ((contractEdge G u v).induceHomOfLE (Set.subset_insert u' A'))
      have hA : (G.induce A).IsAcyclic := eA.isAcyclic_iff.mpr hA'
      refine ⟨hA, ?_⟩
      rintro ⟨hxA, hyA, hreach⟩
      have hcrit := (isAcyclic_induce_insert_iff hA' hu'A').mp hG'
      let x' : {w // w ∈ A'} := eA ⟨x, hxA⟩
      let y' : {w // w ∈ A'} := eA ⟨y, hyA⟩
      have hx'ne : x'.1 ≠ y'.1 := fun h => hxy (congrArg Subtype.val h)
      have hadj_x : (contractEdge G u v).Adj u' x'.1 :=
        ⟨fun h => hux.ne (congrArg Subtype.val h), Or.inl hux⟩
      have hadj_y : (contractEdge G u v).Adj u' y'.1 :=
        ⟨fun h => hyu (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hvy⟩)⟩
      have hreach' : ((contractEdge G u v).induce A').Reachable x' y' :=
        (eA.reachable_iff (u := ⟨x, hxA⟩) (v := ⟨y, hyA⟩)).mpr hreach
      exact hcrit x'.1 x'.2 y'.1 y'.2 hx'ne hadj_x hadj_y hreach'
    · rintro ⟨hA, hnoreach⟩
      have hA' : ((contractEdge G u v).induce A').IsAcyclic := eA.isAcyclic_iff.mp hA
      rw [isAcyclic_induce_insert_iff hA' hu'A']
      intro a ha b hb hne hua hub hreach
      have hNu' : ∀ (w : {z // z ≠ v}) (hw : w ∈ A'), (contractEdge G u v).Adj u' w →
          w.1 = x ∨ w.1 = y := by
        intro w hw
        rintro ⟨_, h | ⟨_, hvw⟩ | ⟨hwu, _⟩⟩
        · exact Or.inl ((hNu w.1 h).resolve_left w.2)
        · exact Or.inr ((hNv w.1 hvw).resolve_left fun h => hw (Or.inl (Subtype.ext h)))
        · exact (hw (Or.inl (Subtype.ext hwu))).elim
      rcases hNu' a ha hua with hax | hay <;> rcases hNu' b hb hub with hbx | hby
      · exact hne (Subtype.ext (hax.trans hbx.symm))
      · have hxA : x ∈ A := hax ▸ (eA.symm ⟨a, ha⟩).2
        have hyA : y ∈ A := hby ▸ (eA.symm ⟨b, hb⟩).2
        have hr := (eA.reachable_iff (u := eA.symm ⟨a, ha⟩) (v := eA.symm ⟨b, hb⟩)).mp
          (by simpa using hreach)
        exact hnoreach ⟨hxA, hyA,
          (show eA.symm ⟨a, ha⟩ = ⟨x, hxA⟩ from Subtype.ext hax) ▸
          (show eA.symm ⟨b, hb⟩ = ⟨y, hyA⟩ from Subtype.ext hby) ▸ hr⟩
      · have hxA : x ∈ A := hbx ▸ (eA.symm ⟨b, hb⟩).2
        have hyA : y ∈ A := hay ▸ (eA.symm ⟨a, ha⟩).2
        have hr := (eA.reachable_iff (u := eA.symm ⟨b, hb⟩) (v := eA.symm ⟨a, ha⟩)).mp
          (by simpa using hreach.symm)
        exact hnoreach ⟨hxA, hyA,
          (show eA.symm ⟨b, hb⟩ = ⟨x, hxA⟩ from Subtype.ext hbx) ▸
          (show eA.symm ⟨a, ha⟩ = ⟨y, hyA⟩ from Subtype.ext hay) ▸ hr⟩
      · exact hne (Subtype.ext (hay.trans hby.symm))
  rw [h1_iff, h2_iff]

/-- **Reduction EMMFVS 3** (`main.tex:293-295`): contracting an edge `(u, v)` between two degree-2
vertices outside `W₁ ∪ W₂` with no common neighbor preserves the existence of a minimal FVS `S` with
`W₁ ⊆ S`, `W₂ ∩ S = ∅`, and `|S \ W₁| ≥ k`. -/
theorem reduction_emmfvs_3_safe [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W1 W2 : Finset V) (k : ℕ) {u v : V}
    (huv : G.Adj u v) (hdu : G.degree u = 2) (hdv : G.degree v = 2)
    (hdisj : Disjoint (G.neighborFinset u) (G.neighborFinset v))
    (hu1 : u ∉ W1) (hu2 : u ∉ W2) (hv1 : v ∉ W1) (hv2 : v ∉ W2) :
    (∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧
      W1 ⊆ S ∧ Disjoint W2 S ∧ k ≤ (S \ W1).card) ↔
    (∃ S' : Finset {w : V // w ≠ v},
      IsMinimalFeedbackVertexSet (contractEdge G u v) (S' : Set _) ∧
      (∀ w : {w : V // w ≠ v}, w.1 ∈ W1 → w ∈ S') ∧
      (∀ w : {w : V // w ≠ v}, w.1 ∈ W2 → w ∉ S') ∧
      k ≤ (S'.filter fun w => w.1 ∉ W1).card) := by
  have hv_mem_Nu : v ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u v).mpr huv
  have hu_mem_Nv : u ∈ G.neighborFinset v := (SimpleGraph.mem_neighborFinset G v u).mpr huv.symm
  have hcard_u : ((G.neighborFinset u).erase v).card = 1 := by
    rw [Finset.card_erase_of_mem hv_mem_Nu, SimpleGraph.card_neighborFinset_eq_degree, hdu]
  have hcard_v : ((G.neighborFinset v).erase u).card = 1 := by
    rw [Finset.card_erase_of_mem hu_mem_Nv, SimpleGraph.card_neighborFinset_eq_degree, hdv]
  obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hcard_u
  obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hcard_v
  have hx_mem : x ∈ (G.neighborFinset u).erase v := hx_eq ▸ Finset.mem_singleton_self x
  have hy_mem : y ∈ (G.neighborFinset v).erase u := hy_eq ▸ Finset.mem_singleton_self y
  have hux : G.Adj u x := (SimpleGraph.mem_neighborFinset G u x).mp (Finset.mem_erase.mp hx_mem).2
  have hyu : y ≠ u := (Finset.mem_erase.mp hy_mem).1
  have hvy : G.Adj v y := (SimpleGraph.mem_neighborFinset G v y).mp (Finset.mem_erase.mp hy_mem).2
  have hxy : x ≠ y := fun h =>
    Finset.disjoint_left.mp hdisj ((SimpleGraph.mem_neighborFinset G u x).mpr hux)
      ((SimpleGraph.mem_neighborFinset G v x).mpr (h ▸ hvy))
  have hNu : ∀ w, G.Adj u w → w = v ∨ w = x := by
    intro w hw
    by_cases hwv : w = v
    · exact Or.inl hwv
    · right
      have : w ∈ (G.neighborFinset u).erase v :=
        Finset.mem_erase.mpr ⟨hwv, (SimpleGraph.mem_neighborFinset G u w).mpr hw⟩
      rw [hx_eq, Finset.mem_singleton] at this
      exact this
  have hNv : ∀ w, G.Adj v w → w = u ∨ w = y := by
    intro w hw
    by_cases hwu : w = u
    · exact Or.inl hwu
    · right
      have : w ∈ (G.neighborFinset v).erase u :=
        Finset.mem_erase.mpr ⟨hwu, (SimpleGraph.mem_neighborFinset G v w).mpr hw⟩
      rw [hy_eq, Finset.mem_singleton] at this
      exact this
  let u' : {w : V // w ≠ v} := ⟨u, huv.ne⟩
  let G' := contractEdge G u v
  constructor
  · rintro ⟨S, hS, hW1, hW2, hcard⟩
    have hnot_both : ¬ (u ∈ S ∧ v ∈ S) := by
      rintro ⟨huS, hvS⟩
      rw [isMinimalFeedbackVertexSet_iff] at hS
      refine hS.2 u huS ?_
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      have hcompl : ((S : Set V) \ {u})ᶜ = insert u (S : Set V)ᶜ := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff]; tauto
      rw [hcompl]
      refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h huS) fun a ha b hb hua hub => ?_
      have ha' : a = x := (hNu a hua).resolve_left (fun h => ha (h ▸ hvS))
      have hb' : b = x := (hNu b hub).resolve_left (fun h => hb (h ▸ hvS))
      exact ha'.trans hb'.symm
    let T : Finset V := (S.erase u).erase v
    have huT : u ∉ (T : Set V) := by simp [T]
    have hvT : v ∉ (T : Set V) := by simp [T]
    let T' : Finset {w : V // w ≠ v} := Finset.univ.filter fun w => w.1 ∈ T
    have hT'_set : (T' : Set {w : V // w ≠ v}) = {w | w.1 ∈ (T : Set V)} := by
      ext w; simp [T']
    have hT'_mem_S : ∀ {w : {z // z ≠ v}}, w ∈ T' → w.1 ∈ S := by
      intro w hw
      have h1 : w.1 ∈ (S.erase u).erase v := by simpa [T', T] using hw
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2
    have heq_T := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT hvT
    by_cases huS : u ∈ S
    · have hvS : v ∉ S := fun hv => hnot_both ⟨huS, hv⟩
      have hS_eq : (S : Set V) = insert u (T : Set V) := by
        ext w
        simp only [Finset.mem_coe, Set.mem_insert_iff, T, Finset.mem_erase]
        constructor
        · intro hw
          by_cases hwu : w = u
          · exact Or.inl hwu
          · exact Or.inr ⟨fun hwv => hvS (hwv ▸ hw), hwu, hw⟩
        · rintro (rfl | ⟨_, _, hw⟩)
          · exact huS
          · exact hw
      refine ⟨insert u' T', ?_, ?_, ?_, ?_⟩
      · rw [isMinimalFeedbackVertexSet_iff] at hS ⊢
        rw [Finset.coe_insert, hT'_set]
        refine ⟨heq_T.2.1.mp (hS_eq ▸ hS.1), ?_⟩
        intro w hw hFVS'
        rcases Set.mem_insert_iff.mp hw with rfl | hwT'
        · have hdiff : insert u' {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} \ {u'} =
              {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} := by
            ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_ofPred_eq]
            constructor
            · rintro ⟨rfl | h, hne⟩
              · exact (hne rfl).elim
              · exact h
            · intro h
              refine ⟨Or.inr h, fun heq => ?_⟩
              have hz : z.1 = u := congrArg Subtype.val heq
              exact huT (hz ▸ h)
          rw [hdiff] at hFVS'
          have hT_fvs := heq_T.1.mpr hFVS'
          have hS_diff : (S : Set V) \ {u} = (T : Set V) := by
            rw [hS_eq]; ext z; simp [huT]
          exact hS.2 u huS (hS_diff.symm ▸ hT_fvs)
        · have hwT : w.1 ∈ (T : Set V) := hwT'
          have hwne_u : w ≠ u' := fun h => by
            have hw_eq : w.1 = u := congrArg Subtype.val h
            exact huT (hw_eq ▸ hwT)
          let T1 : Set V := (T : Set V) \ {w.1}
          have huT1 : u ∉ T1 := fun h => huT h.1
          have hvT1 : v ∉ T1 := fun h => hvT h.1
          have heq1 := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT1 hvT1
          have hdiff' : insert u' {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} \ {w} =
              insert u' {z : {w // w ≠ v} | z.1 ∈ T1} := by
            ext z
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, T1, Subtype.ext_iff]
            constructor
            · rintro ⟨rfl | hz, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz, hne⟩
            · rintro (rfl | ⟨hz, hne⟩)
              · exact ⟨Or.inl rfl, fun h => hwne_u (Subtype.ext h.symm)⟩
              · exact ⟨Or.inr hz, hne⟩
          rw [hdiff'] at hFVS'
          have hFVS := heq1.2.1.mpr hFVS'
          have hS_diff : (S : Set V) \ {w.1} = insert u T1 := by
            rw [hS_eq]; ext z
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, T1]
            constructor
            · rintro ⟨rfl | hz, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hz, hne⟩
            · rintro (rfl | ⟨hz, hne⟩)
              · exact ⟨Or.inl rfl, fun h => hwne_u (Subtype.ext h.symm)⟩
              · exact ⟨Or.inr hz, hne⟩
          have hwS : w.1 ∈ (S : Set V) := hS_eq.symm ▸ Or.inr hwT
          exact hS.2 w.1 hwS (hS_diff.symm ▸ hFVS)
      · intro w hw1
        have hwS : w.1 ∈ S := hW1 hw1
        by_cases hwu : w.1 = u
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hwu))
        · exact Finset.mem_insert.mpr (Or.inr (by simp [T', T, hwS, hwu, w.2]))
      · intro w hw2 hmem
        rcases Finset.mem_insert.mp hmem with rfl | hwT'
        · exact hu2 hw2
        · exact Finset.disjoint_left.mp hW2 hw2 (hT'_mem_S hwT')
      · have hcard_eq : ((insert u' T').filter fun w => w.1 ∉ W1).card = (S \ W1).card := by
          refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
          · intro w hw
            obtain ⟨hwmem, hwW1⟩ := Finset.mem_filter.mp hw
            refine Finset.mem_sdiff.mpr ⟨?_, hwW1⟩
            rcases Finset.mem_insert.mp hwmem with rfl | hwT'
            · exact huS
            · exact hT'_mem_S hwT'
          · intro _ _ _ _ h; exact Subtype.ext h
          · intro z hz
            obtain ⟨hzS, hzW1⟩ := Finset.mem_sdiff.mp hz
            have hzne_v : z ≠ v := fun h => hvS (h ▸ hzS)
            refine ⟨⟨z, hzne_v⟩, Finset.mem_filter.mpr ⟨?_, hzW1⟩, rfl⟩
            by_cases hzu : z = u
            · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext hzu))
            · exact Finset.mem_insert.mpr (Or.inr (by simp [T', T, hzS, hzu, hzne_v]))
        omega
    · by_cases hvS : v ∈ S
      · have hS_eq : (S : Set V) = insert v (T : Set V) := by
          ext w
          simp only [Finset.mem_coe, Set.mem_insert_iff, T, Finset.mem_erase]
          constructor
          · intro hw
            by_cases hwv : w = v
            · exact Or.inl hwv
            · exact Or.inr ⟨hwv, fun hwu => huS (hwu ▸ hw), hw⟩
          · rintro (rfl | ⟨_, _, hw⟩)
            · exact hvS
            · exact hw
        refine ⟨insert u' T', ?_, ?_, ?_, ?_⟩
        · rw [isMinimalFeedbackVertexSet_iff] at hS ⊢
          rw [Finset.coe_insert, hT'_set]
          refine ⟨heq_T.2.2.mp (hS_eq ▸ hS.1), ?_⟩
          intro w hw hFVS'
          rcases Set.mem_insert_iff.mp hw with rfl | hwT'
          · have hdiff : insert u' {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} \ {u'} =
                {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} := by
              ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_ofPred_eq]
              constructor
              · rintro ⟨rfl | h, hne⟩
                · exact (hne rfl).elim
                · exact h
              · intro h
                refine ⟨Or.inr h, fun heq => ?_⟩
                have hz : z.1 = u := congrArg Subtype.val heq
                exact huT (hz ▸ h)
            rw [hdiff] at hFVS'
            have hT_fvs := heq_T.1.mpr hFVS'
            have hS_diff : (S : Set V) \ {v} = (T : Set V) := by
              rw [hS_eq]; ext z; simp [hvT]
            exact hS.2 v hvS (hS_diff.symm ▸ hT_fvs)
          · have hwT : w.1 ∈ (T : Set V) := hwT'
            have hwne_u : w ≠ u' := fun h => by
              have hw_eq : w.1 = u := congrArg Subtype.val h
              exact huT (hw_eq ▸ hwT)
            let T1 : Set V := (T : Set V) \ {w.1}
            have huT1 : u ∉ T1 := fun h => huT h.1
            have hvT1 : v ∉ T1 := fun h => hvT h.1
            have heq1 := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT1 hvT1
            have hdiff' : insert u' {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} \ {w} =
                insert u' {z : {w // w ≠ v} | z.1 ∈ T1} := by
              ext z
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
                Set.mem_ofPred_eq, T1, Subtype.ext_iff]
              constructor
              · rintro ⟨rfl | hz, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hne⟩
              · rintro (rfl | ⟨hz, hne⟩)
                · exact ⟨Or.inl rfl, fun h => hwne_u (Subtype.ext h.symm)⟩
                · exact ⟨Or.inr hz, hne⟩
            rw [hdiff'] at hFVS'
            have hFVS := heq1.2.2.mpr hFVS'
            have hS_diff : (S : Set V) \ {w.1} = insert v T1 := by
              rw [hS_eq]; ext z
              simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, T1]
              constructor
              · rintro ⟨rfl | hz, hne⟩
                · exact Or.inl rfl
                · exact Or.inr ⟨hz, hne⟩
              · rintro (rfl | ⟨hz, hne⟩)
                · exact ⟨Or.inl rfl, w.2.symm⟩
                · exact ⟨Or.inr hz, hne⟩
            have hwS : w.1 ∈ (S : Set V) := hS_eq.symm ▸ Or.inr hwT
            exact hS.2 w.1 hwS (hS_diff.symm ▸ hFVS)
        · intro w hw1
          have hwS : w.1 ∈ S := hW1 hw1
          have hwu : w.1 ≠ u := fun h => hu1 (h ▸ hw1)
          exact Finset.mem_insert.mpr (Or.inr (by simp [T', T, hwS, hwu, w.2]))
        · intro w hw2 hmem
          rcases Finset.mem_insert.mp hmem with rfl | hwT'
          · exact hu2 hw2
          · exact Finset.disjoint_left.mp hW2 hw2 (hT'_mem_S hwT')
        · have hcard_eq : ((insert u' T').filter fun w => w.1 ∉ W1).card = (S \ W1).card := by
            refine Finset.card_bij (fun w _ => if w = u' then v else w.1) ?_ ?_ ?_
            · intro w hw
              obtain ⟨hwmem, hwW1⟩ := Finset.mem_filter.mp hw
              split_ifs with hwu
              · exact Finset.mem_sdiff.mpr ⟨hvS, hv1⟩
              · rcases Finset.mem_insert.mp hwmem with h | hwT'
                · exact (hwu h).elim
                · exact Finset.mem_sdiff.mpr ⟨hT'_mem_S hwT', hwW1⟩
            · intro w1 _ w2 _ hEq
              split_ifs at hEq with h1 h2
              · exact h1.trans h2.symm
              · exact (w2.2 hEq.symm).elim
              · exact (w1.2 hEq).elim
              · exact Subtype.ext hEq
            · intro z hz
              obtain ⟨hzS, hzW1⟩ := Finset.mem_sdiff.mp hz
              by_cases hzv : z = v
              · subst hzv
                exact ⟨u', Finset.mem_filter.mpr ⟨Finset.mem_insert_self u' _, hu1⟩, by simp⟩
              · have hzu : z ≠ u := fun h => huS (h ▸ hzS)
                refine ⟨⟨z, hzv⟩, Finset.mem_filter.mpr
                  ⟨Finset.mem_insert_of_mem (by simp [T', T, hzS, hzu, hzv]), hzW1⟩, ?_⟩
                simp [u', hzu]
          omega
      · have hS_eq : (S : Set V) = (T : Set V) := by
          ext w
          simp only [Finset.mem_coe, T, Finset.mem_erase]
          constructor
          · intro hw; exact ⟨fun h => hvS (h ▸ hw), fun h => huS (h ▸ hw), hw⟩
          · rintro ⟨_, _, hw⟩; exact hw
        refine ⟨T', ?_, ?_, ?_, ?_⟩
        · rw [isMinimalFeedbackVertexSet_iff] at hS ⊢
          rw [hT'_set]
          refine ⟨heq_T.1.mp (hS_eq ▸ hS.1), ?_⟩
          intro w hw hFVS'
          have hwT : w.1 ∈ (T : Set V) := hw
          let T1 : Set V := (T : Set V) \ {w.1}
          have huT1 : u ∉ T1 := fun h => huT h.1
          have hvT1 : v ∉ T1 := fun h => hvT h.1
          have heq1 := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT1 hvT1
          have hdiff' : {z : {w // w ≠ v} | z.1 ∈ (T : Set V)} \ {w} =
              {z : {w // w ≠ v} | z.1 ∈ T1} := by
            ext z; simp [Set.mem_sdiff, T1, Subtype.ext_iff]
          rw [hdiff'] at hFVS'
          have hFVS := heq1.1.mpr hFVS'
          exact hS.2 w.1 (hS_eq.symm ▸ hwT) (hS_eq.symm ▸ hFVS)
        · intro w hw1
          have hwS : w.1 ∈ S := hW1 hw1
          have hwu : w.1 ≠ u := fun h => hu1 (h ▸ hw1)
          simp [T', T, hwS, hwu, w.2]
        · intro w hw2 hwT'
          exact Finset.disjoint_left.mp hW2 hw2 (hT'_mem_S hwT')
        · have hcard_eq : (T'.filter fun w => w.1 ∉ W1).card = (S \ W1).card := by
            refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
            · intro w hw
              obtain ⟨hwT', hwW1⟩ := Finset.mem_filter.mp hw
              exact Finset.mem_sdiff.mpr ⟨hT'_mem_S hwT', hwW1⟩
            · intro _ _ _ _ h; exact Subtype.ext h
            · intro z hz
              obtain ⟨hzS, hzW1⟩ := Finset.mem_sdiff.mp hz
              have hzv : z ≠ v := fun h => hvS (h ▸ hzS)
              have hzu : z ≠ u := fun h => huS (h ▸ hzS)
              exact ⟨⟨z, hzv⟩, Finset.mem_filter.mpr ⟨by simp [T', T, hzS, hzu, hzv], hzW1⟩, rfl⟩
          omega
  · rintro ⟨S', hS', hW1', hW2', hcard'⟩
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvS : v ∉ (S : Set V) := by
      simp only [Finset.mem_coe, S, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists,
        not_and]
      intro w _ hw; exact w.2 hw
    let T : Finset V := S.erase u
    have huT : u ∉ (T : Set V) := by simp [T]
    have hvT : v ∉ (T : Set V) := fun h => hvS (Finset.mem_erase.mp h).2
    have heq_T := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT hvT
    have hT'_eq : {w : {z // z ≠ v} | w.1 ∈ (T : Set V)} = (S'.erase u' : Set _) := by
      ext w
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, T, S, Finset.mem_erase, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨hne, z, hz, hzw⟩
        have hzw' : z = w := Subtype.ext hzw
        subst hzw'
        exact ⟨fun h => hne (congrArg Subtype.val h), hz⟩
      · rintro ⟨hne, hw⟩
        exact ⟨fun h => hne (Subtype.ext h), w, hw, rfl⟩
    refine ⟨S, ?_, ?_, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff] at hS' ⊢
      by_cases huS' : u' ∈ S'
      · have hS_eq : (S : Set V) = insert u (T : Set V) := by
          ext z; simp only [Finset.mem_coe, Set.mem_insert_iff, T, Finset.mem_erase]
          constructor
          · intro hz; by_cases hzu : z = u
            · exact Or.inl hzu
            · exact Or.inr ⟨hzu, hz⟩
          · rintro (rfl | ⟨_, hz⟩)
            · exact Finset.mem_map.mpr ⟨u', huS', rfl⟩
            · exact hz
        have hS'_eq : (S' : Set _) = insert u' {w : {z // z ≠ v} | w.1 ∈ (T : Set V)} := by
          rw [hT'_eq]; ext w
          simp only [Finset.mem_coe, Set.mem_insert_iff, Finset.mem_erase]
          by_cases hw : w = u' <;> simp [hw, huS']
        refine ⟨hS_eq.symm ▸ heq_T.2.1.mpr (hS'_eq ▸ hS'.1), ?_⟩
        intro z hz hFVS
        have hzv : z ≠ v := fun h => hvS (h ▸ hz)
        have hzS' : (⟨z, hzv⟩ : {w // w ≠ v}) ∈ (S' : Set _) := by
          obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hz
          have hwz' : w = ⟨z, hzv⟩ := Subtype.ext hwz
          exact hwz' ▸ hw
        by_cases hzu : z = u
        · subst hzu
          have hS_diff : (S : Set V) \ {z} = (T : Set V) := by
            rw [hS_eq]; ext w; simp [huT]
          rw [hS_diff] at hFVS
          have hFVS' := heq_T.1.mp hFVS
          have hS'_diff : (S' : Set _) \ {u'} = {w : {z // z ≠ v} | w.1 ∈ (T : Set V)} := by
            rw [hT'_eq]; ext w
            simp only [Set.mem_sdiff, Finset.mem_coe, Set.mem_singleton_iff, Finset.mem_erase]
            tauto
          exact hS'.2 u' huS' (hS'_diff.symm ▸ hFVS')
        · let T1 : Set V := (T : Set V) \ {z}
          have huT1 : u ∉ T1 := fun h => huT h.1
          have hvT1 : v ∉ T1 := fun h => hvT h.1
          have heq1 := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT1 hvT1
          have hS_diff : (S : Set V) \ {z} = insert u T1 := by
            rw [hS_eq]; ext w
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, T1]
            constructor
            · rintro ⟨rfl | hw, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hw, hne⟩
            · rintro (rfl | ⟨hw, hne⟩)
              · exact ⟨Or.inl rfl, fun h => hzu h.symm⟩
              · exact ⟨Or.inr hw, hne⟩
          rw [hS_diff] at hFVS
          have hFVS' := heq1.2.1.mp hFVS
          have hS'_diff : (S' : Set _) \ {⟨z, hzv⟩} =
              insert u' {w : {z // z ≠ v} | w.1 ∈ T1} := by
            rw [hS'_eq]; ext w
            simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
              Set.mem_ofPred_eq, T1, Subtype.ext_iff]
            constructor
            · rintro ⟨rfl | hw, hne⟩
              · exact Or.inl rfl
              · exact Or.inr ⟨hw, hne⟩
            · rintro (rfl | ⟨hw, hne⟩)
              · exact ⟨Or.inl rfl, fun h => hzu h.symm⟩
              · exact ⟨Or.inr hw, hne⟩
          exact hS'.2 ⟨z, hzv⟩ hzS' (hS'_diff.symm ▸ hFVS')
      · have hS_eq : (S : Set V) = (T : Set V) := by
          ext z; simp only [Finset.mem_coe, T, Finset.mem_erase]
          constructor
          · intro hz
            refine ⟨fun h => huS' ?_, hz⟩
            obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hz
            have hwz' : w = u' := Subtype.ext ((hwz : w.1 = z).trans h)
            exact hwz' ▸ hw
          · exact And.right
        have hS'_eq : (S' : Set _) = {w : {z // z ≠ v} | w.1 ∈ (T : Set V)} := by
          rw [hT'_eq]; ext w
          simp only [Finset.mem_coe, Finset.mem_erase]
          exact ⟨fun hw => ⟨fun h => huS' (h ▸ hw), hw⟩, And.right⟩
        refine ⟨hS_eq.symm ▸ heq_T.1.mpr (hS'_eq ▸ hS'.1), ?_⟩
        intro z hz hFVS
        have hzv : z ≠ v := fun h => hvS (h ▸ hz)
        have hzS' : (⟨z, hzv⟩ : {w // w ≠ v}) ∈ (S' : Set _) := by
          obtain ⟨w, hw, hwz⟩ := Finset.mem_map.mp hz
          have hwz' : w = ⟨z, hzv⟩ := Subtype.ext hwz
          exact hwz' ▸ hw
        let T1 : Set V := (T : Set V) \ {z}
        have huT1 : u ∉ T1 := fun h => huT h.1
        have hvT1 : v ∉ T1 := fun h => hvT h.1
        have heq1 := contractEdge_fvs_equivalences huv hux hvy hNu hNv hxy hyu huT1 hvT1
        rw [hS_eq] at hFVS
        have hFVS' := heq1.1.mp hFVS
        have hS'_diff : (S' : Set _) \ {⟨z, hzv⟩} = {w : {z // z ≠ v} | w.1 ∈ T1} := by
          rw [hS'_eq]; ext w; simp [Set.mem_sdiff, T1, Subtype.ext_iff]
        exact hS'.2 ⟨z, hzv⟩ hzS' (hS'_diff.symm ▸ hFVS')
    · intro z hz1
      have hzv : z ≠ v := fun h => hv1 (h ▸ hz1)
      exact Finset.mem_map.mpr ⟨⟨z, hzv⟩, hW1' ⟨z, hzv⟩ hz1, rfl⟩
    · rw [Finset.disjoint_left]
      intro z hz2 hzS
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hzS
      exact hW2' w hz2 hw
    · have hcard_eq : (S'.filter fun w => w.1 ∉ W1).card = (S \ W1).card := by
        refine Finset.card_bij (fun w _ => w.1) ?_ ?_ ?_
        · intro w hw
          obtain ⟨hwS', hwW1⟩ := Finset.mem_filter.mp hw
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨w, hwS', rfl⟩, hwW1⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro z hz
          obtain ⟨hzS, hzW1⟩ := Finset.mem_sdiff.mp hz
          obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hzS
          exact ⟨w, Finset.mem_filter.mpr ⟨hw, hzW1⟩, rfl⟩
      omega

end Reduction3

/-! ### Refutation and sharp repairs of Reduction EMMFVS 1 (`Red1`, `main.tex:278-281`) -/

section Reduction1Refutation

/-- Two disjoint triangles `K₃(0,1,2) ⊔ K₃(3,4,5)` on `Fin 6`. -/
@[expose] def twoTriangles : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by tauto⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ => hne rfl⟩

instance instDecidableRelTwoTriangles : DecidableRel twoTriangles.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.1 < 3 ∧ v.1 < 3) ∨ (3 ≤ u.1 ∧ 3 ≤ v.1))))

/-- **Refutation of Reduction EMMFVS 1 (`main.tex:278-281`)** on a valid instance with
`W₁ = {0}`, `W₂ = {3}`, `k = 1`: vertex `2` has degree `1` in `G - W₁`, the original instance is a
valid YES-instance (witnessed by `S = {0, 4}`), yet removing `2` leaves a NO-instance because `0`
no longer lies on any cycle. -/
theorem refutation_reduction_emmfvs_1_k1 :
    let W1 : Finset (Fin 6) := {0}
    let W2 : Finset (Fin 6) := {3}
    let v : Fin 6 := 2
    v ∉ W1 ∧ v ∉ W2 ∧
    IsMinimalFeedbackVertexSet twoTriangles ((W1 ∪ W2 : Finset (Fin 6)) : Set (Fin 6)) ∧
    (twoTriangles.induce {x : Fin 6 | x ∉ W1}).degree ⟨v, by decide⟩ = 1 ∧
    (∃ S : Finset (Fin 6), IsMinimalFeedbackVertexSet twoTriangles (S : Set (Fin 6)) ∧
      W1 ⊆ S ∧ Disjoint W2 S ∧ 1 ≤ (S \ W1).card) ∧
    ¬ (∃ S' : Finset {x : Fin 6 // x ≠ v},
      IsMinimalFeedbackVertexSet (twoTriangles.induce {x : Fin 6 | x ≠ v}) (S' : Set _) ∧
      (∀ x : {x : Fin 6 // x ≠ v}, x.1 ∈ W1 → x ∈ S') ∧
      (∀ x : {x : Fin 6 // x ≠ v}, x.1 ∈ W2 → x ∉ S') ∧
      1 ≤ (S'.filter fun x => x.1 ∉ W1).card) := by
  intro W1 W2 v
  have hW_min : IsMinimalFeedbackVertexSet twoTriangles
      ((W1 ∪ W2 : Finset (Fin 6)) : Set (Fin 6)) := by
    rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [twoTriangles, W1, W2]
    · intro x hx hFVS
      have hx' : x = 0 ∨ x = 3 := by simpa [W1, W2] using hx
      rcases hx' with rfl | rfl
      · exact not_isAcyclic_of_triangle (G := twoTriangles.induce _)
          (u := ⟨0, by simp [W1, W2]⟩) (v := ⟨1, by simp [W1, W2]⟩)
          (w := ⟨2, by simp [W1, W2]⟩) (by decide) (by decide) (by decide) hFVS
      · exact not_isAcyclic_of_triangle (G := twoTriangles.induce _)
          (u := ⟨3, by simp [W1, W2]⟩) (v := ⟨4, by simp [W1, W2]⟩)
          (w := ⟨5, by simp [W1, W2]⟩) (by decide) (by decide) (by decide) hFVS
  have hdeg : (twoTriangles.induce {x : Fin 6 | x ∉ W1}).degree ⟨v, by decide⟩ = 1 := by
    decide
  have hyes : ∃ S : Finset (Fin 6), IsMinimalFeedbackVertexSet twoTriangles (S : Set (Fin 6)) ∧
      W1 ⊆ S ∧ Disjoint W2 S ∧ 1 ≤ (S \ W1).card := by
    refine ⟨{0, 4}, ?_, by decide, by decide, by decide⟩
    rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [twoTriangles]
    · intro x hx hFVS
      have hx' : x = 0 ∨ x = 4 := by simpa using hx
      rcases hx' with rfl | rfl
      · exact not_isAcyclic_of_triangle (G := twoTriangles.induce _)
          (u := ⟨0, by simp⟩) (v := ⟨1, by simp⟩) (w := ⟨2, by simp⟩)
          (by decide) (by decide) (by decide) hFVS
      · exact not_isAcyclic_of_triangle (G := twoTriangles.induce _)
          (u := ⟨4, by simp⟩) (v := ⟨3, by simp⟩) (w := ⟨5, by simp⟩)
          (by decide) (by decide) (by decide) hFVS
  have hno : ¬ ∃ S' : Finset {x : Fin 6 // x ≠ v},
      IsMinimalFeedbackVertexSet (twoTriangles.induce {x : Fin 6 | x ≠ v}) (S' : Set _) ∧
      (∀ x : {x : Fin 6 // x ≠ v}, x.1 ∈ W1 → x ∈ S') ∧
      (∀ x : {x : Fin 6 // x ≠ v}, x.1 ∈ W2 → x ∉ S') ∧
      1 ≤ (S'.filter fun x => x.1 ∉ W1).card := by
    rintro ⟨S', hS', hW1', _, _⟩
    rw [isMinimalFeedbackVertexSet_iff] at hS'
    let z0 : {x : Fin 6 // x ≠ v} := ⟨0, by decide⟩
    have h0 : z0 ∈ (S' : Set {x : Fin 6 // x ≠ v}) := hW1' z0 (by decide)
    refine hS'.2 z0 h0 ?_
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    have hcompl : ((S' : Set {x : Fin 6 // x ≠ v}) \ {z0})ᶜ =
        insert z0 (S' : Set {x : Fin 6 // x ≠ v})ᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff]; tauto
    rw [hcompl]
    refine isAcyclic_induce_insert_of_deg_le_one hS'.1 (fun h => h h0) fun a _ b _ ha hb => ?_
    have ha1 : a.1 = 1 := by
      rcases a with ⟨a, hne2⟩
      have hne2' : a ≠ 2 := hne2
      have ha' : twoTriangles.Adj 0 a := ha
      fin_cases a <;> simp_all [twoTriangles]
    have hb1 : b.1 = 1 := by
      rcases b with ⟨b, hne2⟩
      have hne2' : b ≠ 2 := hne2
      have hb' : twoTriangles.Adj 0 b := hb
      fin_cases b <;> simp_all [twoTriangles]
    exact Subtype.ext (ha1.trans hb1.symm)
  exact ⟨by decide, by decide, hW_min, hdeg, hyes, hno⟩

/-- Minimal 3-vertex (`K₃`) refutation of Reduction EMMFVS 1 (`main.tex:278-281`) with
`W₁ = {0}`, `W₂ = ∅`, `k = 0`. -/
theorem refutation_reduction_emmfvs_1_minimal :
    let K3 : SimpleGraph (Fin 3) := ⊤
    let W1 : Finset (Fin 3) := {0}
    let v : Fin 3 := 2
    v ∉ W1 ∧
    (K3.induce {x : Fin 3 | x ∉ W1}).degree ⟨v, by decide⟩ = 1 ∧
    (∃ S : Finset (Fin 3), IsMinimalFeedbackVertexSet K3 (S : Set (Fin 3)) ∧ W1 ⊆ S) ∧
    ¬ (∃ S' : Finset {x : Fin 3 // x ≠ v},
      IsMinimalFeedbackVertexSet (K3.induce {x : Fin 3 | x ≠ v}) (S' : Set _) ∧
      (∀ x : {x : Fin 3 // x ≠ v}, x.1 ∈ W1 → x ∈ S')) := by
  intro K3 W1 v
  refine ⟨by decide, by decide, ?_, ?_⟩
  · refine ⟨{0}, ?_, by decide⟩
    rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [K3]
    · intro x hx hFVS
      have hx0 : x = 0 := by simpa using hx
      subst hx0
      exact not_isAcyclic_of_triangle (G := K3.induce _)
        (u := ⟨0, by simp⟩) (v := ⟨1, by simp⟩) (w := ⟨2, by simp⟩)
        (by decide) (by decide) (by decide) hFVS
  · rintro ⟨S', hS', hW1'⟩
    rw [isMinimalFeedbackVertexSet_iff] at hS'
    have h0 : (⟨0, by decide⟩ : {x : Fin 3 // x ≠ v}) ∈ (S' : Set _) :=
      hW1' ⟨0, by decide⟩ (by decide)
    refine hS'.2 ⟨0, by decide⟩ h0 ?_
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1.1) ?_
    intro a b c hab hac hba hca
    have ha := a.1.2
    have hb := b.1.2
    have hc := c.1.2
    have hab' : a.1.1 ≠ b.1.1 := hab
    have hac' : a.1.1 ≠ c.1.1 := hac
    have ha3 : a.1.1.1 < 3 := a.1.1.2
    have hb3 : b.1.1.1 < 3 := b.1.1.2
    have hc3 : c.1.1.1 < 3 := c.1.1.2
    have ha2 : a.1.1.1 ≠ 2 := fun h => ha (Fin.ext h)
    have hb2 : b.1.1.1 ≠ 2 := fun h => hb (Fin.ext h)
    have hc2 : c.1.1.1 ≠ 2 := fun h => hc (Fin.ext h)
    exact Subtype.ext (Subtype.ext (Fin.ext (by omega)))

/-- **Sharp repair 1 of Reduction EMMFVS 1**: deleting an isolated (degree-0) vertex of `G - W₁`
is safe (it cannot lie in any minimal FVS containing `W₁` and cannot lie on any private cycle). -/
theorem reduction_emmfvs_1_repaired_isolated {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (W1 W2 : Finset V) (k : ℕ) {v : V}
    (hv1 : v ∉ W1) (hv2 : v ∉ W2) (hiso : ∀ w : V, w ∉ W1 → ¬ G.Adj v w) :
    (∃ S : Finset V, IsMinimalFeedbackVertexSet G (S : Set V) ∧
      W1 ⊆ S ∧ Disjoint W2 S ∧ k ≤ (S \ W1).card) ↔
    (∃ S' : Finset {x : V // x ≠ v},
      IsMinimalFeedbackVertexSet (G.induce {x : V | x ≠ v}) (S' : Set _) ∧
      (∀ x : {x : V // x ≠ v}, x.1 ∈ W1 → x ∈ S') ∧
      (∀ x : {x : V // x ≠ v}, x.1 ∈ W2 → x ∉ S') ∧
      k ≤ (S'.filter fun x => x.1 ∉ W1).card) := by
  have := Fintype.ofFinite V
  let G' := G.induce {x : V | x ≠ v}
  have hacyc_iff : ∀ (T : Set V), (∀ w ∈ W1, w ∈ T) → v ∉ T →
      (G.IsFeedbackVertexSet T ↔ G'.IsFeedbackVertexSet {x : {w // w ≠ v} | x.1 ∈ T}) := by
    intro T hT hvT
    rw [SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff]
    let he : G.induce (insert v T)ᶜ ≃g G'.induce {x : {w // w ≠ v} | x.1 ∈ T}ᶜ :=
      { toFun := fun x => ⟨⟨x.1, fun h => x.2 (Or.inl h)⟩, fun h => x.2 (Or.inr h)⟩
        invFun := fun x => ⟨x.1.1, by
          intro h; rcases h with h1 | h2
          · exact x.1.2 h1
          · exact x.2 h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hcompl : Tᶜ = insert v (insert v T)ᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_insert_iff]
      by_cases hwv : w = v
      · subst hwv; simp [hvT]
      · simp [hwv]
    rw [hcompl]
    change (G.induce (insert v (insert v T)ᶜ)).IsAcyclic ↔
      (G'.induce {x : {w // w ≠ v} | x.1 ∈ T}ᶜ).IsAcyclic
    rw [← he.isAcyclic_iff]
    refine ⟨fun h => h.embedding (G.induceHomOfLE (Set.subset_insert v _)),
      fun h => isAcyclic_induce_insert_of_deg_le_one h (fun hv => hv (Or.inl rfl)) ?_⟩
    intro a ha _ _ hva _
    have haW1 : a ∉ W1 := fun h => ha (Or.inr (hT a h))
    exact (hiso a haW1 hva).elim
  have hacyc_drop_iff : ∀ (T : Set V) (u : V), (∀ x ∈ W1, x ≠ u → x ∈ T) → v ∉ T →
      (G.IsFeedbackVertexSet T ↔ G'.IsFeedbackVertexSet {x : {w // w ≠ v} | x.1 ∈ T}) := by
    intro T u hT hvT
    rw [SimpleGraph.isFeedbackVertexSet_iff, SimpleGraph.isFeedbackVertexSet_iff]
    let he : G.induce (insert v T)ᶜ ≃g G'.induce {x : {w // w ≠ v} | x.1 ∈ T}ᶜ :=
      { toFun := fun x => ⟨⟨x.1, fun h => x.2 (Or.inl h)⟩, fun h => x.2 (Or.inr h)⟩
        invFun := fun x => ⟨x.1.1, by
          intro h; rcases h with h1 | h2
          · exact x.1.2 h1
          · exact x.2 h2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_rel_iff' := Iff.rfl }
    have hcompl : Tᶜ = insert v (insert v T)ᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_insert_iff]
      by_cases hwv : w = v
      · subst hwv; simp [hvT]
      · simp [hwv]
    rw [hcompl]
    change (G.induce (insert v (insert v T)ᶜ)).IsAcyclic ↔
      (G'.induce {x : {w // w ≠ v} | x.1 ∈ T}ᶜ).IsAcyclic
    rw [← he.isAcyclic_iff]
    refine ⟨fun h => h.embedding (G.induceHomOfLE (Set.subset_insert v _)),
      fun h => isAcyclic_induce_insert_of_deg_le_one h (fun hv => hv (Or.inl rfl)) ?_⟩
    intro a ha b hb hva hvb
    have hau : a = u := by
      by_contra hne
      by_cases ha1 : a ∈ W1
      · exact ha (Or.inr (hT a ha1 hne))
      · exact hiso a ha1 hva
    have hbu : b = u := by
      by_contra hne
      by_cases hb1 : b ∈ W1
      · exact hb (Or.inr (hT b hb1 hne))
      · exact hiso b hb1 hvb
    exact hau.trans hbu.symm
  constructor
  · rintro ⟨S, hS, hW1, hW2, hcard⟩
    have hvS : v ∉ S := by
      intro hv_in
      rw [isMinimalFeedbackVertexSet_iff] at hS
      refine hS.2 v hv_in ?_
      rw [SimpleGraph.isFeedbackVertexSet_iff]
      have hcompl : ((S : Set V) \ {v})ᶜ = insert v (S : Set V)ᶜ := by
        ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
          Set.mem_insert_iff]; tauto
      rw [hcompl]
      refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hv_in) ?_
      intro a ha _ _ hva _
      exact (hiso a (fun h => ha (hW1 h)) hva).elim
    let S' : Finset {x : V // x ≠ v} := Finset.univ.filter fun x => x.1 ∈ S
    have hS'_set : (S' : Set {x : V // x ≠ v}) = {x | x.1 ∈ (S : Set V)} := by
      ext x; simp [S']
    refine ⟨S', ?_, ?_, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff] at hS ⊢
      rw [hS'_set]
      refine ⟨(hacyc_iff (S : Set V) (fun w hw => hW1 hw) hvS).mp hS.1, ?_⟩
      intro x hx hFVS'
      have hEq : {y : {w // w ≠ v} | y.1 ∈ (S : Set V) \ {x.1}} =
          {y : {w // w ≠ v} | y.1 ∈ (S : Set V)} \ {x} := by
        ext y; simp [Set.mem_sdiff, Subtype.ext_iff]
      rw [← hEq] at hFVS'
      have hFVS := (hacyc_drop_iff ((S : Set V) \ {x.1}) x.1
        (fun w hw hne => ⟨hW1 hw, hne⟩) (fun h => hvS h.1)).mpr hFVS'
      exact hS.2 x.1 hx hFVS
    · intro x hx; simp [S', hW1 hx]
    · intro x hx; simp [S', Finset.disjoint_left.mp hW2 hx]
    · have hbij : (S'.filter fun x => x.1 ∉ W1).card = (S \ W1).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, S', Finset.mem_univ, true_and] at hx
          exact Finset.mem_sdiff.mpr hx
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          obtain ⟨hyS, hyW1⟩ := Finset.mem_sdiff.mp hy
          exact ⟨⟨y, fun h => hvS (h ▸ hyS)⟩, by simp [S', hyS, hyW1], rfl⟩
      omega
  · rintro ⟨S', hS', hW1', hW2', hcard'⟩
    let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
    have hvS : v ∉ (S : Set V) := by
      simp only [Finset.mem_coe, S, Finset.mem_map, Function.Embedding.coeFn_mk, not_exists,
        not_and]
      intro w _ hw; exact w.2 hw
    have hS'_eq : {x : {w // w ≠ v} | x.1 ∈ (S : Set V)} = (S' : Set _) := by
      ext x
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S, Finset.mem_map,
        Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyx⟩ => Subtype.ext hyx ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hW1S : W1 ⊆ S := fun w hw =>
      Finset.mem_map.mpr ⟨⟨w, fun h => hv1 (h ▸ hw)⟩, hW1' ⟨w, fun h => hv1 (h ▸ hw)⟩ hw, rfl⟩
    refine ⟨S, ?_, hW1S, ?_, ?_⟩
    · rw [isMinimalFeedbackVertexSet_iff] at hS' ⊢
      refine ⟨(hacyc_iff (S : Set V) (fun w hw => hW1S hw) hvS).mpr (hS'_eq ▸ hS'.1), ?_⟩
      intro u hu hFVS
      have huv : u ≠ v := fun h => hvS (h ▸ hu)
      have hFVS' := (hacyc_drop_iff ((S : Set V) \ {u}) u
        (fun w hw hne => ⟨hW1S hw, hne⟩) (fun h => hvS h.1)).mp hFVS
      have hEq : {y : {w // w ≠ v} | y.1 ∈ (S : Set V) \ {u}} = (S' : Set _) \ {⟨u, huv⟩} := by
        ext y; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff, Subtype.ext_iff]
        have : y.1 ∈ (S : Set V) ↔ y ∈ (S' : Set _) := by rw [← hS'_eq]; rfl
        rw [this]
      rw [hEq] at hFVS'
      have huS' : (⟨u, huv⟩ : {w // w ≠ v}) ∈ (S' : Set _) := by rw [← hS'_eq]; exact hu
      exact hS'.2 ⟨u, huv⟩ huS' hFVS'
    · rw [Finset.disjoint_left]
      intro w hw2 hwS
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hwS
      exact hW2' x hw2 hx
    · have hbij : (S'.filter fun x => x.1 ∉ W1).card = (S \ W1).card := by
        refine Finset.card_bij (fun x _ => x.1) ?_ ?_ ?_
        · intro x hx
          obtain ⟨hxS', hxW1⟩ := Finset.mem_filter.mp hx
          exact Finset.mem_sdiff.mpr ⟨Finset.mem_map.mpr ⟨x, hxS', rfl⟩, hxW1⟩
        · intro _ _ _ _ h; exact Subtype.ext h
        · intro y hy
          obtain ⟨hyS, hyW1⟩ := Finset.mem_sdiff.mp hy
          obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hyS
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, hyW1⟩, rfl⟩
      omega

/-- **Sharp repair 2 of Reduction EMMFVS 1**: every vertex `v ∉ W₁` of degree at most `1` in
`G - W₁` is excluded from every minimal feedback vertex set `S` containing `W₁` (so it must be
kept outside `S`, not deleted from `G`). -/
theorem reduction_emmfvs_1_repaired_exclude {V : Type*} (G : SimpleGraph V) (W1 S : Set V)
    (hS : IsMinimalFeedbackVertexSet G S) (hW1 : W1 ⊆ S) {v : V}
    (hdeg : ∀ a ∉ W1, ∀ b ∉ W1, G.Adj v a → G.Adj v b → a = b) :
    v ∉ S := by
  intro hvS
  rw [isMinimalFeedbackVertexSet_iff] at hS
  refine hS.2 v hvS ?_
  rw [SimpleGraph.isFeedbackVertexSet_iff]
  have hcompl : (S \ {v})ᶜ = insert v Sᶜ := by
    ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_insert_iff]; tauto
  rw [hcompl]
  exact isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h hvS)
    fun a ha b hb hva hvb => hdeg a (fun h => ha (hW1 h)) b (fun h => hb (hW1 h)) hva hvb

end Reduction1Refutation

/-! ### Refutation of intermediate §2.1 claims (`main.tex:532-533, 543-547`) -/

section Section21Refutations

/-- 4-vertex diamond graph on `Fin 4`: `0` and `1` are each joined to the edge `(2, 3)`. -/
@[expose] def diamondGraph : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h => by tauto⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance instDecidableRelDiamondGraph : DecidableRel diamondGraph.Adj := fun u v =>
  inferInstanceAs (Decidable ((u = 0 ∧ (v = 2 ∨ v = 3)) ∨ (v = 0 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 1 ∧ (v = 2 ∨ v = 3)) ∨ (v = 1 ∧ (u = 2 ∨ u = 3)) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))

/-- **Refutation of the `k = 0` stopping rule (`main.tex:543-547`)**: on the 4-vertex diamond
graph with `W₁ = {0}`, `W₂ = {1}`, `k = 0`, the instance is valid and `0 ∈ W₁` lies on the cycle
`0-2-3-0`, yet no minimal FVS `S` satisfies `W₁ ⊆ S` and `W₂ ∩ S = ∅` (so the answer is NO despite
`k = 0`). -/
theorem refutation_emmfvs_k_zero_base_case :
    let W1 : Finset (Fin 4) := {0}
    let W2 : Finset (Fin 4) := {1}
    IsMinimalFeedbackVertexSet diamondGraph ((W1 ∪ W2 : Finset (Fin 4)) : Set (Fin 4)) ∧
    ¬ (diamondGraph.induce {x : Fin 4 | x ∉ W2}).IsAcyclic ∧
    ¬ (∃ S : Finset (Fin 4), IsMinimalFeedbackVertexSet diamondGraph (S : Set (Fin 4)) ∧
      W1 ⊆ S ∧ Disjoint W2 S) := by
  intro W1 W2
  refine ⟨?_, ?_, ?_⟩
  · rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [diamondGraph, W1, W2]
    · intro x hx hFVS
      have hx' : x = 0 ∨ x = 1 := by simpa [W1, W2] using hx
      rcases hx' with rfl | rfl
      · exact not_isAcyclic_of_triangle (G := diamondGraph.induce _)
          (u := ⟨0, by simp [W1, W2]⟩) (v := ⟨2, by simp [W1, W2]⟩)
          (w := ⟨3, by simp [W1, W2]⟩) (by decide) (by decide) (by decide) hFVS
      · exact not_isAcyclic_of_triangle (G := diamondGraph.induce _)
          (u := ⟨1, by simp [W1, W2]⟩) (v := ⟨2, by simp [W1, W2]⟩)
          (w := ⟨3, by simp [W1, W2]⟩) (by decide) (by decide) (by decide) hFVS
  · exact not_isAcyclic_of_triangle (G := diamondGraph.induce _)
      (u := ⟨0, by decide⟩) (v := ⟨2, by decide⟩) (w := ⟨3, by decide⟩)
      (by decide) (by decide) (by decide)
  · rintro ⟨S, hS, hW1, hW2⟩
    rw [isMinimalFeedbackVertexSet_iff] at hS
    have h0S : (0 : Fin 4) ∈ S := hW1 (by decide)
    have h1notS : (1 : Fin 4) ∉ S := Finset.disjoint_left.mp hW2 (by decide)
    have h23 : (2 : Fin 4) ∈ S ∨ (3 : Fin 4) ∈ S := by
      by_contra h
      push Not at h
      have h12 : (diamondGraph.induce (S : Set (Fin 4))ᶜ).Adj ⟨1, h1notS⟩ ⟨2, h.1⟩ := by
        simp [diamondGraph]
      have h23a : (diamondGraph.induce (S : Set (Fin 4))ᶜ).Adj ⟨2, h.1⟩ ⟨3, h.2⟩ := by
        simp [diamondGraph]
      have h31 : (diamondGraph.induce (S : Set (Fin 4))ᶜ).Adj ⟨3, h.2⟩ ⟨1, h1notS⟩ := by
        simp [diamondGraph]
      exact not_isAcyclic_of_triangle h12 h23a h31 hS.1
    refine hS.2 0 h0S ?_
    rw [SimpleGraph.isFeedbackVertexSet_iff]
    have hcompl : ((S : Set (Fin 4)) \ {0})ᶜ = insert 0 (S : Set (Fin 4))ᶜ := by
      ext w; simp only [Set.mem_compl_iff, Set.mem_sdiff, Set.mem_singleton_iff,
        Set.mem_insert_iff]; tauto
    rw [hcompl]
    refine isAcyclic_induce_insert_of_deg_le_one hS.1 (fun h => h h0S) fun a ha b hb h0a h0b => ?_
    rcases h23 with h2S | h3S
    · fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]
    · fin_cases a <;> fin_cases b <;> simp_all [diamondGraph]

/-- 6-vertex graph refuting the Subsubcase 2.2.1 swap (`main.tex:532-533`):
`W₂ = {0, 1}` (an edge), and tree `H` has parent `p = 2`, vertex `π(v) = 3`, children `v = 4`,
`v' = 5` with edges `(2, 3), (3, 4), (3, 5), (0, 2), (0, 4), (1, 5)`. -/
@[expose] def swapCounterGraph : SimpleGraph (Fin 6) where
  Adj a b :=
    let pairs : List (Fin 6 × Fin 6) :=
      [(0, 1), (2, 3), (3, 4), (3, 5), (0, 2), (0, 4), (1, 5)]
    (a, b) ∈ pairs ∨ (b, a) ∈ pairs
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by fin_cases u <;> simp at h⟩

instance instDecidableRelSwapCounterGraph : DecidableRel swapCounterGraph.Adj :=
  fun a b =>
    inferInstanceAs (Decidable
      (let pairs : List (Fin 6 × Fin 6) :=
        [(0, 1), (2, 3), (3, 4), (3, 5), (0, 2), (0, 4), (1, 5)]
      (a, b) ∈ pairs ∨ (b, a) ∈ pairs))

/-- **Refutation of Subsubcase 2.2.1 replacement (`main.tex:532-533`)**: for `S = {3}` (a minimal
FVS disjoint from `W₂ = {0, 1}` with `π(v) = 3 ∈ S` and child `v = 4 ∉ S`), the claimed swapped set
`S' = (S \ {3}) ∪ {4} = {4}` is not a feedback vertex set because `0 - 2 - 3 - 5 - 1 - 0` is a
5-cycle in `G - {4}`. -/
theorem refutation_subsubcase_2_2_1_replacement :
    let S : Set (Fin 6) := {3}
    let S' : Set (Fin 6) := (S \ {3}) ∪ {4}
    IsMinimalFeedbackVertexSet swapCounterGraph S ∧
    ¬ swapCounterGraph.IsFeedbackVertexSet S' := by
  intro S S'
  refine ⟨?_, ?_⟩
  · rw [isMinimalFeedbackVertexSet_iff]
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.isFeedbackVertexSet_iff]
      refine SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun a => a.1.1) ?_
      intro a b c hab hac hba hca
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [swapCounterGraph, S]
    · intro x hx hFVS
      have hx3 : x = 3 := by simpa [S] using hx
      subst hx3
      have h02 : (swapCounterGraph.induce (S \ {3})ᶜ).Adj ⟨0, by simp [S]⟩ ⟨2, by simp [S]⟩ := by
        simp [swapCounterGraph]
      have h23 : (swapCounterGraph.induce (S \ {3})ᶜ).Adj ⟨2, by simp [S]⟩ ⟨3, by simp [S]⟩ := by
        simp [swapCounterGraph]
      have h34 : (swapCounterGraph.induce (S \ {3})ᶜ).Adj ⟨3, by simp [S]⟩ ⟨4, by simp [S]⟩ := by
        simp [swapCounterGraph]
      have h40 : (swapCounterGraph.induce (S \ {3})ᶜ).Adj ⟨4, by simp [S]⟩ ⟨0, by simp [S]⟩ := by
        simp [swapCounterGraph]
      let rest : (swapCounterGraph.induce (S \ {3})ᶜ).Walk ⟨2, by simp [S]⟩ ⟨0, by simp [S]⟩ :=
        .cons h23 (.cons h34 (.cons h40 .nil))
      have hw : (SimpleGraph.Walk.cons h02 rest).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        refine ⟨?_, ?_⟩
        · rw [SimpleGraph.Walk.isPath_def]
          simp [rest, Subtype.ext_iff]
        · simp [rest, Subtype.ext_iff]
      exact hFVS _ hw
  · intro hFVS
    have h02 : (swapCounterGraph.induce S'ᶜ).Adj ⟨0, by simp [S', S]⟩ ⟨2, by simp [S', S]⟩ := by
      simp [swapCounterGraph]
    have h23 : (swapCounterGraph.induce S'ᶜ).Adj ⟨2, by simp [S', S]⟩ ⟨3, by simp [S', S]⟩ := by
      simp [swapCounterGraph]
    have h35 : (swapCounterGraph.induce S'ᶜ).Adj ⟨3, by simp [S', S]⟩ ⟨5, by simp [S', S]⟩ := by
      simp [swapCounterGraph]
    have h51 : (swapCounterGraph.induce S'ᶜ).Adj ⟨5, by simp [S', S]⟩ ⟨1, by simp [S', S]⟩ := by
      simp [swapCounterGraph]
    have h10 : (swapCounterGraph.induce S'ᶜ).Adj ⟨1, by simp [S', S]⟩ ⟨0, by simp [S', S]⟩ := by
      simp [swapCounterGraph]
    let rest : (swapCounterGraph.induce S'ᶜ).Walk ⟨2, by simp [S', S]⟩ ⟨0, by simp [S', S]⟩ :=
      .cons h23 (.cons h35 (.cons h51 (.cons h10 .nil)))
    have hw : (SimpleGraph.Walk.cons h02 rest).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      refine ⟨?_, ?_⟩
      · rw [SimpleGraph.Walk.isPath_def]
        simp [rest, Subtype.ext_iff]
      · simp [rest, Subtype.ext_iff]
    exact hFVS _ hw

end Section21Refutations

end Papers.arxiv_2208_01953
